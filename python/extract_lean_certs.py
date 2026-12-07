"""Exact duals for the compact mass moment problem. Run directly to regenerate JSON.

Coefficients use dν = 2 dμ where dμ is the heavy average of arXiv:2102.08951
eqs. (3.37)-(3.40). Thus ∫dν = g0. All emitted polynomial witnesses are
rational; floating point is used to find a candidate LP vertex only.
"""
import argparse
import json
import math
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

import numpy as np
import scipy.linalg
from scipy.optimize import linprog
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
J, z, r = sp.symbols("J z r")
NAMES = ("g2", "g3", "g4")


def spin_taylor(d, k):
    """Coefficient of y^k in P_J(1+2y), normalized to P_J(1)=1."""
    return sp.prod((J-i)*(J+d-3+i) / ((i+1)*(sp.Rational(d-2, 2)+i))
                   for i in range(k))


def contact(d, a, b):
    """Coefficient of s^a t^b divided by z^(a+b) in the two-cut kernel."""
    return (spin_taylor(d, b) + sum(
        (-1)**(a+b-k)*math.comb(a+b-k, a)*spin_taylor(d, k)
        for k in range(b+1))) / sp.Integer(2)


def polynomials(d, level):
    nulls, labels = [], []
    for n in range(1, level+1):
        candidates = [(a, sp.Poly(contact(d,a,n-a)-contact(d,n-a,a), J))
                      for a in range((n+1)//2)]
        matrix = sp.Matrix([[p.nth(k) for k in range(2*n+1)] for _, p in candidates])
        for i in matrix.T.rref()[1]:
            a, p = candidates[i]
            nulls.append((n, p))
            labels.append(f"s^{a}t^{n-a}-s^{n-a}t^{a}")
    targets = [(2, sp.Poly(sp.Rational(1,2), J)),
               (3, sp.Poly(sp.Rational(3,2)-spin_taylor(d,1), J)),
               (4, sp.Poly(sp.Rational(1,4), J))]
    return [(0, sp.Poly(1,J)), *targets, *nulls], labels


def bernstein_monomial(n, deg, lo, hi, i):
    """Degree-deg Bernstein coefficient i of z^n on [lo,hi]."""
    return sum(math.comb(n,k)*lo**(n-k)*(hi-lo)**k*
               Q(math.comb(i,k),math.comb(deg,k)) for k in range(min(n,i)+1))


@lru_cache(None)
def tableau(d, level, split=4, tail=8):
    terms, labels = polynomials(d, level)
    deg = max(4,level)
    cases = [[Q(p.eval(j)) for _,p in terms] for j in range(0,tail,2)]
    shifted = [sp.Poly(p.as_expr().subs(J,J+tail),J) for _,p in terms]
    for power in range(max(p.degree() for p in shifted)+1):
        cases.append([Q(p.nth(power)) for p in shifted])
    rows = []
    for b in range(split):
        masses = [[bernstein_monomial(n,deg,Q(b,split),Q(b+1,split),i)
                   for n,p in terms] for i in range(deg+1)]
        for spin in cases:
            rows.extend(tuple(a*b for a,b in zip(spin,mass)) for mass in masses)
    rows = tuple(dict.fromkeys(row for row in rows if any(row)))
    return rows, labels


def exact_support(d, level, direction, split=4, tail=8):
    """Prove U*g0 - direction·(g2,g3,g4) >= 0, retaining the exact LP dual."""
    rows, labels = tableau(d,level,split,tail)
    direction = tuple(map(Q,direction))
    lhs = [(row[0],*row[4:]) for row in rows]
    rhs = [sum(x*y for x,y in zip(row[1:4],direction)) for row in rows]
    a, b = np.array(lhs, float), np.array(rhs, float)
    # Normalize constraints and unknowns. Scaling cannot affect the exact check.
    scale = np.maximum(1,np.max(np.abs(a),axis=0))
    a /= scale
    row_scale = np.maximum(np.max(np.abs(a),axis=1),np.abs(b))
    row_scale[row_scale == 0] = 1
    a /= row_scale[:,None]
    b /= row_scale
    opt = linprog([1,*([0]*len(labels))],A_ub=-a,b_ub=-b,
                  bounds=(None,None),method="highs",
                  options={"dual_feasibility_tolerance":1e-10,
                           "primal_feasibility_tolerance":1e-10})
    if not opt.success:
        return None
    solution = [Q(float(x)).limit_denominator(10**8) for x in opt.x/scale]
    def check(xs):
        return all(sum(x*y for x,y in zip(row,xs)) >= y0 for row,y0 in zip(lhs,rhs))
    if not check(solution):
        # Positive numerical dual weights frequently identify the independent
        # binding rows even when several almost-active slacks are ill-conditioned.
        binding=[i for i,x in enumerate(opt.ineqlin.marginals) if abs(x)>1e-20]
        if len(binding)==len(solution):
            matrix=sp.Matrix([lhs[i] for i in binding])
            if matrix.det()!=0:
                trial=list(map(Q,matrix.inv()*sp.Matrix([rhs[i] for i in binding])))
                if check(trial):
                    solution=trial
    if not check(solution):
        # Recover an exact rational vertex on the active face, including
        # zero-valued free variables chosen by the numerical simplex basis.
        unit = np.eye(len(solution))
        order = np.argsort(np.abs(a@opt.x-b))
        indices = [int(i) for i in order if abs(a[i]@opt.x-b[i]) < 1e-7]
        active = [lhs[i] for i in indices]
        values = [rhs[i] for i in indices]
        numeric = [a[i] for i in indices]
        for i, x in enumerate(opt.x):
            if abs(x)<1e-8:
                numeric.append(unit[i]); active.append(tuple(map(int,unit[i]))); values.append(0)
        for k in (1e-10,1e-8,1e-6):
            # Prioritize nearly exact rows before a broader active-set choice.
            keep = [i for i,row in enumerate(numeric)
                    if i>=len(indices) or abs(row@opt.x-b[indices[i]])<k]
            if len(keep)<len(solution):
                continue
            _,_,piv = scipy.linalg.qr(np.asarray(numeric)[keep].T,pivoting=True)
            inds=[keep[i] for i in piv[:len(solution)]]
            matrix=sp.Matrix([active[i] for i in inds])
            if matrix.det()==0:
                continue
            trial=list(map(Q,matrix.inv()*sp.Matrix([values[i] for i in inds])))
            if check(trial):
                solution=trial
                break
        else:
            # Any positive constant in the residual can be repaired by
            # increasing U; nonconstant negative tail powers cannot.
            diffs=[y0-sum(x*y for x,y in zip(row,solution)) for row,y0 in zip(lhs,rhs)]
            # Move inside the cone of strictly positive tail powers before
            # raising the constant. Small positive multiples of the highest
            # Casimir-power null of each degree supply a rational direction.
            if any(diff>0 and not row[0] for row,diff in zip(lhs,diffs)):
                best=None
                for step in (Q(1),Q(1,10),Q(1,100),Q(1,1000)):
                    e=[Q(0)]+[step**i if label.startswith("s^0t^") else Q(0)
                              for i,label in enumerate(labels)]
                    gains=[sum(x*y for x,y in zip(row,e)) for row in lhs]
                    if any(not row[0] and (g<0 or (g==0 and v>0))
                           for row,v,g in zip(lhs,diffs,gains)):
                        continue
                    lam=max([Q(0)]+[v/g for row,v,g in zip(lhs,diffs,gains) if not row[0] and g>0])
                    trial=[x+lam*y for x,y in zip(solution,e)]
                    trial[0]+=max([Q(0)]+[(v-lam*g)/row[0] for row,v,g in zip(lhs,diffs,gains) if row[0]])
                    if best is None or trial[0]<best[0]:
                        best=trial
                if best is None:
                    raise ArithmeticError(f"Uncertified LP, D={d}, level={level}, direction={direction}")
                solution=best
            else:
                solution[0]+=max([Q(0)]+[v/row[0] for row,v in zip(lhs,diffs) if row[0]])
    assert check(solution)
    return dict(direction=list(map(str,direction)), upper=str(solution[0]),
                null_multipliers=dict(zip(labels,map(str,solution[1:]))),
                strict_upper=str(solution[0]+Q(1,10**9)),
                strict_margin_per_unit_g0="1/1000000000",mass_intervals=split,spin_tail=tail,
                verified_bernstein_and_tail_coefficients=len(rows))


def bernstein_rectangle(poly):
    poly=sp.Poly(poly,r,z)
    deg_r,deg_z=poly.degree_list()
    return [[sum(Q(c)*Q(math.comb(i,a),math.comb(deg_r,a))*
                 Q(math.comb(j,b),math.comb(deg_z,b))
                 for (a,b),c in poly.terms() if a<=i and b<=j)
             for j in range(deg_z+1)] for i in range(deg_r+1)]


@lru_cache(None)
def gravity_witness(a=Q(9,10), n=4):
    """Certify a positive zonal kernel on S^3 using a fourth derivative.

    Use gravity weight w and contact weight w*(1-p²), w=p²(1-p/a)^n.
    For r=p/a, extracting positive factors z^(-2)*(1-z) leaves
    F=(1-r)^n(2-y)(1+z-y)/(1-y)^(3/2), y=a²r²z.
    Four integrations recover F as a nonnegative mixture of (h-r)_+³.
    Such functions are positive definite on R⁴ (Askey). One elementary
    construction in R⁵ uses autocorrelations of radius-L/2 balls, which
    are proportional to ∫_r^L (L²-u²)^2 du. For (h-r)_+³ put
    H(v)=3(h-sqrt(v))_+². Then -H''' is a positive measure: its density
    below h² is 9h/(4 v^(5/2)), with a positive endpoint atom.
    Thus H is a positive mixture of (L²-v)_+² by Taylor's integral
    formula. Integrate in r and restrict from R⁵ to R⁴ and to S³.
    """
    if not (0<a<1 and n>=4):
        raise ValueError("require 0<a<1 and n>=4")
    den=1-sp.Rational(a)**2*r*r*z
    num=sp.Poly((1-r)**n*(1+den)*(den+z),r,z)
    den=sp.Poly(den,r,z)
    for k in range(4):
        num=den*num.diff(r)-sp.Rational(3+2*k,2)*den.diff(r)*num
    coeffs=bernstein_rectangle(num.as_expr())
    smallest=min(map(min,coeffs))
    if smallest<0:
        raise ValueError(f"failed Bernstein condition {smallest}")
    upper=1 / (2*a*a/Q((n+3)*(n+2)) - 24*a**4/Q((n+5)*(n+4)*(n+3)*(n+2)))
    return dict(a=str(a), smearing="wG=p²(1-p/a)^n, w0=wG(1-p²)", n=n, g0_upper=str(upper),
                denominator="(1-a^2 r^2 z)^(11/2)", variables=["r=p/a","z=1/m^2"],
                fourth_derivative_bernstein=[[str(x) for x in row] for row in coeffs],
                minimum=str(smallest), domain="D >= 5 via sphere restriction",
                source="https://arxiv.org/abs/2102.08951, eqs. (3.37), (3.41)",
                strictness="Angular term nonnegative; positive integrated 2(p^2 z)^2/(1-(p^2 z)^2) for every finite mass and spin.")


def write_certificates(dimensions=(4,5,6,10),level=4):
    certs={}
    for d in dimensions:
        certs[d]=[exact_support(d,level,direction)
                  for direction in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
    data=dict(schema=1,measure="dnu=2 dmu; integral of 1 equals g0; z=1/m^2",
              inequality="upper*g0 - dot(direction,(g2,g3,g4)) >= 0",
              proof="Mass quarters, degree max(4,level) Bernstein coefficients; spins 0,2,4,6 then all powers of J-8. Add strict_margin_per_unit_g0 for strict pointwise positivity.",
              null_degree=level,ratio_certificates=certs,gravity=gravity_witness())
    path=ROOT/"results/lean_certificates.json"
    path.write_text(json.dumps(data,indent=2)+"\n")
    return path


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--level",type=int,default=4)
    print(write_certificates(level=p.parse_args().level))
