"""Exact D-specific gravity duals built from Euclidean ball correlations.

Write z=1/m², y=p²z, r=p/a, w_G=p^(D-3)(1-r)^n A(r), and
w_0=p^(D-3)(1-r)^n B(r). The spectral dual is the difference between
the gravity arc smeared with w_G and improved B0 smeared with w_0.
Set R=2 y²/(1-y²) and P=P_J^(D)(1-2y). The integrand is

    [(2-y) w_G/z² - (2-y) w_0/(1-y)] P + R w_0.

With absorb=True this is exactly

    [(2-y) w_G/z² - (2+3y) w_0/(1+y)] P + R w_0 (1-P).

Here |P|<=1. The second term is nonnegative whenever B>=0. In the
unabsorbed version the second term can also be checked by positive moments.
Factor z^-2 out of the first term and divide its dp density by the spherical
radial measure p^(D-3)(1-y)^((D-4)/2) dp to obtain F(r,z). The sphere is
S^(D-2) of radius m/2, so p is exactly its chord distance. Extending F
as zero beyond r=1, all Gegenbauer coefficients are nonnegative if it is
positive definite as a radial function on R^(D-1).

Let k=floor((D-1)/2)+1. Ball overlaps in R^(2k-1) have radial profiles
proportional to int_r^h (h²-u²)^(k-1) du. Define H(v)=-F'(sqrt(v)).
When (-d/dv)^k H>=0 and H through derivative k-1 vanish at 1, Taylor's
integral formula expresses H as a positive mixture of (h²-v)_+^(k-1).
Integrating in r recovers a positive mixture of the ball correlations.
For n=k a boundary atom is included by checking the endpoint sign.
The possible singularity at v=0 is handled by working at v>0 first
and extending F by continuity. Restriction to R^(D-1), then to the
sphere, preserves positive definiteness. At a=1, prove the claim for z<1
and pass to z=1 in the original smeared measure by dominated convergence.

All derivatives reduce to polynomial numerators divided by positive
denominators. The program checks Bernstein coefficients on closed boxes
by exact rational arithmetic. An alternative sufficient condition
(criterion="askey") uses (-d/dr)^(k+1) F>=0 and positive mixtures of
(h-r)_+^k. These powers follow from the same ball construction with
H(v)=k(h-sqrt(v))_+^(k-1), including a positive endpoint atom.
"""
import math
from fractions import Fraction as Q
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog
import sympy as sp

from extract_lean_certs import r, z


def beta_int(k,n):
    return Q(math.factorial(k)*math.factorial(n),math.factorial(k+n+1))


@lru_cache(None)
def ball_marginal(d,steps):
    order=(d-1)//2+steps
    kernel=sp.Poly((1-r*r)**order,r).integrate()
    kernel=sp.Poly(kernel.eval(1)-kernel.as_expr(),r)
    for _ in range(steps):
        primitive=(sp.Poly(r,r)*kernel).integrate()
        kernel=sp.Poly(primitive.eval(1)-primitive.as_expr(),r)
    return kernel.as_expr()/kernel.eval(0)


def angular_numerator(d,a,n,k,zfactor,criterion,absorb,lift=0,aux=None):
    delta=sp.Poly(1-sp.Rational(a)**2*r*r*z,r,z)
    if absorb:
        # Transfer the scalar remainder to the angular shape using (1-P)>=0.
        # Use a common denominator delta^((D-4)/2) * (1+y).
        plus=2-delta
        fac=(delta+1)*plus if not zfactor else -sp.Poly(z*z,r,z)*(5-3*delta)
        poly=sp.Poly(r**k*(1-r)**n,r,z)*fac
        den=delta*plus
        q=sp.Rational(d-4,2)
        log_derivative=q*delta.diff(r)*plus+delta*plus.diff(r)
    else:
        fac=delta if not zfactor else sp.Poly(-z*z,r,z)
        poly=sp.Poly(r**k*(1-r)**n,r,z)*(delta+1)*fac
        den=delta
        q=sp.Rational(d-2,2)
        log_derivative=q*delta.diff(r)
    if aux:
        steps,power=aux
        # W is the two-coordinate marginal (iterated steps times) of
        # a higher-dimensional ball overlap, so it is positive definite.
        # Subtract z^power W from the residual and later add it back with
        # an independently nonnegative coefficient.
        if not absorb or d%2:
            raise ValueError("auxiliary marginal polynomials require even D and absorption")
        poly=-sp.Poly(z**power*ball_marginal(d,steps),r,z)*delta**int(q)*plus
    if criterion=="askey":
        for i in range(n):
            poly=den*poly.diff(r)-(log_derivative+i*den.diff(r))*poly
        return (-1)**n*poly
    if lift:
        # The two-dimensional marginal of a radial positive-definite
        # kernel in R^(q+2) is positive definite on R^q and equals
        # 2*pi*int_r^1 t*f(t)dt. Apply the inverse operation -F'/r
        # before testing the ball mixture in the larger dimension.
        # Infinite mixture density at r=0 is allowed by positive truncation
        # and monotone convergence of the integrated finite profile.
        rr=sp.Poly(r,r,z)
        e=j=0
        operators=[2]*lift+[1]+[2]*((d-1)//2+1+lift)
        for exponent in operators:
            poly=(e*den+rr*(log_derivative+j*den.diff(r)))*poly-rr*den*poly.diff(r)
            e+=exponent
            j+=1
        return poly
    # -dF/dr. Then apply -d/d(r²) k times. Positive denominator
    # 2^k r^(2k) delta^(q+1+k) is removed on the open rectangle.
    poly=log_derivative*poly-den*poly.diff(r)
    rr=sp.Poly(r,r,z)
    for i in range((d-1)//2+1):
        poly=(2*i*den+rr*(log_derivative+(i+1)*den.diff(r)))*poly-rr*den*poly.diff(r)
    return poly


def bernstein_table(poly,nr,nz):
    """Convert power coefficients to the common tensor Bernstein degree."""
    out=[[Q(0) for j in range(nz+1)] for i in range(nr+1)]
    for (a,b),c in poly.terms():
        c=Q(c)
        for i in range(a,nr+1):
            ci=c*Q(math.comb(i,a),math.comb(nr,a))
            for j in range(b,nz+1):
                out[i][j]+=ci*Q(math.comb(j,b),math.comb(nz,b))
    return [c for row in out for c in row]


def split_bernstein(coeffs):
    """De Casteljau half-interval subdivision with exact rational arithmetic."""
    row=list(coeffs)
    left,right=[row[0]],[row[-1]]
    while len(row)>1:
        row=[(x+y)/2 for x,y in zip(row,row[1:])]
        left.append(row[0]);right.append(row[-1])
    return left,right[::-1]


def refined_table(poly,nr,nz,depth):
    base=bernstein_table(poly,nr,nz)
    tabs=[[base[i*(nz+1):(i+1)*(nz+1)] for i in range(nr+1)]]
    for _ in range(depth):
        new=[]
        for tab in tabs:
            lz,rz=zip(*(split_bernstein(row) for row in tab))
            for part in (lz,rz):
                lr,rr=zip(*(split_bernstein(col) for col in zip(*part)))
                new.extend([list(zip(*lr)),list(zip(*rr))])
        tabs=new
    return [v for tab in tabs for row in tab for v in row]


@lru_cache(None)
def optimise(d,a=Q(9,10),kmax=3,criterion="balls",moment_contact=True,endpoint_atom=False,absorb=False,refine=0,lift=0,aux_steps=0):
    n=(d-1)//2+2-int(endpoint_atom)+2*lift
    if lift and (criterion!="balls" or endpoint_atom):
        raise ValueError("dimension lifting uses the smooth endpoint ball criterion")
    if absorb and (endpoint_atom or moment_contact):
        raise ValueError("absorbing the remainder uses nonnegative contact weights and no endpoint atom")
    if endpoint_atom and criterion!="balls":
        raise ValueError("the endpoint atom uses ball kernels")
    # Fix both weights at r=1 through the common factor (1-r)^n.
    polys=[angular_numerator(d,a,n,k,contact,criterion,absorb,lift)
           for contact in (False,True) for k in range(kmax+1)]
    aux=[(step,power) for step in range(1,aux_steps+1) for power in range(3)]
    polys.extend(angular_numerator(d,a,n,0,False,criterion,absorb,lift,shape) for shape in aux)
    nr,nz=(max(p.degree(var) for p in polys) for var in (r,z))
    cols=[refined_table(p,nr,nz,refine) for p in polys]
    rows=list(dict.fromkeys(v for v in zip(*cols) if any(v)))
    angular_row_count=len(rows)
    if endpoint_atom:
        # H=(-F') is order k-1 at the right endpoint. Its final derivative
        # jump contributes a positive atom if the leading coefficient of
        # F there is nonnegative. Require (1-a²z)A(1)-z²B(1)>=0.
        for i in range(3):
            rows.append(tuple([1-a*a*Q(i,2)]*(kmax+1)+[-Q(i==2)]*(kmax+1)))
    # Nonnegative Bernstein coefficients for the contact weight. These
    # constraints ensure the separate scalar remainder has positive sign.
    if moment_contact:
        # The non-angular remainder only needs positive spectral moments:
        # int w0 p^(4+4k) dp. Multiply by their common positive beta
        # denominator to get a polynomial in k >= 0 (including infinity).
        v=d+1+4*r
        moment=[sp.Poly(sp.rf(v+1,i)*sp.rf(v+n+i+2,kmax-i),r) for i in range(kmax+1)]
        for j in range(kmax+1):
            rows.append(tuple([Q(0)]*(kmax+1)+[Q(poly.nth(j)) for poly in moment]))
    else:
        for i in range(kmax+1):
            rows.append(tuple([Q(0)]*(kmax+1)+[
                Q(math.comb(i,k),math.comb(kmax,k)) if i>=k else Q(0)
                for k in range(kmax+1)]))
    normal=[Q(0)]*(kmax+1)+[a**(d-2)*beta_int(d-3+k,n) for k in range(kmax+1)]
    objective=[a**(d-4)*beta_int(d-5+k,n) for k in range(kmax+1)]+[Q(0)]*(kmax+1)
    if aux:
        for i in range(angular_row_count,len(rows)):
            rows[i]+=tuple([Q(0)]*len(aux))
        for i in range(len(aux)):
            rows.append(tuple([Q(0)]*(2*(kmax+1))+[Q(i==j) for j in range(len(aux))]))
        normal.extend([Q(0)]*len(aux)); objective.extend([Q(0)]*len(aux))
    A=np.array(rows,float)
    scale=np.max(np.abs(A),axis=1)
    A/=scale[:,None]
    res=linprog(np.array(objective,float),A_ub=-A,b_ub=np.zeros(len(A)),
                A_eq=np.array([normal],float),b_eq=[1],bounds=(None,None),method="highs",
                options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    if not res.success:
        return None
    active=[i for i,x in enumerate(res.ineqlin.marginals) if x!=0]
    # Recover the exact vertex from dual-active inequalities. Degenerate
    # columns/rows may require supplementing by other numerically tight rows.
    ordered=list(dict.fromkeys(active+np.argsort(abs(A@res.x)).tolist()))
    basis=[normal]
    for i in ordered:
        trial=sp.Matrix([*basis,rows[i]])
        if trial.to_DM().rank()>len(basis):
            basis.append(rows[i])
        if len(basis)==len(normal):
            break
    x=list(map(Q,sp.Matrix(basis).inv(method="DM")*sp.Matrix([1]+[0]*(len(normal)-1))))
    slacks=[sum(v*w for v,w in zip(row,x)) for row in rows]
    if min(slacks)<0:
        return None
    upper=sum(v*w for v,w in zip(x,objective))
    # Normalize witness to small integer coefficients by clearing denominators.
    denom=math.lcm(*(xi.denominator for xi in x))
    integers=[int(denom*xi) for xi in x]
    gcd=math.gcd(*integers)
    integers=[xi//gcd for xi in integers]
    return dict(dimension=d,a=str(a),criterion=criterion,endpoint_atom=endpoint_atom,absorb_remainder=absorb,subdivision_depth=refine,dimension_lifts=lift,order=n,radial_power=d-3,
                gravity_poly=integers[:kmax+1], contact_poly=integers[kmax+1:2*kmax+2],
                positive_marginals=[dict(steps=l,mass_power=j,coefficient=c) for (l,j),c in zip(aux,integers[2*kmax+2:])],
                normalization_integral=str(sum(i*q for i,q in zip(integers,normal))),
                gravity_integral=str(sum(i*q for i,q in zip(integers,objective))),
                g0_upper=str(upper),bernstein_degrees=[int(nr),int(nz)],
                bernstein_angular_min=str(min(slacks[:angular_row_count])*Q(denom,gcd)),
                remainder_test="moment numerator power coefficients" if moment_contact else "contact Bernstein",
                contact_min=str(min(slacks[angular_row_count+3*int(endpoint_atom):angular_row_count+3*int(endpoint_atom)+kmax+1])*Q(denom,gcd)),
                strict_upper=str(upper*(1+Q(1,10**9))),
                strictness="Scale the nonnegative compound dual by (1+10^-9) and add 10^-9 times the g0 kernel, 2, to yield strict positivity on every finite mass and spin.")
