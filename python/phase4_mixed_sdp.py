"""Mixed graviton–massive-state partial-wave bootstrap in the D=4 helicity slice.

The q coefficients of h have the (tu)^2 kinematic factors removed. Before
inserting physical k arc rows, their helicity residues must be transformed
by the same block congruence. Odd k spins are independent positive rays.
"""
import argparse
import json
import math
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

import cvxpy as cp
import mpmath as mp
import numpy as np
import sympy as sy
from scipy.special import eval_jacobi
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "results/phase4_mixed_results.json"
PLOT = ROOT / "plots/phase4_mixed_island.png"


def x_times(v, dimension):
    out = [Q(0)] * (len(v) + 1)
    for j, value in enumerate(v):
        den = 2*j + dimension - 3
        out[j+1] += value * Q(j+dimension-3, den)
        if j:
            out[j-1] += value * Q(j, den)
    return out


def even_product(prefactor, factors, dimension):
    """Gegenbauer expansion of prefactor times a product of (a-b*x²)."""
    v = [Q(prefactor)]
    for a, b in factors:
        xx = x_times(x_times(v, dimension), dimension)
        v = [a*c-b*d for c,d in zip(v+[0,0],xx)]
    assert not any(v[1::2])
    return tuple(v[::2])


@lru_cache(None)
def f_block(n, kind, dimension=4):
    a,b = {"VS": (0,1), "sat": (1,2), "W": (2,4)}[kind]
    if n < a:
        return (Q(0),)*n
    size=n+a-b
    norm=Q((-1)**(n-a+int(kind=="VS")), math.factorial(n-a)*math.factorial(n+b-1))
    half=Q(n,2)
    factors=[((b+i-half)**2,half**2) for i in range(size)]
    if kind=="W":
        norm *= 1+n
        factors.append(((1-half)**2,half**2))
    return even_product(norm,factors,dimension)


@lru_cache(None)
def h_block(n, a=0, b=None):
    """q_n of h_VS, or of (stu)^2 prod Gamma(a-x)/Gamma(b+x)."""
    if not a:
        return tuple(-v for v in f_block(n-1,"VS",8))
    if b is None:
        b=a+1
    assert a+1<=b<=2*a-1
    if n<a:
        return (Q(0),)*(n-1)
    m=n+a-b-1
    norm=Q((-1)**(n-a)*n*n, math.factorial(n-a)*math.factorial(n+b-1))
    half=Q(n-1,2)
    v=even_product(norm,[((b+i-half)**2,half**2) for i in range(m)],8)
    return v+(Q(0),)*(n-1-len(v))


@lru_cache(None)
def gegenbauer(d,j,x):
    if j==0: return Q(1)
    if j==1: return x
    return ((2*j+d-5)*x*gegenbauer(d,j-1,x)-(j-1)*gegenbauer(d,j-2,x))/(j+d-4)


@lru_cache(None)
def jacobi04(deg,x):
    # The Jacobi binomial formula; the normalization at x=1 is one.
    return sum(math.comb(deg,m)*math.comb(deg+4,deg-m)*
               ((x-1)/2)**(deg-m)*((x+1)/2)**m for m in range(deg+1))


def d22(j,x):
    return ((1+x)/2)**2*jacobi04(j-2,x)


def d02_norm_squared(j):
    return Q((j-1)*j*(j+1)*(j+2),64)


def project_k_polynomial(coefficients):
    """Exact helicity projection from full x-polynomial coefficients, ascending.

    The forward-normalized d22 basis itself supplies the (1+x)^2/4
    factor. A polynomial failing this divisibility is not this component.
    """
    x=sy.Symbol("x")
    rem=sy.Poly(sum(sy.Rational(c)*x**i for i,c in enumerate(coefficients)),x)
    quotient,remainder=divmod(4*rem,sy.Poly((1+x)**2,x))
    if not remainder.is_zero:raise ValueError("residue lacks the double backward zero of d22")
    if quotient.is_zero:return {}
    ans={}
    for k in range(quotient.degree(),-1,-1):
        basis=sy.Poly(sy.jacobi(k,0,4,x),x,domain=sy.QQ)
        c=quotient.nth(k)/basis.LC()
        ans[k+2]=Q(c)
        quotient-=basis.mul_ground(c)
    assert quotient.is_zero
    return ans


def project_sampled_k(samples,checkpoints,jmax,digits=75):
    """Independent numerical projection at physical x, with held-out angles.

    The numerical result is a benchmark diagnostic, separate from exact
    polynomial projection and the rational Gram replay.
    """
    if jmax<2 or len(samples)<jmax-1 or not checkpoints:
        raise ValueError("need enough independent angles and held-out samples")
    with mp.workdps(digits):
        cast=lambda x: mp.mpf(str(x.numerator))/x.denominator if isinstance(x,Q) else mp.mpf(x)
        def row(x):
            x=cast(x)
            return [((1+x)/2)**2*mp.jacobi(j-2,0,4,x) for j in range(2,jmax+1)]
        A=mp.matrix([row(x) for x,_ in samples]);y=mp.matrix([cast(v) for _,v in samples])
        c=mp.lu_solve(A,y) if A.rows==A.cols else mp.qr_solve(A,y)[0]
        error=max(abs(mp.fdot(row(x),c)-cast(v)) for x,v in checkpoints)
        return dict(coefficients=[mp.nstr(v,digits-8) for v in c],held_out_error=mp.nstr(error,12))


def h_row(n,j,t):
    u=1-n-t
    return (2*n-1+t)*(t*u)**2*gegenbauer(8,j-2,1+2*t/(n-1))


def f_row(n,j,t):
    return (2*n+t)*gegenbauer(4,j,1+2*t/n)


def k_gravity_weight(n,j,t):
    """Provisional reduced k kernel under the explicitly listed arc hypotheses."""
    x=1+2*n*t/(n-1)**2
    return (2*n+t-2)*jacobi04(j-2,x)/(n-1)**4


def conditional_k_derivation():
    s,t,n=sy.symbols("s t n");u=2-s-t
    E=(1-s*u)**2
    soft_exchange=E*((n-s)**-1+(n-u)**-1)/(n-1)**4
    norm=sy.factor(-sy.residue(soft_exchange,s,n))
    assert sy.factor(norm-(1+n*t/(n-1)**2)**2)==0
    assert sy.factor(sy.limit(soft_exchange/s**2,s,sy.oo)+(2*n+t-2)/(n-1)**4)==0
    for level in range(2,9):
        for j in range(2,2*level-1):
            for transfer in map(Q,["-1/5","-3/7"]):
                U=2-level-transfer
                x=1+2*level*transfer/(level-1)**2
                assert k_gravity_weight(level,j,transfer)==(2*level+transfer-2)*d22(j,x)/(1-level*U)**2
    return dict(hypotheses=["The physical helicity component is s/u-even.",
                       "Its backward double zero removes both possible poles in K=k/(1-su)^2.",
                       "K is o(s^-2) at fixed negative t; the dispersion contour vanishes.",
                       "Only the s=0 and s=1 light poles contribute, with physical residues R=-Res k."],
                heavy_weight="(2n+t-2) P_(J-2)^(0,4)(1+2nt/(n-1)^2)/(n-1)^4",
                rhs="-(t-2)*R0_k(t)-R1_k(t)/t",
                derivation="Apply the superconvergent contour of (2s+t-2)K ds, pairing the s and u poles. The backward kinematic factor equals 1 at s=0 and t² at s=1.",
                homogeneous_weak_Regge_example="Delta k=(1-su)^2[(n-s)^(-1)+(n-u)^(-1)]/(n-1)^4 is s/u-even, changes no light or graviton pole and adds exactly one positive J=2 heavy wave. It is O(s²) with a generically nonzero s² coefficient and O(t²) at fixed s. Thus merely imposing the weak Regge bound allows arbitrary positive additions in these blocks.",
                scope="Conditional on the helicity and high-energy hypotheses. The displayed row has not been imposed as a physical upper bound.")


def rf(x,n):
    return math.prod(x+i for i in range(n))


def tails(n,t):
    f = -Q(1,t)*(rf(1+t,n)/math.factorial(n))**2
    h = n*n/(1+t)*(rf(t,n+1)/math.factorial(n))**2
    return f,h


def target(n,family,parameter):
    base=f_block(n,"VS")
    delta=f_block(n,"sat" if family=="sat1" else "W")
    sign=-1 if family=="sat1" else 1
    return tuple(x+sign*parameter*y for x,y in zip(base,delta))


def target_f_tail(N,t,family,p):
    """Exact f graviton remainder, including the satellite or W deformation."""
    n=N+1
    if family=="sat1":
        residue=rf(2+t,n-1)*rf(t,n-1)/(
            math.factorial(n-1)*math.factorial(n+1))
        boundary=(n*n-1)*residue/t
        sign=-1
    else:
        # W multiplies V_24 by (1+n)(1+t)(1-n-t).
        residue=rf(4+t,n-2)*rf(t-1,n-2)/(
            math.factorial(n-2)*math.factorial(n+3))
        polynomial=-(t+1)*(n*n*(t-1)+n*(t-1)**2+6)/(t*(t-1))
        boundary=(n-2)*(n+3)*polynomial*residue
        sign=1
    return tails(N,t)[0]-sign*p*boundary


def homogeneous_boundary(n,t,a):
    """Rational discrete antiderivative for the EP moment of H_a."""
    if n<=a:return Q(0)
    co=[((t-1)**2-a*a)*(t*t-t-2*a*a)/(t*(t-1)*(t+1)),
        -2*(t-2)*(t*t-t-a*a)/(t*(t+1)),
        (2*a*a+t**3-6*t*t+6*t)/(t*(t+1)),2*(t-2)/(t+1),1/(t+1)]
    polynomial=sum(v*n**i for i,v in enumerate(co))
    prod=rf(t+1-a,n-2)*rf(t+1+a,n-2)
    return ((-1)**a*t*t*(n*n-a*a)*polynomial*prod/
            (math.factorial(n-a)*math.factorial(n+a)))


def homogeneous_proof():
    n,t,a=sy.symbols("n t a")
    P=(((t-1)**2-a*a)*(t*t-t-2*a*a)/(t*(t-1)*(t+1))
       -2*(t-2)*(t*t-t-a*a)*n/(t*(t+1))
       +(2*a*a+t**3-6*t*t+6*t)*n*n/(t*(t+1))
       +2*(t-2)*n**3/(t+1)+n**4/(t+1))
    identity=P.subs(n,n+1)*((n+t-1)**2-a*a)-P*(n*n-a*a)
    assert sy.cancel(identity-(2*n+t-1)*n*n*(n+t-1)**2)==0
    for a0 in (2,3,4,5):
        for t0 in map(Q,["-8/5","-47/20","-31/10","-2","-3"]):
            for lev in range(a0,15):
                moment=sum(h_row(lev,2*i+2,t0)*c for i,c in enumerate(h_block(lev,a0)))
                assert moment==homogeneous_boundary(lev+1,t0,a0)-homogeneous_boundary(lev,t0,a0)
    return dict(polynomial=str(P),identity="P(n+1)*((n+t-1)^2-a^2)-P(n)*(n^2-a^2)=(2n+t-1)*n^2*(n+t-1)^2",
                boundary="D_n=(-1)^a t² (n²-a²) P(n) (t+1-a)_(n-2) (t+1+a)_(n-2) / ((n-a)! (n+a)!). D_a=0. The sum through N equals D_(N+1). For real t<-1 the boundary is O(n^(2t+2)) and vanishes; at integer t the products terminate. This proves the homogeneous EP arc for every integer a>=2, including both leading witnesses.")


def exact_checks(N):
    ftests=[];htests=[];homogeneous=[]
    for t in map(Q,["-1/2","-1/3","-3/4"]):
        partial=sum(f_row(n,2*i,t)*r for n in range(1,N+1) for i,r in enumerate(f_block(n,"VS")))
        tail=tails(N,t)[0]
        assert partial+tail==-1/t
        ftests.append(dict(t=str(t),levels=N,tail=str(tail),rhs=str(-1/t)))
    for t in map(Q,["-2","-3","-4","-8","-8/5","-47/20","-31/10"]):
        partial=sum(h_row(n,2*i+2,t)*c for n in range(2,N+1) for i,c in enumerate(h_block(n)))
        tail=tails(N,t)[1]
        assert partial+tail==t*t*(1+t)
        htests.append(dict(t=str(t),levels=N,tail=str(tail),rhs=str(t*t*(1+t))))
    deform_arcs=[]
    for fam,par in [("sat1",Q(1)),("K3",Q(1)),("K3",-Q(133,94))]:
        for tr in map(Q,["-1/2","-1/3","-3/4"]):
            partial=sum(f_row(lev,2*i,tr)*v for lev in range(1,N+1) for i,v in enumerate(target(lev,fam,par)))
            rem=target_f_tail(N,tr,fam,par)
            assert partial+rem==-1/tr
            deform_arcs.append(dict(family=fam,parameter=str(par),t=str(tr),tail=str(rem)))
    for a in range(2,6):
        for k in range(2,9):
            t=Q(-k);end=k+a+1
            moment=sum(h_row(n,2*i+2,t)*c for n in range(2,end+1)
                       for i,c in enumerate(h_block(n,a)))
            assert moment==0
            homogeneous.append([a,k])
    x=Q(2,7)
    for j in range(2,21):
        assert abs(float(d22(j,x))-((1+float(x))/2)**2*eval_jacobi(j-2,0,4,float(x)))<1e-13
        assert abs(float(gegenbauer(8,j-2,x))-eval_jacobi(j-2,2,2,float(x))/math.comb(j,2))<1e-13
        z=sy.symbols('z')
        d2=sy.diff(sy.legendre(j,z),z,2).subs(z,sy.Rational(x))
        assert Q(d2*d2)*Q(math.factorial(j-2),math.factorial(j+2))==d02_norm_squared(j)*gegenbauer(8,j-2,x)**2
    from sympy import Poly
    xx=sy.Symbol("x")
    for level in range(2,8):
        known={j:Q((-1)**j,j+3) for j in range(2,2*level-1)}
        poly=Poly(sum(sy.Rational(w)*sy.jacobi(j-2,0,4,xx)
                      for j,w in known.items())*((1+xx)/2)**2,xx)
        assert project_k_polynomial(list(reversed(poly.all_coeffs())))==known
    return dict(f_arcs=ftests,target_gravity_arcs=deform_arcs,h_equivalence_principle=htests,homogeneous_integer_t=homogeneous,
                all_level_homogeneous_EP=homogeneous_proof(),
                angular_checks="Legendre d00, associated Legendre d02, and d22 versus independent scalar and Jacobi evaluations for J=2..20.",
                tail_identity="For VS, writing a_n=[(t)_n/(n-1)!]^2, B_n=(n-1)^2 a_n/(1+t) gives B_(n+1)-B_n=(2n-1+t)a_n. The tail of the h arc through N is B_(N+1).")


@lru_cache(None)
def branch_legendre(d,j):
    """Positive spherical restriction coefficients P^D_j=sum_l B_jl P^4_l."""
    if j==0:return (Q(1),)
    if j==1:return (Q(0),Q(1))
    high=x_times(branch_legendre(d,j-1),4)
    low=branch_legendre(d,j-2)+(Q(0),Q(0))
    out=tuple(((2*j+d-5)*a-(j-1)*b)/(j+d-4) for a,b in zip(high,low))
    assert min(out)>=0 and sum(out)==1
    return out


class MixedCone:
    """Finite spectral system. Input rows MUST carry the actual omitted tail.

    Even spins J>=2 use normalized f,c,k coordinates, where c is the
    coefficient of q. The k diagonal is in the matching q congruence.
    The additional nonnegative odd-spin k variables implement the physical
    helicity channel for distinguishable external particles.
    """
    def __init__(self,N):
        self.N=N
        self.f_slots=[(n,j) for n in range(1,N+1) for j in range(0,2*n,2)]
        self.slots=[p for p in self.f_slots if p[1]>=2]
        self.odd=[(n,j) for n in range(2,N+1) for j in range(3,2*n-1,2)]
        self.index={key:i for i,key in enumerate(self.f_slots)}
        self.fscale=[f_block(n,"VS")[j//2] for n,j in self.f_slots]
        self.hscale=[h_block(n)[j//2-1] for n,j in self.slots]
        self.kscale=[h*h/self.fscale[self.index[p]] for h,p in zip(self.hscale,self.slots)]
        self.f=cp.Variable(len(self.f_slots),nonneg=True)
        self.h=cp.Variable(len(self.slots))
        self.k=cp.Variable(len(self.slots),nonneg=True)
        self.ko=cp.Variable(len(self.odd),nonneg=True) if self.odd else None
        selected=self.f[[self.index[p] for p in self.slots]]
        self.constraints=[cp.SOC(selected+self.k,cp.vstack([2*self.h,selected-self.k]),axis=0)]

    def restrict_f(self,dimension):
        """Enforce positive D-dimensional diagonal densities before helicity restriction."""
        if dimension==4:return self.f
        if dimension<4:raise ValueError("D must be at least four")
        from scipy.sparse import coo_matrix
        rows=[];cols=[];data=[]
        native=cp.Variable(len(self.f_slots),nonneg=True)
        for col,(n,j) in enumerate(self.f_slots):
            ref=f_block(n,"VS",dimension)[j//2]
            for l,b in enumerate(branch_legendre(dimension,j)):
                if not b:continue
                row=self.index[n,l]
                rows.append(row);cols.append(col);data.append(float(ref*b/self.fscale[row]))
        restriction=coo_matrix((data,(rows,cols)),shape=(len(self.f_slots),len(self.f_slots))).tocsr()
        assert max(abs(restriction@np.ones(len(self.f_slots))-1))<1e-12
        self.constraints.append(self.f==restriction@native)
        return native

    def arc(self,coeff,variables,rhs):
        a=np.asarray(list(map(float,coeff)));b=float(rhs);scale=max(abs(a).max(),abs(b),1e-50)
        self.constraints.append((a/scale)@variables==b/scale)

    def add_f_arc(self,t,tail):
        self.arc([f_row(n,j,t)*s for (n,j),s in zip(self.f_slots,self.fscale)],self.f,-1/t-tail)

    def add_h_arc(self,t,tail):
        self.arc([h_row(n,j,t)*s for (n,j),s in zip(self.slots,self.hscale)],self.h,t*t*(1+t)-tail)

    def add_k_arc(self,even,odd,rhs,tail):
        """Coefficient rows in the q-congruent k normalization; include odd J."""
        if len(even)!=len(self.slots) or len(odd)!=len(self.odd):
            raise ValueError("wrong number of diagonal coefficients")
        a=np.array([float(x*s) for x,s in zip(even,self.kscale)])
        b=np.array(list(map(float,odd)));v=float(rhs-tail)
        scale=max(np.max(abs(a)),np.max(abs(b),initial=0),abs(v),1e-50)
        expr=(a/scale)@self.k
        if len(b):expr+=(b/scale)@self.ko
        self.constraints.append(expr==v/scale)

    def solve(self):
        # Diagnostic epigraph; never a physical upper limit on a diagonal.
        budget=cp.Variable(nonneg=True)
        prob=cp.Problem(cp.Minimize(budget),self.constraints+[self.k<=budget])
        try:
            prob.solve(solver="CLARABEL",tol_gap_abs=1e-9,tol_feas=1e-9,tol_gap_rel=1e-9)
        except cp.error.SolverError:
            prob.solve(solver="SCS",eps=2e-7,max_iters=20000)
        if prob.status not in ("optimal","optimal_inaccurate"): return dict(status=prob.status)
        return dict(status=prob.status,relative_diagonal_budget=float(budget.value),
                    max_scaled_constraint_residual=max(float(np.max(v.violation())) for v in prob.constraints))


def h_candidate(n,eps):
    return tuple(v+eps*(3*x+2*y) for v,x,y in zip(h_block(n),h_block(n,2),h_block(n,3)))


def leading_proof():
    n,x=sy.symbols("n x");r=n*(n-1)/((n+1)*(n+2))
    L=sy.factor(1-3*r+2*r*(n-2)/(n+3))
    gap=sy.factor(1/(n+1)-L**2);num=sy.fraction(gap)[0]
    assert sy.expand(num.subs(n,x+2)-(x**3*(x*x-15*x+175)+1083*x*x+1480*x+300))==0
    for level in range(2,25):
        assert h_candidate(level,Q(1))[-1]/h_block(level)[-1]==Q(L.subs(n,level))
        assert target(level,"sat1",Q(1))[-1]/f_block(level,"VS")[-1]==Q(1,level+1)
    # At the D=4 negative K3 endpoint the f(4,4) block vanishes.
    assert target(4,"K3",-Q(133,94))[2]==0
    assert h_block(4)[1]-h_block(4,2)[1]/4==0
    assert Q(9,16)<Q(133,94)*Q(3,5)
    return dict(sat1_negative="For -3/4<=epsilon<0 choose h=h_VS. Since n/(n+1)>=2/3, 1-epsilon*n/(n+1) exceeds both 1 and the physical lambda1²=1-epsilon/2. The spin-zero endpoint is absent from the mixed channel.",k3_negative="At c=-133/94, h=h_VS-H2/4 cancels q(4,4) exactly. Its leading squared ratio is (1+r2/4)^2 <= 1+9 r2/16. The available f ratio is 1+(133/94) r2*(n+1)/(n+3), strictly larger since (n+1)/(n+3)>=3/5. Interpolation with string covers the whole negative segment.",
                mixed_amplitude="h_VS + epsilon (3 H_2 + 2 H_3), H_a=(stu)^2 prod Gamma(a-x)/Gamma(a+1+x)",
                leading_h_ratio_at_one=str(L),gap_at_one=str(gap),
                sign="At x=n-2>=0 the numerator equals x³[(x-15/2)²+475/4]+1083x²+1480x+300. The denominator is positive.",
                extension="Convexity of the square proves the leading block PSD for 0<=epsilon<=1 with k_lead=k_lead^VS; determinant is positive for epsilon>0. The different low-level k poles remain to be matched.",
                k3="For 0<=c<=1, h_VS+c H_2 obeys the leading constraint with string k_lead as in mixed_system §5.")


def target_tests(N):
    result=[]
    for family,values in (("sat1",["-3/4","-3/16","0","1/4","1/2","3/4","1"]),("K3",["-133/94","-1/4","0","1/2","1"])):
        for value in values:
            p=Q(value);engine=MixedCone(N)
            f=[target(n,family,p)[j//2] for n,j in engine.f_slots]
            assert min(f)>=0
            engine.constraints.append(engine.f==np.array([float(a/b) for a,b in zip(f,engine.fscale)]))
            for t in map(Q,["-1/2","-1/3","-3/4"]):
                # For a fixed explicit amplitude the high-level part of the
                # gravity sum is fixed independently of the mixed problem.
                part=sum(f_row(n,j,t)*v for (n,j),v in zip(engine.f_slots,f))
                tail=target_f_tail(N,t,family,p)
                assert part+tail==-1/t
                engine.add_f_arc(t,tail)
            for k in range(2,min(N,7)+1): engine.add_h_arc(Q(-k),Q(0))
            result.append(dict(family=family,parameter=value,**engine.solve()))
    return result


def calibrate(blocks, diagonals, expected_tail_rows):
    """Replay a proposed string in physical helicity units.

    blocks carry (n,J,rho_f,|c_phys|²); diagonals carry physical d22
    coefficients including the independent odd-spin rays. The third input
    consists of independently derived arc triples (finite sum, tail, RHS).
    """
    if not blocks or diagonals is None or not expected_tail_rows:
        return dict(status="awaiting physical k benchmark and dispersion rows",
                    benchmark_passed=False)
    leading=[];sub=[];fail=[]
    for (n,j),k in diagonals.items():
        if k<0: fail.append([n,j,"negative k"])
    for n,j,f,c2 in blocks:
        k=diagonals[n,j];det=f*k-c2
        if f<0 or c2<0:fail.append([n,j,"invalid f or off-diagonal square"])
        if det<0 or (j==2*n-2 and det!=0):
            fail.append([n,j,"Gram determinant or leading equality"])
        (leading if j==2*n-2 else sub).append(det)
    arc_ok=all(part+tail==rhs for part,tail,rhs in expected_tail_rows)
    return dict(status="passed" if not fail and arc_ok else "failed",
                benchmark_passed=bool(not fail and arc_ok),
                leading_blocks=len(leading),subleading_blocks=len(sub),failures=fail,arc_check=arc_ok,
                strict_interior=False)


def physical_slice(N, benchmark, family=None, parameter=Q(0), lambda_squared=Q(1)):
    """Run physical rows on a FIXED exterior-tail and lambda1 slice.

    The benchmark contains normalized physical k residue polynomials in x,
    the exact per-block multiplier c_phys²/q² at string lambda1²=1, and
    physical dispersion rows. Low terms in a row are rhs0+lambda1²*rhs1;
    the supplied tail must match the particular exterior spectrum. No
    finite-slice failure is an exclusion of amplitudes with varying tails.
    """
    engine=MixedCone(N)
    engine.restrict_f(benchmark.get("dimension",4))
    diagonals={}
    for n in range(2,N+1):
        for j,v in project_k_polynomial(benchmark["polynomials"][n]).items():
            if j>2*n-2 and v:
                raise ValueError("benchmark has k-only rays beyond this slice's spin cutoff")
            diagonals[n,j]=v
        for j in range(2,2*n-1):
            diagonals.setdefault((n,j),Q(0))
    convert=benchmark["q_to_physical_squared"]
    blocks=[(n,j,f_block(n,"VS")[j//2],h_block(n)[j//2-1]**2*convert[n,j])
            for n,j in engine.slots]
    arcs=[]
    for row in benchmark["arcs"]:
        total=sum(v*diagonals[n,j] for (n,j),v in row["weights"].items())
        arcs.append((total,row["string_tail"],row["rhs0"]+row["rhs1"]))
    gate=calibrate(blocks,diagonals,arcs)
    if not gate["benchmark_passed"]:return dict(gate=gate)
    if lambda_squared<=0:raise ValueError("external X1 requires positive lambda1 squared")
    if family is not None:
        spec=[target(n,family,parameter)[j//2] for n,j in engine.f_slots]
        if spec[0]!=lambda_squared:raise ValueError("lambda1² mismatches f level 1")
        engine.constraints.append(engine.f==np.array([float(v/s) for v,s in zip(spec,engine.fscale)]))
    else:
        engine.constraints.append(engine.f[0]==float(lambda_squared/engine.fscale[0]))
    for t,tail in benchmark["f_tails"].items():engine.add_f_arc(t,tail)
    for t,tail in benchmark["h_tails"].items():engine.add_h_arc(t,tail)
    for row in benchmark["arcs"]:
        even=[row["weights"].get(p,0)*lambda_squared*convert[p] for p in engine.slots]
        odd=[row["weights"].get(p,0) for p in engine.odd]
        engine.add_k_arc(even,odd,row["rhs0"]+lambda_squared*row["rhs1"],row["slice_tail"])
    result=dict(gate=gate,finite_diagonal_fit=engine.solve())
    if family is None:
        if "forward_null_tails" not in benchmark or "eft_tails" not in benchmark:
            raise ValueError("free-f optimization requires explicit forward-null and EFT tails")
        from phase2_coupled_bootstrap import circular_terms
        terms,names=circular_terms(4,benchmark["null_degree"])
        for (ex,poly),name in zip(terms[4:],names):
            row=[2*v*sum(Q(c)*(j*(j+1))**k for k,c in enumerate(poly))/n**(ex+1)
                 for (n,j),v in zip(engine.f_slots,engine.fscale)]
            engine.arc(row,engine.f,-benchmark["forward_null_tails"][name])
        c0=np.array([float(2*v/n) for (n,j),v in zip(engine.f_slots,engine.fscale)])
        c3=np.array([float(v*(3-2*j*(j+1))/n**4) for (n,j),v in zip(engine.f_slots,engine.fscale)])
        g0=c0@engine.f+float(benchmark["eft_tails"][0])
        g3=c3@engine.f+float(benchmark["eft_tails"][1])
        prob=cp.Problem(cp.Maximize(g0),engine.constraints)
        prob.solve(solver="CLARABEL")
        result["conditional_max_g0"]=dict(status=prob.status,value=prob.value)
        # Dinkelbach iterations maximize the ratio of positive affine
        # spectral moments using convex conic subproblems at fixed ratio.
        ratio=cp.Parameter(value=1.2)
        opt=cp.Problem(cp.Maximize(g3-ratio*g0),engine.constraints)
        converged=False
        for _ in range(35):
            opt.solve(solver="CLARABEL")
            if opt.status not in ("optimal","optimal_inaccurate") or g0.value<=0:break
            val=float(g3.value/g0.value)
            if abs(val-ratio.value)<1e-9:
                converged=True;break
            ratio.value=val
        result["conditional_max_ratio"]=dict(status=opt.status,converged=converged,
                                               value=val if converged else None)
    return result


def finite_completion(N):
    """Exact finite feasibility with a free reduced diagonal and explicit h."""
    records=[]
    for family,p in [("sat1",Q(1)),("sat1",Q(-3,4)),("K3",Q(1)),("K3",Q(-133,94))]:
        largest=(Q(0),None);pivots=[]
        for n in range(2,N+1):
            r=target(n,family,p)
            h=h_candidate(n,max(p,0)) if family=="sat1" else tuple(v+(Q(-1,4) if p<0 else p)*w for v,w in zip(h_block(n),h_block(n,2)))
            for i,c in enumerate(h):
                j=2*(i+1);f=r[i+1];vs=f_block(n,"VS")[i+1];hv=h_block(n)[i]
                assert f>=0 and (f>0 or c==0)
                k=c*c/f if f else Q(0)
                assert f*k-c*c==0
                ratio=k/(hv*hv/vs)
                if ratio>largest[0]: largest=(ratio,[n,j])
                if n<=4:pivots.append(dict(n=n,J=j,rho_f=str(f),q=str(c),reduced_k=str(k)))
        records.append(dict(family=family,parameter=str(p),cutoff=N,exact_even_blocks=N*(N-1)//2,
                            mixed_ansatz=(("h_VS + 3H_2 + 2H_3" if p>0 else "h_VS") if family=="sat1" else ("h_VS - H_2/4" if p<0 else "h_VS + H_2")),
                            maximum_relative_diagonal_required=str(largest[0]),maximum_at=largest[1],
                            low_lying_blocks=pivots))
    return records


def free_slice(N, degree=6,dimension=4,angles=()):
    """Optimize both EFT objectives on a finite slice with a frozen VS tail.

    Nulls act on nu=2 rho_f/n. Resolving the ratio uses a single
    Charnes-Cooper transformation, with the same frozen high-level EFT tail.
    """
    from phase2_coupled_bootstrap import circular_terms
    slots=[(n,j) for n in range(1,N+1) for j in range(0,2*n,2)]
    ref=[f_block(n,"VS",dimension)[j//2] for n,j in slots]
    values=lambda row: np.asarray([float(v) for v in row])
    zeta=float(mp.zeta(3))
    cols=[Q(2,n)*v for (n,j),v in zip(slots,ref)]
    g0=values(cols)
    g3=values((3-Q(4*j*(j+dimension-3),dimension-2))/n**4*v for (n,j),v in zip(slots,ref))
    offset0=2*zeta-sum(g0);offset3=2*zeta*zeta-sum(g3)
    rows=[]
    for t in map(Q,["-1/8","-1/4","-1/2","-2/3","-3/4","-7/8"]):
        row=[(2*n+t)*gegenbauer(dimension,j,1+2*t/n)*v for (n,j),v in zip(slots,ref)]
        assert sum(row)==-1/t-tails(N,t)[0]
        rows.append(row)
    terms,names=circular_terms(dimension,degree)
    for exponent,poly in terms[4:]:
        rows.append([v*sum(Q(c)*(j*(j+dimension-3))**k for k,c in enumerate(poly))/n**exponent
                     for (n,j),v in zip(slots,cols)])
    # Bound variables are the actual rho, expressed in order-one units;
    # scaling by VS at very high J can otherwise hide columns from HiGHS.
    M=np.array([[float(v/r) for v,r in zip(row,ref)] for row in rows])
    b=values(sum(row) for row in rows)
    scale=np.maximum(np.max(abs(M),axis=1),abs(b));M=M/scale[:,None];b=b/scale
    a0=g0/values(ref);a3=g3/values(ref)
    out=[]
    for target_name in (list(angles) or ["g0","g3_over_g0"]):
        if isinstance(target_name,float):
            fit=linprog(-np.cos(target_name)*a0-np.sin(target_name)*a3,A_eq=M,b_eq=b,method="highs")
        elif target_name=="g0":
            fit=linprog(-a0,A_eq=M,b_eq=b,method="highs")
        else:
            A=np.vstack([np.c_[M,-b],np.r_[a0,offset0]])
            fit=linprog(-np.r_[a3,offset3],A_eq=A,b_eq=np.r_[b*0,1],method="highs")
        if not fit.success:
            out.append(dict(objective=target_name,status=fit.message));continue
        w=fit.x[:-1]/fit.x[-1] if target_name=="g3_over_g0" else fit.x
        g=lambda w: (float(a0@w+offset0),float(a3@w+offset3))
        v0,v3=g(w);delta=1e-5;wt=(1-delta)*w+delta*values(ref)
        m0,m3=g(wt)
        assert np.min(wt)>0 and np.max(abs(M@wt-b))<5e-7
        # On this slice h=h_VS, k=q²/rho is positive wherever q is nonzero.
        # Its normalized diagonal inflation is rho_VS/rho, at most 1/delta.
        mixed={p:0.0 for p in slots if p[1]>=2}
        for (n,j),v in zip(slots,wt):
            for l,beta in enumerate(branch_legendre(dimension,j)):
                if l>=2 and beta:mixed[n,l]+=v*float(beta)
        inflation=max(float(f_block(n,"VS")[j//2])/v for (n,j),v in mixed.items())
        out.append(dict(objective=target_name,status="optimal",
            scalar_coordinates=[v0,v3],candidate_coordinates=[m0,m3],
            scalar_finite=(math.cos(target_name)*v0+math.sin(target_name)*v3 if isinstance(target_name,float) else v0 if target_name=="g0" else v3/v0),
            mixed_feasible=(math.cos(target_name)*m0+math.sin(target_name)*m3 if isinstance(target_name,float) else m0 if target_name=="g0" else m3/m0),
            vs_fraction=delta,maximum_reduced_diagonal_ratio=float(inflation),
            finite_native_rho=list(map(float,wt)),mass1_residue=float(wt[0]),
            equality_residual=float(max(abs(M@wt-b)))))
    return dict(dimension=dimension,levels=N,null_degree=degree,forward_nulls=names,
                scope="Fixed integer masses through N; exact VS reference tails for six f graviton arcs, forward crossing nulls, both EFT objectives and h. The reduced k diagonal is unrestricted. These finite-slice values are diagnostics.",results=out)


def positive_diagonal_minimum(rows,rhs,diagonal_f,weights):
    """Eliminate c,k exactly when a positive linear k budget is available.

    A c=b,  c_i²<=f_i k_i. Rows and weights must refer to the same
    congruence and their omitted tails must be treated explicitly.
    """
    A=sy.Matrix(rows);b=sy.Matrix(rhs)
    if A.cols!=len(diagonal_f) or A.cols!=len(weights) or any(v<=0 for v in weights):
        raise ValueError("the positive k row must cover every block")
    if min(diagonal_f)<0:raise ValueError("negative fixed diagonal")
    inv_metric=sy.diag(*[sy.Rational(f)/sy.Rational(v) for f,v in zip(diagonal_f,weights)])
    G=A*inv_metric*A.T
    try:
        y,parameters=G.gauss_jordan_solve(b)
    except ValueError:
        return dict(feasible=False)
    y=y.subs({a:0 for a in parameters})
    c=inv_metric*A.T*y
    k=[Q(u*u)/f if f else Q(0) for u,f in zip(c,diagonal_f)]
    cost=sum(a*v for a,v in zip(k,weights))
    assert A*c==b and cost==Q((b.T*y)[0])
    return dict(feasible=True,minimum=str(cost),dual=list(map(str,y)),
                mixed=list(map(str,c)),reduced_diagonal=list(map(str,k)))


def annular_controls():
    """An independent synthetic PSD unit test for interior and boundary handling."""
    n=5;engine=MixedCone(n)
    engine.constraints.extend([engine.f==1,engine.h==1])
    # Synthetic reference normalizes all even k and odd k to one.
    even=[1/s for s in engine.kscale];odds=[Q(1)]*len(engine.odd)
    engine.constraints.append(engine.ko==1)
    engine.add_k_arc(even,odds,len(even)+len(odds),Q(0))
    engine.restrict_f(10)
    numeric=engine.solve()
    assert abs(numeric["relative_diagonal_budget"]-1)<1e-6
    slots=[(2,2,Q(1),Q(1)),(3,2,Q(1),Q(1)),(3,4,Q(1),Q(1))]
    rng={(2,2):Q(1),(3,2):Q(2),(3,3):Q(1),(3,4):Q(1)}
    assert calibrate(slots,rng,[(Q(5),Q(1),Q(6))])["benchmark_passed"]
    assert not calibrate(slots,rng,[(Q(5),Q(1),Q(7))])["benchmark_passed"]
    rng[3,4]=Q(9,10)
    assert not calibrate(slots,rng,[(Q(5),Q(1),Q(6))])["benchmark_passed"]
    x=sy.Symbol("x");polys={};weights={};alpha={};rhs=Q(0)
    for level in range(2,n+1):
        poly=0
        for j in range(2,2*level-1):
            key=(level,j);weights[key]=Q(1)
            if j%2:
                k=Q(1,level)
            else:
                f=f_block(level,"VS")[j//2];h=h_block(level)[j//2-1]
                alpha[key]=Q(2*level+1,j+7)
                k=h*h*alpha[key]/f*(1 if j==2*level-2 else 2)
            poly+=sy.Rational(k)*sy.jacobi(j-2,0,4,x)*((1+x)/2)**2
            rhs+=k
        polys[level]=list(reversed(sy.Poly(poly,x).all_coeffs()))
    fixture=dict(polynomials=polys,q_to_physical_squared=alpha,
                 arcs=[dict(weights=weights,string_tail=Q(0),slice_tail=Q(0),rhs0=rhs,rhs1=Q(0))],
                 f_tails={t:tails(n,t)[0] for t in [Q(-1,2),Q(-3,4)]},
                 h_tails={t:tails(n,t)[1] for t in [Q(-2),Q(-3)]})
    test=physical_slice(n,fixture,"sat1",Q(0))
    assert test["gate"]["benchmark_passed"]
    assert test["finite_diagonal_fit"]["status"] in ("optimal","optimal_inaccurate")
    numeric["synthetic_integration"]=test
    known={2:Q(4,7),3:Q(2,9),4:Q(8,13)}
    val=lambda x:sum(v*d22(j,x) for j,v in known.items())
    pts=[Q(-2,3),Q(1,7),Q(5,6)];hold=[Q(-1,3),Q(2,3)]
    interp=project_sampled_k([(x,val(x)) for x in pts],[(x,val(x)) for x in hold],4)
    assert mp.mpf(interp["held_out_error"])<mp.mpf("1e-65")
    numeric["independent_angular_interpolation"]=interp
    demo=positive_diagonal_minimum([[1,2,1],[3,1,0]],[2,3],[Q(1),Q(2),Q(0)],[Q(3),Q(1),Q(4)])
    assert demo["feasible"] and Q(demo["minimum"])==Q(21,10)
    numeric["exact_positive_budget_replay"]=demo
    return numeric


def check_string_inside_scalar_polygon(faces):
    from scipy.spatial import ConvexHull
    points=[row["scalar"] for row in faces]
    indices=ConvexHull(points).vertices.tolist()
    with mp.workdps(55):
        z=mp.zeta(3)
        for a,b in zip(indices,indices[1:]+indices[:1]):
            x,y=map(lambda v:mp.mpf(str(v)),points[a])
            u,v=map(lambda v:mp.mpf(str(v)),points[b])
            assert (u-x)*(2*z*z-y)-(v-y)*(2*z-x)>0


def plot(data):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from scipy.spatial import ConvexHull
    fig=plt.figure(figsize=(10,7.8),layout="constrained")
    grid=fig.add_gridspec(2,2,height_ratios=(1.55,1))
    island=fig.add_subplot(grid[0,0])
    string=fig.add_subplot(grid[0,1])
    paths=fig.add_subplot(grid[1,:])
    mesh=data["D10_island"]["faces"]
    points=np.array([v["scalar"] for v in mesh])
    q=points[ConvexHull(points).vertices]
    island.fill(q[:,0],q[:,1],color="#c8dfde",label="Hull of scalar support points")
    valid=[v["mixed_point"] for v in mesh if v["status"] in ("optimal","optimal_inaccurate")
           and v["original_k_rows_residual"]<1e-7 and v["max_scaled_constraint_residual"]<1e-6]
    q=np.array(valid)
    island.scatter(q[:,0],q[:,1],s=14,color="#206766",label="Mixed feasible points")
    z=float(mp.zeta(3))
    island.scatter(2*z,2*z*z,s=75,marker="*",color="#794c7c",label="Virasoro–Shapiro")
    island.set(xlabel=r"$g_0$",ylabel=r"$g_3$",title="D=10 scalar spectrum with 4D helicities")
    island.legend(frameon=False,fontsize=8)
    sigma=data["string_gate"]["string_slacks"]
    for offset,color in [(0,"#246e86"),(2,"#499387"),(4,"#875384"),(6,"#bb713f")]:
        rows=[(v["n"],float(Q(v["sigma"]))) for v in sigma if v["J"]==2*v["n"]-2-offset]
        string.plot(*zip(*rows),color=color,label=fr"$J=2n-{2+offset}$")
    string.set(xlabel=r"Mass level $n$",ylabel=r"$|c|^2/(\rho_f\rho_k)$",
               title="String benchmark by spin",ylim=(-.04,1.05))
    string.legend(frameon=False,fontsize=8,ncol=2)
    for y,path in enumerate(data["exact_parameter_paths"]):
        family=path["family"];lo,hi=map(lambda x:float(Q(x)),path["range"])
        paths.plot([lo,hi],[y+.09]*2,lw=5,color="#286c80",solid_capstyle="butt",
                   label="Exact 18-level moment witnesses" if y==0 else None)
        coords=[float(Q(q["parameter"])) for q in data["meromorphic_triples"]["candidates"] if q["family"]==family]
        if family=="K3":
            paths.plot([min(coords),max(coords)],[y-.09]*2,color="#b97840",lw=2,
                       label="Intervals with meromorphic companions")
        elif "sat1_interpolation" in data["meromorphic_triples"]:
            span=[float(Q(v)) for v in data["meromorphic_triples"]["sat1_interpolation"]["range"]]
            paths.plot(span,[y-.09]*2,color="#b97840",lw=2)
        paths.scatter(coords,[y-.09]*len(coords),color="#a45d30",edgecolor="white",lw=.6,
                      s=55,zorder=4,label="Meromorphic triples, every spin to level 80" if y==0 else None)
        relaxed=[float(Q(q["parameter"])) for q in data["free_spin4_threshold"]["endpoint_tests"]
                 if q["family"]==family]
        paths.scatter(relaxed,[y+.09]*len(relaxed),marker="D",s=42,facecolors="white",edgecolors="#195463",
                      zorder=5,label=r"Endpoints rechecked with free $c_4\geq0$" if y==0 else None)
    paths.axvline(0,color=".56",lw=.8,ls=":")
    paths.set(yticks=[0,1],yticklabels=[r"$f_{\rm sat1}(\epsilon)$",r"$f_{K3}(c)$"],
              xlabel="Deformation parameter",ylim=(-.52,1.54),xlim=(-1.5,1.10),
              title="Deformations surviving the mixed constraints")
    paths.legend(frameon=False,fontsize=8,ncol=2,loc="upper center",bbox_to_anchor=(.5,-.29))
    for ax in (island,string,paths):
        ax.spines[["top","right"]].set_visible(False)
        ax.grid(alpha=.17,axis="x" if ax is paths else "both")
        ax.set_axisbelow(True)
    fig.suptitle("The mixed graviton–massive-state bootstrap",fontweight="semibold")
    island.text(0,-.22,"12 integer levels, fixed exterior moments",fontsize=8,color=".35",transform=island.transAxes)
    fig.savefig(PLOT,dpi=210)
    plt.close(fig)


def build(N):
    gate=physical_string_gate(32)
    assert gate["benchmark_passed"]
    checks=exact_checks(max(14,N))
    out=dict(conventions=dict(dimension=4,M=1,eight_pi_G=1,normalization="f uses Legendre; q in R_h=(tu)^2 q uses normalized D=8 Gegenbauer. k uses d22=((1+x)/2)^2 Jacobi(0,4). Odd k waves are positive independently.",
              k_angle="For equal X1 masses, x=1+2*n*t/(n-1)^2 in elastic gX scattering.",
              free_diagonal_units="k coefficients in the free-diagonal calculations use the q congruence; no absolute physical k budget is imposed."),
         string_gate=gate,exact_replays=checks,
         analytic_leading=leading_proof(),finite_schur_completions=finite_completion(max(64,N)),
         diagnostic_socp=dict(levels=N,scope="Fixed f; six h moments at integer negative t, with zero omitted h moments as a finite ansatz. Each f gravity arc includes the fixed target's tail. Minimizing the reduced diagonal budget measures this finite test; the budget has no model-independent upper bound.",targets=target_tests(N)),
         synthetic_engine_replay=annular_controls(),
         free_projection=dict(status="proved for the relaxation with unrestricted k and no physical k arcs",
              proof="For any scalar-admissible f and 0<delta<=1 use f_delta=(1-delta) f+delta f_VS. Choose h=h_VS. At each string even J>=2 with nonzero c, rho_f_delta>=delta rho_f_VS>0. Set the free diagonal to c²/rho_f_delta in matching units, and zero wherever c=0. All f and h dispersion constraints hold and every block is PSD. Taking delta to zero shows the projection closure has the same g0 and g3/g0 suprema as scalar f for g0>0. Imposing a physical k arc may alter this result."))
    out["free_slice_control"]=free_slice(min(N,12))
    out["higher_dimensional_controls"]=[free_slice(min(N,12),dimension=d) for d in (5,6,10)]
    out["historical_single_cut_diagnostic"]=conditional_k_derivation()
    out["historical_single_cut_diagnostic"]["applies_to_string"]=False
    out["physical_targets"]=[mixed_physical_slice(n,d,fam,Q(p)) for n in (8,12)
          for fam,p,d in [("sat1","-3/4",4),("sat1","1/4",10),("sat1","1/2",10),("sat1","3/4",10),("sat1","1",10),
                          ("K3","-133/94",4),("K3","1",4),("K3","-20748/642115",10),("K3","41986/2848375",10)]]
    out["all_free_comparisons"]=[mixed_physical_slice(q["levels"],q["dimension"],free_control=r)
                  for q in [out["free_slice_control"],*out["higher_dimensional_controls"]]
                  for r in q["results"] if r["status"]=="optimal"]
    faces=free_slice(12,dimension=10,angles=list(map(float,np.linspace(0,2*np.pi,33)[:-1])))["results"]
    tested={};boundary=[]
    for face in faces:
        if face["status"]!="optimal":continue
        key=tuple(round(v,10) for v in face["candidate_coordinates"])
        if key not in tested:
            fit=mixed_physical_slice(12,10,free_control=face)
            tested[key]={k:v for k,v in fit.items() if k in ("status","max_scaled_constraint_residual","original_k_rows_residual","minimum_scaled_gram_eigenvalue")}
        boundary.append(dict(angle=face["objective"],scalar=face["scalar_coordinates"],mixed_point=face["candidate_coordinates"],**tested[key]))
    out["D10_island"]=dict(levels=12,faces=boundary,scope="Scalar LP support points and mixed fixed-spectrum feasibility rechecks, with integer masses and VS exterior moments. Interpolating the mixed points would additionally require control of lambda1 across spectra.")
    out["physical_free_slices"]=[mixed_physical_slice(n,d,L=L,scalar_only=scalar)
               for n in (8,12) for d in (4,10) for L in (Q(1),) for scalar in (True,False)]
    out["exact_parameter_paths"]=[continuum_parameter_paths(18,family,Q(lo),Q(hi))
                             for family,lo,hi in [("sat1","-3/4","1"),("K3","-133/94","1")]]
    out["meromorphic_triples"]=meromorphic_triples(80)
    out["noninteger_control"]=off_integer_control(10)
    out["physical_endpoint_stability"]=[mixed_physical_slice(18,d,f,p,free_light=False) for d,f,p in
                     [(10,"sat1",Q(1)),(4,"K3",Q(1)),(4,"K3",-Q(133,94))]]
    out["free_spin4_threshold"]=threshold_variation()
    out["full_system"]=dict(physical_f_sat1_exclusion=None,physical_K3_exclusion=None,
        continuum_g0_ceiling=None,continuum_ratio_ceiling=None,
        threshold="The primary analysis fixes c4=1 in r1=a+b*t+c4*t², with a>=0 and unrestricted b. All exact finite and meromorphic witnesses use c4=1 and b=0. The c4>=0 fits are a robustness check.",
        endpoint_evidence="At epsilon=1 and K3 c=1 the evidence is feasibility of the 22-equation, 18-level moment problem. Existence of meromorphic companions at these endpoints remains open.",
        channels="The t=0 graviton residue is included. In the massive t channel, gg to X1 and its antiparticle is a transition with products of distinct couplings. A unitarity matrix for that transition also requires the four-massive-state elastic amplitude.",
        scope="Both k dispersion moments and independent direct and crossed positive spectra are present. Finite slices fix exterior moments and constrain finitely many transfers. D labels the scalar partial waves; the mixed helicity blocks are four-dimensional. A continuum ceiling requires separate control of arbitrary masses, spins and exterior moments.")

    out["benchmark_reference"]=dict(source="N. Agia, Massive Type IIB Superstrings Part I, §4.3.1",
                        url="https://arxiv.org/abs/2309.11538",
                        scope="Published tensor amplitudes for two massless NSNS states and two first-massive states. The numerical benchmark used here was extracted independently from the six-gluon disk; this reference gives a separate tensor-amplitude construction.")
    return out


def jacobi_times_x(coeffs):
    out=[Q(0)]*(len(coeffs)+1)
    for j,v in enumerate(coeffs):
        out[j+1]+=v*Q(2*(j+1)*(j+5),(2*j+5)*(2*j+6))
        out[j]+=v*Q(16,(2*j+4)*(2*j+6))
        if j:out[j-1]+=v*Q(2*j*(j+4),(2*j+4)*(2*j+5))
    return out


def jacobi_times_linear(v,a,b):
    return [a*w+b*y for w,y in zip(v+[0],jacobi_times_x(v))]


@lru_cache(None)
def string_diagonal(n,crossed):
    """Physical d22 coefficients for the direct or the conjugate elastic cut."""
    if n<2:raise ValueError("light poles use threshold kinematics")
    z=Q((n-1)**2,2*n) # t=z*(x-1)
    if not crossed and n==2:return (Q(4),)
    v=[Q((n-1)**4,math.factorial(n-1)**2)]
    if crossed:v[0]/=n*n
    for _ in range(2):
        for i in range(1,n-1 if crossed else n-2):
            v=jacobi_times_linear(v,i-z,z)
        if crossed:
            # n+(n-1)t+t²
            tv=jacobi_times_linear(v,-z,z);ttv=jacobi_times_linear(tv,-z,z)
            v=[n*e+(n-1)*f+g for e,f,g in zip(v+[0,0],tv+[0],ttv)]
        else:v=jacobi_times_linear(v,n-2-n*z,n*z)
    return tuple(v)


def physical_multiplier(n,j):
    """Square conversion for c of q, with f in the stripped Legendre units."""
    return Q(4*n*n*(n-1)**4,(j-1)*j*(j+1)*(j+2))


def cut_rho(n,t,crossed):
    if crossed:
        return ((t*t+(n-1)*t+n)*rf(1+t,n-2)/math.factorial(n))**2
    if n==2:return Q(4)
    return ((n*(1+t)-2)*rf(1+t,n-3)/math.factorial(n-1))**2


def cut_tail(N,t,kind):
    """Exact string remainder in SR0 or SR1 at any rational -1<t<0."""
    n=N+1
    g=(rf(1+t,n-3)/math.factorial(n-1))**2
    prev=(n-1)+(n-2)*t+t*t
    diff=((n-1)**2*(1-t*t)-prev**2)*g
    if kind==0:return -diff
    p=(t**4-6*t**3+t*t+12*t+8+2*(t-4)*(t+1)**2*n+2*(t+1)**2*n*n)/t
    sym=((n-1)**2*p+(2*n+t-4)*prev**2)*g
    # SR1 = half of the symmetric moment plus (2-t)/2 times the difference.
    return -(sym+(2-t)*diff)/2


def cut_rhs(t,L,r1,kind):
    return L+r1 if kind==0 else (2-t)*L+(1-t)*r1-1/t


def physical_string_gate(N):
    residuals=[];slacks=[];count=components=0
    for n in range(2,N+1):
        u=string_diagonal(n,True);s=string_diagonal(n,False)
        assert len(s)==2*n-3 and len(u)==2*n+1
        assert min(s)>=0 and min(u)>=0
        if n>=3:
            assert sum(s)==(n-1)**2 and s[2*n-5]==0
        components+=len(s)+len(u)
        for j in range(2,2*n-1,2):
            f=f_block(n,"VS")[j//2];h=h_block(n)[j//2-1]
            sigma=physical_multiplier(n,j)*h*h/(f*s[j-2])
            assert 0<sigma<=1 and ((sigma==1)==(j==2*n-2))
            count+=1
            slacks.append(dict(n=n,J=j,sigma=str(sigma)))
    for t in map(Q,["0","-1/1000","-1/5","-1/2","-3/4","-7/8","-8/5","-7/2","-2","-3","-4"]):
        for kind in ((0,1) if t else (0,)):
            lhs=Q(0)
            for n in range(2,N+1):
                rho,bar=cut_rho(n,t,False),cut_rho(n,t,True)
                lhs+=rho-bar if kind==0 else n*rho+(n-2+t)*bar
                if n<=8:
                    xx=1+2*n*t/(n-1)**2
                    for tag,ref in [(False,rho),(True,bar)]:
                        assert sum(c*jacobi04(i,xx) for i,c in enumerate(string_diagonal(n,tag)))==(n-1)**4*ref
            tail=cut_tail(N,t,kind);right=cut_rhs(t,Q(1),2+t*t,kind)
            assert lhs+tail==right
            residuals.append(dict(t=str(t),rule=kind,remainder=str(tail),residual="0"))
    independent_path=ROOT/"results/phase4_string_k.json"
    independent=json.loads(independent_path.read_text())["partial_waves_and_slacks"]["levels"]
    compared=0
    for row in slacks:
        n,j=row["n"],row["J"]
        if str(n) not in independent:continue
        rec=independent[str(n)]
        assert Q(rec["sigma_exact"][str(j)])==Q(row["sigma"])
        assert Q(rec["rho_k_s_exact"][str(j)])==string_diagonal(n,False)[j-2]
        compared+=1
    return dict(status="passed on both cuts",benchmark_passed=True,levels=N,
                gram_blocks=count,nonnegative_elastic_coefficients=components,independent_exact_blocks_matched=compared,
                rank_one_leading=N-1,strict_subleading=count-N+1,
                string_slacks=slacks,exact_sum_rule_replays=residuals,
                scope="Exact rational partial waves and both dispersion moments. Leading determinants vanish identically; checked subleading even blocks are strictly positive.",
                direct="rho_1=1/t², rho_2=4, rho_n=[(n(1+t)-2)(t+1)_(n-3)/(n-1)!]^2",
                crossed="bar_rho_0=1, bar_rho_1=(1+t²)^2/t², bar_rho_n=[(n+(n-1)t+t²)(t+1)_(n-2)/n!]^2",
                reduced_amplitude="K=prod Gamma(1-x)/Gamma(x) * ((2-s-st)/(ut))²; k_phys=(1-su)² K, s+t+u=2",
                provenance="MSS six-point double residue of the two gluon pairs; four-point KLT. The rational open factor (2-s-st)/(2ut) relative to B(1-s,1-u) fits the original 32 disk records and 8 fresh held-out records exactly. Gravity, positivity and single-multiplet saturation checked separately.")


def mixed_physical_slice(N,dimension,family=None,parameter=Q(0),L=Q(1),free_light=True,scalar_only=False,transfers=None,free_control=None,free_c4=False):
    """Finite spectrum comparison, enforcing both cuts and independent h/f rows.

    String remainders are held fixed as moments at the evaluation points.
    Finite feasibility or infeasibility cannot decide the continuum alone.
    """
    from phase2_coupled_bootstrap import circular_terms
    if free_c4 and not free_light:
        raise ValueError("a variable spin-4 threshold requires free light-pole coefficients")
    engine=MixedCone(N)
    if free_control is None: engine.restrict_f(dimension)
    if scalar_only:
        engine.constraints=[v for v in engine.constraints if not isinstance(v,cp.constraints.second_order.SOC)]
    if family:
        fs=[target(n,family,parameter)[j//2] for n,j in engine.f_slots]
        L=fs[0]
        engine.constraints.append(engine.f==np.array([float(v/s) for v,s in zip(fs,engine.fscale)]))
    elif free_control is not None:
        w=free_control["finite_native_rho"]
        L=Q(str(w[0]));values=np.zeros(len(w))
        for (n,j),v in zip(engine.f_slots,w):
            for l,beta in enumerate(branch_legendre(dimension,j)):
                if beta:values[engine.index[n,l]]+=float(beta)*v
        engine.constraints.append(engine.f==values/np.array(list(map(float,engine.fscale))))
    else:engine.constraints.append(engine.f[0]==float(L))
    for t in map(Q,[] if free_control is not None else ["-1/8","-1/4","-1/2","-2/3","-3/4","-7/8"]):
        tail=target_f_tail(N,t,family,parameter) if family else tails(N,t)[0]
        engine.add_f_arc(t,tail)
    if not family and free_control is None:
        terms,names=circular_terms(4,6)
        for ex,poly in terms[4:]:
            row=[2*v*sum(Q(c)*(j*(j+1))**k for k,c in enumerate(poly))/n**(ex+1)
                 for (n,j),v in zip(engine.f_slots,engine.fscale)]
            engine.arc(row,engine.f,sum(row)) # VS high-level null remainder
    if not scalar_only:
        extra={}
        for atom in (free_control or {}).get("extra_atoms",[]):
            m=Q(atom["m2"])
            for j,beta in enumerate(branch_legendre(dimension,atom["J"])):
                if j>=2 and beta:
                    key=m,j
                    extra[key]=extra.get(key,0)+float(beta)*atom["rho"]
        extra_slots=list(extra)
        ht=list(map(Q,["-8/5","-2","-5/2","-3","-4"]))
        if extra:
            extra_h=cp.Variable(len(extra));extra_k=cp.Variable(len(extra),nonneg=True)
            engine.constraints.append(cp.SOC(1+extra_k,cp.vstack([2*extra_h,1-extra_k]),axis=0))
            hsize=[];ksize=[]
            for (m,j),fval in extra.items():
                scale=max(abs(float(h_row(m,j,t)/(t*t*(1+t)))) for t in ht)
                kmax=max(abs(float(m*jacobi04(j-2,1+2*m*t/(m-1)**2)/(m-1)**4)) for t in map(Q,["-1/8","-1/4","-3/8","-1/2","-5/8","-3/4","-7/8","-1"]))
                val=min(1/max(scale,1e-40),math.sqrt(fval/(float(L*physical_multiplier(m,j))*max(kmax,1))))
                hsize.append(val);ksize.append(float(L*physical_multiplier(m,j))*val*val/fval)
        for t in ht:
            if not extra:
                engine.add_h_arc(t,tails(N,t)[1]);continue
            row=np.array([float(h_row(n,j,t)*v) for (n,j),v in zip(engine.slots,engine.hscale)])
            erow=np.array([float(h_row(m,j,t))*v for (m,j),v in zip(extra_slots,hsize)])
            val=float(t*t*(1+t)-tails(N,t)[1]);scale=max(max(abs(row)),max(abs(erow)),abs(val))
            engine.constraints.append((row/scale)@engine.h+(erow/scale)@extra_h==val/scale)
        cross=[(n,j) for n in range(2,N+1) for j in range(2,2*n+3)]
        vbar=cp.Variable(len(cross),nonneg=True)
        # At string zero waves choose a nonzero coordinate scale so those
        # components remain free in other amplitudes.
        scale=lambda n,j,crossed: string_diagonal(n,crossed)[j-2] or Q(1,10*n**2)
        bscale=[scale(n,j,True) for n,j in cross]
        oscale=[scale(n,j,False) for n,j in engine.odd]
        escale=[L*physical_multiplier(n,j)*s for (n,j),s in zip(engine.slots,engine.kscale)]
        light=cp.Variable(1,nonneg=True) if free_light else None
        tilt=cp.Variable(1) if free_light else None
        spin4=cp.Variable(1,nonneg=True) if free_c4 else None
        tr=transfers or ["-1/8","-1/4","-3/8","-1/2","-5/8","-3/4","-7/8","-1","0"]
        kernel_rows=[];targets=[]
        for t in map(Q,tr):
            def kcol(n,j):
                return jacobi04(j-2,1+2*n*t/(n-1)**2)/(n-1)**4
            for kind in ((0,1) if t else (0,)):
                ew=[kcol(n,j)*(n if kind else 1)*s for (n,j),s in zip(engine.slots,escale)]
                ow=[kcol(n,j)*(n if kind else 1)*s for (n,j),s in zip(engine.odd,oscale)]
                bw=[kcol(n,j)*(n-2+t if kind else -1)*s for (n,j),s in zip(cross,bscale)]
                fixed_threshold=(0 if free_c4 else t*t)+(0 if free_light else 2)
                rhs=cut_rhs(t,L,fixed_threshold,kind)-cut_tail(N,t,kind)
                norm=float(max(map(abs,ew+ow+bw+[rhs,Q(1)])))
                arr=lambda v:np.array([float(a)/norm for a in v])
                row=list(arr(ew+ow+bw))
                if extra:
                    row.extend(float(kcol(m,j)*(m if kind else 1))*v/norm for (m,j),v in zip(extra_slots,ksize))
                if free_light:
                    low=1-t if kind else 1
                    row.extend(-arr([low,t*low]))
                    if free_c4:row.extend(-arr([t*t*low]))
                kernel_rows.append(row);targets.append(float(rhs)/norm)
        xs=[engine.k,engine.ko,vbar]+([extra_k] if extra else [])+([light,tilt] if free_light else [])
        if free_c4:xs.append(spin4)
        A=np.array(kernel_rows);y=np.array(targets)
        U,S,V=np.linalg.svd(A,full_matrices=False)
        keep=S>S[0]*1e-11
        if max(abs(U[:,~keep].T@y),default=0)>5e-8:
            raise ArithmeticError("inconsistent unresolved k equality rows")
        engine.constraints.append(V[keep]@cp.hstack(xs)==(U[:,keep].T@y)/S[keep])
    if family or free_control is not None:
        fit=engine.solve()
        if fit["status"] in ("optimal","optimal_inaccurate"):
            val=np.concatenate([np.ravel(v.value) for v in xs])
            fit["original_k_rows_residual"]=float(max(abs(A@val-y)))
            fit["k_equations"]=[int(len(S)),int(sum(keep))]
            c4=float(spin4.value[0]) if free_c4 else 1
            fit["r1_regular_coefficients"]=[float(light.value[0]),float(tilt.value[0]),c4] if free_light else [2,0,1]
            selected=engine.f.value[[engine.index[p] for p in engine.slots]]
            fit["minimum_scaled_gram_eigenvalue"]=float(min((selected+engine.k.value-np.hypot(selected-engine.k.value,2*engine.h.value))/2))
            if extra:
                fit["extra_mixed_spins"]=len(extra)
                fit["extra_minimum_scaled_gram_eigenvalue"]=float(min((1+extra_k.value-np.hypot(1-extra_k.value,2*extra_h.value))/2))
            if N==12 and dimension==10 and (family is None or parameter==1):
                fit["witness_normalized_variables"]=dict(f=list(map(float,engine.f.value)),h=list(map(float,engine.h.value)),
                    k_even=list(map(float,engine.k.value)),k_odd=list(map(float,engine.ko.value)),k_crossed=list(map(float,vbar.value)))
        return dict(dimension=dimension,N=N,family=family,parameter=str(parameter),lambda_squared=str(L),
                    comparison={} if free_control is None else {v:free_control[v] for v in ("objective","scalar_finite","mixed_feasible","equality_residual")},
                    free_light=free_light,**fit)
    g0v=np.array([float(2*v/n) for (n,j),v in zip(engine.f_slots,engine.fscale)])
    g3v=np.array([float(v*(3-2*j*(j+1))/n**4) for (n,j),v in zip(engine.f_slots,engine.fscale)])
    z=float(mp.zeta(3))
    g0=g0v@engine.f+2*z-sum(g0v);g3=g3v@engine.f+2*z*z-sum(g3v)
    def maximize(obj):
        prob=cp.Problem(cp.Maximize(obj),engine.constraints)
        try:
            prob.solve(solver="CLARABEL",tol_feas=1e-9,tol_gap_abs=1e-9,tol_gap_rel=1e-9)
        except cp.error.SolverError:
            prob.solve(solver="SCS",eps=2e-7,max_iters=20000)
        if prob.status not in ("optimal","optimal_inaccurate"):return None,prob.status,None
        res=max(float(np.max(v.violation())) for v in prob.constraints)
        return float(prob.value),prob.status,res
    best,status,res=maximize(g0)
    ratio=1.2;ok=False;ratres=None
    for _ in range(8):
        v,st,ratres=maximize(g3-ratio*g0)
        if v is None:break
        if g0.value<=0:break
        nxt=float(g3.value/g0.value);ok=abs(nxt-ratio)<1e-7;ratio=nxt
        if ok:break
    return dict(dimension=dimension,N=N,lambda_squared=str(L),scalar_only=scalar_only,
                maximum_g0=best,g0_status=status,g0_residual=res,
                maximum_ratio=ratio if ok else None,ratio_status=st,ratio_residual=ratres)


@lru_cache(None)
def elastic_satellite(n,a,b,crossed=False):
    """d22 coefficients incl. E. a=0 is the asymmetric massless-pole deformation T."""
    z=Q((n-1)**2,2*n)
    if a:
        if n<a:return ()
        m=n+a-b-2
        if m<0:raise ValueError("nonpolynomial residue")
        pref=Q((-1)**(n-a),math.factorial(n-a)*math.factorial(n+b-1))
        factors=[(b+i-z,z) for i in range(m)]+[(b+i+2-n+z,-z) for i in range(m)]
    else:
        # Reduced R(u)=1/(-u)-2/(1-u)+1/(2-u). At m=2 the
        # physical d22 prefactor equals (1-su)^2, so only J=2 changes.
        return (Q(1),) if crossed and n==2 else ()
    v=[pref*(n-1)**4]
    for u,w in factors:v=jacobi_times_linear(v,u,w)
    return tuple(v)


@lru_cache(None)
def elastic_direction(n,a,b,i,j,crossed=False):
    v=list(elastic_satellite(n,a,b))
    if not v:return ()
    z=Q((n-1)**2,2*n)
    if crossed:
        for _ in range(i):v=jacobi_times_linear(v,2-n+z,-z)
    else:v=[n**i*w for w in v]
    for _ in range(j):v=jacobi_times_linear(v,-z,z)
    return tuple(v)


def analytic_trial(family,p,N=16,A=5,asymmetric=False):
    L=target(1,family,p)[0]
    hp=[(a,b) for a in range(2,A+1) for b in range(a+1,2*a)]
    kp=[(a,b) for a in range(2,A+1) for b in range(a,2*a-1)]
    if asymmetric:
        kp=[(a,b,i,j) for a,b in kp for i,j in ((0,0),(1,0),(2,0),(0,1),(1,1),(0,2))
            if j<=2*(b-a) and i+j<=2*(b-a)+2]
    H=[];K=[];KB=[];other=[];base=[];flags=[];tag=[]
    for n in range(2,N+1):
        fr=target(n,family,p);hv=h_block(n)
        hcols=[h_block(n,*ab) for ab in hp]
        for side in (False,True):
            kne=[elastic_direction(n,*ab,crossed=side) if asymmetric else elastic_satellite(n,*ab) for ab in kp]
            vs=string_diagonal(n,side);tr=elastic_satellite(n,0,0,side)
            for i,vsval in enumerate(vs):
                j=i+2;ref=max(abs(vsval),Q(1,10**9))
                k0=(vsval+(L-1)*(tr[i] if i<len(tr) else 0))/ref
                coeff=[(v[i] if i<len(v) else 0)/ref for v in kne]
                if not side and j%2==0:
                    q0=hv[i//2]
                    bound=fr[j//2]*ref/(L*physical_multiplier(n,j))
                    if bound:
                        denom=math.sqrt(float(bound));H.append([float(v[i//2])/denom for v in hcols])
                        base.append(float(q0)/denom);K.append(list(map(float,coeff)));KB.append(float(k0));tag.append((n,j))
                    else:
                        flags.append(([float(v[i//2]/q0) for v in hcols],-1))
                        other.append([float(k0),*map(float,coeff)])
                else:other.append([float(k0),*map(float,coeff)])
    H=np.array(H);K=np.array(K);O=np.array(other);hs=np.maximum(np.max(abs(H),axis=0),1e-30)
    ks=np.maximum(np.maximum(np.max(abs(K),axis=0),np.max(abs(O[:,1:]),axis=0)),1e-30)
    h=cp.Variable(len(hp));k=cp.Variable(len(kp))
    q=np.array(base)+(H/hs)@h;diag=np.array(KB)+(K/ks)@k
    # In epigraph form q²<=diag+slack. A positive optimum measures the
    # failure of this particular meromorphic ansatz only.
    slack=cp.Variable(nonneg=True)
    cons=[cp.SOC(1+diag+slack,cp.vstack([2*q,1-diag-slack]),axis=0),
          O[:,0]+(O[:,1:]/ks)@k+slack>=0]
    for row,rhs in flags:cons.append((np.array(row)/hs)@h==rhs)
    prob=cp.Problem(cp.Minimize(slack+1e-12*(cp.norm1(h)+cp.norm1(k))),cons)
    try:prob.solve(solver="CLARABEL",tol_feas=1e-9,tol_gap_rel=1e-9,tol_gap_abs=1e-9,max_iter=350)
    except cp.error.SolverError:
        prob.solve(solver="SCS",eps=1e-6,max_iters=30000)
    if h.value is None:return dict(status=prob.status)
    return dict(status=prob.status,family=family,parameter=str(p),N=N,A=A,epigraph_slack=float(slack.value),
                h_coefficients={str(k):float(v) for k,v in zip(hp,h.value/hs)},
                k_coefficients={str(a):float(v) for a,v in zip(kp,k.value/ks)})


def fitted_completion(fam,p,N,A):
    import ast
    trial=analytic_trial(fam,p,N,A)
    decode=lambda co:{ast.literal_eval(key):Q(str(round(v,9))) for key,v in co.items()}
    hco=decode(trial["h_coefficients"]);kco=decode(trial["k_coefficients"])
    if fam=="K3" and p==-Q(133,94):
        # This extremal f has an exact zero. Match it even after rationalization.
        r=h_block(4)[1]+sum(c*h_block(4,*ab)[1] for ab,c in hco.items())
        hco[2,3]-=r/h_block(4,2)[1]
    return hco,kco


def audit_meromorphic(family,p,hco,kco,N):
    L=target(1,family,p)[0];worst=(Q(0),None);count=0;zero=0
    for n in range(2,N+1):
        f=target(n,family,p);base_h=h_block(n)
        assert min(f)>=0
        terms=[(v,h_block(n,*ab)) for ab,v in hco.items()]
        h=[a+sum(v*c[i] for v,c in terms) for i,a in enumerate(base_h)]
        shifts=[(v,elastic_satellite(n,*ab)) for ab,v in kco.items()]
        for side in (False,True):
            base=string_diagonal(n,side);crossing=elastic_satellite(n,0,0,side)
            for i,old in enumerate(base):
                j=i+2
                k=old+(L-1)*(crossing[i] if i<len(crossing) else 0)+sum(v*c[i] for v,c in shifts if i<len(c))
                count+=1
                if k<0:return dict(passed=False,n=n,J=j,cut="crossed" if side else "direct",cause="diagonal",value=str(k))
                if not side and not j%2:
                    count+=1
                    det=f[j//2]*k-L*physical_multiplier(n,j)*h[j//2-1]**2
                    if det<0:return dict(passed=False,n=n,J=j,cut="direct",cause="determinant",value=str(det))
                    if not det:zero+=1
                    if f[j//2]*k:
                        sigma=1-det/(f[j//2]*k)
                        if sigma>worst[0]:worst=(sigma,[n,j])
    enc=lambda co:{f"{a},{b}":str(v) for (a,b),v in co.items() if v}
    return dict(passed=True,family=family,parameter=str(p),lambda_squared=str(L),
                h_satellites=enc(hco),k_satellites=enc(kco),N=N,exact_sign_checks=count,
                rank_one_or_zero_even_blocks=zero,maximum_sigma=str(worst[0]),maximum_at=worst[1])


def exact_finite_rows(N,family,p):
    L=target(1,family,p)[0]
    even=[(n,j) for n in range(2,N+1) for j in range(2,2*n-1,2)]
    odd=[(n,j) for n in range(2,N+1) for j in range(3,2*n-1,2)]
    cross=[(n,j) for n in range(2,N+1) for j in range(2,2*n+3)]
    qref=[h_block(n)[j//2-1] for n,j in even]
    fs=[target(n,family,p)[j//2]/f_block(n,"VS")[j//2] for n,j in even]
    kref=[L*physical_multiplier(n,j)*v*v/f_block(n,"VS")[j//2] for (n,j),v in zip(even,qref)]
    os=[string_diagonal(n,False)[j-2] or Q(1,10*n**2) for n,j in odd]
    bs=[string_diagonal(n,True)[j-2] or Q(1,10*n**2) for n,j in cross]
    ah=[];bh=[];ak=[];bk=[]
    for t in map(Q,["-8/5","-2","-5/2","-3","-4"]):
        ah.append([h_row(n,j,t)*v for (n,j),v in zip(even,qref)])
        bh.append(t*t*(1+t)-tails(N,t)[1])
    for t in map(Q,["-1/8","-1/4","-3/8","-1/2","-5/8","-3/4","-7/8","-1","0"]):
        w=lambda n,j:jacobi04(j-2,1+2*n*t/(n-1)**2)/(n-1)**4
        for kind in ((0,1) if t else (0,)):
            ak.append([s*w(n,j)*(n if kind else 1) for (n,j),s in zip(even+odd,kref+os)]
                      +[s*w(n,j)*(n-2+t if kind else -1) for (n,j),s in zip(cross,bs)])
            bk.append(cut_rhs(t,L,2+t*t,kind)-cut_tail(N,t,kind))
    return fs,ah,bh,ak,bk


def whiten(A,b):
    mat=np.array(A,float);rhs=np.array(b,float)
    scales=np.max(abs(mat),axis=1);mat/=scales[:,None];rhs/=scales
    U,S,V=np.linalg.svd(mat,full_matrices=False)
    assert S[-1]>S[0]*1e-13
    return V,(U.T@rhs)/S


def repair_equalities(rows,b,center,permitted):
    from scipy.linalg import qr
    A=sy.Matrix(rows);x=sy.Matrix([sy.Rational(str(round(float(v),15))) for v in center])
    scaled,_=whiten(rows,b)
    piv=[permitted[i] for i in qr(scaled[:,permitted],mode="economic",pivoting=True)[2][:A.rows]]
    delta=A[:,piv].inv(method="DM")*(sy.Matrix(b)-A*x)
    for i,v in zip(piv,delta):x[i]+=v
    assert A*x==sy.Matrix(b)
    return [Q(v) for v in x]


def finite_rational_witness(N,family,p,saved=None):
    f,ah,bh,ak,bk=exact_finite_rows(N,family,p);nf=len(f)
    if saved is None:
        q=cp.Variable(nf);k=cp.Variable(len(ak[0]))
        a,y=whiten(ah,bh);b,z=whiten(ak,bk)
        ff=np.array(f,float);e=0.0001
        cons=[a@q==y,b@k==z,k>=e]
        pos=np.flatnonzero(ff>0)
        zero=np.flatnonzero(ff==0)
        cons.append(cp.SOC(ff[pos]+k[pos]-e,cp.vstack([2*q[pos],ff[pos]-k[pos]+e]),axis=0))
        if len(zero):cons.append(q[zero]==0)
        prob=cp.Problem(cp.Minimize(cp.sum(k)+cp.norm1(q)),cons)
        prob.solve(solver="CLARABEL",tol_feas=1e-10,tol_gap_abs=1e-9,tol_gap_rel=1e-9)
        if q.value is None:raise ArithmeticError(str(prob.status))
        qc=np.array(q.value);qc[zero]=0
        h=repair_equalities(ah,bh,qc,pos.tolist())
        K=repair_equalities(ak,bk,k.value,list(range(len(k.value))))
    else:
        h=list(map(Q,saved["h_ratio"]));K=list(map(Q,saved["diagonal_ratios"]))
    eq=lambda A,b,x:all(sum(v*c for v,c in zip(row,x))==rhs for row,rhs in zip(A,b))
    assert eq(ah,bh,h) and eq(ak,bk,K) and min(K)>0
    signs=[v*k-q*q for v,k,q in zip(f,K,h)]
    assert min(signs)>=0
    return dict(N=N,family=family,parameter=str(p),h_ratio=list(map(str,h)),diagonal_ratios=list(map(str,K)),
                minimum_nonzero_determinant=str(min(x for x in signs if x)),zero_determinants=signs.count(0),
                minimum_diagonal=str(min(K)),equations=len(ah)+len(ak),
                scope="Exact witness for five h moments, both k moments at eight negative transfers, and forward SR0. The scalar amplitude is the exact target. The crossed threshold is r1=2+t² and exterior h/k moments are fixed to string values. The 2x2 blocks and independent odd and crossed rays have exact signs.")
def bernstein_cubic_nonnegative(values,depth=0):
    if min(values)>=0:return True,depth
    if values[0]<0 or values[-1]<0 or depth>=18:return False,depth
    a,b,c,d=values
    e=(a+b)/2;f=(b+c)/2;g=(c+d)/2
    h=(e+f)/2;i=(f+g)/2;j=(h+i)/2
    x,l=bernstein_cubic_nonnegative((a,e,h,j),depth+1)
    if not x:return False,l
    y,r=bernstein_cubic_nonnegative((j,i,g,d),depth+1)
    return y,max(l,r)


def interpolate_witnesses(N,family,w0,w1):
    p0,p1=Q(w0["parameter"]),Q(w1["parameter"])
    L0,L1=(target(1,family,y)[0] for y in (p0,p1));dL=L1-L0
    f0=exact_finite_rows(N,family,p0)[0];f1=exact_finite_rows(N,family,p1)[0]
    k0=[L0*Q(t) for t in w0["diagonal_ratios"]];k1=[L1*Q(t) for t in w1["diagonal_ratios"]]
    h0=list(map(Q,w0["h_ratio"]));h1=list(map(Q,w1["h_ratio"]))
    depth=0
    for a,b,c,d,h,g in zip(f0,f1,k0,k1,h0,h1):
        det0=a*c-L0*h*h;det1=b*d-L1*g*g
        derivative0=(b-a)*c+a*(d-c)-dL*h*h-2*L0*h*(g-h)
        derivative1=(b-a)*d+b*(d-c)-dL*g*g-2*L1*g*(g-h)
        ok,dep=bernstein_cubic_nonnegative((det0,det0+derivative0/3,det1-derivative1/3,det1))
        if not ok:return False,dep
        depth=max(depth,dep)
    return True,depth


def continuum_parameter_paths(N,family,lo,hi):
    data={};segments=[]
    def get(v):
        if v not in data:data[v]=finite_rational_witness(N,family,v)
        return data[v]
    def between(a,b,depth=0):
        ok,k=interpolate_witnesses(N,family,get(a),get(b))
        if ok:
            segments.append(dict(lo=str(a),hi=str(b),bernstein_depth=k));return
        if depth>=10:raise ArithmeticError("no feasible interpolant on this segment")
        mid=(a+b)/2
        between(a,mid,depth+1);between(mid,b,depth+1)
    between(lo,hi)
    return dict(family=family,N=N,range=[str(lo),str(hi)],segments=segments,
                knots={str(k):v for k,v in sorted(data.items())},
                proof="Interpolate the physical diagonal and normalized hhat linearly. The f diagonal, low-pole terms and all dispersion rows are affine in the deformation parameter; odd/crossed rays stay positive. The resulting even determinant is a rational cubic, including the exact lambda1² factor. Its dyadic Bernstein coefficients certify every parameter between the endpoints.")

def leading_gamma_ratios(n,family,p,hco,kco):
    f=1-p*n/(n+1) if family=="sat1" else 1-p*n*(n-1)/((n+2)*(n+3))
    h=1+sum(v*(-1)**(a+1)*sy.prod(n-i for i in range(a))/sy.prod(n+1+i for i in range(a))
            for (a,b),v in hco.items() if b==a+1)
    k=1+sum(v*(-1)**a*sy.prod(n-i for i in range(1,a))/
            (n**2*sy.prod(n+i for i in range(a))) for (a,b),v in kco.items() if b==a)
    return tuple(sy.cancel(ratio) for ratio in (f,h,k))


def positive_mass_polynomial(n,expression):
    z=sy.Symbol("z")
    P,den=sy.fraction(sy.cancel(expression))
    if sy.LC(sy.Poly(den,n))<0:P,den=-P,-den
    assert min(sy.Poly(den.subs(n,z+2),z).all_coeffs())>=0
    end=2
    while end<2048 and min(sy.Poly(P.subs(n,z+end),z).all_coeffs())<0:end*=2
    assert min(sy.Poly(P.subs(n,z+end),z).all_coeffs())>=0
    assert all(P.subs(n,j)>=0 for j in range(2,end))
    return dict(threshold=end,numerator=str(P),denominator=str(den),method="For 2<=n<threshold evaluate exactly; after n=z+threshold every numerator coefficient is nonnegative. Denominator coefficients are nonnegative after n=z+2.")


def leading_gamma_witness(family,p,hco,kco):
    n=sy.Symbol("n")
    f,h,k=leading_gamma_ratios(n,family,p,hco,kco)
    return positive_mass_polynomial(n,f*k-target(1,family,p)[0]*h*h)


def string_segment_controls(f,h,k,L,sigma):
    """Cubic Bernstein controls along a straight interpolation from the string."""
    d0=1-sigma
    d1=f*k-L*sigma*h*h
    slope0=f+k-2-sigma*(L-1+2*(h-1))
    slope1=(f-1)*k+f*(k-1)-sigma*((L-1)*h*h+2*L*h*(h-1))
    return d0,d0+slope0/3,d1-slope1/3,d1


def satellite_amplitude_segment(N,p,H,K):
    L=target(1,"sat1",p)[0]
    nvar=sy.Symbol("n")
    f,h,k=leading_gamma_ratios(nvar,"sat1",p,H,K)
    leading=string_segment_controls(f,h,k,L,sy.Integer(1))
    proofs=[positive_mass_polynomial(nvar,control) for control in leading]
    count=depth=0
    for n in range(2,N+1):
        f0=f_block(n,"VS");fp=target(n,"sat1",p)
        h0=h_block(n);k0=string_diagonal(n,False)
        h_terms=[(c,h_block(n,*ab)) for ab,c in H.items()]
        k_terms=[(c,elastic_satellite(n,*ab)) for ab,c in K.items()]
        assert min(f0)>=0 and min(fp)>=0
        for crossed in (False,True):
            assert min(string_diagonal(n,crossed))>=0
        for i,ref in enumerate(h0):
            j=2*i+2
            sigma=physical_multiplier(n,j)*ref**2/(f0[i+1]*k0[j-2])
            fr=fp[i+1]/f0[i+1]
            hr=1+sum(c*row[i] for c,row in h_terms)/ref
            kr=1+sum(c*row[j-2] for c,row in k_terms if len(row)>j-2)/k0[j-2]
            controls=string_segment_controls(fr,hr,kr,L,sigma)
            ok,dep=bernstein_cubic_nonnegative(controls)
            assert ok,(n,j)
            depth=max(depth,dep);count+=1
    return dict(range=["0",str(p)],N=N,even_blocks=count,maximum_subdivision_depth=depth,
        all_level_leading_controls=proofs,proof="Linearly interpolate f, normalized hhat and reduced K from the string to the stored satellite endpoint. The low poles, the h and k rules and the independent diagonal signs interpolate. Including the affine lambda1² makes each normalized mixed determinant cubic. Exact Bernstein signs give the entire parameter interval; the four leading controls have sign proofs for every integer mass level n>=2.")


FITTED_WITNESSES = [{'H': {'2,3': '-14174951907/80000000000',
        '3,4': '178391151/1000000000',
        '3,5': '-9132859613/1000000000',
        '4,5': '98535851/1000000000',
        '4,6': '-21521933649/1000000000',
        '4,7': '154792747389/125000000',
        '5,6': '-1939437/200000000',
        '5,7': '-1704154341/250000000',
        '5,8': '804454438643/500000000',
        '5,9': '-38256134682489/250000000'},
  'K': {'2,2': '99/250000000',
        '3,3': '-1273/1000000000',
        '3,4': '-7901652821/1000000000',
        '4,4': '-973/500000000',
        '4,5': '20111762363/500000000',
        '4,6': '-2771222702063/500000000',
        '5,5': '-788343/500000000',
        '5,6': '-68596767/100000000',
        '5,7': '-5780180974651/1000000000',
        '5,8': '116827994815757/200000000'},
  'family': 'K3',
  'parameter': '-133/94'},
 {'H': {'2,3': '36187123/250000000',
        '3,4': '3642617/62500000',
        '3,5': '1197172629/500000000',
        '4,5': '58490439/1000000000',
        '4,6': '524446171/200000000',
        '4,7': '-6863904393/50000000',
        '5,6': '39272153/1000000000',
        '5,7': '-466225001/500000000',
        '5,8': '-11047818463/200000000',
        '5,9': '-1885243674677/500000000',
        '6,10': '7526917398569/200000000',
        '6,11': '-260583739336459/500000000',
        '6,7': '11501773/1000000000',
        '6,8': '-326342543/250000000',
        '6,9': '-70213424201/1000000000'},
  'K': {'2,2': '13/125000000',
        '3,3': '-659/1000000000',
        '3,4': '617380639/31250000',
        '4,4': '941/1000000000',
        '4,5': '67722100593/1000000000',
        '4,6': '-21940710867/8000000',
        '5,5': '18213/1000000000',
        '5,6': '1325718719/15625000',
        '5,7': '-7912938837753/1000000000',
        '5,8': '-35049761379561/250000000',
        '6,10': '4318830274960207/10000000',
        '6,6': '4193543/1000000000',
        '6,7': '475953109/7812500',
        '6,8': '-14031116872007/1000000000',
        '6,9': '859821187473/20000000'},
  'family': 'sat1',
  'parameter': '1/4'},
 {'H': {'2,3': '171585809/500000000',
        '3,4': '300021867/1000000000',
        '3,5': '-23270707/200000000',
        '4,5': '186127701/500000000',
        '4,6': '-8241931593/500000000',
        '4,7': '112996430893/1000000000',
        '5,6': '53089687/200000000',
        '5,7': '-5794034069/125000000',
        '5,8': '4161897693799/1000000000',
        '5,9': '-78163748700167/500000000',
        '6,10': '-1955507132717/100000000',
        '6,11': '-5360933423612123/25000000',
        '6,7': '34483181/500000000',
        '6,8': '-28664183559/1000000000',
        '6,9': '271295626199/50000000'},
  'K': {'2,2': '157/1000000000',
        '3,3': '-469/500000000',
        '3,4': '22973663349/500000000',
        '4,4': '751/500000000',
        '4,5': '136533701963/500000000',
        '4,6': '-4875211351691/250000000',
        '5,5': '2813/250000000',
        '5,6': '587355544349/1000000000',
        '5,7': '-148747840106851/1000000000',
        '5,8': '1996918986552581/125000000',
        '6,10': '-240549787368971/40000',
        '6,6': '792927/500000000',
        '6,7': '74128581523/250000000',
        '6,8': '-17353864553523/100000000',
        '6,9': '2431272343095571/50000000'},
  'family': 'sat1',
  'parameter': '1/2'}]


def gamma_arc_replay(family,p,H,K):
    L=target(1,family,p)[0]; checks=[]
    for kk in (2,3,4,6):
        t=Q(-kk);cut=kk+3+max([b for a,b in [*H,*K]],default=2)
        f0=h0=k0=k1=Q(0)
        for n in range(2,cut+1):
            c=[a+sum(v*h_block(n,*ab)[i] for ab,v in H.items()) for i,a in enumerate(h_block(n))]
            h0+=sum(h_row(n,2*i+2,t)*a for i,a in enumerate(c))
            u=2-n-t
            sym=Q(0)
            for (a,b),v in K.items():
                if n<a:continue
                m=n+a-b-2
                sym+=v*Q((-1)**(n-a),math.factorial(n-a)*math.factorial(n+b-1))*rf(b+t,m)*rf(b+u,m)
            direct_T=Q(0);crossed_T=Q(n==2)
            direct=cut_rho(n,t,False)+sym+(L-1)*direct_T
            crossed=cut_rho(n,t,True)+sym+(L-1)*crossed_T
            k0+=direct-crossed;k1+=n*direct+(n-2+t)*crossed
        r1=2+t*t-2*(L-1)
        assert h0==t*t*(1+t) and k0==cut_rhs(t,L,r1,0) and k1==cut_rhs(t,L,r1,1)
        checks.append(dict(t=str(t),finite_termination=cut,SR0="0",SR1="0",h_EP="0"))
    return checks


def meromorphic_triples(N):
    configs=[]
    for q in FITTED_WITNESSES:
        unpack=lambda d:{tuple(map(int,k.split(","))):Q(v) for k,v in d.items()}
        configs.append((q["family"],Q(q["parameter"]),unpack(q["H"]),unpack(q["K"])))
    for p in (-Q(20748,642115),Q(41986,2848375)):
        configs.append(("K3",p,{(2,3):p*(Q(47,266) if p<0 else 1)},{}))
    checked=[]
    for fam,p,H,K in configs:
        row=audit_meromorphic(fam,p,H,K,N);assert row["passed"],row
        row["all_level_leading"]=leading_gamma_witness(fam,p,H,K)
        row["exact_gravity_replays"]=gamma_arc_replay(fam,p,H,K)
        checked.append(row)
    k3_range=sorted(Q(c["parameter"]) for c in checked if c["family"]=="K3")
    assert all(c["lambda_squared"]=="1" for c in checked if c["family"]=="K3")
    _,p,H,K=max((c for c in configs if c[0]=="sat1"),key=lambda c:c[1])
    return dict(candidates=checked,scope="For each rational amplitude triple all reported direct/odd/crossed diagonal signs and mixed Gram determinants are tested exactly through N; the leading trajectory is certified at every level. Subleading unitarity above the cutoff is open.",
                sat1_interpolation=satellite_amplitude_segment(N,p,H,K),
                K3_convex_interpolation=dict(range=list(map(str,[k3_range[0],k3_range[-1]])),N=N,
                    proof="All K3 endpoints have the same lambda1=1. Interpolate the three meromorphic amplitudes linearly between the two outer endpoints. The dispersion identities and light poles interpolate, and each physical Gram matrix is a convex combination of the endpoint matrices. This covers all tested spins through N and the leading trajectory at every level."),
                h_basis="hhat=hhat_VS+sum H[a,b]*(stu)^2 prod Gamma(a-x)/Gamma(b+x), s+t+u=1; a+1<=b<=2a-1.",
                k_basis="Reduced K=K_VS+(lambda1²-1)*T+sum K[a,b]*prod Gamma(a-x)/Gamma(b+x), s+t+u=2; a<=b<=2a-2. T=1/(-u)-2/(1-u)+1/(2-u).",
                low_poles="T changes crossed R0 by one, has no direct s=0,1 or t=0 pole, and shifts the regular crossed threshold constant by -2. Thus r1=2-2(lambda1²-1)+t² with nonnegative constant. T decays as O(s^-3) at fixed t and introduces only J=2 at crossed level 2. Symmetric satellites have no light poles. All high-energy corrections obey reduced superconvergence at fixed t<0; this implements SR0 and SR1 for every t where the contours close.")

def off_integer_control(d,N=12,free_c4=False):
    """Allow f support away from string levels, retaining the same exterior moments.

    The direct h and k blocks on the added masses are free. Crossed-cut
    weights at those masses may be set to zero in a feasible primal.
    """
    from phase2_coupled_bootstrap import circular_terms
    base=[(Q(n),j) for n in range(1,N+1) for j in range(0,2*n,2)]
    masses=set(Q(n,4) for n in range(5,4*N) if n%4)
    masses.update(map(Q,["26/25","11/10","2093/1000","3689/1000","25/2","41/2","81/2","161/2"]))
    slots=base+[(m,j) for m in sorted(masses) for j in range(0,26,2)]
    terms,names=circular_terms(d,6);rows=[]
    tr=list(map(Q,["-1/8","-1/4","-1/2","-2/3","-3/4","-7/8"]))
    for t in tr:rows.append([(2*m+t)*gegenbauer(d,j,1+2*t/m) for m,j in slots])
    for ex,co in terms[4:]:
        rows.append([2*sum(Q(c)*(j*(j+d-3))**k for k,c in enumerate(co))/m**(ex+1) for m,j in slots])
    ref=np.array([float(f_block(int(m),"VS",d)[j//2]) for m,j in base]+[0.]*(len(slots)-len(base)))
    a0=np.array([float(2/m) for m,j in slots])
    a3=np.array([float((3-Q(4*j*(j+d-3),d-2))/m**4) for m,j in slots])
    A=np.array(rows,float);b=A@ref;scale=np.maximum(np.max(abs(A),axis=1),abs(b))
    A/=scale[:,None];b/=scale
    # Use the physical row magnitudes of the reference string to avoid
    # losing small high-spin null moments in the LP presolve.
    rs=np.maximum(np.max(abs(A*ref[None,:]),axis=1),abs(b))
    A/=rs[:,None];b/=rs
    col=np.maximum(1,np.max(abs(A),axis=0));C=A/col
    z=float(mp.zeta(3));t0=2*z-a0@ref;t3=2*z*z-a3@ref;results=[]
    for obj in ("g0","g3_over_g0"):
        if obj=="g0":
            fit=linprog(-a0/col,A_eq=C,b_eq=b,bounds=(0,None),method="highs")
        else:
            matrix=np.vstack([np.c_[C,-b],np.r_[a0/col,t0]])
            fit=linprog(-np.r_[a3/col,t3],A_eq=matrix,b_eq=np.r_[np.zeros(len(b)),1.],
                        bounds=(0,None),method="highs")
        if not fit.success:
            results.append(dict(objective=obj,status=fit.message));continue
        w=(fit.x if obj=="g0" else fit.x[:-1]/fit.x[-1])/col
        score=lambda w:float(a0@w+t0) if obj=="g0" else float((a3@w+t3)/(a0@w+t0))
        # Use a sequence of positive mixtures if the extra masses are not
        # used in h. Feasibility is meaningful; failure is only diagnostic.
        for delta in [1e-5,.001,.01,.05,.2]:
            wt=(1-delta)*w+delta*ref
            f=dict(objective=obj,scalar_finite=score(w),mixed_feasible=score(wt),
                   finite_native_rho=list(wt[:len(base)]),equality_residual=float(max(abs(A@wt-b))))
            f["extra_atoms"]=[dict(m2=str(m),J=j,rho=float(v)) for (m,j),v in zip(slots[len(base):],wt[len(base):]) if v>0]
            run=mixed_physical_slice(N,d,free_control=f,free_c4=free_c4)
            if run["status"] in ("optimal","optimal_inaccurate") and run["max_scaled_constraint_residual"]<2e-6:break
        extras=[dict(m2=str(m),J=j,rho=float(v)) for (m,j),v in zip(slots[len(base):],wt[len(base):]) if v>0]
        results.append(dict(objective=obj,scalar_finite=score(w),mixed_feasible=score(wt),
                 delta=delta,extra_atoms=extras,mixed_fit={k:v for k,v in run.items() if k!="witness_normalized_variables"},
                 scalar_row_residual=float(max(abs(A@wt-b)))))
    return dict(dimension=d,integer_levels=N,extra_masses=list(map(str,sorted(masses))),extra_spin_cap=24,
                positive_scalar_slots=len(slots),results=results,
                scope="Finite noninteger-mass extension of the scalar optimization. The mixed support recheck frees h and the direct k block on every supported extra mass and spin. It may set the extra crossed rays to zero. Both k cuts are free at integer levels. VS exterior moments are fixed.")
def threshold_variation():
    fixed_targets=[mixed_physical_slice(18,d,f,p,free_c4=True) for d,f,p in
                   [(10,"sat1",Q(1)),(4,"K3",Q(1)),(4,"K3",-Q(133,94))]]
    off=off_integer_control(10,free_c4=True)
    native=free_slice(12,dimension=10)
    integer=[]
    for face in native["results"]:
        if face["objective"] in ("g0","g3_over_g0") and face["status"]=="optimal":
            integer.append(mixed_physical_slice(12,10,free_control=face,free_c4=True))
    assert len(integer)==2
    for record in fixed_targets+integer+[r["mixed_fit"] for r in off["results"]]:
        assert record["status"] in ("optimal","optimal_inaccurate")
        assert record["original_k_rows_residual"]<1e-7 and record["max_scaled_constraint_residual"]<1e-6
        a,b,c4=record["r1_regular_coefficients"]
        assert a>=0 and c4>=0 and np.isfinite(b)
    return dict(threshold="r1=a+b*t+c4*t² with a>=0, b real and c4>=0",
                exact_paths="Every stored rational witness has c4=1 and therefore obeys the relaxed inequality.",
                endpoint_tests=fixed_targets,integer_controls=integer,noninteger_control=off)


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--levels",type=int,default=14)
    args.add_argument("--verify",action="store_true")
    cfg=args.parse_args()
    if cfg.levels<8:args.error("use at least 8 levels for all six integer-t checks")
    if cfg.verify:
        out=json.loads(DATA.read_text());N=out["diagnostic_socp"]["levels"]
        assert out["string_gate"]==physical_string_gate(out["string_gate"]["levels"])
        assert out["exact_replays"]==exact_checks(max(14,N))
        assert out["analytic_leading"]==leading_proof()
        for path in out["exact_parameter_paths"]:
            f=path["family"];end=Q(path["range"][0]);knots=path["knots"]
            for value,w in knots.items():
                assert finite_rational_witness(path["N"],f,Q(value),w)==w
            for segment in path["segments"]:
                a,b=segment["lo"],segment["hi"]
                assert Q(a)==end and Q(b)>end
                proof=interpolate_witnesses(path["N"],f,knots[a],knots[b])
                assert proof==(True,segment["bernstein_depth"])
                end=Q(b)
            assert end==Q(path["range"][1])
        for record in out["meromorphic_triples"]["candidates"]:
            f=record["family"];v=Q(record["parameter"])
            decode=lambda co:{tuple(map(int,k.split(","))):Q(val) for k,val in co.items()}
            h=decode(record["h_satellites"]);k=decode(record["k_satellites"])
            audit=audit_meromorphic(f,v,h,k,record["N"])
            assert all(record[key]==value for key,value in audit.items()) and audit["passed"]
            assert record["all_level_leading"]==leading_gamma_witness(f,v,h,k)
            assert record["exact_gravity_replays"]==gamma_arc_replay(f,v,h,k)
            if f=="sat1" and str(v)==out["meromorphic_triples"]["sat1_interpolation"]["range"][1]:
                assert out["meromorphic_triples"]["sat1_interpolation"]==satellite_amplitude_segment(record["N"],v,h,k)
        for q in out["all_free_comparisons"]+out["physical_targets"]+out["physical_endpoint_stability"]:
            assert q["status"] in ("optimal","optimal_inaccurate")
            assert q["original_k_rows_residual"]<1e-7 and q["max_scaled_constraint_residual"]<1e-6
            assert q["minimum_scaled_gram_eigenvalue"]>=-1e-6
        assert all(face["original_k_rows_residual"]<1e-7 and face["max_scaled_constraint_residual"]<1e-6
                   for face in out["D10_island"]["faces"])
        check_string_inside_scalar_polygon(out["D10_island"]["faces"])
        off=out["noninteger_control"]
        relaxed=out["free_spin4_threshold"]
        check=threshold_variation()
        for records,replicas in [(relaxed["endpoint_tests"],check["endpoint_tests"]),
                                 (relaxed["integer_controls"],check["integer_controls"]),
                                 ([v["mixed_fit"] for v in relaxed["noninteger_control"]["results"]],
                                  [v["mixed_fit"] for v in check["noninteger_control"]["results"]])]:
            assert len(records)==len(replicas)
            for rec,rep in zip(records,replicas):
                assert rec["family"]==rep["family"] and rec["parameter"]==rep["parameter"]
                assert rec["comparison"].get("objective")==rep["comparison"].get("objective")
                for key in ("mixed_feasible","scalar_finite"):
                    if key in rec["comparison"]:
                        assert abs(rec["comparison"][key]-rep["comparison"][key])<1e-8
                assert rec["status"] in ("optimal","optimal_inaccurate") and rec["original_k_rows_residual"]<1e-7
                assert rec["max_scaled_constraint_residual"]<1e-6 and rec["minimum_scaled_gram_eigenvalue"]>=-1e-6
                a,b,c4=rec["r1_regular_coefficients"]
                assert a>=0 and c4>=0 and np.isfinite(b)
        assert len(off["results"])==2
        replay=off_integer_control(off["dimension"],off["integer_levels"])
        for row,rep in zip(off["results"],replay["results"]):
            fit=row["mixed_fit"]
            assert fit["status"] in ("optimal","optimal_inaccurate") and row["objective"]==rep["objective"]
            assert fit["original_k_rows_residual"]<1e-7 and fit["max_scaled_constraint_residual"]<1e-6
            assert row["scalar_row_residual"]<1e-7 and fit["extra_minimum_scaled_gram_eigenvalue"]>=-1e-7
            for key in ("mixed_feasible","scalar_finite"):
                assert abs(row[key]-rep[key])<1e-8
        print("Exact string, endpoint, full parameter paths, meromorphic spectra and infinite-leading proofs passed; all physical numerical comparisons passed residual checks.")
    else:
        out=build(cfg.levels)
        temp=DATA.with_suffix(".tmp")
        temp.write_text(json.dumps(out,indent=2)+"\n");temp.replace(DATA);plot(out)
    print(out["string_gate"]["status"])


if __name__=="__main__":
    main()
