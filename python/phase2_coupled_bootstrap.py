"""Coupled gravitational bootstrap, with separate continuum certificates and sampled estimates.

The dispersion measure here is dnu = 2 rho dm²/(pi*m²), so int dnu = g0.
All polynomial ratio certificates can be checked by replaying exact Bernstein
coefficients over a compactification of the mass-Casimir plane.
"""
import argparse
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import linprog

from extract_lean_certs import ROOT,J,bernstein_monomial,polynomials
from bootstrap_sdp import high_precision_vs,mpq

C=sp.Symbol("C")


def casimir_poly(d,p):
    """Reconstruct a polynomial in C=J(J+D-3) exactly."""
    ans=sp.Poly(0,C)
    basis=sp.Poly(J*(J+d-3),J)
    while not p.is_zero:
        assert p.degree()%2==0
        n=p.degree()//2
        a=p.LC()
        ans+=sp.Poly(a*C**n,C)
        p-=a*basis**n
    return ans


@lru_cache(None)
def circular_terms(d,degree):
    terms,labels=polynomials(d,degree)
    return [(int(n),list(reversed(casimir_poly(d,p).all_coeffs()))) for n,p in terms],labels


@lru_cache(None)
def bm(power,degree,lo,hi):
    return tuple(bernstein_monomial(power,degree,lo,hi,i) for i in range(degree+1))


def box_rows(terms,deg,box):
    lo,hi,bot,top=box
    allcols=[]
    for monoms in terms:
        col=[F(0)]*((deg+1)**2)
        for x,y,q in monoms:
            a,b=bm(x,deg,lo,hi),bm(y,deg,bot,top)
            for i,c in enumerate(a):
                if c:
                    for j,e in enumerate(b):
                        if e:
                            col[i*(deg+1)+j]+=q*c*e
        allcols.append(col)
    yield from zip(*allcols)


@lru_cache(None)
def joint_rows(d,degree,tail,sub):
    """Each coefficient is nonnegative on a whole closed box, including w=infinity."""
    base,labels=circular_terms(d,degree)
    cutoff=F(tail*(tail+d-3))
    rows=[]
    for j in range(0,tail,2):
        cs=F(j*(j+d-3))
        vals=[sum(F(a)*cs**i for i,a in enumerate(arr)) for n,arr in base]
        edges={F(k,sub) for k in range(sub+1)}
        if cs:
            edges.update(F(k,1)/cs for k in [1,2,4,8,12,16,24,32,48,64,96,128,192,256] if k<cs)
        edges=sorted(edges)
        for left,right in zip(edges,edges[1:]):
            cols=[[c*e for e in bm(n,degree,left,right)] for (n,_),c in zip(base,vals)]
            rows.extend(zip(*cols))
    # w=C*z. For w <= cutoff, z=u*w/cutoff for 0<=u<=1.
    low=[[(n,n-i,F(a)*cutoff**(i-n)) for i,a in enumerate(arr) if a] for n,arr in base]
    edges=[F(0),F(1),F(2),F(4),F(8),F(16),F(32),F(64),F(128),F(256),cutoff]
    edges=sorted(set(x for x in edges if x<=cutoff))
    for a,b in zip(edges,edges[1:]):
        for i in range(max(1,sub//2)):
            for j in range(max(2,sub//4)):
                v=max(2,sub//4)
                m=max(1,sub//2)
                rows.extend(box_rows(low,degree,(a+(b-a)*F(i,m),a+(b-a)*F(i+1,m),F(j,v),F(j+1,v))))
    # w>=cutoff: t=cutoff/w, multiply by t^degree to remove every pole.
    high=[[(degree-i,n-i,F(a)*cutoff**i) for i,a in enumerate(arr) if a] for n,arr in base]
    for i in range(2):
        for j in range(2):
            rows.extend(box_rows(high,degree,(F(i,2),F(i+1,2),F(j,2),F(j+1,2))))
    return tuple(dict.fromkeys(row for row in rows if any(row))),labels


def exact_lp(lhs,rhs,cost):
    a,b=np.array(lhs,float),np.array(rhs,float)
    # First equilibrate rows then columns, preserving nearly-binding low-h
    # inequalities in the presence of large Casimir powers.
    rscale=np.maximum(np.max(abs(a),axis=1),abs(b))
    rscale[rscale==0]=1
    a/=rscale[:,None]; b/=rscale
    scale=np.max(abs(a),axis=0);scale[scale==0]=1
    a/=scale
    opt=linprog(np.array(cost,float)/scale,A_ub=-a,b_ub=-b,bounds=(None,None),method="highs",
                options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    if not opt.success:
        raise ArithmeticError(opt.message)
    # Recompute vertices exactly; reject rounded or numerically infeasible claims.
    x=opt.x/scale
    active=[i for i,v in enumerate(opt.ineqlin.marginals) if abs(v)>1e-20]
    tight=np.argsort(abs(a@opt.x-b))
    unit=np.eye(len(x),dtype=int)
    zero=[tuple(unit[i]) for i,v in enumerate(opt.x) if abs(v)<1e-10]
    for first in (True,False):
        pool=[(lhs[i],rhs[i]) for i in active]
        supplement=[(lhs[i],rhs[i]) for i in tight[:100]]
        pool+=(list(zip(zero,[0]*len(zero)))+supplement if first else supplement+list(zip(zero,[0]*len(zero))))
        eq=[];value=[]
        for row,v in pool:
            if len(eq)==len(x):break
            if sp.Matrix(eq+[row]).to_DM().rank()>len(eq):
                eq.append(row);value.append(v)
        if len(eq)==len(x):
            trial=list(map(F,sp.Matrix(eq).inv(method="DM")*sp.Matrix(value)))
            if all(sum(u*v for u,v in zip(row,trial))>=b0 for row,b0 in zip(lhs,rhs)):
                return trial
    # A rationalized candidate can always be relaxed in its constant if
    # the homogeneous inequalities at infinity are satisfied exactly.
    trial=[F(str(float(v))) for v in x]
    gap=F(0)
    for row,b0 in zip(lhs,rhs):
        deficit=b0-sum(u*v for u,v in zip(row,trial))
        if deficit>0:
            if row[0]<=0: raise ArithmeticError("failed exact infinity constraint")
            gap=max(gap,deficit/row[0])
    trial[0]+=gap
    return trial


def ratio_certificate(d,degree,tail=8,sub=4):
    rows,names=joint_rows(d,degree,tail,sub)
    xs=exact_lp([(r[0],*r[4:]) for r in rows],[r[2] for r in rows],[1]+[0]*len(names))
    assert min(sum(x*y for x,y in zip((r[0],*r[4:]),xs))-r[2] for r in rows)>=0
    return dict(dimension=d,degree=degree,spin_tail=tail,subdivision=sub,upper=str(xs[0]),
                nulls=dict(zip(names,map(str,xs[1:]))),row_count=len(rows),
                strict_upper=str(xs[0]+F(1,10**9)),strict_pointwise_margin="1/1000000000")


from scipy.special import roots_legendre,eval_jacobi,gammaln
import cvxpy as cp
from round1_bootstrap import compute_autoconv_orthonorm


def shell_gram(d,count,ell=0,radial_grid=0,shell_order=24):
    """Second PSD block on compact radial shells. In D=5 use filled 3-balls
    so each diagonal has a finite Newton-pole action. All Gram kernels are
    correlations of honest radial measures in R^(D-2); their limiting
    Hankel transforms are the corresponding products, positive under PSD.
    """
    grid=radial_grid or count
    if grid<count:raise ValueError("too few shell radii on grid")
    if grid==count:
        sites=np.arange(1,count+1)
    else:
        dense=count//2
        sites=np.r_[np.linspace(1,grid-dense,count-dense).round().astype(int),
                    np.arange(grid-dense+1,grid+1)]
    radii=sites/(2*grid)
    x,w=roots_legendre(shell_order)
    p=np.concatenate([(j+(1+x)/2)/(2*grid) for j in range(2*grid)])
    wp=np.tile(w/(4*grid),2*grid)
    terms=[];cost=[];dtr=d-2
    for i,R in enumerate(radii):
        for j in range(i,count):
            S=radii[j];lo=S-R;hi=S+R
            fac=1 if i==j else 2
            if d==5:
                volume=np.zeros_like(p)
                inside=p<=lo;mid=(p>lo)&(p<hi)
                volume[inside]=4*math.pi*R**3/3
                u=p[mid]
                volume[mid]=math.pi*(hi-u)**2*(u*u+2*u*hi-3*lo*lo)/(12*u)
                density=4*math.pi*p*p*volume/((4*math.pi/3)**2*R**3*S**3)
                pole=float(np.dot(wp,density/p**2))
            else:
                alpha=(dtr-1)/2
                # p²=lo²+4RS t, t~Beta(alpha,alpha); support endpoints
                # are panel boundaries for this common quadrature.
                t=(p*p-lo*lo)/(4*R*S)
                v=np.clip(t,0,1)
                density=p/(2*R*S)*(v*(1-v))**(alpha-1)/float(mp.beta(alpha,alpha))
                if i==j:
                    pole=(2*alpha-1)/(4*R**2*(alpha-1))
                else:
                    pole=float(mp.hyp2f1(1,alpha,2*alpha,-4*R*S/lo**2))/lo**2
            if ell and d>5:
                mid=R*R+S*S; unit=2*R*S
                cos=(mid-p*p)/unit
                if ell==1:
                    density=density*cos
                    pole=(mid*pole-1)/unit
                elif ell==2:
                    density=density*(dtr*cos*cos-1)/(dtr-1)
                    pole=(dtr*(mid*mid*pole-mid)/unit**2-pole)/(dtr-1)
                else:raise ValueError("supported shell harmonics are 0,1,2")
            terms.append(fac*R*S*wp*density);cost.append(fac*R*S*pole)
    return p,np.array(terms),np.array(cost)


class CoupledSDP:
    """A PSD autoconvolution for the leading impact limit, with finite heavy cuts.

    A PSD Gram matrix ensures Fourier positivity for every real impact parameter
    in the limiting kernel. The finite-mass inequalities in this numerical
    relaxation receive an independent mesh check and adaptive cuts.
    """
    def __init__(self,d,order=132,basis=8,null_degree=3,shell_count=0,shell_ell=0,radial_grid=0,b0_count=7,b2_count=5,shell_order=24,build_mesh=True):
        self.d=d
        self.b0_count=b0_count
        self.b2_count=b2_count
        self.basis=basis
        self.null_degree=null_degree
        self.null_terms=polynomials(d,null_degree)[0][4:]
        p,w=roots_legendre(order)
        self.p,self.w=(1+p)/2,w/2
        phi,_=compute_autoconv_orthonorm(d,self.p,K_basis=basis)
        self.radial_scale=float(np.max(abs(phi)))
        phi/=self.radial_scale
        self.indices=np.triu_indices(basis)
        phi=phi[self.indices]*(1+(self.indices[0]!=self.indices[1]))[:,None]
        self.cost=(phi@(self.w*self.p**(d-5)))
        self.G=phi*(self.w*self.p**(d-3))
        self.shell_count=shell_count
        self.shell_ell=shell_ell if d>5 else 0
        if shell_count:
            shell_blocks=[shell_gram(d,shell_count,ell,radial_grid,shell_order) for ell in range(self.shell_ell+1)]
            self.ps=shell_blocks[0][0]
            self.Gs=np.vstack([g for _,g,_ in shell_blocks])
            self.cost=np.concatenate([self.cost,*[c for _,_,c in shell_blocks]])
        self.B0=np.array([self.w*(1-self.p)**2*eval_jacobi(i,0,0,2*self.p-1) for i in range(b0_count)])
        self.B2=np.array([self.w*(1-self.p)**4*eval_jacobi(i,0,0,2*self.p-1) for i in range(b2_count)])
        low=np.unique(np.r_[np.linspace(1,2.5,26),np.geomspace(2.5,32,29),np.geomspace(32,1200,24)])
        shifts=np.unique(np.r_[np.linspace(1,2.5,51),np.geomspace(2.5,32,50),np.geomspace(32,6000,63)])
        js=[*range(0,42,2),48,56,68,80,96]
        jcheck=[*range(0,82,2),96,110,128,152,180]
        if build_mesh:self.raw,self.test=self.columns(low,js),self.columns(shifts,jcheck)
        self.extras=set()

    def columns(self,m2,spins):
        z=1/m2
        p=self.p[:,None]; y=p*p*z
        d=self.d; a=(d-4)/2
        groups=[]
        for j in spins:
            Cj=j*(j+d-3)
            v=2*Cj/(d-2)
            v2=2*Cj*(Cj-d+2)/(d*(d-2))
            P=eval_jacobi(j,a,a,1-2*y)*np.exp(gammaln(a+1)+gammaln(j+1)-gammaln(j+a+1))
            # All columns multiplied by the strictly positive z². This
            # leaves the gravity entries finite as m² grows.
            grav=self.G@((2-y)*P/2)
            if self.shell_count:
                ys=self.ps[:,None]**2*z
                Ps=eval_jacobi(j,a,a,1-2*ys)*np.exp(gammaln(a+1)+gammaln(j+1)-gammaln(j+a+1))
                grav=np.vstack([grav,self.Gs@((2-ys)*Ps/2)])
            k0=(2-y)*P/(2*(1-y))-y*y/(1-y*y)
            Z=y*y
            k2=z*z*((2-y)*P/(1-y)**2-2*((1-Z)**-2-1)
                    -y*((3-2*v)*Z/(1-Z)+2*Z/(1-Z)**2))/2
            g2=z*z/2;g3=(1.5-v)*z**3
            n0=(self.B0@(k0-1))*z*z
            n2=(self.B2@(k2-2*g2-p*p*g3))*z*z
            x=np.array([float(poly.eval(j))*z**n for n,poly in self.null_terms])*z*z
            contacts=np.array([np.ones(len(z)),g2,g3])*z*z
            groups.append(np.vstack([grav,n0,n2,x,contacts]).T)
        return np.vstack(groups)

    def solve(self,direction,coupled=True):
        k=len(self.cost)
        end0=k+self.b0_count
        end2=end0+self.b2_count
        ci=np.arange(end2+len(self.null_terms) if coupled else end0)
        raw,test=self.raw,self.test
        verify=test[:,ci]
        rhs0=raw[:,-3:]@direction; rhs1=test[:,-3:]@direction
        # Exact feasible zero handles nonpositive forward target directions.
        if max(max(rhs0),max(rhs1))<=0:
            return dict(upper=0.0,duality="pointwise nonpositive contact target",holdout_min=0.0)
        A=raw[:,ci]
        # The null rows can scale like C_J²; equilibrate variables using
        # the full independent validation set as well as the solve set.
        scales=np.maximum(1,np.maximum(abs(A).max(axis=0),abs(verify).max(axis=0)))
        scales[:k]=1
        A=A/scales;verify=verify/scales
        q=cp.Variable((self.basis,self.basis),symmetric=True)
        qb=cp.hstack([q[i,j] for i,j in zip(*self.indices)])
        grams=[(q,self.indices)]
        for _ in range(self.shell_ell+1 if self.shell_count else 0):
            qs=cp.Variable((self.shell_count,self.shell_count),symmetric=True)
            idx=np.triu_indices(self.shell_count)
            grams.append((qs,idx))
            qb=cp.hstack([qb,*[qs[i,j] for i,j in zip(*idx)]])
        c=cp.Variable(A.shape[1]-k)
        params=cp.hstack([qb,c])
        inds=set(self.extras) if coupled else set()
        for it in range(7):
            selected=sorted(inds)
            mat=np.vstack([A,verify[selected]]) if inds else A
            rhs=np.r_[rhs0,rhs1[selected]] if inds else rhs0
            # Normalize each spectral inequality to limit sensitivity to
            # the most energetic massive atoms.
            scal=np.maximum(1e-13,np.maximum(abs(rhs),np.max(abs(mat),axis=1)))
            prob=cp.Problem(cp.Minimize(self.cost@qb),[*[u>>0 for u,_ in grams],(mat/scal[:,None])@params>=rhs/scal])
            try:
                prob.solve(solver=cp.CLARABEL,tol_gap_abs=3e-8,tol_feas=3e-8,tol_gap_rel=3e-8,
                           max_iter=250)
            except cp.error.SolverError:
                return dict(status="solver_error")
            if params.value is None:
                return dict(status=prob.status)
            vec=np.asarray(params.value).ravel()
            offset=0; projections=[]
            for matrix,idx in grams:
                eig,U=np.linalg.eigh(np.asarray(matrix.value))
                project=(U*np.maximum(eig,0))@U.T
                vec[offset:offset+len(idx[0])]=project[idx]
                projections.append(project);offset+=len(idx[0])
            slack=verify@vec-rhs1
            vscale=np.maximum(1e-13,np.maximum(abs(rhs1),np.max(abs(verify),axis=1)))
            rel=slack/vscale
            worst=np.argsort(rel)
            new=[int(i) for i in worst if rel[i]<-2e-6 and int(i) not in inds][:50]
            if not new or it==6:break
            inds.update(new)
        if coupled:self.extras.update(inds)
        return dict(upper=float(self.cost@vec[:k]),holdout_min=float(np.min(slack)),
                    holdout_min_scaled=float(np.min(rel)),gram_min_eigen=float(min(np.linalg.eigvalsh(g)[0] for g in projections)),
                    cuts=len(inds),solver_status=prob.status,
                    grams=[g.tolist() for g in projections] if tuple(direction)==(1,0,0) else None,
                    B0_multipliers=(vec[k:end0]/scales[k:end0]).tolist(),
                    radial_scale=self.radial_scale,
                    B2_multipliers=(vec[end0:end2]/scales[end0:end2]).tolist() if coupled else [],
                    forward_null_multipliers=(vec[end2:]/scales[end2:]).tolist() if coupled else [])

from gravity_rational import angular_numerator,refined_table,beta_int

def v_w(d,i,w,z):
    return sp.prod((w-k*(k+d-3)*z)/
                  ((k+1)*(sp.Rational(d-2,2)+k)) for k in range(i))


def mpoly_terms(p,w,z):
    return [(x,y,F(v)) for (x,y),v in sp.Poly(p,w,z).terms() if v]


def compact_box_tar(cols,degree,w,z,threshold,tailC,mode):
    """Change variables then convert every mass/impact polynomial exactly."""
    out=[]
    for col in cols:
        terms=mpoly_terms(col,w,z)
        if mode=="low":
            out.append([(i+j,j,v/tailC**j) for i,j,v in terms])
        else:
            out.append([(degree-i,j,v*tailC**i) for i,j,v in terms])
    return out


def shell_numerator(d,a,n,i):
    """Positive mixtures of shell-surface autocorrelations on R^(D-1).

    Two radius-h/2 sphere surface measures have convolution proportional
    to (h²-r²)_+^gamma/r, gamma=(D-4)/2. Its Fourier transform is a
    nonnegative square. Integrating a spherical harmonic against this
    zonal kernel on radius m/2 gives a nonnegative coefficient. At r=0
    use ambient mollification and dominated convergence (the integrable
    chord singularity is bounded by a constant/r on the sphere).
    For v=(p/a)^2, positivity of (-d/dv)^(gamma+1) [p F_z(p)] and
    the endpoint jets represent F_z as just such a positive mixture.
    """
    r,z=sp.symbols("r z")
    g=(d-4)//2
    delta=sp.Poly(1-sp.Rational(a)**2*r*z,r,z)
    H=sp.Poly((1-r)**n*r**i,r,z)*(1+delta)
    for j in range(g+1):
        H=(g+j)*delta.diff(r)*H-delta*H.diff(r)
    return H


def shell_moment(d,a,n,i,j):
    x=F(d-3,2)+i+j
    return a**(d-3+2*j)*math.factorial(n)/(2*math.prod(x+l for l in range(n+1)))


def sphere_cap_numerator(d,a,n,i):
    """Intrinsic cap-overlap proof. On S^(D-2), differentiating the overlap
    of two caps gives -K'(r) proportional to
    (h²-r²)_+^((D-3)/2) / (1-a²zr²)^((D-2)/2).
    This follows by integrating the normal velocity u_1 on the moving cap
    boundary. Powers of order ceil((D-3)/2) are positive mixtures of that
    power by the beta integral. The Jacobian cancels the radial Haar
    denominator and its derivative exactly.
    """
    r,z=sp.symbols("r z")
    delta=sp.Poly(1-sp.Rational(a)**2*r*r*z,r,z)
    num=sp.Poly(r**i*(1-r)**n,r,z)*(1+delta)
    H=sp.Rational(d-4,2)*delta.diff(r)*num-delta*num.diff(r)
    rr=sp.Poly(r,r,z)
    # -d/d(r²) repeated; keep a positive common denominator.
    for j in range((d-2)//2+1):
        H=2*j*H-rr*H.diff(r)
    return H


def intrinsic_shell_moment(d,a,i,j):
    """Normalize the zeroth moment of the basic r^-1 shell to one.
    For j>=-1 the beta ratios are rational, even for half-integer exponents."""
    x=sp.Rational(d-3,2)
    b=sp.Rational(d-3,2)
    # integrals int p^(D-4+2i+2j) (1-p²/a²)^((D-5)/2) dp.
    return a**(2*j)*F(sp.rf(x,i+j)/sp.rf(x+b,i+j))

@lru_cache(None)
def adjoint_weights(d,b):
    """Bound |int psi P| by A(z)/w, w=z J(J+D-3), exactly.

    Twice integrate the Gegenbauer ODE by parts. On p in [0,1] write
    A=1-zp², B=(D-3)/p-(2D-5)zp. Then 4w int psi P =
    int ((B psi)'-(A psi)'') P. The normalized psi=p^b(1-p²)^2
    has vanishing boundary terms at both ends (b>=2). Convexity of
    the L1 norm gives A(z) <= (1-z)A(0)+z A(1).
    """
    p=sp.Symbol("p")
    norm=F(1,b+1)-F(2,b+3)+F(1,b+5)
    psi=p**b*(1-p*p)**2/sp.Rational(norm)
    cs=[]
    for z0 in (0,1):
        A=1-z0*p*p;B=(d-3)/p-(2*d-5)*z0*p
        poly=sp.Poly(sp.diff(B*psi,p)-sp.diff(A*psi,p,2),p)
        deg=poly.degree()
        total=F(0)
        for k in range(16):
            co=[sum(F(v)*bm(power,deg,F(k,16),F(k+1,16))[i] for (power,),v in poly.terms())
                for i in range(deg+1)]
            total+=sum(map(abs,co))/F(16*(deg+1)*4)
        cs.append(total)
    moments=[(F(1,b+1+2*j)-F(2,b+3+2*j)+F(1,b+5+2*j))/norm for j in range(18)]
    return moments,cs

@lru_cache(None)
def exact_gravity_table(d,degree=3,kmax=5,threshold=18,tail=6,radius=F(1),extra=False,shell=False,intrinsic=False,adjoint=False,taylor=7,positive_B0=True,endpoint=False,harmonics=False):
    # Split the physical cone into individual low spins plus bounded/unbounded
    # w=C*z. In the bounded part use odd Taylor lower polynomials of P_J;
    # above threshold we retain its proven nonnegative gravity integral.
    w,z=sp.symbols("w z");a=radius;n=(d-1)//2+2
    base,labels=circular_terms(d,degree)
    nulls=[sum(sp.Rational(v)*z**(n-i)*w**i for i,v in enumerate(arr)) for n,arr in base[4:]]
    if intrinsic and not shell:n=(d-2)//2+2-int(endpoint)
    if shell and d not in (6,10):raise ValueError("shell profile currently supports even D=6,10")
    if shell:n=(d-4)//2+1
    count=kmax+1;num_contact=3
    mpows=[[a**(d-2+2*j)*beta_int(d-3+i+2*j,n) for j in range(18)] for i in range(count)]
    costs=[a**(d-4)*beta_int(d-5+i,n) for i in range(count)]
    if shell:
        mpows=[[shell_moment(d,a,n,i,j) for j in range(18)] for i in range(count)]
        costs=[shell_moment(d,a,n,i,-1) for i in range(count)]
    if intrinsic and shell:
        mpows=[[intrinsic_shell_moment(d,a,i,j) for j in range(18)] for i in range(count)]
        costs=[intrinsic_shell_moment(d,a,i,-1) for i in range(count)]
    # Unit-normalized improved B0 weights. With positive multipliers use
    # 1-K0 = int v [(1+y/(2(1-y)))(1-P) - y/(2(1+y))].
    cpows=[[F(b+1,b+1+2*j) for j in range(18)] for b in (1,3,7)]
    adj=[adjoint_weights(d,b) for b in (d-3,d-1,d+1)] if adjoint else []
    cpows.extend(m for m,_ in adj)
    positive=[ [intrinsic_shell_moment(d,r,0,j) for j in range(18)]
               for r in (F(1),F(3,4),F(1,2)) ] if positive_B0 else []
    num_contact=len(cpows)+len(positive)
    Taylor=[v_w(d,i,w,z) for i in range(17)]
    # The optional z² auxiliary profile makes the all-spin nonnegative
    # gravity integral apply to wG+z² e, with e>=0. In the high-w
    # regime subtracting int e(1-y/2) is safe since P<=1.
    ec=[kmax//2,kmax] if extra else []
    def cols(L,mode):
        if mode=="high":
            G=[0]*count
            mean=sp.Rational(d-3,2)
            denom=sp.Rational(d-2,2)
            # Gegenbauer's Laplace integral gives |P_J(1-2y)| <=
            # E[(1-4y(1-y)(1-t²))^3], J>=6, E[(1-t²)^l]=(mean)_l/(denom)_l.
            yy=sp.Symbol("yy")
            smooth=1-sum(sp.binomial(3,i)*(-4*yy*(1-yy))**i*sp.rf(mean,i)/sp.rf(denom,i)
                         for i in range(4))
            smooth=sp.Poly((1+yy/2)*smooth-yy*(1-yy+yy**2)/2,yy)
            B=[sum(sp.Rational(q)*m[i]*z**i for (i,),q in smooth.terms()) for m in cpows]
            # Opposite-sign B0 null, psi=(1-p²) w_shell. Since P-1<=0,
            # replace (2-y)/(2(1-y)) by (2-p²)/(2(1-p²)).
            # int w_shell*(1-p²/2)*P>=0 by the latitude addition theorem.
            B.extend(-1+m[1]/2+z*(m[1]-m[2])/2-z*z*(m[2]-m[3])/2 for m in positive)
            E=[-mpows[i][0]+z*mpows[i][1]/2 for i in ec]
            block=[*G,*E,*B,*nulls,1,z*z/2,(sp.Rational(3,2)*z-2*w/sp.Integer(d-2))*z*z]
            if adj:
                block=[w*x for x in block]
                for idx,(m,(a0,a1)) in enumerate(adj):
                    block[count+len(ec)+3+idx]=w*(1-z*m[1]/2)-((1-z)*a0+z*a1)
            return block
        G=[sum((-1)**i*Taylor[i]*(m[i]-z*m[i+1]/2) for i in range(L+1)) for m in mpows]
        even=L if mode=="discrete" else L-1
        B=[-z*(m[1]-z*m[2]+z**2*m[3])/2+
           sum((-1)**(i+1)*Taylor[i]*(m[i]+z*m[i+1]/2) for i in range(1,even+1)) for m in cpows]
        B.extend(sum((-1)**i*Taylor[i]*(m[i]-m[i+1]/2) for i in range(1,L+1))+
                 z*(m[1]-m[2])/2-z*z*(m[2]-m[3])/2 for m in positive)
        E=[0]*len(ec)
        tar=[1,z*z/2,(sp.Rational(3,2)*z-2*w/sp.Integer(d-2))*z*z]
        return [*G,*E,*[z*z*x for x in B],*[z*z*x for x in nulls],*[z*z*x for x in tar]]
    # Spherical positive definiteness for the gravity integral. W_G >=0
    # follows also from the v=0 endpoint of the ball representation.
    polys=[angular_numerator(d,a,n,k,False,"balls",True) for k in range(count)]
    if shell:polys=[shell_numerator(d,a,n,i) for i in range(count)]
    if intrinsic and not shell:polys=[sphere_cap_numerator(d,a,n,i) for i in range(count)]
    if intrinsic and shell:
        # The two-shell covariance on S^(D-2) is proportional to
        # (h²-r²)_+^((D-5)/2)/(r*(1-a²zr²)^((D-4)/2)). This follows
        # by imposing the two equal latitude delta functions; their
        # determinant is sin(theta). Haar cancellation leaves the simple
        # cusp weight above. 2-y=(3+x)/2 is also positive definite.
        # Choose profiles r^(2i)(1-r²)^s by allowing ONLY combinations
        # A(v) with nonnegative coefficients in powers of (1-v); each
        # extra power is a positive mixture of smaller-radius shells.
        if extra:raise ValueError("intrinsic shell does not require a correcting profile")
        u,zz=sp.symbols("r z")
        polys=[sp.Poly(u**i,u,zz) for i in range(count)]
    polys.extend(polys[i]*sp.Poly(polys[0].gens[1]**2,*polys[0].gens) for i in ec)
    nr,nz=(max(p.degree(var) for p in polys) for var in polys[0].gens)
    gs=[refined_table(p,nr,nz,1) for p in polys]
    if intrinsic and shell:
        gs=[[F((-1)**j*math.comb(i,j)) if j<=i else F(0) for j in range(count)] for i in range(count)]
    if harmonics and shell and intrinsic:
        # Restrict a positive-definite zonal kernel to a common latitude.
        # Nonnegative transverse Gegenbauer components of the polynomial
        # multiplier preserve the nonnegative spherical average. Its
        # pointwise sign (needed by the Taylor bound) is checked separately.
        t=sp.Symbol("t")
        spin=[sp.Poly(sp.gegenbauer(l,sp.Rational(d-4,2),1-2*t),t) for l in range(count)]
        gs=[]
        for i in range(count):
            coeff=[sum(F(c)*intrinsic_shell_moment(d,F(1),i+j,0) for (j,),c in P.terms()) for P in spin]
            coeff.extend(F(math.comb(j,i),math.comb(kmax,i)) if i<=j else F(0) for j in range(count))
            gs.append(coeff)
    pad=(F(0),)*(num_contact+len(nulls)+3)
    rows=[row+pad for row in zip(*gs) if any(row)]
    if endpoint:
        assert intrinsic and not shell and not extra
        rows.append(tuple([F(1)]*count+[F(0)]*(num_contact+len(nulls)+3)))
    # Enforce nonnegative improved-B0 multipliers for the inequality used below.
    for j in range(num_contact+len(ec)):
        rows.append(tuple(F(i==count+j) for i in range(count+len(ec)+num_contact+len(labels)+3)))
    for j in range(0,tail,2):
        c=j*(j+d-3); polys=[sp.Poly(sp.sympify(p).subs(w,c*z),z) for p in cols(j,"discrete")]
        deg=max(p.degree() for p in polys)
        for kk in range(8):
            bern=[tuple(sum(F(v)*e for (power,),v in p.terms() if v
                            for e in [bm(power,deg,F(kk,8),F(kk+1,8))[i]]) for i in range(deg+1))
                  for p in polys]
            rows.extend(zip(*bern))
    Ctail=F(tail*(tail+d-3))
    split=F(threshold)
    assert split<Ctail
    high=cols(0,"high"); low=cols(taylor,"bounded")
    deg=max(degree+2,taylor+2,tail+2)
    for which,start,end in [(low,F(0),split),(high,split,Ctail)]:
        tab=compact_box_tar(which,deg,w,z,split,Ctail,"low")
        for i in range(6):
            for j in range(2):
                box=(start+(end-start)*F(i,6),start+(end-start)*F(i+1,6),F(j,2),F(j+1,2))
                rows.extend(box_rows(tab,deg,box))
    tab=compact_box_tar(high,deg,w,z,split,Ctail,"high")
    for i in range(2):
        for j in range(2):
            rows.extend(box_rows(tab,deg,(F(i,2),F(i+1,2),F(j,2),F(j+1,2))))
    rows=tuple(dict.fromkeys(r for r in rows if any(r)))
    return rows,labels,[*costs,*([F(0)]*(len(ec)+num_contact+len(labels)))]


def exact_gravity(d,degree,kmax,threshold,tail=6,radius=F(1),extra=False,direction=(1,0,0),shell=False,intrinsic=False,adjoint=False,taylor=7,positive_B0=True,endpoint=False,harmonics=False):
    rows,labels,cost=exact_gravity_table(d,degree,kmax,threshold,tail,radius,extra,shell,intrinsic,adjoint,taylor,positive_B0,endpoint,harmonics)
    rhs=[sum(v*x for v,x in zip(direction,r[-3:])) for r in rows]
    coeff=exact_lp([r[:-3] for r in rows],rhs,cost)
    assert all(sum(x*y for x,y in zip(r,coeff))>=b for r,b in zip(rows,rhs))
    k0=kmax+1+2*int(extra)
    return dict(dimension=d,null_degree=degree,radial_degree=kmax,threshold=threshold,spin_tail=tail,
                radius=str(radius),upper=str(sum(x*y for x,y in zip(cost,coeff))),
                gravity_poly=list(map(str,coeff[:kmax+1])),
                extra=extra,shell=shell,intrinsic=intrinsic,adjoint=adjoint,taylor=taylor,positive_B0=positive_B0,endpoint=endpoint,harmonics=harmonics,direction=list(direction),aux_coefficients=list(map(str,coeff[kmax+1:k0])),
                B0_coefficients=list(map(str,coeff[k0:k0+3+3*int(adjoint)+3*int(positive_B0)])),
                nulls=dict(zip(labels,map(str,coeff[k0+3+3*int(adjoint)+3*int(positive_B0):]))),exact_rows=len(rows))

SPECTRUM_PATH=ROOT/"results/sdp_same_spectrum_models.json"


def spectrum_coefficients(record):
    return [(int(a),int(b),F(v)) for pair,v in record["coefficients"].items()
            for a,b in [pair.split(",")]]


def spectrum_wilson(record):
    with mp.workdps(80):
        zeta3=mp.zeta(3)
        g0,g2,g3=2*zeta3,mp.zeta(5),2*zeta3**2
        for a,b,c in spectrum_coefficients(record):
            g=mpq(c/F(math.prod(range(a,b)))**3)
            g0+=g
            g2+=g*mpq(sum(F(1,2*k**2) for k in range(a,b)))
            h=sum(F(1,k**3) for k in range(1,a))+sum(F(1,k**3) for k in range(1,b))
            g3+=g*(2*zeta3-mpq(h))
        return {k:mp.nstr(x,60) for k,x in zip(("g0","g2","g3","g3_over_g0"),(g0,g2,g3,g3/g0))}


@lru_cache(None)
def same_spectrum_coordinates(d):
    """U8 witnesses also descend to lower dimensions by spherical restriction."""
    result=[]
    for r in json.loads(SPECTRUM_PATH.read_text())["models"]:
        if r["dimension"]<d:continue
        checked=r.get("extended_check",{}).get("max_level",r["max_level"])
        result.append(dict(model_id=r["model_id"],unitarity_status=f"Exact partial-wave checks through level {checked}",
                           wilson_50d=spectrum_wilson(r)))
    return result


def verify_same_spectrum():
    """Replay U8 through level 36 and independently extend the complete spin check to 64."""
    def times_x(d,cs):
        out=[F(0)]*(len(cs)+1)
        for j,c in enumerate(cs):
            if not c:continue
            out[j+1]+=c*F(j+d-3,2*j+d-3)
            if j:out[j-1]+=c*F(j,2*j+d-3)
        return out

    @lru_cache(None)
    def residue(d,a,b,n):
        if n<a:return ()
        cs=[F((-1)**(n-a), math.factorial(n-a)*math.factorial(n+b-1))]
        for i in range(n+a-b):
            # A pair of linear Pochhammer factors multiplies by q²-(n x/2)².
            xs=times_x(d,times_x(d,cs))
            q=F(2*b+2*i-n,2)
            cs=[(q*q*cs[j] if j<len(cs) else 0)-F(n*n,4)*x for j,x in enumerate(xs)]
        return tuple(cs[::2])

    catalog=json.loads(SPECTRUM_PATH.read_text())
    for r in catalog["models"]:
        d=r["dimension"]
        coefficients=spectrum_coefficients(r)
        leading=1+sum((-1)**(a+1)*c for a,b,c in coefficients if b==a+1)
        assert leading>=0
        worst=None
        for n in range(1,65):
            vs=[-x for x in residue(d,0,1,n)]
            assert min(vs)>0
            total=vs.copy()
            for a,b,c in coefficients:
                for j,v in enumerate(residue(d,a,b,n)):
                    total[j]+=c*v
            level=min((v/base,n,2*j) for j,(v,base) in enumerate(zip(total,vs)))
            worst=min(worst,level) if worst else level
            if n==r["max_level"]:
                assert worst[0]==F(r["minimum_relative_residue"])>=0
                assert list(worst[1:])==r["minimum_at"]
            if worst[0]<0:
                raise ArithmeticError(f"{r['model_id']}: negative residue at level {n}, spin {level[2]}")
        r["wilson_60d"]=spectrum_wilson(r)
        r["extended_check"]=dict(max_level=64,partial_waves=64*65//2,minimum_relative_residue=str(worst[0]),
                                 minimum_at=list(worst[1:]),limiting_leading_trajectory_relative_residue=str(leading))
    catalog["unitarity_scope"]="U8 exact checks through level 36, independently replayed and extended to 64. All even spins and the leading trajectory limit were checked; full-tower unitarity remains open."
    save_json(SPECTRUM_PATH,catalog)
    same_spectrum_coordinates.cache_clear()


def models(d):
    allmodels=json.loads((ROOT/"results/track2_unitarity_map.json").read_text())["models"]
    eligible=[m for m in allmodels if m["has_graviton_pole_8piG_eq_1"] and m["s3_crossing_symmetric"]
            and m["superconvergent_o_s_minus_2"] and (m["dimension_valid_up_to"] or 0)>=d]
    path=ROOT/"results/phase2_uniqueness_tests.json"
    if path.exists():
        polygons=json.loads(path.read_text())["test_5_2d_polygon"]
        for dim,key in ((10,"D10_exact_quadrilateral"),(4,"D4_polygon_n35")):
            if d>dim:continue
            for i,vertex in enumerate(polygons[key]["vertices"]):
                e,f=(mpq(F(str(vertex.get(k+"_exact",vertex[k])))) for k in ("eps1","eps2"))
                z=mp.zeta(3)
                eft=(2*z-e-f/8,mp.zeta(5)-e/2-f/64,2*z*z+e*(1-2*z)+f*(mp.mpf(17)/64-z/4))
                eligible.append(dict(model_id=f"Sat2_D{dim}_v{i+1}",
                    unitarity_status="Track 2 polygon candidate",wilson_50d=dict(zip(("g0","g2","g3"),map(lambda a:mp.nstr(a,60),eft)))))
    return eligible+same_spectrum_coordinates(d)


def check_models(d,direction,upper,ratio=False):
    margins={}
    for m in models(d):
        vals=m["wilson_50d"]
        v=[mp.mpf(vals[n]) for n in ("g0","g2","g3")]
        if ratio:
            x=v[2]/v[0]
        else:
            x=sum(i*j for i,j in zip(direction,v))
        margins[m["model_id"]]=mpq(upper)-x
    return dict(model_count=len(margins),minimum=mp.nstr(min(margins.values()),55),
                nearest=min(margins,key=margins.get),VS_margin=mp.nstr(margins["VS_M1"],55))


def sampled_run(d,n,basis=10):
    s=CoupledSDP(d,156,basis,n)
    ref=s.solve([1,0,0],False)
    vscheck={}
    dirs={(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)}
    for which in (1,2):
        for a in (-2,-1,1,2):
            for b in (-4,-2,-1,1,2,4):
                if math.gcd(abs(a),abs(b))==1:
                    v=[a,0,0];v[which]=b;dirs.add(tuple(v))
        for b in (8,16,32,64):
            v=[1,0,0];v[which]=-b;dirs.add(tuple(v))
    out=[]
    for v in sorted(dirs,key=lambda v:(v!=(1,0,0),v)):
        q=s.solve(v)
        if "upper" not in q:
            q=retry_direction(d,v)
        if "upper" in q:
            q["model_check"]=check_models(d,v,F(str(q["upper"])))
            q["passes_holdout_and_models"]=(float(q["model_check"]["minimum"])>=-1e-8
                                             and q.get("holdout_min_scaled",0)>=-1e-5)
        out.append(dict(direction=list(v),**q))
    return dict(dimension=d,null_degree=n,gram_size=basis,quadrature_order=156,
                train_atoms=len(s.raw),holdout_atoms=len(s.test),
                baseline_Bminus2_B0=ref,walls=out,
                guarantee="PSD autoconvolution at every asymptotic impact parameter. Finite-mass positivity tested at the reported atoms. No continuum optimality claim.")


def retry_direction(d,v):
    for degree in (4,3):
        solver=CoupledSDP(d,168,8,degree)
        q=solver.solve(v)
        if "upper" in q:
            q["retry_settings"]=dict(order=168,radial_gram_size=8,null_degree=degree)
            return q
    return q


def spectrum_primal(d,degree):
    base,labels=circular_terms(d,degree)
    data=[];atoms=[]
    for j in [*range(0,30,2),32,40,50,64,100,200]:
        c=j*(j+d-3)
        points={F(i,48) for i in range(1,49)}
        if c:
            points.update(F(i,2*c) for i in range(1,100) if i<=2*c)
            points.update(F(i,c) for i in range(50,min(c+1,800),8))
        spin=[sum(F(v)*c**i for i,v in enumerate(arr)) for n,arr in base]
        for z in sorted(points):
            data.append(tuple(z**n*v for (n,_),v in zip(base,spin)))
            atoms.append((j,z))
    lhs=[(r[0],*r[4:]) for r in data]; rhs=[1]+[0]*len(labels)
    a=np.array(lhs,float).T;b=np.array(rhs,float);v=np.array([r[2] for r in data],float)
    scale=np.maximum(1,np.maximum(abs(v),np.max(abs(a),axis=0)))
    a/=scale;v/=scale;rows=np.max(abs(a),axis=1);a/=rows[:,None];b/=rows
    opt=linprog(-v,A_eq=a,b_eq=b,bounds=(0,None),method="highs",
                options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    if not opt.success:return None
    active=[i for i,x in enumerate(opt.x) if x>0]
    if len(active)!=len(rhs):return None
    matrix=sp.Matrix([lhs[i] for i in active]).T
    if matrix.to_DM().rank()!=len(rhs):return None
    weights=list(map(F,matrix.inv(method="DM")*sp.Matrix(rhs)))
    if min(weights)<0:return None
    val=sum(data[i][2]*w for i,w in zip(active,weights))
    return dict(dimension=d,degree=degree,g3_over_g0=str(val),
                atoms=[dict(J=atoms[i][0],z=str(atoms[i][1]),weight=str(w)) for i,w in zip(active,weights)],
                scope="Finite positive spectrum satisfying the specified forward contact nulls only. A lower bound on that relaxation's maximum, not a claimed gravitational amplitude.")


def write_samples():
    mp.mp.dps=80
    path=ROOT/"results/phase2_coupled_bounds.json"
    data={}
    for d in (10,6,5):
        data[str(d)]=sampled_run(d,6,10)
        path.write_text(json.dumps(data,indent=2)+"\n")
        print("wrote sampled",d,flush=True)

CERT_PATH=ROOT/"results/phase2_lean_certs_astra.json"
DATA_PATH=ROOT/"results/phase2_coupled_bounds.json"


def save_json(path,data):
    temp=path.with_suffix(".tmp")
    temp.write_text(json.dumps(data,indent=2)+"\n")
    temp.replace(path)


def make_certs():
    mp.mp.dps=80
    data=dict(schema=1,normalization="M=8*pi*G=1, dnu=2*rho dm²/(pi*m²), z=1/m², C=J(J+D-3), w=z*C",
              sign="ratio: upper - z³(3/2-2C/(D-2)) + sum nulls >= 0",
              ratio=[],gravity=[],relaxation_spectra=[],null_polynomials={},
              mass_spin_proof="Low even spins are checked by exact mass Bernstein coefficients. At J>=spin_tail, split w at C_tail. Below use u=z*C_tail/w in [0,1]; above use t=C_tail/w in [0,1] and multiply by t^degree. Exact tensor Bernstein positivity covers all masses and all even spins. All null coefficients below use ascending Casimir power, with separate mass powers.",
              gravity_proof="The scalar shell measure is Beta((D-3)/2,(D-3)/2) in p²/a². Two independent points on the same latitude give int P_J(1-2zp²)=P_J(sqrt(1-za²))². The angular multiplier (2-zp²) is positive definite, as are nonnegative mixtures of narrower shell measures. D5 uses cap intersection covariances; the boundary flux gives -K_h'(p) proportional to (h²-p²)_+^((D-3)/2)/(1-zp²)^((D-2)/2). The exact polynomial derivative test in sphere_cap_numerator certifies a positive mixture of such covariances. Odd Taylor lower bounds plus compact Bernstein checks enforce the coupled null dual, including the finite-spin and finite-impact regimes.",
              origin="Pure VS rescaling f_L=L^3 f_VS(Ls,Lt), 0<L<1, preserves unit graviton normalization and sends all contacts to zero. A positive admixture of gap-one VS tending to zero retains an exact pole at the unit gap. Thus the origin lies in the closure and there is no universal positive lower on g0 alone.")
    for d in (10,4,6,5):
        base,labels=circular_terms(d,8)
        data["null_polynomials"][str(d)]={name:dict(mass_power=n,casimir_coefficients=list(map(str,arr)))
                                            for (n,arr),name in zip(base[4:],labels)}
        for n in (6,8):
            options=[]
            for tail,sub in ((8,8),(14,12),(12,24)):
                try:options.append(ratio_certificate(d,n,tail,sub))
                except ArithmeticError:continue
            if not options: raise ArithmeticError(f"No verified ratio face D={d}, degree={n}")
            c=min(options,key=lambda q:F(q["upper"]))
            c["model_check"]=check_models(d,None,F(c["upper"]),True)
            assert float(c["model_check"]["minimum"])>0
            data["ratio"].append(c)
            p=spectrum_primal(d,n)
            if p is None:raise ArithmeticError("positive relaxation spectrum not recovered")
            data["relaxation_spectra"].append(p)
            assert F(p["g3_over_g0"])<=F(c["upper"])
            save_json(CERT_PATH,data)
        if d==4:continue
        # Best combined gravity face plus tilted faces of both projections.
        # Finite exact vertices from each trial must pass before comparison.
        settings=[(8,1 if d>5 else 7,36 if d==10 else 24,8,11),
                  (5,3 if d>5 else 7,21 if d==10 else 12,6,7)]
        options=[]
        for n,k,h,j,t in settings:
            try:options.append(exact_gravity(d,n,k,h,tail=j,shell=d>5,intrinsic=True,adjoint=True,taylor=t))
            except (ArithmeticError,AssertionError):continue
        if not options:raise ArithmeticError("no verified gravity normalization")
        primary=min(options,key=lambda q:F(q["upper"]))
        allg=[primary]
        # These settings are common to every direction and re-use the exact
        # same mass-spin tableau, without resampling or assuming monotonicity.
        for plane in (1,2):
            for a,b in [(0,1),(0,-1),(-1,1),(-1,2),(1,1),(1,2),
                        (1,-1),(1,-2),(1,-4),(1,-8),(1,-16),(1,-32)]:
                v=[a,0,0];v[plane]=b
                try:
                    q=exact_gravity(d,4,3 if d>5 else 6,16 if d==10 else 12,
                                    direction=tuple(v),shell=d>5,intrinsic=True,adjoint=True)
                    allg.append(q)
                except (ArithmeticError,AssertionError):continue
        for c in allg:
            c["model_check"]=check_models(d,c["direction"],F(c["upper"]))
            assert float(c["model_check"]["minimum"])>=-1e-65
        data["gravity"].extend(allg)
        save_json(CERT_PATH,data)
        print("certified",d,len(allg),"gravity faces",flush=True)
    return data


def verify():
    saved=json.loads(CERT_PATH.read_text())
    mp.mp.dps=80
    assert {(q["dimension"],q["degree"]) for q in saved["ratio"]}=={(d,n) for d in (4,5,6,10) for n in (6,8)}
    assert len(saved["gravity"])>=3 and {q["dimension"] for q in saved["gravity"]}=={5,6,10}
    assert len(saved["relaxation_spectra"])==8
    for q in saved["ratio"]:
        d,n=q["dimension"],q["degree"]
        base,names=circular_terms(d,8)
        expected={name:dict(mass_power=order,casimir_coefficients=list(map(str,coeffs)))
                  for (order,coeffs),name in zip(base[4:],names)}
        assert expected==saved["null_polynomials"][str(d)]
        rows,labels=joint_rows(d,n,q["spin_tail"],q["subdivision"])
        xs=[F(q["upper"]),*(F(q["nulls"][k]) for k in labels)]
        assert min(sum(a*b for a,b in zip((r[0],*r[4:]),xs))-r[2] for r in rows)>=0
        assert F(q["strict_upper"])-xs[0]==F(q["strict_pointwise_margin"])>0
        assert float(check_models(d,None,xs[0],True)["minimum"])>0
    for p in saved["relaxation_spectra"]:
        d,n=p["dimension"],p["degree"]
        poly,labels=circular_terms(d,n)
        moments=[F(0)]*len(poly)
        for atom in p["atoms"]:
            j=atom["J"]; z=F(atom["z"]);wt=F(atom["weight"]);c=j*(j+d-3)
            assert j>=0 and not j%2 and 0<z<=1 and wt>=0
            for i,(order,cs) in enumerate(poly):
                moments[i]+=wt*z**order*sum(F(a)*c**k for k,a in enumerate(cs))
        assert moments[0]==1 and not any(moments[4:]) and moments[2]==F(p["g3_over_g0"])
    for c in saved["gravity"]+saved["ratio"]:
        assert F(c["short_strict_upper"])-F(c["upper"])==F(c["short_strict_gap"])>0
    for c in saved["gravity"]:
        args=(c["dimension"],c["null_degree"],c["radial_degree"],c["threshold"],c["spin_tail"],
              F(c["radius"]),c["extra"],c["shell"],c["intrinsic"],c["adjoint"],c["taylor"],c["positive_B0"],c.get("endpoint",False),c.get("harmonics",False))
        rows,labels,cost=exact_gravity_table(*args)
        xs=list(map(F,[*c["gravity_poly"],*c["aux_coefficients"],*c["B0_coefficients"],*(c["nulls"][k] for k in labels)]))
        assert len(xs)==len(cost) and sum(x*y for x,y in zip(xs,cost))==F(c["upper"])
        v=c["direction"]
        assert min(sum(a*b for a,b in zip(r,xs))-sum(a*b for a,b in zip(v,r[-3:])) for r in rows)>=0
        assert float(check_models(c["dimension"],v,F(c["upper"]))["minimum"])>=-1e-65
    print(f"Replayed {len(saved['ratio'])} exact ratio duals, {len(saved['relaxation_spectra'])} positive spectra, {len(saved['gravity'])} coupled gravity faces.",flush=True)


def refine_samples(edges_only=False):
    """Enlarge the impact-positive Gram cone and audit the g0 witnesses."""
    data=json.loads(DATA_PATH.read_text())
    mp.mp.dps=80
    settings_all=[(10,[(6,16,0),(6,20,0),(6,24,0),(8,15,1)]),
                       (6,[(6,10,0),(6,14,0)]),(5,[(6,8,0),(6,12,0)])]
    if edges_only:settings_all=[(10,[(6,16,0,40),(6,16,0,64),(6,16,0,96)])]
    for d,settings in settings_all:
        ds=data[str(d)]
        trials=ds.get("gravity_trials",[]) if edges_only else []
        for setting in settings:
            n,k,ell=setting[:3]
            grid=setting[3] if len(setting)>3 else 0
            s=CoupledSDP(d,180,7,n,k,ell,grid)
            masses=np.unique(np.r_[np.linspace(1,3,31),np.geomspace(3,30000,110)])
            spins=[*range(0,62,2),76,90,104,124,148,174,196,224,260,300]
            audit=s.columns(masses,spins)
            # An expanded spin range is also incorporated directly into the fit.
            s.raw=np.vstack([s.raw,audit[::7]])
            q=s.solve([1,0,0])
            if "upper" in q:
                v=np.concatenate([*(np.array(g)[np.triu_indices(len(g))] for g in q["grams"]),
                                  q["B0_multipliers"],q["B2_multipliers"],q["forward_null_multipliers"]])
                residual=audit[:,:-3]@v-audit[:,-3]
                q["audit_min"]=float(np.min(residual))
                q["audit_worst_m2"]=float(masses[np.argmin(residual)%len(masses)])
                q["audit_worst_spin"]=int(spins[np.argmin(residual)//len(masses)])
                q["model_check"]=check_models(d,[1,0,0],F(str(q["upper"])))
                q["passes_mesh"]=q["audit_min"]>=-1e-6 and q["holdout_min_scaled"]>=-1e-5 and float(q["model_check"]["minimum"])>0
            q.update(null_degree=n,shell_count=k,shell_harmonic_max=ell,radial_gram_size=7,quadrature_order=180,
                     radial_grid=grid,audit_spins=spins,audit_m2_min=1,audit_m2_max=30000,audit_atoms=len(audit),audit_fit_stride=7)
            trials.append(q)
            print("gravity trial",d,k,ell,q.get("upper"),q.get("audit_min"),q.get("passes_mesh"),flush=True)
            ds["gravity_trials"]=trials
            save_json(DATA_PATH,data)


def polish_certs(data):
    mp.mp.dps=80
    candidates=[c for c in data["gravity"] if c["dimension"]==5 and c["direction"]==[1,0,0]]
    best=min(candidates,key=lambda c:F(c["upper"]))
    for n,k,h,j,t in [(5,10,12,6,7),(8,10,24,8,11)]:
        try:
            c=exact_gravity(5,n,k,h,tail=j,intrinsic=True,adjoint=True,taylor=t,endpoint=True)
        except (ArithmeticError,AssertionError):
            continue
        if F(c["upper"])<F(best["upper"]):
            best=c
    for i,c in enumerate(data["gravity"]):
        if c["dimension"]==5 and c["direction"]==[1,0,0]:data["gravity"][i]=best
    for q in data["ratio"]+data["gravity"]:
        q["model_check"]=check_models(q["dimension"],q.get("direction"),F(q["upper"]),"direction" not in q)
        assert float(q["model_check"]["minimum"])>=0 and float(q["model_check"]["VS_margin"])>0
    short_caps(data)
    save_json(CERT_PATH,data)


def short_caps(data):
    """Short strictly relaxed rational constants, suited to Lean statements."""
    for q in data["gravity"]+data["ratio"]:
        upper=F(q["upper"])
        cap=F(1+upper.numerator*10**6//upper.denominator,10**6)
        q["short_strict_upper"]=str(cap)
        q["short_strict_gap"]=str(cap-upper)
    data["model_reference"]="Track 2 models, two-satellite polygon vertices and the ten rational U8 same-spectrum combinations in sdp_same_spectrum_models.json. U8 partial-wave positivity was independently checked through level 64. D4 polygon inputs retain their reported parameter precision."
    data["verification"]="Exact rational Bernstein replay in Python. Spherical addition/cap covariance and Taylor inequalities are the analytic kernel lemmas required for the gravity implication. No Phase 2 Lean build is asserted here."


def append_wide_d5():
    data=json.loads(DATA_PATH.read_text())
    d=5
    ds=data[str(d)]
    # A low-order null family keeps the D5 high-spin tail well conditioned.
    s=CoupledSDP(d,190,9,3,0)
    m2=np.unique(np.r_[np.linspace(1,3,41),np.geomspace(3,40000,119)])
    js=[*range(0,46,2),62,82,104,138,176,224,260,312]
    s.test=np.vstack([s.test,s.columns(m2,js)])
    q=s.solve([1,0,0])
    if "upper" in q:
        q.update(null_degree=3,shell_count=0,shell_harmonic_max=0,radial_grid=0,quadrature_order=190,
                 radial_gram_size=9,audit_spins=[*range(0,62,2),76,90,104,124,148,174,196,224,260,300],
                 expanded_fit_mass_count=len(m2),expanded_fit_spins=js)
        ds["gravity_trials"].append(q)
        save_json(DATA_PATH,data)


def repair_gravity_trials():
    """Re-normalize a numerical dual against all finite atoms, with extra points.
    A common positive rescaling preserves positive semidefiniteness and the
    limiting all-impact proof. Its validity at intervening masses is numerical.
    """
    data=json.loads(DATA_PATH.read_text())
    mp.mp.dps=80
    for d in (10,6,5):
        ds=data[str(d)]
        for q in ds.get("gravity_trials",[]):
            if "upper" not in q or "mesh_buffer" in q:continue
            s=CoupledSDP(d,q["quadrature_order"],q["radial_gram_size"],q["null_degree"],
                         q["shell_count"],q["shell_harmonic_max"],q.get("radial_grid",0),
                         q.get("b0_count",7),q.get("b2_count",5))
            masses=np.unique(np.r_[np.linspace(1,3,31),np.geomspace(3,30000,110)])
            audit=s.columns(masses,q["audit_spins"])
            blind_m2=np.r_[1,np.geomspace(1.003,40000,164)]
            blind_J=[*range(0,48,2),54,62,74,92,106,130,148,178,208,236,278,312]
            blind=s.columns(blind_m2,blind_J)
            v=np.concatenate([*(np.array(g)[np.triu_indices(len(g))] for g in q["grams"]),
                              q["B0_multipliers"],q["B2_multipliers"],q["forward_null_multipliers"]])
            mins=[float(np.min((grid[:,:-3]@v)/grid[:,-3])) for grid in [s.raw,s.test,audit,blind]]
            q["mesh_minimum_target_ratios"]=mins
            q["blind_atoms"]=len(blind)
            q["blind_max_m2"]=40000
            q["blind_max_spin"]=312
            # Direction of a small PSD-diagonal repair is chosen by LP.
            # A separate coefficient for each squared radial transform can
            # lift near-zeros without appreciably changing the graviton cost.
            gsizes=[len(g) for g in q["grams"]]
            idx=[];offset=0
            for sz in gsizes:
                i,j=np.triu_indices(sz)
                idx.extend((offset+np.nonzero(i==j)[0]).tolist());offset+=len(i)
            ratios=np.vstack([np.column_stack([grid[:,:-3]@v,grid[:,idx]])/grid[:,-3,None]
                              for grid in (s.raw,s.test,audit,blind)])
            costs=np.r_[q["upper"],s.cost[idx]]
            weights=linprog(costs,A_ub=-ratios,b_ub=-np.ones(len(ratios)),bounds=(0,None),method="highs")
            if weights.success and min(ratios@weights.x)>0:
                normalization=(1+1e-8)/min(ratios@weights.x)
                co=weights.x*normalization
                q.pop("mesh_rescale",None)
                q.pop("repaired_min_target_ratio",None)
                q["mesh_buffer"]=dict(witness_multiplier=float(co[0]),indices=idx,diagonal_additions=co[1:].tolist(),
                                      min_tested_target_ratio=float(min(ratios@co)))
                q["mesh_repaired_upper"]=float(costs@co)
                q["repaired_model_check"]=check_models(d,[1,0,0],F(str(q["mesh_repaired_upper"])))
                print("buffer",d,q["shell_count"],q["mesh_repaired_upper"],flush=True)
                continue
            if min(mins)>0:
                scale=max(1,1/min(mins))*(1+1e-9)
                q["mesh_rescale"]=scale
                q["mesh_repaired_upper"]=q["upper"]*scale
                q["repaired_model_check"]=check_models(d,[1,0,0],F(str(q["mesh_repaired_upper"])))
                q["repaired_min_target_ratio"]=scale*min(mins)
                print("rescaled",d,q["shell_count"],q["mesh_repaired_upper"],mins,flush=True)
        save_json(DATA_PATH,data)


def independent_replay():
    """Re-evaluate selected PSD witnesses at independent nodes and quadrature."""
    data=json.loads(DATA_PATH.read_text())
    for d in (5,6,10):
        candidates=sorted((q for q in data[str(d)]["gravity_trials"] if "mesh_buffer" in q),
                          key=lambda q:q["mesh_repaired_upper"])
        if not candidates:continue
        for q in candidates[:2]:
            s=CoupledSDP(d,384,q["radial_gram_size"],q["null_degree"],q["shell_count"],q["shell_harmonic_max"],
                         q.get("radial_grid",0),q.get("b0_count",7),q.get("b2_count",5),shell_order=40,build_mesh=False)
            v=np.concatenate([*(np.array(g)[np.triu_indices(len(g))] for g in q["grams"]),
                              q["B0_multipliers"],q["B2_multipliers"],q["forward_null_multipliers"]])
            buf=q["mesh_buffer"]
            v*=buf["witness_multiplier"]
            v[buf["indices"]]+=buf["diagonal_additions"]
            v[:len(s.indices[0])]*=s.radial_scale/q["radial_scale"]
            mass=np.unique(np.r_[np.linspace(1,2.5,16),np.geomspace(2.5,41000,45)])
            spins=[*range(0,32,2),40,54,70,92,124,154,198,236,276,312]
            # Batch by spin to limit memory at high shell resolution.
            mratio=math.inf
            for j in spins:
                rows=s.columns(mass,[j])
                val=(rows[:,:-3]@v)/rows[:,-3]
                if min(val)<mratio:
                    mratio=float(min(val));where=[float(mass[np.argmin(val)]),j]
            cost=float(s.cost@v[:len(s.cost)])
            safe=max(1,1/mratio)*(1+1e-8) if mratio>0 else None
            q["independent_replay"]=dict(radial_quadrature_order=384,shell_panel_order=40,atoms=len(mass)*len(spins),
                minimum_target_ratio=mratio,min_at_m2_J=where,reintegrated_cost=cost,scale=safe,
                upper_estimate=max(cost,q["mesh_repaired_upper"])*safe if safe else None)
            print("independent replay",d,q["shell_count"],q.get("radial_grid"),q["independent_replay"],flush=True)
        save_json(DATA_PATH,data)


def attach_psd_factors(data):
    """Store factors as rational decimals, so limiting impact positivity is exact."""
    for d in (5,6,10):
        for q in data[str(d)]["gravity_trials"]:
            replay=q.get("independent_replay",{})
            if replay.get("upper_estimate") is None:continue
            buf=q["mesh_buffer"];off=0;factors=[]
            for gram in q["grams"]:
                g=np.array(gram)*buf["witness_multiplier"]
                n=len(g)
                g[np.diag_indices(n)]+=np.array(buf["diagonal_additions"][off:off+n])
                off+=n
                e,u=np.linalg.eigh(g*replay["scale"])
                factor=u*np.sqrt(np.maximum(e,0))
                factors.append([[format(x,".17g") for x in row] for row in factor])
            replay["psd_factors_rational_decimal"]=factors
            replay["asymptotic_proof"]="Use Q=F F^T with the supplied exact decimal-rational factors. The radial Fourier or spherical harmonic transform is a sum of squares for every real impact parameter. The remaining finite-mass constraints and costs are numerical."
            replay["B0_and_B2_and_null_multiplier_scale"]=buf["witness_multiplier"]*replay["scale"]


def audit_general_pd_candidate():
    """Exact Hankel sign for the reproduced D10 2.93954244 mesh functional.

    Hex preserves the full IEEE solver vector. At rational b the normalized
    Bessel series is alternating with a uniform decreasing absolute term
    beyond the chosen truncation. |P_l(2p-1)|<=1 bounds its integrated tail.
    """
    coefficients="""0x1.56392ef9631c5p+19 -0x1.e95f31ea44193p+20 0x1.7bc6b0bc388e1p+21 -0x1.d3d8fbb132b3dp+21
    0x1.01de380bb2659p+22 -0x1.fce904abe14d3p+21 0x1.d6a20c7b38251p+21 -0x1.8d7ffb78c5d0ap+21
    0x1.3c05806c8e186p+21 -0x1.cae97c8540d6ap+20 0x1.340f5b41cb3c4p+20 -0x1.76c3dfa47e966p+19
    0x1.8daee825eaf77p+18 -0x1.7c8128ab4de51p+17 0x1.030f2d2a3b34ep+16 -0x1.523b4a74449c2p+14""".split()
    c=[F.from_float(float.fromhex(x)) for x in coefficients]
    power=[sum(c[l]*(-1)**(l-i)*math.comb(l,i)*math.comb(l+i,i) for l in range(i,len(c)))
           for i in range(len(c))]
    def integral(k):
        return sum(F(2)*x/math.prod(range(8+2*k+i,11+2*k+i)) for i,x in enumerate(power))
    b=F(151,10);N=56
    term=F(1);total=F(0)
    for k in range(N+1):
        total+=term*integral(k)
        term*= -b*b/(4*(k+1)*(k+4))
    assert b*b<4*(N+2)*(N+5)
    error=abs(term)*sum(map(abs,c))/360
    assert total+error < F(-11,10**6)
    return dict(source="phase2_tight_certs.solve_phase2_general_pd_D(10,16,12,8,2)",
                reported_mesh_cost=2.9395424442697724,legendre_coefficients_ieee_hex=coefficients,
                profile="p^7(1-p)^2 times sum c_l L_l(2p-1); impact transform integrates normalized 48 J3(bp)/(bp)^3",
                impact_parameter=str(b),series_last_index=N,partial_sum=str(total),error_bound=str(error),
                transform_decimal=float(total),strict_upper="-11/1000000",
                consequence="This particular functional violates all-impact positivity between b=15.0 and b=15.2.")

def synthesize():
    from plot_islands import clip
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    from matplotlib.patches import Patch
    mp.mp.dps=80
    data=json.loads(DATA_PATH.read_text())
    cert=json.loads(CERT_PATH.read_text())
    attach_psd_factors(data)
    r2=json.loads((ROOT/"results/lean_certificates_r2.json").read_text())
    out=ROOT/"plots"
    out.mkdir(exist_ok=True)
    fig,axes=plt.subplots(2,3,figsize=(13,7.9),layout="constrained")
    facecol,inner="#ddd5c5","#9ac8de"
    cols=["#78592f","#15617d"]
    for col,d in enumerate((5,6,10)):
        ds=data[str(d)]
        certs=[q for q in cert["gravity"] if q["dimension"]==d]
        cap=next(q for q in certs if q["direction"]==[1,0,0])
        for q in ds["walls"]:
            if "upper" in q:
                if q.get("status")=="solver_error":q.pop("status")
                q["model_check"]=check_models(d,q["direction"],F(str(q["upper"])))
                q["passes_holdout_and_models"]=(float(q["model_check"]["minimum"])>=-1e-8
                                                and q.get("holdout_min_scaled",0)>=-1e-5)
        gravity=[q for q in ds.get("gravity_trials",[]) if "mesh_repaired_upper" in q]
        baseline=next(q for q in ds["walls"] if q["direction"]==[1,0,0])
        audited=[q for q in gravity if q.get("independent_replay",{}).get("upper_estimate") is not None]
        def estimate(q):return q.get("independent_replay",{}).get("upper_estimate",q["mesh_repaired_upper"])
        best=min(audited or gravity,key=lambda q:q["independent_replay"]["upper_estimate"] if audited else q["mesh_repaired_upper"],default=None)
        est=baseline["upper"]
        basis="radial only; standard validation mesh"
        ds["gravity_summary_original_mesh"]=est
        if best and estimate(best) is not None and estimate(best)<float(F(cap["upper"])):
            est=estimate(best)
            basis=(f"radial Gram plus {best['shell_count']} transverse radii" if best["shell_count"] else "radial Gram")+"; expanded finite mesh"
        ds["gravity_summary"]=dict(exact_upper=cap["upper"],sampled_upper_estimate=est,
                                   sampled_basis=basis,origin_in_closure=True)
        ds["gravity_summary"]["exact_upper_decimal_outward_6dp"]=math.ceil(float(F(cap["upper"]))*1e6)/1e6
        ds["gravity_summary"]["best_expanded_mesh"]=estimate(best) if best else None
        if best:
            ds["gravity_summary"]["witness_index"]=ds["gravity_trials"].index(best)
        ds["forward_ratio_brackets"]={}
        for n in (6,8):
            upper=next(q for q in cert["ratio"] if q["dimension"]==d and q["degree"]==n)
            lower=next(q for q in cert["relaxation_spectra"] if q["dimension"]==d and q["degree"]==n)
            ds["forward_ratio_brackets"][str(n)]={"primal_lower":lower["g3_over_g0"],"dual_upper":upper["upper"]}
        ds["projections"]={}
        ratios=[q for q in cert["ratio"] if q["dimension"]==d and q["degree"]==8]
        for row,(yname,idx) in enumerate([("g2",1),("g3",2)]):
            cy=[float(F(q["upper"])) for q in ratios]
            lo=0 if idx==1 else float(F(r2["ratio"][str(d)]["g3_over_g0_lower"][-1]["lower"]))
            hi=.5 if idx==1 else cy[0]
            fixed=[[-1,0,0],[-hi,1,0],[lo,-1,0]]
            proven=fixed+[[q["direction"][0],q["direction"][idx],float(F(q["upper"]))] for q in certs
                          if q["direction"][3-idx]==0]
            tested=[[q["direction"][0],q["direction"][idx],q["upper"]] for q in ds["walls"]
                    if q.get("passes_holdout_and_models") and q["direction"][3-idx]==0 and q["direction"]!=[1,0,0]]
            outer=clip(proven)
            innerpoly=clip(proven+tested+[[1,0,est]])
            mm=models(d)
            def xy(m):return [float(m["wilson_50d"][k]) for k in ["g0",yname]]
            coords=np.array(list(map(xy,mm)))
            for nx,ny,U in proven+tested+[[1,0,est]]:
                if max(coords@np.array([nx,ny])-U)>1e-8:
                    raise ValueError(f"external model violates projected wall: D{d} {yname}")
            ds["projections"][yname]=dict(coordinates=["g0",yname],exact_outer_vertices=outer.tolist(),
                             numerical_outer_vertices=innerpoly.tolist(),exact_halfspaces=proven,
                             additional_mesh_halfspaces=tested+[[1,0,est]],checked_model_ids=[m["model_id"] for m in mm],
                             scope="Finite directional outer projections; the interiors are not asserted feasible. Vertices given as plotting floats, exact coupled faces in phase2_lean_certs_astra.json.")
            ax=axes[row,col]
            ax.fill(*outer.T,facecolor=facecol,edgecolor=cols[0],lw=1.5)
            ax.fill(*innerpoly.T,facecolor=inner,edgecolor=cols[1],lw=1.5)
            for m in mm:
                if m["model_id"]=="VS_M1":
                    ax.scatter(*xy(m),s=125,marker="*",c="#fcad35",edgecolors="#4d3009",linewidths=.8,zorder=7)
                elif m["model_id"].startswith("U8_"):
                    ax.scatter(*xy(m),s=37,marker="^",facecolors="white",edgecolors="#67478a",linewidths=1,zorder=6)
                elif m["model_id"].startswith("Sat2"):
                    ax.scatter(*xy(m),s=25,marker="D",facecolors="none",edgecolors="#9b3e47",zorder=6)
                else:
                    ax.scatter(*xy(m),s=17,c="#324956",alpha=.8,linewidths=0,zorder=5)
            ax.set(xlabel=r"$g_0$",ylabel=r"$g_"+yname[-1]+"$",axisbelow=True)
            if row==0:ax.set_title(f"D = {d}",loc="left",fontweight="bold")
            ax.grid(color="#dddddd",alpha=.6,lw=.55)
            ax.spines[["right","top"]].set_visible(False)
    fig.suptitle("Coupled gravitational bounds on absolute EFT coefficients",fontsize=17,fontweight="bold")
    legend=[Patch(facecolor=facecol,edgecolor=cols[0],label="Continuum certificate"),
            Patch(facecolor=inner,edgecolor=cols[1],label="Additional numerical constraints"),
            Line2D([],[],color="#324956",marker="o",ls="",label="Track 2 models"),
            Line2D([],[],color="#9b3e47",marker="D",markerfacecolor="none",ls="",label="Two-satellite vertices"),
            Line2D([],[],color="#67478a",marker="^",markerfacecolor="white",ls="",label="U8 (levels 1–64)"),
            Line2D([],[],color="#fcad35",marker="*",markersize=12,ls="",label="Virasoro–Shapiro")]
    fig.legend(handles=legend,loc="outside lower center",ncol=3,frameon=False,fontsize=9)
    fig.savefig(out/"phase2_coupled_islands_astra.png",dpi=210,bbox_inches="tight")
    plt.close(fig)
    fig,axes=plt.subplots(1,4,figsize=(12.5,3.9),layout="constrained")
    for ax,d in zip(axes,(4,5,6,10)):
        rr=[q for q in cert["ratio"] if q["dimension"]==d]
        primal={q["degree"]:float(F(q["g3_over_g0"])) for q in cert["relaxation_spectra"] if q["dimension"]==d}
        for q in rr:
            n=q["degree"];a=primal[n];b=float(F(q["upper"]))
            ax.plot([n,n],[a,b],color=cols[1],lw=4)
            ax.scatter(n,a,facecolor="white",edgecolor=cols[1],s=49,marker="o",zorder=4)
            ax.scatter(n,b,c=cols[1],s=41,marker="_",zorder=5)
            ax.annotate(f"{b:.6f}",(n,b),xytext=(0,11),textcoords="offset points",ha="center",fontsize=9)
        if d==10:
            ax.axhline(1.220,color="#9b3e47",ls="--",lw=1)
            ax.text(5.64,1.220,"1.220 target",va="bottom",color="#9b3e47",fontsize=8)
        ax.set(xticks=[6,8],xlabel="Null degree",xlim=(5.4,8.6))
        ax.set_ylim(min(min(primal.values()),1.220 if d==10 else 2)-.0008,
                    max(float(F(q["upper"])) for q in rr)+.0016)
        ax.ticklabel_format(style="plain",useOffset=False,axis="y")
        ax.set_title(f"D = {d}",loc="left",fontweight="bold")
        ax.spines[["top","right"]].set_visible(False)
        ax.grid(axis="y",alpha=.25);ax.set_axisbelow(True)
    axes[0].set_ylabel(r"Maximum $g_3/g_0$")
    fig.suptitle("Rational brackets on the forward-null optimum",fontweight="bold",fontsize=16)
    fig.legend(handles=[Line2D([],[],color=cols[1],marker="_",ls="",label="Exact dual upper bound"),
                        Line2D([],[],color=cols[1],marker="o",markerfacecolor="white",ls="",label="Exact positive spectrum")],
               loc="outside lower center",ncol=2,frameon=False)
    fig.savefig(out/"phase2_ratio_optima_astra.png",dpi=210,bbox_inches="tight")
    plt.close(fig)
    data["10"]["general_pd_candidate_audit"]=audit_general_pd_candidate()
    save_json(DATA_PATH,data)


def refresh_model_checks():
    mp.mp.dps=80
    verify_same_spectrum()
    cert=json.loads(CERT_PATH.read_text())
    for q in cert["ratio"]+cert["gravity"]:
        q["model_check"]=check_models(q["dimension"],q.get("direction"),F(q["upper"]),"direction" not in q)
        assert mp.mpf(q["model_check"]["minimum"])>=0
    short_caps(cert)
    data=json.loads(DATA_PATH.read_text())
    for dim,ds in data.items():
        d=int(dim)
        for q in ds["gravity_trials"]:
            for key,out in [("upper","model_check"),("mesh_repaired_upper","repaired_model_check")]:
                if key in q:q[out]=check_models(d,[1,0,0],F(str(q[key])))
        ds["same_spectrum_models"]=same_spectrum_coordinates(d)
    save_json(DATA_PATH,data)
    save_json(CERT_PATH,cert)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=["all","exact","sampled","refine","verify","models","plots"],default="all")
    stage=parser.parse_args().stage
    if stage in ("all","exact"):
        polish_certs(make_certs())
    if stage in ("all","sampled"):
        write_samples()
    if stage in ("all","refine"):
        refine_samples()
        refine_samples(edges_only=True)
        append_wide_d5()
        repair_gravity_trials()
        independent_replay()
    if stage in ("all","verify","exact"):
        verify()
    if stage in ("all","models"):
        refresh_model_checks()
    if stage in ("all","plots","models"):
        synthesize()


if __name__=="__main__":
    main()
