"""Fixed-t linear bootstrap for the stripped amplitude, M=8*pi*G=1.

Run with --dimensions 5 6 10 (default) or any selected integer D>=5.
The exact outer intervals combine a smeared gravity witness and polynomial
crossing nulls. A separate collocation LP yields sharper *estimates*;
mass/spin/impact samples and numerical precision are explicit in the output.
Neither procedure establishes optimality in the full amplitude problem.
"""
import argparse
import json
import math
from fractions import Fraction as Q

import mpmath as mp
import numpy as np
from scipy.optimize import linprog
from scipy.special import eval_jacobi, gammaln, gamma, jv, roots_legendre

from extract_lean_certs import ROOT, J, exact_support, gravity_witness, polynomials


def high_precision_vs():
    mp.mp.dps=85
    # Independent extraction from log-Gamma along a generic (s,t,u) ray.
    # The coefficients through degree 5 are nondegenerate on this ray.
    a,b,c=map(mp.mpf,(1,2,-3))
    def analytic(x):
        return mp.fprod(mp.gamma(1-k*x)/mp.gamma(1+k*x) for k in (a,b,c))
    coefficients=mp.taylor(analytic,0,8)
    sigma2=a*a+b*b+c*c
    sigma3=a*b*c
    obtained=[coefficients[k+3]/sigma3/factor for k,factor in
              ((0,1),(2,sigma2),(3,sigma3),(4,sigma2**2),(5,sigma2*sigma3))]
    expected=[2*mp.zeta(3),mp.zeta(5),2*mp.zeta(3)**2,mp.zeta(7)/2,
              2*mp.zeta(3)*mp.zeta(5)]
    assert max(abs(x-y) for x,y in zip(obtained,expected))<mp.mpf("1e-75")
    return expected


def mpq(q):
    q=Q(q)
    return mp.mpf(q.numerator)/q.denominator


def certified(d,vs,level):
    gu=Q(gravity_witness()["g0_upper"])
    ratios=[v/vs[0] for v in vs[1:4]]
    axis=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    # Integer normals keep every polygon halfspace exact. Cover each quadrant
    # with more directions near the steep g3/g2 upper wall.
    normals=[(i,j) for i in range(-4,5) for j in range(-4,5)
             if math.gcd(abs(i),abs(j))==1]
    pairs={"g2_g3":(0,1),"g2_g4":(0,2),"g3_g4":(1,2)}
    directions=set(axis)
    for ix,iy in pairs.values():
        for nx,ny in normals:
            v=[0,0,0]; v[ix]=nx; v[iy]=ny
            directions.add(tuple(v))
    certs={}
    for v in sorted(directions):
        certificate=exact_support(d,level,v)
        if certificate is None:
            raise ValueError(f"unbounded polynomial relaxation at D={d}, v={v}")
        upper=Q(certificate["upper"])
        gap=mpq(upper)-sum(k*x for k,x in zip(v,ratios))
        certificate["VS_algebraic_margin_per_g0"]=mp.nstr(gap,65)
        if d<=10:
            assert gap>0, (d,v,upper)
        certs[v]=certificate
    intervals={"g0":["0",str(gu)]}
    for name,plus,minus in zip(("g2","g3","g4"),axis[::2],axis[1::2]):
        intervals[name]=[str(-max(0,Q(certs[minus]["upper"]))*gu),
                         str(max(0,Q(certs[plus]["upper"]))*gu)]
    convergence=[]
    for l in range(1,level+1):
        c=exact_support(d,l,(0,-1,0))
        convergence.append({"null_degree":l,"lower_g3_over_g0":str(-Q(c["upper"]))})
    polygons={}
    for name,(ix,iy) in pairs.items():
        walls=[]
        for nx,ny in normals:
            v=[0,0,0]; v[ix],v[iy]=nx,ny
            ratio_u=Q(certs[tuple(v)]["upper"])
            walls.append([nx,ny,str(ratio_u),str(max(ratio_u,0)*gu)])
        polygons[name]=walls
    margins=[mp.mpf(c["VS_algebraic_margin_per_g0"]) for c in certs.values()]
    if d<=10:
        assert mpq(gu)>vs[0]>0
        for i,pair in enumerate(intervals.values()):
            assert mpq(pair[0])<vs[i]<mpq(pair[1])
    return dict(absolute_intervals=intervals,crossing_convergence=convergence,
                projected_walls=polygons,
                wall_columns=["nx","ny","upper on nx*gi/g0+ny*gj/g0",
                              "upper on nx*gi+ny*gj"],
                certificates=list(certs.values()),min_VS_ratio_margin=mp.nstr(min(margins),65),
                VS_within_checked_walls=(min(margins)>0 and vs[0]<mpq(gu)),
                VS_interpretation=("unitary benchmark" if d<=10 else
                    "formal comparison; higher-dimensional VS unitarity is not assumed"))


def collocation(d,level,resolution):
    """Independent floating LP on smeared Eq. 3.37, fixed-t Eq. 3.40 and nulls."""
    # Gauss integration is exact on the polynomial gravity integrands up to
    # its order. The rational crossing row and Bessel rows are quadratured.
    count=128 if resolution==1 else 216
    p,w=roots_legendre(count); p=(p+1)/2; w=w/2
    powers=np.arange(2,8)
    gravity_weights=np.array([w*p**k*(1-p)**2 for k in powers])
    norm=np.array([2/((k-1)*k*(k+1)) for k in powers])
    cross_weights=np.array([w*p**k*(1-p)**3 for k in (1,2,3)])
    terms,labels=polynomials(d,level)
    spins=range(0,(40 if resolution==1 else 80)+1,2)
    masses=np.unique(np.r_[1,np.geomspace(1,40,22 if resolution==1 else 36)])
    # masses denotes m, z its inverse square. Scale each heavy column by z².
    z=1/masses**2
    y=p[:,None]**2*z
    jacobi_alpha=(d-4)/2
    finite=[]
    for j in spins:
        log_norm=gammaln(j+jacobi_alpha+1)-gammaln(j+1)-gammaln(jacobi_alpha+1)
        leg=eval_jacobi(j,jacobi_alpha,jacobi_alpha,1-2*y)*np.exp(-log_norm)
        grav=gravity_weights@((2-y)*leg)
        cross=cross_weights@(((2-y)*leg/(1-y)-2/(1-y*y))*z**2)
        t=np.array([2*float(poly.eval(j))*z**(n+2) for n,poly in terms])
        finite.append(np.vstack([grav,cross,t[4:],t[:4]]))
    b=np.unique(np.r_[0,np.linspace(0.25,45,100*resolution),np.geomspace(46,220,35)])
    h=p[:,None]*b
    order=(d-4)/2
    with np.errstate(invalid="ignore",divide="ignore"):
        kernel=gamma(order+1)*jv(order,h)*(2/h)**order
    kernel[:,b==0]=1
    uv=np.vstack([2*gravity_weights@kernel,
                  np.zeros((len(cross_weights)+len(labels)+4,len(b)))])
    matrix=np.hstack([*finite,uv])
    factors=np.max(np.abs(matrix),axis=0)
    matrix/=np.where(factors>0,factors,1)
    A=matrix[:-4]; targets=matrix[-4:]
    rhs=np.r_[norm,np.zeros(len(cross_weights)+len(labels))]
    row_factors=np.max(np.abs(A),axis=1)
    A=A/row_factors[:,None]; rhs=rhs/row_factors
    def support(direction):
        c=direction@targets
        opt=linprog(-c,A_eq=A,b_eq=rhs,bounds=(0,None),method="highs",
                    options={"primal_feasibility_tolerance":1e-9,
                             "dual_feasibility_tolerance":1e-9})
        if not opt.success:
            return dict(status=opt.message)
        dual=-opt.eqlin.marginals
        return dict(upper=float(-opt.fun),
                    max_scaled_primal_residual=float(np.max(np.abs(A@opt.x-rhs))),
                    worst_sampled_dual_slack=float(np.min(dual@A-c)))
    directions=[(s*np.eye(4)[i]).astype(int) for i in range(4) for s in (1,-1)]
    # g2/g3 absolute projection. A numerical dual is positive only on these columns.
    directions.extend(np.array([0,i,j,0]) for i in range(-3,4) for j in range(-3,4)
                      if i*j and math.gcd(abs(i),abs(j))==1)
    return dict(spin_max=max(spins),mass_nodes=len(masses),mass_max=float(max(masses)),
                impact_nodes=len(b),impact_max=float(max(b)),quadrature_order=count,
                null_degree=level,method="SciPy HiGHS float64, sample supports only",
                walls=[dict(direction=v.tolist(),**support(v)) for v in directions])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dimensions",type=int,nargs="+",default=[5,6,10])
    ap.add_argument("--level",type=int,choices=range(2,6),default=4)
    ap.add_argument("--skip-collocation",action="store_true")
    args=ap.parse_args()
    if any(d<5 for d in args.dimensions):
        ap.error("use smearing_4d.py for D=4")
    vs=high_precision_vs()
    for d in args.dimensions:
        result=dict(dimension=d,regime="tree, normalized M=8πG=1",
                    numerical_precision="LP discovery float64; outer duals checked exactly; Gamma-series VS check at 85 decimal digits",
                    benchmark={f"g{i}":mp.nstr(x,70) for i,x in zip((0,2,3,4,5),vs)},
                    certified=certified(d,vs,args.level))
        if not args.skip_collocation:
            runs=[collocation(d, min(l,args.level), r) for l,r in ((1,1),(2,1),(2,2))]
            for run in runs:
                for wall in run["walls"]:
                    if "upper" in wall:
                        projection=sum(mp.mpf(k)*v for k,v in zip(wall["direction"],vs))
                        wall["VS_margin"]=mp.nstr(mp.mpf(wall["upper"])-projection,30)
            result["sampled_fixed_t"]=runs
        dest=ROOT/f"results/sdp_D{d}.json"
        dest.write_text(json.dumps(result,indent=2)+"\n")
        print(dest,flush=True)


if __name__=="__main__":
    main()
