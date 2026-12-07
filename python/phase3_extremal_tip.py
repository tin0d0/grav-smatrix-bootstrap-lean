"""D=10 extremal measures in finite bootstrap relaxations and explicit meromorphic tests."""
import argparse
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import cvxpy as cp
import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import linprog, minimize, minimize_scalar
from scipy.special import roots_jacobi

from phase2_coupled_bootstrap import ROOT, CoupledSDP, circular_terms, mpq, spectrum_wilson

OUT=ROOT/"results/phase3_extremal_spectrum.json"
PLOT=ROOT/"plots/phase3_extremal_tip.png"


def store(key,record):
    import fcntl,os,tempfile
    import hashlib
    lock=Path(tempfile.gettempdir())/("phase3-astra-"+hashlib.sha256(str(OUT).encode()).hexdigest()[:16]+".lock")
    with lock.open("a") as guard:
        fcntl.flock(guard,fcntl.LOCK_EX)
        data=json.loads(OUT.read_text()) if OUT.exists() else {}
        data[key]=record
        tmp=OUT.with_suffix(f".{os.getpid()}.tmp")
        tmp.write_text(json.dumps(data,indent=2)+"\n")
        tmp.replace(OUT)


@lru_cache(None)
def x_even_moments(n):
    """Exact normalized D10 partial waves of x^(2n)."""
    if n==0:return (F(1),)
    cs=x_even_moments(n-1)
    odds=[F(0)]*len(cs)
    for j,v in enumerate(cs):
        k=2*j
        odds[j]+=v*F(k+7,2*k+7)
        if j:odds[j-1]+=v*F(k,2*k+7)
    evens=[F(0)]*(len(cs)+1)
    for j,v in enumerate(odds):
        k=2*j+1
        evens[j+1]+=v*F(k+7,2*k+7)
        evens[j]+=v*F(k,2*k+7)
    return tuple(evens)


@lru_cache(None)
def residue(a,b,n):
    """Exact -Res V_ab in P_J. (a,b)=(0,1) stores VS including its minus sign."""
    size=n+a-b
    if n<a or size<0:return ()
    cs=[1]
    for i in range(size):
        q=(2*b+2*i-n)**2
        cs=[x*q-y*n*n for x,y in zip(cs+[0],[0]+cs)]
    den=4**size*math.factorial(n-a)*math.factorial(n+b-1)
    sign=(-1)**(n-a+int(a==0))
    return tuple(F(sign,den)*sum(cs[k]*x_even_moments(k)[j] for k in range(j,size+1)) for j in range(size+1))


def features(a,b):
    z=mp.zeta(3)
    if a==0:return (2*z,mp.zeta(5),2*z*z)
    pref=F(1,math.prod(range(a,b))**3)
    h=sum(F(1,k**3) for k in range(1,a))+sum(F(1,k**3) for k in range(1,b))
    return (mpq(pref),mpq(pref*sum(F(1,2*k**2) for k in range(a,b))),mpq(pref)*(2*z-mpq(h)))


def dirs(K):
    return [(0,1)]+[(a,b) for b in range(2,K+2) for a in range((b+1)//2,b)]


def amplitude_search(scales,K,nmax,objective,balanced=False):
    """Crossing exact by construction; positivity for every spin at all poles in cutoff."""
    basis=[(scale,a,b) for scale in scales for a,b in dirs(K)]
    # All coincident poles must be combined before asking for positivity.
    # A common physical mass cutoff includes every contribution at a pole.
    massmax=nmax*min(scales)
    massgrid=sorted({scale*n for scale in scales for n in range(1,1+int(massmax/scale))})
    eq=[[F(a==0) for _,a,b in basis]]; bs=[F(1)]; positives=[]
    for t in massgrid:
        arrays=[]
        for scale,a,b in basis:
            n=t/scale
            arrays.append(tuple(v/scale**2 for v in residue(a,b,int(n))) if n.denominator==1 else ())
        cnt=max(map(len,arrays))
        for j in range(cnt):
            row=[r[j] if j<len(r) else F(0) for r in arrays]
            if not any(row):continue
            if t<1:eq.append(row);bs.append(F(0))
            else:positives.append(row)
    # Enforce the asymptotic leading spin sign for every tower. For shared
    # poles this is conservative as another tower may also contribute.
    for sc in scales:
        positives.append([F(int(a==0) or (-1)**(a+1)) if s==sc and b==a+1 else F(0) for s,a,b in basis])
    eft=np.array([[float(v/mpq(sc)**n) for n,v in zip((3,5,6),features(a,b))] for sc,a,b in basis]).T
    coefficient_scale=np.array([float(math.prod(range(a,b))**3) if balanced and a else 1. for sc,a,b in basis])
    A=np.array(positives,float)*coefficient_scale
    scale=np.max(abs(A),axis=1);A/=scale[:,None]
    E=np.array(eq,float)*coefficient_scale; es=np.max(abs(E),axis=1);E/=es[:,None]
    # Unit-gravity component weights may have either sign; unshared
    # asymptotic forward residues force nonnegative VS weights, imposed directly.
    bounds=[(0,None) if a==0 else (None,None) for _,a,b in basis]
    r=0
    for _ in range(14):
        cost=eft[0] if objective=="g0" else (eft[2]-r*eft[0])
        opt=linprog(-cost*coefficient_scale,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=E,b_eq=np.array(bs,float)/es,
                    bounds=bounds,method="highs",options={"primal_feasibility_tolerance":1e-9})
        if not opt.success:return dict(status=opt.message)
        vals=eft@(opt.x*coefficient_scale)
        if objective=="g0" or abs(vals[2]/vals[0]-r)<1e-13:break
        r=vals[2]/vals[0]
    # Move inside the finite partial-wave cone using the feasible single-gap
    # VS reference. Rational exact active equalities enforce gravity and gap.
    eligible=[scale for scale in scales if scale>=1]
    base=np.array([float(sc in eligible and a==0)/len(eligible) for sc,a,b in basis])
    assert abs(sum(base)-1)<1e-14
    coeff=[F(str(x)).limit_denominator(10**11) for x in (1-2e-7)*opt.x*coefficient_scale+2e-7*base]
    mat=sp.Matrix(eq);idx=mat.rref()[1]
    independent=mat.T.rref()[1]
    coefmat=mat.extract(independent,idx)
    err=sp.Matrix(bs)-mat*sp.Matrix(coeff)
    for j,v in zip(idx,coefmat.inv()*err.extract(independent,[0])):coeff[j]+=F(v)
    assert mat*sp.Matrix(coeff)==sp.Matrix(bs)
    vals=[sum(mpq(c)*features(a,b)[i]/mpq(sc)**n for c,(sc,a,b) in zip(coeff,basis)) for i,n in enumerate((3,5,6))]
    return dict(scales=list(map(str,scales)),K=K,search_n=nmax,balanced=balanced,objective=objective,
                coefficients=[dict(scale=str(sc),a=a,b=b,c=str(c)) for c,(sc,a,b) in zip(coeff,basis) if c],
                eft={k:mp.nstr(v,60) for k,v in zip(("g0","g2","g3","g3_over_g0"),[*vals,vals[2]/vals[0]])},
                minimum_fit_sign=min(float(sum(v*c for v,c in zip(row,coeff))/max(map(abs,row))) for row in positives))


def audit_amplitude(q,nmax):
    terms=[(F(t["scale"]),t["a"],t["b"],F(t["c"])) for t in q["coefficients"]]
    scales=sorted({t[0] for t in terms}); cut=nmax*min(scales)
    masses=sorted({s*n for s in scales for n in range(1,int(cut/s)+1)})
    g=sum(c for s,a,b,c in terms if a==0)
    assert g==1
    worst=None;count=0;first=None;noninteger=[];minpositive=None
    for t in masses:
        waves=[];ref=[]
        for s,a,b,c in terms:
            n=t/s
            if n.denominator!=1:continue
            row=residue(a,b,int(n))
            while len(waves)<len(row):waves.append(F(0));ref.append(F(0))
            for j,v in enumerate(row):
                waves[j]+=c*v/s**2
            if a==0:
                for j,v in enumerate(row):ref[j]+=abs(c)*v/s**2
        if t<1:
            assert not any(waves)
            continue
        if any(waves):
            if minpositive is None:minpositive=t
            if t.denominator!=1 and len(noninteger)<8:noninteger.append(str(t))
        for j,v in enumerate(waves):
            count+=1
            if ref[j]:
                val=v/ref[j]
                if worst is None or val<worst[0]:worst=(val,t,2*j)
            if v<0 and first is None:first=(v,t,2*j)
    assert minpositive==1
    return dict(mass_squared_cutoff=str(cut),spin_pole_tests=count,
                first_negative=list(map(str,first)) if first else None,
                minimum_relative_residue=str(worst[0]) if worst else None,
                minimum_at_m2_J=[str(worst[1]),worst[2]] if worst else None,
                first_new_noninteger_poles=noninteger)


def run_hunt():
    mp.mp.dps=75;trials=[]
    for scales,K in [((1,),5),((1,),6),((1,F(3,2)),5),((1,F(5,4)),5),
                     ((1,F(4,3)),6),((1,F(1,2)),5),((1,F(2,3)),5),
                     ((1,F(3,4)),5),((1,F(4,5)),5),((1,F(5,4)),6)]:
        for target in ("g0","ratio"):
            ss=tuple(map(F,scales));q=amplitude_search(ss,K,22,target)
            if "eft" in q:
                q["audit"]=audit_amplitude(q,64)
                print("hunt",ss,K,target,q["eft"][target if target=="g0" else "g3_over_g0"][:15],q["audit"]["first_negative"],q["audit"]["first_new_noninteger_poles"][:1],flush=True)
            trials.append(q)
        store("amplitude_hunt",trials)


def ratio_atoms(jmax,integer=False):
    """Exchange a continuous mass polynomial against positive atoms, then rationalize."""
    base,names=circular_terms(10,8)
    colspec=[base[i] for i in [0,*range(4,len(base)),2]]
    degrees=np.array([n for n,_ in colspec])
    rhs=np.r_[1.,np.zeros(len(names))]
    spins=sorted(set([*range(0,min(jmax,34)+1,2),*[j for j in [40,48,64,80,96,128,160,192,200,256,320,384,512,768,1024,jmax] if j<=jmax]]))
    polys={j:[sum(F(c)*(j*(j+7))**k for k,c in enumerate(cs)) for _,cs in colspec] for j in spins}
    cs={j:np.array(poly,float) for j,poly in polys.items()}
    grid=set()
    for j in spins:
        C=j*(j+7)
        zset={F(k,48) for k in range(1,49)}|{F(1,n) for n in range(1,32)}
        if C:
            zset|={F(i,2*C) for i in range(1,100) if i<=2*C}
            zset|={F(i,C) for i in range(50,min(C+1,800),12)}
        if integer:zset={F(1,max(1,round(1/z))) for z in zset}
        grid.update((j,z) for z in zset)
    best=None
    history=[]
    for step in range(12):
        atoms=sorted(grid);f=np.array([cs[j]*float(z)**degrees for j,z in atoms]).T
        s=np.maximum(1,np.max(abs(f),axis=0));f/=s
        a=f[:-1];row_scale=np.max(abs(a),axis=1);a=a/row_scale[:,None]
        opt=linprog(-f[-1],A_eq=a,b_eq=rhs/row_scale,bounds=(0,None),method="highs",
                    options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
        if not opt.success:break
        active=np.flatnonzero(opt.x>0)
        if len(active)==len(rhs):
            matrix=[[polys[atoms[k][0]][i]*atoms[k][1]**int(n) for k in active] for i,n in enumerate(degrees[:-1])]
            try:
                wt=list(map(F,sp.Matrix(matrix).inv(method="DM")*sp.Matrix([1]+[0]*len(names))))
            except ValueError:wt=[]
            if wt and min(wt)>=0:
                exact=sum(x*polys[j][-1]*z**3 for x,(j,z) in zip(wt,[atoms[k] for k in active]))
                if best is None or exact>F(best["g3_over_g0"]):
                    entries=[]
                    for k,v in zip(active,wt):
                        j,z=atoms[k]
                        entries.append(dict(J=j,m2=str(1/z),nu=str(v),rho_over_pi=str(v/(2*z))))
                    best=dict(g3_over_g0=str(exact),decimal=float(exact),atoms=entries)
        y=-opt.eqlin.marginals/row_scale
        new=set()
        for j in spins:
            coef=np.bincount(degrees,weights=cs[j]*np.r_[y,-1],minlength=9)
            roots=np.polynomial.polynomial.polyroots(np.arange(1,len(coef))*coef[1:])
            for root in roots:
                if abs(root.imag)>1e-9 or not 0<root.real<1:continue
                z=F(float(root.real)).limit_denominator(10**9)
                if z<=0:continue
                cand=[z]
                if integer:
                    n=int(1/z)
                    cand=[F(1,n),F(1,n+1)]
                for zz in cand:
                    if np.polynomial.polynomial.polyval(float(zz),coef)<-1e-10:new.add((j,zz))
        new-=grid
        history.append(dict(iteration=step,lp=-opt.fun,exact_best=best["decimal"] if best else None,new_atoms=len(new)))
        if not new:break
        grid|=new
    return dict(jmax=jmax,integer_grid=integer,exact=best,iterations=history)


def run_ratios():
    cert=json.loads((ROOT/"results/phase2_lean_certs_astra.json").read_text())
    old=next(q for q in cert["relaxation_spectra"] if q["dimension"]==10 and q["degree"]==8)
    upper=next(q for q in cert["ratio"] if q["dimension"]==10 and q["degree"]==8)["upper"]
    runs=[]
    for jmax,integer in [(64,False),(128,False),(256,False),(512,False),(256,True)]:
        q=ratio_atoms(jmax,integer);runs.append(q)
        print("ratio",jmax,integer,q["exact"]["decimal"] if q["exact"] else None,flush=True)
        store("ratio",dict(runs=runs,prior_exact_lower=old["g3_over_g0"],exact_upper=upper,
                           normalization="g0=1; nu=2(rho/pi)/m²; atom masses are m²",scope="Finite positive spectra with every forward crossing constraint through degree 8."))


def pole_whitener(cost,k,relative=1e-12):
    ids=np.triu_indices(k);m=np.zeros((k,k));m[ids]=cost/(1+(ids[0]!=ids[1]))
    m=m+m.T-np.diag(m.diagonal())
    eig,u=np.linalg.eigh(m); keep=eig>relative*max(eig)
    return u[:,keep]/np.sqrt(eig[keep])


def gram_transform(k,L):
    """Map triu coordinates of whitened positive Gram matrices to the physical basis."""
    i,j=np.triu_indices(k);a,b=np.triu_indices(L.shape[1])
    return L[i[:,None],a]*L[j[:,None],b]+(a!=b)*L[i[:,None],b]*L[j[:,None],a]


def gravity_fit(k,grid,degree,mesh,b0=10,b2=7):
    s=CoupledSDP(10,210,7,degree,k,0,grid,b0,b2,build_mesh=False)
    masses=np.unique(np.r_[np.linspace(1,2.3,28+mesh*6),np.geomspace(2.3,13,32+mesh*9),
                 np.geomspace(13,130,20+mesh*4),np.geomspace(130,16000,18+mesh*3)])
    spins=[*range(0,40+mesh*4,2),48,56,64,76,90,108,130,156,190,232,280]
    cols=s.columns(masses,spins)
    return solve_gravity_table(s,cols,masses,spins,k,grid,degree,mesh,b0,b2)


def solve_gravity_table(s,cols,masses,spins,k,grid,degree,mesh,b0,b2):
    dims=[s.basis,k];blocks=[];off=0; transforms=[];var=[];cons=[]
    for n in dims:
        width=n*(n+1)//2
        L=pole_whitener(s.cost[off:off+width],n)
        T=gram_transform(n,L)
        B=cols[:,off:off+width]@T
        Q=cp.Variable((L.shape[1],L.shape[1]),symmetric=True)
        var.append(Q);cons.append(Q>>0)
        idx=np.triu_indices(L.shape[1])
        blocks.append(B);transforms.append((T,L,idx))
        off+=width
    ext=cols[:,off:-3];rhs=cols[:,-3]
    A=np.column_stack([*blocks,ext]);cscale=np.max(abs(A),axis=0);cscale[:A.shape[1]-ext.shape[1]]=1
    cscale=np.maximum(cscale,1e-30)
    A/=cscale
    row=np.maximum(np.max(abs(A),axis=1),abs(rhs))
    row=np.maximum(row,1e-12)
    mats=[cp.hstack([Q[i,j] for i,j in zip(*idx)]) for Q,(_,_,idx) in zip(var,transforms)]
    lam=cp.Variable(ext.shape[1])
    params=cp.hstack([*mats,lam])
    ineq=(A/row[:,None])@params>=rhs/row
    prob=cp.Problem(cp.Minimize(sum(cp.trace(Q) for Q in var)),[*cons,ineq])
    try:prob.solve(solver="CLARABEL",max_iter=350,tol_gap_abs=2e-9,tol_feas=1e-9,tol_gap_rel=2e-9)
    except cp.error.SolverError:return dict(status="solver_error")
    if params.value is None:return dict(status=prob.status)
    grams=[];p=[]
    for Q,(_,L,idx) in zip(var,transforms):
        eig,U=np.linalg.eigh(Q.value)
        fac=L@(U*np.sqrt(np.maximum(eig,0)))
        grams.append(fac.tolist());q=fac@fac.T
        p.extend(q[np.triu_indices(len(q))])
    v=np.r_[p,lam.value/cscale[-ext.shape[1]:]]
    mult=ineq.dual_value/row
    nu=mult*rhs
    # Store every atom with positive dual mass, including solver roundoff.
    atoms=[dict(m2=float(m),J=int(j),nu=float(w),rho_over_pi=float(w*m/2))
           for j,weights in zip(spins,nu.reshape(len(spins),-1)) for m,w in zip(masses,weights) if w>0]
    primal=float(np.sum(nu));cost=float(s.cost@v[:off]);mom=ext.T@mult
    rel=np.abs(mom)/np.maximum(1e-60,abs(ext).T@mult)
    return dict(k=k,radial_grid=grid,degree=degree,mesh=mesh,b0_count=b0,b2_count=b2,
                status=prob.status,dimensions=[len(x[2][0]) for x in transforms],mass_grid=masses.tolist(),spin_grid=spins,
                objective=float(prob.value),projected_cost=cost,primal=primal,gap=cost-primal,atoms=atoms,
                max_relative_null_residual=float(max(rel)),relative_null_residuals=rel.tolist(),
                rank_factors=grams,radial_scale=s.radial_scale,multipliers=v[off:].tolist(),
                convention="nu contributes directly to g0. delta(m²-M²) has coefficient rho=pi*nu*M²/2. Finite SDP primal permitted PSD slack in gravitational moment matrices.",
                training_minimum=float(min(cols[:,:-3]@v-rhs)))


def run_gravity():
    trials=[]
    for k,grid,degree,mesh,b0,b2 in [(12,32,6,0,7,5),(16,64,6,1,7,5),(12,40,8,0,9,7),(16,80,8,1,12,8),(16,128,8,1,12,8)]:
        q=gravity_fit(k,grid,degree,mesh,b0,b2)
        print("gravity",k,grid,degree,q.get("projected_cost"),q.get("status"),q.get("primal"),q.get("max_relative_null_residual"),flush=True)
        trials.append(q);store("gravity_search",trials)


def restricted_ratio_rows(mode,tail=12,div=16):
    from phase2_coupled_bootstrap import bm,box_rows
    base,names=circular_terms(10,8);cut=F(tail*(tail+7));rows=[]
    for j in range(0,tail,2):
        C=F(j*(j+7));v=[sum(F(a)*C**i for i,a in enumerate(cs)) for n,cs in base]
        restricted=mode=="integer" or (mode=="integer_spin2" and j==2)
        hi=F(1,40) if restricted else F(1)
        if restricted:
            for n in range(1,41):rows.append(tuple(c*F(1,n)**p for (p,_),c in zip(base,v)))
        bands={"exclude_spin2":(2,F(2),F(11,5)),"exclude_spin4":(4,F(17,5),F(4)),
               "exclude_spin2_narrow":(2,F(51,25),F(54,25))}
        intervals=[(F(0),hi)]
        if mode in bands and j==bands[mode][0]:
            _,ml,mh=bands[mode];intervals=[(F(0),1/mh),(1/ml,hi)]
        for l,h in intervals:
            # Refine the binding low-spin part of the mass continuum.
            local={F(1,1)/((F(194,100) if j==2 else F(348,100))+F(i,200)) for i in range(91)} if mode.startswith("fine") and j in (2,4) else set()
            edges={l,h,*[z for z in local if l<z<h],*[l+(h-l)*F(i,div) for i in range(1,div)]}
            if C:edges.update(F(i,C) for i in [1,2,4,8,12,16,24,32,48,64,96,128] if l<F(i,C)<h)
            ordered=sorted(edges)
            for a,b in zip(ordered,ordered[1:]):
                rows.extend(zip(*[[c*x for x in bm(p,8,a,b)] for (p,_),c in zip(base,v)]))
    low=[[(p,p-i,F(a)*cut**(i-p)) for i,a in enumerate(cs) if a] for p,cs in base]
    edges=sorted({F(0),F(1),F(2),F(4),F(8),F(16),F(32),F(64),F(128),cut})
    edges=[v for v in edges if v<=cut]
    if mode.startswith("fine"):
        edges=sorted(set(edges)|{F(i,2) for i in range(10,78)}|{F(i,1) for i in range(40,80,2)})
    for a,b in zip(edges,edges[1:]):
        for i in range(div//2):
            for j in range(div//4):
                rows.extend(box_rows(low,8,(a+(b-a)*F(2*i,div),a+(b-a)*F(2*(i+1),div),F(4*j,div),F(4*(j+1),div))))
    high=[[(8-i,p-i,F(a)*cut**i) for i,a in enumerate(cs) if a] for p,cs in base]
    for i in range(2):
        for j in range(2):rows.extend(box_rows(high,8,(F(i,2),F(i+1,2),F(j,2),F(j+1,2))))
    return tuple(dict.fromkeys(row for row in rows if any(row))),names


def run_restricted():
    from phase2_coupled_bootstrap import exact_lp
    witnesses=[]
    for mode in ("integer","integer_spin2","exclude_spin2","exclude_spin4","exclude_spin2_narrow"):
        rows,names=restricted_ratio_rows(mode)
        lhs=[(r[0],*r[4:]) for r in rows]
        xs=exact_lp(lhs,[r[2] for r in rows],[1]+[0]*len(names))
        assert all(sum(v*c for v,c in zip(row,xs))>=r[2] for row,r in zip(lhs,rows))
        witnesses.append(dict(mode=mode,upper=str(xs[0]),decimal=float(xs[0]),tail=12,div=16,nulls=dict(zip(names,map(str,xs[1:]))),rows=len(rows)))
        print("restricted",mode,float(xs[0]),flush=True);store("restricted_certificates",witnesses)


def run_extended_hunt():
    mp.mp.dps=80;out=[]
    for K,scale,n in [(6,F(4,3),32),(7,F(4,3),32),(7,F(5,4),32),(7,F(3,2),32),
                      (7,F(6,5),32),(8,F(4,3),34),(8,F(5,4),34)]:
        for target in ("g0","ratio"):
            q=amplitude_search((F(1),scale),K,n,target)
            if "eft" in q:
                q["audit"]=audit_amplitude(q,82)
                print("extended",K,scale,target,q["eft"][target if target=="g0" else "g3_over_g0"][:15],
                      q["audit"]["first_negative"] and q["audit"]["first_negative"][1:],q["audit"]["first_new_noninteger_poles"][:2],flush=True)
            out.append(q)
        store("extended_hunt",out)


def audit_gravity(q,spins=None):
    # A higher quadrature also resolves the high-spin angular oscillations.
    s=CoupledSDP(10,390,7,q["degree"],q["k"],0,q["radial_grid"],q["b0_count"],q["b2_count"],
                 shell_order=40,build_mesh=False)
    vec=[]
    for i,fac in enumerate(q["rank_factors"]):
        f=np.array(fac);mat=f@f.T
        if i==0:mat*=s.radial_scale/q["radial_scale"]
        vec.extend(mat[np.triu_indices(len(mat))])
    v=np.r_[vec,q["multipliers"]]
    cost=float(s.cost@np.array(vec))
    mass=np.unique(np.r_[np.linspace(1,2.6,67),np.geomspace(2.6,23,88),np.geomspace(23,50000,90)])
    js=spins or [*range(0,68,2),76,88,104,128,152,184,220,256,300,352]
    worst=[];distribution=[];bestwin={}
    for j in js:
        a=s.columns(mass,[j])
        r=(a[:,:-3]@v)/a[:,-3]
        idx=np.argmin(r);worst.append((float(r[idx]),float(mass[idx]),int(j)))
        for i in np.argsort(r)[:3]:distribution.append((float(r[i]),float(mass[i]),int(j)))
    return dict(cost=cost,min_ratio=min(worst)[0],minimum_at=list(min(worst)[1:]),worst=sorted(distribution)[:12],by_spin=worst,
                shell_panel_order=40,radial_order=390,num_atoms=len(js)*len(mass),
                normalization_only_upper=cost/min(1,min(worst)[0]) if min(worst)[0]>0 else None)


def run_audits():
    data=json.loads(OUT.read_text());out=[]
    for i,q in enumerate(data["gravity_search"]):
        if "rank_factors" not in q:continue
        r=audit_gravity(q)
        print("audit",i,r["cost"],r["min_ratio"],r["minimum_at"],flush=True)
        out.append(dict(trial=i,**r));store("gravity_audit",out)


def run_balanced_hunt():
    mp.mp.dps=80;out=[]
    for K,scale,n in [(7,F(4,3),42),(7,F(3,2),42),(8,F(4,3),46),
                      (8,F(3,2),46),(9,F(4,3),46),(9,F(3,2),46),
                      (9,F(1),46),(8,F(1),46)]:
        for target in ("g0","ratio"):
            scales=(F(1),scale) if scale!=1 else (F(1),)
            q=amplitude_search(scales,K,n,target,balanced=True)
            if "eft" in q:
                q["audit"]=audit_amplitude(q,100)
                print("balanced",K,scale,target,q["eft"][target if target=="g0" else "g3_over_g0"][:15],
                      float(F(q["audit"]["minimum_relative_residue"])),flush=True)
            out.append(q)
        store("balanced_hunt",out)


def ray_basis(s,prior,q):
    sizes=[7,16];rays=[];base=0
    for b,n in enumerate(sizes):
        ix=np.triu_indices(n);width=len(ix[0]);cost=s.cost[base:base+width]
        candidates=list(np.eye(n))
        # A rational finite difference in adjacent shells is still a genuine
        # square in impact space, even when the resulting density is signed.
        for lag in (1,2):
            for order in (1,2,3):
                for i in range(n-order*lag):
                    v=np.zeros(n)
                    for j in range(order+1):v[i+j*lag]=(-1)**j*math.comb(order,j)
                    candidates.append(v)
        for v in [np.array(prior["independent_replay"]["psd_factors_rational_decimal"][b],float),
                  np.array(q["rank_factors"][b])]:
            candidates.extend(v.T)
        rr=[]
        for v in candidates:
            tri=(v[:,None]*v)[ix];c=float(cost@tri)
            if c<=1e-17:continue
            rr.append((v/np.sqrt(c)).tolist())
        rays.append(rr);base+=width
    return rays


def ray_table(q,rays,spins,shift,order,shell_order,style="train"):
    from scipy.special import eval_jacobi,gammaln
    s=CoupledSDP(10,order,7,8,16,0,64,12,8,shell_order=shell_order,build_mesh=False)
    g=[]
    for b,(arr,raw) in enumerate(zip(rays,[s.G,s.Gs])):
        v=np.array(arr)
        ix=np.triu_indices(v.shape[1]);tr=v[:,ix[0]]*v[:,ix[1]]
        if b==0:tr*=s.radial_scale/q["radial_scale"]
        g.append(tr@raw)
    data=[];atoms=[]
    for j in spins:
        C=j*(j+7)
        if style=="train":
            m=np.unique(np.r_[1,np.linspace(1.012+shift*.04,2.6+shift*.04,29),
                np.geomspace(2.601+shift*.07,33,52),np.geomspace(33.2+shift,80000,38),
                C/np.arange(.7+shift*.23,80,1.7),C/np.geomspace(80.3+shift*.6,1100,18)])
        else:
            m=np.unique(np.r_[1,np.linspace(1.002,2.9,56),np.geomspace(2.91,70,74),np.geomspace(71,130000,53),
                C/np.arange(.28+shift*.31,120,.98),C/np.geomspace(121,2600,25)])
        m=m[(m>=1)&(m<=150000)]
        z=1/m;p=s.p[:,None];y=p*p*z;ys=s.ps[:,None]**2*z
        norm=1/math.comb(j+3,3)
        P=eval_jacobi(j,3,3,1-2*y)*norm;Ps=eval_jacobi(j,3,3,1-2*ys)*norm
        rg=g[0]@((1-y/2)*P);sg=g[1]@((1-ys/2)*Ps)
        Z=y*y;v=2*C/8;g3=(1.5-v)*z**3
        k0=(2-y)*P/(2*(1-y))-Z/(1-Z)
        k2=z*z*((2-y)*P/(1-y)**2-2*((1-Z)**-2-1)-y*((3-2*v)*Z/(1-Z)+2*Z/(1-Z)**2))/2
        n0=s.B0@(k0-1);n2=s.B2@(k2-z*z-p*p*g3)
        nulls=[float(poly.eval(j))*z**n for n,poly in s.null_terms]
        data.append(np.vstack([rg/z**2,sg/z**2,n0,n2,*nulls]).T)
        atoms.extend((j,float(t)) for t in m)
    return np.vstack(data),atoms


def solve_ray_lp(mat,nr,atoms,strategy="row"):
    # Row-first equilibration allows hard high-spin nulls to remain active
    # at low spin as well. Each primal variable is a scaled positive atom.
    if strategy=="row":
        r=np.maximum(1,np.max(abs(mat),axis=1))
        scale=np.maximum(np.max(abs(mat/r[:,None]),axis=0),1e-50)
    else:
        scale=np.maximum(1,np.max(abs(mat),axis=0))
        scale[:nr]=1
        r=np.maximum(1,np.max(abs(mat/scale),axis=1))
    A=mat/r[:,None]/scale
    cost=np.r_[np.ones(nr),np.zeros(len(scale)-nr)]
    for method in ("highs-ds","highs-ipm"):
        opt=linprog(cost/scale,A_ub=-A,b_ub=-1/r,bounds=[(0,None)]*nr+[(None,None)]*(len(scale)-nr),
                    method=method,options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if opt.success:break
    if not opt.success:return dict(status=opt.message)
    x=opt.x/scale
    nu=-opt.ineqlin.marginals/r;inds=np.flatnonzero(nu>0)
    mom=mat[inds,nr:].T@nu[inds]
    rel=abs(mom)/np.maximum(1e-90,abs(mat[inds,nr:]).T@nu[inds])
    return dict(cost=float(cost@x),vector=x.tolist(),train_min_ratio=float(np.min(mat@x)),primal=float(np.sum(nu)),
                atom_count=len(inds),max_relative_moment_residual=float(max(rel)),relative_moment_residual=rel.tolist(),
                atoms=[dict(m2=atoms[i][1],J=atoms[i][0],nu=float(nu[i]),rho_over_pi=float(nu[i]*atoms[i][1]/2)) for i in inds])


def run_ray_search():
    d=json.loads(OUT.read_text());q=d["gravity_search"][1]
    p2=json.loads((ROOT/"results/phase2_coupled_bounds.json").read_text())["10"]
    prev=p2["gravity_trials"][p2["gravity_summary"]["witness_index"]]
    s=CoupledSDP(10,210,7,8,16,0,64,12,8,build_mesh=False)
    rays=ray_basis(s,prev,q);nr=sum(map(len,rays))
    js=[*range(0,46,2),48,56,64,72,86,100,120,148,182,220,264,310]
    a,atoms=ray_table(q,rays,js,0,210,20)
    # Independent angular quadrature; save all work before optional further cuts.
    out=dict(rays=rays,radial_scale=q["radial_scale"],gram_grid=64,shell_count=16,records=[])
    b,xb=ray_table(q,rays,[*range(0,72,2),78,92,108,126,150,178,202,238,278,320,362],.71,378,32,"blind")
    import tempfile
    scratch=Path(tempfile.gettempdir())/"phase3_astra_rays.npz"
    np.savez(scratch,a=a,b=b,atoms=atoms,xb=xb)
    store("ray_search",out)
    refine_ray_tables(out,a,b,atoms,xb)


def refine_ray_tables(out,a,b,atoms,xb):
    nr=sum(map(len,out["rays"]))
    for degree in (4,6,8):
        nnull=len(circular_terms(10,degree)[1])
        width=nr+20+nnull
        aa=a[:,:width];bb=b[:,:width]
        for strat in ("column","row"):
            used=set()
            for it in range(8):
                ii=sorted(used);A=np.vstack([aa,bb[ii]]) if ii else aa
                tags=atoms+[xb[i] for i in ii]
                r=solve_ray_lp(A,nr,tags,strat)
                if "vector" not in r:
                    print("ray fail",degree,strat,r,flush=True);break
                v=np.array(r["vector"]);worst=bb@v
                r.update(iteration=it,degree=degree,strategy=strat,holdout_min_ratio=float(min(worst)),cuts=len(ii),
                         worst_at=xb[int(np.argmin(worst))])
                out["records"].append(r);store("ray_search",out)
                print("ray",degree,strat,it,r["cost"],r["train_min_ratio"],min(worst),r["max_relative_moment_residual"],flush=True)
                add=[int(i) for i in np.argsort(worst) if worst[i]<1-1e-7 and int(i) not in used][:80]
                if not add:break
                used.update(add)


def repair_amplitude(q,cap):
    """Convex repair with the pure VS amplitudes on the very same scale ladders."""
    from copy import deepcopy
    q=deepcopy(q)
    total_shrink=F(1)
    for _ in range(3):
        au=audit_amplitude(q,cap);q["audit"]=au
        if not au["first_negative"]:break
        worst=F(au["minimum_relative_residue"])
        if worst>=0:return None
        shrink=(1-F(1,10**10))/(1-worst)
        total_shrink*=shrink
        for t in q["coefficients"]:
            if t["a"]!=0:t["c"]=str(F(t["c"])*shrink)
    if q["audit"]["first_negative"]:return None
    vals=[sum(mpq(F(t["c"]))*features(t["a"],t["b"])[i]/mpq(F(t["scale"]))**n for t in q["coefficients"]) for i,n in enumerate([3,5,6])]
    q["eft"]={k:mp.nstr(v,60) for k,v in zip(("g0","g2","g3","g3_over_g0"),[*vals,vals[2]/vals[0]])}
    q["satellite_multiplier"]=str(total_shrink)
    q["noninteger_gravity_fraction"]=str(sum(F(t["c"]) for t in q["coefficients"] if t["scale"]!="1" and t["a"]==0))
    return q


def run_final_amplitudes():
    mp.mp.dps=80
    d=json.loads(OUT.read_text())
    candidates=[q for k in ("extended_hunt","balanced_hunt") for q in d[k] if "eft" in q]
    candidates+=[amplitude_search((F(1),),7,42,t,balanced=True) for t in ("g0","ratio")]
    final=[]
    for q in candidates:
        rec=repair_amplitude(q,100)
        if rec:final.append(rec)
    best={}
    for target in ("g0","g3_over_g0"):
        for cat in ("any_noninteger","noninteger_weight_above_0p001","integer"):
            if cat=="integer":eligible=[r for r in final if not r["audit"]["first_new_noninteger_poles"]]
            else:
                eligible=[r for r in final if r["audit"]["first_new_noninteger_poles"] and
                          F(r["noninteger_gravity_fraction"])>(0 if cat=="any_noninteger" else F(1,1000))]
            if not eligible:continue
            top=sorted(eligible,key=lambda r:-float(r["eft"][target]))[:2]
            more=[repair_amplitude(r,144) for r in top]
            best[target+"_"+cat]=max((r for r in more if r),key=lambda r:float(r["eft"][target]))
            r=best[target+"_"+cat];print("amplitude final",target,cat,r["eft"][target][:17],r["scales"],r["noninteger_gravity_fraction"],r["audit"]["spin_pole_tests"],flush=True)
    store("best_amplitudes",best)


def latitude_columns(atoms,labels):
    """Funk--Hecke eigenvalues of a single latitude, normalized to unit pole cost.
    Multiplying P_J by (3+x)/4 gives the gravitational kernel.
    """
    from scipy.special import eval_jacobi,poch
    atoms=np.array(atoms);out=np.empty((len(atoms),len(labels)))
    for j0 in np.unique(atoms[:,0]):
        j=int(j0);ii=np.flatnonzero(atoms[:,0]==j0);z=1/atoms[ii,1,None]
        rad=np.array([r for r,l in labels]);y=z*rad**2
        for l in sorted({l for r,l in labels}):
            ids=np.array([i for i,(_,ll) in enumerate(labels) if ll==l]);yy=y[:,ids]
            x=np.sqrt(1-yy)
            def square(J):
                if J<l:return np.zeros_like(yy)
                # d^l P_J(1) times the l-th transverse monomial projection.
                const=1.
                for h in range(l):
                    const*=((J-h)*(J+7+h))/(2*(4+h)*(2*h+8))
                # E[t^l P_l(t)]=l!/(8*10*...*(8+2l-2)).
                # P_J^(l)(1)/l! times the expectation cancels l!.
                norm=math.comb(J+3,J-l)
                pn=eval_jacobi(J-l,3+l,3+l,x)/norm
                return const*yy**l*pn**2
            val=(3*square(j)+(j+7)/(2*j+7)*square(j+1)+(j/(2*j+7))*square(j-1))/4
            cost=2.4/rad[ids]**2*math.factorial(l)/float(poch(6,l))
            out[np.ix_(ii,ids)]=val/z**2/cost
    return out


def core_repair(matrix,labels,vec,base_cost,atoms):
    # Certified nonnegative buffer columns permit safe clipping of very
    # large positive entries in an LP with nonnegative decision variables.
    action=matrix[:,:len(vec)]@vec
    lat=latitude_columns(atoms,labels)
    full=np.column_stack([action,lat])
    truncated=np.minimum(full,1e5)
    row=np.maximum(1,np.max(abs(truncated),axis=1))
    cost=np.r_[base_cost,np.ones(len(labels))]
    opt=linprog(cost,A_ub=-truncated/row[:,None],b_ub=-1/row,bounds=(0,None),method="highs",
                options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    if not opt.success:return None
    raw_min=float(min(full@opt.x))
    if raw_min<=0:return None
    x=opt.x*max(1,1/raw_min)*(1+1e-9)
    return dict(upper=float(cost@x),base_multiplier=x[0],buffer=[dict(a=a,l=l,coefficient=c) for c,(a,l) in zip(x[1:],labels) if c],
                min_ratio=float(min(full@x)),worst_at=list(atoms[int(np.argmin(full@x))]))


def ray_buffer():
    import tempfile
    o=json.loads(OUT.read_text());r=o["ray_search"];arr=np.load(Path(tempfile.gettempdir())/"phase3_astra_rays.npz")
    mat=np.vstack([arr["a"],arr["b"]]);atoms=np.vstack([arr["atoms"],arr["xb"]])
    labels=[(a,l) for a in [.1,.2,.32,.45,.59,.72,.84,1.] for l in (0,1,2,3)]
    out=[]
    for idx,z in enumerate(r["records"]):
        if z["holdout_min_ratio"]<.6:continue
        v=np.array(z["vector"]);q=core_repair(mat,labels,v,z["cost"],atoms)
        if q:
            out.append(dict(record=idx,**q))
            print("buffer",idx,z["degree"],z["cost"],q["upper"],q["buffer"][:2],flush=True)
    store("buffered_ray_duals",out)


def run_stable_lp():
    import tempfile,warnings
    from scipy.optimize import OptimizeWarning
    warnings.filterwarnings("ignore",category=OptimizeWarning)
    o=json.loads(OUT.read_text());r=o["ray_search"];nr=sum(map(len,r["rays"]))
    arr=np.load(Path(tempfile.gettempdir())/"phase3_astra_rays.npz")
    train,hold=arr["a"],arr["b"];ts,hs=arr["atoms"],arr["xb"]
    records=[]
    for k0,k2,n in [(7,5,3),(8,6,4),(9,6,6),(10,8,8),(12,8,8)]:
        ids=np.r_[np.arange(nr+k0),np.arange(nr+12,nr+12+k2),np.arange(nr+20,nr+20+len(circular_terms(10,n)[1]))].astype(int)
        aa=train[:,ids];bb=hold[:,ids]
        # Prior normalization is fixed at moderate Casimir, where the
        # gravity and crossing cancellations determine the physical result.
        anchor=aa[(ts[:,0]<=10)&(ts[:,1]<4)]
        sc=np.maximum(np.max(abs(anchor),axis=0),1e-8)
        sc[:nr]=1.;sc[nr:nr+k0]=.002;sc[nr+k0:nr+k0+k2]=.00002
        used=set();best=None
        for it in range(10):
            ii=sorted(used);A=np.vstack([aa,bb[ii]]) if ii else aa
            tags=np.vstack([ts,hs[ii]]) if ii else ts
            B=A/sc
            row=np.maximum(1,np.max(abs(B),axis=1))
            B=B/row[:,None]
            co=np.r_[np.ones(nr),np.zeros(len(sc)-nr)]
            opt=linprog(co,A_ub=-B,b_ub=-1.000001/row,bounds=[(0,None)]*nr+[(-2e4,2e4)]*(len(sc)-nr),
                     method="highs-ds",options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10,
                                             "small_matrix_value":1e-12})
            if not opt.success:
                print("stable fail",k0,k2,n,it,opt.message,flush=True);break
            x=opt.x/sc;wa=aa@x;wb=bb@x;minimum=min(np.min(wa),np.min(wb))
            nu=-opt.ineqlin.marginals/row
            active=np.flatnonzero(nu>0)
            nu_x=A[active,nr:].T@nu[active]
            rel=abs(nu_x)/np.maximum(1e-90,abs(A[active,nr:]).T@nu[active])
            full=np.zeros(train.shape[1]);full[ids]=x
            rec=dict(k0=k0,k2=k2,degree=n,it=it,upper=float(opt.fun),vector=full.tolist(),min_ratio=float(minimum),cuts=len(ii),
                     primal=float(sum(nu)),moment_residual=max(rel),moment_residuals=rel.tolist(),
                     atoms=[dict(J=int(tags[i,0]),m2=float(tags[i,1]),nu=float(nu[i]),rho_over_pi=float(nu[i]*tags[i,1]/2)) for i in active])
            if minimum>0:
                rec["scaled_upper"]=float(opt.fun*max(1,1/minimum))
                if best is None or rec["scaled_upper"]<best["scaled_upper"]:best=rec
            add=[int(i) for i in np.argsort(wb) if wb[i]<.999999 and int(i) not in used][:48]
            if not add:break
            used.update(add)
        if best:
            print("stable",k0,k2,n,best["upper"],best["min_ratio"],best["scaled_upper"],best["moment_residual"],flush=True)
            records.append(best);store("stable_rays",records)


def run_shell_only():
    import tempfile,warnings
    from scipy.optimize import OptimizeWarning
    warnings.filterwarnings("ignore",category=OptimizeWarning)
    d=json.loads(OUT.read_text());ray=d["ray_search"];nr=sum(map(len,ray["rays"]));first=len(ray["rays"][0])
    t=np.load(Path(tempfile.gettempdir())/"phase3_astra_rays.npz")
    allm=np.vstack([t["a"],t["b"]]);at=np.vstack([t["atoms"],t["xb"]])
    # Intrinsic buffers have explicit nonnegative finite-mass kernels.
    lat=[(.26,0),(.45,0),(.68,0),(.85,1),(1.,0),(1.,1),(1.,2),(.8,2)]
    H=latitude_columns(at,lat)
    allm=np.column_stack([allm[:,:nr],H,allm[:,nr:]])
    nr+=len(lat);out=[]
    for n,k0,k2 in [(3,7,5),(4,8,6),(6,8,6),(8,10,8)]:
        nullcount=len(circular_terms(10,n)[1])
        ids=np.r_[np.arange(first,nr),np.arange(nr,nr+k0),np.arange(nr+12,nr+12+k2),
                  np.arange(nr+20,nr+20+nullcount)].astype(int)
        mat=allm[:,ids];rays=nr-first;anchor=mat[(at[:,0]<=10)&(at[:,1]<4)]
        sc=np.maximum(1e-8,np.max(abs(anchor),axis=0));sc[:rays]=1;sc[rays:rays+k0]=.002;sc[rays+k0:rays+k0+k2]=.00002
        B=mat/sc;row=np.maximum(1,np.max(abs(B),axis=1))
        obj=np.r_[np.ones(rays),np.zeros(len(sc)-rays)]
        opt=linprog(obj,A_ub=-(B/row[:,None]),b_ub=-1.000003/row,
            bounds=[(0,None)]*rays+[(-15000,15000)]*(len(sc)-rays),method="highs-ds",
            options={"small_matrix_value":1e-12,"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
        if not opt.success:print("shell fail",n,opt.message,flush=True);continue
        x=opt.x/sc;v=np.zeros(allm.shape[1]);v[ids]=x
        action=mat@x;scale=max(1,1/min(action)) if min(action)>0 else 1
        nu=-opt.ineqlin.marginals/row;idx=np.flatnonzero(nu>0)
        moments=mat[idx,rays:].T@nu[idx];rel=abs(moments)/np.maximum(1e-90,abs(mat[idx,rays:]).T@nu[idx])
        raysw=np.array(ray["rays"][1])
        wt=v[first:nr-len(lat)];active=np.flatnonzero(wt>0)
        fact=(np.sqrt(wt[active])[:,None]*raysw[active]).tolist()
        q=dict(degree=n,cost=float(opt.fun),train_min_ratio=float(min(action)),primal=float(sum(nu)),max_moment_relative=float(max(rel)),
            moment_relative=rel.tolist(),coordinate_limit_active=bool(np.max(abs(opt.x[rays:]))>14999),
            factors=fact,latitude=[dict(a=a,l=l,c=float(c)) for (a,l),c in zip(lat,v[nr-len(lat):nr]) if c>0],
            radial_grid=64,shell_count=16,B0=v[nr:nr+12].tolist(),B2=v[nr+12:nr+20].tolist(),nulls=v[nr+20:].tolist(),
            atoms=[dict(J=int(at[i,0]),m2=float(at[i,1]),nu=float(nu[i]),rho_over_pi=float(nu[i]*at[i,1]/2)) for i in idx])
        print("onlyshell",n,q["cost"],q["train_min_ratio"],len(fact),q["latitude"],flush=True)
        out.append(q);store("shell_only",out)


def shell_positions(q):
    k=q["shell_count"];grid=q["radial_grid"];n=k//2
    sites=np.r_[np.linspace(1,grid-n,k-n).round().astype(int),np.arange(grid-n+1,grid+1)]
    return [F(int(i),2*grid) for i in sites]


def exact_shell_cost(q):
    radii=shell_positions(q);total=F(0)
    for vec in q["factors"]:
        f=list(map(lambda x:F(str(x)),vec))
        for i,r in enumerate(radii):
            for j in range(i,len(radii)):
                v=r/radii[j];u=v*v
                total+=(1+(i!=j))*f[i]*f[j]*v*(1-u/2+u*u/10)
    return total+sum(F(str(t["c"])) for t in q["latitude"])


def hankel_minima(q):
    from scipy.special import hyp0f1
    r=np.array(shell_positions(q),float);f=np.array(q["factors"])*r
    def evalh(w):return np.sum((f@hyp0f1(4,-r*r*w))**2)
    ws=np.linspace(.001,1500,9000)
    val=np.sum((f@hyp0f1(4,-r[:,None]**2*ws))**2,axis=0)
    return [(fit.x,fit.fun) for i in np.flatnonzero((val[1:-1]<val[:-2])&(val[1:-1]<val[2:]))+1
            for fit in [minimize_scalar(evalh,bounds=(ws[i-1],ws[i+1]),method="bounded")]]


def validate_shells():
    from phase2_coupled_bootstrap import shell_gram
    from scipy.special import roots_legendre,eval_jacobi
    qs=json.loads(OUT.read_text())["shell_only"]
    js=[*range(0,62,2),62,66,72,80,94,112,134,158,188,226,272,326,402,510,650,850,1100]
    p,w=roots_legendre(460);p=(1+p)/2;w/=2
    ps,G,c=shell_gram(10,16,0,64,36)
    weights=[];mins=[];archive=[];coordinates=[]
    b0=[];b2=[];lams=[];extrema=[]
    for q in qs:
        assert not q["latitude"]
        Q=np.array(q["factors"]).T@np.array(q["factors"])
        weights.append(Q[np.triu_indices(16)]@G)
        b0.append(np.polynomial.legendre.legval(2*p-1,q["B0"])*w*(1-p)**2)
        b2.append(np.polynomial.legendre.legval(2*p-1,q["B2"])*w*(1-p)**4)
        lams.append(q["nulls"]);extrema.append(hankel_minima(q));mins.append([])
    weights,b0,b2,lams=map(np.array,(weights,b0,b2,lams))
    base=circular_terms(10,8)[0][4:]
    for j in js:
        C=j*(j+7);v=C/4
        cand=np.concatenate([np.linspace(1.000017,2.7,187),np.geomspace(2.7001,1200,235)]) if j<80 else np.geomspace(1.001,80000,160)
        ws=[x for tab in extrema for x,y in tab]
        m=np.unique(np.r_[1,cand,C/np.geomspace(.15,2900,200),C/np.array(ws) if ws else [],C/np.arange(.45,140,.47)])
        m=m[(m>=1)&(m<=3e7)]
        nu=[(n,sum(F(a)*C**k for k,a in enumerate(arr))) for n,arr in base]
        N=np.array([[float(c) for n,c in nu]]).T
        def action(m):
            z=1/m;yy=p[:,None]**2*z;ys=ps[:,None]**2*z;D=math.comb(j+3,3)
            P=eval_jacobi(j,3,3,1-2*yy)/D;S=eval_jacobi(j,3,3,1-2*ys)/D
            Z=yy*yy
            k0=(2-yy)*P/(2*(1-yy))-Z/(1-Z)-1
            k2=z*z*((2-yy)*P/(1-yy)**2-2*((1-Z)**-2-1)-yy*((3-2*v)*Z/(1-Z)+2*Z/(1-Z)**2))/2-z*z-p[:,None]**2*(1.5-v)*z**3
            ns=N*np.array([z**n for n,c in nu])
            return weights@((1-ys/2)*S)/z**2+b0@k0+b2@k2+lams@ns
        vals=np.column_stack([action(seg) for seg in np.array_split(m,max(1,len(m)//100))])
        archive.append(vals.T)
        coordinates.extend((j,float(mass)) for mass in m)
        extra=[]
        for iq,q in enumerate(qs):
            k=int(np.argmin(vals[iq]));lo=m[max(0,k-1)];hi=m[min(len(m)-1,k+1)]
            refined=minimize_scalar(lambda mass:action(np.array([mass]))[iq,0],bounds=(lo,hi),method="bounded",options={"maxiter":16})
            cand=min((vals[iq,k],m[k]),(refined.fun,refined.x))
            mins[iq].append([float(cand[0]),float(cand[1]),j])
            extra.append(refined.x)
        archive.append(action(np.array(extra)).T)
        coordinates.extend((j,float(mass)) for mass in extra)
        if j in (30,62,134,402,850):print("mass audit at J",j,[min(x) for x in mins],flush=True)
    out=[]
    for q,ms,ex in zip(qs,mins,extrema):
        worst=min(ms);cost=exact_shell_cost(q)
        out.append(dict(degree=q["degree"],exact_cost=str(cost),cost_decimal=float(cost),worst=worst,per_spin_minima=ms,
                        hankel_minima=ex,spins=js,min_ratio_scaled_cost=float(cost)/min(1,worst[0]) if worst[0]>0 else None))
    store("shell_audit",out)
    import tempfile
    np.savez(Path(tempfile.gettempdir())/"phase3_astra_shell_audit.npz",action=np.vstack(archive),coordinates=coordinates)


def run_fine_ratio():
    from phase2_coupled_bootstrap import exact_lp
    rows,names=restricted_ratio_rows("fine_unrestricted",tail=12,div=12)
    lhs=[(r[0],*r[4:]) for r in rows];xs=exact_lp(lhs,[r[2] for r in rows],[1]+[0]*len(names))
    assert all(sum(a*b for a,b in zip(row,xs))>=r[2] for row,r in zip(lhs,rows))
    r=dict(mode="fine_unrestricted",upper=str(xs[0]),decimal=float(xs[0]),tail=12,div=12,nulls=dict(zip(names,map(str,xs[1:]))),rows=len(rows))
    print("fine upper",r["decimal"],flush=True);store("fine_ratio_certificate",r)


def buffer_shells(audited_only=False):
    import tempfile
    d=json.loads(OUT.read_text());qs=d["shell_only"];out=[]
    labels=[(r,l) for r in [.14,.23,.34,.46,.58,.71,.84,1.] for l in (0,1,2,3,4)]
    if audited_only:
        a=np.load(Path(tempfile.gettempdir())/"phase3_astra_shell_audit.npz")
        coords=a["coordinates"];H=latitude_columns(coords,labels);vals=a["action"]
    for i,(q,ar) in enumerate(zip(qs,d["shell_audit"])):
        if not audited_only:
            coords=np.array([[j,m] for v,m,j in ar["per_spin_minima"]])
            H=latitude_columns(coords,labels);val=np.array([v for v,m,j in ar["per_spin_minima"]])
        else:val=vals[:,i]
        # Each latitude contribution is analytically >=0 everywhere. Restrict
        # the repair to a nonnegative addition and upward base normalization.
        A=np.column_stack([np.minimum(val,1e6),np.minimum(H,1e6)])
        cost=np.r_[float(F(ar["exact_cost"])),np.ones(len(labels))]
        rhs=1.0001-np.minimum(val,1.0001)
        sol=linprog(cost,A_ub=-A,b_ub=-rhs,bounds=(0,None),method="highs",options={"primal_feasibility_tolerance":1e-10})
        if not sol.success:continue
        x=sol.x.copy();x[0]+=1
        # Round positive coefficients upward, preserving the positivity cone.
        c=math.ceil(x[0]*1e9)/1e9;weights=np.ceil(x[1:]*1e9)/1e9
        exact=F(str(c))*F(ar["exact_cost"])+sum(F(str(t)) for t in weights)
        record=dict(degree=q["degree"],trial=i,base_scale=str(c),latitude=[dict(a=str(r),ell=l,weight=str(float(w))) for (r,l),w in zip(labels,weights) if w],
                    cost_exact=str(exact),cost=float(exact),min_ratio=float(min(c*val+H@weights)),
                    check="dense continuous-mass search and independent PSD analytic buffers" if audited_only else "per-spin minima only")
        print("final buffer",record["degree"],record["cost"],record["min_ratio"],record["latitude"],flush=True)
        out.append(record)
    store("audited_shell_repairs" if audited_only else "initial_shell_repairs",out)


def legendre_weight(coeff,vanish):
    x=sp.Symbol("p")
    poly=sum(sp.Rational(str(c))*sp.legendre(i,2*x-1) for i,c in enumerate(coeff) if c)
    return list(reversed(list(map(F,sp.Poly(poly*(1-x)**vanish,x).all_coeffs()))))


def shell_moments(q,kmax):
    rr=shell_positions(q)
    factors=[[F(str(a)) for a in row] for row in q["factors"]]
    mom=[F(0)]*(kmax+1)
    for i,r in enumerate(rr):
        for j in range(i,len(rr)):
            s=rr[j];L=r*r+s*s;H=2*r*s
            c=(1+(i!=j))*r*s*sum(v[i]*v[j] for v in factors)
            if not c:continue
            a,b=F(1),L;mom[0]+=c
            if kmax:mom[1]+=c*b
            for k in range(1,kmax):
                a,b=b,((2*k+7)*L*b+k*(H*H-L*L)*a)/(k+7)
                mom[k+1]+=c*b
    return mom


def angular_coeffs(j):
    p=[F(1)]
    for i in range(j):
        p.append(-p[-1]*F((j-i)*(j+i+7),(i+1)*(i+4)))
    return p


def lat_exact(J,z,a,l):
    def square(j):
        if j<l:return F(0)
        c=math.prod(F((j-i)*(j+7+i),2*(4+i)*(8+2*i)) for i in range(l))
        t2=1-z*a*a;d=10+2*l
        x0=x1=F(1);n=j-l
        if n==0:h=x0
        else:
            for k in range(1,n):
                x0,x1=x1,((2*k+d-3)*(t2 if k%2 else 1)*x1-k*x0)/(k+d-3)
            h=x1
        return c*(z*a*a)**l*h*h*(t2 if n%2 else 1)
    pole=F(12,5)/a**2/math.comb(l+5,l)
    return (3*square(J)+F(J+7,2*J+7)*square(J+1)+F(J,2*J+7)*square(J-1))/(4*pole*z*z)


def inverse_moments(z,degree,terms=170):
    # 1/(1+zp²) = sum [z(1-p²)/(1+z)]^n/(1+z), with a positive
    # geometric remainder uniformly bounded by (z/(1+z))^(N+1).
    ratio=z/(1+z);val=[];err=[]
    for k in range(degree+1):
        term=F(1,k+1)/(1+z);total=term
        for n in range(terms):
            term=term*ratio*F(2*(n+1),2*n+k+3);total+=term
        val.append(total);err.append(ratio**(terms+1)/(k+1))
    return val,err


def exact_atom_action(q,repair,j,m2,mom,weights):
    z=1/m2;C=j*(j+7);v=F(C,4);p=angular_coeffs(j);w0,w2=weights
    def integrate(poly,k):return sum(c/F(i+2*k+1) for i,c in enumerate(poly))
    grav=sum(b*z**k*(mom[k]-z*mom[k+1]/2) for k,b in enumerate(p))/z**2
    # Exact cancellation of the apparent singularities at y=1, y=z p².
    # Q1=(P-1)/(1-y); Q2=(P-1+v*(1-y))/(1-y)^2, both polynomials for even spin.
    q1=np.cumsum(np.array([p[0]-1,*p[1:]],dtype=object)).tolist()[:-1]
    q2=[]
    if j:
        q2=np.cumsum(np.cumsum(np.array([p[0]-1+v,p[1]-v,*p[2:]],dtype=object))).tolist()[:-2]
    def rational_part(poly,w):
        return sum(b*z**k*(integrate(w,k)-z*integrate(w,k+1)/2) for k,b in enumerate(poly))
    analytic=rational_part(q1,w0)+integrate(w0,0)/2
    analytic+=z*z*(rational_part(q2,w2)-v*integrate(w2,0)/2)
    d=max(len(w0),len(w2))
    coeff=[-((w0[k] if k<len(w0) else 0)+v*z*z*(w2[k] if k<len(w2) else 0))/2 for k in range(d)]
    # Keep the error budget below 1e-35 even when the improved B2 weights are large.
    N=max(20,int((40+math.log10(1+sum(abs(float(c)) for c in coeff)))/(-math.log10(float(z/(1+z)))))+2)
    iv,ie=inverse_moments(z,d-1,N)
    analytic+=sum(c*t for c,t in zip(coeff,iv))
    error=sum(abs(c)*t for c,t in zip(coeff,ie))
    for multiplier,(n,cs) in zip(q["nulls"],circular_terms(10,8)[0][4:]):
        analytic+=F(str(multiplier))*z**n*sum(F(a)*C**k for k,a in enumerate(cs))
    s=F(repair["base_scale"]);value=s*(grav+analytic)
    value+=sum(F(buf["weight"])*lat_exact(j,z,F(buf["a"]),buf["ell"]) for buf in repair["latitude"])
    if repair.get("additional_X8"):
        n,cs=circular_terms(10,8)[0][4+circular_terms(10,8)[1].index("s^0t^8-s^8t^0")]
        value+=F(repair["additional_X8"])*z**n*sum(F(c)*C**i for i,c in enumerate(cs))
    return value,s*error


def exact_checks():
    o=json.loads(OUT.read_text());certs=o["audited_shell_repairs"];out=[]
    for rr in sorted([r for r in certs if r["degree"] in (3,8)],key=lambda r:r["degree"]):
        q=o["shell_only"][rr["trial"]];audit=o["shell_audit"][rr["trial"]]
        selected=[(0,F(1)),(2,F("1.90")),(4,F("3.02")),(12,F("11.03"))]
        selected.extend((j,F(str(m))) for ratio,m,j in sorted(audit["per_spin_minima"]) if j<=116 and len(selected)<13)
        selected=list(dict.fromkeys(selected));mom=shell_moments(q,max(j for j,_ in selected)+1)
        weights=legendre_weight(q["B0"],2),legendre_weight(q["B2"],4)
        rows=[]
        for j,m in selected:
            v,e=exact_atom_action(q,rr,j,m,mom,weights)
            # Round the rational enclosure outward to 32 decimal places.
            scale=10**32
            low=F(math.floor((v-e)*scale),scale);high=F(math.ceil((v+e)*scale),scale)
            rows.append(dict(J=j,m2=str(m),kernel_lower=str(low),kernel_upper=str(high),decimal=float(v)))
            print("exact atom",rr["degree"],j,round(float(m),6),float(v),flush=True)
        out.append(dict(degree=rr["degree"],evaluations=rows));store("exact_finite_atoms",out)


def primal_gravity_checks():
    from scipy.linalg import eigvalsh
    o=json.loads(OUT.read_text());records=[]
    for q in o["shell_only"]:
        s=CoupledSDP(10,384,7,8,16,0,64,12,8,shell_order=40,build_mesh=False)
        atoms=q["atoms"];mats=[]
        for a in atoms:
            mats.append(s.columns(np.array([a["m2"]]),[a["J"]])[0]*a["m2"]**2)
        K=np.array(mats);wt=np.array([a["nu"] for a in atoms])
        width=7*8//2
        # Generalized eigenvalues >1 quantify the full PSD constraints
        # omitted by the rank-one ray restriction.
        ids=np.triu_indices(16)
        def matrix(flat):
            mat=np.zeros((16,16));mat[ids]=flat/(1+(ids[0]!=ids[1]));return mat+mat.T-np.diag(mat.diagonal())
        M=matrix(K[:,width:width+len(ids[0])].T@wt);B=matrix(s.cost[width:])
        eig,U=np.linalg.eigh(B);idx=eig>max(eig)*1e-12;L=U[:,idx]/np.sqrt(eig[idx])
        vals=np.linalg.eigvalsh(L.T@M@L)
        cols=circular_terms(10,8)[0][4:];res=[]
        for n,c in cols[:len(circular_terms(10,q["degree"])[1])]:
            terms=[]
            for a in atoms:
                j=a["J"];t=F(str(a["m2"]));C=j*(j+7)
                terms.append(F(str(a["nu"]))*sum(F(v)*C**k for k,v in enumerate(c))/t**n)
            res.append(float(abs(sum(terms))/sum(map(abs,terms))))
        records.append(dict(degree=q["degree"],total_nu=float(sum(wt)),full_shell_gram_max_moment_eigen=float(max(vals)),
                            full_shell_gram_rank=sum(map(int,idx)),exact_decimal_atom_relative_forward_residuals=res,
                            scope="Multipliers of the finite ray LP. The full shell Gram inequality requires every eigenvalue <=1; a violation excludes interpreting these weights as a full PSD primal."))
        print("primal check",q["degree"],max(vals),max(res),flush=True)
    store("gravity_primal_checks",records)


def interstitial(guarded=False):
    """Independent polynomial-in-mass evaluation around all small-impact minima.
    Horner evaluation uses decimal precision; no massive Gegenbauer quadrature.
    """
    from decimal import Decimal as D,getcontext
    from scipy.special import roots_legendre
    getcontext().prec=68
    def dec(x):
        return D(x.numerator)/D(x.denominator) if isinstance(x,F) else D(str(x))
    o=json.loads(OUT.read_text())
    repair=(o["guarded_gravity"] if guarded else next(r for r in o["audited_shell_repairs"] if r["degree"]==8))
    q=o["shell_only"][repair["trial"]]
    cap=160
    mom=list(map(dec,shell_moments(q,cap+1)))
    w0,w2=legendre_weight(q["B0"],2),legendre_weight(q["B2"],4)
    ws=[[dec(sum(c/F(i+2*k+1) for i,c in enumerate(w))) for k in range(cap+2)] for w in (w0,w2)]
    p,weights=roots_legendre(70);p=(p+1)/2;weights/=2
    b0=weights*(1-p)**2*np.polynomial.legendre.legval(2*p-1,q["B0"])
    b2=weights*(1-p)**4*np.polynomial.legendre.legval(2*p-1,q["B2"])
    nulls=circular_terms(10,8)[0][4:]
    labels=[(float(t["a"]),t["ell"]) for t in repair["latitude"]]
    latw=np.array([float(t["weight"]) for t in repair["latitude"]])
    poles=[x for x,y in o["shell_audit"][repair["trial"]]["hankel_minima"] if x<1300]
    points=[];count=0
    for j in [*range(0,402,2),*range(406,1201,12),1500,2000,3000]:
        C=j*(j+7);v=D(C)/4
        scale=D(max(1,C));K=min(j,cap)
        co=[D(0)]*(K+7);ak=D(1);s1=D(0);s2=D(0)
        for k in range(K+1):
            co[k]+=ak*mom[k];co[k+1]-=ak*mom[k+1]/2
            # Q1 and Q2 coefficients are prefix sums from polynomial division.
            s1+=ak-(1 if k==0 else 0)
            s2+=s1+(v if k==0 else 0)
            if k<j:
                co[k+2]+=s1*ws[0][k];co[k+3]-=s1*ws[0][k+1]/2
            if k<j-1:
                co[k+4]+=s2*ws[1][k];co[k+5]-=s2*ws[1][k+1]/2
            ak*=D(-(j-k)*(j+k+7))/((k+1)*(k+4))
        co[2]+=ws[0][0]/2;co[4]-=v*ws[1][0]/2
        if len(co)<11:co.extend([D(0)]*(11-len(co)))
        for label,lam,(n,cs) in zip(circular_terms(10,8)[1],q["nulls"],nulls):
            coeff=dec(lam)
            if guarded and label=="s^0t^8-s^8t^0":coeff+=dec(F(repair["additional_X8"]))/dec(F(repair["base_scale"]))
            co[n+2]+=coeff*dec(sum(F(a)*C**k for k,a in enumerate(cs)))
        co=[a/scale**i for i,a in enumerate(co)] if C else co
        def evaluate(w):
            m=max(1,float(scale)/w) if C else max(1,1/w)
            z=1/m;arg=dec(z*max(1,C));val=D(0)
            for a in reversed(co):val=val*arg+a
            inv=1/(1+z*p*p)
            ans=(float(val)/z**2-(b0@inv+float(v)*z*z*(b2@inv))/2)*float(repair["base_scale"])
            return ans+float(latitude_columns([(j,m)],labels)[0]@latw),m
        grid=[]
        if j<38:
            grid.extend(np.linspace(.003,max(1,C),155))
            grid.extend(float(scale)/m for m in [1,1.02,1.1,1.43,1.9,2.1,3,4.45,5.45,7,8.5,11,14,18,35])
        else:grid.extend(np.geomspace(.3,min(C,1300),90))
        if guarded and j<=190:
            grid.extend(np.arange(.6,min(max(1,C),425),.44))
        for x in poles:
            if x>max(1,C):continue
            grid.extend(np.linspace(x-2,x+2,19))
        grid=sorted({float(x) for x in grid if 0<x<=max(1,C) and (x<=1300 or j<38)})
        vals=[evaluate(w)[0] for w in grid];count+=len(vals)
        extrema=[i for i in range(1,len(vals)-1) if vals[i]<=vals[i-1] and vals[i]<=vals[i+1]]
        ii=sorted(set([0,len(vals)-1,*extrema]),key=lambda i:vals[i])[:(10 if guarded else 3)]
        lowest=(math.inf,0)
        for i in ii:
            wl,wh=grid[max(0,i-1)],grid[min(len(grid)-1,i+1)]
            result=minimize_scalar(lambda w:evaluate(w)[0],bounds=(wl,wh),method="bounded",options={"xatol":1e-9})
            lowest=min(lowest,evaluate(result.x),evaluate(grid[i]));count+=result.nfev
        points.append([lowest[0],lowest[1],j])
        if j in (30,100,200,400,802):print("interstitial",j,min(points),flush=True)
    store("guarded_interstitial" if guarded else "interstitial",dict(degree=8,minimum=min(points),per_spin=points,num_evaluations=int(count),
                independent_polynomial_decimal_digits=68,series_cap=cap,high_spin_w_limit=1300,
                scope="This is a numerical search over masses and spins, including missed intermediate spins. Only exact-point intervals below certify finite atoms."))


def phase2_tip():
    """Recreate the actual Phase 2 optimization before numerical repairs and read its KKT multipliers."""
    s=CoupledSDP(10,180,7,6,16,0,64)
    low=np.unique(np.r_[np.linspace(1,2.5,26),np.geomspace(2.5,32,29),np.geomspace(32,1200,24)])
    test=np.unique(np.r_[np.linspace(1,2.5,51),np.geomspace(2.5,32,50),np.geomspace(32,6000,63)])
    masses=np.unique(np.r_[np.linspace(1,3,31),np.geomspace(3,30000,110)])
    j0=[*range(0,42,2),48,56,68,80,96];j1=[*range(0,82,2),96,110,128,152,180]
    j2=[*range(0,62,2),76,90,104,124,148,174,196,224,260,300]
    tag=lambda ms,js:[(j,m) for j in js for m in ms]
    train=tag(low,j0)+tag(masses,j2)[::7]
    s.raw=np.vstack([s.raw,s.columns(masses,j2)[::7]])
    q=s.solve([1,0,0]);ii=sorted(s.extras)
    assert "upper" in q
    raw=np.vstack([s.raw,s.test[ii]]) if ii else s.raw
    tags=train+[tag(test,j1)[i] for i in ii]
    cols=raw[:,:-3];rhs=raw[:,-3]
    scale=np.maximum(1,np.maximum(abs(s.raw[:,:-3]).max(axis=0),abs(s.test[:,:-3]).max(axis=0)))
    k=len(s.cost);scale[:k]=1
    B=cols/scale
    row=np.maximum(1e-13,np.maximum(abs(rhs),np.max(abs(B),axis=1)))
    grams=[cp.Variable((n,n),symmetric=True) for n in (7,16)]
    blocks=[cp.hstack([Q[i,j] for i,j in zip(*np.triu_indices(Q.shape[0]))]) for Q in grams]
    x=cp.hstack(blocks);y=cp.Variable(B.shape[1]-k)
    atoms=(B/row[:,None])@cp.hstack([x,y])>=rhs/row
    lp=cp.Problem(cp.Minimize(s.cost@x),[Q>>0 for Q in grams]+[atoms])
    lp.solve(solver="CLARABEL",tol_gap_abs=3e-8,tol_feas=3e-8,tol_gap_rel=3e-8,max_iter=250)
    wt=atoms.dual_value*rhs/row
    ag={}
    for (j,m),v in zip(tags,wt):
        if v>0:ag[j,m]=ag.get((j,m),0)+v
    result=[dict(J=j,m2=float(m),nu=float(v),rho_over_pi=float(v*m/2)) for (j,m),v in sorted(ag.items())]
    mom=cols[:,k:].T@(wt/rhs);den=abs(cols[:,k:]).T@(wt/rhs)
    record=dict(target_phase2_repaired=3.0049332626387026,regenerated_pre_repair=q["upper"],raw_solver_objective=lp.value,
                moment_relative=(abs(mom)/np.maximum(den,1e-85)).tolist(),primal=float(sum(wt)),added_cuts=len(ii),
                atoms=result,scope="Primal inequality multipliers of the matching finite Phase 2 SDP before projection and small audit repairs. Tiny masses in the measure can dominate high-spin moments; inspect residuals before using it as a primal witness.")
    store("phase2_tip",record);print("phase2 spectrum",lp.value,q["upper"],sum(wt),len(ii),max(record["moment_relative"]),flush=True)


def guard_gravity():
    o=json.loads(OUT.read_text());q=next(r.copy() for r in o["audited_shell_repairs"] if r["degree"]==8)
    base=o["shell_only"][q["trial"]]
    j=sp.Symbol("j");C=j*(j+7);terms,labels=circular_terms(10,8)
    n,cs=terms[4+labels.index("s^0t^8-s^8t^0")]
    poly=sum(sp.Rational(c)*C**i for i,c in enumerate(cs))
    assert all(poly.subs(j,k)==-sp.Rational(1,2) for k in (0,2,4,6))
    shifted=sp.Poly(poly.subs(j,j+8),j)
    assert all(c>=0 for c in shifted.all_coeffs())
    rr=o["interstitial"]["minimum"];m=F(str(rr[1]));jj=rr[2]
    moment=shell_moments(base,jj+1)
    wm=legendre_weight(base["B0"],2),legendre_weight(base["B2"],4)
    v,e=exact_atom_action(base,q,jj,m,moment,wm)
    assert v+e<0
    q["rejected_predecessor"]=dict(m2=str(m),J=jj,kernel_upper=str(F(math.ceil((v+e)*10**28),10**28)))
    q["additional_X8"]="1/10000"
    q["guard_proof"]=dict(shifted_spin_polynomial_descending=list(map(str,shifted.all_coeffs())),low_even_spin_coeff="-1/2",
                          scope="This added forward null raises every atom with J>=8 and reduces any lower-spin action by at most 1/20000. It preserves the exact cost and high-mass fixed-impact limit.")
    v,e=exact_atom_action(base,q,jj,m,moment,wm)
    assert v-e>1
    q["repaired_atom_lower"]=str(F(math.floor((v-e)*10**28),10**28))
    q["impact_proof"]="All Euclidean shell coefficients define exact decimal-rational Gram factors. At b>0 the two positive latitude harmonic buffers are proportional to strictly positive prefactors times J4(b/2)^2 and J5(b/2)^2. Adjacent Bessel functions cannot share a positive zero (recurrence and uniqueness of the Bessel ODE). At b=0 a shell factor has nonzero total mass."
    r=shell_positions(base);assert any(sum(F(str(a))*x for a,x in zip(v,r)) for v in base["factors"])
    q["scope"]="Strict continuum positivity of the asymptotic impact kernel. The finite-mass inequalities receive interstitial numerical tests and selected exact rational enclosures, not a uniform continuum proof."
    store("guarded_gravity",q)
    interstitial(True)


def primal_exchange(degree=6):
    """Direct spectral LP with full finite-dimensional PSD constraints enforced by eigenvector cuts."""
    from scipy.linalg import svd
    from scipy.optimize import OptimizeWarning
    import warnings
    warnings.filterwarnings("ignore",category=OptimizeWarning)
    s=CoupledSDP(10,210,7,degree,16,0,64,7,5,build_mesh=False)
    m=np.unique(np.r_[np.linspace(1,2.5,41),[1.896,1.9,2.04,2.085,2.99,3.02,3.05,4.45,4.5,5.43,7,8.45,11.05,14.2],np.geomspace(2.51,20000,100)])
    js=[*range(0,36,2),40,46,54,64,76,90,108,130,164,200]
    if degree==8:
        doc=json.loads(OUT.read_text())
        tip=next(q for q in doc["shell_only"] if q["degree"]==8)
        m=np.unique(np.r_[m,[a["m2"] for a in tip["atoms"] if a["nu"]>1e-6],
                   np.linspace(1.84,1.95,9),np.linspace(2.95,3.08,9),np.geomspace(200,75000,16)])
        js=sorted(set(js)|{48,50,78,112,152,224,280})
    raw=s.columns(m,js);atoms=[(j,float(k)) for j in js for k in m]
    # Intentionally solve the same radial and shell cones (not just a
    # selected set of rays). All unsmeared nulls through degree 6 enter.
    k=len(s.cost);n0=28
    groups=[];effective=[]
    for n,part,c in [(7,raw[:,:n0],s.cost[:n0]),(16,raw[:,n0:k],s.cost[n0:])]:
        L=pole_whitener(c,n,relative=1e-13);T=gram_transform(n,L)
        block=(part@T)/raw[:,-3,None]
        ii,jj=np.triu_indices(L.shape[1])
        block/=1+(ii!=jj)
        effective.append((ii,jj));groups.append(block)
    N=raw[:,k:-3]/raw[:,-3,None]
    eqscale=np.max(abs(N[[a[0]<=8 and a[1]<3 for a in atoms]]),axis=0);eqscale=np.maximum(eqscale,1e-12)
    ne=N/eqscale
    atomscale=np.maximum(1,np.maximum(np.max(abs(ne),axis=1),np.max(abs(np.hstack(groups)),axis=1)))
    eq=ne.T/atomscale
    u,sv,vt=svd(eq,full_matrices=False)
    E=vt[sv>sv[0]*1e-14]
    cuts=[b[:,i==j].T/atomscale for b,(i,j) in zip(groups,effective)]
    cuts=np.vstack(cuts).tolist();history=[];best=None
    for it in range(95):
        opt=linprog(-1/atomscale,A_eq=E,b_eq=np.zeros(len(E)),A_ub=np.array(cuts),b_ub=np.ones(len(cuts)),
                    bounds=(0,None),method="highs-ds",options={"small_matrix_value":1e-12,"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
        if not opt.success:
            print("spectral primal failed",opt.message,flush=True);break
        nu=opt.x/atomscale;mw=0.;new=[]
        for b,(i,j) in zip(groups,effective):
            M=np.zeros((int(max(j)+1),)*2);M[i,j]=b.T@nu;M+=np.triu(M,1).T
            eig,U=np.linalg.eigh(M);mw=max(mw,max(eig))
            for p in np.where(eig>1+1e-7)[0]:
                v=U[:,p]
                new.append(b@(v[i]*v[j]*(1+(i!=j)))/atomscale)
        factor=max(1,mw)*(1+1e-9);nu/=factor
        pos=np.flatnonzero(nu>0)
        residual=abs(N[pos].T@nu[pos])/np.maximum(1e-90,abs(N[pos]).T@nu[pos])
        val=float(sum(nu))
        if best is None or val>best["sum_nu"]:
            best=dict(sum_nu=val,raw_lp=-opt.fun,unscaled_max_gram_eigen=mw,scale=factor,iteration=it,
                      maximum_relative_null_residual=float(max(residual)),relative_null_residuals=residual.tolist(),
                      atoms=[dict(J=atoms[t][0],m2=atoms[t][1],nu=float(nu[t]),rho_over_pi=float(nu[t]*atoms[t][1]/2)) for t in pos])
        history.append([it,-opt.fun,mw,val])
        if it%12==0:print("direct primal",it,-opt.fun,mw,best["sum_nu"],best["maximum_relative_null_residual"],flush=True)
        if not new or (-opt.fun-best["sum_nu"]<2e-5):break
        cuts.extend(new)
    out=dict(best=best,history=history,spin_grid=js,mass_grid=m.tolist(),null_degree=degree,scalar_rank=len(E),number_scalar_constraints=len(eq),singular_values=sv.tolist(),
             scope="Direct finite-grid primal; both full Gram moment matrices constrained. Upper in this bracket bounds the finite grid problem only. Default stored weights are numerical; residuals and PSD scale are reported.")
    store("direct_gravity_primal" if degree==6 else "direct_gravity_primal_degree8",out)


def plot_and_summarize():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    from matplotlib.ticker import MaxNLocator
    d=json.loads(OUT.read_text());mp.mp.dps=75
    ratio=d["ratio"];r=max((v["exact"] for v in ratio["runs"] if v["exact"]),key=lambda v:F(v["g3_over_g0"]))
    walls={q["mode"]:q for q in d["restricted_certificates"]}
    cap=F(d["fine_ratio_certificate"]["upper"])
    gg=d["guarded_gravity"];sweep=d["guarded_interstitial"]
    extra_scale=max(1,1/sweep["minimum"][0]) if sweep["minimum"][0]>0 else None
    if extra_scale is None:raise ValueError("Published candidate needs repair on the extended audit")
    final_scale=F(math.ceil(extra_scale*1e9),10**9)
    cost=F(gg["cost_exact"])*final_scale
    amp=d["best_amplitudes"];g=amp["g0_any_noninteger"];rg=amp["g3_over_g0_any_noninteger"]
    assert F(walls["integer"]["upper"])<F(r["g3_over_g0"])<cap
    assert mp.mpf(g["eft"]["g0"])<mpq(cost)
    vs0=2*mp.zeta(3)
    vs_ratio=mp.zeta(3)
    p2=json.loads((ROOT/"results/phase2_lean_certs_astra.json").read_text())
    continuum=next(t for t in p2["gravity"] if t["dimension"]==10 and t["direction"]==[1,0,0])
    native=d["phase2_tip"];rawsorted=sorted(native["atoms"],key=lambda x:-x["nu"])
    report=dict(normalization="D=10, M=8*pi*G=1. nu=2*rho/(pi*m²) at an atomic delta in dm². Ratio runs have sum(nu)=1.",
                ratio=dict(free_primal=r["g3_over_g0"],free_dual=str(cap),duality_gap=str(cap-F(r["g3_over_g0"])),
                           integer_upper=walls["integer"]["upper"],excluded_spin2_window=[2.04,2.16],
                           excluded_spin4_window=[3.4,4.0],physical_scope="Necessary support conditions for any spectrum above the corresponding restricted upper; existence of an amplitude saturating the unrestricted ratio remains open."),
                gravity=dict(guarded_dual_cost=str(cost),outward_numerical_estimate=math.ceil(float(cost)*1e6)/1e6,
                             all_factors_final_scale=str(final_scale),original_continuum_upper=continuum["upper"],
                             finite_mass_audit_minimum=sweep["minimum"],numerical_phase2_tip_major_atoms=rawsorted[:14],
                             all_mass_proven_even_spins=[a["J"] for a in d["continuous_mass_proof"]["spins"] if a["passed"]],
                             direct_primal_degree6=d["direct_gravity_primal"]["best"]["sum_nu"],
                             direct_primal_degree8=d["direct_gravity_primal_degree8"]["best"]["sum_nu"],
                             scope="The positive Hankel limit for every finite b and the pole cost have exact proofs. The remaining continuum of finite masses and spins has numerical coverage and exact selected atom enclosures. Physical saturation is open."),
                amplitudes=dict(best_noninteger_g0=g["eft"]["g0"],best_noninteger_ratio=rg["eft"]["g3_over_g0"],
                    best_g0_noninteger_gravity_fraction=g["noninteger_gravity_fraction"],ratio_noninteger_gravity_fraction=rg["noninteger_gravity_fraction"],
                    positive_mixture_control="For positive gravity fractions lambda_i summing to one and scale m_i²>=1, g0 is the weighted mean of parent g0_i/(m_i²)^3. g3/g0 is the mean of parent ratios/(m_i²)^3 weighted by the rescaled g0 contributions. Positive rescaling alone cannot exceed the largest positive parent value; signed satellites are a distinct deformation.",
                    scope="Each retained candidate is exactly crossing symmetric, meromorphic and Regge-soft; all even-spin pole residues through the stated mass cutoff are nonnegative by rational replay. No infinite-level positivity proof."),
                virasoro_shapiro=dict(g0=mp.nstr(vs0,60),g3_over_g0=mp.nstr(vs_ratio,60)))
    report["gravity"]["joint_tail_sectors"]=[{k:s[k] for k in ("z_lower_power","w_min")} for s in d["joint_tail_proof"]["sectors"]]
    if "bounded_impact_proof" in d:
        report["gravity"]["bounded_impact_sectors"]=[{k:s[k] for k in ("w_max","J_min")} for s in d["bounded_impact_proof"]["records"]]
    report["gravity"]["certified_degree6_finite_relaxation_primal"]=d["polished_gravity_primal_6"]["certified_finite_primal_objective"]
    report["gravity"]["remaining_domain"]="Even spins above 256 at finite masses outside the proved joint-tail and bounded-impact sectors."
    report["amplitudes"]["simultaneous_noninteger"]=dict(eft=d["simultaneous_amplitude"]["eft"],gravity_fraction=d["simultaneous_amplitude"]["noninteger_gravity_fraction"])
    report["comparison"]="Integer controls use the optimizers at their stated basis cutoff. The best two-scale ratio has a second-tower gravity weight of 1e-7; the absolute g0 winner uses a substantially larger second-tower weight."
    store("summary",report)
    fig,ax=plt.subplots(2,2,figsize=(12.5,8.6),layout="constrained")
    blue="#146a87";orange="#c66530";purple="#715083";grey="#858a8f"
    def touch(a):
        a.spines[["top","right"]].set_visible(False);a.grid(lw=.45,alpha=.3);a.set_axisbelow(True)
    def lowplot(a,atoms,color,title):
        touch(a)
        grid=np.linspace(1,11.5);a.plot(grid,2*(grid-1),color=grey,ls="--",lw=1.1,label="VS leading spin")
        for n in range(1,13):
            a.plot([n],[2*(n-1)],".",color=grey,ms=4)
        xs=[];ys=[];ss=[]
        for atom in atoms:
            m=float(F(str(atom["m2"])));j=atom["J"];wt=float(F(str(atom["nu"])))
            if m>12 or j>15 or wt<1e-5:continue
            xs.append(m);ys.append(j);ss.append(12+83*np.sqrt(wt))
        a.scatter(xs,ys,s=ss,facecolor=color,edgecolor="white",lw=.6,alpha=.85,zorder=3)
        a.set(title=title,xlabel=r"Squared mass $m^2$",ylabel=r"Even spin $J$",xlim=(.6,11.7),ylim=(-.65,15))
        a.yaxis.set_major_locator(MaxNLocator(integer=True,nbins=8))
        a.legend(loc="upper left",frameon=False,fontsize=8)
    lowplot(ax[0,0],d["direct_gravity_primal"]["best"]["atoms"],blue,"Gravity spectra on two finite SDP meshes")
    old=[t for t in native["atoms"] if t["nu"]>.001 and t["m2"]<12 and t["J"]<=15]
    ax[0,0].scatter([t["m2"] for t in old],[t["J"] for t in old],facecolors="none",edgecolors=purple,
                    marker="D",s=[20+48*math.sqrt(t["nu"]) for t in old],zorder=4)
    ax[0,0].legend(handles=[Line2D([],[],color=grey,ls="--",label="VS leading spin"),
          Line2D([],[],color=blue,marker="o",ls="",label="Direct degree-six primal"),
          Line2D([],[],color=purple,marker="D",markerfacecolor="none",ls="",label="Phase 2 multipliers")],
          frameon=False,fontsize=8,loc="upper left")
    lowplot(ax[0,1],r["atoms"],orange,"Positive spectrum of the degree-eight ratio problem")
    ax[0,1].set_xlim(.82,4.45);ax[0,1].set_ylim(-.45,8.9)
    ax[0,1].plot([2.04,2.16],[2,2],lw=8,alpha=.38,color=purple,zorder=2)
    ax[0,1].plot([3.4,4],[4,4],lw=8,alpha=.38,color=purple,zorder=2)
    ax[0,1].legend(handles=[Line2D([],[],ls="--",color=grey,label="VS leading spin"),
                            Line2D([],[],lw=5,alpha=.5,color=purple,label="Required near-tip support windows")],
                    frameon=False,fontsize=8,loc="upper left")
    a=ax[1,0];touch(a)
    xx=np.geomspace(2,560,110);a.plot(xx,1+xx/2,ls="--",color=grey,lw=1.1,label="VS leading trajectory")
    for lim,mk,col in [(64,"s",purple),(128,"^","#138064"),(512,"o",orange)]:
        rr=next(q["exact"] for q in ratio["runs"] if q["jmax"]==lim and not q["integer_grid"])
        aa=[t for t in rr["atoms"] if t["J"]>0 and float(F(t["nu"]))>1e-4]
        a.scatter([t["J"] for t in aa],[float(F(t["m2"])) for t in aa],marker=mk,s=29,facecolors="none",edgecolors=col,label=fr"$J_{{max}}={lim}$")
    a.set(xscale="log",yscale="log",xlabel="Spin",ylabel=r"Squared mass $m^2$",title="High-spin support moves with the cutoff")
    a.legend(frameon=False,fontsize=8,ncol=2)
    a=ax[1,1];touch(a)
    labels=["Virasoro–Shapiro","Prior integer candidate","Best integer control (m² ≤ 144)","Two-scale candidate (m² ≤ 144)","All-impact PSD estimate","Continuum certificate"]
    val=[float(vs0),2.6709682331566706,float(amp["g0_integer"]["eft"]["g0"]),float(g["eft"]["g0"]),float(cost),float(F(continuum["upper"]))]
    for i,(v,c) in enumerate(zip(val,[grey,purple,purple,purple,blue,blue])):
        a.plot([2.32,v],[i,i],lw=2.5,color=c,alpha=.4)
        a.scatter(v,i,marker="o" if i<4 else "|",s=50 if i<4 else 135,c=c)
        a.annotate(f"{v:.5f}",(v,i),xytext=(6,0),textcoords="offset points",va="center",fontsize=8)
    a.set(yticks=range(len(val)),yticklabels=labels,xlim=(2.31,3.83),ylim=(-.45,len(val)-.45),xlabel=r"$g_0$",title="D=10 gravity gap")
    a.tick_params(axis="y",length=0);a.invert_yaxis()
    fig.suptitle("What the D=10 bootstrap tip fixes about the spectrum",fontsize=16,fontweight="bold")
    fig.savefig(PLOT,dpi=200,bbox_inches="tight");plt.close(fig)


def verify_all():
    from phase2_coupled_bootstrap import models
    d=json.loads(OUT.read_text());mp.mp.dps=80
    for q in d["ratio"]["runs"]:
        if not q["exact"]:continue
        p=q["exact"];base,_=circular_terms(10,8);mom=[F(0)]*len(base)
        for a in p["atoms"]:
            j=a["J"];m=F(a["m2"]);nu=F(a["nu"]);C=j*(j+7)
            assert not j%2 and m>=1 and nu>0 and F(a["rho_over_pi"])==m*nu/2
            for i,(n,cs) in enumerate(base):
                mom[i]+=nu*sum(F(c)*C**k for k,c in enumerate(cs))/m**n
        assert mom[0]==1 and mom[2]==F(p["g3_over_g0"]) and not any(mom[4:])
    for q in [*d["restricted_certificates"],d["fine_ratio_certificate"]]:
        rows,names=restricted_ratio_rows(q["mode"],q["tail"],q["div"])
        v=[F(q["upper"]),*[F(q["nulls"][n]) for n in names]]
        assert all(sum(a*b for a,b in zip((row[0],*row[4:]),v))>=row[2] for row in rows)
    for q in [*d["best_amplitudes"].values(),d["simultaneous_amplitude"]]:
        check=audit_amplitude(q,144)
        assert check==q["audit"] and check["first_negative"] is None
        c=[(F(t["scale"]),t["a"],t["b"],F(t["c"])) for t in q["coefficients"]]
        e=[sum(mpq(v)*features(a,b)[i]/mpq(s)**k for s,a,b,v in c) for i,k in enumerate([3,5,6])]
        e.append(e[2]/e[0]);assert all(abs(x-mp.mpf(q["eft"][k]))<mp.mpf("1e-55") for k,x in zip(("g0","g2","g3","g3_over_g0"),e))
    final=d["guarded_gravity"];src=d["shell_only"][final["trial"]]
    exact=F(final["base_scale"])*exact_shell_cost(src)+sum(F(x["weight"]) for x in final["latitude"])
    assert exact==F(final["cost_exact"]) and exact<3
    model_list=[m["wilson_50d"] for m in models(10)]+[q["eft"] for q in (*d["best_amplitudes"].values(), d["simultaneous_amplitude"])]
    for m in model_list:
        assert mp.mpf(m["g0"])<mpq(exact) and mp.mpf(m["g3"])/mp.mpf(m["g0"])<mpq(F(d["fine_ratio_certificate"]["upper"]))
    assert d["guarded_interstitial"]["minimum"][0]>1
    proof=d["continuous_mass_proof"];indices=[r["J"] for r in proof["spins"]]
    assert indices==list(range(0,257,2))
    moments=shell_moments(src,max(indices)+1)
    weights=legendre_weight(src["B0"],2),legendre_weight(src["B2"],4)
    for row in proof["spins"]:
        poly=low_spin_poly(src,final,row["J"],moments,weights,proof["inverse_kernel_truncation"])
        reproduced=bernstein_positive(poly)
        assert reproduced["passed"] and reproduced=={k:v for k,v in row.items() if k!="J"}
    assert all(min(map(F,r["shifted_coefficients"]))>=0 for r in d["joint_tail_proof"]["sectors"])
    assert certify_joint_tail(write=False)==d["joint_tail_proof"]
    assert certify_bounded_impact(write=False)==d["bounded_impact_proof"]
    assert len(d["bounded_impact_proof"]["records"])==8
    assert polish_primal(6, write=False)==d["polished_gravity_primal_6"]
    print("All-mass positivity replay passed for 129 even spins through J=256.")
    print("Replayed rational mass/spin spectra and all six ratio certificates; exact amplitude audits and all model margins pass.",flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    stages={"ratios":run_ratios,"restricted":run_restricted,"fine-ratio":run_fine_ratio,"gravity":run_gravity,
            "gravity-audit":run_audits,"prior-tip":phase2_tip,"rays":run_ray_search,"stable":run_stable_lp,"shells":run_shell_only,
            "validate-shells":validate_shells,"buffer":lambda:buffer_shells(True),"exact-atoms":exact_checks,
            "interstitial":interstitial,"guard":guard_gravity,"primal":primal_exchange,"primal-8":lambda:primal_exchange(8),"primal-checks":primal_gravity_checks,"polish-6":lambda:polish_primal(6),
            "hunt":run_hunt,"extended":run_extended_hunt,"balanced":run_balanced_hunt,"amplitudes":run_final_amplitudes,"simultaneous":simultaneous_amplitude,
            "mass-proof":lambda:certify_mass_intervals(256),"joint-tail":certify_joint_tail,"bounded-impact":certify_bounded_impact,"plot":plot_and_summarize,"verify":verify_all}
    ap.add_argument("--stage",choices=["all",*stages],default="verify")
    stage=ap.parse_args().stage
    for f in stages.values() if stage=="all" else [stages[stage]]:f()




def lat_polynomial(j,a,l):
    """Polynomial in z of the unit-cost latitude contribution times z²."""
    x=sp.Symbol("z");b=sp.Poly(1-sp.Rational(a*a)*x,x,domain=sp.QQ)
    zero=sp.Poly(0,x,domain=sp.QQ);one=sp.Poly(1,x,domain=sp.QQ)
    def sq(J):
        if J<l:return zero
        n=J-l;d=10+2*l
        old,h=one,one
        if n>=1:
            for k in range(1,n):
                old,h=h,((2*k+d-3)*(b*h if k%2 else h)-k*old).mul_ground(sp.Rational(1,k+d-3))
        c=math.prod(F((J-i)*(J+7+i),2*(4+i)*(8+2*i)) for i in range(l))
        return (b if n%2 else one)*h*h*sp.Poly((sp.Rational(a*a)*x)**l,x)*sp.Rational(c)
    p=(3*sq(j)+sp.Rational(j+7,2*j+7)*sq(j+1)+sp.Rational(j,2*j+7)*sq(j-1))
    p*=sp.Rational(a*a*math.comb(l+5,l)*F(5,48))
    return list(reversed(list(map(F,p.all_coeffs()))))


def low_spin_poly(q,r,j,mom,weights,N):
    """Uniform rational lower on z² times (spectral action minus its target)."""
    p=angular_coeffs(j);C=j*(j+7);v=F(C,4);w0,w2=weights
    co=[F(0)]*(max(j+6,N+5,12));ws=[[sum(c/F(i+2*k+1) for i,c in enumerate(w)) for k in range(max(N,j)+2)] for w in weights]
    h1=h2=F(0)
    for k,ak in enumerate(p):
        co[k]+=ak*mom[k];co[k+1]-=ak*mom[k+1]/2
        h1+=ak-(k==0);h2+=h1+(v if k==0 else 0)
        if k<j:co[k+2]+=h1*ws[0][k];co[k+3]-=h1*ws[0][k+1]/2
        if k<j-1:co[k+4]+=h2*ws[1][k];co[k+5]-=h2*ws[1][k+1]/2
    co[2]+=ws[0][0]/2;co[4]-=v*ws[1][0]/2
    # 1/(1+y) = 1/2 sum_{h=0}^N ((1-y)/2)^h plus a remainder
    # in [0,2^(-N-1)] for every y in [0,1].
    for k in range(N+1):
        c=(-1)**k*sum(F(math.comb(h,k),2**(h+1)) for h in range(k,N+1))
        co[k+2]-=c*ws[0][k]/2
        co[k+4]-=c*v*ws[1][k]/2
    wt0=sum(abs(F(str(b))) for b in q["B0"])/3
    wt2=sum(abs(F(str(b))) for b in q["B2"])/5
    co[2]-=wt0/2**(N+2);co[4]-=v*wt2/2**(N+2)
    nulls,names=circular_terms(10,8)
    for lam,(n,cs) in zip(q["nulls"],nulls[4:]):
        co[n+2]+=F(str(lam))*sum(F(a)*C**i for i,a in enumerate(cs))
    co=[F(r["base_scale"])*a for a in co]
    n,cs=nulls[4+names.index("s^0t^8-s^8t^0")]
    co[n+2]+=F(r["additional_X8"])*sum(F(a)*C**i for i,a in enumerate(cs))
    for t in r["latitude"]:
        pp=lat_polynomial(j,F(t["a"]),t["ell"]);c=F(t["weight"])
        for i,a in enumerate(pp):co[i]+=a*c
    co[2]-=1
    while co and not co[-1]:co.pop()
    return co


def bernstein_positive(co):
    """Exact dyadic de Casteljau certificate on the whole unit interval."""
    deg=len(co)-1
    coeff=[sum(c*F(math.comb(i,k),math.comb(deg,k)) for k,c in enumerate(co[:i+1])) for i in range(deg+1)]
    # One common denominator suffices. Subdivision then needs only integer
    # additions and powers of two; no tolerance enters the sign test.
    den=math.lcm(*(x.denominator for x in coeff));v=[int(x*den) for x in coeff]
    work=[(v,0,0)];leaves=[];worst=None
    while work:
        vals,h,slot=work.pop()
        if min(vals)>=0:
            value=F(min(vals),den*2**(deg*h))
            if worst is None or value<worst:worst=value
            leaves.append([h,slot]);continue
        if vals[0]<0 or vals[-1]<0 or h>=30:return dict(passed=False,depth=h,slot=slot)
        L=[];R=[];u=vals
        for k in range(deg+1):
            L.append(u[0]<<(deg-k));R.append(u[-1]<<(deg-k))
            u=[a+b for a,b in zip(u,u[1:])]
        work.extend([(L,h+1,2*slot),(R[::-1],h+1,2*slot+1)])
    return dict(passed=True,leaves=leaves,degree=deg,exact_min_bernstein=str(worst))


def certify_mass_intervals(limit=100):
    o=json.loads(OUT.read_text());r=o["guarded_gravity"];q=o["shell_only"][r["trial"]]
    mom=shell_moments(q,limit+1);weights=legendre_weight(q["B0"],2),legendre_weight(q["B2"],4)
    record=dict(inverse_kernel_truncation=54,
                method="For each even J, integrate exact rational shell and improved-arc polynomials. Expand 1/(1+y) with a rigorously bounded remainder on [0,1]. Certify the resulting lower polynomial for z²(kernel−1) by dyadic Bernstein subdivision over all z=1/m² in [0,1].",spins=[])
    for j in range(0,limit+1,2):
        poly=low_spin_poly(q,r,j,mom,weights,54)
        result=bernstein_positive(poly)
        record["spins"].append(dict(J=j,**result))
        if not result["passed"] or j%10==0:print("mass interval",j,result["passed"],len(result.get("leaves",[])),flush=True)
        if not result["passed"]:break
        if j%10==0 or j==limit:store("continuous_mass_proof",record)
    store("continuous_mass_proof",record)




def certify_joint_tail(write=True):
    """Rational dominance in a joint unbounded high-spin / high-impact region."""
    o=json.loads(OUT.read_text());r=o["guarded_gravity"];q=o["shell_only"][r["trial"]];c=F(r["base_scale"])
    radii=shell_positions(q);vectors=[[F(str(a)) for a in row] for row in q["factors"]]
    S=sum(abs(sum(v[i]*v[j] for v in vectors))*ri*rj for i,ri in enumerate(radii) for j,rj in enumerate(radii))
    b0=sum(abs(F(str(x))) for x in q["B0"]);b2=sum(abs(F(str(x))) for x in q["B2"])
    co=[F(0)]*9
    nulls,labels=circular_terms(10,8)
    for label,t,(n,cs) in zip(labels,q["nulls"],nulls[4:]):
        lam=c*F(str(t))+(F(r["additional_X8"]) if label=="s^0t^8-s^8t^0" else 0)
        for k,h in enumerate(cs):
            v=lam*F(h)
            if n==k or v<0:co[k]+=v
    # |F'_J(x)| <= 1/4 + C/8 for F=(3+x)P_J/4. Embed transverse shells
    # at heights sqrt(1-4zr²); their geodesic inner product differs by
    # (height_r-height_s)^2/2 <= z²/2. The embedded zonal integral is PSD.
    # If z >= w^-5, C=w/z <= w^6. Intrinsic buffers can be dropped.
    co[0]-=1+c*(S/8+F(5,2)*b0+6*b2)
    co[1]-=c*b2/2
    co[6]-=c*S/16
    def shift(h):
        return [sum(v*math.comb(k,i)*h**(k-i) for k,v in enumerate(co) if k>=i) for i in range(9)]
    h=1
    while min(shift(h))<0:h*=2
    lo=h//2;hi=h
    while hi-lo>1:
        mid=(hi+lo)//2
        if min(shift(mid))>=0:hi=mid
        else:lo=mid
    coeff=shift(hi);assert min(coeff)>=0
    sectors=[]
    for power in (0,1,2,3,4,5):
        co[6]+=c*S/16;co[power+1]-=c*S/16
        lower=0;upper=1
        while min(shift(upper))<0:upper*=2
        while upper-lower>1:
            mid=(lower+upper)//2
            if min(shift(mid))>=0:upper=mid
            else:lower=mid
        sectors.append(dict(z_lower_power=-power,w_min=upper,shifted_coefficients=list(map(str,shift(upper)))))
        co[power+1]+=c*S/16;co[6]-=c*S/16
    result=dict(w_min=hi,z_lower_power=-5,sectors=sectors,absolute_shell_mass=str(S),lower_power_coefficients=list(map(str,co)),
          shifted_coefficients=list(map(str,coeff)),variables="C=J(J+7), z=1/m², w=Cz",
          proof="Represent shell points by unit vectors (2 sqrt(z) r u, sqrt(1-4zr²)). Their inner product differs from the bootstrap argument by at most z²/2. The spherical sum of F_J(x)=(3+x)P_J(x)/4 is nonnegative by the addition theorem and the three-term recurrence. The Lipschitz bound 1/4+C/8 then bounds the signed shell contribution below by -S(1/8+C/16). The improved arc integrals are bounded in absolute value by (5/2)sum|B0| and (6+w/2)sum|B2| using |P_J|<=1 and their endpoint zeros. Substitute C<=w^6; exact nonnegative shifted polynomial coefficients prove kernel>=1 for every allowed mass and spin in this region.")
    if write:
        store("joint_tail_proof",result)
    print("unbounded joint tail proved for w >=",hi,"and z >= w^-5",flush=True)
    return result




def certify_bounded_impact(write=True):
    """Uniform finite-mass lower near the high-spin fixed-impact limit."""
    o=json.loads(OUT.read_text());r=o["guarded_gravity"];q=o["shell_only"][r["trial"]];scale=F(r["base_scale"])
    S=F(o["joint_tail_proof"]["absolute_shell_mass"]);mom=shell_moments(q,132)
    b0,b2=[sum(abs(F(str(x))) for x in q[k]) for k in ("B0","B2")]
    terms,names=circular_terms(10,8);records=[]
    for R,N in [(2,24),(8,28),(16,32),(32,44),(64,56),(128,72),(256,94),(512,123)]:
        J=258
        while J<=2**52:
            C=J*(J+7);co=[F(0)]*(N+3);a=F(1);dj=0
            for k in range(N+1):
                # For k<=N<J, 1-prod(1-C_h/C) <= sum_h C_h/C. z<=w/C_min.
                co[k]+=scale*a*((-1)**k*mom[k]-abs(mom[k])*F(dj,C))
                co[k+1]-=scale*a*abs(mom[k+1])/F(2*C)
                a/=((k+1)*(k+4));dj+=k*(k+7)
            # Uniform absolute bound on the remaining Gegenbauer series.
            tail=scale*S*(1+F(R,2*C))*a/(1-F(R,(N+2)*(N+5)))
            co[N+1]-=tail
            co[2]-=(1+scale*(F(5,2)*b0+6*b2))/C**2;co[3]-=scale*b2/(2*C*C)
            for name,(n,cs),v in zip(names,terms[4:],q["nulls"]):
                lam=scale*F(str(v))+(F(r["additional_X8"]) if name=="s^0t^8-s^8t^0" else 0)
                for i,h in enumerate(cs):
                    val=lam*F(h)
                    if val<0:co[n+2]+=val/F(C**(n+2-i))
            poly=[v*R**i for i,v in enumerate(co)]
            proof=bernstein_positive(poly)
            if proof["passed"]:
                records.append(dict(w_max=R,J_min=J,truncation=N,leaves=proof["leaves"],minimum_control=str(proof["exact_min_bernstein"])))
                print("bounded impact",R,J,len(proof["leaves"]),flush=True);break
            J*=2
    result=dict(records=records,variables="w=J(J+7)/m²",
           proof="Expand the normalized Gegenbauer polynomial in w with its finite-spin product. Bound the difference between that product and one by the sum of its deficits, and the uniform tail by a geometric series. Signed shell moments through the displayed truncation are exact. Apply exact dyadic Bernstein checks on 0<=w<=w_max.")
    if write:
        store("bounded_impact_proof",result)
    return result




def simultaneous_amplitude():
    from collections import defaultdict
    mp.mp.dps=80;o=json.loads(OUT.read_text());b=o["best_amplitudes"]
    g=next(q for q in o["extended_hunt"] if q.get("K")==7 and q["scales"]==["1","5/4"] and q["objective"]=="g0")
    other=[r for r in g["coefficients"] if r["scale"]!="1"]
    assert len(other)==1 and other[0]["a"]==0
    norm=1-F(other[0]["c"]);coeff=defaultdict(F)
    for part,terms,adjust in [(F(28,100),b["g0_any_noninteger"]["coefficients"],F(1)),
                              (F(50,100),[r for r in g["coefficients"] if r["scale"]=="1"],norm),
                              (F(22,100),b["g3_over_g0_integer"]["coefficients"],F(1))]:
        for t in terms:
            coeff[t["scale"],t["a"],t["b"]]+=part*F(t["c"])/adjust
    q=dict(scales=["1","3/2"],objective="Simultaneously exceed 2.6710 in g0 and 1.2179 in g3/g0",
           coefficients=[dict(scale=s,a=a,b=b,c=str(c)) for (s,a,b),c in sorted(coeff.items()) if c])
    q=repair_amplitude(q,144)
    assert mp.mpf(q["eft"]["g0"])>mp.mpf("2.6710") and mp.mpf(q["eft"]["g3_over_g0"])>mp.mpf("1.2179")
    assert F(q["noninteger_gravity_fraction"])>F(1,1000)
    print("simultaneous",q["eft"]["g0"],q["eft"]["g3_over_g0"],float(F(q["noninteger_gravity_fraction"])),flush=True)
    store("simultaneous_amplitude",q)




@lru_cache(None)
def basis_weights(bcount,vanish):
    return [legendre_weight([0]*i+[1],vanish) for i in range(bcount)]


def round_nearest(x,den):
    return F(round(x*den),den)


def finite_arc_rows(j,m):
    """Exact forward atoms, with absolute 1e-64 enclosures for improved arcs."""
    z=1/m;v=F(j*(j+7),4);p=angular_coeffs(j)
    h=g=F(0);q1=[];q2=[]
    for k,b in enumerate(p):
        h+=b-(k==0);g+=h+(v if k==0 else 0)
        if k<j:q1.append(h*z**k)
        if k<j-1:q2.append(g*z**k)
    den=10**68
    w0=basis_weights(7,2);w2=basis_weights(5,4)
    d=max(map(len,w0+w2))
    # Compute the integrated polynomial in monomials p^i once per i;
    # exact cancellation precedes rounding, including at the unit gap.
    mono=[]
    for Q in (q1,q2):
        mono.append([sum(a*(F(1,2*k+i+1)-z/F(2*(2*k+i+3))) for k,a in enumerate(Q)) for i in range(d)])
    N=max(30,int(85/-math.log10(float(z/(1+z))))+3)
    iv,ie=inverse_moments(z,d-1,N)
    out=[]
    for fam,tab in enumerate((w0,w2)):
        for w in tab:
            if fam==0:
                val=sum(a*(mono[0][i]+(F(1,i+1)-iv[i])/2) for i,a in enumerate(w))
            else:val=z*z*sum(a*(mono[1][i]-v*(F(1,i+1)+iv[i])/2) for i,a in enumerate(w))
            err=sum(abs(a)*ie[i] for i,a in enumerate(w))*(F(1,2) if fam==0 else v*z*z/2)
            assert err<F(1,10**66)
            out.append(round_nearest(val,den))
    return out


def polish_primal(degree, write=True):
    """Recover exact forward weights and prove nearby, positive real arc weights."""
    from scipy.linalg import qr
    o=json.loads(OUT.read_text());key="direct_gravity_primal"+("_degree8" if degree==8 else "")
    old=o[key]["best"]["atoms"];tags=[(a["J"],F(str(a["m2"]))) for a in old];w=[F(str(a["nu"])) for a in old]
    nulls,names=circular_terms(10,degree);cols=[]
    for j,m in tags:
        C=j*(j+7)
        cols.append([F(1),*finite_arc_rows(j,m),*[sum(F(c)*C**i for i,c in enumerate(cs))/m**n for n,cs in nulls[4:]]])
    A=sp.Matrix(cols).T;k=A.rows
    arr=np.array(A,float)*np.array(w,float)[None,:]
    arr/=np.maximum(np.max(abs(arr),axis=1),1e-90)[:,None]
    pivot=qr(arr,mode="economic",pivoting=True)[2][:k].tolist()
    P=A[:,pivot];inv=P.inv(method="DM")
    rhs=sp.Matrix([sum(w)]+[0]*(k-1))
    delta=inv*(rhs-A*sp.Matrix(w))
    trial=w.copy()
    for i,x in zip(pivot,delta):trial[i]+=F(x)
    if min(trial)>0:w=trial
    else:
        from scipy.linalg import svd
        from scipy.optimize import OptimizeWarning
        import warnings
        warnings.filterwarnings("ignore",category=OptimizeWarning)
        s=CoupledSDP(10,256,5,degree,build_mesh=False)
        extra=[]
        for j in [*range(0,28,2),32,40,48,64,80,100,160,220]:
            for m in sorted({F(n) for n in range(1,26)}|{F(n,8) for n in range(8,34)}|
                            {F(j*(j+7),u) for u in (4,8,16,24,36,55,80,120) if j*(j+7)>=u}):
                if (j,m) not in tags:extra.append((j,m))
        ext=[]
        for j in sorted({j for j,m in extra}):
            ms=np.array([float(m) for jj,m in extra if jj==j])
            mass=s.columns(ms,[j]);ext.extend(np.column_stack([np.ones(len(ms)),mass[:,len(s.cost):-3]/mass[:,-3,None]]))
        aux=np.column_stack([np.array(A,float),-np.array(A,float),np.array(ext).T])
        scales=np.max(abs(np.array(A,float)*np.array(w,float)),axis=1)
        aux/=scales[:,None];cs=np.maximum(1,np.max(abs(aux),axis=0));aux/=cs
        U,S,V=svd(aux,full_matrices=False)
        small=rhs-A*sp.Matrix(w)
        smallf=np.array(list(small),float)/scales
        bvec=(U.T@smallf)/S;mag=np.max(abs(bvec))
        fit=linprog(np.ones(aux.shape[1]),A_eq=V,b_eq=bvec/mag,bounds=(0,None),method="highs",
            options={"small_matrix_value":1e-12,"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
        assert fit.success
        active=np.flatnonzero(fit.x>0)
        assert len(active)==k
        signs=[];pivot=[];newcols=[];orig=len(w)
        for ix in active:
            if ix<2*orig:
                ix=int(ix);idx=ix%orig;sign=1 if ix<orig else -1
            else:
                j,m=extra[ix-2*orig];idx=len(w);sign=1
                tags.append((j,m));w.append(F(0))
                C=j*(j+7)
                newcols.append([F(1),*finite_arc_rows(j,m),*[sum(F(c)*C**i for i,c in enumerate(cs))/m**n for n,cs in nulls[4:]]])
            pivot.append(idx);signs.append(sign)
        if newcols:A=A.row_join(sp.Matrix(newcols).T)
        P=A[:,pivot];inv=P.inv(method="DM")
        corrected=inv*(rhs-A*sp.Matrix(w))
        for i,x in zip(pivot,corrected):w[i]+=F(x)
        print("spectral polishing",degree,len(newcols),min(map(float,w)),flush=True)
        if min(w)<=0:return
    assert A*sp.Matrix(w)==rhs
    invnorm=max(sum(abs(F(inv[i,j])) for j in range(k)) for i in range(k));ae=F(1,10**64)
    eta=k*invnorm*ae; assert eta<1
    we=invnorm*ae*sum(w)/(1-eta)
    assert min(w)>we
    # Round the exactly corrected centers for export. The feasibility
    # proof and normalization use their unrounded values.
    # Export a compact interval instead of enormous entries of the inverse.
    denom=10**55
    entries=[dict(J=j,m2=str(m),nu=str(round_nearest(a,denom)),rho_over_pi=str(round_nearest(a*m/2,denom))) for (j,m),a in zip(tags,w)]
    weight_err=we+F(1,denom)
    out=dict(degree=degree,atoms=entries,sum_nu=str(F(rhs[0])),arc_count=12,forward_null_count=len(names),pivots=pivot,
             max_absolute_error_per_reported_nu=str(F(math.ceil(weight_err*10**70),10**70)),
             max_rho_over_pi_error=str(F(math.ceil((max(m for j,m in tags)*weight_err/2+F(1,denom))*10**70),10**70)),
             exact_arc_feasibility="The rational midpoint matrix encloses each true improved-arc entry to 1e-64. The inverse-norm Neumann bound gives a positive real solution for all 12 arcs, all forward equalities and the stated normalization. Only the specified pivot weights can change from the unrounded midpoint.",
             inverse_infinity_norm_ceiling=str(math.ceil(invnorm)),perturbation_norm_upper=float(eta))
    # Bound both finite-basis Gram moment matrices, including errors in
    # the recovered weights. The monomial radial basis spans the original
    # Jacobi basis, so its normalization does not affect feasibility.
    out.update(certify_primal_grams(tags,w,we))
    if write:
        store("polished_gravity_primal_"+str(degree),out)
    print("polished",degree,float(F(rhs[0])),float(we),out["gram_scale"],flush=True)
    return out


def certify_primal_grams(tags,wt,err):
    jmax=max(j for j,m in tags);den=10**65
    coef=[F(0)]*(jmax+2)
    # Round each atom's contribution with a common absolute error, before
    # summation, so very large angular polynomial coefficients remain safe.
    for (j,m),w in zip(tags,wt):
        z=1/m;pk=angular_coeffs(j)
        for k in range(j+2):
            pp=(pk[k] if k<=j else 0)-(pk[k-1]/2 if k else 0)
            coef[k]+=round_nearest(w*pp*z**(k-2),den)
    # Every normalized angular moment has magnitude <=1; the physical
    # kernel obeys |G/z²|<=m^4 (m here denotes a mass-squared atom).
    matrix_error=F(len(tags)*(jmax+2),den)+err*sum(m*m for j,m in tags)
    shell=shell_positions(dict(shell_count=16,radial_grid=64))
    out=[]
    for kind,dim in [("radial_monomials",7),("surface_shells",16)]:
        M=sp.zeros(dim);cost=sp.zeros(dim)
        if kind=="radial_monomials":
            # Average powers of chord distances on R^8; hypergeometric
            # coefficients of E[|r u - s v|^(2k)] are positive.
            # Precontract the k sum with radial powers using triangular
            # division C_h^(k), then integrate both radii exactly.
            powers=[[F(math.comb(k,h)*math.comb(k+3,h),math.comb(h+3,h))*coef[k]/4**k for h in range(k+1)] for k in range(len(coef))]
        for i in range(dim):
            for j in range(i,dim):
                if kind=="radial_monomials":
                    u=8+2*i;v=8+2*j
                    radpole=4*F(u*v,u+v-2)*sum(F(1,d)-F(1,2*(d+2))+F(1,10*(d+4)) for d in (u,v))
                    mval=sum(cc*F(u*v,(u+2*h)*(v+2*(k-h))) for k,arr in enumerate(powers) for h,cc in enumerate(arr))
                else:
                    r,s=shell[i],shell[j];t=r/s
                    # Use probability (unit mass) shell coordinates.
                    radpole=(1-t*t/2+t**4/10)/s**2
                    L=r*r+s*s;H=2*r*s;a=F(1);b=L;mval=coef[0]+coef[1]*b
                    for k in range(1,len(coef)-1):
                        a,b=b,((2*k+7)*L*b+k*(H**2-L**2)*a)/(k+7);mval+=coef[k+1]*b
                M[i,j]=M[j,i]=round_nearest(mval,den)
                cost[i,j]=cost[j,i]=radpole
        out.append((dim,cost,M))
    for factor in (F(1), F(9999999,10**7),F(99999,10**5),F(999,1000),F(99,100),F(95,100)):
        pivots=[]
        for dim,c,m in out:
            H=c-sp.Rational(factor)*m-sp.eye(dim)*sp.Rational(dim*(matrix_error+F(1,den)))
            ch=[]
            for i in range(dim):
                p=H[i,i]
                if p<=0:break
                ch.append(p)
                if i+1<dim:
                    col=H[i+1:,i];H[i+1:,i+1:]=H[i+1:,i+1:]-(col*col.T)/p
            if len(ch)!=dim:break
            pivots.append(str(F(math.floor(min(ch)*10**56),10**56)))
        if len(pivots)==2:
            return dict(gram_scale=str(factor),certified_finite_primal_objective=str(factor*sum(wt)),
                        gram_worst_entry_error_upper=str(F(math.ceil((matrix_error+F(1,den))*10**70),10**70)),
                        positive_ldl_pivot_lower_radial_and_shell=pivots,
                        gram_scope="After applying gram_scale to the enclosed weights, exact LDL and interval errors certify both moment matrices in the full 7 radial + 16 shell Gram relaxation. This is a feasible primal of that finite test space.")
    raise ArithmeticError("No positive Gram certificate recovered")


if __name__ == "__main__":
    main()
