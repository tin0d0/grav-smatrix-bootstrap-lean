"""Finite crossing at the degree-16 rotor and an intrinsic D=7 gravity certificate.

The spectral probability is dnu=2 drho/(m² g0). The fixed-t Cauchy kernel
reconstructs the regular part f-1/(stu). Its s-t difference annihilates a
crossing-symmetric amplitude. Numerical optima are labeled by their dictionary.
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
from scipy.linalg import qr
from scipy.special import eval_jacobi

from phase2_coupled_bootstrap import circular_terms
from phase4_deg16_tip import solve_highs_with_basis, solve_primal_exact
from phase4_mixed_sdp import f_block

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results/phase5_finite_t_rotor.json'
PLOT = ROOT / 'plots/phase5_finite_t_rotor.png'
CACHE = Path('/Users/tino/.config/voodoo/work/01M95ZXHH0GP5QVGK4A02JN9ZB')
PAIRS = [('-0.92','-0.01'),('-0.65','-0.24'),('-0.38','-0.14'),
         ('-0.82','-0.10'),('-0.50','-0.06'),('-0.25','-0.62'),
         ('-0.73','-0.21'),('-0.41','-0.47'),('-0.31','-0.03'),
         ('0.07','-0.67'),('0.13','-0.42'),('-0.81','0.04'),('0.25','-0.5')]
GRAVITY = ['0.015625','0.0625','0.1875','0.375','0.625','0.875']
SMEAR = ['0.25','0.60']
NLEVEL = 14

def m(v):
    a=F(str(v))
    return mp.mpf(a.numerator)/a.denominator

def digits(v,n=67):
    return mp.nstr(v,n)

def vs(s,t):
    u=-s-t
    return -mp.fprod(mp.gamma(-v)/mp.gamma(1+v) for v in (s,t,u))

def angular(d,j,z,t):
    if not j or not t:return mp.mpf(1)
    return mp.hyp2f1(-j,j+d-3,mp.mpf(d-2)/2,-z*t)

def kernel(s,t,z,pt):
    return pt*(1/(1-s*z)+1/(1+(s+t)*z))/2

def finite_cross(s,t,z,ps,pt):
    return kernel(s,t,z,pt)-kernel(t,s,z,ps)

def rotor_input(d,old):
    if d==10:return old['by_dimension']['10']['16']['free_mass']['primal']
    path=CACHE/f'rotor{d}.json'
    row=json.loads(path.read_text()) if path.exists() else solve_primal_exact(d,16,False)
    return row

def angular_interval(d,j,z,t):
    """Exact alternating Gegenbauer series for t<=0, including a rational tail."""
    assert t<=0 and -t*z<=1
    term=value=F(1);C=j*(j+d-3)
    for k in range(j):
        term*=F(C-k*(k+d-3),1)*t*z/((k+1)*(F(d-2,2)+k))
        value+=term
        ratio=(C-(k+1)*(k+d-2))*(-t)*z/((k+2)*(F(d,2)+k))
        if ratio<=1 and abs(term)<F(1,10**65):
            other=value-term*ratio
            return min(value,other),max(value,other)
    return value,value

def audit_atoms(d,record):
    atoms=record['spectrum']
    if any(a['kind']!='fin' for a in atoms):
        raise ValueError("Unresolved compactification atom in exported measure")
    s0=np.array([a['J'] for a in atoms]);w=np.array([a['nu'] for a in atoms])
    zz=np.array([float(a['z_30dps']) for a in atoms]);al=(d-4)/2
    P=[eval_jacobi(s0,al,al,1-2*k*zz/100)/eval_jacobi(s0,al,al,1) for k in range(100)]
    best=(0,None,None)
    for a in range(2,99):
        for b in range(1,min(a,100-a)):
            s,t=-a/100,-b/100
            diff=finite_cross(s,t,zz,P[a],P[b])
            cap=1+1/(1+s+t)
            score=abs(w@diff)/cap
            if score>best[0]:best=(score,F(-a,100),F(-b,100))
    _,s,t=best;u=-s-t
    B=1+1/(1-u);lo=hi=mass=err=F(0)
    # The source exports only 30 significant digits in z and nu. A uniform
    # absolute 1e-28 is conservative since both lie in [0,1]. Include the
    # original solver's recorded normalization error separately.
    tol=F(1,10**28)
    for a in atoms:
        j=a['J'];z=F(a['z_30dps']);nu=F(a['nu_30dps']);mass+=nu
        ps=angular_interval(d,j,z,s);pt=angular_interval(d,j,z,t)
        ks=(1/(1-s*z)+1/(1-u*z))/2
        kt=(1/(1-t*z)+1/(1-u*z))/2
        lo+=nu*(ks*pt[0]-kt*ps[1]);hi+=nu*(ks*pt[1]-kt*ps[0])
        C=j*(j+d-3)
        deriv=B*2*C*max(-s,-t)/(d-2)+2/(1-u)**2
        err+=tol*(B+(nu+tol)*deriv)
    missing=max(F(0),1-mass)+len(atoms)*tol+F(1,10**80)
    lo-=err;hi+=err
    delta=max(lo,-hi,F(0))-B*missing
    # Rational bounds are rounded outwards for compact serialization.
    def outward(v,up):
        k=10**55;return str(F((math.ceil if up else math.floor)(v*k),k))
    return dict(ratio=record['primal_exact_str'],s=str(s),t=str(t),n_exported=len(atoms),
        excess_lower=outward(delta,False),printed_residual_interval=[outward(lo,False),outward(hi,True)],
        omitted_mass_upper=outward(missing,True),omitted_action_upper=outward(B*missing,True),
        atom_kernel_absolute_bound=str(B),excluded_with_any_missing_positive_mass=delta>0,
        dominant_masses={j:a['m2'] for j,a in record['dominant_by_J'].items()},
        atoms=[{k:v for k,v in a.items() if k in ('J','z_30dps','nu_30dps')} for a in atoms])

def radial_certificate():
    # Average over the normalized D=7 shell: X=p² ~ Beta(2,2).
    z,x=sp.symbols('z x');y=z*x;c=z/2
    var=z*z/20
    # Jensen's gap gives an explicit lower bound. Subtract it from L so
    # the angular part can use a smaller constant. eps=0 is the two-line
    # baseline proof.
    examples=[]
    for improved in (False,True):
        delta=var/((1+z)*(1+c)**2) if improved else sp.S.Zero
        L=2+y/(1+c)-delta
        C=sp.Rational(209,135) if improved else sp.Rational(14,9)
        A=sp.factor((C*(2-y)-z*z*L).subs(x,1/(2*z)))
        B=sp.factor((C+z*z/(1+c))/2)
        assert sp.cancel(C*(2-y)-z*z*L-A-B*(1-2*y))==0
        num,den=sp.fraction(sp.factor(A/(1-z)))
        assert min(sp.Poly(num,z).all_coeffs())>=0 and min(sp.Poly(den,z).all_coeffs())>=0
        examples.append(dict(wG_multiplier=str(C),bound=str(3*C),c0=str(A),c1=str(B),
            scalar_gap_subtraction=str(delta),c0_over_one_minus_z=str(sp.factor(A/(1-z)))))
    return dict(dimension=7,valid_dimensions="integer D>=7 by positive spherical restriction",
        shell="w(p)=12 p³(1-p²) on 0<=p<=1; in the radius-squared mixture this is the single unit-radius shell.",
        normalized_moments={"int_w":"1","int_w_over_p2":"3","E_p2":"1/2","Var_p2":"1/20"},
        certificates=examples,method="Write K0=(2-y)/(1-y)*(P-1)+2+y/(1+y), y=z p². For L=2+y/(1+c)-delta, c=z/2, the first coefficient dominates L. The normalized scalar remainder E[L-2-y/(1+y)]=E[(y-c)^2/((1+y)(1+c)^2)]-delta is nonnegative. The angular profile is c0+c1*(1-2y); its two transforms are nonnegative by latitude addition and the positive Gegenbauer recurrence. Use the integrable limit at z=1. Multiply the normalized inequality by 1/z or 1/z² according to rho or nu conventions.",
        formal_status="Exact mathematical certificate under the fixed-t spectral sum rules. No new Lean theorem is asserted by this script.")

def rotor_gravity(d,W=320):
    # A two-transfer, finite-t separator for EVERY bounded-impact support.
    q=min(F(1,4),F(d-2,4*W));small=q/8
    low=(2-q)/2
    assert 3*low>2
    return dict(W=W,q=str(q),q_small=str(small),uniform_kernel_margin_times_inverse_mass=str(3*low-2),
        pole_action=str(3/q-1/small),
        proof="For w=J(J+D-3)/m²<=W, P_J(1-2q/m²)>=1-2qW/(D-2)>=1/2 by the exact Gegenbauer derivative formula and |P|<=1. The functional 3 B_-2(-q)-B_-2(-q/8) is strictly positive per atom but has negative graviton-pole action. Take q=min(1/4,(D-2)/(4W)) for ANY finite W>0.")

def smeared_forward(d,j,z,h):
    """Average C(0,-q) on 0<=q<=h, analytic beta moments at working precision."""
    v=h*z;alpha=m(d-2)/2;C=j*(j+d-3)
    if j==0:return (1-mp.log1p(v)/v)/2
    coeff=[mp.mpf(1)]
    for k in range(j):
        a=coeff[-1]*(-v)*(C-k*(k+d-3))/((k+1)*(alpha+k));coeff.append(a)
        if abs(a)<mp.mpf('1e-76') and k>mp.sqrt(v*C)+3:break
    K=len(coeff)-1
    # S_k = int_0^1 r^k/(1-v*r) dr. Sum the highest moment accurately
    # and recurse backwards. v<=0.6, independent of m and J.
    S=mp.hyp2f1(1,K+1,K+2,v)/(K+1)
    accum=coeff[-1]*(1/(mp.mpf(K)+1)+S)
    for k in range(K-1,-1,-1):
        S=1/mp.mpf(k+1)+v*S
        accum+=coeff[k]*(1/mp.mpf(k+1)+S)
    return accum/2-mp.atanh(v)/v

@lru_cache(None)
def null_specs(d,degree):
    terms,_=circular_terms(d,degree)
    return [(k,[m(c) for c in row]) for k,row in terms[4:]]

@lru_cache(None)
def atom_values(d,j,zs,degree):
    z=m(zs);C=j*(j+d-3)
    ts={m(v) for pair in PAIRS for v in pair}|{-m(v) for v in GRAVITY}
    P={t:angular(d,j,z,t) for t in ts}
    rows=[mp.mpf(1)]
    rows.extend(z**k*mp.polyval(co[::-1],C) for k,co in null_specs(d,degree))
    for pair in PAIRS:
        s,t=map(m,pair);rows.append(finite_cross(s,t,z,P[s],P[t]))
    rows.extend(smeared_forward(d,j,z,m(h)) for h in SMEAR)
    rows.extend((1-g*z/2)*P[-g]/z**2 for g in map(m,GRAVITY))
    return rows,(mp.mpf(3)/2-m(2)*C/(d-2))*z**3

def dictionary(d,atoms,integer=False):
    points={(j,str(F(1,n))) for n in range(1,NLEVEL+1) for j in range(0,2*n,2)}
    for q in atoms:
        j=q['J'];z=F(q['z_30dps']);n=1/z
        if not integer:points.add((j,str(z)))
        if q['nu_30dps'] and j<=36:
            for nn in {max(1,int(n)),max(1,math.ceil(n))}:points.add((j,str(F(1,nn))))
            if not integer:
                for scale in (F(98,100),F(102,100),F(94,100),F(106,100)):
                    points.add((j,str(min(F(1),z*scale))))
    for j in [0,2,4,6,8,10,12,16,20,28,40,60,90,140]:
        ns={1,2,3,4,5,7,12,25}
        if j>=4:
            for w in [8,16,32,64,140,320]:
                ns.add(max(1,round(j*(j+d-3)/w)))
        for n in ns:
            if j*(j+d-3)/n<=350:points.add((j,str(F(1,n))))
    return sorted(points,key=lambda p:(p[0],F(p[1])))

def broad_dictionary(d,atoms,integer):
    pts=set(dictionary(d,atoms,integer))
    for j in list(range(0,50,2))+[56,72,96,128,200,400,800]:
        C=j*(j+d-3)
        masses={F(i) for i in range(1,25)}
        if not integer:masses.update(F(24,k) for k in range(1,25))
        for w in (4,8,12,16,22,30,42,60,82,110,150,210,300,450,650,950):
            if C>=w:
                mass=F(C,w);masses.add(F(round(mass)) if integer else mass)
        for mass in masses:
            if C/mass<=1000:pts.add((j,str(1/mass)))
    return sorted(pts,key=lambda p:(p[0],F(p[1])))

def spectral_table(d,support,degree):
    cols=[];objs=[];baseline={}
    for j,z in support:
        col,obj=atom_values(d,j,z,degree);cols.append(col);objs.append(obj)
        baseline[j,F(z)]=len(cols)-1
    Z=mp.zeta(3);full=[2*Z]+[mp.mpf(0)]*(len(cols[0])-1-len(GRAVITY))+[1/m(q) for q in GRAVITY]
    objfull=2*Z**2
    for n in range(1,NLEVEL+1):
        for k,r in enumerate(f_block(n,'VS',d)):
            i=baseline[2*k,F(1,n)];weight=2*m(r)/n
            full=[v-weight*w for v,w in zip(full,cols[i])]
            objfull-=weight*objs[i]
    tail_g0=full[0];cols.append([v/tail_g0 for v in full]);objs.append(objfull/tail_g0)
    return np.array(cols,dtype=object).T,np.array(objs,dtype=object)

def prepared_lp(A,b,c):
    """Select a stable equality basis, retain the original MP rows for replay."""
    n=len(b);zero=mp.mpf(0)
    # Row and column scaling controls high-spin Taylor moments. An invertible
    # change of equality basis is performed at high precision before pricing.
    mag=np.maximum(np.max(abs(A),axis=0),m(1))
    V=A/mag
    scal=np.max(abs(V),axis=1)
    V=V/scal[:,None];rhs=b/scal
    for _ in range(3):
        Vf=np.array(V,float);piv=qr(Vf,pivoting=True,mode='economic')[2][:n]
        B=mp.matrix(V[:,piv].tolist());T=np.array((B**-1).tolist(),dtype=object)
        V=T@V;rhs=T@rhs
        if np.max(np.abs(np.array(V,float)))<50:break
    post=np.maximum(np.max(abs(V),axis=0),m('1e-80'))
    V=V/post;mag=mag*post
    opts=solve_highs_with_basis(np.array(V,float),np.array(rhs,float),np.array(c/mag,float))
    ix,steps=precise_basis(V,rhs,c/mag,opts[4] if opts[0] else [])
    B=mp.matrix(A[:,ix].tolist());bb=mp.matrix(list(b))
    w=mp.lu_solve(B,bb);y=mp.lu_solve(B.T,mp.matrix(list(c[ix])))
    slack=np.array(list(y),dtype=object)@A-c
    value=mp.fdot([c[i] for i in ix],w)
    # A small upward shift on the normalization row protects the printed dual.
    bump=max(zero,-min(slack))+m('1e-52');y[0]+=bump
    res=max(abs(v) for v in B*w-bb)
    assert min(w)>=-m('1e-54') and bump<m('1e-48'),(min(w),bump)
    return dict(status='replayed',decimal_pivots=steps,objective=digits(value),dual_value=digits(mp.fdot(y,bb)),
        min_weight=digits(min(w)),maximum_original_row_error=digits(res),dual_added_guard=digits(bump),
        min_column_slack=digits(min(np.array(list(y),dtype=object)@A-c)),
        indices=list(map(int,ix)),weights=[digits(v,110) for v in w],dual=[digits(v,110) for v in y])

@lru_cache(None)
def bernoulli(k,arg):
    return mp.bernpoly(k,arg)

@lru_cache(None)
def hurwitz(power,N):
    return mp.zeta(power,N)

def unit_residue(a,b,n,t):
    if n<a:return mp.mpf(0)
    # V_ab=prod Gamma(a-x)/Gamma(b+x), s+t+u=0.
    return ((-1)**b*mp.rf(b+t,n+a-b)*mp.rf(1-a+t,n+a-b)/
            (mp.factorial(n-a)*mp.factorial(n+b-1)))

@lru_cache(None)
def tail_expansion(a,b,t,K):
    A=(a+t,1-b+t);B=(1-a,b)
    logc=[mp.mpf(0)]+[(-1)**(k+1)*(sum(bernoulli(k+1,v) for v in A)-
        sum(bernoulli(k+1,v) for v in B))/(k*(k+1)) for k in range(1,K+1)]
    c=[mp.mpf(1)]
    for k in range(1,K+1):c.append(mp.fsum(h*logc[h]*c[k-h] for h in range(1,k+1))/k)
    return c,2*(a-b+t),(-1)**b*mp.rgamma(b+t)*mp.rgamma(1-a+t)

@lru_cache(None)
def unit_dispersion(a,b,s,t,N=128,K=62):
    u=-s-t
    total=mp.fsum(unit_residue(a,b,n,t)*(1/(n-s)+1/(n-u)) for n in range(max(1,a),N))
    c,p,pref=tail_expansion(a,b,t,K)
    den=[s**k+u**k for k in range(K+1)]
    total+=pref*mp.fsum(mp.fdot(c[:k+1],den[k::-1])*hurwitz(1+k-p,N) for k in range(K+1))
    return total

def benchmark_checks():
    models=json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']
    units={(0,1)}|{tuple(map(int,k.split(','))) for q in models for k in q['coefficients']}
    errors={ab:[] for ab in units}
    for a,b in sorted(units):
        for ss,tt in PAIRS:
            s,t=m(ss),m(tt);u=-s-t
            exact=mp.fprod(mp.gamma(a-v)*mp.rgamma(b+v) for v in (s,t,u))
            # V_01 = -f_VS and its omitted massless pole is -1/(stu).
            regular=exact+(1/(s*t*u) if (a,b)==(0,1) else 0)
            rs=unit_dispersion(a,b,s,t);rt=unit_dispersion(a,b,t,s)
            errors[a,b].append((rs-regular,rt-regular))
        for _,tt in NEAR_PAIRS:
            t=m(tt)
            exact=(mp.digamma(1-t)+mp.digamma(1+t)+2*mp.euler)/t**2 if (a,b)==(0,1) else (
                mp.gamma(a)*mp.rgamma(b)*mp.gamma(a+t)*mp.rgamma(b+t)*mp.gamma(a-t)*mp.rgamma(b-t))
            rs=unit_dispersion(a,b,mp.mpf(0),t);rt=unit_dispersion(a,b,t,mp.mpf(0))
            errors[a,b].append((rs-exact,rt-exact))
        for q in GRAVITY:
            t=-m(q);N=20
            partial=mp.fsum((2*n+t)*unit_residue(a,b,n,t) for n in range(max(1,a),N))
            # The exact telescope has boundary (n-a)(n+b-1) R_n/(a+1-b+t).
            remainder=-(N-a)*(N+b-1)*unit_residue(a,b,N,t)/(a+1-b+t)
            target=1/t if (a,b)==(0,1) else 0
            assert abs(partial+remainder-target)<m('1e-75')
    rows=[]
    for q in [dict(model_id='VS',dimension=10,coefficients={}),*models]:
        coef={(0,1):mp.mpf(-1)}
        coef.update({tuple(map(int,k.split(','))):m(v) for k,v in q['coefficients'].items()})
        errs=[abs(mp.fsum(c*errors[ab][i][j] for ab,c in coef.items()))
              for i in range(len(PAIRS)+len(NEAR_PAIRS)) for j in (0,1)]
        err=max(errs);assert err<m('1e-54'),(q['model_id'],err)
        rows.append(dict(id=q['model_id'],dimension=q['dimension'],fixed_transfer_reconstruction_error=digits(err),
                    ratio=q.get('wilson_60d',{}).get('g3_over_g0',digits(mp.zeta(3))),
                    scope="Meromorphic crossing and graviton normalization. Candidate model unitarity has the source file's finite-level qualification."))
    return rows

def polynomial_weights():
    z=sp.Symbol('z');theta=sp.Rational(8,17)
    rem=sp.factor(sp.Rational(75,32)-z*z*(2+1/(2+2*theta*z)))
    x=sp.Symbol('x')
    assert sp.factor(rem.subs(z,1))==sp.Rational(3,800)
    prove=sp.factor((rem-sp.Rational(3,800))/(1-z))
    assert all(min(sp.Poly(v,z).all_coeffs())>=0 for v in sp.fraction(prove))
    var=sp.Rational(1,20);fourth=sp.Rational(3,560);c=sp.Rational(3,2)
    assert var/c**3+fourth/c**5-sp.Rational(1,66)==sp.Rational(23,62370)
    strong=sp.factor(sp.Rational(51,22)-z*z*(2+1/(2+z))+z**4/66)
    # z²(2+1/(2+z))-z⁴/66 is increasing separately in its
    # z²/(2+z) and 2z²-z⁴/66 terms.
    assert strong.subs(z,1)==0
    return dict(polynomial_mixture=dict(variable="a = squared radius",density="16*a^15 on [0,1]",
            ratio_of_weights="wG=(25/16)*w0; w0 is the normalized mixture",mean_p2="8/17",
            minimum_angular_constant="3/800",angular_constant=str(rem),proof_polynomial=str(prove),
            pole_moment_D7="16/5",pole_moment_D10="64/25",bound_Dge7="5",bound_Dge10="4",
            angular_kernel="Spherical addition at cosine sqrt(1-az) gives E[P_J(1-2azR)]=P_J(sqrt(1-az))^2, R~Beta((D-3)/2,(D-3)/2). The three-term recurrence gives the same sign for E[(1-2azR)P_J].",
            scalar_remainder="With y=zp² and c=8z/17, the nonnegative remainder averaged over the mixture equals E[(y-c)^2/((1+y)(1+c)^2)]."),
        sharp_shell=dict(dimension=7,density_p="12*p^3*(1-p^2)",bound="51/11",wG_multiplier="17/11",delta="z²/66",
            angular_constant=str(strong),positive_scalar_gap="44/2835 - 1/66 = 23/62370",
            proof="For V=p²-1/2, use the symmetric beta law, E[V²]=1/20, E[V⁴]=3/560. The Jensen gap divided by z² is at least E[V²/((1+p²)(3/2)²)] >= E[V²]/(3/2)^3 + E[V⁴]/(3/2)^5. The angular constant decreases to zero at z=1.",
            same_shape_optimal_bound="24*log(2)-12",lower_from="At z=1,J=0, the atomwise dual forces C>=2 E[2+R/(1+R)]. For the matching upper use the exact Jensen gap at z=1 as delta/z². This remains a scalar lower bound for every z in [0,1]."),
        assumptions="Fixed-t B_-2 and B0imp, nonnegative spectral measure, legitimate smeared interchange/endpoints; D>=7 follows by restricting higher-dimensional spherical harmonics to S^5. These are analytic inputs until formalized.")

def coupled_rows(A,degree,d,kind):
    nn=1+len(null_specs(d,degree))
    if kind=='forward':return A[:nn],['normalization']+[f'null_{i}' for i in range(1,nn)]
    labels=['normalization']+[f'null_{i}' for i in range(1,nn)]
    labels += [f'C({s},{t})' for s,t in PAIRS]+[f'mean_C(0,-q),0<=q<={h}' for h in SMEAR]
    if kind=='crossing':return A[:-len(GRAVITY)],labels
    grav=A[-len(GRAVITY):,:]
    q=np.array(list(map(m,GRAVITY)),dtype=object)
    # Eliminate 1/g0; retain a common positive Newton coefficient in the primal.
    labels += [f'q B(-q)-qref B(-qref),q={v}' for v in GRAVITY[:-1]]
    return np.vstack((A[:-len(GRAVITY)],q[:-1,None]*grav[:-1]-q[-1]*grav[-1])),labels

def run_lp(d,spoints,degree,kind,bench,table):
    cols,obj=table
    T,labels=coupled_rows(cols,degree,d,kind)
    rhs=np.array([m(1)]+[m(0)]*(len(T)-1),dtype=object)
    out=prepared_lp(T,rhs,obj)
    out.update(degree=degree,stage=kind,n_rows=len(T),n_columns=len(obj),labels=labels)
    if out['status']!='replayed':return out
    # Dual action on every benchmark equals its normalization multiplier.
    upper=m(out['dual_value'])
    out['benchmark_margins']={r['id']:digits(upper-m(r['ratio'])) for r in bench if r['dimension']>=d}
    if kind=='gravity':
        ix=out['indices'];w=list(map(m,out['weights']))
        charge=m(GRAVITY[-1])*mp.fdot(cols[-1,ix],w)
        out['implied_g0_at_unit_G']=digits(1/charge) if charge>0 else None
        out['largest_weights']=[dict(J=spoints[ix[i]][0],m2=digits(1/m(spoints[ix[i]][1]),15),
            nu=digits(w[i],15)) if ix[i]<len(spoints) else dict(VS_tail=True,nu=digits(w[i],15))
            for i in sorted(range(len(ix)),key=lambda i:-w[i])[:10]]
    return out

def precise_basis(V,rhs,cost,initial):
    """Two-phase primal simplex with C-backed Decimal pivots on an equality tableau."""
    from decimal import Decimal as D, localcontext
    with localcontext() as ctx:
        ctx.prec=94
        tiny=D('1e-67'); one=D(1); zero=D(0)
        n,k=V.shape
        initial=list(initial) if len(initial)==n else list(qr(np.array(V,float),pivoting=True,mode='economic')[2][:n])
        pre=mp.matrix(V[:,initial].tolist())**-1
        def dec(v):return D(mp.nstr(v,97))
        T=np.array([[dec(x) for x in row] for row in (pre*mp.matrix(V.tolist())).tolist()],dtype=object)
        b=np.array([dec(x) for x in pre*mp.matrix(list(rhs))],dtype=object)
        flip=np.where(b<0,-1,1);T=T*flip[:,None];b=b*flip
        # Already feasible basic columns can remain basic. Each sign-flipped
        # one is replaced by an artificial identity column for Phase I.
        artificial=np.where(flip<0)[0].tolist()
        I=np.full((n,len(artificial)),zero,dtype=object)
        base=list(initial)
        for h,i in enumerate(artificial):I[i,h]=one;base[i]=k+h
        T=np.column_stack((T,I))
        def pivot(i,j):
            nonlocal T,b
            row=T[i,:]/T[i,j]; v=b[i]/T[i,j]
            col=T[:,j].copy();col[i]=zero
            T-=col[:,None]*row[None,:];b-=col*v;T[i,:]=row;b[i]=v
            T[:,j]=zero;T[i,j]=one;base[i]=j
        def minimize(co,limit):
            seen=set();bland=False
            for it in range(2400):
                state=tuple(sorted(base))
                if state in seen:bland=True
                seen.add(state)
                rc=co-np.array([co[i] for i in base],dtype=object)@T
                excluded=set(base)
                choices=[j for j in range(limit) if j not in excluded and rc[j]<-tiny]
                if not choices:return it
                j=min(choices) if bland else min(choices,key=lambda j:rc[j])
                choices=[i for i in range(n) if T[i,j]>tiny]
                if not choices:raise ArithmeticError('unbounded auxiliary simplex')
                ratios=[(max(zero,b[i])/T[i,j],base[i],i) for i in choices]
                low=min(q[0] for q in ratios)
                i=min((q for q in ratios if q[0]-low<tiny),key=lambda q:q[1])[2]
                pivot(i,j)
            raise ArithmeticError('simplex iteration limit')
        phase1=np.array([zero]*k+[one]*len(artificial),dtype=object)
        n1=minimize(phase1,k) if artificial else 0
        for i in range(n):
            if base[i]<k:continue
            if abs(b[i])>D('1e-54'):raise ArithmeticError('positive Phase I residual')
            candidates=[j for j in range(k) if j not in base]
            j=max(candidates,key=lambda j:abs(T[i,j]))
            if abs(T[i,j])<tiny:raise ArithmeticError('dependent equality row')
            pivot(i,j)
        co=np.array([-dec(v) for v in cost]+[zero]*len(artificial),dtype=object)
        n2=minimize(co,k)
        return base,n1+n2

def positive_transfer_witness(d,atoms):
    # At (s,t,u)=(1/4,-1/2,1/4) the t-dispersed side is <=4/3,
    # whereas the s-dispersed kernel is positive at every atom.
    q=max((a for a in atoms if a['kind']=='fin'),key=lambda a:a['w'])
    z=F(q['z_30dps']);wt=F(q['nu_30dps'])
    j=q['J'];t=F(1,4);C=j*(j+d-3)
    # Exact endpoint masses originate as 1, never a fitted mass near 1.
    assert z==1
    term=total=F(1)
    for k in range(j):
        term*=z*t*(C-k*(k+d-3))/((k+1)*(F(d-2,2)+k));total+=term
    factor=(1/(1+z/2)+1/(1-z/4))/2
    term=wt*factor*total
    # A 100-significant-digit source and the original 140-digit calculation.
    guarded=term*(1-F(1,10**95))
    power=int(mp.floor(mp.log10(m(guarded))))
    assert guarded>10**power and guarded>F(4,3)
    return dict(s='1/4',t='-1/2',u='1/4',J=j,m2='1',nu=digits(m(wt),97),
        rigorous_action_lower_log10=power,atom_action=digits(m(term)),entire_other_side_upper='4/3',
        maximum_allowed_nu=digits(m(F(4,3)/(factor*total))),
        assumption="The fixed-transfer representation converges at positive transfer 1/4, or follows there by analytic continuation with convergent positive spectral expansion. The independent negative-transfer veto needs no positive-transfer dispersion assumption.")

def expanded_phase4(d):
    """Same 140-digit legacy solver, with only the export filter and precision changed."""
    import inspect
    import phase4_deg16_tip as legacy
    src=inspect.getsource(legacy.solve_primal_exact)
    key='if nu_clean[j] > mp.mpf("1e-12"):'
    assert src.count(key)==1
    src=src.replace(key,'if nu_clean[j] > 0:').replace('mp.nstr(nu_clean[j], 30)',
        'mp.nstr(nu_clean[j], 100)').replace('mp.nstr(val, 30)','mp.nstr(val, 100)')
    env=dict(vars(legacy));exec(src,env)
    with mp.workdps(140):return env['solve_primal_exact'](d,16,False)

@lru_cache(None)
def satellite_low(d,n,a,b):
    from phase4_mixed_sdp import even_product
    if n<a:return ()
    f=F((-1)**(n-a),math.factorial(n-a)*math.factorial(n+b-1))
    return even_product(f,[((b+i-F(n,2))**2,F(n*n,4)) for i in range(n+a-b)],d)

def extra_tails(d,degree,integer,models=True):
    cols=[];scores=[];tags=[]
    configs=[(scale,n,None) for scale in (F(1),F(2),F(3),F(1,2),F(2,3),F(3,2))
             for n in (4,8,18) if not integer or scale.denominator==1]
    if models:
        raw=json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']
        configs += [(F(1),14,r) for r in raw if r['dimension']>=d]
    Z=mp.zeta(3)
    for lam,cut,model in configs:
        ls=m(lam);g0=2*Z;g3=2*Z**2
        coeff={}
        if model:
            for st,v in model['coefficients'].items():
                a,b=map(int,st.split(','));c=F(v);coeff[a,b]=c
                base=m(c/F(math.prod(range(a,b))**3))
                H=sum((F(1,i**3) for i in range(1,a)),F())+sum((F(1,i**3) for i in range(1,b)),F())
                g0+=base;g3+=base*(2*Z-m(H))
        L=1+len(null_specs(d,degree))+len(PAIRS)+len(SMEAR)
        col=np.array([g0]+[mp.mpf(0)]*(L-1)+[ls**3/m(q) for q in GRAVITY],dtype=object)
        obj=g3/ls**3
        for n in range(1,cut+1):
            base=list(f_block(n,'VS',d))
            for (a,b),c in coeff.items():
                for i,rj in enumerate(satellite_low(d,n,a,b)):base[i]+=c*rj
            assert min(base)>=0
            for i,r in enumerate(base):
                v=2*m(r)/n;row,price=atom_values(d,2*i,str(1/(lam*n)),degree)
                col-=v*np.array(row,dtype=object);obj-=v*price
        assert col[0]>0
        scores.append(obj/col[0]);cols.append(col/col[0])
        tags.append(dict(spectrum=model['model_id'] if model else 'VS',mass_scale=str(lam),above_level=cut))
    return np.array(cols,dtype=object).T,np.array(scores,dtype=object),tags

def plot_result(out):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig=plt.figure(figsize=(10.4,7.1),layout='constrained')
    grid=fig.add_gridspec(2,2,height_ratios=(1.2,1))
    ax=fig.add_subplot(grid[0,0]);bx=fig.add_subplot(grid[0,1]);cx=fig.add_subplot(grid[1,:])
    for k,d in enumerate((4,6,10)):
        r=out['dimensions'][str(d)]
        err=abs(float(F(r['negative_transfer']['printed_residual_interval'][0])))
        cap=float(F(r['negative_transfer']['omitted_action_upper']))
        ax.plot([k,k],[cap,err],color='#8b9ba2')
        ax.scatter(k,err,color='#985228',s=45,label='Measured crossing mismatch' if not k else None)
        ax.scatter(k,cap,color='#336f80',marker='s',s=38,label='Maximum omitted contribution' if not k else None)
    ax.set(yscale='log',xticks=range(3),xticklabels=['D=4','D=6','D=10'],ylabel='Normalized spectral action',
           title='Degree-16 spectra fail finite crossing')
    ax.legend(frameon=False,fontsize=8)
    r=out['dimensions']['10']
    names=['Forward','Finite\ncrossing','Graviton\npole','Gravity\nsmears','Near\nthreshold']
    keys=['free_forward','free_crossing','free_coupled','shell_coupled','near_threshold_coupled']
    bx.plot(range(len(keys)),[float(r[k]['objective']) for k in keys],color='#267673',marker='o',ms=5)
    bx.axhline(float(r['integer_continuum_upper']),color='#7e5075',ls='--',lw=1.2,label='Prior integer-mass ceiling')
    if 'extended_primal' in r:
        bx.scatter([4],[float(r['extended_primal']['objective'])],marker='D',facecolors='white',
                   edgecolors='#804724',zorder=4,label='Enlarged mass grid, feasible')
    bx.set(xticks=range(len(keys)),xticklabels=names,ylabel=r'$g_3/g_0$',title='D=10 on successive finite constraint sets')
    bx.tick_params(axis='x',labelsize=8);bx.ticklabel_format(axis='y',style='plain',useOffset=False)
    bx.legend(frameon=False,fontsize=8)
    for i,d in enumerate((4,6,10)):
        r=out['dimensions'][str(d)];baseline=float(r['integer_continuum_upper'])
        for k,color,marker,label,offset in [
                ('free_coupled','#7d5274','x','Six graviton transfers, free grid',.2),
                ('integer_coupled','#ab6c3b','s','Six graviton transfers, integer grid',0),
                ('vs_tail_threshold','#267673','o','Near threshold, free grid + VS tails',-.2)]:
            v=1000*(float(r[k]['objective'])-baseline)
            cx.scatter(v,i+offset,c=color,marker=marker,s=38,label=label if not i else None)
        if 'extended_primal' in r:
            cx.scatter(1000*(float(r['extended_primal']['objective'])-baseline),i-.2,
                       edgecolor='#804724',facecolor='white',marker='D',s=35)
    cx.axvline(0,ls='--',color='.48',lw=1)
    cx.set(yticks=range(3),yticklabels=['D=4','D=6','D=10'],
           xlabel=r'$(g_3/g_0 - \mathrm{prior\ integer\ ceiling})\times10^3$',
           title='Comparison with the previous integer-mass bound')
    cx.legend(frameon=False,ncol=3,fontsize=8,loc='upper center',bbox_to_anchor=(.5,-.30))
    for panel in (ax,bx,cx):
        panel.spines[['top','right']].set_visible(False)
        panel.grid(alpha=.18,axis='x' if panel is cx else 'y');panel.set_axisbelow(True)
    fig.suptitle('Finite crossing and the rigid-rotor spectrum',fontweight='bold')
    fig.savefig(PLOT,dpi=220);plt.close(fig)

@lru_cache(None)
def integrated_gravity(d,j,zs,a):
    """Integral of q B_-2(-q)/g0 against a normalized latitude-shell law."""
    z=m(zs);center=mp.sqrt(1-m(a)*z)
    def square(k):
        if k<0:return mp.mpf(0)
        if not center and k%2:return mp.mpf(0)
        return mp.hyp2f1(-k,k+d-3,m(d-2)/2,(1-center)/2,zeroprec=mp.mp.prec+50)**2
    def times_x(fn,k):
        if k<0:return mp.mpf(0)
        return ((k+d-3)*fn(k+1)+k*fn(k-1))/(2*k+d-3)
    v=(3*square(j)-2*times_x(square,j)-times_x(lambda k:times_x(square,k),j))/(8*z**3)
    assert abs(mp.im(v))<m('1e-85')
    return mp.re(v)


def shell_augmentation(d,sites,tags):
    models={q['model_id']:q for q in json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']}
    out=[]
    for a in ('1/4','1/2','1'):
        row=[integrated_gravity(d,j,z,a) for j,z in sites]
        for tag in tags:
            lam=F(tag['mass_scale']);nmax=tag['above_level'];raw=models.get(tag['spectrum'])
            g0=2*mp.zeta(3)
            coeff={}
            if raw:
                for ab,v in raw['coefficients'].items():
                    u,b=map(int,ab.split(','));coef=F(v);coeff[u,b]=coef
                    g0+=m(coef/F(math.prod(range(u,b))**3))
            moment=m(lam)**3;tail=g0
            for n in range(1,nmax+1):
                w=list(f_block(n,'VS',d))
                for (u,b),coef in coeff.items():
                    for k,r in enumerate(satellite_low(d,n,u,b)):w[k]+=coef*r
                for k,r in enumerate(w):
                    nu=2*m(r)/n
                    moment-=nu*integrated_gravity(d,2*k,str(1/(lam*n)),a);tail-=nu
            row.append(moment/tail)
        out.append(row)
    return np.array(out,dtype=object)


@lru_cache(None)
def heldout_atom(d,j,zs,ss,tt):
    z=m(zs);s=m(ss);t=m(tt)
    return finite_cross(s,t,z,angular(d,j,z,s),angular(d,j,z,t))


@lru_cache(None)
def heldout_tail(d,model_id,scale,cut,ss,tt):
    raw=json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']
    model=next((q for q in raw if q['model_id']==model_id),None)
    g0=2*mp.zeta(3);coef={}
    if model:
        for k,v in model['coefficients'].items():
            a,b=map(int,k.split(','));c=F(v);coef[a,b]=c
            g0+=m(c/F(math.prod(range(a,b))**3))
    delta=mp.mpf(0);mass=g0
    for n in range(1,cut+1):
        ws=list(f_block(n,'VS',d))
        for (a,b),c in coef.items():
            for i,r in enumerate(satellite_low(d,n,a,b)):ws[i]+=c*r
        for i,r in enumerate(ws):
            w=2*m(r)/n;mass-=w
            delta-=w*heldout_atom(d,2*i,str(1/(F(scale)*n)),ss,tt)
    return delta/mass


def heldout(d,sites,tags,indices,weights):
    results=[]
    for ss,tt in [('-0.83','-0.12'),('-0.57','-0.09'),('0.19','-0.61'),('0.39','-0.68')]:
        total=mp.mpf(0)
        for i,w in zip(indices,weights):
            if i<len(sites):
                v=heldout_atom(d,*sites[i],ss,tt)
            else:
                t=tags[i-len(sites)];v=heldout_tail(d,t['spectrum'],t['mass_scale'],t['above_level'],ss,tt)
            total+=m(w)*v
        results.append(dict(s=ss,t=tt,normalized_crossing_residual=digits(total)))
    return results


def shell_and_pinned(d,sites,tags,A,c,source,previous=None):
    T,labels=coupled_rows(A,16,d,'gravity')
    G=m(GRAVITY[-1])*A[-1]
    augmented=np.vstack([T,shell_augmentation(d,sites,tags)-G])
    rhs=np.array([m(1)]+[m(0)]*(len(augmented)-1),dtype=object)
    def check(B,b,indices,weights):
        w=np.array(list(map(m,weights)),dtype=object);assert min(w)>=0
        err=max(abs(B[:,indices]@w-b));assert err<m('1e-52'),err
        return w,err
    if previous and 'shell_coupled' in previous:
        row=previous['shell_coupled']
    else:
        row=prepared_lp(augmented,rhs,c)
        row['labels']=labels+['shell radius² '+v for v in ('1/4','1/2','1')]
    w,err=check(augmented,rhs,row['indices'],row['weights']);v=np.array(list(map(m,row['dual'])),dtype=object)
    assert min(v@augmented-c)>=0 and abs(c[row['indices']]@w-m(row['objective']))<m('1e-55')
    row['saved_weight_replay_max_residual']=digits(err)
    charge=G[row['indices']]@w;assert charge>0
    row['implied_g0_at_unit_G']=digits(1/charge)
    row['tail_weights']=[dict(**tags[i-len(sites)],nu=digits(wk)) for i,wk in zip(row['indices'],w) if i>=len(sites)]
    row['largest_weights']=[dict(J=sites[i][0],m2=digits(1/m(sites[i][1]),20),nu=digits(wk))
            if i<len(sites) else dict(**tags[i-len(sites)],nu=digits(wk))
            for i,wk in sorted(zip(row['indices'],w),key=lambda q:-q[1])[:10]]
    catalog=json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']
    row['benchmark_margins']={q['model_id']:digits(m(row['dual_value'])-m(q['wilson_60d']['g3_over_g0']))
                              for q in catalog if q['dimension']>=d}
    row['benchmark_margins']['VS']=digits(m(row['dual_value'])-mp.zeta(3))
    assert min(map(m,row['benchmark_margins'].values()))>=-m('1e-55')
    row['heldout_crossing']=heldout(d,sites,tags,row['indices'],row['weights'])
    result={'shell_coupled':row}
    if d!=10:return result
    native=len(sites)+sum(t['spectrum']=='VS' for t in tags)
    for stage,B in [('pinned_sampled',T),('pinned_smeared',augmented)]:
        low=[next(q for q in source if q['J']==j) for j in (0,2,4)]
        ix=[sites.index((q['J'],str(F(q['z_30dps'])))) for q in low]
        pinned=np.array([m('0.9')*m(q['nu_30dps']) for q in low],dtype=object)
        b=np.array([m(1)]+[m(0)]*(len(B)-1),dtype=object)-B[:,ix]@pinned
        if previous and stage in previous:
            rec=previous[stage]
        else:
            fit=prepared_lp(B[:,:native],b,c[:native])
            rec=dict(indices=fit['indices'],weights=fit['weights'])
        ww,er=check(B,b,rec['indices'],rec['weights'])
        total=c[rec['indices']]@ww+c[ix]@pinned
        kg=G[rec['indices']]@ww+G[ix]@pinned
        assert kg>0
        rec.update(objective=digits(total),g0=digits(1/kg),retained_fraction='9/10',pinned_indices=ix,
                   pinned_weights=[digits(v,110) for v in pinned],remaining_row_error=digits(er),
                   tail_scope='Only ordinary rescaled VS tails.')
        rec['heldout_crossing']=heldout(d,sites,tags,rec['indices']+ix,rec['weights']+rec['pinned_weights'])
        result[stage]=rec
    return result


NEAR_PAIRS=[('0','1/2'),('0','4/5'),('0','19/20'),('0','99/100'),('0','999/1000')]

def near_threshold_rows(d,sites,tags):
    return np.array([[heldout_atom(d,j,z,ss,tt) for j,z in sites]+[
        heldout_tail(d,t['spectrum'],t['mass_scale'],t['above_level'],ss,tt) for t in tags]
        for ss,tt in NEAR_PAIRS],dtype=object)


def threshold_test(d,sites,tags,A,c,source,previous=None):
    # Positive-transfer sums of scaled VS tails converge up to t=mass_scale.
    # Remove tails with mass_scale<1 before going to t=0.999.
    keep=[i for i,t in enumerate(tags) if F(t['mass_scale'])>=1]
    mask=list(range(len(sites)))+[len(sites)+i for i in keep];tags=[tags[i] for i in keep]
    A=A[:,mask];c=c[mask]
    T,labels=coupled_rows(A,16,d,'gravity');G=m(GRAVITY[-1])*A[-1]
    B=np.vstack([T,shell_augmentation(d,sites,tags)-G,near_threshold_rows(d,sites,tags)])
    b=np.array([m(1)]+[m(0)]*(len(B)-1),dtype=object)
    if previous is None:q=prepared_lp(B,b,c)
    else:q=previous
    w=np.array(list(map(m,q['weights'])),dtype=object);ix=q['indices']
    assert min(w)>=0 and max(abs(B[:,ix]@w-b))<m('1e-53')
    v=np.array(list(map(m,q['dual'])),dtype=object)
    assert min(v@B-c)>=0 and abs(c[ix]@w-m(q['objective']))<m('1e-55')
    charge=G[ix]@w;assert charge>0
    q['implied_g0_at_unit_G']=digits(1/charge)
    q['tails']=tags;q['heldout_crossing']=heldout(d,sites,tags,ix,q['weights'])
    q['tail_weights']=[dict(**tags[i-len(sites)],nu=digits(p)) for i,p in zip(ix,w) if i>=len(sites)]
    q['near_threshold_pairs']=NEAR_PAIRS
    q['largest_weights']=[dict(J=sites[i][0],m2=digits(1/m(sites[i][1]),16),nu=digits(nu,16))
                          if i<len(sites) else dict(**tags[i-len(sites)],nu=digits(nu,16))
                          for i,nu in sorted(zip(ix,w),key=lambda p:-p[1])[:12]]
    cat=json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']
    q['benchmark_margins']={r['model_id']:digits(m(q['dual_value'])-m(r['wilson_60d']['g3_over_g0']))
        for r in cat if r['dimension']>=d}
    q['benchmark_margins']['VS']=digits(m(q['dual_value'])-mp.zeta(3))
    assert min(map(m,q['benchmark_margins'].values()))>=-m('1e-55')
    return q

def threshold_theorem(d):
    W=F(20);t=F(99,100) if d==10 else F(9999,10000)
    atom=F(84,100) if d==10 else F(3,4)
    h=F(1);total=h;alpha=F(d-2,2)
    for k in range(130):
        h*=W/((k+1)*(k+alpha));total+=h
    r=W/(131*(130+alpha));upper=total+h*r/(1-r)
    lower=atom/(1-t*t)
    assert lower>upper
    return dict(W='20',threshold_atom_min=str(atom),s='0 (regular limit)',t=str(t),
        rhs_lower=str(lower),lhs_upper=str(F(math.ceil(upper*10**40),10**40)),
        theorem="Bounded w makes the regular Cauchy sum analytic in the positive fixed transfer up to the threshold by uniform 0F1 majorization. H(0,t)<=E[0F1((D-2)/2;wt)] while H(t,0)=E[1/(1-t² z²)]>=nu(z=1)/(1-t²). Thus any fully crossing spectrum with a threshold atom must have E[0F1((D-2)/2;w)]=infinity, hence E[exp(2 sqrt(w))]=infinity. Under a hypothetical finite majorant, normal convergence gives the continuation needed for the contradiction.")
  
def improve_primal(A,c,rhs,base,max_steps=100):
    """Feasible primal pivots. Floating point chooses candidates; MP solves the final basis."""
    from decimal import Decimal,localcontext
    ix=list(base);n=len(ix);cols=A.shape[1]
    with localcontext() as ctx:
        ctx.prec=100
        inv=mp.matrix(A[:,ix].tolist())**-1
        def convert(x):return Decimal(mp.nstr(x,103))
        T=np.array([[convert(v) for v in row] for row in (inv*mp.matrix(A.tolist())).tolist()],dtype=object)
        b=np.array([convert(v) for v in inv*mp.matrix(list(rhs))],dtype=object)
        co=np.array([convert(v) for v in c],dtype=object)
        for step in range(max_steps):
            prices=co-co[ix]@T
            df=np.array(T,float);wf=np.array(b,float);rf=np.array(prices,float);rf[ix]=0
            with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
                ratios=np.divide(wf[:,None],df,out=np.full_like(df,np.inf),where=df>1e-65)
                gain=np.minimum(np.min(ratios,axis=0),1e100)*rf
            gain[rf<=0]=0
            enter=int(np.argmax(gain))
            if gain[enter]<1e-16:break
            feasible=[i for i,v in enumerate(T[:,enter]) if v>Decimal('1e-80')]
            leave=min(feasible,key=lambda i:max(Decimal(0),b[i])/T[i,enter])
            row=T[leave]/T[leave,enter];v=b[leave]/T[leave,enter]
            column=T[:,enter].copy();column[leave]=0
            T-=column[:,None]*row[None,:];b-=column*v
            T[leave]=row;b[leave]=v;T[:,enter]=Decimal(0);T[leave,enter]=Decimal(1);ix[leave]=enter
        ww=mp.lu_solve(mp.matrix(A[:,ix].tolist()),mp.matrix(list(rhs)))
        assert min(ww)>=0
    return dict(indices=ix,weights=[digits(v,110) for v in ww],steps=step,
                objective=digits(mp.fdot(ww,c[ix])))


def enlarged_primal(d,sites,tags,A,c,source,base,previous=None):
    keep=[i for i,t in enumerate(tags) if F(t['mass_scale'])>=1]
    mask=list(range(len(sites)))+[len(sites)+i for i in keep];tags=[tags[i] for i in keep]
    A=A[:,mask];c=c[mask]
    T,_=coupled_rows(A,16,d,'gravity');G=m(GRAVITY[-1])*A[-1]
    B=np.vstack([T,shell_augmentation(d,sites,tags)-G,near_threshold_rows(d,sites,tags)])
    if previous is None:
        cand=set()
        for n in (10**6,10**14,10**26):
            for k in range(1,83):
                # w approximately (k/2)^2; all masses here are integer.
                j=2*round(k*math.isqrt(n)/4);cand.add((j,str(F(1,n))))
        for r in source:
            if r['J'] not in range(2,42,2) or m(r['nu_30dps'])<m('1e-6'):continue
            z=F(r['z_30dps'])
            for step in range(-25,26,2):cand.add((r['J'],str(min(F(1),z*(1+F(step,200))))))
        extra=sorted(cand-set(sites),key=lambda q:(q[0],F(q[1])))
    else:extra=[(int(j),z) for j,z in previous['extra_sites']]
    uv=[atom_values(d,j,z,16) for j,z in extra];E=np.array([q[0] for q in uv],dtype=object).T
    S,_=coupled_rows(E,16,d,'gravity');EG=m(GRAVITY[-1])*E[-1]
    EB=np.vstack([S,shell_augmentation(d,extra,[])-EG,near_threshold_rows(d,extra,[])])
    big=np.column_stack([B,EB]);prices=np.r_[c,[q[1] for q in uv]];charge=np.r_[G,EG]
    rhs=np.array([m(1)]+[m(0)]*(len(big)-1),dtype=object)
    row=improve_primal(big,prices,rhs,base['indices']) if previous is None else previous
    ix=row['indices'];w=np.array(list(map(m,row['weights'])),dtype=object);v=prices[ix]@w
    assert min(w)>=0 and abs(v-m(row['objective']))<m('1e-55') and (charge[ix]@w)>0
    err=max(abs(big[:,ix]@w-rhs));assert err<m('1e-53')
    row.update(extra_sites=[list(q) for q in extra],implied_g0_at_unit_G=digits(1/(charge[ix]@w)),
               original_equations_residual=digits(err),scope="Positive lower witness for the finite constraints, with extra very massive rays and local mass refinement. No dual ceiling for the expanded domain is asserted.")
    row['active_atoms']=[]
    for i,nu in sorted(zip(ix,w),key=lambda q:-q[1]):
        if len(sites)<=i<len(sites)+len(tags):
            row['active_atoms'].append(dict(**tags[i-len(sites)],nu=digits(nu,28)))
        else:
            j,z=sites[i] if i<len(sites) else extra[i-len(sites)-len(tags)]
            row['active_atoms'].append(dict(J=j,m2=digits(1/m(z),25),nu=digits(nu,28)))
    shifted=[i if i<len(sites) else i+len(extra) if i<len(sites)+len(tags) else i-len(tags) for i in ix]
    row['heldout_crossing']=heldout(d,sites+extra,tags,shifted,row['weights'])
    return row


def dimension_work(d,saved=None):
    legacy=json.loads((ROOT/'results/phase4_deg16_tip.json').read_text())['by_dimension'][str(d)]['16']
    if saved is None:
        local=CACHE/f'rotor_full{d}.json'
        full=json.loads(local.read_text()) if local.is_file() else expanded_phase4(d)
        atoms=full['spectrum'];score=full['primal_exact_str']
    else:atoms=saved['phase4_complete_atoms'];score=saved['degree16_reference']
    assert abs(m(score)-m(legacy['free_mass']['primal']['primal_exact_str']))<m('1e-22')
    # Use the published cutoff even when the complete basis has been recovered.
    main=[a for a in atoms if m(a['nu_30dps'])>m('1e-12')]
    rec=dict(primal_exact_str=score,spectrum=main,
             dominant_by_J=legacy['free_mass']['primal']['dominant_by_J'])
    neg=audit_atoms(d,rec)
    assert neg['excluded_with_any_missing_positive_mass']
    spike=positive_transfer_witness(d,atoms)
    if saved is not None:
        assert neg==saved['negative_transfer'] and spike==saved['positive_transfer']
    result=dict(degree16_reference=score,integer_continuum_upper=legacy['integer_mass']['dual']['dual_upper_strict'],
        negative_transfer=neg,positive_transfer=spike,phase4_complete_atoms=atoms,
        bounded_impact_separator=rotor_gravity(d),fits={})
    for key,integer in [('free',False),('integer',True)]:
        sites=broad_dictionary(d,[a for a in atoms if a['kind']=='fin' and a['w']<1600],integer)
        A,c=spectral_table(d,sites,16)
        E,ec,tags=extra_tails(d,16,integer)
        base=len(c)
        tags=[dict(spectrum='VS',mass_scale='1',above_level=NLEVEL)]+tags
        A=np.column_stack([A,E]);c=np.r_[c,ec]
        cases=['gravity'] if key=='integer' else ['forward','crossing','gravity']
        for case in cases:
            name=key+'_'+('coupled' if case=='gravity' else case)
            if saved is None:
                print(f'D={d} {name}: {A.shape[1]} columns',flush=True)
                benchmarks=[dict(id='VS',dimension=10,ratio=digits(mp.zeta(3)))]
                catalog=json.loads((ROOT/'results/sdp_same_spectrum_models.json').read_text())['models']
                benchmarks+= [dict(id=q['model_id'],dimension=q['dimension'],ratio=q['wilson_60d']['g3_over_g0']) for q in catalog]
                r=run_lp(d,sites,16,case,benchmarks,(A,c))
                r['tail_weights']=[dict(**tags[i-len(sites)],nu=w) for i,w in zip(r['indices'],r['weights']) if i>=len(sites)]
                r['largest_weights']=[dict(J=sites[i][0],m2=digits(1/m(sites[i][1]),20),nu=w)
                    if i<len(sites) else dict(**tags[i-len(sites)],nu=w)
                    for i,w in sorted(zip(r['indices'],r['weights']),key=lambda p:-m(p[1]))[:10]]
                print(name,r['objective'],r.get('implied_g0_at_unit_G'),flush=True)
            else:r=saved[name]
            T,labels=coupled_rows(A,16,d,case);ix=r['indices']
            ww=np.array(list(map(m,r['weights'])),dtype=object);vv=np.array(list(map(m,r['dual'])),dtype=object)
            rhs=np.array([m(1)]+[m(0)]*(len(T)-1),dtype=object)
            error=max(abs(T[:,ix]@ww-rhs))
            slack=vv@T-c
            assert min(ww)>=0 and min(slack)>=0 and error<m('1e-52'),(name,min(ww),min(slack),error)
            assert abs(c[ix]@ww-m(r['objective']))<m('1e-56')
            assert abs(vv@rhs-m(r['dual_value']))<m('1e-56')
            assert min(map(m,r['benchmark_margins'].values()))>=-m('1e-56')
            if case=='gravity':
                charge=m(GRAVITY[-1])*(A[-1,ix]@ww)
                assert charge>0 and abs(1/charge-m(r['implied_g0_at_unit_G']))<m('1e-54')
            r['saved_weight_replay_max_residual']=digits(error)
            result[name]=r
        result['threshold_impact_obstruction']=threshold_theorem(d)
        result['fits'][key]=dict(sites=[[j,z] for j,z in sites],tails=tags)
        if key=='free':
            result.update(shell_and_pinned(d,sites,tags,A,c,atoms,saved))
            result['near_threshold_coupled']=threshold_test(d,sites,tags,A,c,atoms,(saved or {}).get('near_threshold_coupled'))
            native=len(sites)+sum(t['spectrum']=='VS' for t in tags)
            pure_tags=[t for t in tags if t['spectrum']=='VS']
            assert pure_tags==tags[:len(pure_tags)]
            pure=threshold_test(d,sites,pure_tags,A[:,:native],c[:native],atoms,(saved or {}).get('vs_tail_threshold'))
            result['vs_tail_threshold']=pure
            if d==10:
                result['extended_primal']=enlarged_primal(d,sites,pure_tags,A[:,:native],c[:native],atoms,pure,
                                                        (saved or {}).get('extended_primal'))
        else:
            result['integer_comparison_scope']='The matched integer-grid optimum uses six graviton transfers. Its dual also upper-bounds this dictionary after adding shell smears and near-threshold crossing rows. A matching integer primal for the stronger constraints is not asserted.'
    return result

def shell_replay():
    checks=0;worst=mp.mpf(0)
    for d in (4,6,7,10):
        for j in (0,2,6,12,24):
            z=F(3,7);a=F(1,2);C=j*(j+d-3);value=F(0);coef=F(1);m0=F(1)
            for k in range(j+1):
                m1=m0*(F(d-3,2)+k)/(d-3+k);m2=m1*(F(d-3,2)+k+1)/(d-2+k)
                value+=coef*(a*m1-z*a*a*m2/2)/z**2;m0=m1
                coef*=-(a*z)*(C-k*(k+d-3))/((k+1)*(F(d-2,2)+k))
            error=abs(m(value)-integrated_gravity(d,j,str(z),str(a)))
            assert error<m('1e-100');worst=max(error,worst);checks+=1
    return dict(exact_beta_moment_checks=checks,max_difference=digits(worst))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verify',action='store_true')
    ap.add_argument('--dimension',type=int,choices=[4,6,10])
    ap.add_argument('--assemble',action='store_true',help='assemble independently replayed dimension shards')
    args=ap.parse_args()
    mp.mp.dps=125
    if args.dimension:
        d=args.dimension;CACHE.mkdir(parents=True,exist_ok=True)
        value=dimension_work(d)
        (CACHE/f'phase5_refit{d}.json').write_text(json.dumps(value,indent=2))
        return
    if args.verify:
        out=json.loads(OUT.read_text())
        assert out['radial']==radial_certificate() and out['weight_handoff']==polynomial_weights()
        assert out['shell_integration_check']==shell_replay()
        for d in (10,6,4):dimension_work(d,out['dimensions'][str(d)])
        rows=benchmark_checks()
        assert out['model_reconstruction']==rows
        print('All stored primal/dual pairs, finite crossing exclusions, model reconstructions and radial certificates replayed.')
        return
    dimensions={}
    for d in (10,6,4):
        path=CACHE/f'phase5_final{d}.json'
        if not path.is_file():path=CACHE/f'phase5_refit{d}.json'
        if args.assemble:
            dimensions[str(d)]=dimension_work(d,json.loads(path.read_text()))
        else:dimensions[str(d)]=dimension_work(d)
    out=dict(dimensions=dimensions,radial=radial_certificate(),weight_handoff=polynomial_weights(),
        model_reconstruction=benchmark_checks(),shell_integration_check=shell_replay(),
        conventions="8*pi*G=M=1, z=1/m², dnu=2*z*drho/g0, C=J(J+D-3). The normalized Cauchy kernel is P_J(1+2tz)[1/(1-sz)+1/(1-uz)]/2. Subtract the symmetric massless pole before applying crossing.",
        transfers=PAIRS,continuous_forward_smearing=SMEAR,gravity_transfers=GRAVITY,
        extra_angular_smears=['1/4','1/2','1'],near_threshold_transfers=NEAR_PAIRS,
        scope="The original degree-16 spectra fail a bounded two-negative-transfer crossing test with an arbitrary omitted positive tail. A second positive-transfer test rules out a single exported high-spin atom even if all other weights are changed. The two-gravity-transfer separator forbids an entire spectrum with bounded J(J+D-3)/m². Absolute upper and lower LP values apply to the listed finite mass-spin dictionaries plus tail rays. Each refit enforces all 51 forward nulls, with stages adding finite crossing, two continuous C(0,-q) averages, six B_-2 transfers, three continuous latitude-shell gravity smears, and positive-transfer crossing up to t=0.999. The strongest D=10 enlarged positive witness uses only ordinary VS tails and fails withheld crossing points. The matched integer comparison uses the six-transfer dictionary. The earlier all-integer forward ceiling remains above the strongest positive witness. The priors and refits do not provide an all-spectrum ratio ceiling or an all-crossing amplitude. Arbitrarily high impact and unsampled masses/spins remain possible. U8 model tail unitarity is supported only to the source cutoff.",
        precision="125-decimal working precision; independent evaluation of the saved primal and dual on every dictionary column. Finite negative-transfer veto uses rational alternating-series intervals with data-rounding allowances. The positive-transfer one-atom veto uses a rational positive polynomial. Model pole sums use a high-order gamma-ratio expansion and Hurwitz zeta for the infinite remainder.")
    tmp=OUT.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+'\n');tmp.replace(OUT);plot_result(out)
    print(OUT)
if __name__=='__main__':main()
