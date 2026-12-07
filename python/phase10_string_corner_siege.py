"""D=10 ratio duals, fixed-impact obstruction, and exact tree-level residue tests."""
import argparse
import hashlib
import json
import math
import re
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

import mpmath as mp
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / 'results/phase10_string_corner.json'
FIG = ROOT / 'plots/phase10_string_corner.png'
DEG16 = ROOT / 'results/phase4_deg16_tip.json'
ROTOR = ROOT / 'results/phase5_finite_t_rotor.json'


def read(path):
    return json.loads(path.read_text())


def m(x):
    v = Q(str(x))
    return mp.mpf(v.numerator) / v.denominator


def fmt(x):
    return mp.nstr(x, 90)


@cache
def angular_coeff(k):
    """Taylor coefficient of y^k in P_J(1+2y), polynomial in C=J(J+7)."""
    if k == 0:
        return (Q(1),)
    a = angular_coeff(k-1)
    shift = (k-1)*(k+6)
    return tuple((p-shift*q)/(k*(k+3)) for p,q in zip((Q(0),)+a,a+(Q(0),)))


def null_poly(a,b):
    def contact(i,j,k):
        return (int(k == j) + ((-1)**(i+j-k)*math.comb(i+j-k,i) if k <= j else 0))
    co = [Q(0)]*(max(a,b)+1)
    for k in range(len(co)):
        v = Q(contact(a,b,k)-contact(b,a,k),2)
        for j,u in enumerate(angular_coeff(k)):
            co[j] += v*u
    return co


def polynomial(upper, weights):
    # Keys are powers of z and C, where z=1/m².
    poly = {(0,0):upper,(3,0):Q(-3,2),(3,1):Q(1,4)}
    for label,value in weights.items():
        a,b = map(int,re.fullmatch(r's\^(\d+)t\^(\d+)-s\^\d+t\^\d+',label).groups())
        for k,c in enumerate(null_poly(a,b)):
            key = (a+b,k)
            poly[key] = poly.get(key,0)+value*c
    return {k:v for k,v in poly.items() if v}


def bernstein(poly):
    """Integer tensor Bernstein coefficients on [0,1]^2 with one positive common scale."""
    n = max(i for i,j in poly)
    r = max(j for i,j in poly)
    den = math.lcm(*(v.denominator*math.comb(n,i)*math.comb(r,j) for (i,j),v in poly.items()))
    a = [[0]*(r+1) for _ in range(n+1)]
    for (i,j),v in poly.items():
        a[i][j] = v.numerator*(den//(v.denominator*math.comb(n,i)*math.comb(r,j)))
    cols = [[sum(math.comb(i,k)*a[k][j] for k in range(i+1)) for j in range(r+1)] for i in range(n+1)]
    return [[sum(math.comb(j,k)*row[k] for k in range(j+1)) for j in range(r+1)] for row in cols]


def bisect_line(line):
    n = len(line)-1
    left,right = [],[]
    while line:
        left.append(line[0] << n)
        right.append(line[-1] << n)
        line = [a+b for a,b in zip(line,line[1:])]
        n -= 1
    return left,right[::-1]


def cover(net, depth=0, trace=None):
    if min(map(min,net)) >= 0:
        if trace is not None:trace.append("L")
        return 1,depth
    if min(net[0][0],net[0][-1],net[-1][0],net[-1][-1]) < 0 or depth >= 70:
        raise ValueError(f'Bernstein sign search failed at depth {depth}')
    # Alternate axes for full rectangles. A single column represents a univariate polynomial.
    along_first = len(net[0]) == 1 or depth%2 == 0
    if trace is not None:trace.append("X" if along_first else "Y")
    lines = list(zip(*net)) if along_first else net
    halves = list(zip(*(bisect_line(list(line)) for line in lines)))
    leaves = [cover(list(zip(*side)) if along_first else list(side),depth+1,trace) for side in halves]
    return sum(v for v,_ in leaves),max(d for _,d in leaves)


def base_dual():
    record = read(DEG16)['by_dimension']['10']['16']['free_mass']['dual']
    weights = dict(zip(record['null_labels'],map(Q,record['y_60dps'][1:])))
    # A small positive highest Casimir coefficient controls the w=infinity edge.
    weights['s^0t^16-s^16t^0'] += Q(1,10**45)
    return Q(122081,100000), weights


def trial_rows(extra=()):
    """Finite dictionary solely for proposing a dual, never for certifying its sign."""
    from scipy.special import eval_jacobi
    leads = [(Q(31,32),Q(0)),(Q(7,8),Q(1,16)),(Q(3,4),Q(7,32)),(Q(1,2),Q(1,4)),(Q(3,5),Q(-1,2)),(Q(9,10),Q(-3,4)),(Q(1,2),Q(-9,10))]
    pp = polynomial(*base_dual())
    degree=max(n for n,k in pp)
    cutoff = 40
    # Include large-w probes where float monomial cancellation would destroy seed margins.
    points = []
    for j in [*range(0,42,2),48,64,90,150,400,2000,10**7]:
        C = j*(j+7)
        grid = set(np.linspace(0,1,301))
        if j <= 48:
            import sympy as sp
            terms=[sum(v*C**k for (n,k),v in pp.items() if n==i) for i in range(degree+1)]
            dp=sp.Poly.from_list([i*terms[i] for i in range(degree,0,-1)],sp.Symbol("z"))
            for (lo,hi),_ in dp.intervals(eps=sp.Rational(1,10**13),inf=0,sup=1):
                mid=float((lo+hi)/2)
                grid.update(max(0,min(1,mid+dz)) for dz in [0,-.0005,.0005,-.002,.002])
        if C:
            grid.update(w/C for w in np.r_[np.arange(0,100,0.7),np.geomspace(100,1e5,120)] if w<C)
        grid.update(v for spin,v in extra if spin==j)
        for z in sorted(grid):
            if C*z>6000:
                continue
            points.append((j,z))
    js,z = np.array(points).T
    C = js*(js+7)
    w = C*z
    baseline = np.empty(len(z))
    for j in np.unique(js):
        loc = np.flatnonzero(js==j)
        if len(loc):
            pol = [m(sum(v*int(j*(j+7))**k for (n,k),v in pp.items() if n==i)) for i in range(degree+1)]
            baseline[loc] = [float(mp.polyval(pol[::-1],m(str(z[i])))) for i in loc]
    labels = [l for l in base_dual()[1] if int(re.findall(r"\^(\d+)",l)[1]) <= 12]
    # The least Casimir degree row at each new Taylor order avoids enormous changes at infinity.
    for n in range(17,25):
        for a in sorted({(n-1)//2, n//3, max(n-13,0)}):
            labels.append(f's^{a}t^{n-a}-s^{n-a}t^{a}')
    feats = [np.ones(len(z))]
    for label in labels:
        a,b = map(int,re.findall(r'\^(\d+)',label)[:2])
        coeff=null_poly(a,b)
        column=np.zeros(len(z))
        for j in np.unique(js):
            sel=js==j
            value=sum(v*int(j*(j+7))**k for k,v in enumerate(coeff))
            column[sel]=float(value)*z[sel]**(a+b)
        feats.append(column)
    for h,k in leads:
        h,k = float(h),float(k)
        ka=(1/(1+h*z)+1/(1-(h+k)*z))/2
        kb=(1/(1+k*z)+1/(1-(h+k)*z))/2
        def angular_at(a):
            result=np.ones(len(js)) if not a else np.zeros(len(js))
            for j in np.unique(js[js<cutoff]):
                mask=js==j
                result[mask]=eval_jacobi(int(j),3,3,1-2*a*z[mask])/math.comb(int(j)+3,3)
            return result
        if k<0:
            positive=np.ones(len(js));term=np.ones(len(js))
            for power in range(1,9):
                term=term*(-k*z)*(C-(power-1)*(power+6))/(power*(power+3))
                positive+=term
            lower=ka*positive-kb*angular_at(h)-kb*(js>=cutoff)
            feats.extend([lower,np.zeros_like(lower)])
        else:
            cross=ka*angular_at(k)-kb*angular_at(h)
            loss=(ka*bool(k)+kb*bool(h))*(js>=cutoff)
            for sign in [1,-1]:
                feats.append(sign*cross-loss)
    return np.array(feats).T, baseline, labels, leads, cutoff


def search_dual(extra=()):
    from scipy.optimize import linprog
    A, base, labels, leads, cutoff=trial_rows(extra)
    # Parameterize the correction relative to the strictly feasible known seed.
    scale = np.maximum(0.001, np.abs(base))
    A = A/scale[:,None]
    b=base/scale
    colscale=np.maximum(1,np.max(abs(A),axis=0))
    B=A/colscale
    # Rotate correlated equality kernels before the search. Small singular directions
    # are omitted from proposal generation only. Certification uses the original exact basis.
    B = np.array(B, float)
    U,s,Vt = np.linalg.svd(B, full_matrices=False)
    keep = s > s[0]*1e-13
    transform = Vt[keep,:].T/s[keep]
    nfinite=2*len(leads)
    opt=linprog(transform[0],A_ub=np.r_[-U[:,keep],-transform[-nfinite:]],b_ub=np.r_[b,np.zeros(nfinite)],
                bounds=[(-1e6,1e6)]*sum(keep),method='highs',
                options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10})
    if not opt.success:
        raise ArithmeticError(opt.message)
    vals=(transform@opt.x)/colscale
    return vals,labels,leads,cutoff


def multiply(poly, uni):
    result={}
    for (n,k),v in poly.items():
        for i,u in enumerate(uni):
            if u:
                ix=(n+i,k)
                result[ix]=result.get(ix,0)+u*v
    return {k:v for k,v in result.items() if v}


def combined_polynomial(upper,weights,finite,j=None,angular_taylor=False):
    """Clear positive denominators. At unlimited spin use the rigorously adverse |P_J|<=1."""
    poly=polynomial(upper,weights)
    denominator={(0,0):Q(1)}
    for (h,k),c in finite.items():
        add={}
        for transfer,weight in [(k,c),(h,-c)]:
            ang={(0,0):Q(1)}
            if transfer<0:
                if weight<0:
                    raise ValueError("Positive-transfer lower Taylor bound requires a positive multiplier.")
                ang={}
                for i in range(9):
                    for kk,a in enumerate(angular_coeff(i)):
                        if a:ang[i,kk]=a*(-transfer)**i
            elif j is None and transfer:
                if angular_taylor:
                    # Repeated integration of P_l^(lambda)(x)<=P_l^(lambda)(1)
                    # using the positive Gegenbauer derivative factors brackets P by
                    # successive odd/even Taylor polynomials on the whole physical interval.
                    order=25 if weight>0 else 24
                    ang={(i,k):a*(-transfer)**i for i in range(order+1)
                         for k,a in enumerate(angular_coeff(i)) if a}
                else:
                    ang[0,0]=Q(-1 if weight>0 else 1)
            elif j is not None and transfer:
                C=j*(j+7)
                val=Q(1)
                for i in range(1,j+1):
                    val *= -transfer*Q(C-(i-1)*(i+6),i*(i+3))
                    ang[i,0]=val
            for key,v in multiply(ang,[1,transfer/2,-transfer**2/2]).items():
                add[key]=add.get(key,0)+weight*v
        prod=[1,0,h*k-(h+k)**2,-h*k*(h+k)]
        prior=[denominator.get((i,0),0) for i in range(max(n for n,_ in denominator)+1)]
        poly=multiply(poly,prod)
        for key,v in multiply(add,prior).items():
            poly[key]=poly.get(key,0)+v
        denominator=multiply(denominator,prod)
    return poly


def certify(upper,weights,finite,cut,proof=None):
    stats={}
    def visit(name,poly):
        trace=[] if proof is not None else None
        result=cover(bernstein(poly),trace=trace)
        if proof is not None:proof[name]="".join(trace)
        return result
    for j in range(0,cut,2):
        raw=combined_polynomial(upper,weights,finite,j)
        C=j*(j+7)
        uni={}
        for (n,k),v in raw.items():
            uni[n,0]=uni.get((n,0),0)+v*C**k
        try:
            stats[str(j)]=visit(str(j),uni)
        except ValueError as e:
            raise ValueError(f'J={j}, {e}') from e
    raw=combined_polynomial(upper,weights,finite)
    W=cut*(cut+7)
    degree=max(k for n,k in raw)
    lo={(n,n-k):v*W**k for (n,k),v in raw.items()}
    hi={(degree-k,n-k):v*W**k for (n,k),v in raw.items()}
    try:
        stats['w_low']=visit('w_low',lo)
        regions=[('w_high',hi)]
    except ValueError:
        H=Q(96)
        exact=combined_polynomial(upper,weights,finite,angular_taylor=True)
        edge=H/W
        origin={(n,n-k):v*H**n/W**(n-k) for (n,k),v in exact.items()}
        outer={}
        for (n,k),v in lo.items():
            for i in range(n+1):
                ix=(i,k)
                outer[ix]=outer.get(ix,0)+v*math.comb(n,i)*edge**(n-i)*(1-edge)**i
        regions=[('w_0_to_96',origin),('w_96_to_W',outer),('w_high',hi)]
    for name,poly in regions:
        try:
            stats[name]=visit(name,poly)
        except ValueError as e:
            raise ValueError(f'{name}, {e}') from e
    return {k:list(v) for k,v in stats.items()}


def proposal(values,labels,h,step):
    _,weights=base_dual()
    for key,v in zip(labels,values[1:1+len(labels)]):
        weights[key]=weights.get(key,0)+step*Q(str(v))
    finite={}
    for weight,a,b in zip(h,values[-2*len(h)::2],values[-2*len(h)+1::2]):
        c=step*(Q(str(a))-Q(str(b)))
        if weight[1]<0 and c<0: c=Q(0)
        if abs(c)>Q(1,10**14):
            finite[tuple(map(Q,weight))]=c
    weights={key:v for key,v in weights.items() if v}
    return weights,finite


def old_witness():
    from phase5_finite_t_rotor import f_block,heldout_atom
    source=read(ROTOR)['dimensions']['10']
    fit=source['fits']['free']
    atoms=fit['sites']+[a for a in fit['tails'] if a['spectrum']=='VS' and Q(a['mass_scale'])>=1]+source['extended_primal']['extra_sites']
    primal=source['extended_primal']
    # Collapse the complete tail into its known null minus the exact low-level residues.
    weights={}
    for i,nu in zip(primal['indices'],primal['weights']):
        atom=atoms[i]
        if isinstance(atom,dict):
            assert atom['spectrum']=='VS' and Q(atom['mass_scale'])==1
            modes=[(2*k,Q(1,n),2*r/n) for n in range(1,atom['above_level']+1)
                   for k,r in enumerate(f_block(n,'VS',10))]
            tail=2*mp.zeta(3)-m(sum(r for j,z,r in modes))
            for j,z,r in modes:
                weights[j,z]=weights.get((j,z),0)-m(nu)*m(r)/tail
        else:
            j,z=atom
            key=(j,Q(z))
            weights[key]=weights.get(key,0)+m(nu)
    crossing=[]
    for s,t in [('-0.92','-0.01'),('-0.83','-0.12'),('0.39','-0.68'),('-0.975','-0.022'),('0.65','-0.8')]:
        action=mp.fsum(nu*heldout_atom(10,j,str(z),s,t) for (j,z),nu in weights.items())
        crossing.append(dict(s=s,t=t,normalized_defect=fmt(action)))
    assert abs(m(crossing[0]['normalized_defect']))<m('1e-65')
    assert abs(m(crossing[-1]['normalized_defect']))>m('1e-20')
    nulls={}
    for n in (16,17,18,20,22,24):
        records=[]
        for a in range((n+1)//2):
            p=null_poly(a,n-a)
            act=[u*m(z**n*sum(v*(j*(j+7))**k for k,v in enumerate(p))) for (j,z),u in weights.items()]
            records.append((abs(mp.fsum(act))/mp.fsum(abs(v) for v in act),a,mp.fsum(act)))
        defect,a,act=max(records)
        nulls[str(n)]=dict(a=a,b=n-a,action=fmt(act),relative_to_sum_of_absolute_contributions=fmt(defect))
    assert m(nulls['16']['relative_to_sum_of_absolute_contributions'])<m('1e-48')
    assert m(nulls['24']['relative_to_sum_of_absolute_contributions'])>m('1e-15')
    return dict(ratio=primal['objective'],finite_crossing=crossing,forward_nulls=nulls,
                scope='Published 110-digit finite weights and exact mass locations, with the analytic VS tail above level 18. Relative errors use the collapsed signed low-mode representation.')


def obstruction():
    from scipy.special import jv
    from phase5_finite_t_rotor import GRAVITY,PAIRS,SMEAR
    old=read(ROTOR)['dimensions']['10']['free_coupled']
    a=[Q(v) for v in old['dual'][-(len(GRAVITY)-1):]]
    a.append(-sum(a))
    q=list(map(Q,GRAVITY))
    measure=[x*y for x,y in zip(q,a)]
    assert sum(c/t for c,t in zip(measure,q))==0
    def profile(b):
        return mp.fsum(m(v)*mp.hyp0f1(4,-m(x)*b*b/4) for v,x in zip(measure,q))
    bgrid=np.arange(0.1,80,0.05)
    phi=sum(float(v)*48*jv(3,bgrid*math.sqrt(x))/(bgrid*math.sqrt(x))**3 for x,v in zip(q,measure))
    b=Q(str(round(bgrid[phi.argmin()],2)))
    prof=profile(m(b))
    assert prof<0
    # At an explicit finite even spin use the complete dual, without its impact approximation.
    j=10**8
    z=b*b/(4*j*(j+7))
    def angular(t):
        return mp.hyp2f1(-j,j+7,4,-m(z)*t)
    def cross(s,t):
        zv=m(z)
        return (angular(t)*(1/(1-s*zv)+1/(1+(s+t)*zv))-
                angular(s)*(1/(1-t*zv)+1/(1+(s+t)*zv)))/2
    v=dict(zip(old['labels'],map(m,old['dual'])))
    labs=read(DEG16)['by_dimension']['10']['16']['free_mass']['dual']['null_labels']
    core=m(old['dual'][0])-(m('1.5')-m(j*(j+7))/4)*m(z)**3
    for i,label in enumerate(labs):
        a1,a2=map(int,re.findall(r'\^(\d+)',label)[:2])
        val=z**(a1+a2)*sum(x*(j*(j+7))**k for k,x in enumerate(null_poly(a1,a2)))
        core+=m(old['dual'][i+1])*m(val)
    for s,t in PAIRS:
        core+=v[f'C({s},{t})']*cross(m(s),m(t))
    for h in SMEAR:
        core+=v[f'mean_C(0,-q),0<=q<={h}']*mp.quad(lambda y:cross(0,-m(h)*y),[0,1])
    grav=mp.fsum(m(co)*(1-m(x*z)/2)*angular(-m(x)) for x,co in zip(q,measure))
    slack=core+grav/m(z)**2
    assert slack<0 and abs(slack*m(z)**2-prof)<m('1e-13')
    # The integral primitive of x*48 J3(x)/x³ is -48 J2(x)/x².
    # J2(x)/x² -> 1/8 at zero and -> 0 at infinity.
    return dict(dimension=10,impact_definition='b=2 sqrt(J(J+7) z), z=1/m²',
         hypotheses=['A finite signed B_-2 measure supported on 0<q=-t<=1 with finite integral |dmu|/q.',
                     'Its pole charge integral dmu/q vanishes. Every other dual term is o(z^-2) at fixed b, including finite-degree nulls and fixed-point or compactly smeared regular crossing kernels.',
                     'Atom positivity for every mass and every even spin, with no spin-dependent mass cutoff.'],
         proof=['For each b>0 take z=b²/[4J(J+7)] and J even tending to infinity. Multiplication by z² leaves Phi(b)=integral 0F1(4;-q b²/4) dmu(q). The bounded-angle hypergeometric limit follows termwise with domination by the absolutely convergent 0F1 series.',
                'The normalized kernel is 48 J3(x)/x³ for x=b sqrt(q). Its integral against x dx is 6 by the primitive -48 J2(x)/x². Its absolute integral is finite by the large-x Bessel estimate. Fubini gives integral b Phi(b) db = 6 integral dmu(q)/q = 0.',
                'Atom positivity forces continuous Phi >= 0, hence Phi is identically zero. Its Taylor coefficients give every compact moment of the signed measure, so polynomial density gives mu=0.'],
         implication='The neutral B_-2 sector cannot improve a continuum ratio dual in this class, at any finite forward degree. This does not prove equality of primal optima or constrain nonzero-charge absolute gravity duals.',
         precedent='The impact-space pole moment and positivity are explicit in Caron-Huot et al., arXiv:2102.08951, section 3 (impact-space graviton pole).',
         reference='https://arxiv.org/abs/2102.08951',
         phase5_example=dict(q=list(map(str,q)),signed_mass=list(map(str,measure)),pole_charge='0',
           b=str(b),profile=fmt(prof),J=j,m2=str(1/z),full_slack=fmt(slack),
           scaled_slack=fmt(slack*m(z)**2),finite_dictionary_value=old['dual_value']))


def satellite_trajectories(order=12):
    """Exact top daughters, after dividing out the common positive VS monomial prefactor."""
    import sympy as sp
    n,x=sp.symbols('n x')
    L=2*n-2
    h=sp.Rational(3,16)*n/(n+1)
    # Power sums of the VS roots 1-2i/n (each twice), from Faulhaber's identity.
    power=[0]
    for r in range(1,order+1):
        ps=sum(sp.binomial(2*r,k)*(-2/n)**k*
               (sp.bernoulli(k+1,n)-sp.bernoulli(k+1,1))/(k+1) for k in range(2*r+1))
        power.append(sp.factor(2*ps))
    vs=[sp.S.One]
    for k in range(1,order+1):
        vs.append(sp.factor(-sum(vs[k-i]*power[i] for i in range(1,k+1))/(2*k)))
    # Divide the VS polynomial by x²-(1-2/n)² to implement the satellite exactly.
    quotient=[sp.S.One]
    for k in range(1,order):
        quotient.append(sp.factor(vs[k]+(1-2/n)**2*quotient[-1]))
    out=[];coeff=[]
    for k in range(order+1):
        raw=(1+h)*vs[k]-(4*h*(n-1)*quotient[k-1]/n**2 if k else 0)
        for i,old in enumerate(coeff):
            j=k-i;ell=L-2*i
            monic=(-1)**j*sp.ff(ell,2*j)/(4**j*sp.factorial(j)*sp.ff(ell+sp.Rational(5,2),j))
            raw-=old*monic
        ck=sp.factor(raw);coeff.append(ck)
        num,den=sp.fraction(ck)
        shift=max(k+1,3)
        def translated(expr):
            return sp.Poly(expr.subs(n,x+shift),x).all_coeffs()
        top,bottom=translated(num),translated(den)
        if bottom[0]<0:
            top=[-v for v in top];bottom=[-v for v in bottom]
        assert min(top)>=0 and top[-1]>0 and min(bottom)>=0 and bottom[-1]>0,(k,shift)
        from phase4_mixed_sdp import f_block
        for level in [shift,shift+2,21]:
            spin=2*level-2-2*k
            lc=Q(2**spin)*math.prod((Q(7,2)+i)/(7+i) for i in range(spin))
            lead=Q(level,2)**(2*level-2)/math.factorial(level)**2
            predicted=Q(ck.subs(n,level))*lead/lc
            direct=f_block(level,'VS',10)[spin//2]+Q(3,16)*f_block(level,'sat',10)[spin//2]
            assert predicted==direct
        out.append(dict(J=f'2n-{2+2*k}',n_min=shift,
                        monic_coefficient=str(ck),
                        shifted_numerator_descending=list(map(str,top)),
                        shifted_denominator_descending=list(map(str,bottom))))
    return out


def analytic_primal():
    from phase4_mixed_sdp import f_block
    eps=Q(-3,16);Z=mp.zeta(3)
    g0=2*Z-m(eps);g3=2*Z**2+(1-2*Z)*m(eps)
    def amplitude(s,t):
        u=-s-t
        return -mp.fprod(mp.gamma(-v)/mp.gamma(1+v) for v in (s,t,u))*(1-m(eps)*s*t*u/((1+s)*(1+t)*(1+u)))
    defects=[]
    for s,t in [('.21','-.57'),('-.68','-.29'),('-.075','.8')]:
        s,t=m(s),m(t);u=-s-t
        defects.append(max(abs(amplitude(s,t)-amplitude(x,y)) for x,y in [(t,u),(u,t),(s,u),(t,s),(u,s)]))
    error=max(defects)
    assert error<m('1e-95') and g3/g0>Z
    minimum=(Q(1),None,None);zero=[];count=0
    for n in range(1,81):
        vb=f_block(n,'VS',10);sb=f_block(n,'sat',10)
        for j,(r,extra) in enumerate(zip(vb,sb)):
            # f_block('sat') is +product Gamma(1-x)/Gamma(2+x), whereas f^(1) has minus sign.
            value=r-eps*extra
            assert r>0 and value>=0,(n,2*j,r,extra)
            count+=1
            if not value:zero.append([n,2*j])
            elif value/r < minimum[0]: minimum=(value/r,n,2*j)
    assert zero==[[2,0]]
    top=satellite_trajectories()
    return dict(epsilon=str(eps),g0=fmt(g0),g3=fmt(g3),ratio=fmt(g3/g0),
                amplitude='fVS * (1-eps*s*t*u/((1+s)*(1+t)*(1+u)))',massless_residue_ratio='1',
                crossing='Symmetric rational multiplier on the meromorphic VS function; apparent negative integer poles cancel gamma zeros.',
                max_permutation_error=fmt(error),trajectory='Physical graviton j(t)=2+2t, fixed-t stripped power 2t-2 at generic t; the rational multiplier has a finite generic Regge limit.',
                exact_waves=dict(n_max=80,number=count,zero=zero,min_strict_ratio=str(minimum[0]),where=list(minimum[1:])),
                all_level_daughters=top,
                scope='Meromorphic candidate, exact crossing, common massless pole and linear Regge trajectory. Remaining subleading waves above level 80 have no uniform positivity certificate here.',
                nonlinear='Elastic unitarity Im a >= |a|² is a condition on a full, cut amplitude. Applying it directly to a real tree pole rejects VS as well. A local elastic form a=r/(m²-s-i r) obeys equality for every r>0, illustrating why a universal cap on individual tree residues does not follow. The local form is not a crossing completion.')


def residue_polynomials(level):
    """Integer monomial coefficients in y=x², with one overall positive normalization."""
    n=level
    if n<2:raise ValueError('The satellite quotient starts at level two')
    base=[0,n*n] if n%2==0 else [1]
    for a in range(2-n,0,2):
        for _ in range(2):
            base=[-a*a*v+n*n*u for v,u in zip(base+[0],[0]+base)]
    assert len(base)==n
    quot=[0]*(n-1)
    carry=0
    for i in range(n-1,0,-1):
        quot[i-1],r=divmod(base[i]+(n-2)**2*carry,n*n)
        assert not r
        carry=quot[i-1]
    assert base[0]==-(n-2)**2*quot[0]
    sat=[(19*n+16)*v-12*n*(n-1)*q for v,q in zip(base,quot+[0])]
    return base,sat


def integer_level(level):
    """All even spins via exact Rodrigues moments, independent of the spin recurrence."""
    from phase4_mixed_sdp import f_block
    n=level;K=n-1
    base,sat=residue_polynomials(n)
    norm=2**(2*K)*math.factorial(n)**2
    double_fact=[1]
    for i in range(1,K+1):double_fact.append(double_fact[-1]*(2*i))
    factorial=math.factorial(2*K)
    small={}; zeros=[]; minimum=None
    for l in range(n):
        J=2*l
        weight=factorial//double_fact[K-l]
        vs_total=total=0
        for k in range(K,l-1,-1):
            vs_total+=weight*base[k];total+=weight*sat[k]
            if k!=l:
                weight,r=divmod(weight*(2*k-J)*(2*k+J+7),(2*k)*(2*k-1))
                assert not r
        assert vs_total>0 and total>=0,(n,J)
        if not total:zeros.append(J)
        ratio=Q(total,vs_total*(16*n+16))
        if minimum is None or ratio<minimum[0]:minimum=(ratio,J)
        if J<=4 or n<=8:
            lc=Q(2**J)*math.prod((Q(7,2)+i)/(7+i) for i in range(J))
            rho=Q(total,weight*norm*(16*n+16))/lc
            if n<=8:assert rho==f_block(n,'VS',10)[l]+Q(3,16)*f_block(n,'sat',10)[l]
            small[str(J)]=dict(rho=fmt(m(rho)),relative_to_VS=fmt(m(ratio)),rho_Q=str(rho),relative_to_VS_Q=str(ratio))
    return dict(level=n,even_waves=n,negative=0,zero_spins=zeros,low_spins=small,
                minimum_ratio=fmt(m(minimum[0])),minimum_spin=minimum[1])


def satellite_tail():
    """Analytic bounds use the half-angle v=-t and omit one common positive factor."""
    for n in [2,3,5,8]:integer_level(n)
    # All lower and upper constants quoted below are rounded outwards.
    assert sum(Q(1,k) for k in range(1,80))>Q(9,2)
    assert Q(19,20)*Q(9,10)*Q(99,100)/40>Q(1,50)
    assert sum(Q(28,5)**i/math.factorial(i) for i in range(20))>256
    # e^(9/4)<10, using an exact geometric enclosure of the exponential tail.
    a=Q(9,4);last=a**12/math.factorial(12)
    assert sum(a**i/math.factorial(i) for i in range(12))+last/(1-a/13)<10
    left=Q(1,50);middle=Q(9,2)**4/(125*256);far=Q(2*120**2*2**12,64*80**6)
    assert left-middle-far>Q(7,1000)
    return dict(normalization='R=-Res_s f. rho_J is its coefficient of P_J, with no optical-theorem pi.',
      finite_exact_levels=[integer_level(n) for n in [100,200,500]],
      exact_algorithm='Expand integer polynomials in y=x², then contract against the Rodrigues moments of (1-x²)^3 P_J(x). Consecutive weights have ratio W_k/W_(k-1)=(2k)(2k-1)/[(2k-J)(2k+J+7)]. Exact integer signs precede conversion to 90 significant digits.',
      fixed_spin_theorem='Every even J satisfying J(J+7)<=2n/3 has a strictly positive satellite residue for n>=80. Consequently J=0,2,4 are nonnegative throughout the entire tower (the J=0 wave at n=2 is zero).',
      proof=[
        'Put v=n(1-x)/2, H=H_(n-1), U=product_{i=1}^{n-1}(1-v/i), h=3n/[16(n+1)]. The satellite residue is n^-2 U² S with S=1-h*v*(n-v)/[(1-v)*(n-1-v)]. On one hemisphere the projection, up to the positive factor 256/n^6 accounting for both hemispheres, is I=integral v³(1-v/n)^3 P_J(1-2v/n) U² S dv on [0,n/2]. Removable singularities use polynomial continuation.',
        'For C=J(J+7)<=2n/3, P_J>=1-Cv/(4n)>=1-v/6 by the normalized Gegenbauer derivative bound. For n>=80, H>=9/2. On [0,1/H], P>=19/20, S>=9/10 and (1-v/n)^3>=99/100. Since log(1-x)>=-x-x² on [0,1/2] and sum i^-2<=2, U²>=exp(-2Hv-4v²)>=exp(-9/4)>1/10. This interval contributes more than 1/(50 H^4).',
        'Up to v=6 the angular factor is nonnegative. S>=0 on [0,4/5] and [1,6]. On [4/5,1] cancel the first squared zero in U² before bounding the negative part. Its integral is at most exp[-8(H-1)/5]/125, using 1-v<=1/5, h*n/(n-2)<=1/5, and interval length 1/5. Multiplying by H^4 bounds it by (9/2)^4/(125*256), since H^4 exp[-8(H-1)/5] decreases for H>=9/2.',
        'For 6<=v<=n/2, U=B(v,n-v) sin(pi v)/pi. The beta function decreases up to n/2 by convexity of log Gamma; B(6,n-6)<=120/(n-6)^6. Also 0<=S<=2 and |P_J|<=1. Multiplying the upper bound on the absolute tail by H^4, using H<=1+log n<=sqrt(n), gives at most 2*120²*2^12/(64*80^6). The positive interval dominates both potentially negative pieces by more than 7/(1000 H^4).'],
      constants=dict(endpoint=str(left),middle=str(middle),far=str(far),net=str(left-middle-far)),
      asymptotic='For each fixed even J, the unnormalized angular integral of (1-x²)^3 P_J R is asymptotic to 96/(n^6 H^4). With y=Hv on v<=1/2, U(y/H)^2 -> exp(-2y), S->1 and P_J->1. Domination follows from |U|<=exp(-Hv) and bounded S there. On [1/2,6], the beta bound B(1/2,n-1/2)=O(n^-1/2) and bounded sin²(pi v) S across v=1 give O(1/n) after the common factor is removed. The remaining beta tail is O(n^-8). The limiting integral of y³ exp(-2y) is 3/8.',
      remaining='Intermediate spins outside the proved low-spin region and top 13 trajectories at untested levels; nonlinear elastic completion.')


def stationary(net,lo=0.,hi=1.):
    if min(net)>=0 or max(net)<=0:
        return []
    if hi-lo<2e-8:
        return [(lo+hi)/2]
    left,right=bisect_line(net)
    mid=(lo+hi)/2
    return stationary(left,lo,mid)+stationary(right,mid,hi)


def exchange_search(rounds=6):
    pts=[]
    best=None
    for it in range(rounds):
        try:
            v,l,h,cut=search_dual(pts)
        except ArithmeticError:
            if best is None:raise
            break
        w,f=proposal(v,l,h,Q(1))
        u=base_dual()[0]+Q(str(v[0]))+Q(1,10**9)
        new=[]
        for j in range(0,cut,2):
            pol=combined_polynomial(u,w,f,j)
            co={}
            for (n,k),a in pol.items():
                co[n,0]=co.get((n,0),0)+a*(j*(j+7))**k
            net=[a[0] for a in bernstein(co)]
            xx=stationary([b-a for a,b in zip(net,net[1:])])
            for x in xx:
                if sum(p*Q(str(x))**i for (i,_),p in co.items())<0:
                    new.append((j,x))
        print('proposal',it,float(u),len(new),flush=True)
        for step in [Q(1),Q(1,2),Q(1,4),Q(1,10),Q(1,50),Q(1,100)]:
            trial=base_dual()[0]+step*Q(str(v[0]))*Q(9,10)
            trial=Q(math.ceil(trial*10**9),10**9)
            if best and trial>=best[0]: break
            wt,ft=proposal(v,l,h,step)
            try:
                boxes=certify(trial,wt,ft,cut)
            except ValueError:
                continue
            best=(trial,wt,ft,cut,boxes)
            print('Q verified',float(trial),flush=True)
            break
        pts+=new
        if not new:break
    return best


def scalar_counterexample():
    from phase5_finite_t_rotor import PAIRS,SMEAR,GRAVITY
    row=read(ROTOR)['dimensions']['10']['free_coupled']
    yy=list(map(Q,row['dual']))
    labs=read(DEG16)['by_dimension']['10']['16']['free_mass']['dual']['null_labels']
    gravity=yy[-5:]+[-sum(yy[-5:])]
    labels=dict(zip(row['labels'],yy))
    for mass in [10,25,50,100,250,500,1000,10000,10**6,10**9]:
        z=Q(1,mass)
        slack=yy[0]-Q(3,2)*z**3
        for v,label in zip(yy[1:],labs):
            a,b=map(int,re.findall(r'\^(\d+)',label)[:2])
            slack+=v*z**(a+b)*null_poly(a,b)[0]
        for s,t in PAIRS:
            slack+=labels[f'C({s},{t})']*(1/(1-Q(s)*z)-1/(1-Q(t)*z))/2
        for v,q in zip(gravity,map(Q,GRAVITY)):
            slack+=v*q*(1-q*z/2)/z**2
        lo=hi=slack
        for h in SMEAR:
            hz=Q(h)*z
            y=labels[f'mean_C(0,-q),0<=q<={h}']
            # Alternating bounds for (1-log(1+hz)/(hz))/2, valid at 0<hz<1.
            s=sum((-1)**(i+1)*hz**i/(2*(i+1)) for i in range(1,12))
            d=s-hz**12/26
            lo+=min(y*s,y*d);hi+=max(y*s,y*d)
        if hi<0:
            return dict(J=0,m2=mass,slack_interval=[str(Q(math.floor(lo*10**12),10**12)),str(Q(math.ceil(hi*10**12),10**12))],
                        method='All printed multiplier decimals read as exact rationals. Only the two smeared logarithms need an enclosure; consecutive alternating Taylor sums suffice.')
    raise ValueError('No negative scalar ray located')


def high_precision_proposal(degree, extra=()):
    """Optional Arb-preconditioned LP proposal. The exact verifier uses only integer arithmetic."""
    from flint import arb,arb_mat,ctx,fmpq
    from scipy.linalg import qr
    from scipy.optimize import linprog
    import sympy as sp
    ctx.prec=440
    def ball(x):
        return arb(fmpq(x.numerator,x.denominator))
    labels=[];spec=[]
    for n in range(1,degree+1):
        # Select the lower Casimir-degree rows before eliminating dependencies.
        # This retains degree-24 nulls while preserving the strictly positive
        # degree-16 seed's dominant coefficient as w tends to infinity.
        candidates=[a for a in reversed(range((n+1)//2)) if n-a<=14]
        if not candidates:continue
        cand=[null_poly(a,n-a) for a in candidates]
        mat=sp.Matrix([v+[0]*(n+1-len(v)) for v in cand])
        for i in mat.T.rref()[1]:
            a=candidates[i]
            labels.append(f's^{a}t^{n-a}-s^{n-a}t^{a}')
            spec.append((n,cand[i]))
    pairs=[(Q(31,32),Q(0)),(Q(3,4),Q(7,32)),(Q(1,2),Q(-3,4))]
    signed=[(h,k,d) for h,k in pairs for d in ([1,-1] if k>=0 else [1])]
    seed=polynomial(*base_dual())
    rows=[];rhs=[]
    for j in [*range(0,66,2),74,84,100,200,400,600,850,1000,1200,1600,2200,3500,8000,10**6]:
        C=j*(j+7)
        zs=set(Q(k,55) for k in range(56))
        if C:
            zs.update(Q(w,C) for w in [*range(1,104,2),*range(110,600,20),800,1100,1800,3100,5500] if w<C)
        zs.update(Q(str(z)) for spin,z in extra if spin==j)
        seed_spin=[sum(v*C**k for (i,k),v in seed.items() if i==n) for n in range(17)]
        if j<64:
            dp=sp.Poly.from_list([i*seed_spin[i] for i in range(16,0,-1)],sp.Symbol('z'))
            for (lo,hi),_ in dp.intervals(eps=sp.Rational(1,10**13),inf=0,sup=1):
                z0=Q(str(float((lo+hi)/2)))
                zs.update(max(Q(0),min(Q(1),z0+h)) for h in (Q(0),Q(1,400),-Q(1,400)))
        coeff=[ball(sum(v*C**k for k,v in enumerate(cs))) for n,cs in spec]
        seed_spin=list(map(ball,seed_spin))
        for z in sorted(zs):
            if C*z>6500:continue
            t=ball(z);zp=[arb(1)]
            for n in range(degree):zp.append(zp[-1]*t)
            slack=sum(v*zp[i] for i,v in enumerate(seed_spin))
            scale=max(arb('0.0001'),abs(slack))
            row=[arb(1)]+[v*zp[n] for v,(n,_) in zip(coeff,spec)]
            for h,k,sign in signed:
                ha,ka=ball(h),ball(k)
                ac=(1/(1+ha*t)+1/(1-(ha+ka)*t))/2
                bc=(1/(1+ka*t)+1/(1-(ha+ka)*t))/2
                def bound(a,sgn):
                    if not a:return arb(1)
                    if a>0 and j>=40:return arb(-sgn)
                    arg=-ball(a)*t;val=term=arb(1)
                    for i in range(1,(min(8,j) if a<0 else j)+1):
                        term=term*arg*(C-(i-1)*(i+6))/(i*(i+3));val+=term
                    return val
                row.append(sign*(ac*bound(k,sign)-bc*bound(h,-sign)))
            rows.append([x/scale for x in row]);rhs.append(float(slack/scale))
    A=arb_mat(rows)
    def doubles(mat):
        return np.array([[float(x.mid()) for x in row] for row in mat.table()])
    full=len(rows[0]);npoly=full-len(signed)
    original=A
    seed_float=doubles(A)[:,:npoly]
    magnitude=np.maximum(np.max(abs(seed_float),axis=0),1e-90)
    _,r,indices=qr(seed_float/magnitude,pivoting=True,mode='economic')
    keep=sorted(int(i) for i,diag in zip(indices,abs(np.diag(r))) if diag>1e-13)
    if 0 not in keep:raise ArithmeticError("Normalization lost in preconditioning")
    N=len(keep)
    A=arb_mat([[row[k] for k in keep] for row in rows])
    T=arb_mat([[int(k==i) for i in keep] for k in range(full)])
    for _ in range(3):
        v=doubles(A);cs=np.maximum(np.max(abs(v),axis=0),1e-90)
        ix=qr((v/cs).T,pivoting=True,mode='economic')[2][:N]
        basis=arb_mat([[A[int(i),k] for k in range(N)] for i in ix]).inv()
        T=T*basis;A=A*basis
        if np.max(abs(doubles(A)))<35:break
    # Subtract the pivot interpolant from each inequality-constrained column.
    # This preserves its physical sign as an explicit bound in the LP.
    H=arb_mat([[original[int(i),k] for k in range(npoly,full)] for i in ix])
    E=arb_mat([[int(i==k) for k in range(npoly,full)] for i in range(full)])-T*H
    G=original*E
    scales=np.maximum(np.max(abs(doubles(G)),axis=0),1e-90)
    Ev=arb_mat([[E[i,k]/arb(float(scales[k])) for k in range(len(signed))] for i in range(full)])
    T=arb_mat([list(a)+list(b) for a,b in zip(T.table(),Ev.table())])
    V=np.column_stack([doubles(A),doubles(G)/scales])
    tr=doubles(T)
    obj=tr[0]/max(abs(tr[0]))
    opt=linprog(obj,A_ub=-V,b_ub=rhs,bounds=[(-1e5,1e5)]*N+[(0,1e5)]*len(signed),method='highs',
                options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-10})
    if not opt.success:raise ArithmeticError(opt.message)
    values=[Q(v.mid().str(90,radius=False)) for v in T*arb_mat([[arb(float(x))] for x in opt.x])]
    w=base_dual()[1]
    for key,v in zip(labels,values[1:]):
        w[key]=w.get(key,0)+v
    f={}
    for (h,k,sign),v in zip(signed,values[-len(signed):]):
        f[h,k]=f.get((h,k),0)+sign*max(Q(0),v)
    return base_dual()[0]+values[0],w,{k:v for k,v in f.items() if v},40


def decode(cert):
    return (Q(cert['upper']), {k:Q(v) for k,v in cert['weights'].items()},
            {(Q(h),Q(k)):Q(c) for h,k,c in cert['finite']},cert['cut'])


def numerical_replay(cert, digits):
    with mp.workdps(digits):
        upper,weights,finite,cut=decode(cert)
        p=polynomial(upper,weights)
        margin=mp.inf
        for j in [0,2,4,8,14,26,38,40,60,90,180,10**6]:
            C=j*(j+7)
            vals=[Q(1),Q(1,3),Q(1,13),Q(1,200)] if j<1000 else []
            if C: vals += [Q(w,C) for w in [1,19,64,180,1500] if w<=C]
            for z in vals:
                zm=m(z)
                action=m(sum(a*C**k*z**n for (n,k),a in p.items()))
                for (h,k),co in finite.items():
                    # C(-h,-k) with the common u-channel denominator at u=h+k.
                    def piece(a,transfer):
                        return (1/(1+m(a)*zm)+1/(1-m(h+k)*zm))*mp.hyp2f1(-j,j+7,4,m(transfer)*zm)/2
                    action+=m(co)*(piece(h,k)-piece(k,h))
                margin=min(margin,action)
        assert margin>=0
        return dict(dps=digits,minimum_direct_slack=mp.nstr(margin,70))


def benchmark_margins(upper):
    models=read(ROOT/'results/sdp_same_spectrum_models.json')['models']
    result={}
    Z=mp.zeta(3)
    for model in models:
        if model['dimension']!=10:continue
        g0=2*Z;g3=2*Z**2
        for label,v in model['coefficients'].items():
            a,b=map(int,label.split(','))
            value=m(Q(v)/math.prod(range(a,b))**3)
            H=sum(Q(1,i**3) for i in range(1,a))+sum(Q(1,i**3) for i in range(1,b))
            g0+=value;g3+=value*(2*Z-m(H))
        r=g3/g0
        assert abs(r-m(model['wilson_60d']['g3_over_g0']))<m('1e-55')
        assert m(upper)>r
        result[model['model_id']]=dict(ratio=fmt(r),margin=fmt(m(upper)-r))
    result['VS']=dict(ratio=fmt(Z),margin=fmt(m(upper)-Z))
    return result


def charged_slices(upper, saved):
    """Price signed EFT directions; replay their all-mass/all-spin rational gravity certificates."""
    from phase2_coupled_bootstrap import exact_gravity_table,exact_lp,spectrum_wilson
    settings=(10,8,1,36,8,Q(1),False,True,True,True,11,True)
    rows,labels,cost=exact_gravity_table(*settings)
    lhs=[tuple(row[:-3])+(-row[-3],) for row in rows]
    rhs=[row[-1] for row in rows]
    samples=list(map(Q,['2.4','2.59','2.8','3','3.05','3.075','3.10','3.15','3.25','3.33','3.4','3.5','3.55','3.6','3.609']))
    requests=[('x',x) for x in samples]+[('target',x) for x in [upper,Q('1.21929'),Q('1.20206')]]
    witnesses={}
    for kind,q in requests:
        key=kind+'='+str(q)
        if saved and key in saved['witnesses']:
            raw=saved['witnesses'][key]
            vec=list(map(Q,raw['coefficients']));a=Q(raw['a'])
        elif kind=='x':
            sol=exact_lp(lhs,rhs,[v/q for v in cost]+[-1])
            vec,a=sol[:-1],sol[-1]
        else:
            # Normalize the wall (1-beta*q)g0 + beta*g3 <= B at target ratio q.
            mat=[tuple(r[:-3])+(q*r[-3]-r[-1],) for r in rows]
            sol=exact_lp(mat,[r[-3] for r in rows],cost+[0])
            beta=sol[-1]
            assert beta>0
            a=1/beta-q;vec=[v/beta for v in sol[:-1]]
        assert len(vec)==len(cost)
        charge=sum(v*w for v,w in zip(cost,vec))
        assert charge>0
        row_slack=min(sum(v*w for v,w in zip(r[:-3],vec))-a*r[-3]-r[-1] for r in rows)
        assert row_slack>=0
        witnesses[key]=dict(a=str(a),charge=str(charge),coefficients=list(map(str,vec)),
                            minimum_exact_row_slack=str(row_slack))
    def cap(x):
        return min([upper]+[Q(w['charge'])/x-Q(w['a']) for w in witnesses.values()])
    def cutoff(r):
        return min(Q(w['charge'])/(Q(w['a'])+r) for w in witnesses.values() if Q(w['a'])+r>0)
    phase2=read(ROOT/'results/phase2_lean_certs_astra.json')
    absolute=next(Q(w['upper']) for w in phase2['gravity'] if w['dimension']==10 and w['direction']==[1,0,0])
    phase5=read(ROTOR)['dimensions']['10']['extended_primal']
    Z=mp.zeta(3);g0=2*Z+m('3/16');ratio=(2*Z**2-m('3/16')*(1-2*Z))/g0
    models={'VS':(2*Z,Z),'satellite':(g0,ratio),'Phase5_finite_witness':(m(phase5['implied_g0_at_unit_G']),m(phase5['objective']))}
    for rec in read(ROOT/'results/sdp_same_spectrum_models.json')['models']:
        if rec['dimension']==10:
            w=spectrum_wilson(rec);models[rec['model_id']]=(m(w['g0']),m(w['g3_over_g0']))
    checked={}
    for tag,(x,r) in models.items():
        bound=m(cap(Q(mp.nstr(x,95))))
        assert bound>r
        checked[tag]=dict(x=fmt(x),ratio=fmt(r),upper=fmt(bound),margin=fmt(bound-r))
    thresholds={str(q):str(cutoff(q)) for name,q in requests if name=='target'}
    return dict(x='g0 M^6/(8 pi G)',r='g3 M^6/g0',formula='r <= min(U, min_i(B_i/x - a_i)), where every B_i is a positive graviton-pole charge and U is the exact degree-24 ratio certificate.',
                settings='D=10, crossing degree 8, radial degree 1, threshold 36, spin split 8, radius 1, intrinsic latitude shell, adjoint and positive improved B0, odd Taylor order 11.',
                row_count=len(rows),basis_order='Two gravity-polynomial coefficients, then nine improved B0 coefficients (ordinary, adjoint, positive), then forward crossing nulls in the indicated order.',
                forward_nulls=labels,gravity_cost_vector=list(map(str,cost)),witnesses=witnesses,
                scope='Sufficient continuum outer walls using the Phase 2 exact gravity basis. Degree 24 enters as a separate intersecting wall. A projected point below the envelope need not be feasible. Lean kernel verification of these new wall coefficients is pending.',
                x_ceiling_reference=str(absolute),x_ceiling_source='phase2_lean_certs_astra.json',
                slices={str(x):str(cap(x)) for x in samples},largest_x_at_ratio=thresholds,models=checked)


def regge_and_pole():
    eps=-m('3/16')
    def value(s,t):
        u=-s-t
        # Work through log gamma for a stable power-law check deep in the upper half-plane.
        base=-mp.exp(mp.fsum(mp.loggamma(-v)-mp.loggamma(1+v) for v in (s,t,u)))
        return base*(1-eps*s*t*u/((1+s)*(1+t)*(1+u)))
    pole=[]
    for s in [m('2/5'),-m('1/3')]:
        t=m('1e-75');u=-s-t
        err=abs(s*t*u*value(s,t)-1)
        assert err<m('1e-70')
        pole.append(fmt(err))
    slopes=[]
    for t in [-m('1/4'),-m('5/8')]:
        for power in [4,8]:
            s=mp.j*10**power
            slope=mp.log(abs(value(2*s,t)/value(s,t)))/mp.log(2)
            assert abs(slope-(2*t-2))<10**(-power)
            slopes.append(dict(t=fmt(t),imag_s=str(10**power),measured_stripped_power=fmt(slope),expected=fmt(2*t-2)))
    # A single exact elastic channel at detuning d times its positive width.
    elastic=[]
    for d in [-3,-1,0,1,3]:
        real=Q(d,1+d*d);imag=Q(1,1+d*d)
        assert real*real+imag*imag==imag
        elastic.append([d,str(real),str(imag)])
    from phase4_mixed_sdp import f_block
    first=f_block(1,'VS',10)[0]+Q(3,16)*f_block(1,'sat',10)[0]
    assert first==Q(35,32)
    return dict(first_mass_squared=1,first_scalar_residue=str(first),exact_massless_pole='The rational multiplier equals 1 on each massless divisor. The satellite difference -eps*(stu fVS)/[(1+s)(1+t)(1+u)] is regular near the origin. In particular Res_(t=0) f=-1/s² and g0=2*zeta(3)+3/16.',
                pole_test_abs_errors=pole,regge_tests=slopes,
                elastic_example=dict(partial_wave='a=r/(n-s-i r) in a normalization with Im a=|a|²; d=(n-s)/r.',exact_detuning_re_im=elastic,
                                     interpretation='Each positive tree residue admits this local unitary pole profile. The finite-width construction addresses one partial wave. The supplied meromorphic amplitude is a zero-width tree candidate; a single crossing-symmetric nonlinear completion has not been constructed.'))


def assemble(cert, saved_charged=None):
    upper,weights,finite,cut=decode(cert)
    proof={}
    boxes=certify(upper,weights,finite,cut,proof)
    assert all(proof[k].count("L")==v[0] for k,v in boxes.items())
    assert boxes==cert['boxes']
    scalar_forward=sum(v for (n,k),v in polynomial(upper,weights).items() if k==0)
    scalar_complete=scalar_forward+sum(c*(1/(1+h)-1/(1+k))/2 for (h,k),c in finite.items())
    assert scalar_complete>=0
    cert=dict(cert,scalar_gap_slack_without_finite_rows=str(scalar_forward),
        scalar_gap_slack_with_finite_rows=str(scalar_complete),
        zero_charge_gravity_multiplier='0',
        active_forward_degrees=sorted({sum(map(int,re.findall(r'\^(\d+)',l)[:2])) for l,v in weights.items() if v}),
        degree=max(sum(map(int,re.findall(r'\^(\d+)',l)[:2])) for l in weights),
        dimension=10,variables='z=1/m², C=J(J+7); weights multiply [s^a t^b] of the normalized regular crossing difference. Finite rows are [h,k,weight] for C(-h,-k).',
        sign_convention='U - (3/2-C/4) z³ + sum y_ab X_ab + sum y_hk C(-h,-k) >= 0',
        method='Exact rational Taylor kernels. Positive-transfer lower bounds use eight Taylor orders with positive omitted terms. For physical nonpositive transfers at J>=cut, use |P_J|<=1 with each coefficient sign. When needed at w<=96, use the alternating global Taylor upper (24) or lower (25) obtained by integrating the normalized Gegenbauer derivative bound. Clear strictly positive denominators. At J<cut check dyadic univariate Bernstein coefficients on 0<=z<=1. At J>=cut put W=cut*(cut+7), w=Cz. Use (w/W,W/C) for w<=W or (W/w,z) for w>=W; in the second rectangle multiply by (W/w)^deg_C. All cells use integer tensor Bernstein coefficients and dyadic subdivision.',
        subdivision_preorder=proof,tree_encoding="L = leaf; X/Y = split indicated unit coordinate at midpoint, visit lower then upper half.",
        exact_terminal_cells=sum(x[0] for x in boxes.values()),
        status='Exact rational sign proof under tree-level dispersion and crossing assumptions; Lean kernel formalization pending.',
        numerical_replays=[numerical_replay(cert,n) for n in [90,115]])
    # Reuse the same null table after deleting all finite-transfer weights.
    # Repricing its additive constant gives an independently replayable forward-only bound.
    forward_upper=Q(1220794157099,10**12)
    forward_tree={}
    try:
        forward_boxes=certify(forward_upper,weights,{},cut,forward_tree)
    except ValueError:
        # A newly searched mixed functional can have a different forward projection.
        forward_upper,weights_ref=base_dual()
        forward_tree={}
        forward_boxes=certify(forward_upper,weights_ref,{},80,forward_tree)
        forward=dict(weights={k:str(v) for k,v in weights_ref.items()},cut=80)
    else:
        forward=dict(weights_reference="exact_dual.weights",cut=cut)
    forward.update(upper=str(forward_upper),finite=[],boxes=forward_boxes,
                   subdivision_preorder=forward_tree,terminal_cells=sum(v[0] for v in forward_boxes.values()))
    models=ROOT/'results/sdp_same_spectrum_models.json'
    obs=obstruction();obs['exact_scalar_counterexample']=scalar_counterexample()
    return dict(conventions='D=10, M=1, 8*pi*G=1, f=1/(stu)+g0+g2*(s²+t²+u²)+g3*stu+..., nu normalized to unit mass; g3/g0 for VS is zeta(3).',
        input_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (DEG16,ROTOR,models)},
        working_dps=115,exact_dual=cert,exact_forward_only=forward,charged_gravity=charged_slices(upper,saved_charged),
        satellite_stress=satellite_tail(),pole_and_regge=regge_and_pole(),benchmark_margins=benchmark_margins(upper),
        impact_obstruction=obs,phase5_witness_audit=old_witness(),analytic_candidate=analytic_primal(),
        scale_mixtures='For a positive mixture of VS copies whose first poles have mass squared L>=1 and pole weights p, g0=2*zeta(3)*integral p/L³, g3=2*zeta(3)^2*integral p/L⁶. The ratio is at most zeta(3), with equality precisely when the nonzero measure is supported at L=1.',
        conclusion='The upper is a continuum outer bound. The Phase 5 finite witness violates added crossing rows. Its failure does not exclude all spectra at the same ratio. The crossing-symmetric satellite exceeds VS at tree level and has a linear trajectory; all-spin full-tower unitarity and any loop-level crossing completion remain open.',
        related_work=[dict(url='https://arxiv.org/abs/2102.08951',scope='Impact-parameter graviton-pole moment, section 3.1, equations (3.1)-(3.3), and appendix A.1.'),
         dict(url='https://doi.org/10.1103/PhysRevD.111.086034',scope='Prior closed-string deformations and uniqueness criteria.'),
         dict(url='https://arxiv.org/abs/2606.19283',scope='Prior D=10 dispersive analysis, with analytic uniqueness under additional nonlinear and spectral assumptions.')])


def plot(data):
    import matplotlib
    matplotlib.use('Agg')
    from matplotlib import pyplot as plt
    from scipy.special import jv
    colors={'ink':'#182a40','teal':'#006e68','warm':'#b05026','pale':'#ecf1f3'}
    with plt.rc_context({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,
                         'axes.spines.right':False,'axes.labelcolor':colors['ink'],'text.color':colors['ink']}):
        fig=plt.figure(figsize=(10.5,10.6),layout='constrained')
        top,middle,bottom=fig.subfigures(3,1,height_ratios=[.96,1.12,1.0])
        ax=top.subplots()
        ub=float(Q(data['exact_dual']['upper']))
        pts=[('Virasoro–Shapiro',float(mp.zeta(3)),'o',colors['ink']),
             ('Analytic satellite · tower partially checked',float(data['analytic_candidate']['ratio']),'D',colors['teal']),
             ('Multi-satellite · finite-level test',float(data['benchmark_margins']['U8_D10_K5_ratio']['ratio']),'D',colors['teal']),
             ('Phase 5 finite witness · fails degree 24',float(data['phase5_witness_audit']['ratio']),'x',colors['warm']),
             ('Continuum upper bound · exact rational',ub,'|',colors['ink'])]
        for i,(name,x,marker,col) in enumerate(pts):
            y=len(pts)-1-i
            ax.hlines(y,1.2006,x,color='#d2dcdf',lw=1)
            ax.plot(x,y,marker,color=col,ms=10,mew=2)
            ax.annotate(f'{x:.7f}',(x,y),xytext=(7,0),textcoords='offset points',va='center',color=col)
        ax.set(yticks=range(len(pts)),yticklabels=[p[0] for p in pts[::-1]],xlabel=r'$g_3/g_0$',xlim=(1.2005,1.2248),ylim=(-.55,len(pts)-.4))
        ax.set_title('D = 10  ·  Ratio bounds and candidate spectra',loc='left',fontsize=15,fontweight='bold')
        ax_env,ax_spin=middle.subplots(1,2)
        charged=data['charged_gravity']
        xs=np.linspace(2.26,float(Q(charged['x_ceiling_reference'])),900)
        envelope=np.minimum.reduce([np.full_like(xs,ub)]+[float(Q(w['charge']))/xs-float(Q(w['a'])) for w in charged['witnesses'].values()])
        ax_env.fill_between(xs,envelope,1.23,color='#efd8cc',label='Excluded by the upper walls')
        ax_env.plot(xs,envelope,color=colors['warm'],linewidth=1.5)
        for name,marker in [('VS','*'),('satellite','D')]:
            rec=charged['models'][name]
            ax_env.scatter(float(rec['x']),float(rec['ratio']),marker=marker,s=48,color=colors['teal'])
            ax_env.annotate(name,(float(rec['x']),float(rec['ratio'])),xytext=(5,-8),textcoords='offset points',fontsize=9)
        ax_env.set(xlabel=r'$g_0 M^6/(8\pi G)$',ylabel=r'$g_3 M^6/g_0$',ylim=(1.158,1.23),title='Holding the gravity coupling fixed')
        ax_env.legend(loc='lower left',frameon=False,fontsize=8)
        ns=np.arange(1,501)
        max_spin=2*ns-2
        low=2*np.floor((np.sqrt(49+8*ns/3)-7)/4)
        ax_spin.fill_between(ns,0,max_spin,color='#e4e7ea',label='Remaining proof gap')
        ax_spin.fill_between(ns,0,np.where(ns<=80,max_spin,low),color='#68b7ab',label='Proved nonnegative')
        ax_spin.fill_between(ns,np.maximum(0,max_spin-24),max_spin,color='#68b7ab')
        for n in [100,200,500]:
            ax_spin.vlines(n,0,2*n-2,colors=colors['teal'],linewidth=1.6)
        ax_spin.set(xlabel='Mass level n',ylabel='Even spin J',title='Satellite residue signs',xlim=(1,505),ylim=(0,1010))
        ax_spin.legend(loc='upper left',frameon=False,fontsize=8)
        ax_spin.text(.99,.03,'All spins checked at 100, 200, 500',transform=ax_spin.transAxes,ha='right',fontsize=8)
        ax,ax_residual=bottom.subplots(1,2);r=data['impact_obstruction']['phase5_example']
        b=np.linspace(.001,42,700)
        phi=sum(float(Q(v))*48*jv(3,b*np.sqrt(float(Q(q))))/(b*np.sqrt(float(Q(q))))**3 for q,v in zip(r['q'],r['signed_mass']))
        ax.axhline(0,color=colors['ink'],lw=.8)
        ax.plot(b,1e3*phi,color=colors['ink'],lw=1.4)
        ax.fill_between(b,1e3*phi,0,where=phi<0,color='#e7b5a0')
        ax.set(xlabel='Impact parameter  bM',ylabel=r'$10^3\,\Phi(b)$',title='Pole-neutral Phase 5 dual')
        ax=ax_residual;rows=data['phase5_witness_audit']['forward_nulls']
        xx=list(map(int,rows));yy=[float(v['relative_to_sum_of_absolute_contributions']) for v in rows.values()]
        yy=np.array(yy)*100
        ax.plot(xx,yy,'o-',color=colors['warm'],ms=5,lw=1.3)
        ax.annotate('31.5%',(xx[-1],yy[-1]),xytext=(-7,3),textcoords='offset points',ha='right')
        ax.set(xticks=xx,xlabel='Crossing degree',ylabel='Largest relative null residual (%)',title='Testing the Phase 5 witness',ylim=(-2,35))
        fig.savefig(FIG,dpi=220,bbox_inches='tight',facecolor='white')
        plt.close(fig)


def propose_arb(rounds=5):
    """Exchange continuous low-spin minima and replay each proposal over the full UV domain."""
    points=[]
    best=None
    seed,initial=base_dual()
    sites=[*range(0,66,2),74,84,100,200,400,600,850,1000,1200,1600,2200,3500,8000,10**6]
    for iteration in range(rounds):
        u,w,f,cut=high_precision_proposal(24,points)
        for j in sites:
            raw=combined_polynomial(u,w,f,j if j<cut else None)
            scale=min(Q(1),Q(2000,max(1,j*(j+7))))
            uni={}
            for (n,k),v in raw.items():
                uni[n,0]=uni.get((n,0),0)+v*(j*(j+7))**k*scale**n
            net=[a[0] for a in bernstein(uni)]
            for x in stationary([b-a for a,b in zip(net,net[1:])]):
                if sum(v*Q(str(x))**n for (n,_),v in uni.items())<0:
                    points.append((j,x*float(scale)))
        # A small even crossing-null coefficient protects the large-impact region.
        for mix in [Q(1),Q(1,2),Q(1,4)]:
            ww={k:initial.get(k,0)+mix*(v-initial.get(k,0)) for k,v in w.items()}
            ff={k:mix*v for k,v in f.items()}
            ww['s^0t^12-s^12t^0']+=Q(1,10**7)
            top=math.ceil((seed if best is None else best[0])*10**9)-1
            low=math.floor((seed+mix*(u-seed))*10**9)-2
            if low>=top:continue
            try:certify(Q(top,10**9),ww,ff,cut)
            except ValueError:continue
            while top-low>1:
                mid=(low+top)//2
                try:certify(Q(mid,10**9),ww,ff,cut)
                except ValueError:low=mid
                else:top=mid
            upper=Q(top,10**9)
            ww={k:v for k,v in ww.items() if v}
            best=(upper,ww,ff,cut,certify(upper,ww,ff,cut))
        print("Arb proposal",iteration+1,mp.nstr(m(u),14),"continuum",str(best[0]) if best else None,flush=True)
    return best


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify',action='store_true',help='Rebuild every certificate and diagnostic against the archived result.')
    parser.add_argument('--search',choices=['scipy','arb'],help='Generate and exactly test fresh LP proposals. The Arb backend requires python-flint.')
    parser.add_argument('--candidate',type=Path,help='Rational proposal to verify and export in place of the archived coefficients.')
    args=parser.parse_args()
    if sum(map(bool,(args.verify,args.candidate,args.search)))>1:parser.error('Choose one input mode.')
    mp.mp.dps=115
    saved=read(RESULT) if RESULT.exists() else None
    if args.candidate:
        source=read(args.candidate)
    elif saved and not args.search:
        source=saved['exact_dual']
    else:
        proposal_row=propose_arb() if args.search=="arb" else exchange_search()
        if proposal_row is None:raise ArithmeticError('No continuum-positive proposal')
        upper,weights,finite,cut,boxes=proposal_row
        source=dict(upper=str(upper),weights={k:str(v) for k,v in weights.items()},
                    finite=[[str(h),str(k),str(v)] for (h,k),v in finite.items()],cut=cut,boxes=boxes)
    if saved and args.search and Q(source['upper'])>=Q(saved['exact_dual']['upper']):
        source=saved['exact_dual']
    data=assemble({key:source[key] for key in ('upper','weights','finite','cut','boxes')},(saved or {}).get('charged_gravity'))
    if args.verify:
        assert saved==data,'Export differs from independent replay'
        assert FIG.read_bytes()[:8]==b'\x89PNG\r\n\x1a\n'
    else:
        plot(data)
        RESULT.write_text(json.dumps(data,indent=2)+'\n')
    print(f"Verified D=10 upper {data['exact_dual']['upper']}, {data['exact_dual']['exact_terminal_cells']} Bernstein cells, "
          f"{len(data['charged_gravity']['witnesses'])} charged walls, {len(data['analytic_candidate']['all_level_daughters'])} top trajectories, "
          "the low-spin tail, and exact projections at n=100, 200, 500.")


if __name__=='__main__':
    run()
