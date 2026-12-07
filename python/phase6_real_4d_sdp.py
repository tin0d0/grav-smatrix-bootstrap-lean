"""Non-supersymmetric helicity moments in four dimensions; python ... [--verify].

Units are M=1 and 8 pi G=1 for the projective scattering problem. Observable
matching restores dimensions. The positive heavy arcs are leading-order or
explicitly IR-subtracted quantities. See the hypotheses attached to each wall.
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
import sympy as sp
from scipy.optimize import linprog
from scipy.special import eval_jacobi

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results/phase6_real_4d_bounds.json'
CERT = ROOT / 'results/phase6_lean_certs.json'
FIG = ROOT / 'plots/phase6_real_universe_islands.png'
PAPERS = {k:'https://arxiv.org/abs/'+v for k,v in {
    'gravity_arcs':'2201.06602','coupled_photon_graviton_arcs':'2510.12138', 'gravity_residues_and_strings':'2103.12728','crossed_gravity':'2201.07177','PVLAS':'2005.12913',
    'photon_gravity_arcs':'2203.08164', 'photon_graviton_vertex':'1202.4502', 'mixed_spectral_crossing':'2101.01191',
    'tidal_response':'2502.20185','ringdown':'1808.08962','LUXE':'2102.02032',
    'IXPE_transfer':'2605.02541'}.items()}


def dec(x):
    return mp.nstr(x,67)


def mpq(x):
    x=Q(x)
    return mp.mpf(x.numerator)/x.denominator


def wigner(j,a,b,y):
    """Real small-d convention for nonnegative a >= |b|, y=sin²(theta/2)."""
    if j<a:return mp.mpf(0)
    p,a0,b0=j-a,a-b,a+b
    factor=(-1)**(a-b)*mp.sqrt(mp.factorial(j+a)*mp.factorial(j-a)/
                                (mp.factorial(j+b)*mp.factorial(j-b)))
    return (factor*mp.power(y,mp.mpf(a0)/2)*mp.power(1-y,mp.mpf(b0)/2)
            *mp.binomial(p+a0,p)*mp.hyp2f1(-p,p+a0+b0+1,a0+1,y,zeroprec=mp.mp.prec+10))


@lru_cache(None)
def angular_coeff(j,h,i):
    return Q(math.prod((j-h-n)*(j+h+1+n) for n in range(i)),math.factorial(i)**2)


def taylor_atom(j,h,k):
    """Coefficient of S^(k-i) T^i in massive MHV exchange, with z^k removed."""
    if h==0:return [angular_coeff(j,0,i) for i in range(k+1)]
    return [sum((-1)**(k-n)*math.comb(k-n,i-n)*angular_coeff(j,4,n)
                for n in range(i+1)) for i in range(k+1)]


def gravity_atom(j,h,z,K):
    C=j*(j+1)
    row=[Q(1)]
    for k in range(2,K+1):
        a=taylor_atom(j,h,k)
        # Odd Taylor coefficients about T=-S/2 must vanish by T<->U crossing.
        for i in range(1,k+1,2):
            row.append(z**k*sum(math.comb(n,i)*Q(-1,2)**(n-i)*a[n]
                                for n in range(i,k+1)))
    x=(1 if h==0 else -1)*z
    r=(-C if h==0 else 21-C)*z
    return row,[x,z*z,r,z*z*(C if h==0 else 22-C)]


def exact_certificates():
    J,z,h,t=sp.symbols('J z h t',real=True)
    C=J*(J+1)
    records=[]
    def record(name,claim,checks,**kw):
        for a,b in checks:
            assert sp.cancel(a-b)==0,(name,a,b)
        records.append(dict(id=name,claim=claim,identities=[[str(a),str(b)] for a,b in checks],**kw))
    # In the opposite-helicity channel shift J=4+h, h>=0.
    record('gravity_cubic','2r+x <= E[z] <= 1',[
        (z-2*(-C*z)-z,2*C*z),
        ((z-2*(21-C)*z+z).subs(J,4+h),2*h*(h+9)*z)],
        definitions='x=M²g5/g4, r=(2πG) M² (alpha3²+alpha3tilde²)/g4, z=M²/m²',
        positive_generators=['z','1-z','J','J+1','h=J-4','h+9'],
        arcs='B4 derivative and B5 forward (2.32,2.33,2.35,2.41), pure-gravity low-energy poles.')
    record('gravity_moment','x²<=y<=1; 2r+x<=sqrt(y)',[
        ((z-t)**2,z*z-2*t*z+t*t),((1-z)*(1+z),1-z*z)],
        definitions='y=M⁴g6/g4. E[z]^2<=E[z^2] by averaging the displayed square with t=E[z]. |x|<=E[z].')
    u,v,p,q=sp.symbols('u v p q',real=True)
    # U and V are the squared self-dual and anti-self-dual Weyl tensors.
    # On a vacuum external state A=R.R=U+V and B=R.*R=i(U-V).
    U,V,c1,c2,odd=sp.symbols('U V c1 c2 odd',real=True)
    A=U+V;B=sp.I*(U-V)
    quartic=sp.Poly(c1*A**2+c2*B**2+2*odd*A*B,U,V)
    record('gravity_polarization','|ghat4|<=g4; for a real polarization test (p,q), the reconstructed 2x2 matrix is PSD.',[
        (((u*u+v*v)+(u*u-v*v))*p*p+4*u*v*p*q+((u*u+v*v)-(u*u-v*v))*q*q,
         2*(u*p+v*q)**2),
        (quartic.coeff_monomial(U**2),c1-c2+2*sp.I*odd),
        (quartic.coeff_monomial(U*V),2*(c1+c2)),
        (quartic.coeff_monomial(V**2),c1-c2-2*sp.I*odd)],
        extra_positive='Opposite-helicity intensity multiplies p²+q². a=u+iv is the same-helicity coupling.',
        convention='g4/(8πG)=c1+c2, ghat4/(8πG)=c1-c2+i c3 in amplitude coordinates; c3²<=4c1c2.',
        action_dictionary='For action [c1 A²+c2 B²+2 odd A B]/4 and B=i(U-V), c3=2 odd, so odd²<=c1 c2. Reversing orientation conjugates the amplitude. The odd coefficient in 2201.06602 (2.9) carries a factor 2 relative to the dictionary printed in (2.11).')
    for name,sign,bound,lam in [('upper',1,Q(6),Q(1)),('lower',-1,Q(90,11),Q(1,22))]:
        branches=[]
        for helicity,null,val,low in [(0,C*(C-6),C,0),(4,C*C-50*C+596,22-C,4)]:
            poly=sp.factor(bound+lam*null-sign*val)
            # All low integral spins explicit; at J>=8 every shifted coefficient is nonnegative.
            coeff=sp.Poly(poly.subs(J,8+h),h).all_coeffs()
            low_vals=[(j,str(poly.subs(J,j))) for j in range(low,8,2 if helicity==0 else 1)]
            assert all(a>=0 for a in coeff) and all(Q(v)>=0 for _,v in low_vals)
            branches.append(dict(helicity=helicity,polynomial=str(poly),low=low_vals,
                                 at_J_8_plus_h_coeff_desc=list(map(str,coeff))))
        records.append(dict(id='gravity_g6prime_'+name,coefficient=str(lam),bound=str(bound),
            claim=f'{sign} g6prime <= ({bound}) g6',branches=branches,arc='Eq (2.43b)'))
    # Crossed left cut pairs gamma-g with g-gamma, not with the right-cut block.
    record('mixed_fourth_arc','4 |C_gamma_gamma_to_gg| <= tau C_gamma4 + C_g4/tau + 2 C_gamma_g_elastic, tau>0',[
        ((t*u-v)**2,t*t*u*u-2*t*u*v+v*v),((p-q)**2,p*p-2*p*q+q*q)],
        prescription='Real transverse polarization, crossing-compatible transport, pole/IR-subtracted fourth Taylor coefficient. Right and crossed absorptive Gram forms; add t times the second square to the first and divide by t=tau. Apply to each real and imaginary component with either sign. The two crossed diagonal orderings are equal by rotation with polarizations transported.',
        weights='Positive common fourth-arc measure. Includes gg, gamma gamma and gamma g. Mixed contact terms may vary independently of the dimension-six RF² coefficient.')
    # Screened *moment hypothesis*, explicitly not an unregulated QED+GR theorem.
    a=Q(1,4);K=a/(1+a)+1/(1-a)**2
    assert K==Q(89,45)
    record('em_screened_DH','g2 + 1/[Mp²(mu²+1/4)] + beta²/Mp² <= (89/45)[g2+1/(Mp² mu²)]',[
        (1-(p-q)/(1-q),(1-p)/(1-q)),
        (sp.Rational(1,5)-q/(1+q),(1-4*q)/(5*(1+q))),
        (sp.Rational(16,9)-1/(1-q)**2,(1-4*q)*(7-4*q)/(9*(1-q)**2))],
        hypothesis='M=1; at u=0,-1/4 the Ig identities of 2203.08164 (3.5,3.10) hold with the pole replaced by 1/[Mp²(mu²-u)], the same positive heavy kernels and zero additional subtraction. No claim that massive-gravity exchange realizes this hypothesis.',
        proof='For y=1/(4m²), 0<=y<=1/4. Same-helicity kernel relative to its forward value is (d00-y)/(1-y)<=1. Opposite-helicity kernel is y/(1+y)+d22/(1-y)^2<=89/45 by Wigner unitarity. All spin parities. Integrate against the two positive measures.',
        rational_weights=['89/45','-1'],transfers=['0','-1/4'])
    records.append(dict(id='em_screened_F4',claim='g2+1/(Mp²mu²)>=|f2|, 16 a1=g2+f2, 16 a2=g2-f2',
        weights=['1','1','1','-1'],hypothesis='Previous forward Ig hypothesis and ordinary forward If identity.',
        proof='Forward Ig assigns 1 to each diagonal intensity, If assigns +1 or -1 to the two same-helicity parity sectors and 0 to opposite helicities. Both duals have entries in {0,1,2}.'))
    records.append(dict(id='gravity_cubic_polarization',claim='r+abs(ghat4)/g4<=1',
        proof='From the B4 derivative r<=E[1_opposite z]<=weight_opposite. The all-plus forward amplitude obeys abs(ghat4)/g4<=weight_same by the triangle inequality on squared same-helicity couplings.'))
    records.append(dict(id='screened_mixed_fourth_arc',claim='4 abs(T) <= tau A2_gamma/M^4 + A4_g/tau + 2 A4_gamma_g',
        hypothesis='The mixed fourth-arc assumptions and a finite forward second photon moment A2_gamma, including its explicit IR subtraction, with the same positive heavy density above M.',
        proof='A4_gamma<=A2_gamma/M^4 by m>=M. Substitute into the mixed fourth-order Gram certificate. A fourth-order mixed amplitude contains additional independent contact operators.'))
    return records


@lru_cache(None)
def flip_coeff(j,k,i):
    # d4,-4 / sin^8(theta/2)=P_(J-4)^(8,0). Expand both propagators.
    c=[Q(math.comb(j+4,8+a)*math.comb(j+4+a,a)) if a<=j-4 else Q(0) for a in range(i+1)]
    return (-1)**j*(c[i]+sum((-1)**(k-a)*math.comb(k-a,i-a)*c[a] for a in range(i+1)))


def helicity_nulls(j,h,z,K):
    rows=[]
    for k in range(2,K+1):
        b=taylor_atom(j,h,k)
        for i in range(k-1):
            # The subtracted crossed amplitude determines c_{k,i} when its
            # s degree k-i >= 2. Crossing identifies it with b_{k,k-i}.
            rows.append(z**k*(b[k-i]-(flip_coeff(j,k,i) if h==4 else 0)))
    return rows


def check_helicity_polynomials():
    count=0
    for h in (0,4):
        for j in range(h,25,1 if h else 2):
            z=Q(7,13);K=6;c=j*(j+1)
            row,vals=gravity_atom(j,h,z,K)
            extra=[z**k*(taylor_atom(j,h,k)[k-i]-(flip_coeff(j,k,i) if h else 0))
                   for k in range(4,K+1) for i in range(k-3)]
            expected=row+extra+[-vals[2]]
            coeff=[z**k*sum(v*c**n for n,v in enumerate(pp)) for k,pp in null_polys(h,K,j%2)]
            assert coeff==expected
            if h:
                # Direct evaluation of d4,-4 versus its reduced Taylor series.
                y=mpq(Q(1,7))
                jac=sum((-y)**i*math.comb(j+4,8+i)*math.comb(j+4+i,i) for i in range(j-3))
                assert abs(wigner(j,4,-4,y)/y**4-jac)<mp.mpf('1e-110')
            count+=len(coeff)
    return count


def gravity_lp(K,helicity_crossing=False):
    """Finite-support primal hull. The independently proved walls hold off grid."""
    grid=[Q(i,24) for i in range(1,25)]+[Q(1,100),Q(1,1000)]
    sites=[(h,j,z) for h in [0,4] for j in (range(0,28,2) if h==0 else range(4,28)) for z in grid]
    atoms=[gravity_atom(j,h,z,K) for h,j,z in sites]
    if helicity_crossing:
        for (h,j,z),(row,_) in zip(sites,atoms):row.extend(helicity_nulls(j,h,z,K))
    B=np.array([q[0] for q in atoms],float).T
    W=np.array([q[1] for q in atoms],float).T
    # Column scaling and row equilibration keep high-J moments resolvable.
    mag=np.maximum(1,np.max(abs(B),axis=0));A=B/mag
    norm=np.max(abs(A),axis=1);A/=norm[:,None]
    b=np.zeros(len(A));b[0]=1/norm[0]
    obj=W/mag
    result={}
    for x,y,name in [(0,2,'g5_cubic'),(0,1,'g5_g6')]:
        hull=[]
        for angle in np.arange(0,360,7.5):
            a,beta=np.cos(np.deg2rad(angle)),np.sin(np.deg2rad(angle))
            fit=linprog(-a*obj[x]-beta*obj[y],A_eq=A,b_eq=b,A_ub=-obj[[2]],b_ub=[0],
                        bounds=(0,None),method='highs')
            if not fit.success:raise ArithmeticError(fit.message)
            w=fit.x/mag;index=np.flatnonzero(w>0)
            coords=W@w
            hull.append(dict(angle=float(angle),xy=[float(coords[x]),float(coords[y])],
                             scaled_residual=float(np.max(abs(A@fit.x-b))),
                             atom_indices=index.tolist(),atom_weights=w[index].tolist()))
        result[name]=hull
    return dict(degree=K,helicity_crossing=helicity_crossing,number_equalities=len(B),sites=[[h,j,str(z)] for h,j,z in sites],hulls=result,
        scope='Finite mass/spin support, with r>=0, matching MHV crossing through degree K. Numerical primal projection. Exact all-spectrum outer inequalities are separately listed.')


def model_points():
    Z=mp.zeta(3);Z5=mp.zeta(5)
    # t-axis of the regular MHV amplitude at su=0, gamma0=gamma2=0.
    models=[]
    for name,n,v in [('Type II',0,0),('Heterotic',1,1),('Bosonic, tachyon subtracted',2,3)]:
        g4=2*Z+v;g5=-v;g6=2*Z5+v
        r=mp.mpf(n==2)/g4
        models.append(dict(name=name,x=dec(g5/g4),y=dec(g6/g4),r=dec(r),g4=dec(g4),ghat4_over_8piG_after_all_tachyon_subtractions=str(int(n==2)),
             note='M=1, 8 pi G=1. All first-level massive states retained. The bosonic reference has its tachyon pole removed per Eq (B3).'))
        # Direct regular part on this axis; subtract rational pole analytically.
        def regular(t):return -(mp.digamma(1-t)+mp.digamma(1+t)+2*mp.euler)/t**2+v/(1+t)
        t=mp.mpf('1e-24')
        assert abs((regular(t)+regular(-t))/2-g4)<mp.mpf('1e-44')
        assert abs((regular(t)-regular(-t))/(2*t)-g5)<mp.mpf('1e-44')
    # Table 1, in units G^2 per real scalar, Majorana fermion or massive vector, M=2m.
    tab={0:('16/1575','64/10395','192/35035'),1:('58/1575','944/51975','32/1911'),
         2:('248/1575','848/17325','258304/4729725')}
    def mixture(name,species,note):
        gap=min(m for m,_,_ in species)
        v=[sum(mpq(tab[s][k])*n*(gap/m)**(4+2*k) for m,s,n in species) for k in range(3)]
        models.append(dict(name=name,x=dec(v[1]/v[0]),y=dec(v[2]/v[0]),r='0',note=note))
    mixture('Electron loop',[(mp.mpf(1),1,2)],'Massive Dirac threshold alone. The square of a loop-induced cubic coupling is beyond this loop order.')
    masses=[('0.010',1,1),(mp.sqrt(mp.mpf('0.010')**2+mp.mpf('0.0000753')),1,1),
            (mp.sqrt(mp.mpf('0.010')**2+mp.mpf('0.00250')),1,1)]
    masses += [(v,1,2) for v in ['510999','1.05658e8','1.77686e9']]
    masses += [(v,1,6) for v in ['2.16e6','4.67e6','9.3e7','1.27e9','4.18e9','1.727e11']]
    masses += [('8.038e10',2,2),('9.119e10',2,1),('1.252e11',0,1)]
    mixture('SM massive thresholds (illustrative)',[(mp.mpf(v),s,n) for v,s,n in masses],
            'Free massive, minimally coupled one-loop fields with illustrative normal-order Majorana masses m1=0.010 eV; M=2m1. Light photon, gluon and graviton cuts excluded. Quarks treated perturbatively. This is not an all-SM infrared amplitude.')
    for row in models:
        x,y,r=map(mp.mpf,(row['x'],row['y'],row['r']))
        assert x*x<y<=1 and 2*r+x<mp.sqrt(y)
    return models


def em_kernels(j,v):
    """Dimensionless heavy blocks, m^4 times HMRV Eq (3.10), v=u/m²."""
    C=j*(j+1)
    def F(a):
        if j<2:return 0.
        # 2F1(2-J,J+3;a;-v) from a Jacobi polynomial.
        return eval_jacobi(j-2,a-1,5-a,1+2*v)/math.comb(j+a-3,a-1)
    P=eval_jacobi(j,0,0,1+2*v)
    f1=(v+P)/(1+v)
    f2=v/(v-1)+F(1)
    ff=C*v**3/(v*v-1)-v*v*(3*v+4)/(2*(1+v)**2)+(v+2)*P/(2*(1+v)**2)
    hh=math.sqrt(max(0,C*(C-2)))*(2*v**3+v*(v*v+v-2)*F(3))/(8*(1-v*v))
    n1=C*v*v/(1+v)+v*(1-P)/(1+v)**2
    n2=C*v*v/(v-1)+v*(1-7*v+(v-1)*F(1))/(v-1)
    b1=C*v*v/(4*(1-v))
    b2=v*v*(7*v+8)/(4*(v+1)**2)-C*v*v/(4*(v+1))
    b3=C*(C-2)*v*v*(v+2)*F(5)/(96*(1+v)**2)
    left=np.array([f1,ff,0,n1,b1])
    right=np.array([f2,0,0,n2,b2+b3])
    off=np.array([0,0,2*hh,0,0])
    odd=right.copy();odd[-1]-=2*b3
    negative=left.copy();negative[1]*=-1
    return left,right,off,negative,odd


def photon_sdp():
    """Regulated-by-sampling diagnostic with the actual massless pole retained."""
    us=-np.array([1/16,1/4,9/16])
    masses=[1,1.4,2,4,9,36,144,1024]
    spins=list(range(0,20))+[24,32,48,64,96,128,256]
    single=[];diag1=[];diag2=[];off=[]
    for j in spins:
        for m2 in masses:
            cols=[np.concatenate(v) for v in zip(*(em_kernels(j,u/m2) for u in us))]
            left,right,cross,minus,odd=cols
            if j==0:single.extend([left,minus])
            elif j%2:
                if j>=3:single.append(odd)
            else:
                diag1.append(left);diag2.append(right);off.append(cross);single.append(minus)
    L,R,H,S=[np.array(v).T for v in (diag1,diag2,off,single)]
    # Common positive rescaling per Gram block preserves its PSD cone.
    scale=np.maximum(1,np.maximum.reduce([np.max(abs(m),axis=0) for m in [L,R,H]]))
    L=L/scale;R=R/scale;H=H/scale;S=S/np.maximum(1,np.max(abs(S),axis=0))
    a=cp.Variable(L.shape[1]);b=cp.Variable(R.shape[1]);c=cp.Variable(H.shape[1])
    sw=cp.Variable(S.shape[1],nonneg=True)
    g=cp.Variable();f=cp.Variable();f3=cp.Variable();h3=cp.Variable()
    beta=cp.Parameter();square=cp.Parameter(nonneg=True)
    # A determinant for each parity-even block, plus independent odd and negative-parity sectors.
    cone=cp.SOC(a+b,cp.vstack([a-b,2*c]),axis=0)
    low=cp.hstack([v for u in us for v in
        [-1/u+g-4*square*u, f-5*square*u-f3*u/2, beta-h3*u/2, 0, square*u]])
    high=L@a+R@b+H@c+S@sw
    alpha_em=mp.mpf('0.0072973525643')
    qed_beta=-alpha_em/(90*mp.pi)  # M=2m, square matched to the three-point vertex
    rows=[]
    for bv in [-1.,float(qed_beta),0.,1.]:
        beta.value=bv;square.value=bv*bv
        # Minimum included spectral intensity at fixed g2=0 is a well-conditioned
        # feasibility test. Unconstrained pole fits can escape along large-b rays.
        prob=cp.Problem(cp.Minimize(cp.sum(a+b)+cp.sum(sw)),[cone,low==high,g==0])
        prob.solve(solver='CLARABEL',max_iter=450)
        row=dict(beta=bv,g2=0,status=prob.status)
        if a.value is not None:
            residue=max(abs(high.value-low.value))
            mineig=min((a.value+b.value-np.hypot(a.value-b.value,2*c.value))/2)
            row.update(max_row_residual=float(residue),min_block_eigenvalue=float(mineig),f2=float(f.value))
        rows.append(row)
    return dict(transfers=us.tolist(),masses_squared=masses,spins=spins,
        gram_blocks=len(diag1),scalar_rays=len(single),slices=rows,
        scope='Five improved photon arcs at each negative transfer, Mp=M=1 in this numerical slice. A finite dictionary and three transfer points do not certify the continuum. The beta equal to the electron value tests its cubic coordinate only; the real electron has nonzero g2 and Mp/M is enormous.')


def em_ray(j,mass,kind,k,us,exact):
    """Rational rank-one rays. k parameterizes sqrt(C(C-2))*c2/c1 = k*C."""
    C=j*(j+1)
    col=[]
    for u in us:
        v=u/mass
        if exact:
            def hyper(j,h,a):
                n=j-h
                if n<0:return Q(0)
                term=total=Q(1)
                for i in range(n):
                    term*=Q((n-i)*(j+h+1+i),(a+i)*(1+i))*v;total+=term
                return total
            P=hyper(j,0,1);F1=hyper(j,2,1);F3=hyper(j,2,3);F5=hyper(j,2,5)
            left=[(v+P)/(1+v),C*v**3/(v*v-1)-v*v*(3*v+4)/(2*(1+v)**2)+(v+2)*P/(2*(1+v)**2),
                  0,C*v*v/(1+v)+v*(1-P)/(1+v)**2,C*v*v/(4*(1-v))]
            b2=v*v*(7*v+8)/(4*(1+v)**2)-C*v*v/(4*(1+v))
            b3=C*(C-2)*v*v*(v+2)*F5/(96*(1+v)**2)
            right=[v/(v-1)+F1,0,0,C*v*v/(v-1)+v*(1-7*v+(v-1)*F1)/(v-1),b2+b3]
            mix=C*k*(2*v**3+v*(v*v+v-2)*F3)/(4*(1-v*v))
            minus=list(left);minus[1]*=-1
            odd=list(right);odd[-1]-=2*b3
        else:
            left,right,off,minus,odd=em_kernels(j,float(v))
            mix=float(k)*C/(math.sqrt(C*(C-2)) if j>=2 else 1)*off[2]
        if kind=='ray':
            ratio=k*k*Q(C,C-2)
            col.extend([a+ratio*b+(mix if i==2 else 0) for i,(a,b) in enumerate(zip(left,right))])
        else:col.extend({'same':left,'opposite':right,'odd':odd,'minus':minus}[kind])
    return col


def em_witnesses(previous=None):
    us=[-Q(1,16),-Q(1,4),-Q(9,16)]
    def column(tag,exact):
        j,mass,kind,k=tag
        if kind.startswith('nuisance'):
            channel,sign=map(int,kind.split('_')[1:])
            # Transfer-dependent f3 or h3 is free.
            return [sign*u/2 if i==channel else 0 for u in us for i in range(5)]
        return em_ray(j,Q(mass),kind,Q(k),us,exact)
    def rhs(b,f,g):
        return [t for u in us for t in [-1/u+g-4*b*b*u,f-5*b*b*u,b,0,b*b*u]]
    if previous is not None:
        for rec in previous:
            b,f,g=map(Q,[rec['beta'],rec['f2'],rec['g2']])
            a=sp.Matrix([column(tag,True) for tag in rec['support']]).T
            w=sp.Matrix([sp.Rational(q) for q in rec['weights']]);target=sp.Matrix(rhs(b,f,g))
            assert min(w)>=0 and a*w==target
        return previous
    tags=[]
    for j in [*range(19),24,32,48,64,96]:
        for mass in ['1','2','4','9','36','144']:
            names=['same','minus'] if j==0 else (['odd'] if j>=3 and j%2 else [])
            if j>=2 and j%2==0:names+=['same','minus','opposite']
            tags.extend((j,mass,name,'0') for name in names)
            if j>=2 and j%2==0:tags.extend((j,mass,'ray',str(k)) for k in [-2,-1,Q(-1,2),Q(1,2),1,2])
    tags.extend((0,'1',f'nuisance_{i}_{sgn}','0') for i in [1,2] for sgn in [-1,1])
    mat=np.array([column(tag,False) for tag in tags],float).T
    scale=np.maximum(1,np.max(abs(mat),axis=0));a=mat/scale
    result=[]
    alpha=Q('0.0072973525643')
    # Physical mass ratio uses rounded constants as inputs. In units M=1,
    # g2'=Mp² M² g2, f2'=Mp² M² f2, beta'=M² beta in the five arcs.
    # Extremely large g2' is tested by splitting off a positive pure contact
    # spectrum, then using an exact moderate-size basis for the pole correction.
    tab_beta=Q(str(mp.nstr(-mpq(alpha)/(180*mp.pi),65)))
    for b0,f0,g0 in [(Q(0),Q(0),Q(0)),(Q(1),Q(0),Q(0)),(Q(-1),Q(0),Q(0)),
                     (tab_beta,Q(-3,11),Q(1)),(2*tab_beta,Q(-3,11),Q(1))]:
        target=rhs(b0,f0,g0);out=linprog(np.ones(len(tags)),A_eq=a,b_eq=np.array(target,float),bounds=(0,None))
        if not out.success:raise ArithmeticError(out.message)
        ids=np.flatnonzero(out.x>1e-11)
        matrix=sp.Matrix([column(tags[i],True) for i in ids]).T
        sol=next(iter(sp.linsolve((matrix,sp.Matrix(target)))))
        assert min(sol)>=0
        result.append(dict(beta=str(b0),f2=str(f0),g2=str(g0),support=[tags[i] for i in ids],weights=list(map(str,sol)),
            scope='Exact rational solution to all 15 selected unscreened photon equations. Finite positive spectral Gram rays at these transfers only.'))
    references=result[-2:]
    inv_pi=Q(str(mp.nstr(1/mp.pi,65)))
    mass_ratio=Q('2.435e21')/(2*Q('0.51099895'))  # reduced Planck mass in MeV / pair threshold
    gt=Q(176,45)*alpha**2*mass_ratio**2-Q(22,45)*alpha*inv_pi
    ft=-Q(16,15)*alpha**2*mass_ratio**2
    dg=gt-1;df=ft+Q(3,11)
    assert dg>abs(df)
    # At m²=1, J=0 the two parity rays shift Ig by dg and If by df(1-3u/2).
    # A free f3 column exactly cancels the linear part at all transfers.
    extra=[(0,'1','same','0'),(0,'1','minus','0'),(0,'1',f'nuisance_1_{1 if df>0 else -1}','0')]
    weights=[(dg+df)/2,(dg-df)/2,3*abs(df)]
    for ref,source in zip(references,['HMRV Table (3.60)','Three-point matched magnitude, negative sign chosen for the witness']):
        result.append(dict(beta=ref['beta'],f2=str(ft),g2=str(gt),support=ref['support']+extra,
            weights=ref['weights']+list(map(str,weights)),beta_source=source,
            scope='Rounded electron inputs. All 15 selected unscreened photon-gravity arc equations replay exactly. Uses the HMRV alpha*G term in g2; pure gravity loops omitted. M=2m_e and reduced Mp=2.435e21 MeV. This is a finite moment witness.'))
    return em_witnesses(result)


def photon_graviton_factorization():
    """Match magnitudes by the nonlocal s-channel pole of the ++-- amplitude."""
    s,t,mp_reduced,b=sp.symbols('s t Mp beta',nonzero=True,real=True)
    u=-s-t
    # HMRV (2.12), after removing [12]^2 <34>^2 from the full amplitude.
    reduced=b**2*(4*s*t*u-sp.Rational(2,3)*s**3)/(mp_reduced**2*s**2)
    residue=sp.cancel(s*reduced).subs(s,0)
    assert sp.simplify(residue+4*b**2*t**2/mp_reduced**2)==0
    # Generic complex factorization kinematics: p1+p2=P, p3+p4=-P.
    # Bastianelli et al. (3.4): each vertex contributes kappa*beta_local
    # times two squared spinor brackets. The phase of the propagator drops
    # out of the squared matching coefficient.
    a=sp.symbols('a')
    A=sp.Matrix([1,0]); B=sp.Matrix([0,1]); C=sp.Matrix([a,t])
    l1=l2=A; r1=A; r2=B; lp=A; rp=A+B
    l3=C; l4=-A-C; r3=r4=rp
    def bracket(p,q):
        return sp.det(sp.Matrix.hstack(p,q))
    assert l1*r1.T+l2*r2.T+l3*r3.T+l4*r4.T==sp.zeros(2)
    product=(bracket(rp,r1)*bracket(rp,r2)*bracket(lp,l3)*bracket(lp,l4))**2
    prefactor=(bracket(r1,r2)*bracket(l3,l4))**2
    transfer=bracket(l1,l3)*bracket(r3,r1)
    assert sp.cancel(product/prefactor-transfer**2)==0 and transfer**2==t**2
    return dict(arc_residue='-4 beta_arc^2 t^2/Mp^2 after stripping [12]^2 <34>^2',
        vertex='|A3| coefficient = kappa |beta_loc|, kappa=2/Mp',
        result='beta_arc^2 = beta_loc^2. The squared pole fixes no relative sign.',
        electron='At M=2m, HMRV (3.60) gives half the local coefficient magnitude from 1202.4502 (1.7), (3.5).',
        scalar='At M=2m, HMRV (3.61) gives half the local coefficient magnitude from 1202.4502 (1.8), (3.6).')


def matched_qed():
    # Coefficients with the common alpha^2 removed for F^4, pi/alpha for beta;
    # each species has its own pair-production threshold M_i=2m_i.
    data={'complex_scalar':('32/45','8/15','1/360','32/1575'),
          'Dirac':('176/45','-16/15','-1/180','116/1575')}
    vectors={k:list(map(Q,v)) for k,v in data.items()}
    # All unit-charge mixtures, arbitrary positive masses. The one-loop R^4
    # coefficient is a rational combination of F^4 coefficients in this class.
    A=sp.Matrix([[v[0],v[1]] for v in vectors.values()])
    c=A.inv()*sp.Matrix([v[3] for v in vectors.values()])
    assert all(c[0]*v[0]+c[1]*v[1]==v[3] for v in vectors.values())
    # DH has one power less of 1/M_i^2. Finite multiplicity N is essential.
    K=max(v[2]**2/v[0] for v in vectors.values())
    assert all(K*v[0]>=v[2]**2 for v in vectors.values())
    cert=dict(id='QED_GR_massive_matching',species={k:list(map(str,v)) for k,v in vectors.items()},
        columns=['g2 M_i^4/alpha²','f2 M_i^4/alpha²','pi beta M_i²/alpha','g4_gravity M_i^4/G²'],
        identity_coefficients=list(map(str,c)),dh_squared_multiplier=str(K),
        statement='g4_gravity/G² = (c0*g2+c1*f2)/alpha² for equal unit charges. (pi beta)^2 <= K N g2 for arbitrary charges, by Cauchy-Schwarz applied to each signed DH contribution.',
        assumptions='One-loop leading heavy minimally coupled complex scalars and Dirac fermions. F4 retains the box, order alpha². M_i=2m_i. The beta column uses the printed HMRV (3.60-61) table. The physical DH coefficient has twice this magnitude for both species. N counts Dirac and complex scalar species; independent bare terms are excluded.',
        local_dh_squared_multiplier=str(4*K),local_dh_statement='(pi beta_loc)^2 <= 4 K N g2. HMRV arc (2.12) uses this same magnitude by s-pole factorization.')
    alpha=mp.mpf('0.0072973525643');mass=mp.mpf('0.51099895');M=2*mass
    g,f,beta,grav=map(mpq,vectors['Dirac'])
    return cert,dict(alpha=dec(alpha),electron_mass_MeV=dec(mass),a1_MeV_minus4=dec((g+f)*alpha**2/(16*M**4)),
        a2_MeV_minus4=dec((g-f)*alpha**2/(16*M**4)),beta_HMRV_MeV_minus2=dec(beta*alpha/(mp.pi*M**2)),
        g4_gravity_over_G2_MeV_minus4=dec(grav/M**4),f2_over_g2='-3/11',a2_over_a1='7/4',
        beta_DH_local_MeV_minus2=dec(2*beta*alpha/(mp.pi*M**2)),factorization=photon_graviton_factorization(),
        original_local_DH_c='-alpha/(360 pi m_e^2) in the local sign convention. beta_HMRV_MeV_minus2 refers solely to the printed table (3.60).')


def observable_data():
    # E_1=xi1/R^6 E_2=xi2/R^6, R=G M_BH. eps1=-E1 and eps2=-E2/4.
    love=[[Q(1008,25),Q(0)],[-Q(432,25),Q(96,5)]]
    ring=[[-Q(23,100),Q(109,200)],[Q(211,100),-Q(317,80)]]
    # ring is fractional (even - odd) splitting relative to GR Re or Im.
    # Cardoso et al. give two-decimal response numbers; the fractions encode
    # their decimals for plotting and are not exact perturbation-theory constants.
    assert love[1][0]/love[0][0]==-Q(3,7)
    examples=[]
    for name,mbh in [('O5 / ET mass example',30),('LISA mass example',10**6)]:
        radius=1.476625*mbh;epsilon=(1/radius)**6
        examples.append(dict(label=name,solar_masses=mbh,xi1_in_km6=1,xi2_in_km6=0,
            k_plus=1008/25*epsilon,k_minus=-432/25*epsilon,
            fractional_real_split=-0.23*epsilon,fractional_imag_split=2.11*epsilon,
            frequency_GR_l2_Hz=0.37367/(2*math.pi*4.925491e-6*mbh)))
    phases=[]
    for name,E,B,L in [('Head-on weak laser slice',1e9,4e-5,5e-6),('Weak transverse X-ray path',3000,1e-2,100)]:
        dn=0.0072973525643/(30*math.pi)*B**2
        phase=E*L*dn/1.973269804e-7
        phases.append(dict(label=name,probe_eV=E,effective_transverse_field_over_critical=B,path_m=L,
            chi_gamma=E/510998.95*B,delta_n=dn,phase_radians=phase,
            model='Uniform path and fixed polarization eigenaxes; head-on plane wave has effective field twice the laser electric field. Illustrative LUXE-like / IXPE-band kinematics.'))
    # Instrument scenarios use the team's explicit mass and assumed fractional
    # precision. They are response-to-precision translations, not data fits.
    budgets=[]
    for instrument,mass,sigma in [('O5',25,.02),('ET / CE',10,.003),('ET / CE stack',7,.0005),('LISA',1e6,.0002)]:
        rad=1.4766250380501247*mass
        budgets.append(dict(instrument=instrument,solar_masses=mass,fractional_precision_assumed=sigma,
            even_mode_xi1_length_km=rad*(sigma/.45)**(1/6),odd_mode_xi2_length_km=rad*(4*sigma/2.18)**(1/6),
            assumptions='Single quartic coefficient, Schwarzschild quadrupolar real frequency. The four illustrative mass/precision inputs are frozen from results/phase6_sm_and_experiments.json block 5. These are sensitivity scenarios.'))
    return dict(detector_scenarios=budgets,source_examples=examples,photon_path_examples=phases,canonical_Love_quadrupoles=dict(basis=['lambda_even/R^4','lambda_odd/R^4','xi1/R^6','xi2/R^6','xi3/R^6'],
        k_plus=['28','0','1008/25','0','0'],k_minus=['-20','0','-432/25','96/5','0'],
        k_mixed=['0','-24','0','0','-96/5'],source=PAPERS['tidal_response']),
        pure_even_quartic=dict(love_map=[list(map(str,row)) for row in love],conditions=['nonrotating vacuum black hole','linearized quartic EFT','cubic and parity-odd terms zero','xi1,xi2 >= 0 from the heavy R4 cone'],
        inequalities=['k_plus >= 0','7 k_minus + 3 k_plus >= 0'],QNM_even_minus_odd_Re_Im_map=[[float(v) for v in row] for row in ring],
        QNM_units='(omega_even-omega_odd)/omega_GR separately for real and imaginary parts, l=2 fundamental mode. Published numerical Taylor coefficients only.',xi1='alpha4/4',xi2='alpha4prime/4',epsilons=['-xi1/R^6','-xi2/(4 R^6)']),
        birefringence=dict(field='Static weak transverse magnetic field, low-frequency probe, Heaviside-Lorentz units.',index_shifts=['n_perp-1=16 a1 B²','n_parallel-1=16 a2 B²'],
        QED_difference='alpha/(30 pi) (B/Bcrit)^2',reference_B_T=2.5,Bcrit_T=4.414e9,
        difference_at_reference=float(mp.mpf('0.0072973525643')/(30*mp.pi)*(mp.mpf('2.5')/mp.mpf('4.414e9'))**2)),
        PVLAS=dict(B_T=2.5,delta_n=1.2e-22,sigma=1.7e-22,gaussian_95_interval=[(12-1.96*17)*1e-23,(12+1.96*17)*1e-23],
                   source=PAPERS['PVLAS'],qualification='Gaussian conversion of the reported error.'),
        correlated_Love=dict(definitions='R=G M_BH, X=(xi1+xi2)/R^6>0, m=MR, a=(xi1-xi2)/(R^6 X), b=xi3/(R^6 X), l=(lambda_even,lambda_odd)/R^4.',
            R3_bound='(9/4) m² |l|² / X <= 723649/1000000',
            joint_bound='(9/4) m² |l|² / X + sqrt(a²+b²) <= 1',
            operator_dictionary='lambda_even,odd=-alpha3_even,odd/6, xi1=c1/4, xi2=c2/4, xi3=c3/4 in amplitude-defined c3 convention. In the action (2.9) of 2201.06602, xi3=alpha4odd/2, with matched orientation; see gravity_polarization.',
            observable_map='k+ = 28 l_even + (504/25) X(1+a); k- = -20 l_even - (216/25) X(1+a) + (48/5) X(1-a); k_mix = -24 l_odd - (96/5) X b.',
            scope='Exact affine response of the leading perturbative Schwarzschild matching, with the projective heavy spectral bounds on its inputs; unmeasured X and M must be fixed or marginalized.'),
        experimental_scope={'LIGO O5 / ET / LISA':'A detector exclusion contour requires a source mass/spin distribution, waveform, instrumental spectrum, signal strength and a likelihood. R=G M_BH sets the rescaling. The plotted cone is a theory exclusion for Schwarzschild and the stated operator slice.',
        'LUXE':'Laser-pulse geometry, energy-dependent strong-field response and polarimetry are needed to convert a weak-field index into an experimental confidence region.',
        'IXPE':'An observed Stokes vector needs magnetic geometry, radiative transfer, plasma and emission polarization. A generic magnetar field can exceed Bcrit; the weak-field formula is not extrapolated.'})


def verification():
    # Independent Wigner representation via a finite rotation of the spin-j
    # symmetric tensor, using the factorial sum; endpoint normalization included.
    maximum=mp.mpf(0)
    for j in range(0,13):
        for a,b in [(0,0),(4,4),(4,-4),(4,0),(2,2),(2,-2),(1,1),(3,3)]:
            if j<a:continue
            for y in map(mpq,[Q(1,13),Q(1,2),Q(9,10)]):
                N=mp.sqrt(math.prod(math.factorial(j+k) for k in (b,-b,a,-a)))
                indep=mp.fsum((-1)**(a-b+k)*N*(1-y)**(j+(b-a)/2-k)*y**((a-b)/2+k)/
                    math.prod(math.factorial(n) for n in (j+b-k,k,a-b+k,j-a-k))
                    for k in range(max(0,b-a),min(j+b,j-a)+1))
                maximum=max(maximum,abs(wigner(j,a,b,y)-indep))
    assert maximum<mp.mpf('1e-90')
    # Sharpness construction for the reduced gravity moment cone (closure at z=0).
    for z in [Q(1,3),Q(1)]:
        for frac in [Q(0),Q(2,7),Q(1)]:
            for frac_r in [Q(0),Q(3,8),Q(1)]:
                x=z*(1-2*frac);y=z*z;r=z*frac*frac_r
                # Move some opposite-helicity J=4 weight to J=5. This
                # leaves x and y fixed and lowers r by 10 z per unit moved.
                shifted=(z*frac-r)/(10*z)
                assert 0<=shifted<=frac
                assert (frac-shifted)*z-9*z*shifted==r and (2*r+x)**2<=y
    return dict(max_Wigner_difference=dec(maximum),working_dps=mp.mp.dps,
        exact_projection='For 0<y<=1, choose z=sqrt(y), opposite fraction (1-x/z)/2 at J=4 and same fraction at J=0. Moving opposite weight from J=4 to J=5 realizes all 0<=r<=(sqrt(y)-x)/2, |x|<=sqrt(y). Sharp for these four forward moments alone. Extra crossing/other amplitudes can shrink this domain.')


@lru_cache(None)
def null_polys(h,K,cross_parity=None):
    """Crossing rows as polynomials in C=J(J+1), independent of mass."""
    c=sp.symbols('c')
    polys=[]
    for k in range(2,K+1):
        coeff=[sp.S.One*sp.prod(c-(n+h)*(n+h+1) for n in range(i))/math.factorial(i)**2
               for i in range(k+1)]
        if h:
            coeff=[sum((-1)**(k-n)*math.comb(k-n,i-n)*coeff[n] for n in range(i+1))
                   for i in range(k+1)]
        for i in range(1,k+1,2):
            null=sum(math.comb(n,i)*Q(-1,2)**(n-i)*coeff[n] for n in range(i,k+1))
            polys.append((k,tuple(Q(a) for a in reversed(sp.Poly(null,c).all_coeffs()))))
    if cross_parity is not None:
        # For these crossed rows the Casimir degree is at most k. This keeps
        # the large-spin fixed-impact Bernstein compactification regular.
        for k in range(4,K+1):
            for i in range(k-3):
                b=taylor_casimir(h,k,k-i,c)
                flip=sp.S.Zero
                if h==4:
                    jac=[sp.prod(c-l*(l+1) for l in range(4+n))/
                         (sp.factorial(n)*sp.factorial(8+n)) for n in range(i+1)]
                    flip=(-1)**cross_parity*(jac[i]+sum((-1)**(k-n)*math.comb(k-n,i-n)*jac[n]
                                               for n in range(i+1)))
                polys.append((k,tuple(Q(v) for v in reversed(sp.Poly(b-flip,c).all_coeffs()))))
    return [(0,(Q(1),)),*polys,(1,(Q(0 if h==0 else -21),Q(1)))]


def taylor_casimir(h,k,i,c):
    if h==0:return sp.prod(c-l*(l+1) for l in range(i))/sp.factorial(i)**2
    return sum((-1)**(k-n)*math.comb(k-n,i-n)*sp.prod(c-l*(l+1) for l in range(4,4+n))/sp.factorial(n)**2
               for n in range(i+1))


@lru_cache(None)
def mono_bern(degree,lo,hi):
    """Rows are monomial exponents; columns are Bernstein indices on [lo,hi]."""
    return [[sum(Q(math.comb(e,v)*math.comb(i,v),math.comb(degree,v))*lo**(e-v)*(hi-lo)**v
                 for v in range(min(e,i)+1)) for i in range(degree+1)] for e in range(degree+1)]


@lru_cache(None)
def certificate_matrix(K,cross=False):
    high=16;vscale=24;rows=[]
    of=lambda n:[(Q(i,n),Q(i+1,n)) for i in range(n)]
    for h,parity in ([(0,0),(4,0),(4,1)] if cross else [(0,None),(4,None)]):
        polys=null_polys(h,K,parity)
        for j in range(h+(parity or 0),high,1 if h and parity is None else 2):
            c=j*(j+1)
            for lo,hi in of(4):
                b=mono_bern(K,lo,hi)
                cols=[[sum(a*c**n for n,a in enumerate(p))*v for v in b[k]] for k,p in polys]
                rows.extend(zip(*cols))
        # For J>=16 use t=1/J and s=J²z/(24+J²z). Multiply by (1-s)^K.
        # Extending the t,s rectangle even covers values with z>1.
        for slo,shi in of(6):
            S=mono_bern(K,slo,shi)
            for tlo,thi in of(2):
                T=mono_bern(2*K,tlo/high,thi/high);cols=[]
                for k,p in polys:
                    x=[sum((-1)**v*math.comb(K-k,v)*S[k+v][i] for v in range(K-k+1))*vscale**k
                       for i in range(K+1)]
                    y=[sum(a*math.comb(n,l)*T[2*k-2*n+l][i] for n,a in enumerate(p)
                           for l in range(n+1)) for i in range(2*K+1)]
                    cols.append([v*w for v in x for w in y])
                rows.extend(zip(*cols))
    return [r for r in rows if any(r)]


def certified_cubic(K,previous=None,cross=False):
    """Find or replay a rational all-mass, all-spin crossing dual."""
    B=certificate_matrix(K,cross)
    if previous is None:
        mat=np.asarray(B,dtype=float)
        scales=np.maximum(np.max(abs(mat[:,:-1]),axis=0),1.)
        basis=mat[:,:-1]/scales
        norms=np.maximum(np.max(abs(basis),axis=1),abs(mat[:,-1]))
        basis=basis/norms[:,None];b=mat[:,-1]/norms
        opt=linprog([1]+[0]*(basis.shape[1]-1),A_ub=-basis,b_ub=b-1e-8,
                    bounds=[(None,None)]*basis.shape[1],method='highs')
        if not opt.success:
            raise ArithmeticError(opt.message)
        lam=[Q(str(x)).limit_denominator(10**10) for x in opt.x/scales]
        lam[0]=Q(math.ceil(float(lam[0])*10**6)+1,10**6)
    else:lam=list(map(Q,previous['weights']))
    slacks=[sum(a*b for a,b in zip(row[:-1],lam))+row[-1] for row in B]
    if min(slacks)<0:raise ArithmeticError(f'negative rational Bernstein coefficient {min(slacks)}')
    columns={}
    for h,par in ([(0,0),(4,0),(4,1)] if cross else [(0,None),(4,None)]):
        columns[f'h{h}_parity{par}']=[dict(z_power=k,C_ascending=list(map(str,p))) for k,p in null_polys(h,K,par)]
    return dict(columns=columns,id=f'gravity_continuum_cubic_degree_{K}'+('_crossed' if cross else ''),K=K,crossed=cross,weights=list(map(str,lam)),
                upper_r=str(lam[0]),bernstein_coefficient_count=len(B),minimum=str(min(slacks)),
                proof='Columns are 1, crossing-null rows (in increasing degree, odd index about T=-S/2), and -r. Low J<16 uses degree-K Bernstein coefficients in four uniform z intervals. For J>=16, t=1/J and s=J²z/(24+J²z). Multiply by (1-s)^K, check bidegree (K,2K) on a 6 by 2 mesh. All coefficients exact. For a crossed certificate append b[k,k-i]-c[k,i] for k=4..K and i=0..k-4 and split J parity in the opposite-helicity channel. The columns in C=J(J+1) and z are serialized explicitly.')


def short_cubic():
    C,z,h=sp.symbols('C z h')
    polys=[(C,-3*C*(C-6)/80,C*(C-6)*(C-14)/2160),
           (C-21,-3*(C*C-50*C+596)/80,(C**3-89*C**2+2538*C-23196)/2160)]
    branches=[]
    for helicity,cut,(a,b,d) in zip([0,4],[6,8],polys):
        slack=sp.Rational(13,15)+z*(a+b*z+d*z*z)
        proof=certified_cubic(3,{'weights':['13/15','3/20','1/45','0']})
        full=null_polys(helicity,3)
        rebuilt=sum(w*z**k*sum(v*C**i for i,v in enumerate(p)) for w,(k,p) in zip(
            map(Q,['13/15','3/20','1/45','0','1']),full))
        assert sp.expand(rebuilt-slack)==0
        # 4A(A+Bz+Dz²)=(2A+Bz)^2+(4AD-B²)z² for A>0.
        assert sp.expand(4*a*(a+b*z+d*z*z)-(2*a+b*z)**2-(4*a*d-b*b)*z*z)==0
        discr=sp.Poly((4*a*d-b*b).subs(C,h+cut*(cut+1)),h)
        assert all(v>=0 for v in discr.all_coeffs())
        low={}
        for j in range(helicity,cut,1 if helicity else 2):
            power=sp.Poly(slack.subs(C,j*(j+1)),z)
            vals=[sum(Q(power.nth(n))*mono_bern(3,Q(0),Q(1))[n][i] for n in range(4)) for i in range(4)]
            assert min(vals)>=0;low[j]=list(map(str,vals))
        branches.append(dict(helicity=helicity,A=str(a),B=str(b),D=str(d),threshold_J=cut,
            discriminant_shift_desc=list(map(str,discr.all_coeffs())),low_spin_bernstein=low))
    return dict(id='compact_cubic_13_15',upper_r='13/15',weights=['13/15','3/20','1/45','0'],
        branches=branches,identity='4A(A+Bz+Dz²)=(2A+Bz)²+(4AD-B²)z²',bernstein_replay=proof['bernstein_coefficient_count'])


def joint_smeared_system():
    """Shared spectral Gram matrices in arXiv:2510.12138 equations 4.5-8,4.31.

    For fixed q=-t use w=q/4 in the photon elastic row. All sectors use
    positive weights with the common m^-4 included. The normalized compact
    window is 30 x²(1-x)² on a<q<b. The two odd-sector helicities are 1,3.
    """
    ranges=[(.04,.12),(.16,.32),(.46,.70)]
    masses=[1,2,4,12,64,256]
    spins=[*range(13),16,20,28,40,64]
    def assemble(order):
        nodes,weights=np.polynomial.legendre.leggauss(order);v=(1+nodes)/2
        ww=weights*15*v*v*(1-v)**2
        groups=[[] for _ in range(7)];g4rows=[[] for _ in range(7)]
        for j in spins:
            for mass in masses:
                G=[[] for _ in range(7)]
                for lo,hi in ranges:
                    q=lo+(hi-lo)*v;y=q/mass;w=y/4;ang=1-2*y
                    d0=eval_jacobi(j,0,0,ang)
                    def jac(h):
                        return eval_jacobi(j-h,0,2*h,ang) if j>=h else np.zeros_like(ang)
                    P1,P3,P4=[jac(h) for h in (1,3,4)]
                    mix=(np.sqrt((j+3)*(j+2)/((j-1)*(j-2)))*eval_jacobi(j-3,2,4,ang)*y*(2-y)) if j>=3 else 0*y
                    zero=0*y
                    gamma=eval_jacobi(j,0,0,np.sqrt(1-4*w)) if j%2==0 else zero
                    gamma_opp=((1+2*w)/(1+w)*eval_jacobi(j-2,0,4,(1-w)/(1+w))) if j>=2 else zero
                    # Column ordering is gamma-gamma same, gg same, their
                    # interference; gamma-g helicity 3, helicity 1, their
                    # interference; plus two independent opposite-helicity rays.
                    for arr,terms in zip(G,[
                        [zero,gamma,zero,zero,zero], [zero,zero,d0,zero,zero],
                        [d0,zero,zero,zero,zero],
                        [(-1)**j*P3,zero,zero,(1-y)*P3,zero],
                        [zero,zero,zero,P1,zero],
                        [zero,zero,zero,zero,mix],
                        [zero,gamma_opp,zero,zero,zero]]):
                        arr.extend(float(ww@qv) for qv in terms)
                for i in range(7):
                    allowed=(j%2==0 if i in (0,1,2) else j>=3 if i in (3,5) else j>=1 if i==4 else j>=2)
                    # Full Gram variables indexed over all sites; missing helicity
                    # coordinates have zero action, so PSD reduces to its existing diagonal.
                    groups[i].append(np.array(G[i])*(1 if allowed else 0))
                    g4rows[i].append((1/mass**2) if i==1 and allowed else 0.)
        mats=[np.array(gr).T for gr in groups]
        # Opposite gg diagonal has its own unconstrained positive spectral measure.
        gg=[];gg4=[]
        for j in spins:
            for mass in masses:
                col=[]
                for lo,hi in ranges:
                    y=(lo+(hi-lo)*v)/mass
                    g=(1-y)*eval_jacobi(j-4,0,8,1-2*y) if j>=4 else 0*y
                    col.extend([0.,0.,float(ww@g),0.,0.])
                gg.append(col);gg4.append(1/mass**2 if j>=4 else 0.)
        mats.append(np.array(gg).T);g4rows.append(gg4)
        # Constant and q^2 pieces of the low inelastic amplitude.
        moments=[(float(ww@(1/(lo+(hi-lo)*v))),float(ww@(lo+(hi-lo)*v)),
                  float(ww@(lo+(hi-lo)*v)**2)) for lo,hi in ranges]
        return mats,g4rows,moments
    mats,g4,mom=assemble(80);second,_,_=assemble(112)
    err=max(np.max(abs(a-b)) for a,b in zip(mats,second))
    assert err<1e-11
    N=mats[0].shape[1];vs=[cp.Variable(N) for _ in range(8)]
    def grav_null(h):
        cols=[gravity_atom(j,h,Q(1,mass),4)[0][1:] if (j%2==0 if h==0 else j>=4) else [0]*5
              for j in spins for mass in masses]
        return np.array(cols,float).T*np.array([mass**-2 for j in spins for mass in masses])
    n0=grav_null(0);n4=grav_null(4)
    sc0=1/np.maximum(1,np.max(abs(n0),axis=0));sc4=1/np.maximum(1,np.max(abs(n4),axis=0))
    floor=1e-6
    cone=[cp.SOC(vs[0]+vs[1]-2*floor,cp.vstack([vs[0]-vs[1],2*vs[2]]),axis=0),
          cp.SOC(vs[3]+vs[4]-2*floor,cp.vstack([vs[3]-vs[4],2*vs[5]]),axis=0),vs[6]>=0,vs[7]>=0]
    base=vs.copy()
    vs[1]=cp.multiply(sc0,base[1]);vs[2]=cp.multiply(np.sqrt(sc0),base[2]);vs[7]=cp.multiply(sc4,base[7])
    null=(n0*sc0)@base[1]+(n4*sc4)@base[7]
    cone.append(null==0)
    high=sum(mat@a for mat,a in zip(mats,vs))
    # Share the gamma-gamma intensities with the five HMRV arcs. The
    # gamma0/g0 and gamma0/gamma2 Gram submatrices admit a joint PSD
    # completion since their only common vertex is gamma0; the unused
    # g0/gamma2 transition is free. The two same-helicity photon parities
    # have opposite If signs. No g0/gamma2 sign is imposed.
    nus=-np.array([1/16,1/4,9/16])
    masks=np.array([(j%2==0,j>=2 and j%2==0,j>=3 and j%2==1) for j in spins for _ in masses]).T
    split=cp.Variable(N,nonneg=True);within=cp.Variable(N)
    cone.extend([split>=floor,base[7]>=floor,
                cp.SOC(base[0]-split+base[1]-2*floor,cp.vstack([base[0]-split-base[1],2*base[2]]),axis=0),vs[0]-split>=floor,cp.SOC(vs[0]-split+vs[6]-2*floor,
                cp.vstack([vs[0]-split-vs[6],2*within]),axis=0)])
    blocks=[np.array([np.concatenate([em_kernels(j,u/mass)[i] for u in nus])
             for j in spins for mass in masses]).T for i in range(5)]
    left,right,off,minus,odd=blocks
    ph=(left*masks[0])@(vs[0]-split)+(minus*masks[0])@split+(right*masks[1]+odd*masks[2])@vs[6]+(off*masks[1])@within
    f3=cp.Variable();h3=cp.Variable()
    gquartic=sum(np.asarray(gg)@a for gg,a in zip(g4,vs))
    # Scan three-point couplings with the physical on-shell convention of the source.
    # The sign of the product can be varied independently by the cubic phase.
    out=[]
    slices=[(0.,0.,0.,0.),(.25,0.,0.,0.)]+[
        (bb,.25,1.,ff) for bb in [-1.,-.5,0.,.5,1.] for ff in [-.75,0.,.75]]
    for beta,r3,gam,flip in slices:
        low=np.array([el for inv,q,q2 in mom for el in
            [-beta*r3*q2,4*inv+beta**2*q/4+gam,inv,inv,beta]])
        # At leading order in G, the cubic derivative also fixes a signed gravity moment.
        cr=np.array([j*(j+1)/mass**3 if j%2==0 else 0 for j in spins for mass in masses])
        dr=np.array([(21-j*(j+1))/mass**3 if j>=4 else 0 for j in spins for mass in masses])
        bh=beta/2  # e^4 kappa1^2 w matches 4 beta_HMRV^2 w at fixed w=t*u/s.
        phlow=cp.hstack([v for u in nus for v in
                         [-1/u+gam-4*bh*bh*u,flip-5*bh*bh*u-f3*u/2,bh-h3*u/2,0,bh*bh*u]])
        constraints=cone+[high==low,ph==phlow,-cr@vs[1]+dr@vs[7]==r3*r3]
        problem=cp.Problem(cp.Minimize(gquartic+1e-9*sum(cp.sum(vs[i]) for i in [0,1,3,4,6,7])),constraints)
        problem.solve(solver='CLARABEL',max_iter=500,tol_feas=1e-9,tol_gap_abs=1e-9)
        row=dict(three_point_photon=beta,three_point_graviton=r3,elastic_photon_contact=gam,photon_flip=flip,status=problem.status)
        if vs[0].value is not None:
            row['finite_fit_g4']=float(gquartic.value)
            row['max_abs_residual']=float(max(max(abs(low-high.value)),max(abs(ph.value-phlow.value)),max(abs(null.value)),abs(-cr@vs[1].value+dr@vs[7].value-r3*r3)))
            row['min_gram_eigenvalue']=float(min(np.min((vs[a].value+vs[b].value-np.hypot(
                vs[a].value-vs[b].value,2*vs[k].value))/2) for a,b,k in [(0,1,2),(3,4,5)]))
        if beta==.5 and flip==0. and problem.status=='optimal':
            row['spectral_witness']=dict(columns=[list(map(float,a.value)) for a in vs]+
                    [list(map(float,split.value)),list(map(float,within.value))],
                f3=float(f3.value),h3=float(h3.value),order='gamma0, grav0, cross00, gamma-grav3, gamma-grav1, cross31, gamma2, grav4, gamma0 negative parity, gamma0-gamma2 cross. Spin major then mass.')
        out.append(row)
    return dict(equality_count=36,HMRV_transfers=nus.tolist(),source='2510.12138 Eqs (4.5)-(4.8),(4.31), pseudoscalar couplings zero. Amplitudes use e² kappa1, kappa3 with Mp=1. Plus the graviton cubic derivative arc and five HMRV photon arcs with the same two photon spectral intensities.',
        q_windows=ranges,weight='30 x²(1-x)² dx for local interval coordinate x. Photon w=q/4.',masses_squared=masses,spins=spins,
        fits=out,quadrature_80_vs_112_max_error=err,scope='Numerical finite dictionary. Both parity-even real Gram interference blocks share their diagonals with elastic processes. Orthogonal spectral directions, parity-odd sectors, extra crossing and light loops can affect a completion. The small positive intensity penalty selects a finite solution; reported g4 is a primal diagnostic. Smearing assumes no arc at infinity on these windows.')


@lru_cache(None)
def jacobi_steps(alpha,beta,nmax):
    steps=[]
    for n in range(2,nmax+1):
        s=2*n+alpha+beta
        den=2*n*(n+alpha+beta)*(s-2)
        steps.append(tuple(mpq(Q(v,den)) for v in [(s-1)*s*(s-2),(s-1)*(alpha**2-beta**2),
                        -2*(n+alpha-1)*(n+beta-1)*s]))
    return steps


def jac_seq(alpha,beta,x,nmax):
    P=[mp.mpf(1),((alpha-beta)+(alpha+beta+2)*x)/2]
    for a,b,c in jacobi_steps(alpha,beta,nmax):P.append((a*x+b)*P[-1]+c*P[-2])
    return P


def joint_mp_table(info,order):
    masses=info['masses_squared'];spins=info['spins'];N=len(masses)*len(spins)
    A=np.full((36,10*N+2),mp.mpf(0),dtype=object)
    nodes,weights=mp.gauss_quadrature(order,'legendre');ww=[]
    for node,w in zip(nodes,weights):
        v=(1+node)/2;ww.append((v,15*w*v*v*(1-v)**2))
    moments=[]
    for i,(lo,hi) in enumerate(info['q_windows']):
        l,h=map(lambda a:mpq(Q(str(a))),(lo,hi))
        pts=[(l+(h-l)*v,w) for v,w in ww]
        moments.append([mp.fsum(w*q**n for q,w in pts) for n in [-1,1,2]])
        for mi,mass in enumerate(masses):
            for q,w in pts:
                y=q/mass;x=1-2*y;v=y/4;nmax=max(spins)
                t=jac_seq(0,0,x,nmax);g=jac_seq(0,0,mp.sqrt(1-4*v),nmax)
                d1=jac_seq(0,2,x,nmax-1);d3=jac_seq(0,6,x,nmax-3);d4=jac_seq(0,8,x,nmax-4)
                ph=jac_seq(0,4,(1-v)/(1+v),nmax-2);mx=jac_seq(2,4,x,nmax-3)
                for ji,j in enumerate(spins):
                    a=ji*len(masses)+mi;offset=5*i
                    if j%2==0:
                        A[offset,a+2*N]+=w*t[j];A[offset+1,a]+=w*g[j];A[offset+2,a+N]+=w*t[j]
                    if j>=3:
                        A[offset,a+3*N]+=w*(-1)**j*d3[j-3]
                        A[offset+3,a+3*N]+=w*(1-y)*d3[j-3]
                        factor=mp.sqrt(mpq(Q((j+3)*(j+2),(j-1)*(j-2))))
                        A[offset+4,a+5*N]+=w*factor*y*(2-y)*mx[j-3]
                    if j>=4:A[offset+2,a+7*N]+=w*(1-y)*d4[j-4]
                    if j>=1:A[offset+3,a+4*N]+=w*d1[j-1]
                    if j>=2:A[offset+1,a+6*N]+=w*(1+2*v)/(1+v)*ph[j-2]
    us=list(map(lambda v:Q(str(v)),info['HMRV_transfers']))
    for ji,j in enumerate(spins):
        for mi,mass in enumerate(masses):
            a=ji*len(masses)+mi
            def ray(kind,k=0):return np.array(list(map(mpq,em_ray(j,Q(mass),kind,Q(k),us,True))),dtype=object)
            if j%2==0:
                same=ray('same');A[15:30,a]=same;A[15:30,a+8*N]=ray('minus')-same
            if j>=2:
                if j%2:A[15:30,a+6*N]=ray('odd')
                else:
                    opp=ray('opposite');A[15:30,a+6*N]=opp
                    C=j*(j+1);ratio=mp.sqrt(mpq(Q(C,C-2)))
                    A[15:30,a+9*N]=(ray('ray',1)-same-ratio**2*opp)/ratio
            for hel,col in [(0,1),(4,7)]:
                if (hel==0 and j%2) or (hel==4 and j<4):continue
                row,coords=gravity_atom(j,hel,Q(1,mass),4)
                A[30,a+col*N]=mpq(coords[2]/mass**2)
                A[31:,a+col*N]=[mpq(v/mass**2) for v in row[1:]]
    for i,u in enumerate(us):
        A[15+5*i+1,-2]=mpq(u/2);A[15+5*i+2,-1]=mpq(u/2)
    return A,moments


def joint_replay(info,previous=None):
    """Repair one interior shared-Gram witness in the original equations."""
    from scipy.linalg import qr
    row=next(r for r in info['fits'] if 'spectral_witness' in r)
    source=row['spectral_witness'];N=len(source['columns'][0])
    # 80-point Gauss integrates all polynomial angular rows exactly. The
    # two rational kernels are evaluated against a second order as well.
    A,mom=joint_mp_table(info,68);A2,m2=joint_mp_table(info,90)
    err=np.max(abs(A-A2))
    qerr=max(abs(v-w) for a,b in zip(mom,m2) for v,w in zip(a,b))
    assert max(err,qerr)<mp.mpf('1e-65'),(err,qerr)
    A=A2;mom=m2
    beta,r3,gam,flip=[mpq(Q(str(row[k]))) for k in
                       ['three_point_photon','three_point_graviton','elastic_photon_contact','photon_flip']]
    bh=beta/2
    b=np.array([v for inv,q,q2 in mom for v in [-beta*r3*q2,4*inv+beta**2*q/4+gam,inv,inv,beta]]+
        [v for t in info['HMRV_transfers'] for u in [mpq(Q(str(t)))]
         for v in [-1/u+gam-4*bh**2*u,flip-5*bh**2*u,bh,0,bh**2*u]]+
        [r3**2]+[mp.mpf(0)]*5,dtype=object)
    if previous:
        x=np.array(list(map(mp.mpf,previous['weights'])),dtype=object)
    else:
        x=np.array([mpq(Q(str(v))) for group in source['columns'] for v in group]+
                   [mpq(Q(str(source['f3']))),mpq(Q(str(source['h3'])))],dtype=object)
        af=np.array(A,float)
        size=np.max(abs(af),axis=0);scale=1/np.maximum(1,size)
        scaled=af*scale;mag=np.max(abs(scaled),axis=1)
        ix=qr(scaled/mag[:,None],pivoting=True,mode='economic')[2][:len(b)]
        corr=mp.lu_solve(mp.matrix(A[:,ix].tolist()),mp.matrix((b-A@x).tolist()))
        for j,v in zip(ix,corr):x[j]+=v
        x=np.array([mp.mpf(mp.nstr(v,110)) for v in x],dtype=object)
    residual=max(abs(A@x-b));assert residual<mp.mpf('1e-65'),residual
    v=x[:-2].reshape((10,N))
    determinants=[(v[0]-v[8])*v[1]-v[2]**2,v[3]*v[4]-v[5]**2,(v[0]-v[8])*v[6]-v[9]**2]
    min_det=min(min(a) for a in determinants);min_diag=min(min(a) for a in [v[0]-v[8],v[1],v[3],v[4],v[6],v[7],v[8]])
    assert min(min_det,min_diag)>0,(min_det,min_diag)
    return dict(weights=[mp.nstr(v,110) for v in x],max_residual=dec(residual),minimum_determinant=dec(min_det),
                minimum_diagonal=dec(min_diag),quadrature_disagreement=dec(max(err,qerr)),
                order='Flatten ten spectrum columns in the order given in spectral_witness, followed by f3 and h3. Missing spin channels have zero kernels.',
                scope='Interior positive witness for 36 equations, checked at 150 digits using independent Jacobi recurrence, exact rational unsmeared kernels, and two quadrature orders. Numerical integrals; no detector or continuum exclusion.')


def exact_gravity_primal(run):
    face=max(run['hulls']['g5_cubic'],key=lambda q:q['xy'][1])
    sites=[run['sites'][i] for i in face['atom_indices']]
    atoms=[gravity_atom(j,h,Q(z),run['degree']) for h,j,z in sites]
    if run.get('helicity_crossing'):
        for (h,j,z),(row,_) in zip(sites,atoms):row.extend(helicity_nulls(j,h,Q(z),run['degree']))
    A=sp.Matrix([a[0] for a in atoms]).T;rhs=sp.eye(A.rows)[:,0]
    solution=next(iter(sp.linsolve((A,rhs))))
    assert min(solution)>=0 and A*sp.Matrix(solution)==rhs
    objective=sum(a[1][2]*w for a,w in zip(atoms,solution))
    return dict(degree=run['degree'],r=str(objective),r_decimal=dec(mpq(objective)),
                atoms=[dict(helicity=h,J=j,z=z,weight=str(w)) for (h,j,z),w in zip(sites,solution) if w],
                scope='Exact positive primal for these MHV moments and crossing nulls only.')


def physical_checks():
    # At T=0 both gamma-pole residues equal 1/n² except U=1 gives 2^p.
    # Their derivative sums contain Euler's sum H_{n-1}/n³ = zeta(4)/4.
    # The rational p-dependent first derivatives telescope.
    rows=[]
    for p in [0,1,2]:
        n1=2**p-1
        sum_d1=mp.zeta(2)-1;sum_d2=2-mp.zeta(2)
        r=mp.zeta(4)+n1-4*(mp.zeta(4)/4)-p*(sum_d1+sum_d2)
        g4=2*mp.zeta(3)+n1;g5=-n1;g6=2*mp.zeta(5)+n1
        assert abs(r-int(p==2))<mp.mpf('1e-140')
        rows.append(dict(string_power=p,residue_g4=dec(g4),residue_g5=str(g5),residue_g6=dec(g6),
                         residue_beta_squared_in_project_units=dec(r)))
    return rows


def regulated_sections():
    sections=[]
    for L in (10,30,90):
        g=12.3*L-13.5;cubic=24.9*L-27.6;sl=4*0.723649
        pts=[[0,0],[g,0],[g,min(sl*g,cubic)]]
        if sl*g>cubic:pts.append([cubic/sl,cubic])
        sections.append(dict(log_gap_to_IR=L,gravity_polygon_g4_then_cubic_squared=pts,
                       photon_g2_Mp2_M2_lower=-24.257*L+33.328))
    return dict(gravity_coordinates=['g4 M^6/(8piG)','abs(ghat3)^2 M^8'],
                rows=sections,source_gravity='2201.06602 (4.4),(4.5); intersected with this projective rational dual.',
                source_photon='2203.08164 (3.1); photon g2 is not gravitational g4.',
                scope='Outer sections under the cited weak-coupling, light-field and IR prescriptions. Literature decimal functionals and large-log accuracy; only the added projective face here has an exact rational replay. The complete optimized joint islands can be smaller.')


def plot(results):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from scipy.spatial import ConvexHull
    fig,axs=plt.subplots(3,2,figsize=(12.3,13.2),layout='constrained')
    teal='#166a72';purple='#754482';orange='#b06124'
    a,e,b,f,c,d=axs.ravel()
    # Theoretical region plus independent truncation.
    x=np.linspace(-1,1,241)
    a.fill_between(x,0,(1-x)/2,color='#dcebee',label='Exact reduced moment region')
    rr=results['gravity']['finite_runs'][-1]
    points=np.array([v['xy'] for v in rr['hulls']['g5_cubic']])
    poly=points[ConvexHull(points).vertices]
    a.fill(*poly.T,alpha=.23,color=teal,label=f"Finite dictionary, crossing K={rr['degree']}")
    if results['gravity'].get('cubic_continuum_upper'):
        bound=float(Q(results['gravity']['cubic_continuum_upper']))
        a.axhline(bound,color=purple,linestyle=':',label='All-spin rational upper bound')
    for i,model in enumerate(results['gravity']['benchmarks']):
        a.scatter(float(model['x']),float(model['r']),marker=['o','s','D','^','P'][i],s=50,
                  c=['#172a45',teal,orange,purple,'#767323'][i],label=model['name'],zorder=4)
    a.set(xlabel=r'$M^2g_5/g_4$',ylabel=r'$2\pi G M^2 |\widehat{g}_3|^2/g_4$',title='Four-graviton scattering')
    a.legend(fontsize=7,frameon=False)
    xy=np.array([v['xy'] for v in rr['hulls']['g5_g6']])
    e.fill_between(x,x*x,1,color='#dcebee',label='Exact reduced moment region')
    e.fill(*xy[ConvexHull(xy).vertices].T,color=teal,alpha=.23,label='Finite crossed-helicity fit')
    for i,model in enumerate(results['gravity']['benchmarks']):
        e.scatter(float(model['x']),float(model['y']),marker=['o','s','D','^','P'][i],s=50,
                  c=['#172a45',teal,orange,purple,'#767323'][i],zorder=4)
    e.set(xlabel=r'$M^2g_5/g_4$',ylabel=r'$M^4g_6/g_4$',title='Higher derivatives · same benchmark markers')
    e.legend(fontsize=8,frameon=False)
    # Use QED-normalized units so measurements of both indices define a point.
    b.fill_between([0,2.1],[0,0],[2.1,2.1],color='#e1edef',label='Positive photon arcs, gravity decoupled')
    b.scatter([1],[1.75],s=55,c=purple,label='Spinor QED')
    b.scatter([7/16],[1/16],s=50,c=orange,marker='D',label='Scalar QED, same mass and charge')
    b.plot([7/16,1],[1/16,1.75],ls=':',color=teal,label='Convex mixture at fixed total weight')
    b.set(xlim=(-.08,2.1),ylim=(-.08,2.1),xlabel=r'$(n_\perp-1)/(16a_{1,e}B^2)$',
          ylabel=r'$(n_\parallel-1)/(16a_{1,e}B^2)$',title='Weak-field, transverse birefringence')
    b.legend(fontsize=8,frameon=False,loc='lower right')
    laser,xray=results['observables']['photon_path_examples']
    b.text(.03,.97,'Illustrative uniform paths\n'
           f"LUXE-like laser  {laser['phase_radians']:.2g} rad\n"
           f"IXPE-band X-ray  {xray['phase_radians']:.2g} rad",
           transform=b.transAxes,va='top',fontsize=8)
    budgets=results['observables']['detector_scenarios']
    if budgets:
        ix=np.arange(len(budgets));labs=[r['instrument'] for r in budgets]
        f.bar(ix-.16,[r['even_mode_xi1_length_km'] for r in budgets],width=.3,color=teal,label=r'$\xi_1^{1/6}$, even mode')
        f.bar(ix+.16,[r['odd_mode_xi2_length_km'] for r in budgets],width=.3,color=orange,label=r'$\xi_2^{1/6}$, odd mode')
        f.set(yscale='log',xticks=ix,xticklabels=labs,ylabel='Quartic response length [km]',title='Assumed ringdown precision · one coupling')
        f.legend(frameon=False,fontsize=8)
        f.tick_params(axis='x',labelsize=8)
    else:
        f.axis('off')
    q=np.linspace(0,100,100);c.fill_between(q,-3*q/7,50,color='#deedeb')
    c.plot(q,-3*q/7,color=teal);c.axvline(0,color=teal)
    c.scatter([0],[0],marker='+',s=70,c='#252c3b',label='General relativity')
    c.set(xlim=(-15,100),ylim=(-48,50),xlabel=r'$k_2^+ / \epsilon$',ylabel=r'$k_2^- / \epsilon$',
          title='Schwarzschild tidal response · even quartic slice')
    c.text(.49,.77,'Allowed by the quartic sign bounds',transform=c.transAxes,ha='center',fontsize=9)
    c.legend(fontsize=8,frameon=False)
    vec=np.array(results['observables']['pure_even_quartic']['QNM_even_minus_odd_Re_Im_map'])
    # Clip a positive cone using a large triangle and let axis limits set display area.
    pg=np.array([[0.,0.],vec[:,0]*3000,vec[:,1]*3000])
    d.fill(*pg.T,color='#deedeb')
    for k,label in enumerate([r'$\xi_1$',r'$\xi_2$']):
        d.plot([0,vec[0,k]*30],[0,vec[1,k]*30],c=[teal,orange][k],label=label+' only')
    d.set(xlim=(-.8,1.25),ylim=(-7,5),xlabel=r'$\Delta\,\mathrm{Re}\,\omega/(\epsilon\,\mathrm{Re}\,\omega_{GR})$',
          ylabel=r'$\Delta\,\mathrm{Im}\,\omega/(\epsilon\,\mathrm{Im}\,\omega_{GR})$',title='Quadrupolar ringdown · even minus odd')
    d.legend(frameon=False,fontsize=8)
    for ax in axs.flat:
        ax.spines[['right','top']].set_visible(False);ax.grid(alpha=.16);ax.set_axisbelow(True)
    fig.suptitle('Four-dimensional helicity bounds and conditional observable regions',fontsize=16)
    fig.supxlabel('Bottom panels use an arbitrary small positive response unit ε. Shading denotes theory regions for a nonrotating vacuum black hole, not detector sensitivity.',fontsize=9)
    fig.savefig(FIG,dpi=200);plt.close(fig)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verify',action='store_true')
    args=ap.parse_args();mp.mp.dps=150
    records=exact_certificates()
    matching,qed=matched_qed();records.extend([matching,short_cubic()])
    checked=verification();checked['string_residue_sums']=physical_checks();models=model_points()
    checked['null_coefficient_checks']=check_helicity_polynomials()
    if args.verify:
        data=json.loads(OUT.read_text());certs=json.loads(CERT.read_text())
        for rec in certs['walls']:
            if rec['id'].startswith('gravity_continuum_'):records.append(certified_cubic(rec['K'],rec,rec['crossed']))
        assert json.loads(json.dumps(records))==certs['walls']
        assert regulated_sections()==data['regulated_absolute_sections']
        assert checked==data['checks'] and models==data['gravity']['benchmarks']
        em_witnesses(data['einstein_maxwell']['exact_three_transfer_witnesses'])
        joint=data['einstein_maxwell']['coupled_five_amplitude_windows']
        assert joint['high_precision']==joint_replay(joint,joint['high_precision'])
        assert qed==data['electron_matching'] and observable_data()==data['observables']
        assert data['gravity']['exact_finite_primal']==exact_gravity_primal(data['gravity']['finite_runs'][-1])
        for stored in data['gravity']['finite_runs']:
            verify_gravity_run(stored)
        assert FIG.stat().st_size>20000
        print('Replayed rational walls, Wigner rotations, stored gravity primals, model coordinates and response maps.')
        return
    for K in (3,4,5,6):
        cert=certified_cubic(K);records.append(cert);print(cert['id'],cert['upper_r'],flush=True)
    records.append(certified_cubic(6,cross=True))
    fits=[gravity_lp(k) for k in (2,4,6)]+[gravity_lp(6,True)]
    for fit in fits:verify_gravity_run(fit)
    data=dict(sources=PAPERS,checks=checked,regulated_absolute_sections=regulated_sections(),
        gravity=dict(conventions='2201.06602 Eq 2.7. g4 is an unstripped-helicity Wilson coefficient, distinct from the earlier SUSY scalar g4. x=M²g5/g4, y=M⁴g6/g4, r=2πG M² |ghat3|²/g4. The odd quartic variable is the imaginary all-plus coupling.',
                     cubic_continuum_upper=str(min(Q(r['upper_r']) for r in records if 'upper_r' in r)),
                     finite_runs=fits,benchmarks=models,exact_finite_primal=exact_gravity_primal(fits[-1])),
        einstein_maxwell=dict(**photon_sdp(),coupled_five_amplitude_windows=joint_smeared_system(),exact_three_transfer_witnesses=em_witnesses()),electron_matching=qed,observables=observable_data(),
        scope='Leading heavy spectral contributions with light exchanges/loops specified separately. A fully coupled, crossing-complete sharp island for all three amplitudes and detector confidence regions are unresolved. The rational screened EM functional has an additional two-point moment hypothesis.')
    CERT.write_text(json.dumps(dict(arithmetic='Exact rational polynomial and Gram identities conditional on the stated dispersive hypotheses. Lean formalization is separate.',walls=records),indent=2)+'\n')
    joint=data['einstein_maxwell']['coupled_five_amplitude_windows'];joint['high_precision']=joint_replay(joint)
    OUT.write_text(json.dumps(data,indent=2)+'\n');plot(data)


def verify_gravity_run(run):
    sites=run['sites'];K=run['degree']
    for name,faces in run['hulls'].items():
        for face in faces:
            vals=np.array([gravity_atom(sites[i][1],sites[i][0],Q(sites[i][2]),K)[1]
                           for i in face['atom_indices']],float)
            w=np.array(face['atom_weights']);x,y,r,_=w@vals
            assert min(w)>=0 and abs(sum(w)-1)<1e-6 and r>=-2e-6 and x*x<=y+2e-6
            assert np.allclose([x,r if name=='g5_cubic' else y],face['xy'],atol=2e-7)
            assert face['scaled_residual']<1e-6
    # Recompute normalized equality errors using the actual stored dictionary and weights.
    rows=[]
    for h,j,zs in sites:
        z=Q(zs);v=gravity_atom(j,h,z,K)[0]
        if run.get('helicity_crossing'):v+=helicity_nulls(j,h,z,K)
        rows.append(v)
    B=np.array(rows,float).T;mag=np.maximum(1,np.max(abs(B),axis=0));norm=np.max(abs(B/mag),axis=1)
    rhs=np.zeros(len(B));rhs[0]=1
    for faces in run['hulls'].values():
        for face in faces:
            eff=(B[:,face['atom_indices']]@face['atom_weights']-rhs)/norm
            assert max(abs(eff))<2e-6


if __name__=='__main__':main()
