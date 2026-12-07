"""Build Round 2 exact data. Round 1 artifacts are read-only for this script."""
import argparse
import json
import math
from fractions import Fraction as Q
from functools import lru_cache

import mpmath as mp
import sympy as sp

from bootstrap_sdp import high_precision_vs, mpq
from extract_lean_certs import ROOT, exact_support, tableau
from gravity_rational import optimise


def regulated_4d():
    """A positive certificate on an explicitly impact-limited regulated problem.

    A hard lower endpoint alone precludes global positivity, by the same
    Fourier inversion obstruction as the unregulated finite-action case.
    This result is conditional on the specified tail sign on the *regulated*
    arc. Retain that condition explicitly in any use of the inequality.
    """
    a=Q(1,2)
    # b_C^2 = J(J+1)/m² <= 2. For p<=1/2 this gives P_J >= 1/2,
    # since |P'_J(x)|<=P'_J(1)=J(J+1)/2 on [-1,1].
    # Thus z^-2(2-p²z)P_J >= (2-a²)/2 = 7/8. With g0=2 int dμ
    # this bounds the heavy kernel below by (7/16)*2 even at m²=1.
    beta=(2-a*a)/4
    # ∫_mu^a p dp >= (3/8)a² for mu<=a/2. The low-energy arc
    # ∫ p dp /p² is log(a/mu). If the signed high-impact contribution
    # to the dual is known nonnegative, the displayed inequality holds.
    C=1/(beta*Q(3,8)*a*a)
    return dict(dimension=4,regime="conditional hard-cutoff observable",
                assumption="Regulated arc holds for mu<=p<=1/2, and the integrated heavy dual tail for J(J+1)/m²>2 is nonnegative. A spectrum restricted to J(J+1)/m²<=2 on these arcs is one sufficient hypothesis.",
                hard_cutoff_alone_suffices=False,
                dual_tail_integrand="int_mu^(1/2) p*[z^-2*(2-p²*z)*P_J(1-2*p²*z) - 7/8] dp, z=1/m², against dmu",
                rational_certificate=dict(a=str(a),mu_range="0<mu<=1/4",
                    casimir_impact_squared_max="2",legendre_lower="1/2",
                    heavy_kernel_lower="7/8",relative_to_g0=str(beta),
                    min_integral_weight="3/32",C_log=str(C),C0="0"),
                sharper="g0 <= (32/7)*log(1/(2*mu))/(1/4-mu²)",
                bound=f"g0 <= ({C})*log(1/mu), M=1",
                hard_support_obstruction="h=psi/p vanishes below mu; Gaussian radial Fourier inversion excludes a nonzero everywhere-positive impact transform.",
                unrestricted_gravitational_bound=None,
                source="https://arxiv.org/abs/2102.08951 section 3.7")


def screened_4d():
    """A different, all-spin IR-regulated arc hypothesis with an exact log wall.

    The only altered input in this conditional implication is the low side
    of the gravity arc, 1/(p²+mu²). Arcs of an actual graviton-mass regulator
    must be derived separately. This hypothesis does not follow by replacing
    the integration interval on the original massless dispersion relation.
    """
    from extract_lean_certs import r,z
    from gravity_rational import bernstein_table,beta_int
    delta=sp.Poly(1-r*r*z,r,z)
    num=sp.Poly((1-r)**3,r,z)*(1+delta)*(delta+sp.Poly(z,r,z))
    for k in range(1,4):
        num=delta*num.diff(r)-k*delta.diff(r)*num
    cs=bernstein_table(-num,*num.degree_list())
    assert min(cs)>=0
    I=beta_int(1,3)-beta_int(3,3)
    assert I==Q(3,70)
    return dict(hypothesis="Gravity arc has low side 1/(p²+mu²), the same positive heavy kernel z^-2(2-y)P, and the improved B0 arc holds. This is a screened-arc model, not a theorem deriving a regulator for the massless amplitude.",
                gravity_smear="wG=p(1-p)^3, w0=wG(1-p²), 0<=p<=1",
                F="(1-p)^3(2-y)(1+z-y)/(1-y), y=p²z; scalar term positive and angular multiplier z^-2(1-z)>=0",
                proof="(-d/dp)^3 F has nonnegative numerator Bernstein coefficients. F is a positive mixture of (h-p)_+², positive definite in R³. At z=1 use continuity. For mu<=1/2 split at mu; the gravity integral is at most 1/2 + log(1/mu) - (1-mu) <= log(1/mu).",
                derivative_numerator_bernstein=[str(x) for x in cs],
                degrees=list(map(int,num.degree_list())),denominator="(1-p²z)^4",
                g0_measurement=str(I),C_log=str(1/I),C0="0",mu_range="0<mu<=1/2",
                bound="g0 <= (70/3) log(1/mu)",all_even_spins=True,all_m_squared_ge_1=True)


@lru_cache(None)
def support(d,level,direction,split=4):
    try:
        c=exact_support(d,level,direction,split=split)
    except ArithmeticError:
        return None
    if c is not None:
        c["degree"]=level
    return c


def ratio_program(d,vs):
    directions={(0,-1,0),(0,1,0)}
    for second in (1,2):
        for i in range(-4,5):
            for j in range(-4,5):
                if math.gcd(abs(i),abs(j))==1:
                    n=[i,0,0]; n[second]=j
                    directions.add(tuple(n))
    candidates=[]
    for v in sorted(directions):
        cands=[item for l in (4,6,8) if (item:=support(d,l,v)) is not None]
        best=min(cands,key=lambda c:(Q(c["upper"]),-c["degree"]))
        gap=mpq(best["upper"])-sum(n*x/vs[0] for n,x in zip(v,vs[1:4]))
        assert gap>0
        candidates.append(dict(**best,VS_margin_per_g0=mp.nstr(gap,65)))
    lower=[dict(degree=l,lower=str(-Q(support(d,l,(0,-1,0))["upper"]))) for l in range(1,9)]
    return dict(certificates=candidates,g3_over_g0_lower=lower,
                smallest_VS_margin=mp.nstr(min(mp.mpf(c["VS_margin_per_g0"]) for c in candidates),65))


def refine_mesh(d,group,vs):
    improved=[]
    for previous in group["certificates"]:
        v=tuple(map(int,previous["direction"]))
        # Sample no masses here: each subinterval has its whole Bernstein
        # polynomial checked. A finer subdivision weakens the sufficient test.
        splits=(16,32,48,64) if v==(0,-1,0) else (8,)
        cands=[previous]+[c for n in splits if (c:=support(d,8,v,split=n)) is not None]
        best=min(cands,key=lambda c:Q(c["upper"]))
        gap=mpq(best["upper"])-sum(n*x/vs[0] for n,x in zip(v,vs[1:4]))
        assert gap>0
        improved.append(dict(**{k:x for k,x in best.items() if k!="VS_margin_per_g0"},
                             VS_margin_per_g0=mp.nstr(gap,65)))
        if v==(0,-1,0):
            group["g3_over_g0_lower"][-1]={"degree":8,"lower":str(-Q(best["upper"])),
                                            "mass_intervals":best.get("mass_intervals",4)}
    group["certificates"]=improved
    group["smallest_VS_margin"]=mp.nstr(min(mp.mpf(c["VS_margin_per_g0"]) for c in improved),65)
    return group


def moment_envelope():
    # The moment-only hull of (x,x²), x=z²/2 and 0<=x<=1/2, is exact.
    # Every tangent has a rational-polynomial kernel when t is rational.
    return dict(axes=["u=g2/g0","v=g4/g0"],domain="0<=u<=1/2, u²<=v<=u/2",
                tangent="For any rational t, v-2*t*u+t²>=0. Kernel (z²/2-t)^2.",
                chord="u/2-v>=0. Kernel z²(1-z²)/4.",
                scope="Sharp for the forward mass moments alone; full crossing and gravity may remove points.",
                VS_lower_margin=mp.nstr(mp.zeta(7)/(4*mp.zeta(3))-(mp.zeta(5)/(2*mp.zeta(3)))**2,65),
                VS_upper_margin=mp.nstr((mp.zeta(5)-mp.zeta(7))/(4*mp.zeta(3)),65))


def gravity_program(d):
    # The finite search discovers reproducible rational vertices; each is
    # verified before selection. The minimum is an outer bound.
    trials={5:[(Q(1),8,1),(Q(1),6,0)],
            6:[(Q(1),8,1),(Q(1),6,0)],
            10:[(Q(99,100),8,1),(Q(199,200),8,1),(Q(99,100),6,1)]}
    good=[]
    for a,k,depth in trials[d]:
        sol=optimise(d,a,k,moment_contact=False,absorb=True,refine=depth)
        if sol:
            good.append(sol)
    return min(good,key=lambda x:Q(x["g0_upper"]))


def main():
    qs=argparse.ArgumentParser(description=__doc__)
    qs.add_argument("--verify",action="store_true")
    qs.add_argument("--refresh-gravity",action="store_true",
                    help="Reuse saved exact ratio faces, optimize the gravity smears, then replay the entire file.")
    args=qs.parse_args()
    dest=ROOT/"results/lean_certificates_r2.json"
    if args.verify:
        verify_saved(dest)
        return
    vs=high_precision_vs()
    result=dict(schema=2,gravity={},ratio={},regulated_4d=regulated_4d(),screened_4d=screened_4d(),
                g2_g4_envelope=moment_envelope(),
                references=["https://arxiv.org/abs/2102.08951"],
                ratio_proof="z in the recorded number of equal subintervals of [0,1] (default 4), Bernstein degree max(4,null degree); J=0,2,4,6 plus nonnegative power expansion J=8+q. Kernel = upper - direction dot contact + null multipliers times nulls in dnu.",
                gravity_proof="p=a*r, z=1/m², wG and w0=p^(D-3)(1-r)^order times listed polynomials (ascending powers). Let F be the angular density of the compound kernel after removing positive w-free factors. For k=floor((D-1)/2)+1, (-d/d(r²))^k[-dF/dr]>=0 by the recorded Bernstein test. With endpoint jets this represents F as a positive mixture of overlap kernels of two balls in dimension 2k-1. Restriction to the radius-m/2 sphere gives positive coefficients at every J. The scalar remainder is separately certified. For a=1 use continuity from z<1 at z=1.",
                benchmark={f"g{i}":mp.nstr(x,70) for i,x in zip((0,2,3,4,5),vs)})
    if args.refresh_gravity:
        result["ratio"]=json.loads(dest.read_text())["ratio"]
    for d in (4,5,6,10):
        print(f"Certifying D={d}",flush=True)
        if not args.refresh_gravity:
            result["ratio"][d]=ratio_program(d,vs)
        key=d if d in result["ratio"] else str(d)
        result["ratio"][key]=refine_mesh(d,result["ratio"][key],vs)
        if d>=5:
            sol=gravity_program(d)
            sol["VS_absolute_margin"]=mp.nstr(mpq(sol["g0_upper"])-vs[0],65)
            assert mp.mpf(sol["VS_absolute_margin"])>0
            group=result["ratio"].get(d,result["ratio"].get(str(d)))
            upper=Q(sol["g0_upper"])
            lower=Q(group["g3_over_g0_lower"][-1]["lower"])
            sol["absolute_intervals"]={"g0":["0",str(upper)],"g2":["0",str(upper/2)],
                                       "g3":[str(upper*lower),str(3*upper/2)],
                                       "g4":["0",str(upper/4)]}
            result["gravity"][d]=sol
    dest.write_text(json.dumps(result,indent=2)+"\n")
    verify_saved(dest)


def verify_saved(path):
    """Replay saved rational data with no LP solve; check the JSON itself."""
    data=json.loads(path.read_text())
    assert data["regulated_4d"]==regulated_4d()
    assert data["screened_4d"]==screened_4d()
    vs=high_precision_vs()
    assert data["g2_g4_envelope"]==moment_envelope()
    for ds,rgroup in data["ratio"].items():
        for c in rgroup["certificates"]:
            rows,labels=tableau(int(ds),c["degree"],c.get("mass_intervals",4),c.get("spin_tail",8))
            v=list(map(Q,c["direction"]))
            xs=[Q(c["upper"]),*(-v0 for v0 in v),*(Q(c["null_multipliers"][k]) for k in labels)]
            assert min(sum(i*j for i,j in zip(row,xs)) for row in rows)>=0
            assert mpq(c["upper"])-sum(mpq(a)*b/vs[0] for a,b in zip(v,vs[1:4]))>0
            assert Q(c["strict_upper"])-Q(c["upper"])==Q(c["strict_margin_per_unit_g0"])>0
    verify_gravity(data["gravity"],vs)
    print(f"Replayed {sum(len(x['certificates']) for x in data['ratio'].values())} exact ratio faces and {len(data['gravity'])} gravity witnesses in {path}",flush=True)


def verify_gravity(gravity,vs):
    from gravity_rational import angular_numerator, refined_table, beta_int
    from extract_lean_certs import r,z
    for ds,s in gravity.items():
        d,a,n=int(ds),Q(s["a"]),s["order"]
        absorb=s["absorb_remainder"]
        A,B=s["gravity_poly"],s["contact_poly"]
        kmax=len(B)-1
        poly=sum((x*angular_numerator(d,a,n,j,contact,s["criterion"],absorb,s.get("dimension_lifts",0))
                  for contact,X in ((False,A),(True,B)) for j,x in enumerate(X)),start=sp.Poly(0,r,z))
        for term in s.get("positive_marginals",[]):
            assert term["coefficient"]>=0 and term["mass_power"]>=0 and term["steps"]>=1
            poly+=term["coefficient"]*angular_numerator(d,a,n,0,False,s["criterion"],absorb,
                      s.get("dimension_lifts",0),(term["steps"],term["mass_power"]))
        bco=refined_table(poly,*s["bernstein_degrees"],s.get("subdivision_depth",0))
        assert min(bco)>=0
        assert Q(s["strict_upper"])>Q(s["g0_upper"]) and mpq(s["g0_upper"])>vs[0]
        if s["endpoint_atom"]:
            assert all(sum(A)*(1-a*a*Q(i,2))-sum(B)*int(i==2)>=0 for i in range(3))
        if s["remainder_test"]=="contact Bernstein":
            rem=[sum(Q(math.comb(i,j),math.comb(kmax,j))*B[j] for j in range(i+1)) for i in range(kmax+1)]
        else:
            v=d+1+4*r
            rem=list(sp.Poly(sum(x*sp.rf(v+1,j)*sp.rf(v+n+j+2,kmax-j) for j,x in enumerate(B)),r).all_coeffs())
        assert min(rem)>=0 and max(rem)>0
        g=sum(x*a**(d-4)*beta_int(d-5+i,n) for i,x in enumerate(A))
        h=sum(x*a**(d-2)*beta_int(d-3+i,n) for i,x in enumerate(B))
        assert g==Q(s["gravity_integral"]) and h==Q(s["normalization_integral"])>0 and g/h==Q(s["g0_upper"])



if __name__=="__main__":
    main()
