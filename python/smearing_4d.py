"""D=4 massless-pole smearing test and infrared-finite homogeneous constraints.

In the large-mass, large-spin limit b=2J/m fixed, the leading gravity
kernel is the radial Fourier transform of h(p)=psi(p)/p in two transverse
dimensions. For a continuous compactly supported h, h(0)=0 and positivity
of its transform at every b force h=0. To see this without assuming absolute
integrability of its transform, multiply the transform by exp(-eps*b*b),
integrate b db, and use the Gaussian approximate identity at the origin.
A nonzero nonnegative transform has a strictly positive limiting integral.
Finite pole action int psi(p)/p² dp requires h(0)=0 for regular weights.

Polynomial forward contact nulls are subleading at fixed b if their heavy
moments converge. This obstruction applies to regular smearing of the
leading gravity arc. It does not establish a theorem about all possible
IR-safe observables. See Caron-Huot et al., arXiv:2102.08951 sections 3.7-8.
"""
import json
from fractions import Fraction as Q

import mpmath as mp
import sympy as sp

from extract_lean_certs import ROOT, exact_support


def run():
    mp.mp.dps=80
    p=sp.symbols("p")
    psi=p**3*(1-p)**4
    gravity=sp.integrate(psi/p**2,(p,0,1))
    # m²=1, J=4 is already a negative *finite* partial wave at this weight.
    kernel=(2-p*p)*sp.legendre(4,1-2*p*p)
    counter=sp.integrate(psi*kernel,(p,0,1))
    numerical=mp.quad(lambda x:x**3*(1-x)**4*(2-x*x)*
                       mp.legendre(4,1-2*x*x),[0,1])
    assert counter<0 and abs(numerical-mp.mpf(int(counter.p))/int(counter.q)) < mp.mpf("1e-70")
    impact=mp.quad(lambda x:x**3*(1-x)**4*mp.besselj(0,8*x),[0,1])
    lower=exact_support(4,4,(0,-1,0))
    z3,z5=mp.zeta(3),mp.zeta(5)
    vs=(2*z3,z5,2*z3**2)
    lower_value=Q(lower["upper"])
    assert -mp.mpf(lower_value.numerator)/lower_value.denominator*vs[0]<vs[2]<3*vs[1]
    result=dict(dimension=4,regime="tree, flat space, m²>=1, 8πG=1",
                gravity_absolute_upper=None,
                reason="With continuous h(p)=psi(p)/p, finite pole action gives h(0)=0. A nonzero nonnegative radial transform at every impact parameter implies h(0)>0 by Gaussian inversion.",
                source="https://arxiv.org/abs/2102.08951, section 3.7",
                smear=dict(psi="p^3(1-p)^4 on [0,1]",pole_action=str(gravity),
                           finite_mass_counterexample=dict(m_squared=1,J=4,heavy_action=str(counter),
                                                          quadrature=mp.nstr(numerical,65)),
                           impact_b=8,hankel_transform=mp.nstr(impact,65)),
                infrared_finite_contact_bounds=["g0 >= 0","0 <= 2*g2 <= g0",
                                                "g3 <= 3*g2",f"g3 >= -({lower['upper']})*g0"],
                lower_certificate=lower,vs_strictly_inside_contact_bounds=True)
    path=ROOT/"results/sdp_4d_smearing.json"
    path.write_text(json.dumps(result,indent=2)+"\n")
    return path


if __name__=="__main__":
    print(run())
