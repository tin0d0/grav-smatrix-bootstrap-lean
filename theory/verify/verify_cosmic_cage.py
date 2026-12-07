#!/usr/bin/env python3
"""verify_cosmic_cage.py -- checks for theory/cosmic_causality_cage.md  (Phase 11)

Class:  S = int sqrt(-g) [ (1/2) F(phi) R + K(phi, X) ] + S_m,   X = -(1/2)(d phi)^2,   M_Pl = 1,
        flat FRW, dust rho_m = rho_m0 a^-3 (minimally coupled in this frame).   N = ln a,  ' = d/dN,
        eps = -H'/H,  alpha_M = F'/F,  D = F/F_* - 1  (F_* = the Planck mass^2 the observer uses, i.e. local G).

 E  background equations derived from the minisuperspace action (sympy), with and without braiding G3(X) box phi
 Q  static weak-field (quasi-static) response derived from the second-order action: Sigma, mu, gamma
 T  tensor propagation and the GW/EM distance ratio
 I  the cage: exact identities (linear differential inequality for F), equivalent forms, weak form
 M  an explicit model of the class integrated numerically: identities hold on a real solution with phantom crossing
 R  reconstruction (sufficiency): any F obeying the strict cage is realised by a canonical K = X - V(phi)
 B  bounds for a DESI-like w0-wa expansion history (illustrative inputs): constant offset, rigorous weak-form
    lower bound, LP minimum; screened and unscreened
 S  type Ia supernova luminosity shift: exact apparent expansion rate, linear formula, sign table

Exit code 0 iff every check passes.
"""
import sys, time
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp, cumulative_trapezoid
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
from sympy.calculus.euler import euler_equations

T0 = time.time(); NPASS = NFAIL = 0
def check(name, ok, info=""):
    global NPASS, NFAIL
    ok = bool(ok); NPASS += ok; NFAIL += (not ok)
    print("[%s] %-4s %s" % ("PASS" if ok else "FAIL", name, info), flush=True)
Z = lambda e: sp.simplify(e) == 0

# ====================================================================================================
print("=== E: background equations from the action ===")
a0, a1, a2, a3, a4, n0, n1, n2, n3, p0, p1, p2, p3, p4, rho0, g1, g2, Xv = sp.symbols("a0 a1 a2 a3 a4 n0 n1 n2 n3 p0 p1 p2 p3 p4 rho0 g1 g2 Xv")
jet = {a0: a1, a1: a2, a2: a3, a3: a4, n0: n1, n1: n2, n2: n3, p0: p1, p1: p2, p2: p3, p3: p4}
Dt = lambda e: sum(sp.diff(e, q)*dq for q, dq in jet.items())
Fs = sp.Function("F")(p0)
cs = sp.symbols("c0:12")
Kpoly = sum(cs[3*j + i]*p0**i*Xv**j for i in range(3) for j in range(4))        # K = sum c_ij phi^i X^j, 12 free coefficients
Xs = p1**2/(2*n0**2)
Rmini = 6*(a2/(a0*n0**2) - a1*n1/(a0*n0**3) + a1**2/(a0**2*n0**2))
box = -(p2/n0**2 - p1*n1/n0**3 + 3*a1*p1/(a0*n0**2))
G3 = g1*Xv + g2*Xv**2
def EL(L):
    EN = sp.diff(L, n0) - Dt(sp.diff(L, n1))
    Ea = sp.diff(L, a0) - Dt(sp.diff(L, a1)) + Dt(Dt(sp.diff(L, a2)))
    Ep = sp.diff(L, p0) - Dt(sp.diff(L, p1)) + Dt(Dt(sp.diff(L, p2)))
    return [sp.expand(e.subs({n0: 1, n1: 0, n2: 0, n3: 0})) for e in (EN, Ea, Ep)]
L0 = n0*a0**3*(Fs/2*Rmini + Kpoly.subs(Xv, Xs)) - n0*rho0
EN, Ea, Ep = EL(L0)
Hh = a1/a0; Hd = a2/a0 - Hh**2; X0 = p1**2/2
KX = sp.diff(Kpoly, Xv).subs(Xv, X0); K0 = Kpoly.subs(Xv, X0)
F1 = sp.diff(Fs, p0); Fd = F1*p1; Fdd = sp.diff(Fs, p0, 2)*p1**2 + F1*p2
C1 = 3*Fs*Hh**2 + 3*Hh*Fd - rho0/a0**3 - (2*X0*KX - K0)
C2 = 2*Fs*Hd + 3*Fs*Hh**2 + Fdd + 2*Hh*Fd + K0
check("E1", Z(EN/a0**3 - C1), "lapse equation:  3 F H^2 + 3 H dF/dt = rho_m + (2 X K_X - K)")
check("E2", Z(Ea/(3*a0**2) - C2), "scale-factor equation:  2 F dH/dt + 3 F H^2 + d2F/dt2 + 2 H dF/dt = -K")
check("E3", Z(C2 - C1 - (2*Fs*Hd + Fdd - Hh*Fd + rho0/a0**3 + 2*X0*KX)),
      "difference:  -2 F dH/dt = rho_m + 2 X K_X + d2F/dt2 - H dF/dt     (the only equation the cage uses)")
check("E4", Z(Dt(EN) - (a1*Ea + p1*Ep)), "Noether identity d/dt(E_N) = da/dt E_a + dphi/dt E_phi: the scalar equation follows wherever dphi/dt != 0")
ENb, Eab, Epb = EL(L0 + n0*a0**3*G3.subs(Xv, Xs)*box)
rhoG = sp.simplify(-(ENb - EN)/a0**3); pG = sp.simplify((Eab - Ea)/(3*a0**2))
GX = sp.diff(G3, Xv).subs(Xv, X0)
check("E5", Z(rhoG + 3*Hh*p1**3*GX) and Z(pG - p1**2*p2*GX) and Z(rhoG + pG - GX*p1**2*(p2 - 3*Hh*p1)),
      "braiding K + G3(X) box phi:  rho_G + p_G = G_X (dphi/dt)^2 (d2phi/dt2 - 3 H dphi/dt): linear in d2phi/dt2, so of either sign")

# ====================================================================================================
print("=== Q: quasi-static response from the second-order static action ===")
x, e, k, F0, Fp, KXs, M2, r = sp.symbols("x e k F0 F_phi K_X M2 r", positive=True)
Ps, Ph, dl, rh = [sp.Function(nm)(x) for nm in ("Ps", "Ph", "dl", "rh")]
co = sp.symbols("t x y z")
co = (co[0], x, co[2], co[3])
gm = sp.diag(-(1 + 2*e*Ps), 1 - 2*e*Ph, 1 - 2*e*Ph, 1 - 2*e*Ph); gi = gm.inv()
Gam = [[[sum(gi[i, l]*(sp.diff(gm[l, j], co[m]) + sp.diff(gm[l, m], co[j]) - sp.diff(gm[j, m], co[l])) for l in range(4))/2
         for m in range(4)] for j in range(4)] for i in range(4)]
def Ric(j, m):
    return sum(sp.diff(Gam[i][j][m], co[i]) - sp.diff(Gam[i][j][i], co[m])
               + sum(Gam[i][i][l]*Gam[l][j][m] - Gam[i][m][l]*Gam[l][j][i] for l in range(4)) for i in range(4))
SR = sp.sqrt((1 + 2*e*Ps)*(1 - 2*e*Ph)**3)*sum(gi[j, j]*Ric(j, j) for j in range(4))
SRs = sp.series(SR, e, 0, 3).removeO()
SR1 = sp.simplify(SRs.coeff(e, 1)); SR2 = sp.simplify(SRs.coeff(e, 2))
check("Q1", Z(SR1 - (4*sp.diff(Ph, x, 2) - 2*sp.diff(Ps, x, 2))), "sqrt(-g) R at first order = 4 Phi'' - 2 Psi''   (ds^2 = -(1+2Psi)dt^2 + (1-2Phi)dx^2)")
L2 = F0*SR2/2 + Fp*dl*SR1/2 - KXs/2*sp.diff(dl, x)**2 - M2/2*dl**2 - rh*Ps
eqs = euler_equations(L2, [Ps, Ph, dl], x)
A, B, Cc = sp.symbols("A B C"); wv = sp.exp(sp.I*k*x)
lin = [sp.simplify((q.lhs - q.rhs).subs({Ps: A*wv, Ph: B*wv, dl: Cc*wv, rh: r*wv}).doit()/wv) for q in eqs]
sol = sp.solve(lin, [A, B, Cc], dict=True)[0]
PsiGR = -r/(2*k**2)
mu_k = sp.simplify(sol[A]/PsiGR); Sig_k = sp.simplify((sol[A] + sol[B])/(2*PsiGR)); gam_k = sp.simplify(sol[B]/sol[A])
check("Q2", Z(Sig_k - 1/F0), "lensing: Sigma = 1/F exactly, for every k, K_X and scalar mass")
check("Q3", Z(mu_k - (1/F0)*(1 + Fp**2*k**2/((2*F0*KXs + 3*Fp**2)*k**2 + 2*F0*M2))),
      "growth: mu = (1/F)[1 + F_phi^2 k^2/((2 F K_X + 3 F_phi^2) k^2 + 2 F M^2)]  >= 1/F  when 2 F K_X + 3 F_phi^2 > 0")
check("Q4", Z(gam_k - (F0*KXs*k**2 + F0*M2 + Fp**2*k**2)/(F0*KXs*k**2 + F0*M2 + 2*Fp**2*k**2)),
      "slip: Phi/Psi = (F K_X k^2 + F M^2 + F_phi^2 k^2)/(F K_X k^2 + F M^2 + 2 F_phi^2 k^2)")
om = sp.symbols("omega", positive=True)
bd = {F0: p0, Fp: 1, KXs: om/p0, M2: 0}
check("Q5", Z(mu_k.subs(bd) - (2*om + 4)/((2*om + 3)*p0)) and Z(gam_k.subs(bd) - (om + 1)/(om + 2)),
      "Brans-Dicke limit: G_eff = (2w+4)/((2w+3) phi), gamma_PPN = (w+1)/(w+2); f(R) (w=0): mu F = 4/3")
aM, kap = sp.symbols("alpha_M kappa", positive=True)
Hs, Xp = sp.symbols("H Xp", positive=True)          # F_phi^2 = F^2 alpha_M^2 H^2/(2X);  kappa = 2 X K_X/(3 F H^2)
rel = {Fp: F0*aM*Hs/sp.sqrt(2*Xp), KXs: 3*kap*F0*Hs**2/(2*Xp), M2: 0}
check("Q6", Z(mu_k.subs(rel)*F0 - 1 - aM**2/(3*(2*kap + aM**2))),
      "massless limit in cosmological variables: mu F = 1 + alpha_M^2/(3(2 kappa + alpha_M^2)) in [1, 4/3],  kappa = (rho_phi + p_phi)/(3 F H^2)")
mu_, Sg = sp.symbols("mu Sigma", positive=True)
ksol = sp.solve(sp.Eq(mu_/Sg, 1 + aM**2/(3*(2*kap + aM**2))), kap)[0]
check("Q7", Z(ksol - aM**2*(4*Sg - 3*mu_)/(6*(mu_ - Sg))), "inverse: kappa = alpha_M^2 (4 Sigma - 3 mu)/(6 (mu - Sigma));  kappa >= 0  <=>  Sigma <= mu <= (4/3) Sigma")

# ====================================================================================================
print("=== T: tensor modes ===")
eta = sp.symbols("eta"); kk = sp.symbols("k", positive=True)
af, Ff, chi = [sp.Function(nm)(eta) for nm in ("a", "F", "chi")]
h = chi/(af*sp.sqrt(Ff))
lhs = sp.diff(h, eta, 2) + (2*sp.diff(af, eta)/af + sp.diff(Ff, eta)/Ff)*sp.diff(h, eta) + kk**2*h
amp = af*sp.sqrt(Ff)
check("T1", Z(lhs*amp - (sp.diff(chi, eta, 2) + (kk**2 - sp.diff(amp, eta, 2)/amp)*chi)),
      "h'' + (2 a'/a + F'/F) h' + k^2 h = 0  <=>  chi = a sqrt(F) h obeys chi'' + (k^2 - (a sqrt F)''/(a sqrt F)) chi = 0:  h ~ 1/(a sqrt F)")
zz = sp.symbols("z", positive=True); Fz = sp.Function("F")(zz)
expo = sp.integrate(sp.Rational(1, 2)*(-(1 + zz)*sp.diff(sp.log(Fz), zz))/(1 + zz), zz)
check("T2", Z(sp.diff(expo + sp.log(Fz)/2, zz)), "exp( (1/2) int_0^z alpha_M dz'/(1+z') ) = sqrt(F(0)/F(z)) = d_L^GW/d_L^EM   (alpha_M = -(1+z) dlnF/dz)")

# ====================================================================================================
print("=== I: the cage ===")
N = sp.symbols("N", real=True); Fstar, rm0 = sp.symbols("F_star rho_m0", positive=True)
FN, HN, chiN = [sp.Function(nm)(N) for nm in ("F", "H", "chi")]
epsN = -sp.diff(HN, N)/HN; rhom = rm0*sp.exp(-3*N)
Lop = lambda f: sp.diff(f, N, 2) - (1 + epsN)*sp.diff(f, N) - 2*epsN*f
cage = Lop(FN) + rhom/HN**2                                   # = -2 X K_X / H^2
Fdot = HN*sp.diff(FN, N); Fddot = HN*sp.diff(Fdot, N); Hdot = HN*sp.diff(HN, N)
check("I1", Z(HN**2*cage - (Fddot - HN*Fdot + 2*FN*Hdot + rhom)),
      "cage operator:  H^2 { F'' - (1+eps) F' - 2 eps F } + rho_m = d2F/dt2 - H dF/dt + 2 F dH/dt + rho_m  = -2 X K_X  <= 0")
Om = rhom/(3*Fstar*HN**2)
rho_eff = 3*Fstar*HN**2 - rhom; p_eff = -2*Fstar*Hdot - 3*Fstar*HN**2
opw = (rho_eff + p_eff)/(3*Fstar*HN**2)                       # (1 + w_eff) Omega_DE
check("I2", Z(opw - (2*epsN - 3*Om)/3), "(1 + w_eff) Omega_DE = (2 eps - 3 Omega_m)/3,  rho_eff := 3 F_* H^2 - rho_m,  p_eff := -2 F_* dH/dt - 3 F_* H^2")
DN = FN/Fstar - 1
check("I3", Z(Lop(DN) - 3*opw - cage/Fstar),
      "D = F/F_* - 1:   D'' - (1+eps) D' - 2 eps D = 3 (1 + w_eff) Omega_DE - 2 X K_X/(F_* H^2)   [exact; valid for every F_*]")
aMN = sp.diff(FN, N)/FN
check("I4", Z(sp.Rational(1, 3)*(sp.diff(aMN, N) + aMN**2 - (1 + epsN)*aMN) + (Fstar/FN - 1)*Om - opw - cage/(3*FN)),
      "alpha_M form:  (1/3)[alpha_M' + alpha_M^2 - (1+eps) alpha_M] + (F_*/F - 1) Omega_m = (1 + w_eff) Omega_DE - kappa")
Gf = sp.Function("G")(N)
expr = (cage - 3*sp.diff(FN, N)**2/(2*FN)).subs(FN, Gf**-2).doit()*Gf**3/2
check("I5", Z(expr - (-sp.diff(Gf, N, 2) + (1 + epsN)*sp.diff(Gf, N) - epsN*Gf + rhom*Gf**3/(2*HN**2))),
      "stability-only cage (2 F K_X + 3 F_phi^2 >= 0) in G = F^(-1/2):  G'' - (1+eps) G' + eps G >= rho_m G^3/(2 H^2)")
check("I6", Z(sp.diff(HN*sp.diff(DN, N)*sp.exp(-N), N) - HN*sp.exp(-N)*(sp.diff(DN, N, 2) - (1 + epsN)*sp.diff(DN, N))),
      "(H D'/a)' = (H/a)[D'' - (1+eps) D']")
Dg = sp.Function("D")(N)
Ladj = sp.diff(chiN, N, 2) + sp.diff((1 + epsN)*chiN, N) - 2*epsN*chiN
bdry = chiN*sp.diff(Dg, N) - sp.diff(chiN, N)*Dg - (1 + epsN)*chiN*Dg
check("I7", Z(sp.diff(bdry, N) - (chiN*Lop(Dg) - Dg*Ladj)),
      "weak form: chi L[D] - D L^dagger[chi] = d/dN[chi D' - chi' D - (1+eps) chi D],  L^dagger chi = chi'' + ((1+eps) chi)' - 2 eps chi")
c_, ee, rr, Dpp = sp.symbols("c eps r Dpp", real=True)
check("I8", Z((-2*ee*c_ - rr) + 2*ee*(c_ + rr/(2*ee))),
      "constant D = c:  cage <=> c >= -r/(2 eps), r = 3(1+w_eff)Omega_DE;  same algebra at an interior minimum (D' = 0, D'' >= 0)")
# Sturm-Liouville form in t = ln(1+z) = -N (solver-astra's variable): U = sqrt(F_*/F), p = e^t H, h = dlnH/dt = eps.
# d/dt = -d/dN, so (p U_t)_t = d/dN(p dU/dN): the two signs cancel.
UN = sp.sqrt(Fstar/FN); pN = sp.exp(-N)*HN
SL = sp.diff(pN*sp.diff(UN, N), N) + pN*epsN*UN - sp.Rational(3, 2)*pN*Om*UN**3
KK = -HN**2*cage                                              # = 2 X K_X on shell (I1)
check("I9", Z(SL - pN*UN**3*(KK + 3*Fdot**2/(2*FN))/(2*Fstar*HN**2)),
      "(p U_t)_t + p h U - (3/2) p Omega_m U^3 = p U^3 [2 X K_X + 3 (dF/dt)^2/(2F)]/(2 F_* H^2),  Omega_m = rho_m/(3 F_* H^2):  >= 0 iff X (2 F K_X + 3 F_phi^2) >= 0")
check("I10", Z(pN*UN**3*(3*Fdot**2/(2*FN))/(2*Fstar*HN**2) - 3*pN*sp.diff(UN, N)**2/UN),
      "the F-part of the defect is 3 p U_t^2/U:  with K_X >= 0 the sharper statement is (p U_t)_t + p h U >= (3/2) p Omega_m U^3 + 3 p U_t^2/U  (= the linear cage)")

# ====================================================================================================
print("=== M: an explicit model of the class ===")
XI, LAM, PHI_I, V0 = -0.05, 0.5, 0.5, 2.0                    # F = 1 + xi phi^2,  K = X - V0 exp(-lam phi)
def model_state(Nv, p, q, rho_m0=1.0):
    F, Fq, Fqq = 1 + XI*p*p, 2*XI*p, 2*XI
    v, v1 = V0*np.exp(-LAM*p), -LAM*V0*np.exp(-LAM*p); rm = rho_m0*np.exp(-3*Nv)
    H2 = (rm + v)/(3*F + 3*Fq*q - q*q/2)                         # E1
    Amat = np.array([[1.0, -q + 3*Fq], [-Fq, 2*F + Fq*q]])       # scalar equation and E3, unknowns (phi'', eps)
    bvec = np.array([-3*q - v1/H2 + 6*Fq, rm/H2 + q*q + Fqq*q*q - Fq*q])
    pp, ep = np.linalg.solve(Amat, bvec)
    return F, Fq, Fqq, H2, rm, pp, ep
solm = solve_ivp(lambda Nv, yv: [yv[1], model_state(Nv, *yv)[5]], [np.log(1e-2), 0.0], [PHI_I, 0.0], rtol=1e-11, atol=1e-13, dense_output=True)
Ng = np.linspace(np.log(0.15), 0.0, 1201); hN = Ng[1] - Ng[0]
st = np.array([model_state(Nv, *solm.sol(Nv)) for Nv in Ng]); ph = np.array([solm.sol(Nv) for Nv in Ng])
Fm, H2m, rmm, ppm, epm = st[:, 0], st[:, 3], st[:, 4], st[:, 5], st[:, 6]
Fprime = st[:, 1]*ph[:, 1]; Fsecond = st[:, 2]*ph[:, 1]**2 + st[:, 1]*ppm
cage_m = Fsecond - (1 + epm)*Fprime - 2*epm*Fm + rmm/H2m
eps_fd = -np.gradient(0.5*np.log(H2m), hN)
check("M1", np.max(np.abs(cage_m + ph[:, 1]**2)) < 1e-9 and np.max(np.abs(eps_fd - epm)[2:-2]) < 1e-5,
      "integrated solution: cage operator = -phi'^2 to %.1e; eps from the equations = -dlnH/dN by finite differences to %.1e"
      % (np.max(np.abs(cage_m + ph[:, 1]**2)), np.max(np.abs(eps_fd - epm)[2:-2])))
Fst = Fm[-1]; Dm = Fm/Fst - 1; Omm = rmm/(3*Fst*H2m); opw_m = (2*epm - 3*Omm)/3; w_m = opw_m/(1 - Omm) - 1
lhs_m = Fsecond/Fst - (1 + epm)*Fprime/Fst - 2*epm*Dm
check("M2", np.max(np.abs(lhs_m - 3*opw_m + ph[:, 1]**2/Fst)) < 1e-9, "identity I3 on the solution (F_* = F today)")
ph_int = np.where(w_m < -1)[0]
check("M3", len(ph_int) > 50 and w_m[-1] > -1 and Fm.min() > 0 and np.all(lhs_m[ph_int] < 0),
      "the solution has w_eff < -1 for a < %.2f and w_eff(today) = %.3f > -1 (Omega_m0 = %.3f): a phantom crossing inside the class; "
      "max |D| = %.4f, alpha_M(today) = %.4f" % (np.exp(Ng[ph_int[-1]]), w_m[-1], Omm[-1], np.abs(Dm).max(), Fprime[-1]/Fm[-1]))
kap_m = ph[:, 1]**2/(3*Fm)
muF = 1 + (Fprime/Fm)**2/(3*(2*kap_m + (Fprime/Fm)**2))
check("M4", np.all(muF >= 1) and np.all(muF <= 4/3 + 1e-12), "on the solution: 1 <= mu F <= 4/3  (max mu F - 1 = %.2e)" % (muF.max() - 1))
Um = np.sqrt(Fst/Fm); pm = np.exp(-Ng)*np.sqrt(H2m)
SLfd = np.gradient(pm*np.gradient(Um, hN), hN) + pm*epm*Um - 1.5*pm*Omm*Um**3            # from U(N), H(N) alone
Up = -Um*Fprime/(2*Fm); Upp = -Up*Fprime/(2*Fm) - Um*(Fsecond/(2*Fm) - Fprime**2/(2*Fm**2))
SLex = pm*(Upp - (1 + epm)*Up + epm*Um - 1.5*Omm*Um**3)                                 # same, derivatives from the equations
SLrhs = pm*Um**3*(ph[:, 1]**2 + 1.5*Fprime**2/Fm)/(2*Fst)
errSL = (np.max(np.abs(SLex - SLrhs))/np.max(SLrhs), np.max(np.abs(SLfd - SLrhs)[3:-3])/np.max(SLrhs))
check("M5", errSL[0] < 1e-8 and errSL[1] < 1e-3 and np.all(SLex > 0),
      "Sturm-Liouville inequality on the solution: defect = p U^3 [phi'^2 + 3 F'^2/(2F)]/(2 F_*) > 0  (rel. err %.1e exact derivatives, %.1e finite differences)" % errSL)

# ====================================================================================================
print("=== B: a DESI-like expansion history (illustrative inputs) ===")
W0, WA, OM0 = -0.752, -0.86, 0.3191                             # DESI DR2 BAO + CMB + DESY5, quoted values; inputs only
def bg(Nv):
    a = np.exp(Nv)
    fde = (1 - OM0)*a**(-3*(1 + W0 + WA))*np.exp(-3*WA*(1 - a)); E2 = OM0*a**-3 + fde
    w = W0 + WA*(1 - a); Ode = fde/E2; Omv = 1 - Ode
    return dict(a=a, E=np.sqrt(E2), w=w, Ode=Ode, Om=Omv, eps=1.5*(1 + w*Ode), r=3*(1 + w)*Ode)
a_c = 1 + (1 + W0)/WA
Nmin = np.log(0.30); ng = 1401
NB = np.linspace(Nmin, 0.0, ng); hB = NB[1] - NB[0]; b = bg(NB)
deps = np.gradient(b["eps"], hB)
Pconst = -b["r"]/(2*b["eps"])
i_max = int(np.argmax(Pconst))
check("B1", abs(np.max(np.abs(-np.gradient(np.log(b["E"]), hB) - b["eps"])[2:-2])) < 1e-5 and abs(bg(np.log(a_c))["w"] + 1) < 1e-12,
      "w0-wa background: eps = (3/2)(1 + w Omega_DE);  phantom for a < a_c = %.4f (z > %.3f)" % (a_c, 1/a_c - 1))
check("B2", Pconst[i_max] > 0.02, "constant offset needed, sup_a 3|1+w|Omega_DE/(2 eps) = %.4f at z = %.2f:  F_cosmo/F_local >= %.4f (i.e. G_cosmo/G_local <= %.4f)"
      % (Pconst[i_max], 1/b["a"][i_max] - 1, 1 + Pconst[i_max], 1/(1 + Pconst[i_max])))

def weak_bound(N1, N2, pq=None):
    m = (NB >= N1) & (NB <= N2); u = (NB[m] - N1)/(N2 - N1)
    chi = np.sin(np.pi*u)**2 if pq is None else u**pq[0]*(1 - u)**pq[1]
    chi1 = np.gradient(chi, hB); chi2 = np.gradient(chi1, hB)
    Ld = chi2 + (1 + b["eps"][m])*chi1 + deps[m]*chi - 2*b["eps"][m]*chi
    return np.trapezoid(-chi*b["r"][m], NB[m])/np.trapezoid(np.abs(Ld), NB[m])
def drift_bound(N1, N2, pq):
    m = (NB >= N1) & (NB <= N2); u = (NB[m] - N1)/(N2 - N1)
    chi = u**pq[0]*(1 - u)**pq[1]; chi1 = np.gradient(chi, hB)
    den = np.trapezoid(np.abs(chi1 + (1 + b["eps"][m])*chi), NB[m]) + 2*np.trapezoid(b["eps"][m]*chi*np.abs(NB[m]), NB[m])
    return np.trapezoid(-chi*b["r"][m], NB[m])/den
Nc = np.log(a_c); best = (0, None, None); bestA = (0, None, None)
for N1 in np.linspace(Nmin, Nc - 0.2, 30):
    for N2 in np.linspace(N1 + 0.15, Nc, 30):
        for pq in (None, (2, 2), (2, 3), (3, 2), (2, 5), (5, 2), (3, 7), (7, 3)):
            v = weak_bound(N1, N2, pq)
            if v > best[0]: best = (v, (N1, N2), pq)
        for pq in ((1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (2, 2)):
            v = drift_bound(N1, N2, pq)
            if v > bestA[0]: bestA = (v, (N1, N2), pq)
d_lb = best[0]; a1_lb = np.exp(best[1][0]); A_lb = bestA[0]
check("B3", d_lb > 0 and A_lb > 0, "rigorous weak-form lower bounds for EVERY F, K of the class (test function on z in [%.2f, %.2f]):  sup |F/F_* - 1| >= %.4f;  unscreened: sup |d(F/F_0)/dln a| >= %.4f"
      % (1/np.exp(best[1][1]) - 1, 1/a1_lb - 1, d_lb, A_lb))

def lp_min(anchor, objective="D"):
    nv = ng + 1                                                   # D_0..D_{ng-1}, bound variable
    rows = (ng - 2) + 2*ng + (2*(ng - 1) if objective == "dD" else 0)
    Aub = lil_matrix((rows + 2*ng, nv)); bub = np.zeros(rows + 2*ng); rix = 0
    for i in range(1, ng - 1):
        ei = b["eps"][i]
        Aub[rix, i - 1] = 1/hB**2 + (1 + ei)/(2*hB); Aub[rix, i] = -2/hB**2 - 2*ei; Aub[rix, i + 1] = 1/hB**2 - (1 + ei)/(2*hB)
        bub[rix] = b["r"][i]; rix += 1
    if objective == "D":
        for i in range(ng):
            Aub[rix, i] = 1; Aub[rix, ng] = -1; rix += 1
            Aub[rix, i] = -1; Aub[rix, ng] = -1; rix += 1
    else:
        for i in range(ng - 1):
            Aub[rix, i + 1] = 1/hB; Aub[rix, i] = -1/hB; Aub[rix, ng] = -1; rix += 1
            Aub[rix, i + 1] = -1/hB; Aub[rix, i] = 1/hB; Aub[rix, ng] = -1; rix += 1
        for i in range(ng):                                      # keep |D| <= 0.5 so that D' ~ alpha_M (1 + D) stays meaningful
            Aub[rix, i] = 1; bub[rix] = 0.5; rix += 1
            Aub[rix, i] = -1; bub[rix] = 0.5; rix += 1
    Aub = csr_matrix(Aub)[:rix]; bub = bub[:rix]
    bounds = [(None, None)]*ng + [(0, None)]
    if anchor: bounds[ng - 1] = (0, 0); bounds[ng - 2] = (0, 0)   # D(1) = 0 and D'(1) = 0
    cost = np.zeros(nv); cost[ng] = 1
    res = linprog(cost, A_ub=Aub, b_ub=bub, bounds=bounds, method="highs")
    return res.fun, res.x[:ng]
d_scr, D_scr = lp_min(False); d_uns, D_uns = lp_min(True); a_uns, D_uns2 = lp_min(True, "dD")
def cage_resid(Dv):
    return (np.gradient(np.gradient(Dv, hB), hB) - (1 + b["eps"])*np.gradient(Dv, hB) - 2*b["eps"]*Dv - b["r"])[3:-3]
check("B4", d_lb <= d_scr + 1e-6 and d_scr <= Pconst[i_max] + 1e-6 and d_scr <= d_uns + 1e-9,
      "SCREENED (no anchor): min sup|D| over z <= %.2f by LP = %.4f;  bracket: weak-form %.4f <= %.4f <= constant offset %.4f" % (1/np.exp(Nmin) - 1, d_scr, d_lb, d_scr, Pconst[i_max]))
iz = lambda zv: int(np.argmin(np.abs(NB + np.log(1 + zv))))
check("B5", d_uns >= d_scr and np.max(D_uns) > 0,
      "UNSCREENED (D = D' = 0 today): min sup|D| = %.4f;  minimiser has F/F_0 - 1 = %+.4f, %+.4f, %+.4f at z = 0.5, 1, 2"
      % (d_uns, D_uns[iz(0.5)], D_uns[iz(1.0)], D_uns[iz(2.0)]))
check("B6", A_lb <= a_uns*1.001,
      "UNSCREENED drift rate: rigorous sup|d(F/F_0)/dln a| >= %.4f;  LP minimum = %.4f  (the z = 0 anchor from LLR/Cassini is 1e-3 and does not bind at z > 0.4)" % (A_lb, a_uns))
# envelope: with D(1) = 0, D'(1) = -eta_0 the solution set is { D_eq + eta_0 G0 - int G s, s >= 0 },  G > 0
def back(rfun, efun, d0, d1, Nend):
    f = lambda Nv, yv: [yv[1], (1 + efun(Nv))*yv[1] + 2*efun(Nv)*yv[0] + rfun(Nv)]
    return solve_ivp(f, [0.0, Nend], [d0, d1], rtol=1e-10, atol=1e-13, dense_output=True)
ef = lambda Nv: bg(Nv)["eps"]; rf = lambda Nv: bg(Nv)["r"]
env = back(rf, ef, 0.0, 0.0, Nmin); Deq = env.sol(NB)[0]
G0 = back(lambda Nv: 0.0, ef, 0.0, -1.0, Nmin).sol(NB)[0]
check("B7", np.all(G0[:-1] > 0) and np.all(np.diff(G0) < 0) and np.all(D_uns <= Deq + 1e-6) and np.all(D_uns2 <= Deq + 1e-6),
      "UNSCREENED envelope: every admissible F has F/F_0 - 1 <= D_eq(a) (+ eta_0 G0(a) if alpha_M(1) = -eta_0): D_eq = %+.4f, %+.4f, %+.4f, G0 = %.3f, %.3f, %.3f at z = 0.5, 1, 2; LP solutions lie below"
      % (Deq[iz(0.5)], Deq[iz(1.0)], Deq[iz(2.0)], G0[iz(0.5)], G0[iz(1.0)], G0[iz(2.0)]))
em = lambda Nv: np.interp(Nv, Ng, epm); rmf = lambda Nv: np.interp(Nv, Ng, 3*opw_m)
envm = back(rmf, em, 0.0, Fprime[-1]/Fst, Ng[0]).sol(Ng)[0]
check("B8", np.all(Dm <= envm + 1e-7) and np.max(envm - Dm) > 1e-4,
      "envelope tested on the integrated model: D_model <= D_envelope (built from the model's own H(a) and alpha_M(1)) everywhere; gap up to %.4f = kinetic energy" % np.max(envm - Dm))
print("       minimal-drift unscreened solution:   z     F/F0-1    Sigma     d_GW/d_EM   dmu_SN(n_L=-3/2)  dmu_SN(n_L=+1.46)")
for zv in (0.3, 0.5, 1.0, 1.5, 2.0):
    Dv = D_uns[iz(zv)]
    print("                                           %.1f   %+.4f   %.4f    %.4f      %+.4f mag       %+.4f mag"
          % (zv, Dv, 1/(1 + Dv), (1 + Dv)**-0.5, 2.5*(-1.5)*np.log10(1 + Dv), 2.5*1.46*np.log10(1 + Dv)))

# R: reconstruction of a canonical model from (H, F) obeying the strict cage
Drec = D_scr + 0.02                                             # strictly inside the cage
cg = (np.gradient(np.gradient(Drec, hB), hB) - (1 + b["eps"])*np.gradient(Drec, hB) - 2*b["eps"]*Drec - b["r"])
Frec = 1 + Drec; H2r = b["E"]**2; rm_r = 3*OM0*np.exp(-3*NB)     # units F_* = H0 = 1
phi1sq = -cg                                                     # phi'^2 = -L[F] (F_* = 1)
inner = slice(5, -5)
Vrec = 3*Frec*H2r + 3*H2r*np.gradient(Frec, hB) - rm_r - H2r*phi1sq/2      # from E1
prec = H2r*phi1sq/2 - Vrec                                                  # p_phi = X - V
C2res = H2r*(-2*b["eps"]*Frec + 3*Frec + np.gradient(np.gradient(Frec, hB), hB) - b["eps"]*np.gradient(Frec, hB) + 2*np.gradient(Frec, hB)) + prec
check("R1", np.all(phi1sq[inner] > 0) and np.max(np.abs(C2res[inner]))/np.max(H2r) < 5e-3,
      "sufficiency: F = F_*(1 + D) with strict cage => phi'^2 = -L[F] > 0 and V from E1 solve E2 (residual %.1e, finite differences): a canonical K = X - V(phi) realises (H, F)"
      % (np.max(np.abs(C2res[inner]))/np.max(H2r)))

# ====================================================================================================
print("=== S: supernova luminosity shift ===")
def apparent(Nf, E, Omv, epsv, Fv, nL):
    hf = Nf[1] - Nf[0]; r_ = (Fv/Fv[-1])**(nL/2)                 # d_inferred = d_true * r,   L ~ G^(n_L), G ~ 1/F
    DM = -cumulative_trapezoid((np.exp(-Nf)/E)[::-1], Nf[::-1], initial=0)[::-1]
    dz = np.gradient(1/np.exp(Nf) - 1, hf)
    Happ = 1/(np.gradient(DM*r_, hf)/dz)
    aMv = np.gradient(np.log(Fv), hf); calD = np.exp(Nf)*E*DM
    dlnH_lin = -(nL/2)*(np.log(Fv/Fv[-1]) - aMv*calD)
    opw_true = (2*epsv - 3*Omv)/3
    opw_app = (2*(-np.gradient(np.log(Happ), hf)) - 3*Omv*E**2/Happ**2)/3
    shift_lin = (nL/3)*(-calD*np.gradient(aMv, hf) + aMv*(2 - (1 - epsv)*calD)) - nL*Omv*(np.log(Fv/Fv[-1]) - aMv*calD)
    return np.log(Happ/E), dlnH_lin, opw_true, opw_app, shift_lin, calD
Nf = np.linspace(np.log(0.3), 0.0, 6001); bb = bg(Nf); amp_s = 1e-3
dl_ex, dl_lin, o_true, o_app, sh_lin, calD = apparent(Nf, bb["E"], bb["Om"], bb["eps"], 1 + amp_s*4*(1 - np.exp(Nf))**2, -1.5)
sl = slice(20, -20)
check("S1", np.max(np.abs(dl_ex - dl_lin)[sl]) < 20*amp_s**2 and np.max(np.abs(o_app - o_true - sh_lin)[sl]) < 60*amp_s**2,
      "H_app = H/(r (1 - (n_L/2) alpha_M a H D_M)), r = (F/F_0)^(n_L/2);  shift of (1+w)Omega_DE = (n_L/3)[-calD alpha_M' + alpha_M (2 - (1-eps) calD)] - n_L Omega_m [ln(F/F_0) - alpha_M calD]: exact vs linear to O(D^2) (%.1e, %.1e)"
      % (np.max(np.abs(dl_ex - dl_lin)[sl]), np.max(np.abs(o_app - o_true - sh_lin)[sl])))
Em = np.sqrt(H2m/H2m[-1]); rowsS = []; okS = True
print("       integrated model (a real theory of the class):  n_L     z    true (1+w)Omega_DE   SN-apparent   a H D_M")
for nL in (-1.5, 1.46):
    dl_ex, dl_lin, o_true, o_app, sh_lin, calD = apparent(Ng, Em, Omm, epm, Fm, nL)
    okS &= np.max(np.abs(o_app - o_true - sh_lin)[20:-20]) < 2e-4
    for zv in (0.5, 1.0, 2.0):
        j = int(np.argmin(np.abs(Ng + np.log(1 + zv))))
        rowsS.append((nL, zv, o_true[j], o_app[j], calD[j]))
        print("                                                       %+.2f   %.1f       %+.5f          %+.5f      %.3f" % rowsS[-1])
sgn = lambda nL: [np.sign(rw[3] - rw[2]) for rw in rowsS if rw[0] == nL]
check("S2", okS and all(x_ == -y_ for x_, y_ in zip(sgn(-1.5), sgn(1.46))),
      "SN-apparent phantom depth differs from the geometric one at first order in the drift, with a sign that flips with the sign of n_L: shifts %s for n_L = -3/2 and the opposite for the Wright-Li sign n_L = +1.46"
      % ["%+.4f" % (rw[3] - rw[2]) for rw in rowsS if rw[0] == -1.5])
check("S3", abs(2.5*(-1.5)*np.log10(1.05) + 0.0795) < 1e-3, "magnitude: Delta mu_SN = (5 n_L/2) log10(F(z)/F_0); a 5%% drift is %+.3f mag (n_L = -3/2), %+.3f mag (n_L = +1.46)"
      % (2.5*(-1.5)*np.log10(1.05), 2.5*1.46*np.log10(1.05)))

print("\n%d checks passed, %d failed   [%.0f s]" % (NPASS, NFAIL, time.time() - T0))
sys.exit(0 if NFAIL == 0 else 1)
