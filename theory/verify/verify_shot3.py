#!/usr/bin/env python3
"""verify_shot3.py -- checks for theory/shot3_sub3_unconditional_and_1loop.md  (Phase 10, shot #3)

Units 8*pi*G = M = 1.  x = p^2, z = 1/m^2 in (0,1], y = z*x, X = 1-2y, P_J = P_J^(D) (Gegenbauer, P_J(1)=1).

PART A  (exact / high precision)  single-shell family theorem, every D0 > 5 and every D >= D0:
            g0 <= B(D0) = (2/3)(2 + e_beta) * 2(D0-4)/(D0-5),   beta = (D0-3)/2,  e_beta = E_Beta(beta,beta)[R/(1+R)]
            rational corollary  g0 <= (28/9)(D-4)/(D-5)  for all D >= 6.
PART B  (floating-point LP, NOT a theorem)  the best bound any smeared functional of the two-rule class
            (B_{-2} + improved B_0, polynomial weights of degree 6) can give, with and without the null X4'.
PART C  (exact algebra + high precision)  one-loop N=8 amplitude in D = 4 - 2 eps: box sum, Weinberg pole,
            IR running of the finite remainder, absorptive part from 4D unitarity, the D=4 obstruction.

Exit code 0 iff every check passes.   Optional:  --dump <path>  writes the exact constants as JSON.
"""
import sys, json, time, math
import numpy as np, sympy as sp, mpmath as mp
from scipy.optimize import linprog
from scipy.special import jv, gamma as sgamma
from numpy.polynomial import chebyshev as Ch
from numpy.polynomial.legendre import leggauss

T0 = time.time()
mp.mp.dps = 40
NPASS = NFAIL = 0
def check(name, ok, info=""):
    global NPASS, NFAIL
    ok = bool(ok)
    NPASS += ok; NFAIL += (not ok)
    print("[%s] %-6s %s" % ("PASS" if ok else "FAIL", name, info), flush=True)

R = sp.Rational
DIMS = (6, 7, 8, 9, 10, 11, 12)

def Psym(D, J, X):
    lam = R(D - 3, 2)
    return sp.expand(sp.gegenbauer(J, lam, X)/sp.gegenbauer(J, lam, 1))
def Pmp(D, J, X):
    a, b = mp.mpf(1), mp.mpf(X)          # three-term recurrence (robust at zeros of P_J)
    if J == 0: return a
    for n in range(1, J):
        a, b = b, ((2*n + D - 3)*X*b - n*a)/(n + D - 3)
    return b

# ====================================================================================================
# PART A
# ====================================================================================================
print("=== PART A: single-shell family theorem (all D >= 6) ===")

# A1  Gegenbauer product formula at coincident points = positivity of the shell measure
#     E_{Beta(beta,beta)}[ P_J^(D0)(1 - 2 z x) ] = [ P_J^(D0)(sqrt(1-z)) ]^2
worst = mp.mpf(0)
for D0 in DIMS:
    kap = mp.mpf(D0 - 5)/2
    nrm = mp.beta(kap + 1, kap + 1)
    for J in (0, 1, 2, 3, 5, 8, 12):
        for z in (mp.mpf(3)/10, mp.mpf(77)/100, mp.mpf(1)):
            lhs = mp.quad(lambda x: x**kap*(1 - x)**kap*Pmp(D0, J, 1 - 2*z*x), mp.linspace(0, 1, 9))/nrm
            worst = max(worst, abs(lhs - Pmp(D0, J, mp.sqrt(1 - z))**2))
check("A1", worst < mp.mpf(10)**-25, "product formula E[P_J(1-2zx)] = P_J(sqrt(1-z))^2, D0=6..12, J<=12: max err %s" % mp.nstr(worst, 3))

xs_, X_ = sp.symbols("x X")
ok = True
for D0 in (7, 9, 11):
    kap = (D0 - 5)//2
    nrm = sp.integrate(xs_**kap*(1 - xs_)**kap, (xs_, 0, 1))
    for J in range(0, 9):
        for z, c in ((R(3, 4), R(1, 2)), (R(5, 9), R(2, 3)), (R(1), R(0))):
            lhs = sp.integrate(sp.expand(xs_**kap*(1 - xs_)**kap*Psym(D0, J, X_).subs(X_, 1 - 2*z*xs_)), (xs_, 0, 1))/nrm
            ok &= sp.simplify(lhs - Psym(D0, J, X_).subs(X_, c)**2) == 0
check("A1x", ok, "same identity in exact rational arithmetic, D0 = 7, 9, 11, J <= 8, z = 3/4, 5/9, 1")

# A2  ladder  X P_J = [(J+D-3) P_{J+1} + J P_{J-1}]/(2J+D-3)
ok = True
for D in (6, 7, 10, 11, 26):
    for J in range(0, 8):
        lo = Psym(D, J - 1, X_) if J else 0
        ok &= sp.expand(X_*Psym(D, J, X_) - ((J + D - 3)*Psym(D, J + 1, X_) + J*lo)/(2*J + D - 3)) == 0
check("A2", ok, "ladder X*P_J = [(J+D-3)P_{J+1} + J P_{J-1}]/(2J+D-3), D = 6, 7, 10, 11, 26")

# A3  branching D -> D0 with non-negative coefficients (needed only when D > D0)
def connection(D, D0, J):
    target = sp.Poly(Psym(D, J, X_), X_)
    out = []
    rem = target
    for k in range(0, J//2 + 1):
        b = sp.Poly(Psym(D0, J - 2*k, X_), X_)
        c = rem.coeff_monomial(X_**(J - 2*k))/b.coeff_monomial(X_**(J - 2*k))
        out.append(c); rem = rem - c*b
    return out, rem
ok = True
for D, D0 in ((7, 6), (8, 6), (9, 8), (10, 9), (11, 10), (12, 10), (26, 10)):
    for J in range(0, 11):
        cs, rem = connection(D, D0, J)
        ok &= rem.is_zero and all(c >= 0 for c in cs) and sum(cs) == 1
check("A3", ok, "P_J^(D) = sum_k c_k P_{J-2k}^(D0), c_k >= 0, sum c_k = 1 for (D,D0) in (7,6),(8,6),(9,8),(10,9),(11,10),(12,10),(26,10), J <= 10")

# A4  |P_J| <= 1
Xg = np.linspace(-1, 1, 4001); mx = 0.0
for D in DIMS:
    a, b = np.ones_like(Xg), Xg.copy()
    for n in range(1, 60):
        a, b = b, ((2*n + D - 3)*Xg*b - n*a)/(n + D - 3)
        mx = max(mx, np.abs(b).max())
check("A4", mx <= 1 + 1e-12, "|P_J^(D)(X)| <= 1 on [-1,1], D = 6..12, J <= 60: max %.15f" % mx)

# A5  the algebra of the proof
y, z, s_, C_, P_, x, h = sp.symbols("y z s C P x h")
L = 2 + s_*y
F = 2 + y/(1 + y)
Acoef = (3*C_ - 4*z**2 - z**2*s_)/2
Bcoef = (C_ + z**2*s_)/2
kern = C_*(2 - y)*P_ - z**2*((2 - y)/(1 - y)*P_ - 2*y**2/(1 - y**2))
decomp = (Acoef + Bcoef*(1 - 2*y))*P_ + z**2*((2 - y)/(1 - y) - L)*(1 - P_) + z**2*(L - F)
check("A5a", sp.simplify(kern - decomp) == 0, "kernel = (A + B X) P + z^2[(2-y)/(1-y) - L](1 - P) + z^2 (L - F),  L = 2 + s y")
check("A5b", sp.simplify((2 - y)/(1 - y) - 2*y**2/(1 - y**2) - F) == 0 and sp.simplify((2 - y)/(1 - y) - L - y*(1 - s_*(1 - y))/(1 - y)) == 0,
      "F = 2 + y/(1+y);  (2-y)/(1-y) - L = y(1 - s(1-y))/(1-y) >= 0 for s <= 1")
check("A5c", sp.simplify(x/(1 + z*x) - (h/(1 + z*h) + (x - h)/(1 + z*h)**2) + z*(x - h)**2/((1 + z*x)*(1 + z*h)**2)) == 0,
      "tangent identity  x/(1+zx) = h/(1+zh) + (x-h)/(1+zh)^2 - z(x-h)^2/((1+zx)(1+zh)^2)   (Jensen: s(z) <= 1/(1+z/2))")
AJ = sp.together(Acoef.subs({C_: R(14, 9), s_: 1/(1 + z/2)}))
check("A5d", sp.simplify(AJ - (1 - z)*(6*z**2 + 21*z + 14)/(3*(z + 2))) == 0,
      "C = 14/9, s = 1/(1+z/2):  A = (1-z)(6z^2+21z+14)/(3(z+2)) >= 0 on (0,1]")
check("A5e", sp.simplify(x/(1 + z*x) - x/(1 + x) - (1 - z)*x**2/((1 + z*x)*(1 + x))) == 0,
      "x/(1+zx) - x/(1+x) = (1-z) x^2/((1+zx)(1+x))  =>  s(z) - s(1) <= 1 - z")
kp = sp.symbols("kappa", positive=True)
E1 = sp.simplify(sp.gammasimp(sp.beta(kp + 2, kp + 1)/sp.beta(kp + 1, kp + 1)))
Einv = sp.simplify(sp.gammasimp(sp.beta(kp, kp + 1)/sp.beta(kp + 1, kp + 1)))
check("A5f", E1 == R(1, 2) and sp.simplify(Einv - (2*kp + 1)/kp) == 0, "E[x] = 1/2,  E[1/x] = (2 kappa + 1)/kappa = 2(D0-4)/(D0-5)")

# A6  closed forms of e_beta and the exact floors B(D0)
def e_beta(D0):
    b = mp.mpf(D0 - 3)/2
    return 1 - mp.hyp2f1(1, b, 2*b, -1)
CLOSED = {}
ok = True; lines = []
for D0 in DIMS:
    e = e_beta(D0)
    irr = mp.log(2) if D0 % 2 else mp.sqrt(2)
    rel = mp.pslq([e, mp.mpf(1), irr], maxcoeff=10**9, maxsteps=10**6)
    ok &= rel is not None
    a, b = R(-rel[1], rel[0]), R(-rel[2], rel[0])
    val = mp.mpf(a.p)/a.q + mp.mpf(b.p)/b.q*irr
    ok &= abs(val - e) < mp.mpf(10)**-34
    CLOSED[D0] = (a, b, "log(2)" if D0 % 2 else "sqrt(2)")
    lines.append("D0=%d: e = %s + %s*%s" % (D0, a, b, CLOSED[D0][2]))
check("A6a", ok, "closed forms of e_beta = E[R/(1+R)] (38 digits): " + "; ".join(lines))
e7 = sp.integrate(6*x**2*(1 - x)/(1 + x), (x, 0, 1)); e9 = sp.integrate(30*x**3*(1 - x)**2/(1 + x), (x, 0, 1))
check("A6b", sp.simplify(e7 - (12*sp.log(2) - 8)) == 0 and sp.simplify(e9 - (CLOSED[9][0] + CLOSED[9][1]*sp.log(2))) == 0,
      "exact integration: e_2 = 12 log 2 - 8,  e_3 = %s" % sp.nsimplify(e9))
e6 = 1 - 8*(R(3, 2) - sp.sqrt(2))
check("A6c", sp.simplify(e6 - (CLOSED[6][0] + CLOSED[6][1]*sp.sqrt(2))) == 0,
      "D0 = 6: int_0^1 sqrt(x(1-x))/(1+x) dx = pi(3/2 - sqrt 2)  =>  e_{3/2} = 8 sqrt 2 - 11")

def Cfloor(D0): return mp.mpf(2)/3*(2 + e_beta(D0))
def Bfloor(D0): return Cfloor(D0)*2*mp.mpf(D0 - 4)/(D0 - 5)
def Brat(D0): return R(28, 9)*R(D0 - 4, D0 - 5)
FLOOR = {D0: Bfloor(D0) for D0 in DIMS}
print("       D0 :  C_floor          B(D0) exact floor   (28/9)(D-4)/(D-5)")
for D0 in DIMS:
    print("       %2d :  %s   %s      %s = %s" % (D0, mp.nstr(Cfloor(D0), 14), mp.nstr(FLOOR[D0], 14), Brat(D0), mp.nstr(mp.mpf(Brat(D0).p)/Brat(D0).q, 8)))
check("A6d", abs(FLOOR[7] - (24*mp.log(2) - 12)) < mp.mpf(10)**-35, "B(7) = 24 log 2 - 12 = %s (the known single-shell floor; 51/11 = 4.63636 sits %.1e above)" % (mp.nstr(FLOOR[7], 12), float(mp.mpf(51)/11 - FLOOR[7])))
check("A6e", all(FLOOR[D0] < mp.mpf(Brat(D0).p)/Brat(D0).q for D0 in DIMS) and all(e_beta(D0) < mp.mpf(1)/3 for D0 in DIMS),
      "e_beta < 1/3 (Jensen)  =>  B(D0) < (28/9)(D0-4)/(D0-5)")
check("A6f", all(FLOOR[a] > FLOOR[b] for a, b in zip(DIMS, DIMS[1:])) and all(Bfloor(D0) > mp.mpf(28)/9 for D0 in (6, 10, 26, 100, 1000))
      and abs(Bfloor(10**6) - mp.mpf(28)/9) < 1e-5,
      "B(D0) decreases to 28/9 = 3.1111 > 3: no single-shell bound is below 3 in any dimension")
check("A6g", FLOOR[9] < mp.mpf(21)/4 and FLOOR[10] < 4 and FLOOR[8] < mp.mpf(51)/11 and FLOOR[7] < mp.mpf(14)/3,
      "improves the certified values: D>=8: %s < 51/11;  D>=9: %s < 21/4;  D>=10: %s < 4" % (mp.nstr(FLOOR[8], 7), mp.nstr(FLOOR[9], 7), mp.nstr(FLOOR[10], 7)))

# A7  A(z) >= 0 with the exact slope s(z) and C = C_floor
def s_of_z(D0, zz):
    b = mp.mpf(D0 - 3)/2
    return 2*(1 - mp.hyp2f1(1, b, 2*b, -zz))/zz
ok = True; amin = mp.mpf(1)
for D0 in DIMS:
    Cf = Cfloor(D0); s1 = s_of_z(D0, mp.mpf(1))
    ok &= abs((3*Cf - 4 - s1)/2) < mp.mpf(10)**-35
    for i in range(1, 400):
        zz = mp.mpf(i)/400; sz = s_of_z(D0, zz)
        A = (3*Cf - 4*zz**2 - zz**2*sz)/2
        ok &= A > 0 and sz <= 1 and sz >= s1 and sz - s1 <= 1 - zz and Cf + zz**2*sz > 0
        amin = min(amin, A)
check("A7", ok, "A(z) = (3C - 4z^2 - z^2 s(z))/2 > 0 on (0,1), = 0 at z = 1;  s(1) <= s(z) <= min(1, s(1) + 1 - z)   [min A on grid %s]" % mp.nstr(amin, 4))

# A8  direct floating-point scan of the kernel  E[ C(2-y)P_J - z^2((2-y)/(1-y) P_J - 2y^2/(1-y^2)) ] >= 0
def gegen_rows(D, Xv, Js):
    Js = sorted(set(Js)); want = set(Js); out = {}
    a, b = np.ones_like(Xv), Xv.copy()
    if 0 in want: out[0] = a.copy()
    if 1 in want: out[1] = b.copy()
    for n in range(1, Js[-1]):
        a, b = b, ((2*n + D - 3)*Xv*b - n*a)/(n + D - 3)
        if n + 1 in want: out[n + 1] = b.copy()
    return out
def Jlist(zz, bmax, parity, Jhi):
    J1 = int(np.ceil(bmax/(2*np.sqrt(zz))))
    core = list(range(0, J1 + 1, parity))
    tail = [int(parity*round(j/parity)) for j in np.unique(np.round(np.geomspace(J1 + 1, max(Jhi, J1 + 2), 40)))]
    return sorted(set(core + tail))
tq, wq = leggauss(3000); th = (tq + 1)*np.pi/4; wt = wq*np.pi/4
xq = np.sin(th)**2; dxq = 2*np.sin(th)*np.cos(th)*wt
ZS = np.concatenate([np.geomspace(1e-3, 0.3, 30), np.linspace(0.3, 1, 91)])
def kscan(D, D0, C):
    kap = (D0 - 5)/2
    m = xq**kap*(1 - xq)**kap*dxq; m /= m.sum()
    worst = (1e9, None)
    for zz in ZS:
        yy = zz*xq
        for J, PJ in gegen_rows(D, 1 - 2*yy, Jlist(zz, 60.0, 1, 400)).items():
            K = (m*(C*(2 - yy)*PJ - zz*zz*((2 - yy)/(1 - yy)*PJ - 2*yy*yy/(1 - yy*yy)))).sum()
            if K < worst[0]: worst = (K, (round(float(zz), 4), J))
    return worst
def k10(D0, C):
    kap = (D0 - 5)/2
    m = xq**kap*(1 - xq)**kap*dxq; m /= m.sum()
    return (m*(C*(2 - xq) - ((2 - xq)/(1 - xq) - 2*xq*xq/(1 - xq*xq)))).sum()
ok = True; rep = []
for D0 in DIMS:
    Cf = float(Cfloor(D0))
    for D in ((D0, D0 + 3) if D0 in (7, 10) else (D0,)):
        w = kscan(D, D0, Cf); ok &= w[0] > -1e-9
        rep.append("(D=%d,D0=%d) min %.1e at %s" % (D, D0, w[0], w[1]))
    ok &= abs(k10(D0, Cf)) < 1e-9 and k10(D0, Cf*(1 - 1e-3)) < -1e-4
check("A8", ok, "kernel scan, all J (even and odd), z in [1e-3,1]: " + "; ".join(rep) + ";  K(z=1,J=0) = 0 and < 0 for C 0.1% lower (C_floor is optimal for the shell)")

# A9  no mixture of shells with psi = C psi0 beats the single shell: the one condition K(z=1, J=0) >= 0 forces
#     C >= (2 + E[x/(1+x)])/(2 - E[x]),  so the bound is >= Phi := E[1/x] (2 + E[x/(1+x)])/(2 - E[x]) >= B(D)
rng = np.random.default_rng(7); ok = True; closest = mp.mpf(10)
for D0 in (6, 7, 10):
    b_ = mp.mpf(D0 - 3)/2; r1 = (2*b_ - 1)/(b_ - 1)
    ea = lambda a: 1 - mp.hyp2f1(1, b_, 2*b_, -a)                    # E_R[aR/(1+aR)]
    ok &= abs(r1*(2 + ea(1))/(2 - mp.mpf(1)/2) - FLOOR[D0]) < mp.mpf(10)**-30
    for trial in range(150):
        n = int(rng.integers(1, 5)); aa = [mp.mpf(float(v)) for v in rng.uniform(0.05, 1.0, n)]
        ww = rng.dirichlet(np.ones(n)); ww = [mp.mpf(float(v)) for v in ww]; tot = sum(ww); ww = [v/tot for v in ww]
        Einv = r1*sum(w_/a for w_, a in zip(ww, aa)); Ex = sum(w_*a for w_, a in zip(ww, aa))/2
        Phi = Einv*(2 + sum(w_*ea(a) for w_, a in zip(ww, aa)))/(2 - Ex)
        ok &= Phi >= FLOOR[D0]; closest = min(closest, Phi/FLOOR[D0])
check("A9", ok, "450 random mixtures of shells of radius a <= 1 (D = 6, 7, 10): K(1,0) >= 0 alone forces a bound >= B(D) (closest ratio %s)" % mp.nstr(closest, 6))

# ====================================================================================================
# PART B   LP ceilings (floating point; documents what the two-rule class can give at all)
# ====================================================================================================
print("=== PART B: method ceilings from a floating-point LP (numerical, not theorems) ===")
ZSA = np.concatenate([np.geomspace(5e-4, 0.3, 70), np.linspace(0.3, 0.98, 137)[1:], [0.985, 0.99, 0.9925, 0.995, 0.9975, 1.0]])
def lp_ceiling(D, N, pw, null=False, nq=3000):
    q, w = leggauss(nq); p = (q + 1)/2; w = w/2
    Tk = np.array([Ch.chebval(2*p - 1, [0]*k + [1]) for k in range(N + 1)])
    phi = p**pw*Tk; chi = Tk; nn = 1 if null else 0
    cost = np.concatenate([(w*phi/p**2).sum(1), np.zeros(N + 1 + nn)])
    Aeq = np.concatenate([np.zeros(N + 1), (w*chi).sum(1), np.zeros(nn)])[None, :]
    rows = []
    for zz in ZSA:
        yy = zz*p*p
        a_pole = (2 - yy)/zz; a_c = zz*(2 - yy)/(1 - yy); cst = 2*zz*yy*yy/(1 - yy*yy)
        for J, PJ in gegen_rows(D, 1 - 2*yy, Jlist(zz, 70.0, 2, 1000)).items():
            J2 = J*(J + D - 3)
            ext = [1e-6*zz**5*J2*(2*J2 - (5*D - 4))] if null else []
            rows.append(np.concatenate([(w*phi*a_pole*PJ).sum(1), -(w*chi*(a_c*PJ - cst)).sum(1), ext])*zz)
        if zz < 1: rows.append(np.concatenate([np.zeros(N + 1), (w*chi*cst).sum(1), np.zeros(nn)])*zz)
    nu = (D - 4)/2
    for b in np.linspace(0, 500, 1200):
        xx = np.maximum(b*p, 1e-9)
        rows.append(np.concatenate([(w*phi*2*sgamma(nu + 1)*(2/xx)**nu*jv(nu, xx)).sum(1), np.zeros(N + 1 + nn)]))
    rows.append(np.concatenate([np.zeros(N + 1), np.ones(N + 1), np.zeros(nn)]))          # psi0(1) >= 0
    A = np.array(rows)
    r = linprog(cost, A_ub=-A, b_ub=np.zeros(len(A)), A_eq=Aeq, b_eq=[1.0], bounds=[(None, None)]*len(cost), method="highs")
    return (r.fun if r.status == 0 else float("nan")), (r.x[-1]*1e-6 if (null and r.status == 0) else 0.0)
REF = {6: 5.89918, 7: 4.32060, 8: 3.60429, 9: 3.23059, 10: 3.00013, 11: 2.86534, 12: 2.77887}
CEIL = {}
for D in DIMS:
    CEIL[D], _ = lp_ceiling(D, 6, 2 if D <= 8 else 3)
print("       D :  LP ceiling (degree 6)   single-shell floor B(D)   ratio")
for D in DIMS:
    print("       %2d :  %.5f               %s            %.3f" % (D, CEIL[D], mp.nstr(FLOOR[D], 7), float(FLOOR[D])/CEIL[D]))
check("B1", all(REF[D] is None or abs(CEIL[D] - REF[D]) < 3e-4 for D in DIMS) and all(np.isfinite(CEIL[D]) for D in DIMS),
      "LP optimum reproduced: " + ", ".join("D=%d: %.4f" % (D, CEIL[D]) for D in DIMS))
check("B2", all(CEIL[D] < float(FLOOR[D]) for D in DIMS), "consistency: every proved bound B(D) lies above the numerical optimum of the class")
check("B3", CEIL[7] > 4.25 and CEIL[8] > 3.5 and CEIL[9] > 3.15,
      "the class cannot give g0 < 3 for D <= 9 (degree-6 optimum %.3f, %.3f, %.3f; degree 8-10 lowers these by at most 0.02)" % (CEIL[7], CEIL[8], CEIL[9]))
check("B4", 2.97 < CEIL[10] < 3.02, "D = 10: degree-6 optimum %.5f (degree 10: 2.9838 in the scratch run) -- only a near-optimal sign-changing weight gets below 3" % CEIL[10])
c7n, l7 = lp_ceiling(7, 6, 2, null=True); c10n, l10 = lp_ceiling(10, 6, 3, null=True)
check("B5", abs(c7n - CEIL[7]) < 2e-3 and abs(c10n - CEIL[10]) < 2e-3,
      "adding the level-4 null X4' with a free multiplier: D=7 %.5f -> %.5f, D=10 %.5f -> %.5f (multipliers %.1e, %.1e): no visible gain"
      % (CEIL[7], c7n, CEIL[10], c10n, l7, l10))

# ====================================================================================================
# PART C   one loop, N = 8, D = 4 - 2 eps
# ====================================================================================================
print("=== PART C: one-loop absorptive part and the D = 4 obstruction ===")
s, t, eps, Ls, Lt, Lu, ell, G = sp.symbols("s t epsilon L_s L_t L_u ell G")
u = -s - t
def box(a, b, La, Lb): return (4/eps**2 - 2/eps*(La + Lb) + 2*La*Lb - sp.pi**2)/(a*b)
total = box(s, t, Ls, Lt) + box(s, u, Ls, Lu) + box(t, u, Lt, Lu)
Wsum = s*Ls + t*Lt + u*Lu
Ffin = 2*(u*Ls*Lt + t*Ls*Lu + s*Lt*Lu)
check("C1", sp.simplify(total - (2/eps*Wsum + Ffin)/(s*t*u)) == 0,
      "sum of the three boxes: 1/eps^2 and pi^2 cancel (s+t+u=0); bracket = [(2/eps) sum x L_x + 2(u L_s L_t + t L_s L_u + s L_t L_u)]/(stu)")
ser = sp.series(2/eps**2*(sp.exp(-eps*Ls) + sp.exp(-eps*Lt)) - (Ls - Lt)**2 - sp.pi**2, eps, 0, 1).removeO()
check("C1b", sp.simplify(ser - (4/eps**2 - 2/eps*(Ls + Lt) + 2*Ls*Lt - sp.pi**2)) == 0,
      "box bracket (2/eps^2)[(-s)^-eps + (-t)^-eps] - ln^2(s/t) - pi^2 = 4/eps^2 - (2/eps)(L_s+L_t) + 2 L_s L_t - pi^2 + O(eps)")
cG = sp.gamma(1 + eps)*sp.gamma(1 - eps)**2/((4*sp.pi)**(2 - eps)*sp.gamma(1 - 2*eps))
check("C2", sp.simplify(sp.limit(cG, eps, 0) - 1/(16*sp.pi**2)) == 0 and sp.simplify(8*sp.pi*G/(16*sp.pi**2)*2 - G/sp.pi) == 0,
      "c_Gamma -> 1/(16 pi^2);  8 pi G c_Gamma (2/eps) = G/(pi eps): the Weinberg soft exponent  (G/(pi eps)) sum x ln(-x)")
sub = {Ls: Ls - ell, Lt: Lt - ell, Lu: Lu - ell}
check("C3", sp.expand(Wsum.subs(sub, simultaneous=True) - Wsum) == 0 and sp.expand(sp.diff(Ffin.subs(sub, simultaneous=True), ell) - 2*Wsum) == 0,
      "scale change L_x -> L_x - ln mu^2: the pole term is mu-independent; d F_fin/d ln mu^2 = 2 sum x ln(-x) (non-polynomial: no contact coupling runs)")
tt = sp.symbols("tt", negative=True); ss = sp.symbols("ss", positive=True)
Wreal = ss*sp.log(ss) + tt*sp.log(-tt) + (-ss - tt)*sp.log(ss + tt)
check("C3b", sp.simplify(sp.limit(sp.diff(Wreal, tt) - sp.log(-tt), tt, 0, "-") + sp.log(ss)) == 0,
      "forward limit: sum x ln|x| = t ln(-t) - t(ln s + 1) + O(t^2): a t ln(-t) term with unit coefficient, not analytic at t = 0")

mp.mp.dps = 30
ok = True
for sv, tv in ((mp.mpf("1.7"), mp.mpf("-0.4")), (mp.mpf("0.3"), mp.mpf("-0.29")), (mp.mpf(5), mp.mpf("-0.001"))):
    uv = -sv - tv
    LS, LT, LU = mp.log(sv) - 1j*mp.pi, mp.log(-tv), mp.log(-uv)
    ok &= abs(mp.im(sv*LS + tv*LT + uv*LU) + mp.pi*sv) < 1e-25
    ok &= abs(mp.im(2*(uv*LS*LT + tv*LS*LU + sv*LT*LU)) + 2*mp.pi*(uv*LT + tv*LU)) < 1e-25
check("C4", ok, "s > 0 > t, u (ln(-s) = ln s - i pi):  Im{(2/eps) sum x L_x + F_fin} = -2 pi [ s/eps + u ln(-t) + t ln(-u) ]")

# C5  the same absorptive part from D = 4 two-particle unitarity with an angular (mass) regulator delta
t1, t2 = sp.symbols("t1 t2")
check("C5a", sp.simplify((1/t1 + 1/(-s - t1))*(1/t2 + 1/(-s - t2)) - s**2/(t1*(-s - t1)*t2*(-s - t2))) == 0,
      "cut integrand  s^4 f0(s,t1) f0(s,t2) = (1/t1 + 1/u1)(1/t2 + 1/u2)")
def Jint(c, d):                       # int dOmega / ((1+d - n.n1)(1+d - n.n3)),  n1.n3 = c   (Feynman parameter)
    a = (1 + d)**2 - 1; b = 2*(1 - c)
    return 4*mp.pi*2/mp.sqrt(b*(b + 4*a))*mp.log((mp.sqrt(b + 4*a) + mp.sqrt(b))/(mp.sqrt(b + 4*a) - mp.sqrt(b)))
d0 = mp.mpf("1e-3"); c0 = mp.mpf("0.3")
num = mp.quad(lambda al: 4*mp.pi/((1 + d0)**2 - 1 + 2*al*(1 - al)*(1 - c0)), mp.linspace(0, 1, 21))
def sphere(c, d):                     # brute-force 2D angular integral
    n3 = (mp.sqrt(1 - c*c), 0, c)
    f = lambda th_, ph: mp.sin(th_)/((1 + d - mp.cos(th_))*(1 + d - (n3[0]*mp.sin(th_)*mp.cos(ph) + n3[2]*mp.cos(th_))))
    return mp.quad(f, [0, mp.pi/2, mp.pi], [0, mp.pi, 2*mp.pi])
mp.mp.dps = 15
ok5 = abs(sphere(mp.mpf("0.3"), mp.mpf("0.2")) - Jint(mp.mpf("0.3"), mp.mpf("0.2"))) < 1e-8
mp.mp.dps = 30
check("C5b", abs(num - Jint(c0, d0)) < 1e-20 and ok5, "angular integral J(c, delta): closed form = Feynman-parameter quadrature = direct 2D quadrature")
ok = True; worst = mp.mpf(0)
for sv, tv in ((mp.mpf("1.7"), mp.mpf("-0.4")), (mp.mpf(1), mp.mpf("-0.9")), (mp.mpf(3), mp.mpf("-0.05"))):
    uv = -sv - tv; c = 1 + 2*tv/sv; d = mp.mpf("1e-12")
    lhs = (Jint(c, d) + Jint(-c, d))/sv**2                                     # = 16 pi^2 * Im f1 (8 pi G = 1)
    rhs = -2*mp.pi*(-sv*mp.log(2/d) + uv*mp.log(-tv/sv) + tv*mp.log(-uv/sv))/(sv*tv*uv)
    worst = max(worst, abs(lhs/rhs - 1)); ok &= lhs > 0
check("C5c", ok and worst < 1e-9,
      "4D unitarity: Im f1 = (1/(8 pi)) [ s Lambda - u ln(-t/s) - t ln(-u/s) ]/(stu), Lambda = ln(2/delta) <-> -1/eps; same logs as the box sum (rel. err %s); positive" % mp.nstr(worst, 3))
ev = sp.symbols("ev")
check("C5d", sp.limit(ev*sp.gamma(-ev)*sp.gamma(1 - ev)/sp.gamma(1 - 2*ev), ev, 0) == -1
      and sp.simplify(R(1, 2)*R(1, 2)*4*(-1)*(1/(8*sp.pi)) - (-2*sp.pi/(16*sp.pi**2))) == 0,
      "pole coefficient: (1/2)(1/2) * 4 collinear regions * (-s/(tu)) * 1/(8 pi s eps) = -2 pi c_Gamma s/(eps stu): unitarity fixes sign and normalisation")
ok = True
for tv in (mp.mpf("-0.4"), mp.mpf("-0.01")):
    sv = mp.mpf(2); uv = -sv - tv
    fin = -(uv*mp.log(-tv/sv) + tv*mp.log(-uv/sv))/(sv*tv*uv)
    ok &= fin < 0
    for Lam in (10, 100, 1000):
        ok &= (sv*Lam/(sv*tv*uv) + fin) > 0
lead = lambda tv: (-((-2 - tv)*mp.log(-tv/2) + tv*mp.log((2 + tv)/2))/(2*tv*(-2 - tv)))/(mp.log(-tv/2)/(2*(-tv)))
check("C6", ok and abs(lead(mp.mpf("-1e-9")) - 1) < 1e-6,
      "Im f1 -> +infinity linearly in Lambda at every fixed t < 0; finite part ~ ln(-t/s)/(s|t|) as t -> 0 (the 'G^2 s^3 ln(-t)/t' of Im M = s^4 Im f)")

# C7  Weinberg stripping destroys polynomial boundedness
def Wexp(sv, tv, Gv, ev):
    uv = -sv - tv
    return Gv/(mp.pi*ev)*(sv*mp.log(-sv) + tv*mp.log(-tv) + uv*mp.log(-uv))
ok = True
Gv, ev, tv = mp.mpf("0.01"), mp.mpf("-0.05"), mp.mpf("-0.3")
for thv in (mp.mpf("0.3"), mp.pi/2, mp.mpf("2.5")):
    Rv = mp.mpf(10)**7
    growth = mp.re(-Wexp(Rv*mp.exp(1j*thv), tv, Gv, ev))/(Rv*mp.sin(thv))
    ok &= abs(growth/(Gv/abs(ev)) - 1) < 1e-4
check("C7", ok, "hard amplitude exp(-W) f, W = (G/(pi eps)) sum x ln(-x):  |exp(-W)| = exp( (G/|eps|) Im s (1 + o(1)) ) in the upper half plane: no finite-subtraction dispersion relation, and no eps -> 0 limit")

# ----------------------------------------------------------------------------------------------------
if "--dump" in sys.argv:
    path = sys.argv[sys.argv.index("--dump") + 1]
    out = {
        "units": "8 pi G = M = 1",
        "theorem_A": "for every integer D >= 6 and every real D0 in (5, D]:  0 <= g0 <= B(D0) = (2/3)(2 + e_beta) * 2(D0-4)/(D0-5), beta = (D0-3)/2",
        "weights": "psi0(p) = 2 p^(D0-4) (1-p^2)^((D0-5)/2) / Beta(beta,beta),  psi = C psi0,  C = (2/3)(2 + e_beta)",
        "rational_corollary": "g0 <= (28/9)(D-4)/(D-5) for all D >= 6   (C = 14/9, slope s = 1/(1+z/2))",
        "family": {str(D0): {"e_beta": "%s + %s*%s" % CLOSED[D0], "C_floor": mp.nstr(Cfloor(D0), 25), "B_floor": mp.nstr(FLOOR[D0], 25),
                             "B_rational": str(Brat(D0)), "LP_ceiling_degree6_numerical": round(float(CEIL[D0]), 5)} for D0 in DIMS},
        "limit": "B(D0) -> 28/9 as D0 -> infinity",
        "one_loop": {"amplitude": "f1/f0 = 8 pi G c_Gamma [ (2/eps) sum_x x ln(-x) + 2(u L_s L_t + t L_s L_u + s L_t L_u) ],  x in {s,t,u}, D = 4 - 2 eps",
                     "absorptive": "Im f1 = (8 pi G)^2/(8 pi) * [ s Lambda - u ln(-t/s) - t ln(-u/s) ]/(stu),  Lambda = ln(2/delta) (angular cutoff) <-> -1/eps",
                     "running": "d F_fin / d ln mu^2 = 2 sum_x x ln(-x)"},
    }
    json.dump(out, open(path, "w"), indent=1)
    print("wrote", path)

print("\n%d checks passed, %d failed   [%.0f s]" % (NPASS, NFAIL, time.time() - T0))
sys.exit(0 if NFAIL == 0 else 1)
