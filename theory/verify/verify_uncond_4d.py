#!/usr/bin/env python3
"""Verification of theory/unconditional_4d_ir.md  (Phase 7: D = 4, all spins, IR behaviour).

Run:  ../../python/.venv/bin/python verify_uncond_4d.py      (from theory/verify/)

Units 8 pi G = M = 1;  z = 1/m^2 in (0,1],  x = p^2,  y = z x.
  pole rule        B(p)  = < k2 >,  k2 = (2m^2 - p^2) P_J(1 - 2p^2/m^2) = (2 - y) P_J / z
  improved B0      g0    = < k0 >,  k0 = z [ (2 - y)/(1 - y) P_J - 2 y^2/(1 - y^2) ]
  functional       Lam   = int_0^1 dp [ C psi k2 - psi0 k0 ]
     power-law (Sec. 2):  psi = (1-x)^k,  psi0 = (1-x)^(k+1),  C = (k+1)/k        (elementary: Clausen + Abel)
     logarithmic (Sec. 2b): psi = p(1-p)^4, psi0 = p(1-p)^5,   C = 15/4            (Taylor mixture + Lemma A)
Sec. 3: why no weight supported away from p = 0 can work.  Sec. 4: towers, Virasoro-Shapiro, spin-4 channel.
Every check prints PASS/FAIL; exit code 0 iff all pass.  Runtime about 20 s.
"""
import sys
from fractions import Fraction as Fr
from math import comb

import numpy as np
import sympy as sp
from mpmath import mp, mpf, quad, legendre, besselj, sqrt, pi, exp, sin, cos, acos, rf, factorial
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_legendre, j0

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""))


c, yv, xv, zv = sp.symbols("c y x z", positive=True)
mp.dps = 30

# ----------------------------------------------------------------------------------------------
print("== 1. Legendre identities ==")
Qpoly = lambda J: sum((-1) ** k * comb(J, k) * comb(J + k, k) * comb(2 * k, k) * sp.Rational(1, 4 ** k) * yv ** k for k in range(J + 1))
check("U1 Clausen: P_J(c)^2 = sum_k (-1)^k C(J,k) C(J+k,k) C(2k,k) ((1-c^2)/4)^k, J = 0..14",
      all(sp.expand(sp.legendre(J, c) ** 2 - Qpoly(J).subs(yv, 1 - c ** 2)) == 0 for J in range(15)))
ok = True
for J in range(0, 9):
    lam = J * (J + 1)
    w = sp.legendre(J, c) ** 2
    ode = (1 - c ** 2) ** 2 * sp.diff(w, c, 3) - 6 * c * (1 - c ** 2) * sp.diff(w, c, 2) \
        + (6 * c ** 2 - 2 + 4 * lam * (1 - c ** 2)) * sp.diff(w, c) - 4 * lam * c * w
    a = [(-1) ** k * comb(J, k) * comb(J + k, k) * comb(2 * k, k) * Fr(1, 4 ** k) for k in range(J + 2)]
    ok &= sp.expand(ode) == 0 and all(2 * (k + 1) ** 3 * a[k + 1] == -(J - k) * (J + k + 1) * (2 * k + 1) * a[k] for k in range(J + 1))
check("U2 P_J^2 solves the symmetric-square ODE; coefficients obey 2(k+1)^3 a_{k+1} = -(J-k)(J+k+1)(2k+1) a_k", ok)
# the same ODE written in y = 1 - c^2 turns into that two-term recurrence (this is the Lean route)
ok = True
for J in range(0, 7):
    lam = J * (J + 1)
    W = sp.Function("W")
    wy = Qpoly(J)
    # in y:  2y^2(1-y) W''' + 3y(2-3y) W'' + (2 - (6 - 2 lam) y ... ) : verify by direct substitution instead of quoting it
    wc = wy.subs(yv, 1 - c ** 2)
    ode = (1 - c ** 2) ** 2 * sp.diff(wc, c, 3) - 6 * c * (1 - c ** 2) * sp.diff(wc, c, 2) \
        + (6 * c ** 2 - 2 + 4 * lam * (1 - c ** 2)) * sp.diff(wc, c) - 4 * lam * c * wc
    ok &= sp.expand(ode) == 0
check("U2b the polynomial Q_J(1-c^2) solves the same ODE (independent of U1)", ok)

worst = mpf(0)
for (J, z, a) in ((0, mpf(1), mpf(1)), (3, mpf("0.7"), mpf("0.9")), (8, mpf(1), mpf(1)), (17, mpf("0.31"), mpf("0.55")), (40, mpf("0.95"), mpf(1))):
    val = 2 / pi * quad(lambda ph: legendre(J, 1 - 2 * z * a * sin(ph) ** 2), [0, pi / 4, pi / 2])     # p = sqrt(a) sin(phi)
    worst = max(worst, abs(val - legendre(J, sqrt(1 - z * a)) ** 2))
check("U3 shell: (2/pi) int_0^sqrt(a) P_J(1-2zp^2) dp/sqrt(a-p^2) = P_J(sqrt(1-za))^2", worst < mpf(10) ** -24, "worst %s" % mp.nstr(worst, 3))
worst = mpf(0)
for (J, al, be) in ((5, mpf("0.9"), mpf("0.4")), (12, mpf("1.3"), mpf("0.7")), (7, mpf("0.8"), mpf("0.8"))):
    val = quad(lambda ph: legendre(J, cos(al) * cos(be) + sin(al) * sin(be) * cos(ph)), [0, pi / 2, pi]) / pi
    worst = max(worst, abs(val - legendre(J, cos(al)) * legendre(J, cos(be))))
check("U3b product formula (1/pi) int_0^pi P_J(cos a cos b + sin a sin b cos phi) dphi = P_J(cos a) P_J(cos b); at a = b this is (1/pi) int P_J(c^2+(1-c^2)cos phi) dphi = P_J(c)^2", worst < mpf(10) ** -24)
th = sp.Symbol("theta")
g = lambda k: sp.Rational(comb(2 * k, k), 4 ** k)
ok = all(sp.expand(sp.legendre(J, c) - sum(g(k) * g(J - k) * sp.chebyshevt(abs(J - 2 * k), c) for k in range(J + 1))) == 0
         and sum(g(k) * g(J - k) for k in range(J + 1)) == 1 for J in range(0, 13))
check("U4 P_J = sum_k g_k g_{J-k} T_{|J-2k|}, g_k = C(2k,k)/4^k >= 0, sum = 1  =>  |P_J| <= 1 on [-1,1]", ok)
ok = all(sp.expand((2 * J + 1) * c * sp.legendre(J, c) - (J + 1) * sp.legendre(J + 1, c) - J * sp.legendre(J - 1, c)) == 0 for J in range(1, 13))
check("U5 (2-zp^2) P_J = (3+X)/2 P_J = (3/2) P_J + ((J+1) P_{J+1} + J P_{J-1})/(2(2J+1)),  X = 1-2zp^2", ok)

# ----------------------------------------------------------------------------------------------
print("== 2. the all-spin functional ==")
kk = sp.Symbol("k", positive=True)
h = (kk + 1) / kk / zv - zv * (1 - xv) / (1 - zv * xv)
cert = (kk + 1) / zv - zv * (1 - xv) * (kk * (1 - zv * xv) + (1 - zv)) / (1 - zv * xv) ** 2
check("U6 k h - (1-x) h' = (k+1)/z - z (1-x) [k(1-zx) + (1-z)]/(1-zx)^2   (>= (k+1)(1/z - z) >= 0)",
      sp.simplify(kk * h - (1 - xv) * sp.diff(h, xv) - cert) == 0)
gx, gz = np.meshgrid(np.linspace(0, 1, 401), np.linspace(1e-3, 1, 400))
ok = True
for k_ in (1, 2, 3):
    den = np.where(1 - gz * gx < 1e-12, 1.0, 1 - gz * gx)             # the corner z = x = 1: the bracket vanishes, value k+1
    val = (k_ + 1) / gz - gz * (1 - gx) * (k_ * (1 - gz * gx) + (1 - gz)) / den ** 2
    ok &= val.min() > -1e-9
check("U6b so W_z(x) = (1-x)^k h is non-increasing in x on [0,1] for every z in (0,1], with W_z(1) = 0 (grid)", ok)


def Wz(k_, z, x):
    return (1 - x) ** k_ * (mpf(k_ + 1) / k_ / z - z * (1 - x) / (1 - z * x))


def dWz(k_, z, x):
    return mp.diff(lambda s: Wz(k_, z, s), x)


def nu(k_, z, a):
    """nu_z(a) = int_a^1 (-W_z'(s)) ds/sqrt(s-a),  s = a + (1-a) tau^2."""
    return quad(lambda t: -dWz(k_, z, a + (1 - a) * t * t) * 2 * sqrt(1 - a), [0, 1])


Qn = lambda J, y: legendre(J, sqrt(1 - y)) ** 2
calQ = lambda J, y: mpf(3) / 2 * Qn(J, y) + ((J + 1) * Qn(J + 1, y) + (J * Qn(J - 1, y) if J > 0 else 0)) / (2 * (2 * J + 1))
mp.dps = 18
worst_abel = worst_dec = mpf(0)
for (k_, z, x0) in ((1, mpf("0.8"), mpf("0.3")), (2, mpf(1), mpf("0.6"))):
    rec = quad(lambda t: nu(k_, z, x0 + (1 - x0) * t * t) * 2 * sqrt(1 - x0), [0, 1]) / pi      # (1/pi) int_x^1 nu(a) da/sqrt(a-x)
    worst_abel = max(worst_abel, abs(rec - Wz(k_, z, x0)))
for (k_, J, z) in ((1, 0, mpf("0.5")), (1, 6, mpf(1)), (2, 11, mpf("0.7"))):
    direct = quad(lambda p: (2 - z * p * p) * legendre(J, 1 - 2 * z * p * p) * Wz(k_, z, p * p), [0, mpf(1) / 2, 1])
    shells = quad(lambda a: nu(k_, z, a) * calQ(J, z * a), [0, mpf(1) / 2, 1]) / 2
    worst_dec = max(worst_dec, abs(direct - shells))
check("U7 Abel inversion: W_z(x) = (1/pi) int_x^1 nu_z(a) da/sqrt(a-x), nu_z(a) = int_a^1 (-W_z') ds/sqrt(s-a) >= 0",
      worst_abel < mpf(10) ** -10, "worst %s" % mp.nstr(worst_abel, 3))
check("U8 int_0^1 (2-y) P_J W_z dp = (1/2) int_0^1 nu_z(a) calQ_J(za) da, calQ_J a sum of squares", worst_dec < mpf(10) ** -10,
      "worst %s" % mp.nstr(worst_dec, 3))

xg, wg = leggauss(800)
pg, wq = (xg + 1) / 2, wg / 2


def Lam(J, z, k_=1):
    C = (k_ + 1) / k_
    x = pg * pg
    y = z * x
    PJ = eval_legendre(J, 1 - 2 * y)
    return float(np.sum(wq * (C * (1 - x) ** k_ * (2 - y) * PJ / z - (1 - x) ** (k_ + 1) * z * ((2 - y) / (1 - y) * PJ - 2 * y * y / (1 - y * y)))))


def Lam_const(z, k_=1):
    x = pg * pg
    y = z * x
    return float(np.sum(wq * (1 - x) ** (k_ + 1) * 2 * z * y * y / (1 - y * y)))


zs = np.concatenate([np.linspace(1e-4, 1, 80), [0.999, 0.99999]])
mins = {k_: min((Lam(J, z, k_) - Lam_const(z, k_), J, z) for J in range(0, 301) for z in zs) for k_ in (1, 2)}
check("U9 J-dependent part of Lam >= 0 for J = 0..300 and 82 masses (k = 1, 2); Lam itself exceeds it by 2z int psi0 y^2/(1-y^2) > 0",
      all(v[0] > -1e-10 for v in mins.values()), "min J-part %.3e at J=%d, z=%.3f" % mins[1])
N0 = sp.integrate((1 - xv ** 2) ** 2, (xv, 0, 1))                      # int_0^1 psi0 dp, k = 1 (xv plays p here)
mu = sp.Symbol("mu", positive=True)
ir = sp.integrate((1 - xv ** 2) / xv ** 2, (xv, mu, 1)) + sp.integrate((1 - xv ** 2), (xv, 0, mu)) / mu ** 2
bound = sp.expand(2 * ir / N0)
check("U10 k=1: N0 = 8/15; under B(p) <= 1/max(p,mu)^2: g0 <= 15/(2 mu) - 15/2 + 5 mu/2",
      N0 == sp.Rational(8, 15) and sp.simplify(bound - (sp.Rational(15, 2) / mu - sp.Rational(15, 2) + sp.Rational(5, 2) * mu)) == 0)
N0k2 = sp.integrate((1 - xv ** 2) ** 3, (xv, 0, 1))
check("U10b k=2 (C = 3/2): leading constant 2 C/N0 = 105/16 < 15/2", sp.Rational(3, 2) * 2 / N0k2 == sp.Rational(105, 16))

# ----------------------------------------------------------------------------------------------
print("== 2b. the log-weight functional: psi = p(1-p)^4, psi0 = p(1-p)^5, C = 15/4 ==")
from scipy.special import spherical_jn

pS, zS, alS, beS = sp.symbols("p z alpha beta", nonnegative=True)


def lemma_W_certificate(a, b, C):
    """C (-v''') + z^2 q''' >= 0 on [0,1) x (0,1],  v = (1-p)^a, q = (1-p)^b/(1-zp^2):
    after p = 1/(1+alpha), z = 1/(1+beta) the numerator has only non-negative coefficients."""
    q3 = sp.diff((1 - pS) ** b / (1 - zS * pS ** 2), pS, 3)
    v3 = sp.diff((1 - pS) ** a, pS, 3)
    N = sp.cancel((C * (-v3) + zS ** 2 * q3) * (1 - zS * pS ** 2) ** 4)
    is_poly = sp.fraction(sp.together(N))[1].is_number
    num, den = sp.fraction(sp.together(N.subs({pS: 1 / (1 + alS), zS: 1 / (1 + beS)})))
    co_n = sp.Poly(sp.expand(num), alS, beS).coeffs()
    co_d = sp.Poly(sp.expand(den), alS, beS).coeffs()
    same_sign = (all(c_ >= 0 for c_ in co_n) and all(c_ >= 0 for c_ in co_d)) or (all(c_ <= 0 for c_ in co_n) and all(c_ <= 0 for c_ in co_d))
    return is_poly and same_sign, len(co_n)


okW, nW = lemma_W_certificate(4, 5, sp.Rational(15, 4))
check("L1 Lemma W: (15/4)*24(1-p) + z^2 d^3/dp^3[(1-p)^5/(1-zp^2)] >= 0 on the unit square (exact one-sign certificate, %d coefficients)" % nW, okW)
check("L1b same certificate for (a,b,C) = (5,6,13/5) and (3,4,8); the constants are sharp at p = 0, z = 1",
      lemma_W_certificate(5, 6, sp.Rational(13, 5))[0] and lemma_W_certificate(3, 4, 8)[0]
      and all(sp.simplify((zS ** 2 * sp.diff((1 - pS) ** b_ / (1 - zS * pS ** 2), pS, 3) / sp.diff((1 - pS) ** a_, pS, 3)).subs({pS: 0, zS: 1}) - C_) == 0
              for a_, b_, C_ in ((4, 5, sp.Rational(15, 4)), (5, 6, sp.Rational(13, 5)), (3, 4, 8))))
bigW = (-15 * pS ** 8 * zS ** 4 + pS ** 7 * zS ** 5 + pS ** 6 * zS ** 5 + 60 * pS ** 6 * zS ** 3 + pS ** 5 * zS ** 5 - 4 * pS ** 5 * zS ** 4
        + pS ** 4 * zS ** 5 - 4 * pS ** 4 * zS ** 4 - 90 * pS ** 4 * zS ** 2 - 4 * pS ** 3 * zS ** 5 - 14 * pS ** 3 * zS ** 4 + 5 * pS ** 3 * zS ** 3
        + 26 * pS ** 2 * zS ** 4 + 25 * pS ** 2 * zS ** 3 + 60 * pS ** 2 * zS - 4 * pS * zS ** 4 - 35 * pS * zS ** 3 - 10 * pS * zS ** 2
        + 5 * zS ** 3 + 10 * zS ** 2 - 15)
lhsW = (90 * (1 - pS) + zS ** 2 * sp.diff((1 - pS) ** 5 / (1 - zS * pS ** 2), pS, 3)) * (1 - zS * pS ** 2) ** 4
coW = sp.Poly(sp.expand(sp.cancel(bigW.subs({pS: 1 / (1 + alS), zS: 1 / (1 + beS)}) * (1 + alS) ** 8 * (1 + beS) ** 5)), alS, beS).coeffs()
check("L1d as printed in the note: [90(1-p) + z^2 q_ppp](1-zp^2)^4 = 6(1-p)(-S), and (1+a)^8 (1+b)^5 S(1/(1+a), 1/(1+b)) has only coefficients <= 0",
      sp.expand(sp.cancel(lhsW) - 6 * (1 - pS) * (-bigW)) == 0 and all(c_ <= 0 for c_ in coW) and bigW.subs({pS: 0, zS: 1}) == 0,
      "%d coefficients, from %s to %s" % (len(coW), min(coW), max(coW)))
check("L1c the certificate is not vacuous: it fails for C = 7/2 < 15/4", not lemma_W_certificate(4, 5, sp.Rational(7, 2))[0])
WL = sp.Rational(15, 4) / zS * (1 - pS) ** 4 - zS * (1 - pS) ** 5 / (1 - zS * pS ** 2)
ok = all(sp.limit(sp.diff(WL.subs(zS, zz), pS, d), pS, 1) == 0 for zz in (1, sp.Rational(1, 3)) for d in (0, 1, 2))
WLf = sp.lambdify((pS, zS), WL, "mpmath")
W3f = sp.lambdify((pS, zS), sp.diff(WL, pS, 3), "mpmath")
mp.dps = 20
worst = mpf(0)
for (p0, z0) in ((mpf("0.1"), mpf(1)), (mpf("0.45"), mpf("0.6")), (mpf("0.8"), mpf("0.05"))):
    worst = max(worst, abs(quad(lambda t: (t - p0) ** 2 / 2 * (-W3f(t, z0)), [p0, 1]) - WLf(p0, z0)))
check("L2 W_z = (15/4z)(1-p)^4 - z(1-p)^5/(1-zp^2) vanishes to 2nd order at p = 1 and W_z(p) = int_p^1 (t-p)^2/2 (-W_z''') dt", ok and worst < mpf(10) ** -15)


def A_exact(J, z):
    """A_J(z) = int_0^1 q (1-q)^2 P_J(1-2zq^2) dq, exact for rational z."""
    return sum(Fr((-1) ** k * comb(J, k) * comb(J + k, k), 2 * (k + 1) * (k + 2) * (2 * k + 3)) * z ** k for k in range(J + 1))


zlist = [Fr(1, 97), Fr(1, 10), Fr(1, 4), Fr(1, 3), Fr(1, 2), Fr(3, 5), Fr(7, 10), Fr(4, 5), Fr(9, 10), Fr(24, 25), Fr(99, 100), Fr(1)]
minA = min((A_exact(J, z), J, z) for J in range(0, 81) for z in zlist)
check("L3 Lemma A (exact rationals): A_J(z) = int_0^1 q(1-q)^2 P_J(1-2zq^2) dq > 0 for J = 0..80 and 12 rational z in (0,1]", minA[0] > 0,
      "min %.3e at J=%d, z=%s" % (float(minA[0]), minA[1], minA[2]))
poch = lambda a_, n_: sp.prod([a_ + i for i in range(n_)]) if n_ > 0 else sp.Integer(1)
check("L3b at z = 1: A_0 = 1/12, A_1 = 1/20, A_J = -(-1/2)_J/(3/2)_{J+1} > 0 for J >= 2",
      A_exact(0, Fr(1)) == Fr(1, 12) and A_exact(1, Fr(1)) == Fr(1, 20)
      and all(sp.Rational(A_exact(J, Fr(1))) == -poch(sp.Rational(-1, 2), J) / poch(sp.Rational(3, 2), J + 1) for J in range(2, 30)))
worst = mpf(0)
sjn = lambda J, x_: sqrt(pi / (2 * x_)) * besselj(J + mpf(1) / 2, x_)
for (J, kap) in ((0, mpf("1.3")), (3, mpf("4.1")), (7, mpf("9.2")), (12, mpf("5.5"))):
    lhs = quad(lambda y_: sin(2 * kap * sqrt(y_)) / (2 * kap * sqrt(y_)) * legendre(J, 1 - 2 * y_), mp.linspace(0, 1, 14))
    worst = max(worst, abs(lhs - sjn(J, kap) ** 2))
check("L4 int_0^1 sinc(2 kappa sqrt y) P_J(1-2y) dy = j_J(kappa)^2  (Legendre coefficients of sinc(k |n-n'|) are squares)", worst < mpf(10) ** -15,
      "worst %s" % mp.nstr(worst, 3))
kS = sp.Symbol("k", positive=True)
Ik = sp.simplify(sp.integrate(pS * (1 - pS) ** 2 * sp.sin(kS * pS), (pS, 0, 1)))
kgrid = np.linspace(1e-3, 2.0e4, 4_000_001)
Ikn = 2 * (kgrid * (2 + np.cos(kgrid)) - 3 * np.sin(kgrid)) / kgrid ** 4
small = kgrid < 0.05
Ikn[small] = kgrid[small] / 30 - kgrid[small] ** 3 / 630                 # series: avoids cancellation near k = 0
mu_k = 2 / np.pi * kgrid * Ikn
check("L5 mu(k) = (2/pi) k int_0^1 r(1-r)^2 sin(kr) dr = (4/pi)[k(2+cos k) - 3 sin k]/k^3 >= 0",
      sp.simplify(Ik - 2 * (kS * (2 + sp.cos(kS)) - 3 * sp.sin(kS)) / kS ** 4) == 0 and mu_k.min() >= 0
      and abs(float(Ik.subs(kS, sp.Rational(1, 25))) - (0.04 / 30 - 0.04 ** 3 / 630)) < 1e-9)
trap = lambda f_: float(np.sum((f_[1:] + f_[:-1]) * np.diff(kgrid)) / 2)
errs = [abs(trap(mu_k * np.sinc(kgrid * r_ / np.pi)) - max(0.0, 1 - r_) ** 2) for r_ in (0.2, 0.7, 1.0, 1.4)]
check("L6 Askey: (1-r)_+^2 = int_0^inf mu(k) sinc(kr) dk  (a positive mixture of sinc: positive definite on R^3)", max(errs) < 2e-6, "max err %.1e" % max(errs))
errs = []
for (J, z_) in ((0, Fr(1)), (2, Fr(1)), (5, Fr(37, 100)), (9, Fr(4, 5)), (14, Fr(11, 100))):
    val = trap(mu_k * spherical_jn(J, kgrid / (2 * np.sqrt(float(z_)))) ** 2) / (2 * float(z_))
    errs.append(abs(val - float(A_exact(J, z_))) / float(A_exact(J, z_)))
check("L7 hence A_J(z) = (1/2z) int_0^inf mu(k) j_J(k/(2 sqrt z))^2 dk >= 0 for every J and every z in (0,1]", max(errs) < 2e-4, "max rel err %.1e" % max(errs))


def scan_log(a, b, C, JM=400, with_const=False):
    zs_ = np.concatenate([np.geomspace(1e-5, 1e-2, 16), np.linspace(0.02, 1, 50), [0.999, 0.99999]])
    xq, wq_ = leggauss(1000)
    p_, w_ = (xq + 1) / 2, wq_ / 2
    best = (1e9, None, None)
    for z_ in zs_:
        y_ = z_ * p_ * p_
        Xx = 1 - 2 * y_
        P = np.empty((JM + 1, len(p_)))
        P[0], P[1] = 1, Xx
        for J in range(1, JM):
            P[J + 1] = ((2 * J + 1) * Xx * P[J] - J * P[J - 1]) / (J + 1)
        v = C * ((P * (w_ * (2 - y_) / z_)) @ (p_ * (1 - p_) ** a)) - (P * (w_ * z_ * (2 - y_) / (1 - y_))) @ (p_ * (1 - p_) ** b)
        if with_const:                                                   # the J-independent piece of -psi0 k0
            v = v + np.sum(w_ * p_ * (1 - p_) ** b * 2 * z_ * y_ * y_ / (1 - y_ * y_))
        j = int(v.argmin())
        if v[j] < best[0]:
            best = (float(v[j]), j, float(z_))
    return best


bL = scan_log(4, 5, 15 / 4)
check("L8 J-dependent part of Lam_L >= 0 for J = 0..400 and 68 masses (the theorem; this is a cross-check of L1-L7)", bL[0] > 0,
      "min %.3e at J=%d, z=%.3f" % bL)
mp.dps = 18
worst = mpf(0)
AJ = lambda J, z_: quad(lambda q_: q_ * (1 - q_) ** 2 * legendre(J, 1 - 2 * z_ * q_ * q_), [0, mpf(1) / 2, 1])
for (J, z0) in ((0, mpf("0.5")), (4, mpf(1)), (9, mpf("0.3"))):
    direct = quad(lambda p_: p_ * (2 - z0 * p_ * p_) * legendre(J, 1 - 2 * z0 * p_ * p_) * WLf(p_, z0), [0, mpf(1) / 2, 1])
    inner = lambda t: t ** 4 * (mpf(3) / 2 * AJ(J, z0 * t * t) + ((J + 1) * AJ(J + 1, z0 * t * t) + (J * AJ(J - 1, z0 * t * t) if J else 0)) / (2 * (2 * J + 1)))
    mix = quad(lambda t: -W3f(t, z0) / 2 * inner(t), [0, mpf(1) / 2, 1])
    worst = max(worst, abs(direct - mix))
check("L9 int_0^1 p(2-y)P_J W_z dp = int_0^1 (-W_z'''(t)/2) t^4 [ (3/2)A_J + ((J+1)A_{J+1} + J A_{J-1})/(2(2J+1)) ](z t^2) dt", worst < mpf(10) ** -9,
      "worst %s" % mp.nstr(worst, 3))
N0L = sp.integrate(xv * (1 - xv) ** 5, (xv, 0, 1))
irL = sp.integrate((1 - xv) ** 4 / xv, (xv, mu, 1)) + sp.integrate(xv * (1 - xv) ** 4, (xv, 0, mu)) / mu ** 2
polyL = -sp.Rational(19, 12) + sp.Rational(8, 3) * mu - sp.Rational(3, 2) * mu ** 2 + sp.Rational(8, 15) * mu ** 3 - mu ** 4 / 12
check("L10 N0 = 1/42, C/N0 = 315/2; under B <= 1/max(p,mu)^2: g0 <= (315/2)[ln(1/mu) - 19/12 + 8mu/3 - 3mu^2/2 + 8mu^3/15 - mu^4/12] <= (315/2) ln(1/mu) + 21/4",
      N0L == sp.Rational(1, 42) and sp.simplify(irL - (sp.log(1 / mu) + polyL)) == 0 and polyL.subs(mu, 1) == sp.Rational(1, 30)
      and all(sp.diff(polyL, mu).subs(mu, sp.Rational(i, 50)) > 0 for i in range(51)))
bC = scan_log(2, 3, 1.0, with_const=True)
check("L11 [numerical only, NOT proved] psi = p(1-p)^2, psi0 = p(1-p)^3, C = 1: full Lam > 0 for J <= 400 (would give A = 20)", bC[0] > 0,
      "min %.3e at J=%d, z=%.3f" % bC)

# ----------------------------------------------------------------------------------------------
print("== 3. the obstruction ==")
mp.dps = 25
worst = mpf(0)
for (e_, p_) in ((mpf("0.05"), mpf("0.3")), (mpf("0.2"), mpf("0.9")), (mpf("0.01"), mpf("0.15"))):
    lhs = quad(lambda b: b * exp(-e_ * b * b) * besselj(0, b * p_), mp.linspace(0, 60 / sqrt(e_ * 100) + 20, 60))
    worst = max(worst, abs(lhs - exp(-p_ * p_ / (4 * e_)) / (2 * e_)))
check("U11 Weber: int_0^inf b e^{-eps b^2} J_0(bp) db = e^{-p^2/(4 eps)}/(2 eps)", worst < mpf(10) ** -15, "worst %s" % mp.nstr(worst, 3))
errs = []
for m_ in (10, 40, 160):
    b_, p_ = 6.0, 0.7
    J_ = int(round(b_ * m_ / 2))
    errs.append(abs(eval_legendre(J_, 1 - 2 * p_ * p_ / m_ ** 2) - j0(2 * J_ / m_ * p_)))
check("U12 Mehler-Heine: P_J(1-2p^2/m^2) -> J_0(bp), J = bm/2, error decreasing with m", errs[0] > errs[1] > errs[2] and errs[2] < 1e-2,
      "errors %.2e %.2e %.2e" % tuple(errs))
# explicit weight supported on [mu0, 1]: Psi(b) = int psi J_0(bp) dp changes sign, and the functional is negative at large m
mu0 = 0.2
pp, ww = mu0 + (1 - mu0) * (xg + 1) / 2, wg * (1 - mu0) / 2
psi_cut = (pp - mu0) * (1 - pp)
bs = np.linspace(0, 60, 2401)
Psi = np.array([np.sum(ww * psi_cut * j0(b * pp)) for b in bs])
bstar = bs[Psi.argmin()]
m_big = 60.0
Jbig = int(round(bstar * m_big / 2))
z_ = 1 / m_big ** 2
lead = float(np.sum(ww * psi_cut * (2 * m_big ** 2 - pp ** 2) * eval_legendre(Jbig, 1 - 2 * z_ * pp ** 2)))
rest = float(np.sum(ww * psi_cut * 3 * z_ / (1 - z_)))                          # crude bound on |int psi0 k0| for psi0 = psi_cut
check("U13 no-go, example: weight on [0.2,1] has Psi(b*) < 0, and the functional is < 0 at m = 60, J = b* m/2 for any |psi0| <= 1000 psi",
      Psi.min() < -1e-2 and lead + 1000 * rest < 0, "Psi(%.2f) = %.4f, leading %.1f, remainder bound %.2e" % (bstar, Psi.min(), lead, rest))
# Gaussian test: I(eps) = (1/2eps) int psi e^{-p^2/4eps} dp -> 0 for the cut weight, -> psi(p)/p|_0 = infinity for psi = 1 - p^2
I_cut = [float(np.sum(ww * psi_cut * np.exp(-pp ** 2 / (4 * e)))) / (2 * e) for e in (1e-2, 1e-3, 1e-4)]
I_full = [float(np.sum(wq * (1 - pg ** 2) * np.exp(-pg ** 2 / (4 * e)))) / (2 * e) for e in (1e-2, 1e-3)]
check("U14 int b e^{-eps b^2} Psi db -> 0 for the cut weight (so Psi >= 0 would force Psi = 0); grows like sqrt(pi/eps)/2 for psi = 1-p^2",
      I_cut[0] > I_cut[1] > I_cut[2] and I_cut[2] < 1e-40 and abs(I_full[1] / (np.sqrt(np.pi / 1e-3) / 2) - 1) < 5e-3)
I_log = [float(np.sum(wq * pg * (1 - pg) ** 4 * np.exp(-pg ** 2 / (4 * e)))) / (2 * e) for e in (1e-3, 1e-4, 1e-5)]
check("U14b borderline: for psi = p(1-p)^4 the same integral tends to psi'(0) = 1 (finite, non-zero): psi ~ p is the slowest admissible vanishing",
      abs(I_log[2] - 1) < abs(I_log[1] - 1) < abs(I_log[0] - 1) and abs(I_log[2] - 1) < 0.03, "%.4f %.4f %.4f" % tuple(I_log))
Psi_full = np.array([np.sum(wq * (1 - pg ** 2) * j0(b * pg)) for b in bs])
check("U15 for the shell-cone weight psi = 1-p^2: Psi(b) >= 0 on 0 <= b <= 60", Psi_full.min() > -1e-12, "min %.3e" % Psi_full.min())

# ----------------------------------------------------------------------------------------------
print("== 4. towers, Virasoro-Shapiro in 4D kinematics, spinning channel ==")
uu, X = sp.symbols("u X")
Rsym = lambda n: (sp.rf(uu + 1, n - 1) / sp.factorial(n)) ** 2


def legendre_coeffs(poly_u, n):
    px = sp.Poly(sp.expand(poly_u.subs(uu, n * (X - 1) / 2)), X)
    out = {}
    while not px.is_zero:
        k = px.degree()
        bk = sp.Poly(sp.legendre(k, X), X)
        out[k] = px.LC() / bk.LC()
        px = px - out[k] * bk
    return out


coefs = {n: legendre_coeffs(Rsym(n), n) for n in range(1, 9)}
check("U16 Virasoro-Shapiro residues have non-negative 4D Legendre coefficients, levels 1..8",
      all(v >= 0 for d in coefs.values() for v in d.values()))


def level_functional(n, k_=1):
    """sum over the spins of level n of c_J Lam(m^2 = n, J), computed from the residue function."""
    C = (k_ + 1) / k_
    x = pg * pg
    Rn = np.array([float(rf(-xx + 1, n - 1) / factorial(n)) ** 2 for xx in x])
    R0 = 1.0 / n ** 2
    return float(np.sum(wq * (C * (1 - x) ** k_ * (2 * n - x) * Rn - (1 - x) ** (k_ + 1) * ((2 * n - x) / (n * (n - x)) * Rn - 2 * x * x * R0 / (n * (n * n - x * x))))))


ok = True
for n in range(1, 5):
    spin_sum = sum(float(cj) * Lam(J, 1.0 / n) for J, cj in coefs[n].items())
    ok &= abs(spin_sum - level_functional(n)) < 1e-9 * (1 + abs(spin_sum))
Ln = [level_functional(n) for n in range(1, 41)]
check("U17 level sums: sum_J c_J Lam(n,J) = int [C psi (2n-x) R_n - psi0 (...)] dp (n <= 4) and are > 0 for n = 1..40", ok and min(Ln) > 0,
      "L_1 = %.4f, L_40 = %.3e" % (Ln[0], Ln[-1]))
# exact massless pole: C int psi (1 - N^(-2p^2))/p^2 dp ~ 2 sqrt(2 pi ln N), so L_n ~ sqrt(2 pi)/(n sqrt(ln n)): not summable
scal = [level_functional(n) * n * np.sqrt(np.log(n)) for n in (5, 10, 20, 40, 80, 160)]
check("U18 Virasoro-Shapiro (exact pole 1/p^2): n sqrt(ln n) L_n increases towards sqrt(2 pi), so the level sum diverges like 2 sqrt(2 pi ln N)",
      all(a < b for a, b in zip(scal, scal[1:])) and 1.8 < scal[0] and scal[-1] < np.sqrt(2 * np.pi),
      "%.3f %.3f %.3f %.3f %.3f %.3f -> %.3f" % (tuple(scal) + (np.sqrt(2 * np.pi),)))
T1 = 1 - 5 * yv                                                         # shell average of P^{(0,8)}_1(1-2y sin^2)
shell_jac = lambda k: sum((-1) ** j * comb(k, j) * comb(k + 8 + j, j) * comb(2 * j, j) * sp.Rational(1, 4 ** j) * yv ** j for j in range(k + 1))
check("U19 spinning channel: the shell average of P^{(0,8)}_k is NOT positive: k = 1 gives 1 - 5y (< 0 for y > 1/5), k = 2 gives -2/9 at y = 2/9",
      sp.expand(shell_jac(1) - T1) == 0 and shell_jac(1).subs(yv, 1) == -4 and shell_jac(2).subs(yv, sp.Rational(2, 9)) == sp.Rational(-2, 9))

from scipy.special import gammaln


def level_functional_log(n):
    """same level sum for the log weight psi = p(1-p)^4, psi0 = p(1-p)^5, C = 15/4 (x = p^2)."""
    xq, wq_ = leggauss(1000)
    p_, w_ = (xq + 1) / 2, wq_ / 2
    x = p_ * p_
    Rn = np.exp(2 * (gammaln(n - x) - gammaln(1 - x) - gammaln(n + 1)))
    return float(np.sum(w_ * (3.75 * p_ * (1 - p_) ** 4 * (2 * n - x) * Rn
                              - p_ * (1 - p_) ** 5 * ((2 * n - x) / (n * (n - x)) * Rn - 2 * x * x / n ** 2 / (n * (n * n - x * x))))))


LL = [level_functional_log(n) for n in (1, 2, 3, 5, 10, 20, 40, 80, 160, 640, 2560)]
scalL = [l_ * n * np.log(n) for l_, n in zip(LL[4:], (10, 20, 40, 80, 160, 640, 2560))]
check("U18b log weight on Virasoro-Shapiro: level sums > 0 and n ln n L_n increasing, below C/2 = 15/8: the sum diverges like ln ln N",
      min(LL) > 0 and all(a < b for a, b in zip(scalL, scalL[1:])) and scalL[-1] < 15 / 8, "n ln n L_n: " + " ".join("%.3f" % v for v in scalL))
qq = sp.Symbol("q")
spin4 = sp.integrate(qq * (1 - qq) ** 2 * (1 - qq ** 2) ** 4 * (1 - 10 * qq ** 2), (qq, 0, 1))
check("U19b nor does Lemma A: int_0^1 q(1-q)^2 d^5_{4,4}(1-2q^2) dq = %s < 0   (d^5_{4,4} = ((1+X)/2)^4 (5X-4))" % spin4,
      spin4 < 0 and sp.expand(sp.jacobi(1, 0, 8, X) - (5 * X - 4)) == 0)

# ----------------------------------------------------------------------------------------------
bad = [n for n, ok in RESULTS if not ok]
print("\n%d checks, %d failed" % (len(RESULTS), len(bad)))
if bad:
    for n in bad:
        print("  FAILED:", n)
    sys.exit(1)
print("ALL CHECKS PASSED")
