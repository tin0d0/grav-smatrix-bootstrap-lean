#!/usr/bin/env python
"""Phase 12 verifier: the one-parameter satellite f_sat(c) = f_VS (1 + c stu/((1+s)(1+t)(1+u))) in D = 10.

Every claim of theory/phase12_string_uniqueness_satellite.md marked with a tag (A1.., B1.., ...) is checked here.
Exact rational arithmetic for every partial wave; mpmath (60 digits) for the Gamma-function identities.
Run:  python/.venv/bin/python theory/verify/verify_phase12_satellite.py        (exit 0 iff all checks pass)
"""
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import factorial

import mpmath as mp
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []
NCHK = 0
T0 = time.time()


def check(tag, ok, msg=""):
    global NCHK
    NCHK += 1
    print(("PASS " if ok else "FAIL ") + tag + "  " + msg, flush=True)
    if not ok:
        FAILS.append(tag)


mp.mp.dps = 60
C0 = Fr(3, 16)

# =====================================================================
# A. The function, its residues, its low-energy expansion
# =====================================================================
print("== A: the function ==")


def fVS(s, t):
    u = -s - t
    return -mp.gamma(-s)*mp.gamma(-t)*mp.gamma(-u)/(mp.gamma(1 + s)*mp.gamma(1 + t)*mp.gamma(1 + u))


def V(a, b, s, t):
    u = -s - t
    return mp.gamma(a - s)*mp.gamma(a - t)*mp.gamma(a - u)/(mp.gamma(b + s)*mp.gamma(b + t)*mp.gamma(b + u))


def fsat(c, s, t):
    u = -s - t
    return fVS(s, t)*(1 + c*s*t*u/((1 + s)*(1 + t)*(1 + u)))


pts = [(mp.mpf("0.37"), mp.mpf("-0.81")), (mp.mpf("-1.63"), mp.mpf("0.44")), (mp.mpf("2.31"), mp.mpf("-0.57"))]
cq = mp.mpf(3)/16
err = max(abs(fsat(cq, s, t) - fVS(s, t) - cq*V(1, 2, s, t))/abs(fsat(cq, s, t)) for s, t in pts)
check("A1", err < mp.mpf(10)**-50, "f_sat = f_VS + c V_{1,2}, V_{1,2} = prod Gamma(1-x)/Gamma(2+x)  (rel. err %s); c = -epsilon of uniqueness_siege.md" % mp.nstr(err, 3))

# residues against the function itself (seat lore 'residue-check')
worst = 0
for n in range(1, 8):
    for tq in (mp.mpf("-0.413"), mp.mpf("0.77"), mp.mpf("-2.39")):
        eps = mp.mpf(10)**-30
        num = -eps*fsat(cq, n + eps, tq)
        S = mp.rf(tq + 1, n - 1)
        Z = mp.rf(tq, n - 1)*mp.rf(tq + 2, n - 1)
        cn = cq*n/(n + 1)
        cl = (S**2 + cn*Z)/mp.factorial(n)**2
        worst = max(worst, abs(num - cl)/abs(cl))
check("A2", worst < mp.mpf(10)**-25, "-Res_{s=n} f_sat = [S(t)^2 + c_n S(t-1)S(t+1)]/n!^2, S = (t+1)_{n-1}, c_n = c n/(n+1), n <= 7 (rel. err %s)" % mp.nstr(worst, 3))

ts, cs, xs = sp.symbols("t c x")
ok = True
for n in range(2, 10):
    S = sp.rf(ts + 1, n - 1)
    Zp = sp.rf(ts, n - 1)*sp.rf(ts + 2, n - 1)
    Tp = sp.rf(ts + 2, n - 3) if n >= 3 else 1/(ts + 1)
    ok &= sp.simplify(sp.expand(S**2 - Zp) - sp.expand((n - 1)*S*Tp)) == 0
check("A3", ok, "Turan identity S(t)^2 - S(t-1)S(t+1) = (n-1) S(t) T(t), T = (t+2)_{n-3}, n = 2..9 (symbolic)")

ok = True
for n in range(3, 9):
    tx = sp.Rational(n, 2)*(xs - 1)
    S = sp.rf(tx + 1, n - 1)
    y = sp.rf(tx + 1, n - 2)*sp.rf(tx + 2, n - 2)
    cn = cs*sp.Rational(n, n + 1)
    g = cs*n*(n - 1)/(n + 1 + cs*n)
    a2 = (sp.Integer(n - 2)**2 + 4*g)/n**2
    lhs = (1 + cn)*S**2 - cn*(n - 1)*y
    rhs = (1 + cn)*sp.Rational(n*n, 4)*y*(xs**2 - a2)
    ok &= sp.simplify(sp.expand(lhs - rhs)) == 0
    Tx = sp.rf(tx + 2, n - 3)
    ok &= sp.simplify(sp.expand(y - sp.Rational(n*n, 4)*(xs**2 - sp.Rational((n - 2)**2, n*n))*Tx**2)) == 0
check("A4", ok, "zero displacement: n!^2 R_n = (1+c_n)(n/2)^4 T^2 (x^2-a0^2)(x^2-a^2), a0 = (n-2)/n, a^2 = a0^2 + 4 gamma_n/n^2, gamma_n = c n(n-1)/(n+1+cn), n = 3..8 (symbolic)")

# Wilson coefficients: stu f = 1 + g0 e3 - g2 e2 e3 + g3 e3^2 + ...
e2, e3 = sp.symbols("e2 e3")
z3, z5, z7 = sp.symbols("z3 z5 z7")
lam = sp.symbols("lam")
# power sums with e1 = 0: p3 = 3 e3, p5 = -5 e2 e3, p7 = 7 e2^2 e3 ; weights: e2 -> lam^2, e3 -> lam^3
expo = 2*z3*e3*lam**3 - 2*z5*e2*e3*lam**5 + 2*z7*e2**2*e3*lam**7
vs_series = sp.series(sp.exp(expo), lam, 0, 9).removeO()
fac = 1 + cs*e3*lam**3/(1 + e2*lam**2 + e3*lam**3)
ser = sp.expand(sp.series(sp.expand(vs_series)*sp.series(fac, lam, 0, 9).removeO(), lam, 0, 9).removeO())
g0s = ser.coeff(lam, 3).coeff(e3, 1)
g3s = ser.coeff(lam, 6).coeff(e3, 2)
check("A5a", sp.simplify(g0s - (2*z3 + cs)) == 0 and sp.simplify(g3s - g0s**2/2 + cs*(1 + cs/2)) == 0,
      "g0 = 2 zeta(3) + c,  g3 - g0^2/2 = -c (1 + c/2)   (symbolic series)")
# numerical confirmation of the series against the function at a small point (error is O(lam^9))
s0, t0 = mp.mpf("0.0011"), mp.mpf("-0.0023")
u0 = -s0 - t0
E2 = s0*t0 + t0*u0 + u0*s0
E3 = s0*t0*u0
val = sp.lambdify((e2, e3, cs, z3, z5, z7, lam), ser, "mpmath")(E2, E3, cq, mp.zeta(3), mp.zeta(5), mp.zeta(7), 1)
errs = abs(E3*fsat(cq, s0, t0) - val)
check("A5b", errs < mp.mpf(10)**-24 and abs(E3)**2 > mp.mpf(10)**-18, "series to degree 8 reproduces stu f_sat at |s| ~ 1e-3 to %s (degree-6 term ~ %s)" % (mp.nstr(errs, 3), mp.nstr(abs(E3)**2, 3)))
g0n = 2*mp.zeta(3) + cq
g3n = g0n**2/2 - cq*(1 + cq/2)
ok = abs(g3n/g0n - mp.mpf("1.2166754660218720187")) < mp.mpf(10)**-18 and g3n/g0n > mp.zeta(3)
try:
    AJ = json.load(open(os.path.join(ROOT, "results", "phase10_string_corner.json")))
    ac = AJ["analytic_candidate"]
    ok &= abs(mp.mpf(ac["g0"]) - g0n) < mp.mpf(10)**-50 and abs(mp.mpf(ac["g3"]) - g3n) < mp.mpf(10)**-50
    CEIL = Fr(AJ["exact_dual"]["upper"]) if isinstance(AJ["exact_dual"].get("upper"), str) else Fr(1220794113, 10**9)
    src = "agrees with results/phase10_string_corner.json"
except Exception as exc:                                                    # the file belongs to another seat
    CEIL = Fr(1220794113, 10**9)
    src = "results file not read (%s)" % type(exc).__name__
check("A5c", ok, "c = 3/16: g0 = %s, g3 = %s, g3/g0 = %s > zeta(3) = %s; %s" % (mp.nstr(g0n, 12), mp.nstr(g3n, 12), mp.nstr(g3n/g0n, 12), mp.nstr(mp.zeta(3), 12), src))

# separability (the exponential form: log(stu f) is a sum of odd power sums only)
L = sp.expand(sp.series(sp.log(fac), lam, 0, 9).removeO())
c6 = sp.factor(L.coeff(lam, 6))
c8 = sp.factor(L.coeff(lam, 8))
ok = sp.simplify(c6 + cs*(cs + 2)*e3**2/2) == 0 and sp.simplify(c8 - cs*(cs + 2)*e2*e3**2) == 0 and L.coeff(lam, 2) == 0 and L.coeff(lam, 4) == 0
check("A6a", ok, "log(1 + c e3/(1+e2+e3)): even-degree terms are -c(c+2)/2 e3^2 (degree 6) and c(c+2) e2 e3^2 (degree 8): they vanish iff c in {0,-2}")
sS, tS = sp.symbols("s t")
uS = -sS - tS
lhs = 1 - 2*sS*tS*uS/((1 + sS)*(1 + tS)*(1 + uS))
rhs = (1 - sS)*(1 - tS)*(1 - uS)/((1 + sS)*(1 + tS)*(1 + uS))
check("A6b", sp.simplify(lhs - rhs) == 0, "c = -2: the factor is prod (1-x)/(1+x), so -stu f = prod Gamma(2-x)/Gamma(2+x) is separable; it is non-unitary (1 + c_n < 0 for n >= 2)")

# KLT form of VS and the non-vanishing of the satellite on t = -1
err = max(abs(fVS(s, t) - mp.sin(mp.pi*t)/mp.pi*(mp.gamma(-s)*mp.gamma(-t)/mp.gamma(1 - s - t))*(mp.gamma(-t)*mp.gamma(s + t)/mp.gamma(1 + s)))/abs(fVS(s, t)) for s, t in pts)
check("A7a", err < mp.mpf(10)**-50, "f_VS = (sin pi t/pi) V(s,t) V(t,u), V(a,b) = Gamma(-a)Gamma(-b)/Gamma(1-a-b)  (rel. err %s)" % mp.nstr(err, 3))
worst = 0
for sq in (mp.mpf("0.37"), mp.mpf("-0.61"), mp.mpf("2.43")):
    num = fsat(cq, sq, -1 + mp.mpf(10)**-40)
    cl = cq/(sq*(sq + 1)*(1 - sq)*(2 - sq))
    worst = max(worst, abs(num - cl)/abs(cl))
check("A7b", worst < mp.mpf(10)**-35, "f_sat(s, t=-1) = c/(s(s+1)(1-s)(2-s)), not zero for c != 0 (rel. err %s); f_VS(s,-1) = 0" % mp.nstr(worst, 3))

# =====================================================================
# B. The cone of Gegenbauer-positive polynomials
# =====================================================================
print("== B: the positive cone ==")


def AB(D):
    l2 = Fr(D) - 3
    return (lambda J: (J + l2)/(2*J + l2)), (lambda J: Fr(J)/(2*J + l2))


def mulx(v, r, D):
    """(x - r) * sum_J v[J] P_J  in the basis P_J(1) = 1 of dimension D"""
    A, B = AB(D)
    out = [Fr(0)]*(len(v) + 1)
    for J, vj in enumerate(v):
        if vj == 0:
            continue
        out[J + 1] += A(J)*vj
        out[J] -= r*vj
        if J > 0:
            out[J - 1] += B(J)*vj
    return out


def from_monomials(cf, D):
    v = [Fr(cf[-1])]
    for c in reversed(cf[:-1]):
        v = mulx(v, 0, D)
        v[0] += c
    return v


def P_monomials(Jmax, D):
    A, B = AB(D)
    P = [[Fr(1)], [Fr(0), Fr(1)]]
    for J in range(1, Jmax):
        xp = [Fr(0)] + P[J]
        pm = P[J - 1] + [Fr(0)]*(len(xp) - len(P[J - 1]))
        P.append([(a - B(J)*b)/A(J) for a, b in zip(xp, pm)])
    return P


def binom(m, k):
    return factorial(m)//(factorial(k)*factorial(m - k))


ok = True
for D in (4, 5, 6, 7, 8, 9, 10, Fr(21, 2), 12):
    PM = P_monomials(14, D)
    ok &= all(sum(p) == 1 for p in PM)
    for J in range(1, 15):
        p = PM[J]
        ok &= min(from_monomials([k*p[k] for k in range(1, len(p))], D)) >= 0                      # derivative
        ok &= min(mulx(from_monomials(p, D), 0, D)) >= 0                                           # multiplication by x
        for kap in (Fr(11, 10), Fr(3, 2), Fr(3)):
            ok &= min(from_monomials([p[k]*kap**k for k in range(len(p))], D)) >= 0                # dilation
        for ep in (Fr(1, 10), Fr(1), Fr(2)):
            sh = [sum(p[m]*binom(m, k)*ep**(m - k) for m in range(k, len(p))) for k in range(len(p))]
            ok &= min(from_monomials(sh, D)) >= 0                                                  # translation
check("B1", ok, "Lemma 1: d/dx, x, dilation p(kx) (k >= 1) and translation p(x+e) (e >= 0) preserve the cone; P_J, J <= 14, D = 4..12")


def open_res(m, D):
    """S_m(x) = prod_{j=1}^{m-1} (x - (m-2j)/m): the level-m open-superstring residue up to (m/2)^{m-1}"""
    v = [Fr(1)]
    for j in range(1, m):
        v = mulx(v, Fr(m - 2*j, m), D)
    return v


MO = 120
ok = True
zeros = []
for m in range(1, MO + 1):
    v = open_res(m, 10)
    ok &= min(v) >= 0
    zeros += [(m, J) for J in range((m - 1) % 2, m, 2) if v[J] == 0]
check("B2", ok and zeros == [(3, 0)], "input (N): the open-superstring residues S_m are Gegenbauer-positive in D = 10 for every m <= %d (exact); only zero: (m,J) = (3,0)" % MO)
check("B3", min(open_res(3, Fr(21, 2))) < 0 and min(open_res(3, 10)) == 0, "S_3 = x^2 - 1/9 has P_0 coefficient 1/(D-1) - 1/9: negative for D > 10 (the critical dimension)")

# =====================================================================
# C. Exact partial waves in D = 10
# =====================================================================
print("== C: exact partial waves ==")


def jac(D, Jmax):
    """x^2 P_J = a[J] P_{J+2} + b[J] P_J + c[J] P_{J-2}"""
    A, B = AB(D)
    a, b, c = {}, {}, {}
    for J in range(0, Jmax + 3, 2):
        a[J] = A(J)*A(J + 1)
        b[J] = A(J)*B(J + 1) + (B(J)*A(J - 1) if J > 0 else 0)
        c[J] = B(J)*B(J - 1) if J > 1 else Fr(0)
    return a, b, c


def mulx2(v, r, tabs):
    """(x^2 - r) * sum_i v[i] P_{2i}"""
    a, b, c = tabs
    out = [Fr(0)]*(len(v) + 1)
    for i, vi in enumerate(v):
        if vi == 0:
            continue
        J = 2*i
        out[i + 1] += a[J]*vi
        out[i] += (b[J] - r)*vi
        if i > 0:
            out[i - 1] += c[J]*vi
    return out


def level(n, tabs):
    """z = T^2, y = (x^2-a0^2) z, S2 = (x^2-a0^2) y   in x-units (monic), n >= 3"""
    z = [Fr(1)]
    for j in range(2, n - 1):
        z = mulx2(z, Fr((n - 2*j)**2, n*n), tabs)
    a02 = Fr((n - 2)**2, n*n)
    y = mulx2(z, a02, tabs)
    return z, y, mulx2(y, a02, tabs)


INF = Fr(10**12)


def tauhat(n, y, S2):
    """tauhat_J = [S^2]_J / ((n-1) y_J)  (t-units)"""
    w = Fr(4*(n - 1), n*n)
    return [S2[i]/(y[i]*w) if y[i] != 0 else INF for i in range(len(y))]


def need(n, c=C0):
    return c*n/(n + 1 + c*n)


# n = 1, 2 by hand
Ds = sp.symbols("D")
r20 = sp.simplify((1 + 2*cs/3)/(Ds - 1) - 2*cs/3)
check("C1", sp.simplify(r20 - (3 - 2*(Ds - 2)*cs)/(3*(Ds - 1))) == 0 and r20.subs({Ds: 10, cs: sp.Rational(3, 16)}) == 0,
      "n = 2: R = (1+c_2) x^2 - c_2, c_2 = 2c/3; its P_0 coefficient is (3 - 2(D-2)c)/(3(D-1)): zero at c = 3/(2(D-2)) = 3/16 in D = 10; n = 1: R = 1 + c/2")

# the recurrence against direct integration with weight (1-x^2)^3
TAB10 = jac(10, 2*620)
ok = True
for n in (3, 4, 5, 6):
    z, y, S2 = level(n, TAB10)
    g = C0*n*(n - 1)/(n + 1 + C0*n)
    rec = [S2[i] - Fr(4)*g/(n*n)*(y[i] if i < len(y) else 0) for i in range(len(S2))]
    a02 = sp.Rational((n - 2)**2, n*n)
    a2 = a02 + sp.Rational(4)*sp.Rational(g.numerator, g.denominator)/(n*n)
    poly = (xs**2 - a02)*(xs**2 - a2)
    for j in range(2, n - 1):
        poly *= (xs**2 - sp.Rational((n - 2*j)**2, n*n))
    for i in range(n):
        PJ = sp.gegenbauer(2*i, sp.Rational(7, 2), xs)/sp.gegenbauer(2*i, sp.Rational(7, 2), 1)
        w = (1 - xs**2)**3
        cf = sp.integrate(sp.expand(poly*PJ*w), (xs, -1, 1))/sp.integrate(sp.expand(PJ**2*w), (xs, -1, 1))
        ok &= sp.Rational(rec[i].numerator, rec[i].denominator) == cf
check("C2", ok, "tridiagonal recurrence = direct Gegenbauer projection with weight (1-x^2)^3, satellite at c = 3/16, n = 3..6 (exact)")

NV = 120
allpos = True
strict = True
mins = {}
mono_fail = []
ratio_min = None
waves = 3
for n in range(3, NV + 1):
    z, y, S2 = level(n, TAB10)
    waves += n
    allpos &= min(z) >= 0 and min(y) >= 0 and min(S2) > 0
    th = tauhat(n, y, S2)
    i0 = min(range(len(th)), key=lambda i: th[i])
    mins[n] = (th[i0], 2*i0, th[0])
    strict &= th[i0] > need(n)
    if not all(th[i + 1] >= th[i] for i in range(len(th) - 1)):
        mono_fail.append(n)
    cn = C0*n/(n + 1)
    rr = (1 + cn)*(1 - need(n)/th[i0])
    if ratio_min is None or rr < ratio_min[0]:
        ratio_min = (rr, n, 2*i0)
check("C3", allpos and strict, "D = 10, c = 3/16: every partial wave of levels 3..%d is strictly positive (%d waves with n = 1, 2; the only zero is (2,0)); T^2, y = S T and S^2 are Gegenbauer-positive" % (NV, waves))
check("C4", mins[3][:2] == (Fr(7, 26), 2) and min(mins[n][0] for n in range(4, NV + 1)) == Fr(13, 33) and mins[4][:2] == (Fr(13, 33), 2),
      "tightest waves after (2,0): tauhat_{3,2} = 7/26 (threshold c* = 28/57), then tauhat_{4,2} = 13/33 (c* = 13/16); needed: tauhat >= c n/(n+1+cn) < 3/19")
check("C5", ratio_min == (Fr(277, 448), 3, 2), "min over n >= 3 of a_{n,J}^sat / a_{n,J}^VS = 277/448 at (3,2)  (solver-astra's min_strict_ratio)")
check("C6", mono_fail == list(range(3, 18)), "tauhat_J(n) is non-decreasing in J for every 18 <= n <= %d, and for no n <= 17: the minimum over J sits at J = 0 from n = 18 on" % NV)

LJ = json.load(open(os.path.join(HERE, "phase12_satellite_levels.json")))
recs = {r["n"]: r for r in LJ["levels"]}
ok = sorted(recs) == list(range(3, LJ["n_max"] + 1)) and all(r["ok"] for r in recs.values())
ok &= all(recs[n]["mono"] == (n >= 18) for n in recs)
ok &= all(abs(recs[n]["tau_min"] - float(mins[n][0])) < 1e-12 and recs[n]["J_min"] == mins[n][1] for n in range(3, NV + 1))
ok &= sum(recs[n]["waves"] for n in recs) == sum(range(3, LJ["n_max"] + 1))
tmin_all = min(recs[n]["tau_min"] for n in recs)
check("C7a", ok and abs(tmin_all - 7/26) < 1e-12 and LJ["n_max"] >= 600,
      "stored exact run: all %d waves of levels 3..%d positive at c = 3/16, tauhat >= 7/26 > 3/19, monotone in J for n >= 18; levels <= %d reproduced here" % (sum(recs[n]["waves"] for n in recs), LJ["n_max"], NV))
ok = True
for n in (250, 600):
    z, y, S2 = level(n, TAB10)
    th = tauhat(n, y, S2)
    i0 = min(range(len(th)), key=lambda i: th[i])
    ok &= min(z) >= 0 and min(y) >= 0 and min(S2) > 0 and th[i0] > need(n) and 2*i0 == recs[n]["J_min"] and abs(float(th[i0]) - recs[n]["tau_min"]) < 1e-12
    ok &= all(th[i + 1] >= th[i] for i in range(len(th) - 1))
    ok &= max([2*i for i in range(len(th)) if th[i] < 1]) == recs[n]["Jc"]
check("C7b", ok, "levels 250 and 600 recomputed from scratch agree with the stored run (positivity, minimum, monotonicity, J_c)")

# evidence (not proof) for the large-n picture
Hn = lambda n: sum(Fr(1, i) for i in range(1, n))
rat = [recs[n]["Jc"]*(recs[n]["Jc"] + 7)/float(8*n*Hn(n)) for n in (100, 200, 400, 600)]
t0s = [recs[n]["tau_min"] for n in range(18, LJ["n_max"] + 1)]
check("C8", all(0.85 < r < 1 for r in rat) and all(t0s[i] < t0s[i + 1] for i in range(len(t0s) - 1)),
      "numerical: the satellite term is negative only for J <= J_c(n), J_c(J_c+7)/(8 n H_{n-1}) = %s at n = 100, 200, 400, 600; tauhat_0(n) increases for 18 <= n <= %d (%.4f -> %.4f)" % (", ".join("%.3f" % r for r in rat), LJ["n_max"], t0s[0], t0s[-1]))

# the cone certified by input (N) does not contain the displaced-zero factor (float LP, numerical statement)
import numpy as np
from scipy.optimize import linprog


def cone_lp(n, d):
    """max theta with u(u - theta U1) = q0 + u q1 + u^2 q2, q_i even, Gegenbauer-positive, degree <= d; u = x^2 - a0^2, U1 = 1 - a0^2"""
    tabs = jac(10, 2*d + 12)
    a02 = Fr((n - 2)**2, n*n)
    K = d//2 + 1
    Lr = K + 2
    vec = lambda v: [float(v[i]) if i < len(v) else 0.0 for i in range(Lr)]
    A = np.zeros((Lr, 3*K + 1))
    for k in range(K):
        e = [Fr(0)]*k + [Fr(1)]
        ue = mulx2(e, a02, tabs)
        A[:, k], A[:, K + k], A[:, 2*K + k] = vec(e), vec(ue), vec(mulx2(ue, a02, tabs))
    u1 = mulx2([Fr(1)], a02, tabs)
    A[:, 3*K] = [float(1 - a02)*q for q in vec(u1)]
    cost = np.zeros(3*K + 1)
    cost[-1] = -1
    res = linprog(cost, A_eq=A, b_eq=np.array(vec(mulx2(u1, a02, tabs))), bounds=[(0, None)]*(3*K) + [(None, None)], method="highs")
    return res.x[-1] if res.status == 0 else None


lp = {n: cone_lp(n, 24) for n in (3, 4, 8, 20, 80)}
check("C9", abs(lp[3] - 7/26) < 1e-7 and all(lp[n] is not None and abs(lp[n]) < 1e-7 for n in (4, 8, 20, 80)),
      "numerical (float LP, multipliers of degree <= 24): the largest theta with (x^2-a0^2)(x^2-a0^2-theta(1-a0^2)) in P + uP + u^2 P is %s; zero for n >= 4, so this cone cannot prove (W)"
      % ", ".join("n=%d: %.4f" % (n, lp[n]) for n in lp))

# =====================================================================
# D. Other dimensions: the window and the critical dimension
# =====================================================================
print("== D: dimensions ==")
ND = 30


def window(D, NM):
    """exact [c_lo, c_hi] from all waves with n <= NM (levels >= 3) and the (2,0) wave; the bound c >= -(n+1)/n of the top trajectory is included"""
    tabs = jac(D, 2*NM + 2)
    hi = (Fr(3, 2)/(Fr(D) - 2), 2, 0)
    lo = (Fr(-10**6), 0, 0)
    for n in range(3, NM + 1):
        z, y, S2 = level(n, tabs)
        w = Fr(4*(n - 1), n*n)
        for i in range(len(S2)):
            s = S2[i]
            C = s - w*(y[i] if i < len(y) else 0)                      # coefficient of c_n: [S(t-1)S(t+1)]_J
            if C < 0:
                c = s/(-C)*Fr(n + 1, n)
                if c < hi[0]:
                    hi = (c, n, 2*i)
            elif C > 0:
                c = -s/C*Fr(n + 1, n)
                if c > lo[0]:
                    lo = (c, n, 2*i)
            elif s < 0:
                return None
    return lo, hi


ok = True
nexts = []
for D in (4, 5, 6, 7, 8, 9, 10):
    tabs = jac(D, 2*ND + 2)
    best = None
    for n in range(3, ND + 1):
        z, y, S2 = level(n, tabs)
        ok &= min(z) >= 0 and min(y) >= 0 and min(S2) >= 0
        for i, t in enumerate(tauhat(n, y, S2)):
            if t < 1:
                c = Fr(n + 1, n)*t/(1 - t)
                if best is None or c < best[0]:
                    best = (c, n, 2*i)
    ok &= best[0] > Fr(3, 2)/(D - 2)
    nexts.append("D=%d: %s<%s at (%d,%d)" % (D, Fr(3, 2)/(D - 2), best[0], best[1], best[2]))
check("D1", ok, "c_max(D) = 3/(2(D-2)) from the (2,0) wave alone, levels <= %d, D = 4..10; next thresholds: %s" % (ND, "; ".join(nexts)))
th32 = sp.Rational(1, 4)*(24 - Ds)/(Ds + 3)
tab = jac(13, 12)
z, y, S2 = level(3, tab)
ok = tauhat(3, y, S2)[1] == Fr(11, 64) and th32.subs(Ds, 13) == sp.Rational(11, 64)
tab = jac(10, 12)
z, y, S2 = level(3, tab)
ok &= tauhat(3, y, S2)[1] == Fr(7, 26) and th32.subs(Ds, 10) == sp.Rational(7, 26)
c32 = sp.simplify(sp.Rational(4, 3)*th32/(1 - th32))
ok &= sp.simplify(c32 - 4*(24 - Ds)/(3*(5*Ds - 12))) == 0
D0 = max(sp.solve(sp.Eq(c32, sp.Rational(3, 2)/(Ds - 2)), Ds))
ok &= sp.simplify(D0 - (163 + sp.sqrt(17737))/16) == 0
check("D2", ok, "tauhat_{3,2}(D) = (24-D)/(4(D+3)), c*_{3,2}(D) = 4(24-D)/(3(5D-12)); it crosses 3/(2(D-2)) at D_0 = (163+sqrt(17737))/16 = %.4f, c_0 = %.5f" % (float(D0), float(sp.Rational(3, 2)/(D0 - 2))))
ok = True
rows = []
for D, exp_hi in ((10, (2, 0)), (14, (2, 0)), (18, (2, 0)), (19, (3, 2)), (22, (3, 2)), (23, (4, 4))):
    lo, hi = window(D, ND)
    ok &= (hi[1], hi[2]) == exp_hi and lo[0] <= hi[0]
    rows.append("D=%d: [%.4f,%.4f]" % (D, float(lo[0]), float(hi[0])))
lo, hi = window(10, ND)
ok &= lo[0] == -Fr(ND + 1, ND) and hi[0] == Fr(3, 16)
lo23, hi23 = window(23, ND)
ok &= hi23[0] == 0
lo24, hi24 = window(24, ND)
ok &= hi24[0] < 0
check("D3", ok, "windows from levels <= %d: %s; in D = 10 it is [-(n+1)/n at n = %d, 3/16]; the upper end is 0 at D = 23 (VS wave (4,4) vanishes) and negative at D = 24" % (ND, "; ".join(rows), ND))

# =====================================================================
# E. The branch -1 <= c <= 0
# =====================================================================
print("== E: negative c ==")
ok = True
for c in (Fr(-1), Fr(-1, 2), Fr(-1, 10)):
    for n in range(3, 61):
        z, y, S2 = level(n, TAB10)
        cn = c*n/(n + 1)
        w = Fr(4*(n - 1), n*n)
        ok &= 1 + cn >= 0 and all((1 + cn)*S2[i] - cn*w*(y[i] if i < len(y) else 0) >= 0 for i in range(len(S2)))
ok &= 1 + Fr(-21, 20)*21/22 < 0
check("E1", ok, "-1 <= c <= 0: R_n = (1+c_n) S^2 + |c_n| (n-1) S T is a sum of two cone elements (levels <= 60 exact, c = -1, -1/2, -1/10); for c < -1 the top trajectory 1 + c_n turns negative (c = -1.05: n = 21)")

# =====================================================================
# G. Multi-satellites against the ceiling
# =====================================================================
print("== G: multi-satellites ==")
worst = 0
for a, b, n in ((1, 2, 3), (2, 3, 4), (2, 4, 5), (3, 5, 4), (4, 7, 6)):
    for tq in (mp.mpf("-0.413"), mp.mpf("0.77")):
        eps = mp.mpf(10)**-30
        num = -eps*V(a, b, n + eps, tq)
        m = n + a - b
        cl = (-1)**b*mp.rf(tq + 1 - a, m)*mp.rf(tq + b, m)/(mp.factorial(n - a)*mp.factorial(n + b - 1))
        worst = max(worst, abs(num - cl)/abs(cl))
check("G1", worst < mp.mpf(10)**-25, "-Res_{s=n} V_{a,b} = (-1)^b (t+1-a)_m (t+b)_m/((n-a)!(n+b-1)!), m = n+a-b  (against the function, rel. err %s)" % mp.nstr(worst, 3))
worst = 0
for a, b in ((1, 2), (2, 4), (3, 5)):
    g0v = (mp.gamma(a)/mp.gamma(b))**3
    g3v = -g0v*(mp.polygamma(2, a) + mp.polygamma(2, b))/2
    sa, ta = mp.mpf("0.31"), mp.mpf("-0.77")
    tay = mp.taylor(lambda q: V(a, b, q*sa, q*ta), 0, 3)
    worst = max(worst, abs(tay[0] - g0v)/abs(g0v), abs(tay[3] - g3v*sa*ta*(-sa - ta))/abs(g3v))
check("G2", worst < mp.mpf(10)**-30, "g0(V_{a,b}) = (Gamma(a)/Gamma(b))^3, g3(V_{a,b}) = -g0 (psi''(a)+psi''(b))/2  (Taylor expansion of the function, err %s)" % mp.nstr(worst, 3))

CJ = json.load(open(os.path.join(HERE, "phase12_multisat_certs.json")))
NG = 60
tabsG = jac(10, 2*NG + 40)


def vres(a, b, n):
    m = n + a - b
    v = [Fr(1)]
    for i in range(m):
        v = mulx2(v, Fr((n + 2*(a - 1 - i))**2, n*n), tabsG)
    pref = Fr((-1)**b*n**(2*m), 4**m*factorial(n - a)*factorial(n + b - 1))
    return [pref*q for q in v]


cacheG = {}


def waveG(n, p):
    if (n, p) not in cacheG:
        cacheG[(n, p)] = vres(p[0], p[1], n) if n >= p[0] else []
    return cacheG[(n, p)]


ok = True
ratios = []
Z3 = mp.zeta(3)
for cert in CJ["certs"]:
    prs = [tuple(p) for p in cert["directions"]]
    cv = [Fr(c) for c in cert["coefficients"]]
    K = cert["K"]
    ok &= prs == [(a, b) for a in range(1, K + 1) for b in range(a + 1, min(2*a, K + 1) + 1)]
    wmin = None
    for n in range(1, NG + 1):
        base = [-q for q in waveG(n, (0, 1))]
        for i in range(n):
            val = base[i] + sum(c*(waveG(n, p)[i] if i < len(waveG(n, p)) else 0) for p, c in zip(prs, cv))
            ok &= val >= 0
    g0e = 2*Z3 + sum(mp.mpf(c.numerator)/c.denominator*(mp.gamma(a)/mp.gamma(b))**3 for c, (a, b) in zip(cv, prs))
    g3e = 2*Z3**2 + sum(-mp.mpf(c.numerator)/c.denominator*(mp.gamma(a)/mp.gamma(b))**3*(mp.polygamma(2, a) + mp.polygamma(2, b))/2 for c, (a, b) in zip(cv, prs))
    ok &= abs(g3e/g0e - mp.mpf(cert["ratio"])) < mp.mpf(10)**-10 and g3e < g0e**2/2
    ratios.append(g3e/g0e)
ceil = mp.mpf(CEIL.numerator)/CEIL.denominator
ok &= all(ratios[i] < ratios[i + 1] for i in range(len(ratios) - 1)) and ratios[-1] < ceil and abs(ratios[0] - g3n/g0n) < mp.mpf(10)**-6
check("G3", ok, "certificates K = 1..%d (complete same-spectrum class, %d directions at K = %d): every partial wave of levels <= %d non-negative (exact); g3/g0 = %s; all below the parabola and below the Lean ceiling %s (gap %s)"
      % (len(ratios), len(CJ["certs"][-1]["directions"]), len(ratios), NG, ", ".join(mp.nstr(r, 9) for r in ratios), mp.nstr(ceil, 10), mp.nstr(ceil - ratios[-1], 3)))

print("\n%d checks, %.0f s" % (NCHK, time.time() - T0))
if FAILS:
    print("%d FAILED: %s" % (len(FAILS), ", ".join(FAILS)))
    sys.exit(1)
print("ALL CHECKS PASSED")
