"""Numerical verification of theory/uniqueness_siege.md.  Run from theory/verify/:

    ../../python/.venv/bin/python verify_siege.py
"""
import sys
from fractions import Fraction
from math import factorial

import mpmath as mp
import numpy as np
from scipy.optimize import linprog

from vs_common import f_vs, v_coeff, vs_wilson

mp.mp.dps = 30
FAILS = []
Z3, Z5 = mp.zeta(3), mp.zeta(5)


def check(name, lhs, rhs, tol=mp.mpf(10) ** -20):
    err = abs(lhs - rhs)
    ok = err <= tol * max(1, abs(rhs))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {mp.nstr(err, 3)}")
    if not ok:
        FAILS.append(name)
        print("        lhs =", mp.nstr(lhs, 25), " rhs =", mp.nstr(rhs, 25))


def check_true(name, cond, info=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {info}")
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- exact polynomial tools
def pmul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


_GEG = {}


def geg_polys(D, Jmax):
    """Coefficient lists (in x) of P_J^{(D)}, P_J(1)=1: (J+D-3) P_{J+1} = (2J+D-3) x P_J - J P_{J-1}."""
    ps = _GEG.setdefault(D, [[Fraction(1)], [Fraction(0), Fraction(1)]])
    while len(ps) <= Jmax:
        J = len(ps) - 1
        a = [Fraction(0)] + [Fraction(2 * J + D - 3, J + D - 3) * c for c in ps[J]]
        b = [Fraction(J, J + D - 3) * c for c in ps[J - 1]] + [Fraction(0)] * 2
        ps.append([ai - bi for ai, bi in zip(a, b)])
    return ps


def project(D, poly):
    """Gegenbauer coefficients {J: c_J} of a polynomial given by its coefficient list in x."""
    rem = list(poly)
    ps = geg_polys(D, len(rem) - 1)
    out = {}
    for J in range(len(rem) - 1, -1, -1):
        c = rem[J] / ps[J][J]
        out[J] = c
        if c:
            for i, pc in enumerate(ps[J]):
                rem[i] -= c * pc
    return out


_RES = {}


def residue_poly(k, n):
    """-Res_{s=n} f^{(k)} as a polynomial in x (t = n(x-1)/2); k = 0 is Virasoro-Shapiro.
    f^{(k)} = -prod_{x=s,t,u} Gamma(k-x)/Gamma(k+1+x)."""
    if (k, n) in _RES:
        return _RES[(k, n)]
    if n < k or n < 1:
        return [Fraction(0)]
    poly = [Fraction((-1) ** k, factorial(n - k) * factorial(n + k))]
    h = Fraction(n, 2)
    for j in range(1, n):
        poly = pmul(poly, [j - k - h, h])
        poly = pmul(poly, [j + k - h, h])
    _RES[(k, n)] = poly
    return poly


_PW = {}


def pw(D, k, n):
    if (D, k, n) not in _PW:
        _PW[(D, k, n)] = project(D, residue_poly(k, n))
    return _PW[(D, k, n)]


def f_sat_k(k, s, t):
    u = -s - t
    return -(mp.gamma(k - s) * mp.gamma(k - t) * mp.gamma(k - u)) / (mp.gamma(k + 1 + s) * mp.gamma(k + 1 + t) * mp.gamma(k + 1 + u))


def P(D, J, x):
    return mp.hyp2f1(-J, J + D - 3, mp.mpf(D - 2) / 2, (1 - x) / 2)


# =====================================================================
# U1. The satellite tower f^{(k)}: closed forms, Wilson coefficients, residues
# =====================================================================
print("== U1: satellites f^(k) = -prod Gamma(k-x)/Gamma(k+1+x) ==")
s0, t0 = mp.mpf("0.37"), mp.mpf("-0.61")
u0 = -s0 - t0
check("f^(0) = f_VS", f_sat_k(0, s0, t0), f_vs(s0, t0))
check("f_VS + eps f^(1) = (1 - eps stu/((1+s)(1+t)(1+u))) f_VS", f_vs(s0, t0) + mp.mpf("0.3") * f_sat_k(1, s0, t0), (1 - mp.mpf("0.3") * s0 * t0 * u0 / ((1 + s0) * (1 + t0) * (1 + u0))) * f_vs(s0, t0))
for k in (1, 2, 3):
    check(f"f^({k}) crossing s<->t", f_sat_k(k, s0, t0), f_sat_k(k, t0, s0))
    check(f"f^({k}) crossing t<->u", f_sat_k(k, s0, t0), f_sat_k(k, s0, u0))
    # Wilson coefficients from log-Gamma expansion: g0 = -1/k^3, g2 = -1/(2k^5), g3 = (psi''(k)+psi''(k+1))/(2k^3)
    g0k, g2k = -mp.mpf(1) / k**3, -mp.mpf(1) / (2 * k**5)
    g3k = (mp.polygamma(2, k) + mp.polygamma(2, k + 1)) / (2 * mp.mpf(k) ** 3)
    e = mp.mpf("1e-5")
    sm, tm = 3 * e, -2 * e
    um = -sm - tm
    s2, s3 = sm**2 + tm**2 + um**2, sm * tm * um
    check(f"f^({k}) low-energy = g0 + g2 sigma2 + g3 sigma3 (g0=-1/k^3, g2=-1/(2k^5), g3=(psi''(k)+psi''(k+1))/(2k^3))", f_sat_k(k, sm, tm), g0k + g2k * s2 + g3k * s3, tol=mp.mpf(10) ** -17)
    # residues
    for n in (k, k + 1, k + 3):
        tt = mp.mpf("-0.43")
        num = -(mp.mpf("1e-12")) * f_sat_k(k, n + mp.mpf("1e-12"), tt)
        xx = 1 + 2 * tt / n
        ex = sum(mp.mpf(c.numerator) / c.denominator * xx**i for i, c in enumerate(residue_poly(k, n)))
        check(f"-Res_(s={n}) f^({k}) polynomial formula", num, ex, tol=mp.mpf(10) ** -9)
check("g3^(1) = 1 - 2 zeta(3)", (mp.polygamma(2, 1) + mp.polygamma(2, 2)) / 2, 1 - 2 * Z3)

# graviton-less superconvergence: telescoping for G_1 = -f^(1)
ok = True
for N in (1, 2, 3, 7, 20):
    for tq in (Fraction(-1, 3), Fraction(-7, 5), Fraction(2, 7)):
        lhs = Fraction(0)
        for n in range(1, N + 1):
            x = 1 + 2 * tq / n
            lhs += (2 * n + tq) * (-sum(c * x**i for i, c in enumerate(residue_poly(1, n))))
        rf1 = Fraction(1)
        for j in range(N - 1):
            rf1 *= tq + 1 + j
        rf2 = Fraction(1)
        for j in range(N):
            rf2 *= tq + 2 + j
        ok &= lhs == rf1 * rf2 / (factorial(N - 1) * factorial(N + 1))
check_true("telescoping: sum_{n<=N} (2n+t) Res_n[G_1] = (t+1)_{N-1}(t+2)_N/((N-1)!(N+1)!)  (exact)", ok)

# =====================================================================
# U2. f_sat1: residues, forward limit, Wilson coefficients, Regge limit
# =====================================================================
print("\n== U2: f_sat1 structure ==")
ok = True
for n in range(2, 12):
    r0 = residue_poly(0, n)
    r1 = residue_poly(1, n)
    v0 = sum(r0)          # x = 1  <=> t = 0
    v1_ = sum(r1)
    ok &= (v0 == Fraction(1, n * n)) and (v1_ == 0)
check_true("forward limit: Res_n f^(1)(t=0) = 0 for n >= 2 (only level 1 changes the forward amplitude)", ok)
check_true("level 1: residue of f_sat1 is 1 - eps/2", residue_poly(1, 1) == [Fraction(-1, 2)])
ok = True
for n in range(2, 30):
    lead0, lead1 = residue_poly(0, n)[-1], residue_poly(1, n)[-1]
    ok &= lead1 / lead0 == Fraction(-n, n + 1)
check_true("leading trajectory: rho_{n,2n-2}(eps)/rho^VS = 1 - eps n/(n+1)", ok)
for D in (4, 5, 6, 10):
    c0, c1 = pw(D, 0, 2), pw(D, 1, 2)
    check_true(f"D={D}: rho_(2,0)(eps) = (3 + 2(D-2) eps)/(12(D-1))", c0[0] == Fraction(3, 12 * (D - 1)) and c1[0] == Fraction(2 * (D - 2), 12 * (D - 1)))
# Regge limit (averaged over the poles): Im f = pi s^{2t-2} (1+(1-eps)t)(1+t)/Gamma(2+t)^2
eps = mp.mpf("0.4")
for tt in (mp.mpf("-0.3"), mp.mpf("-1.5"), mp.mpf("0.6")):
    n = 4000
    xx_res = lambda k: (mp.rf(tt + 1 - k, n - 1) * mp.rf(tt + 1 + k, n - 1) * (-1) ** k / (mp.factorial(n - k) * mp.factorial(n + k)))
    dens = xx_res(0) + eps * xx_res(1)   # residue density = Im f / pi
    pred = mp.mpf(n) ** (2 * tt - 2) * (1 + (1 - eps) * tt) * (1 + tt) / mp.gamma(2 + tt) ** 2
    check(f"Regge residue density at t={tt}, n={n}", dens / pred, 1, tol=mp.mpf("2e-3"))

# =====================================================================
# U3. Unitarity window of f_sat1 and the positive-t saddle
# =====================================================================
print("\n== U3: unitarity window (exact rationals) and saddle picture ==")
NMAX = 40
for D in (4, 5, 6, 10):
    lo, hi, lo_at = None, None, None
    for n in range(1, NMAX + 1):
        c0, c1 = pw(D, 0, n), pw(D, 1, n)
        for J in range(0, 2 * n - 1, 2):
            a, b = c0[J], c1[J]     # need a + eps b >= 0
            if b > 0:
                cand = -a / b
                if lo is None or cand > lo:
                    lo, lo_at = cand, (n, J)
            elif b < 0:
                cand = -a / b
                if hi is None or cand < hi:
                    hi = cand
    check_true(f"D={D}: eps_min = -3/(2(D-2)) binding at (n,J)=(2,0) for n <= {NMAX}", lo == Fraction(-3, 2 * (D - 2)) and lo_at == (2, 0), f"(eps_min={lo}, sup of upper limits over n<={NMAX}: {float(hi):.5f} -> 1)")

# high-spin partial waves read the deformation factor at a POSITIVE-t saddle (D=4, Legendre Q_J)
D, n = 4, 40
c0, c1 = pw(D, 0, n), pw(D, 1, n)
worst = 0
for J in (20, 30, 40, 50, 60, 70):
    ratio = mp.mpf(c1[J].numerator) / c1[J].denominator / (mp.mpf(c0[J].numerator) / c0[J].denominator)   # rho^(1)/rho^VS

    def dg(tt):
        # d/dt log[ R_n^VS(t) Q_J(1+2t/n) ],  (x^2-1) Q_J' = (J+1)(Q_{J+1} - x Q_J)
        xq = 1 + 2 * tt / n
        qJ, qJ1 = mp.re(mp.legenq(J, 0, xq, type=3)), mp.re(mp.legenq(J + 1, 0, xq, type=3))
        return 2 * (mp.digamma(tt + n) - mp.digamma(tt + 1)) + (2 / mp.mpf(n)) * (J + 1) * (qJ1 - xq * qJ) / ((xq * xq - 1) * qJ)

    ts = mp.findroot(dg, (mp.mpf("1e-6"), mp.mpf(10 * n)), solver="bisect", tol=mp.mpf(10) ** -18, maxsteps=400)
    us = -n - ts
    pred = -mp.mpf(n) / (n + 1) * ts * us / ((1 + ts) * (1 + us))
    if J >= 50:
        worst = max(worst, abs(ratio / pred - 1))
    print(f"      J={J}: t*={mp.nstr(ts, 5)}  rho^(1)/rho^VS = {mp.nstr(ratio, 8)}  factor at saddle = {mp.nstr(pred, 8)}")
check_true("D=4, n=40, J>=50 (t* >= 2): rho^(1)_J/rho^VS_J = -(n/(n+1)) t u/((1+t)(1+u)) at the positive-t saddle, within 5% (leading order in 1/log n)", worst < mp.mpf("0.05"), f"(max rel. dev. {mp.nstr(worst, 3)})")
ok = True
for D in (4, 5, 6, 10):
    for n in range(2, NMAX + 1):
        c0, c1 = pw(D, 0, n), pw(D, 1, n)
        rs = [c1[J] / c0[J] for J in range(0, 2 * n - 1, 2)]
        ok &= min(rs) == rs[-1] == Fraction(-n, n + 1)
check_true(f"min_J rho^(1)_J/rho^VS_J = -n/(n+1), attained at J=2n-2 (D=4,5,6,10; n<={NMAX}) => upper limit eps <= (n+1)/n -> 1", ok)
c0, c1 = pw(10, 0, 3), pw(10, 1, 3)
check_true("D=10: the (n,J)=(3,0) ratio ties the top spin exactly: rho^(1)_(3,0)/rho^VS_(3,0) = -3/4 (critical-dimension marginality at eps=1)", c1[0] / c0[0] == Fraction(-3, 4))

# =====================================================================
# U4. Supersymmetric relation g3 = g0^2/2
# =====================================================================
print("\n== U4: the D^6R^4 relation g3 = g0^2/2 ==")
g = vs_wilson(6)
check("VS: g3 - g0^2/2 = 0", g[(0, 1)] - g[(0, 0)] ** 2 / 2, 0)
# string perturbation theory (Green-Vanhove normalisation): (Delta-12) E01 = -6 E00^2, Delta tau2^s = s(s-1) tau2^s
z2, z6 = mp.zeta(2), mp.zeta(6)
E00 = {mp.mpf(3) / 2: 2 * Z3, -mp.mpf(1) / 2: 4 * z2}
E01 = {3: 4 * Z3**2, 1: 8 * z2 * Z3, -1: mp.mpf(48) / 5 * z2**2, -3: mp.mpf(8) / 9 * z6}
src = {}
for a, ca in E00.items():
    for b, cb in E00.items():
        src[a + b] = src.get(a + b, 0) + ca * cb
for p_ in (3, 1, -1):
    check(f"(Delta-12)E01 = -6 E00^2 at order tau2^{p_} (genus {(3 - p_) // 2})", (p_ * (p_ - 1) - 12) * E01[p_], -6 * src[mp.mpf(p_)])
check_true("genus-3 term tau2^-3 is a homogeneous solution: s(s-1) = 12", (-3) * (-4) == 12)
for e_ in (mp.mpf("-0.1875"), mp.mpf("0.5"), mp.mpf(1)):
    g0e, g3e = 2 * Z3 - e_, 2 * Z3**2 + e_ * (1 - 2 * Z3)
    check(f"f_sat1(eps={e_}): g3 - g0^2/2 = eps(1 - eps/2)", g3e - g0e**2 / 2, e_ * (1 - e_ / 2))


def wilson(evec):
    g0 = 2 * Z3 + sum(-e / mp.mpf(k) ** 3 for k, e in enumerate(evec, start=1))
    g3 = 2 * Z3**2 + sum(e * (mp.polygamma(2, k) + mp.polygamma(2, k + 1)) / (2 * mp.mpf(k) ** 3) for k, e in enumerate(evec, start=1))
    return g0, g3


g0v, g3v = wilson([mp.mpf(-784) / 3573, mp.mpf(-730) / 25011])
check("2-satellite vertex of verifier-neon-2 (D=10): g0", g0v, mp.mpf("2.62719"), tol=mp.mpf("1e-5"))
check("   same vertex: g3/g0", g3v / g0v, mp.mpf("1.21765"), tol=mp.mpf("1e-5"))
check_true("   vertex lies below the parabola (g3 < g0^2/2), so c*T + (1-c)/(stu) hits g3 = g0^2/2 at g0 = 2 g3/g0", g3v < g0v**2 / 2, f"-> g0 = {mp.nstr(2 * g3v / g0v, 8)} > 2 zeta(3) = {mp.nstr(2 * Z3, 8)}")

# =====================================================================
# U5. Primal floors from the satellite polytope (LP), exact re-check of the optimum
# =====================================================================
print("\n== U5: satellite LP (primal floors for the best possible upper bounds) ==")


def build_rows(D, K, N):
    rows = []
    for n in range(1, N + 1):
        base = pw(D, 0, n)
        sats = [pw(D, k, n) if n >= k else {} for k in range(1, K + 1)]
        for J in range(0, 2 * n - 1, 2):
            rows.append([float(sats[k].get(J, 0) / base[J]) for k in range(K)])
    rows.append([float((-1) ** k) for k in range(1, K + 1)])   # leading Regge trajectory at n -> infinity
    return np.array(rows)


def exact_feasible(D, evec, N):
    worst = None
    for n in range(1, N + 1):
        base = pw(D, 0, n)
        for J in range(0, 2 * n - 1, 2):
            val = 1 + sum(e * pw(D, k, n).get(J, 0) / base[J] for k, e in enumerate(evec, start=1) if n >= k)
            if worst is None or val < worst[0]:
                worst = (val, n, J)
    return worst


G0 = [-1.0 / k**3 for k in range(1, 9)]
G3 = [float((mp.polygamma(2, k) + mp.polygamma(2, k + 1)) / (2 * mp.mpf(k) ** 3)) for k in range(1, 9)]
z3f = float(Z3)
FLOORS = {}
for D in (5, 6, 10):
    for K in (1, 2, 4):
        NLP, NCHK = 22, 36
        A = build_rows(D, K, NLP)
        # maximise g0 = 2 zeta(3) + sum e_k G0[k]  s.t.  1 + A e >= 0
        res = linprog(c=[-x for x in G0[:K]], A_ub=-A, b_ub=np.ones(len(A)), bounds=[(None, None)] * K, method="highs")
        ev = [Fraction(float(x) * (1 - 1e-7)).limit_denominator(10**12) for x in res.x]
        w = exact_feasible(D, ev, NCHK)
        g0e, g3e = wilson([mp.mpf(e.numerator) / e.denominator for e in ev])
        FLOORS[(D, K)] = g0e
        check_true(f"D={D}, K={K}: LP optimum feasible exactly for all n <= {NCHK}", w[0] >= 0, f"max g0 = {mp.nstr(g0e, 9)} (g3/g0 = {mp.nstr(g3e / g0e, 7)}, e = {[round(float(e), 6) for e in ev]}, tightest (n,J)=({w[1]},{w[2]}))")
for D in (5, 6, 10):
    check(f"D={D}: K=1 floor = 2 zeta(3) + 3/(2(D-2))", FLOORS[(D, 1)], 2 * Z3 + mp.mpf(3) / (2 * (D - 2)), tol=mp.mpf("1e-6"))
check("D=10: K=2 floor reproduces the verifier's vertex g0 = 2.62719", FLOORS[(10, 2)], mp.mpf("2.62719"), tol=mp.mpf("1e-5"))

# ratio g3/g0: maximise by bisection on r of max(g3 - r g0) = 0
for D in (10,):
    K, NLP, NCHK = 4, 22, 36
    A = build_rows(D, K, NLP)
    lo_r, hi_r = 1.20, 1.26
    best = None
    for _ in range(40):
        r = 0.5 * (lo_r + hi_r)
        res = linprog(c=[-(G3[k] - r * G0[k]) for k in range(K)], A_ub=-A, b_ub=np.ones(len(A)), bounds=[(None, None)] * K, method="highs")
        val = 2 * z3f**2 - r * 2 * z3f - res.fun
        if val > 0:
            lo_r, best = r, res.x
        else:
            hi_r = r
    ev = [Fraction(float(x) * (1 - 1e-7)).limit_denominator(10**12) for x in best]
    w = exact_feasible(D, ev, NCHK)
    g0e, g3e = wilson([mp.mpf(e.numerator) / e.denominator for e in ev])
    RMAX_SAT = g3e / g0e
    check_true(f"D={D}, K={K}: max g3/g0 over the satellite polytope, feasible exactly for n <= {NCHK}", w[0] >= 0, f"g3/g0 = {mp.nstr(RMAX_SAT, 8)} at g0 = {mp.nstr(g0e, 8)} (below parabola: {g3e < g0e**2 / 2}); e = {[round(float(e), 6) for e in ev]}")
    check_true("   satellite ratio is below solver-astra's rigorous ceiling 1.221512", RMAX_SAT < mp.mpf("1.221512"), f"=> SUSY-constrained max g0 in D=10 lies in [{mp.nstr(2 * RMAX_SAT, 7)}, 2.443024]")

# =====================================================================
# U6. Closed forms of the improved kernels (generating functions of the null constraints)
# =====================================================================
print("\n== U6: improved kernels as polynomial + universal 1/(1+y) terms ==")


def Ppoly(D, J, y):
    """P_J(1-2y) = sum_k v_k (y-1)^k for even J."""
    return sum(mp.mpf(v_coeff(D, J, k).numerator) / v_coeff(D, J, k).denominator * (y - 1) ** k for k in range(J + 1))


for D in (4, 5, 10):
    for J in (0, 2, 6, 12):
        v1 = mp.mpf(v_coeff(D, J, 1).numerator) / v_coeff(D, J, 1).denominator
        for (m2, p) in ((mp.mpf("1"), mp.mpf("0.8")), (mp.mpf("2.3"), mp.mpf("0.95")), (mp.mpf("7"), mp.mpf("0.4"))):
            z, t = 1 / m2, -p * p
            y = p * p * z
            PJ = P(D, J, 1 + 2 * t / m2)
            check(f"D={D} J={J} m2={m2} p={p}: P_J(1-2y) = sum_k v_k (y-1)^k", Ppoly(D, J, y), PJ, tol=mp.mpf(10) ** -18)
            # B_{-2}
            # B_0 improved, [DSR] (8.1)
            k0 = (2 * m2 + t) / (m2 * (m2 + t)) * PJ - 2 * t * t / (m2 * (m2**2 - t * t))
            Q = sum(-mp.mpf(v_coeff(D, J, k).numerator) / v_coeff(D, J, k).denominator * (y - 1) ** (k - 1) for k in range(1, J + 1))
            check("   B0imp kernel = z [P + Q_J + 2 - 1/(1+y)]", k0, z * (PJ + Q + 2 - 1 / (1 + y)), tol=mp.mpf(10) ** -18)
            # B_2 improved, [DSR] (8.2)
            zeta = t * t / m2**2
            k2 = (2 * m2 + t) / (m2 * (m2 + t)) ** 2 * PJ - 2 / m2**3 * ((1 - zeta) ** -2 - 1) + t / m2**4 * ((3 - 2 * v1) * zeta / (1 - zeta) + 2 * zeta / (1 - zeta) ** 2)
            S = sum(mp.mpf(v_coeff(D, J, k).numerator) / v_coeff(D, J, k).denominator * (y - 1) ** (k - 2) for k in range(2, J + 1))
            check("   B2imp kernel = z^3 [(2-y) S_J + 2 - v1 + (3-2v1) y - v1/(1+y)]", k2, z**3 * ((2 - y) * S + 2 - v1 + (3 - 2 * v1) * y - v1 / (1 + y)), tol=mp.mpf(10) ** -17)

# Taylor coefficients in y reproduce the forward null constraints
ok0, ok2 = True, True
for D in (4, 7, 10):
    for J in range(0, 21, 2):
        v = [v_coeff(D, J, k) for k in range(0, 30)]
        # P + Q + 2 - 1/(1+y) in powers of y, exact
        from math import comb
        cP = [sum(v[k] * comb(k, i) * (-1) ** (k - i) for k in range(i, J + 1)) for i in range(0, 9)]
        cQ = [sum(-v[k] * comb(k - 1, i) * (-1) ** (k - 1 - i) for k in range(max(1, i + 1), J + 1)) for i in range(0, 9)]
        cS = [sum(v[k] * comb(k - 2, i) * (-1) ** (k - 2 - i) for k in range(max(2, i + 2), J + 1)) for i in range(0, 9)]
        for nn in range(1, 9):
            kap = 2 * v[nn] + sum((-1) ** (nn - l) * v[l] for l in range(1, nn)) - 1   # kappa_n = 2v_n - v_{n-1} + ... - 1
            ok0 &= cP[nn] + cQ[nn] - (-1) ** nn == (-1) ** nn * kap
        # level-(n+2) tower-2 nulls: [y^n] of the B2imp bracket, n >= 2
        b2 = [(2 * cS[i] - (cS[i - 1] if i else 0)) + (2 - v[1] if i == 0 else 0) + ((3 - 2 * v[1]) if i == 1 else 0) - v[1] * (-1) ** i for i in range(0, 9)]
        ok2 &= b2[0] == 2 and b2[1] == 3 - 2 * v[1]
        ok2 &= b2[2] == 2 * v[2] - 3 * v[1]                    # X_4' of [DSR]
        ok2 &= b2[3] == -(2 * v[3] - 3 * v[2] + 2 * v[1])       # X_5'
        ok2 &= b2[4] == 2 * v[4] - 3 * v[3] + 4 * v[2] - 5 * v[1]   # X_6'
check_true("[y^n] of the B0imp bracket = (-1)^n kappa_n(J), n = 1..8  (X_1 ... X_8)", ok0)
check_true("[y^n] of the B2imp bracket: 2, 3-2v1, then X_4', -X_5', X_6'", ok2)

# smeared kernels: polynomial in z + universal Lambda_a(z) = int_0^q p^a/(1+p^2 z) dp (alternating series)
D, J, q, a = 5, 6, mp.mpf("0.9"), 2
v = [mp.mpf(v_coeff(D, J, k).numerator) / v_coeff(D, J, k).denominator for k in range(J + 1)]
for z in (mp.mpf(1), mp.mpf("0.37")):
    m2 = 1 / z
    direct = mp.quad(lambda p: p**a * ((2 * m2 - p * p) / (m2 * (m2 - p * p)) * P(D, J, 1 - 2 * p * p / m2) - 2 * p**4 / (m2 * (m2**2 - p**4))), mp.linspace(0, q, 5))
    # bracket = sum_i c_i y^i + 2 - 1/(1+y)
    from math import comb as _c
    cPQ = [sum(v[k] * _c(k, i) * (-1) ** (k - i) for k in range(i, J + 1)) + sum(-v[k] * _c(k - 1, i) * (-1) ** (k - 1 - i) for k in range(max(1, i + 1), J + 1)) for i in range(J + 1)]
    polypart = sum(cPQ[i] * z**i * q ** (a + 1 + 2 * i) / (a + 1 + 2 * i) for i in range(J + 1)) + 2 * q ** (a + 1) / (a + 1)
    lam = mp.quad(lambda p: p**a / (1 + p * p * z), mp.linspace(0, q, 5))
    check(f"Psi_0[p^{a}] = z [polynomial(z) + 2q^(a+1)/(a+1) - Lambda_a(z)]  (D={D}, J={J}, z={z})", direct, z * (polypart - lam), tol=mp.mpf(10) ** -18)
    # Psi_{-2}[p^a]: exact polynomial in z (times 1/z)
    d2 = mp.quad(lambda p: p**a * (2 * m2 - p * p) * P(D, J, 1 - 2 * p * p / m2), mp.linspace(0, q, 5))
    pol2 = sum((-1) ** j * v[j] * z**j * (2 * q ** (a + 1 + 2 * j) / (a + 1 + 2 * j) - z * q ** (a + 3 + 2 * j) / (a + 3 + 2 * j)) for j in range(J + 1))
    check(f"z Psi_-2[p^{a}] = sum_j (-1)^j v_j z^j [2q^(a+1+2j)/(a+1+2j) - z q^(a+3+2j)/(a+3+2j)]  (z={z})", z * d2, pol2, tol=mp.mpf(10) ** -18)
    # Psi_2[p^a]: z^3 [polynomial + (2-v1) q^(a+1)/(a+1) + (3-2v1) z q^(a+3)/(a+3) - v1 Lambda_a]
    t_of = lambda p: -p * p
    zeta_of = lambda p: p**4 / m2**2
    k2 = lambda p: (2 * m2 + t_of(p)) / (m2 * (m2 + t_of(p))) ** 2 * P(D, J, 1 + 2 * t_of(p) / m2) - 2 / m2**3 * ((1 - zeta_of(p)) ** -2 - 1) + t_of(p) / m2**4 * ((3 - 2 * v[1]) * zeta_of(p) / (1 - zeta_of(p)) + 2 * zeta_of(p) / (1 - zeta_of(p)) ** 2)
    d22 = mp.quad(lambda p: p**a * k2(p), mp.linspace(0, q, 5))
    cS = [sum(v[k] * _c(k - 2, i) * (-1) ** (k - 2 - i) for k in range(max(2, i + 2), J + 1)) for i in range(J + 1)]
    sJ = [2 * cS[i] - (cS[i - 1] if i else 0) for i in range(J)]
    pol22 = sum(sJ[i] * z**i * q ** (a + 1 + 2 * i) / (a + 1 + 2 * i) for i in range(J)) + (2 - v[1]) * q ** (a + 1) / (a + 1) + (3 - 2 * v[1]) * z * q ** (a + 3) / (a + 3) - v[1] * lam
    check(f"Psi_2[p^{a}] = z^3 [polynomial(z) + (2-v1)q^(a+1)/(a+1) + (3-2v1) z q^(a+3)/(a+3) - v1 Lambda_a(z)]  (z={z})", d22, z**3 * pol22, tol=mp.mpf(10) ** -18)
    R = 12
    ser = [q ** (a + 1 + 2 * r) * (-z) ** r / (a + 1 + 2 * r) for r in range(R + 2)]
    lo_b, hi_b = sorted([sum(ser[:R]), sum(ser[: R + 1])])
    check_true(f"   alternating-series enclosure of Lambda_{a}({z}) with {R}/{R + 1} terms", lo_b <= lam <= hi_b, f"(width {mp.nstr(hi_b - lo_b, 3)})")

# =====================================================================
# U7. Classification of rational deformations and rigidity theorems
#     V_{a,b} := prod_{x=s,t,u} Gamma(a-x)/Gamma(b+x),  a+1 <= b <= 2a   (f^(k) = -V_{k,k+1})
# =====================================================================
print("\n== U7: generalized satellites V_{a,b} and rigidity theorems ==")
import sympy as sp

S_, T_ = sp.symbols("s t")
U_ = -S_ - T_
SIG2, SIG3 = S_**2 + T_**2 + U_**2, S_ * T_ * U_


def V_ab(a, b, s, t):
    u = -s - t
    return mp.gamma(a - s) * mp.gamma(a - t) * mp.gamma(a - u) / (mp.gamma(b + s) * mp.gamma(b + t) * mp.gamma(b + u))


_RAB = {}


def residue_ab(a, b, n):
    """-Res_{s=n} V_{a,b} = (-1)^(n-a) (b-n-t)_m (b+t)_m / ((n-a)! (n+b-1)!),  m = n+a-b, as a polynomial in x."""
    if (a, b, n) in _RAB:
        return _RAB[(a, b, n)]
    if n < a:
        return [Fraction(0)]
    m = n + a - b
    poly = [Fraction((-1) ** (n - a), factorial(n - a) * factorial(n + b - 1))]
    h = Fraction(n, 2)
    for i in range(m):
        poly = pmul(poly, [b - n + i + h, -h])      # (b-n-t+i),  t = h(x-1)
        poly = pmul(poly, [b + i - h, h])           # (b+t+i)
    _RAB[(a, b, n)] = poly
    return poly


def pairs(K):
    return [(a, b) for b in range(2, K + 2) for a in range((b + 1) // 2, b)]


ok = True
for (a, b) in pairs(4):
    ok &= abs(V_ab(a, b, s0, t0) - V_ab(a, b, t0, s0)) < mp.mpf(10) ** -25 and abs(V_ab(a, b, s0, t0) - V_ab(a, b, s0, u0)) < mp.mpf(10) ** -25
    for n in (a, a + 1, a + 4):
        tt = mp.mpf("-0.43")
        num = -(mp.mpf("1e-12")) * V_ab(a, b, n + mp.mpf("1e-12"), tt)
        xx = 1 + 2 * tt / n
        ex = sum(mp.mpf(c.numerator) / c.denominator * xx**i for i, c in enumerate(residue_ab(a, b, n)))
        ok &= abs(num - ex) < mp.mpf(10) ** -9 * max(1, abs(ex))
    # Regge: |V_{a,b}| ~ s^(2t - 2(b-a))
    r1, r2 = abs(V_ab(a, b, mp.mpc(0, 400), mp.mpf("-0.3"))), abs(V_ab(a, b, mp.mpc(0, 800), mp.mpf("-0.3")))
    ok &= abs(mp.log(r2 / r1) / mp.log(2) - (2 * mp.mpf("-0.3") - 2 * (b - a))) < mp.mpf("0.01")
    # Wilson coefficients
    c = (mp.gamma(a) / mp.gamma(b)) ** 3
    e = mp.mpf("1e-5")
    sm, tm = 3 * e, -2 * e
    um = -sm - tm
    low = c * (1 + (mp.polygamma(1, a) - mp.polygamma(1, b)) / 2 * (sm**2 + tm**2 + um**2) - (mp.polygamma(2, a) + mp.polygamma(2, b)) / 2 * sm * tm * um)
    ok &= abs(V_ab(a, b, sm, tm) - low) < mp.mpf(10) ** -16
check_true("V_{a,b}, b <= 5 (6 functions): crossing, polynomial residues of degree 2(n-(b-a)), Regge exponent 2t-2(b-a), g0=(G(a)/G(b))^3, g2=g0(psi'(a)-psi'(b))/2, g3=-g0(psi''(a)+psi''(b))/2", ok)
check("f^(k) = -V_{k,k+1}", f_sat_k(3, s0, t0), -V_ab(3, 4, s0, t0))


def den_K(K):
    return sp.Mul(*[(j + S_) * (j + T_) * (j + U_) for j in range(1, K + 1)])


# Theorem B: N = Den_K + sigma3 N', N' of Regge degree <= K-1 vanishing at {n, j-n, -j}, 2 <= j <= K, 1 <= n <= j/2
for K in range(1, 9):
    mons = [(a, b) for a in range(K) for b in range(K - a)]
    pts = [(n, -j, j - n) for j in range(2, K + 1) for n in range(1, j // 2 + 1)]
    rank = sp.Matrix([[sp.Integer(x[0] ** 2 + x[1] ** 2 + x[2] ** 2) ** a * sp.Integer(x[0] * x[1] * x[2]) ** b for (a, b) in mons] for x in pts]).rank() if pts else 0
    check_true(f"K={K}: dimension of the zero-defect-<=K deformation space = floor((K+1)^2/4) = {(K + 1) ** 2 // 4} = number of V_(a,b) with b <= K+1", len(mons) - rank == (K + 1) ** 2 // 4 == len(pairs(K)), f"({len(mons)} monomials, {len(pts)} independent conditions)")
for K in (3, 4, 5):
    D_K = den_K(K)
    mons = [(a, b) for a in range(K) for b in range(K - a)]
    rows, ok = [], True
    for (a, b) in pairs(K):
        # V_{a,b}/f_VS = - prod_x (-x)_a/(1+x)_{b-1}
        ratio = -sp.Mul(*[sp.rf(-x, a) / sp.rf(1 + x, b - 1) for x in (S_, T_, U_)])
        Np = sp.cancel(sp.expand_func(ratio) * D_K / SIG3)
        num, dd = sp.fraction(sp.together(Np))
        ok &= dd.free_symbols == set()
        Np = sp.expand(Np)
        ok &= sp.Poly(Np, S_).degree() <= 2 * (K - 1)
        ok &= all(sp.expand(Np.subs({S_: n, T_: -j})) == 0 for j in range(2, K + 1) for n in range(1, j))
        # coordinates on generic points for an independence test
        rows.append([Np.subs({S_: sp.Rational(3 + 2 * i, 7), T_: sp.Rational(-5 - 3 * i, 11)}) for i in range(len(mons) + 2)])
    ok &= sp.Matrix(rows).rank() == len(pairs(K))
    check_true(f"K={K}: the {len(pairs(K))} functions V_(a,b) satisfy every condition and are linearly independent => they span the space", ok)

# zeros are restored level by level: V_{a,b} vanishes at x=-j iff j >= b
ok = True
for (a, b) in pairs(4):
    for jz in range(1, 7):
        val = abs(V_ab(a, b, mp.mpf(-jz) + mp.mpf("1e-25"), mp.mpf("-0.37")))
        ok &= (val < mp.mpf("1e-15")) == (jz >= b)
check_true("V_{a,b}(x=-j) = 0 iff j >= b (zero defect of V_{a,b} is b-1)", ok)

# the single hidden zero t=-1: enough for pure satellites, NOT enough in the full class
ok = True
for k in range(1, 7):
    x = 1 + 2 * Fraction(-1) / k
    ok &= sum(c * x**i for i, c in enumerate(residue_poly(k, k))) != 0
check_true("pure satellites: Res_{s=k} f^(k)(t=-1) != 0 for k=1..6 (triangular) => f(s,-1)=0 forces all e_k = 0", ok)
# ---- hidden-zero ladder: kernel of restriction to t=-1..-m in the class of zero defect <= K ----
PRIME = 2**61 - 1


def restr_mod(a, b, jz, sq):
    """V_{a,b}(s, t=-jz) mod PRIME = Gamma(a+jz)/Gamma(b-jz) / ((a-s)_m (a-jz+s)_m),  m = b+jz-a  (zero if jz >= b)."""
    if jz >= b:
        return 0
    den = 1
    for i in range(b + jz - a):
        den = den * ((a + i - sq) % PRIME) % PRIME * ((a - jz + i + sq) % PRIME) % PRIME
    return factorial(a + jz - 1) % PRIME * pow(factorial(b - jz - 1) % PRIME, PRIME - 2, PRIME) % PRIME * pow(den, PRIME - 2, PRIME) % PRIME


def rank_mod(M):
    M = [r[:] for r in M]
    rk = 0
    for c in range(len(M[0])):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % PRIME), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], PRIME - 2, PRIME)
        M[rk] = [x * inv % PRIME for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % PRIME:
                fct = M[r][c]
                M[r] = [(x - fct * y) % PRIME for x, y in zip(M[r], M[rk])]
        rk += 1
        if rk == len(M):
            break
    return rk


chk = abs(V_ab(3, 5, mp.mpf("0.37"), mp.mpf(-2)) - mp.mpf(factorial(4)) / factorial(2) / mp.fprod([(3 + i - mp.mpf("0.37")) * (1 + i + mp.mpf("0.37")) for i in range(4)]))
check_true("V_{a,b}(s,-j) = Gamma(a+j)/Gamma(b-j) / ((a-s)_m (a-j+s)_m), m=b+j-a  (rational in s; (3,5), j=2)", chk < mp.mpf(10) ** -25)
DIMK = lambda K: (K + 1) ** 2 // 4 if K > 0 else 0
ok, table = True, []
for K in range(1, 13):
    prs = pairs(K)
    pts_s = [1000003 + 7919 * i for i in range(len(prs) + 3)]
    row = []
    for m in range(1, K + 1):
        M = [[restr_mod(a, b, jz, sq) for jz in range(1, m + 1) for sq in pts_s] for (a, b) in prs]
        ker = len(prs) - rank_mod(M)
        row.append(ker)
        ok &= ker == DIMK(K - 2 * m)
        # the explicit survivors W = V_{a,b} prod_x (1+x)_m with a+m+1 <= b <= min(2a, K+1)
        ok &= len([(a, b) for (a, b) in prs if b >= a + m + 1]) == DIMK(K - 2 * m)
        if ker == 0:
            break
    table.append((K, row))
check_true("hidden-zero ladder: in the class of zero defect <= K (K <= 12), vanishing on t=-1..-m leaves dimension floor((K-2m+1)^2/4) = number of survivors V_{a,b} prod (1+x)_m", ok, " ".join(f"K={K}:{row}" for K, row in table[:8]))


def W_m(a, b, m, s, t):
    u = -s - t
    return V_ab(a, b, s, t) * mp.rf(1 + s, m) * mp.rf(1 + t, m) * mp.rf(1 + u, m)


# the first survivor of the single hidden zero t=-1:  W = V_{2,4} (1+s)(1+t)(1+u)
combo = lambda s, t: V_ab(2, 4, s, t) - V_ab(2, 3, s, t) / 20 + V_ab(3, 4, s, t) / 30
lam1, lam2 = W_m(2, 4, 1, s0, t0) / combo(s0, t0), W_m(2, 4, 1, mp.mpf("0.41"), mp.mpf("-1.7")) / combo(mp.mpf("0.41"), mp.mpf("-1.7"))
check_true("W := (1+s)(1+t)(1+u) V_{2,4} = lambda (V_{2,4} - V_{2,3}/20 + V_{3,4}/30)  (member of the K=3 class)", abs(lam1 - lam2) < mp.mpf(10) ** -20 * abs(lam1), f"(lambda = {mp.nstr(lam1, 12)})")
check_true("   W(s,-1) = 0 identically; Regge exponent of W is 2t-2", abs(W_m(2, 4, 1, mp.mpf("0.37"), mp.mpf(-1))) < mp.mpf(10) ** -25 and abs(mp.log(abs(W_m(2, 4, 1, mp.mpc(0, 800), mp.mpf("-0.3"))) / abs(W_m(2, 4, 1, mp.mpc(0, 400), mp.mpf("-0.3")))) / mp.log(2) - (2 * mp.mpf("-0.3") - 2)) < mp.mpf("0.01"))


def W_residue(n):
    """-Res_{s=n} W as a polynomial in x."""
    h = Fraction(n, 2)
    # (1+s)(1+t)(1+u) at s = n.  The factor (1+n) was missing in the first version of this block
    # (caught by verifier-neon-2, results/audit_phase3_5pt.md); the windows below are the corrected ones.
    return [(1 + n) * c for c in pmul(pmul(residue_ab(2, 4, n), [1 - h, h]), [1 - h, -h])]


for n in (2, 3, 6):  # the closed form against the function itself
    tt = mp.mpf("-0.37")
    num = -mp.mpf("1e-14") * W_m(2, 4, 1, n + mp.mpf("1e-14"), tt)
    xx = 1 + 2 * tt / n
    check(f"-Res_(s={n}) W from the function = W_residue({n})", num, sum(mp.mpf(c.numerator) / c.denominator * xx**i for i, c in enumerate(W_residue(n))), tol=mp.mpf("1e-9"))


for D in (5, 10):
    lo, hi, big, lead, arg = None, None, [], True, {}
    for n in range(1, 37):
        base = pw(D, 0, n)
        pr = project(D, W_residue(n)) if n >= 2 else {}
        mx = Fraction(0)
        for J in range(0, 2 * n - 1, 2):
            r = pr.get(J, Fraction(0)) / base[J]
            mx = max(mx, abs(r))
            if r > 0 and (lo is None or -1 / r > lo):
                lo, arg["lo"] = -1 / r, (n, J)
            if r < 0 and (hi is None or -1 / r < hi):
                hi, arg["hi"] = -1 / r, (n, J)
        if n >= 2:
            lead &= pr.get(2 * n - 2, Fraction(0)) / base[2 * n - 2] == -Fraction(n * (n - 1), (n + 2) * (n + 3))
        big.append(mx)
    late = max(big[12:])
    check_true(f"D={D}: f_VS + c W is unitary (exact, n <= 36) on a two-sided window in c although it keeps the hidden zero t=-1", lo < 0 < hi, f"c in [{lo} = {float(lo):.6f} at (n,J)={arg['lo']}, {hi} = {float(hi):.6f} at (n,J)={arg['hi']}], g0 = 2 zeta(3) + c/216")
    check_true(f"   D={D}: leading trajectory ratio is -n(n-1)/((n+2)(n+3)) -> -1, so c <= 1 in every D", lead)
    check_true(f"   D={D}: for 13 <= n <= 36 every |ratio| is below 1/max(|c_min|, c_max): the window is set by the low levels", late * max(-lo, hi) < 1, f"(max |ratio| = {float(late):.4f}, 1/max(|c_min|,c_max) = {float(1 / max(-lo, hi)):.4f})")
    WWIN = (lo, hi)
# ... and it is killed by pointwise positivity: R_n changes sign at t=-3 (B=4)
cW = Fraction(1, 50)
ok = True
for n in (9, 14, 23):
    val = lambda tq: sum(c * (1 + 2 * Fraction(tq) / n) ** i for i, c in enumerate(residue_poly(0, n))) + cW * sum(c * (1 + 2 * Fraction(tq) / n) ** i for i, c in enumerate(W_residue(n)))
    ok &= val(Fraction(-3) - Fraction(1, 1000)) * val(Fraction(-3) + Fraction(1, 1000)) < 0
check_true("   f_VS + W/50: level-n residue changes sign across t=-3 (n = 9, 14, 23)", ok)

# single-term KLT squares: (sin pi t / pi) A(s,t) A(t,u) with A = G(a-s)G(a-t)/G(c-s-t) is symmetric only for c=1-a, giving V_{a,1-a}
ok = True
for a in (0, 1, 2):
    A = lambda x, y: mp.gamma(a - x) * mp.gamma(a - y) / mp.gamma(1 - a - x - y)
    lhs = mp.sin(mp.pi * t0) / mp.pi * A(s0, t0) * A(t0, u0)
    ok &= abs(lhs + (-1) ** a * V_ab(a, 1 - a, s0, t0)) < mp.mpf(10) ** -20 * abs(lhs)
check_true("KLT: (sin(pi t)/pi) A_a(s,t) A_a(t,u) = -(-1)^a V_{a,1-a}; only a=0 (VS) has b >= a+1", ok)
check("   a=0 gives f_VS", mp.sin(mp.pi * t0) / mp.pi * (mp.gamma(-s0) * mp.gamma(-t0) / mp.gamma(1 - s0 - t0)) * (mp.gamma(-t0) * mp.gamma(-u0) / mp.gamma(1 - t0 - u0)), f_vs(s0, t0))

# Theorem D: with B = max b, the level-n residue changes sign at t = -(B-1)
ok = True
for (a, b) in pairs(5):
    for n in (2 * b - 1, 2 * b, 2 * b + 5):
        h = Fraction(n, 2)

        def val_der(poly, tq):
            x0 = 1 + Fraction(tq) / h
            v = sum(c * x0**i for i, c in enumerate(poly))
            d = sum(i * c * x0 ** (i - 1) for i, c in enumerate(poly) if i) / h   # d/dt
            return v, d

        v, d = val_der(residue_ab(a, b, n), -(b - 1))
        pred = Fraction((-1) ** a * factorial(a + b - 2) * factorial(n - 2 * b + 1) * factorial(n + a - b), factorial(n - a) * factorial(n + b - 1))
        ok &= v == 0 and d == pred
        # double zeros at t=-j for b <= j <= n-b, also for VS
        for jz in range(b, n - b + 1):
            v2, d2 = val_der(residue_ab(a, b, n), -jz)
            ok &= v2 == 0 and d2 == 0
        v0, d0 = val_der(residue_poly(0, n), -(b - 1))
        ok &= v0 == 0 and d0 == 0
check_true("level-n residue of V_{a,b}: simple zero at t=-(b-1) with slope (-1)^a (a+b-2)!(n-2b+1)!(n+a-b)!/((n-a)!(n+b-1)!); double zeros at t=-b..-(n-b); VS double", ok)
def total_val_slope(cdict, n, tq):
    """exact value and t-derivative at t=tq of the level-n residue of f_VS + sum c V_{a,b}."""
    h = Fraction(n, 2)
    x0 = 1 + Fraction(tq) / h
    tot_v, tot_d = Fraction(0), Fraction(0)
    for poly, cc in [(residue_poly(0, n), Fraction(1))] + [(residue_ab(a, b, n), Fraction(c)) for (a, b), c in cdict.items()]:
        tot_v += cc * sum(c * x0**i for i, c in enumerate(poly))
        tot_d += cc * sum(i * c * x0 ** (i - 1) for i, c in enumerate(poly) if i) / h
    return tot_v, tot_d


cs = {(2, 3): Fraction(1, 9), (2, 4): Fraction(-3, 2), (3, 4): Fraction(2, 5), (3, 5): Fraction(7, 3)}
ok = True
for n in range(9, 41):
    v, d = total_val_slope(cs, n, -4)
    ok &= v == 0 and d != 0
check_true("4-term sum with B=5 (one top term): R_n has an exact simple zero (sign change) at t=-4 for every n = 9..40", ok)
# two top terms: p(n) = 24 c_{2,4} - 120 c_{3,4} (n-2)(n-1) vanishes at n=9 iff c_{2,4} = 280 c_{3,4}
cs2 = {(2, 3): Fraction(1, 7), (2, 4): Fraction(280, 1000), (3, 4): Fraction(1, 1000)}
exc = []
for n in range(7, 41):
    v, d = total_val_slope(cs2, n, -3)
    assert v == 0
    if d == 0:
        exc.append(n)
check_true("B=4 with c_{2,4} = 280 c_{3,4}: the slope at t=-3 vanishes at exactly one level (n=9), within the bound B-2 = 2", exc == [9], f"(exceptional levels {exc})")

# Theorem A ingredient: |f_VS| is bounded above and below by |s|^(2t-2) on circles avoiding poles and zeros
tt = mp.mpf("-0.3")
ratios = []
for N in (20, 60):
    R = N + mp.mpf("0.65")          # poles at integers, zeros at k - t = k + 0.3 and at negative integers
    for th in mp.linspace(0, mp.pi, 25):
        sv_ = R * mp.expj(th)
        ratios.append(abs(f_vs(sv_, tt)) * R ** (2 - 2 * tt))
check_true("|f_VS(s,t)| |s|^(2-2t) stays in a fixed band on circles |s| = N + 0.65 (t = -0.3; N = 20, 60)", min(ratios) > mp.mpf("0.2") and max(ratios) < mp.mpf(20), f"(band [{mp.nstr(min(ratios), 4)}, {mp.nstr(max(ratios), 4)}])")
check("f_VS(s, t=-1) = 0", f_vs(mp.mpf("0.37"), mp.mpf(-1) + mp.mpf("1e-28")), 0, tol=mp.mpf(10) ** -20)

# =====================================================================
# U8. Floors with the complete rational class (generalized satellites)
# =====================================================================
print("\n== U8: LP floors over the complete zero-defect-<=K class ==")


def gen_rows(D, prs, N):
    rows = []
    for n in range(1, N + 1):
        base = pw(D, 0, n)
        projs = [project(D, residue_ab(a, b, n)) if n >= a else {} for (a, b) in prs]
        for J in range(0, 2 * n - 1, 2):
            rows.append([float(pr.get(J, 0) / base[J]) for pr in projs])
    rows.append([float(-((-1) ** a)) if b == a + 1 else 0.0 for (a, b) in prs])   # leading trajectory, n -> infinity
    return np.array(rows)


def gen_exact(D, prs, cvec, N):
    worst = None
    for n in range(1, N + 1):
        base = pw(D, 0, n)
        projs = [project(D, residue_ab(a, b, n)) if n >= a else {} for (a, b) in prs]
        for J in range(0, 2 * n - 1, 2):
            val = 1 + sum(c * pr.get(J, 0) / base[J] for c, pr in zip(cvec, projs))
            if worst is None or val < worst[0]:
                worst = (val, n, J)
    return worst


for D in (5, 6, 10):
    for K in (4, 5):
        prs = pairs(K)
        g0s = [float((mp.gamma(a) / mp.gamma(b)) ** 3) for (a, b) in prs]
        g3s = [float(-(mp.gamma(a) / mp.gamma(b)) ** 3 * (mp.polygamma(2, a) + mp.polygamma(2, b)) / 2) for (a, b) in prs]
        A = gen_rows(D, prs, 22)
        res = linprog(c=[-x for x in g0s], A_ub=-A, b_ub=np.ones(len(A)), bounds=[(None, None)] * len(prs), method="highs")
        cv = [Fraction(float(x) * (1 - 1e-7)).limit_denominator(10**12) for x in res.x]
        w = gen_exact(D, prs, cv, 36)
        g0e = 2 * Z3 + sum(mp.mpf(c.numerator) / c.denominator * g for c, g in zip(cv, g0s))
        g3e = 2 * Z3**2 + sum(mp.mpf(c.numerator) / c.denominator * g for c, g in zip(cv, g3s))
        check_true(f"D={D}, zero defect <= {K} ({len(prs)} directions): LP optimum feasible exactly for n <= 36", w[0] >= 0, f"max g0 = {mp.nstr(g0e, 9)}, g3/g0 = {mp.nstr(g3e / g0e, 7)}, below parabola: {g3e < g0e**2 / 2}, tightest (n,J)=({w[1]},{w[2]})")
        check_true("   not below the pure-satellite floor", g0e >= FLOORS[(D, 4)] - mp.mpf("1e-5") if K >= 4 else True)
        if K == 5:
            # beyond level 36: the worst partial-wave ratio sits at low level and the margin widens with n
            mins = []
            for n in (36, 48, 64, 96):
                base = pw(D, 0, n)
                projs = [project(D, residue_ab(a, b, n)) for (a, b) in prs]
                mins.append(min(1 + sum(c * pr.get(J, 0) / base[J] for c, pr in zip(cv, projs)) for J in range(0, 2 * n - 1, 2)))
            check_true(f"   D={D}: exact minimum over J of rho/rho^VS at n = 36, 48, 64, 96 is > 0.6 and increasing", mins[0] > Fraction(3, 5) and all(mins[i] < mins[i + 1] for i in range(3)), f"({[round(float(m), 4) for m in mins]})")
            # necessary condition for all n: R_n(t)/R_n^VS(t) = 1 + sum c [V_{a,b}/f_VS](n,t) >= 0 for t > 0  (here it is >= 1)
            worst = mp.inf
            for n in list(range(1, 80)) + [100, 300, 1000, 10**4, 10**6, 10**9]:
                for e in mp.linspace(mp.mpf('-3.013'), mp.mpf('7.011'), 121):   # non-integer t: the ratio formula is 0/0 at a few integer points
                    tq = mp.mpf(10) ** e
                    Gq = 1 + sum(mp.mpf(c.numerator) / c.denominator * (-(mp.rf(-n, a) * mp.rf(-tq, a) * mp.rf(n + tq, a)) / (mp.rf(1 + n, b - 1) * mp.rf(1 + tq, b - 1) * mp.rf(1 - n - tq, b - 1))) for c, (a, b) in zip(cv, prs) if n >= a)
                    worst = min(worst, Gq)
            check_true(f"   D={D}: residue ratio R_n(t)/R_n^VS(t) >= 1 for t > 0 at every level sampled up to n = 10^9", worst >= 1, f"(min {mp.nstr(worst, 8)})")

# ratio g3/g0 over the complete class, against solver-astra's exact degree-8 forward-null duals
# (results/phase2_lean_certs_astra.json, "short_strict_upper"; quoted, not re-derived here)
ASTRA_R8 = {4: Fraction(254477, 200000), 5: Fraction(50067, 40000), 6: Fraction(310013, 250000), 10: Fraction(30537, 25000)}
for D in (4, 5, 6, 10):
    prs = pairs(5)
    g0s = [float((mp.gamma(a) / mp.gamma(b)) ** 3) for (a, b) in prs]
    g3s = [float(-(mp.gamma(a) / mp.gamma(b)) ** 3 * (mp.polygamma(2, a) + mp.polygamma(2, b)) / 2) for (a, b) in prs]
    A = gen_rows(D, prs, 22)
    lo_r, hi_r, best = 1.20, 1.30, None
    for _ in range(40):
        r = 0.5 * (lo_r + hi_r)
        res = linprog(c=[-(g3 - r * g0) for g0, g3 in zip(g0s, g3s)], A_ub=-A, b_ub=np.ones(len(A)), bounds=[(None, None)] * len(prs), method="highs")
        if res.status == 0 and 2 * z3f**2 - r * 2 * z3f - res.fun > 0:
            lo_r, best = r, res.x
        else:
            hi_r = r
    cv = [Fraction(float(x) * (1 - 1e-7)).limit_denominator(10**12) for x in best]
    w = gen_exact(D, prs, cv, 36)
    g0e = 2 * Z3 + sum(mp.mpf(c.numerator) / c.denominator * g for c, g in zip(cv, g0s))
    g3e = 2 * Z3**2 + sum(mp.mpf(c.numerator) / c.denominator * g for c, g in zip(cv, g3s))
    up = mp.mpf(ASTRA_R8[D].numerator) / ASTRA_R8[D].denominator
    check_true(f"D={D}: max g3/g0 over the class of defect <= 5, feasible exactly for n <= 36, below the parabola and below the exact dual {float(up):.6f}", w[0] >= 0 and g3e < g0e**2 / 2 and g3e / g0e < up, f"g3/g0 = {mp.nstr(g3e / g0e, 8)} at g0 = {mp.nstr(g0e, 7)}  => SUSY window for g0: [{mp.nstr(2 * g3e / g0e, 7)}, {mp.nstr(2 * up, 7)}]")

print("\n" + "=" * 70)
if FAILS:
    print(f"{len(FAILS)} FAILED:")
    for f in FAILS:
        print("   ", f)
    sys.exit(1)
print("ALL CHECKS PASSED")
