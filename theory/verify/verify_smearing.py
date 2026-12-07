"""Numerical verification of theory/smearing_4d.md (and the smeared gravity functionals
of theory/analytic_functionals.md Sec. 5).  Run from theory/verify/:

    ../../python/.venv/bin/python verify_smearing.py
"""
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

from vs_common import gegenbauer_poly, vs_partial_waves

mp.mp.dps = 30
FAILS = []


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


def P(D, J, x):
    """P_J^{(D)}(x) via 2F1 (valid for all D >= 4, including D = 4)."""
    return mp.hyp2f1(-J, J + D - 3, mp.mpf(D - 2) / 2, (1 - x) / 2)


# =====================================================================
# S1. Polynomial basis integrals
#   I_n(m,J;q) = int_0^q p^n P_J(1 - 2p^2/m^2) dp
#             = q^{n+1} sum_j [(-J)_j (J+D-3)_j / (((D-2)/2)_j j!)] (q^2/m^2)^j / (n+1+2j)
# =====================================================================
print("== S1: basis integrals I_n^{(D)}(m,J;q) ==")


def I_closed(D, n, J, m2, q):
    tot = mp.mpf(0)
    for j in range(J + 1):
        c = mp.rf(-J, j) * mp.rf(J + D - 3, j) / (mp.rf(mp.mpf(D - 2) / 2, j) * mp.factorial(j))
        tot += c * (q * q / m2) ** j / (n + 1 + 2 * j)
    return q ** (n + 1) * tot


for D in (4, 5, 10):
    for (n, J, m2, q) in [(1, 0, 1, 1), (2, 2, 1, 1), (3, 4, mp.mpf("1.7"), mp.mpf("0.9")), (5, 8, 3, 1), (2, 12, mp.mpf("1.2"), mp.mpf("0.8"))]:
        m2, q = mp.mpf(m2), mp.mpf(q)
        num = mp.quad(lambda p: p**n * P(D, J, 1 - 2 * p * p / m2), mp.linspace(0, q, 9))
        check(f"D={D} n={n} J={J} m2={m2} q={q}: closed form == quadrature", I_closed(D, n, J, m2, q), num, tol=mp.mpf(10) ** -22)
        hyp = q ** (n + 1) / (n + 1) * mp.hyp3f2(-J, J + D - 3, mp.mpf(n + 1) / 2, mp.mpf(D - 2) / 2, mp.mpf(n + 3) / 2, q * q / m2)
        # (mpmath's 3F2 loses digits at unit argument; the exact statement is the finite sum above)
        check(f"   ... == q^(n+1)/(n+1) 3F2(-J,J+D-3,(n+1)/2;(D-2)/2,(n+3)/2;q^2/m^2)", I_closed(D, n, J, m2, q), hyp, tol=mp.mpf(10) ** -15)

# exact rational: the solver's D=4 counterexample  psi = p^3 (1-p)^4, m^2 = 1, J = 4
pp = sp.Symbol("p")
val = sp.integrate(pp**3 * (1 - pp) ** 4 * (2 - pp**2) * sp.legendre(4, 1 - 2 * pp**2), (pp, 0, 1))
check_true("D=4: int_0^1 p^3(1-p)^4 (2-p^2) P_4(1-2p^2) dp = -2047/3063060 (exact)", val == sp.Rational(-2047, 3063060), f"[{val}]")

# =====================================================================
# S2. Impact-parameter (flat transverse space) limit
#   P_J^{(D)}(1 - 2p^2/m^2) -> Gamma(D/2-1) (bp/2)^{(4-D)/2} J_{(D-4)/2}(bp),   b = 2J/m,  m -> inf
# =====================================================================
print("\n== S2: impact-parameter limit ==")


def bessel_kernel(D, x):
    nu = mp.mpf(D - 4) / 2
    if x == 0:
        return mp.mpf(1)
    return mp.gamma(nu + 1) * (x / 2) ** (-nu) * mp.besselj(nu, x)


for D in (4, 5, 6, 10):
    for (b, p) in [(3, mp.mpf("0.7")), (11, mp.mpf("0.45"))]:
        errs = []
        for J in (200, 400, 800):
            m = 2 * mp.mpf(J) / b
            errs.append(abs(P(D, J, 1 - 2 * p * p / m**2) - bessel_kernel(D, b * p)))
        # leading correction is O(1/J): halves when J doubles
        ratio = errs[0] / errs[1], errs[1] / errs[2]
        check_true(f"D={D} b={b} p={p}: |P_J - Bessel| = {mp.nstr(errs[2], 3)} at J=800, ratios {mp.nstr(ratio[0], 4)}, {mp.nstr(ratio[1], 4)} (-> 2)",
                   errs[2] < mp.mpf("5e-3") and abs(ratio[1] - 2) < mp.mpf("0.1"))
        # with the shifted variable b = (2J + D - 3)/m the correction is O(1/J^2)
        errs2 = []
        for J in (200, 400, 800):
            m = (2 * mp.mpf(J) + D - 3) / b
            errs2.append(abs(P(D, J, 1 - 2 * p * p / m**2) - bessel_kernel(D, b * p)))
        check_true(f"   shifted b=(2J+D-3)/m: error {mp.nstr(errs2[2], 3)}, ratio {mp.nstr(errs2[1] / errs2[2], 4)} (-> 4)", abs(errs2[1] / errs2[2] - 4) < mp.mpf("0.3"))

# =====================================================================
# S3. Small-p power law -> large-b tail (the sign table)
#   int_0^inf dp p^a e^{-p^2} K_D(bp) = (1/2) Gamma((a+1)/2) 1F1((a+1)/2; (D-2)/2; -b^2/4)
#   ~ T_D(a) b^{-a-1},  T_D(a) = 2^a Gamma((D-2)/2) Gamma((a+1)/2) / Gamma((D-3-a)/2)
# =====================================================================
print("\n== S3: large-b tail of a p^a wavepacket ==")


def tail_coeff(D, a):
    return 2**a * mp.gamma(mp.mpf(D - 2) / 2) * mp.gamma(mp.mpf(a + 1) / 2) * mp.rgamma(mp.mpf(D - 3 - a) / 2)


for D in (4, 5, 6, 10):
    for a in (mp.mpf("0.5"), mp.mpf("1.5"), 2, mp.mpf("2.5"), 4, mp.mpf("4.5")):
        b = mp.mpf(60)
        exact = mp.quad(lambda p: p**a * mp.exp(-p * p) * bessel_kernel(D, b * p), mp.linspace(0, 8, 400))
        closed = mp.gamma(mp.mpf(a + 1) / 2) / 2 * mp.hyp1f1(mp.mpf(a + 1) / 2, mp.mpf(D - 2) / 2, -b * b / 4)
        check(f"D={D} a={a}: Gaussian-wavepacket transform == 1F1 closed form", exact, closed, tol=mp.mpf(10) ** -18)
        lead = tail_coeff(D, a) * b ** (-a - 1)
        if lead != 0:
            rel = abs(closed / lead - 1)
            check_true(f"   tail T_D(a) b^(-a-1): rel. deviation {mp.nstr(rel, 3)} at b=60, sign(T) = {'+' if lead > 0 else '-'}", rel < mp.mpf("0.02"))
        else:
            check_true(f"   T_D(a) = 0 (a = D-3+2k): transform is exponentially small: {mp.nstr(closed, 3)}", abs(closed) < mp.mpf(10) ** -20)

# sign table claims
check_true("T_D(a) > 0 for -1 < a < D-3 (D=5,6,10)", all(tail_coeff(D, a) > 0 for D in (5, 6, 10) for a in mp.linspace(mp.mpf("-0.9"), D - 3 - mp.mpf("0.01"), 23)))
check_true("T_4(a) < 0 for 1 < a < 3  (D=4: finite pole action => negative tail)", all(tail_coeff(4, a) < 0 for a in mp.linspace(mp.mpf("1.01"), mp.mpf("2.99"), 23)))
check_true("T_4(a) > 0 for -1 < a < 1", all(tail_coeff(4, a) > 0 for a in mp.linspace(mp.mpf("-0.9"), mp.mpf("0.99"), 23)))
check_true("T_4(2) = -1", abs(tail_coeff(4, 2) + 1) < mp.mpf(10) ** -25)

# =====================================================================
# S4. D=4 obstruction: zero-mode identity  int_0^inf b db  hat{psi}(b) e^{-eps b^2} -> h(0)
# =====================================================================
print("\n== S4: D=4 obstruction (Gaussian-regulated inversion at the origin) ==")
for (name, h, h0) in [("h = (1-p)^3 (psi = p(1-p)^3)", lambda p: (1 - p) ** 3, 1), ("h = p(1-p)^4 (psi = p^2(1-p)^4)", lambda p: p * (1 - p) ** 4, 0)]:
    # int_0^inf b db J_0(bp) e^{-eps b^2} = e^{-p^2/(4 eps)}/(2 eps): approximate identity in 2d
    for eps in (mp.mpf("1e-3"), mp.mpf("1e-5")):
        val = mp.quad(lambda p: p * h(p) * mp.exp(-p * p / (4 * eps)) / (2 * eps), [0, 10 * mp.sqrt(eps), 1])
        check_true(f"{name}: eps={eps}: regulated integral = {mp.nstr(val, 8)} -> h(0) = {h0}", abs(val - h0) < 20 * mp.sqrt(eps))


# General D: K_D(x) = Gamma((D-2)/2) (x/2)^{(4-D)/2} J_{(D-4)/2}(x), and
#   int_0^inf b^{D-3} e^{-eps b^2} K_D(bp) db = (1/2) Gamma((D-2)/2) eps^{-(D-2)/2} e^{-p^2/(4 eps)}
#   => h(0) = [2^{D-4} Gamma((D-2)/2)^2]^{-1} int_0^inf b^{D-3} hat{psi}_D(b) db,  h = psi/p^{D-3}
def K_bessel(D, x):
    nu = mp.mpf(D - 4) / 2
    return mp.gamma(nu + 1) * (x / 2) ** (-nu) * mp.besselj(nu, x)


for D in (4, 5, 6, 10):
    g = mp.gamma(mp.mpf(D - 2) / 2)
    for (eps, p) in ((mp.mpf("0.5"), mp.mpf("1.3")), (mp.mpf("0.2"), mp.mpf("0.7"))):
        lhs = mp.quad(lambda b: b ** (D - 3) * mp.exp(-eps * b * b) * K_bessel(D, b * p), mp.linspace(0, 40, 41))
        rhs = g / 2 * eps ** (-mp.mpf(D - 2) / 2) * mp.exp(-p * p / (4 * eps))
        check(f"D={D}: Gaussian-regulated Hankel kernel (eps={eps}, p={p})", lhs, rhs, tol=mp.mpf(10) ** -18)
    for eps in (mp.mpf("1e-4"), mp.mpf("1e-6")):
        # h = (1 - p/a)^4, a = 9/10 (the D>=5 weight psi = p^{D-3} h; for D=5 this is p^2 (1-p/a)^4)
        a = mp.mpf(9) / 10
        val = mp.quad(lambda p: p ** (D - 3) * (1 - p / a) ** 4 * g / 2 * eps ** (-mp.mpf(D - 2) / 2) * mp.exp(-p * p / (4 * eps)), [0, 10 * mp.sqrt(eps), a]) / (2 ** (D - 4) * g * g)
        check_true(f"D={D}: eps={eps}: zero-mode constant, regulated integral = {mp.nstr(val, 8)} -> h(0) = 1", abs(val - 1) < 40 * mp.sqrt(eps))

# =====================================================================
# S5. Screened pole integrals (IR regulator R1)
# =====================================================================
print("\n== S5: screened-pole actions int_0^1 p^n/(p^2+mu^2) dp ==")
for mu in (mp.mpf("0.5"), mp.mpf("0.01")):
    A = {1: mp.log(1 + 1 / mu**2) / 2, 2: 1 - mu * mp.atan(1 / mu)}
    for n in range(3, 8):
        A[n] = mp.mpf(1) / (n - 1) - mu**2 * A[n - 2]
    for n in range(1, 8):
        num = mp.quad(lambda p: p**n / (p * p + mu * mu), [0, mu, 1])
        check(f"mu={mu} n={n}: closed form/recursion == quadrature", A[n], num, tol=mp.mpf(10) ** -20)
    # solver's weight p(1-p)^3: exact value and the log bound
    val = A[1] - 3 * A[2] + 3 * A[3] - A[4]
    check_true(f"mu={mu}: int p(1-p)^3/(p^2+mu^2) = {mp.nstr(val, 12)} <= log(1/mu) = {mp.nstr(mp.log(1 / mu), 12)}", val <= mp.log(1 / mu))
mu = mp.mpf("1e-6")
val = mp.log(1 + 1 / mu**2) / 2 - 3 * (1 - mu * mp.atan(1 / mu)) + 3 * (mp.mpf(1) / 2 - mu**2 * mp.log(1 + 1 / mu**2) / 2) - (mp.mpf(1) / 3 - mu**2 * (1 - mu * mp.atan(1 / mu)))
check("small-mu asymptotics: int p(1-p)^3/(p^2+mu^2) = log(1/mu) - 11/6 + O(mu)", val, mp.log(1 / mu) - mp.mpf(11) / 6, tol=mp.mpf(10) ** -5)

# =====================================================================
# S6. Smeared gravity functional (B_-2 with w, improved B_0 with w(1-p^2)):
#     K(m^2,J) = int_0^a dp w(p) { (2m^2-p^2) P_J(x) [1 - (1-p^2)/(m^2(m^2-p^2))] + (1-p^2) 2p^4/(m^2(m^4-p^4)) }
#     low side:  int w/p^2  -  g0 int w(1-p^2)
# =====================================================================
print("\n== S6: smeared gravity functionals: pointwise identity, low side, positivity ==")
mp.mp.dps = 20


def K_grav(D, w, a, m2, J):
    def integrand(p):
        x = 1 - 2 * p * p / m2
        return w(p) * ((2 * m2 - p * p) * P(D, J, x) * (1 - (1 - p * p) / (m2 * (m2 - p * p))) + (1 - p * p) * 2 * p**4 / (m2 * (m2 * m2 - p**4)))

    return mp.quad(integrand, mp.linspace(0, a, max(5, J // 3 + 3)))


a = mp.mpf(9) / 10
w5 = lambda p: p * p * (1 - p / a) ** 4
check("D>=5 weight w = p^2(1-p/a)^4: int_0^a w/p^2 = a/5", mp.quad(lambda p: (1 - p / a) ** 4, [0, a]), a / 5, tol=mp.mpf(10) ** -15)
check("   int_0^a w (1-p^2) = a^3 (6-a^2)/630", mp.quad(lambda p: w5(p) * (1 - p * p), [0, a]), a**3 * (6 - a * a) / 630, tol=mp.mpf(10) ** -15)
check("   bound g0 <= 126/(a^2(6-a^2)) = 140000/4671 at a = 9/10", 126 / (a * a * (6 - a * a)), mp.mpf(140000) / 4671, tol=mp.mpf(10) ** -15)

# algebraic identity behind the S^3 form
pS, zS, aS = sp.symbols("p z a", positive=True)
y = pS**2 * zS
lhs = (2 / zS - pS**2) * (1 - (1 - pS**2) * zS**2 / (1 - pS**2 * zS))
rhs = (1 - zS) * (2 - y) * (1 + zS - y) / (zS * (1 - y))
check_true("(2m^2-p^2)[1-(1-p^2)/(m^2(m^2-p^2))] = (1-z)(2-y)(1+z-y)/(z(1-y)),  z=1/m^2, y=p^2 z", sp.simplify(lhs - rhs) == 0)

# positivity on a grid, D = 5, 6, 10
for D in (5, 6, 10):
    worst = None
    for m2 in (1, mp.mpf("1.05"), mp.mpf("1.5"), 3, 10, 100):
        for J in list(range(0, 41, 2)) + [60, 80]:
            k = K_grav(D, w5, a, mp.mpf(m2), J)
            if worst is None or k < worst[0]:
                worst = (k, m2, J)
    check_true(f"D={D}: K_grav(m^2,J) >= 0 on grid (m^2 in [1,100], J <= 80)", worst[0] >= 0, f"min = {mp.nstr(worst[0], 5)} at m^2={worst[1]}, J={worst[2]}")

# the same weight fails in D=4 (as it must: obstruction theorem)
neg = [(m2, J, K_grav(4, w5, a, mp.mpf(m2), J)) for m2 in (1, 3, 100) for J in range(0, 41, 2)]
neg = [t for t in neg if t[2] < 0]
check_true("D=4: the D>=5 weight is NOT positive (obstruction)", len(neg) > 0, f"e.g. m^2={neg[0][0]}, J={neg[0][1]}: {mp.nstr(neg[0][2], 5)}" if neg else "")

# exact level-by-level partial-wave resummation on VS:  sum_J c_{n,J} K(n,J) == int w * [level-n integrand]
for D in (5, 10):
    for n in (1, 2, 4):
        cw = vs_partial_waves(D, n)
        lhs = sum(mp.mpf(sp.N(c, 30)) * K_grav(D, w5, a, mp.mpf(n), J) for J, c in cw.items() if c != 0)

        def lvl(p):
            R = (mp.rf(1 - p * p, n - 1) / mp.factorial(n)) ** 2
            return w5(p) * ((2 * n - p * p) * R * (1 - (1 - p * p) / (n * (n - p * p))) + (1 - p * p) * 2 * p**4 / (n * (n * n - p**4)) / n**2)

        check(f"D={D} level n={n}: sum_J c_(n,J) K_grav(n,J) == smeared level-n VS contribution", lhs, mp.quad(lvl, mp.linspace(0, a, 7)), tol=mp.mpf(10) ** -14)


# VS: partial sums of the positive series increase towards C_G - c_0 g0 (monotone convergence)
def lvl_total(n):
    def lvl(p):
        R = (mp.gamma(n - p * p) / (mp.gamma(1 - p * p) * mp.gamma(n + 1))) ** 2
        return w5(p) * ((2 * n - p * p) * R * (1 - (1 - p * p) / (n * (n - p * p))) + (1 - p * p) * 2 * p**4 / (n * (n * n - p**4)) / n**2)

    return mp.quad(lvl, mp.linspace(0, a, 7))


target = a / 5 - a**3 * (6 - a * a) / 630 * 2 * mp.zeta(3)
part, prev, mono = mp.mpf(0), mp.mpf(0), True
for n in range(1, 401):
    tn = lvl_total(n)
    mono &= tn > 0
    part += tn
# predicted remainder: int_0^a w(p) [1/p^2 - sum_{n<=N}(2n-p^2)R_n] - (improved-B0 tail, O(N^-2))
def rem(p, N=400):
    # tail of the graviton sum rule via Euler-Maclaurin-free closed form: Gauss sum minus partial sum
    t = -p * p
    tail = -1 / t - mp.fsum((2 * n + t) * (mp.gamma(n + t) / (mp.gamma(1 + t) * mp.gamma(n + 1))) ** 2 for n in range(1, N + 1))
    return w5(p) * tail


remainder = mp.quad(rem, mp.linspace(0, a, 7))
check_true(f"VS: every level contributes > 0; partial sum (n<=400) = {mp.nstr(part, 8)} < C_G - c0*g0 = {mp.nstr(target, 8)}", mono and part < target)
check("VS: partial sum + graviton-sum-rule tail == C_G - c_0 g0^VS (up to the O(N^-2) improved-B_0 tail)", part + remainder, target, tol=mp.mpf("2e-5"))

# ---- D = 4 screened functional: w_G = p(1-p)^3, w_0 = w_G (1-p^2), a = 1
w4 = lambda p: p * (1 - p) ** 3
check("D=4 weight w = p(1-p)^3: int_0^1 w(1-p^2) = 3/70", mp.quad(lambda p: w4(p) * (1 - p * p), [0, 1]), mp.mpf(3) / 70, tol=mp.mpf(10) ** -15)
worst = None
for m2 in (1, mp.mpf("1.05"), mp.mpf("1.5"), 3, 10, 100):
    for J in list(range(0, 41, 2)) + [60, 80]:
        k = K_grav(4, w4, mp.mpf(1), mp.mpf(m2), J)
        if worst is None or k < worst[0]:
            worst = (k, m2, J)
check_true("D=4: K_scr(m^2,J) >= 0 on grid for w = p(1-p)^3", worst[0] >= 0, f"min = {mp.nstr(worst[0], 5)} at m^2={worst[1]}, J={worst[2]}")

# =====================================================================
# S7. Gegenbauer connection coefficients P^{(D)} -> P^{(5)} are non-negative (dimension restriction)
# =====================================================================
print("\n== S7: P_J^{(D)} = sum_L kappa_{J,L} P_L^{(D')} with kappa >= 0 for D > D' ==")
xs = sp.Symbol("x")
ok = True
for (D, Dp) in [(6, 5), (10, 5), (10, 6), (5, 4), (10, 4)]:
    for J in range(0, 13, 2):
        rem_poly = gegenbauer_poly(D, J)
        tot = 0
        for L in range(J, -1, -1):
            pl = gegenbauer_poly(Dp, L)
            c = rem_poly.coeff_monomial(xs**L) / pl.coeff_monomial(xs**L)
            ok &= c >= 0
            ok &= (c == 0) or ((J - L) % 2 == 0)
            tot += c
            rem_poly = rem_poly - c * pl
        ok &= rem_poly.is_zero and tot == 1
check_true("connection coefficients non-negative, parity-preserving, sum to 1 (pairs (6,5),(10,5),(10,6),(5,4),(10,4); J<=12)", ok)

# =====================================================================
# S8. Exact telescoping form of the VS graviton sum rule (truncated spectrum = IR regulator)
#   sum_{n=1}^N (2n+t) [(t+1)_{n-1}/n!]^2 = -(1/t) (1 - [(t+1)_N/N!]^2)
# =====================================================================
print("\n== S8: truncated VS graviton sum rule (exact rationals) ==")
ok = True
for t in (Fraction(-1, 2), Fraction(-1, 3), Fraction(-7, 10), Fraction(-1, 100), Fraction(-5, 2), Fraction(3, 7)):
    part = Fraction(0)
    poch = Fraction(1)  # (t+1)_{n-1}
    fact = Fraction(1)  # n!
    for n in range(1, 41):
        fact *= n
        part += (2 * n + t) * (poch / fact) ** 2
        poch_N = poch * (t + n)  # (t+1)_n
        ok &= part == -(1 - (poch_N / fact) ** 2) / t
        poch = poch_N
check_true("sum_{n<=N}(2n+t)R_n(t) = -(1/t)(1-[(t+1)_N/N!]^2) for N<=40, t in {-1/2,-1/3,-7/10,-1/100,-5/2,3/7}", ok)
mp.mp.dps = 25
t = mp.mpf("-0.3")
N = 10**6
check("[(t+1)_N/N!]^2 ~ N^(2t)/Gamma(1+t)^2 (N=1e6, t=-0.3)", (mp.gamma(N + 1 + t) / (mp.gamma(1 + t) * mp.gamma(N + 1))) ** 2 * N ** (-2 * t) * mp.gamma(1 + t) ** 2, 1, tol=mp.mpf("1e-5"))
check("forward value of the truncated pole: lim_{p->0} (1-[(1-p^2)_N/N!]^2)/p^2 = 2 H_N (N=50)",
      (1 - (mp.rf(1 - mp.mpf("1e-12"), 50) / mp.factorial(50)) ** 2) / mp.mpf("1e-12"), 2 * mp.harmonic(50), tol=mp.mpf("1e-9"))

print("\n" + ("ALL CHECKS PASSED" if not FAILS else f"{len(FAILS)} FAILURES: {FAILS}"))
sys.exit(1 if FAILS else 0)
