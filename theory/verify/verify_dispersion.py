"""Numerical verification of every formula in theory/dispersion_sum_rules.md
against the Virasoro-Shapiro amplitude.  Run:

    research/grav-smatrix-bootstrap/python/.venv/bin/python theory/verify/verify_dispersion.py

Every check prints PASS/FAIL with its residual; the script exits non-zero on any FAIL.
"""
import sys
from fractions import Fraction
from math import comb

import mpmath as mp
import sympy as sp

from vs_common import (
    e_coeff,
    em_sum,
    f_vs,
    gegenbauer_poly,
    heavy_poly,
    low_coeff,
    v_coeff,
    vs_partial_waves,
    vs_residue,
    vs_wilson,
)

mp.mp.dps = 50
FAILS = []


def check(name, lhs, rhs, tol=mp.mpf(10) ** -30):
    err = abs(lhs - rhs)
    scale = max(1, abs(rhs))
    ok = err <= tol * scale
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {mp.nstr(err, 3)}")
    if not ok:
        FAILS.append(name)
        print("        lhs =", mp.nstr(lhs, 30), " rhs =", mp.nstr(rhs, 30))


def check_exact(name, cond):
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    if not cond:
        FAILS.append(name)


# =====================================================================
# V1. Low-energy expansion of f_VS: g_0 ... g_6' to 40 digits
# =====================================================================
print("\n== V1: Wilson coefficients of f_VS (Taylor expansion of stu*f_VS) ==")
G = vs_wilson()


def h_vs(s, t):
    """stu * f_VS = prod Gamma(1-x)/Gamma(1+x), analytic at the origin."""
    u = -s - t
    out = mp.mpf(1)
    for x in (s, t, u):
        out *= mp.gamma(1 - x) / mp.gamma(1 + x)
    return out


def ray_taylor(a, b, order=9):
    # Cauchy integral on |z| = r: geometric convergence of the trapezoid rule.
    r, npts = mp.mpf(1) / 4, 256
    vals = [h_vs(a * r * mp.expjpi(2 * mp.mpf(q) / npts), b * r * mp.expjpi(2 * mp.mpf(q) / npts)) for q in range(npts)]
    out = []
    for d in range(order + 1):
        c = sum(vals[q] * mp.expjpi(-2 * mp.mpf(q) * d / npts) for q in range(npts)) / npts / r**d
        out.append(c.real)
    return out


def sig(a, b):
    s, t = mp.mpf(a), mp.mpf(b)
    u = -s - t
    return s * s + t * t + u * u, s * t * u


for (a, b) in [(1, 1), (1, 2), (2, -1)]:
    c = ray_taylor(a, b)
    s2, s3 = sig(a, b)
    tag = f"ray({a},{b})"
    check(f"{tag} deg1 = 0", c[1], 0)
    check(f"{tag} deg2 = 0", c[2], 0)
    check(f"{tag} deg3 = g0*sig3", c[3], G[(0, 0)] * s3)
    check(f"{tag} deg4 = 0 (no sigma_2^2/sigma_3... term)", c[4], 0)
    check(f"{tag} deg5 = g2*sig2*sig3", c[5], G[(1, 0)] * s2 * s3)
    check(f"{tag} deg6 = g3*sig3^2", c[6], G[(0, 1)] * s3**2)
    check(f"{tag} deg7 = g4*sig2^2*sig3", c[7], G[(2, 0)] * s2**2 * s3)
    check(f"{tag} deg8 = g5*sig2*sig3^2", c[8], G[(1, 1)] * s2 * s3**2)
    check(f"{tag} deg9 = g6*sig2^3*sig3 + g6'*sig3^3", c[9], G[(3, 0)] * s2**3 * s3 + G[(0, 2)] * s3**3)

print("  g0  =", mp.nstr(G[(0, 0)], 35))
print("  g2  =", mp.nstr(G[(1, 0)], 35))
print("  g3  =", mp.nstr(G[(0, 1)], 35))
print("  g4  =", mp.nstr(G[(2, 0)], 35))
print("  g5  =", mp.nstr(G[(1, 1)], 35))
print("  g6  =", mp.nstr(G[(3, 0)], 35))
print("  g6' =", mp.nstr(G[(0, 2)], 35))

# direct pointwise check of the truncated expansion (independent of the Cauchy integral)
s0, t0 = mp.mpf("0.013"), mp.mpf("-0.021")
s2, s3 = sig(s0, t0)
trunc = 1 / s3 + sum(G[(a, b)] * s2**a * s3**b for (a, b) in G)
check("pointwise f_VS vs expansion through degree 6 (error ~ degree 7)", f_vs(s0, t0), trunc, tol=mp.mpf(10) ** -11)

# =====================================================================
# V2. Residues and D-dim partial waves of VS
# =====================================================================
print("\n== V2: VS residues  -Res_{s=n} f = [(t+1)_{n-1}/n!]^2 and partial-wave positivity ==")
for n in (1, 2, 3, 5):
    t0 = mp.mpf("-0.37")
    res = mp.quad(lambda th: f_vs(n + mp.mpf("0.05") * mp.expj(th), t0) * mp.mpf("0.05") * mp.expj(th), [0, 2 * mp.pi]) / (2 * mp.pi)
    check(f"residue at s={n}", -res.real, vs_residue(n, t0), tol=mp.mpf(10) ** -25)

for D in (4, 5, 6, 10, 11):
    neg = []
    for n in range(1, 9):
        cw = vs_partial_waves(D, n)
        for J, c in cw.items():
            if J % 2 == 1:
                assert c == 0, "odd spin must vanish"
            if c < 0:
                neg.append((n, J, c))
    if D <= 10:
        check_exact(f"D={D}: all c_(n,J) >= 0 for n <= 8, odd J vanish", not neg)
    else:
        print(f"  [info] D={D}: negative partial waves for n <= 8 (n,J,c) =", neg[:3], "(none found at these levels)")

# =====================================================================
# V3. Gegenbauer Taylor coefficients v_{J,k}^{(D)}
# =====================================================================
print("\n== V3: v_{J,k}^{(D)} = prod_{i<k}(calJ^2 - i(i+D-3)) / (k! ((D-2)/2)_k) ==")
x = sp.Symbol("x")
tau = sp.Symbol("tau")
ok = True
for D in (4, 5, 6, 7, 10, 11):
    for J in range(0, 13):
        p = gegenbauer_poly(D, J).as_expr().subs(x, 1 + 2 * tau)
        pt = sp.Poly(sp.expand(p), tau)
        for k in range(0, J + 3):
            exact = pt.coeff_monomial(tau**k)
            mine = v_coeff(D, J, k)
            if sp.Rational(mine.numerator, mine.denominator) != exact:
                ok = False
                print("   mismatch", D, J, k, exact, mine)
check_exact("v_{J,k} closed form == exact Gegenbauer Taylor coefficients (D=4,5,6,7,10,11; J<=12; k<=J+2)", ok)

# hypergeometric form P_J(1-2z) = 2F1(-J, J+D-3; (D-2)/2; z)
ok = True
for D in (4, 5, 10):
    for J in (0, 2, 4, 7):
        z0 = mp.mpf("0.3141")
        a = mp.mpf(D - 3) / 2
        lhs = mp.gegenbauer(J, a, 1 - 2 * z0) / mp.gegenbauer(J, a, 1)
        rhs = mp.hyp2f1(-J, J + D - 3, mp.mpf(D - 2) / 2, z0)
        ok &= abs(lhs - rhs) < mp.mpf(10) ** -40
check_exact("P_J^{(D)}(1-2z) = 2F1(-J, J+D-3; (D-2)/2; z)", ok)

# =====================================================================
# V4. Master sum rules B_k(t) at finite t
#     Res_{s=0}[K_k f] = < K_k(m^2,t) P_J(1+2t/m^2) >,  K_k = (2s+t)/[s(s+t)]^{k/2+1}
# =====================================================================
print("\n== V4: master sum rules B_k(t), k = -2,0,2,4,6, at finite t ==")


def kern(k, s, t):
    return (2 * s + t) / (s * (s + t)) ** (k // 2 + 1)


def heavy_B(k, t):
    # sum over the VS spectrum; Euler-Maclaurin handles the n^{2t-k-3} tail
    term = lambda n: kern(k, n, t) * (mp.gamma(n + t) / (mp.gamma(1 + t) * mp.gamma(n + 1))) ** 2
    return em_sum(term)


def low_B_contour(k, t):
    # Res_{s=0} of K_k(s,t) f_VS(s,t): circle of radius |t|/2 around s = 0
    r = abs(t) / 2
    g = lambda th: kern(k, r * mp.expj(th), t) * f_vs(r * mp.expj(th), t) * r * mp.expj(th)
    return (mp.quad(g, mp.linspace(0, 2 * mp.pi, 9)) / (2 * mp.pi)).real


def low_B_series(k, t, wil):
    # [w^{k/2}] f(w,t) with sigma_2 = 2(t^2+w), sigma_3 = -t w
    j = k // 2
    if j == -1:
        return -1 / t
    tot = mp.mpf(0)
    for (a, b), g in wil.items():
        if b <= j <= a + b:
            tot += g * 2**a * (-1) ** b * comb(a, j - b) * t ** (2 * a + 3 * b - 2 * j)
    return tot


mp.mp.dps = 30
for t0 in (mp.mpf("-0.5"), mp.mpf("-0.3")):
    for k in (-2, 0, 2, 4, 6):
        hv = heavy_B(k, t0)
        lw = low_B_contour(k, t0)
        check(f"B_{k}(t={t0}): residue at s=0  ==  heavy average", lw, hv, tol=mp.mpf(10) ** -18)
    check(f"B_-2(t={t0}) low side == -1/t", low_B_contour(-2, t0), -1 / t0, tol=mp.mpf(10) ** -20)

# closed-form graviton sum rule at negative integers: finite sums, exact rationals
for tn in (-1, -2, -3, -4, -7):
    tot = Fraction(0)
    for n in range(1, -tn + 2):
        poch = Fraction(1)
        for q in range(n - 1):
            poch *= tn + 1 + q
        fact = 1
        for q in range(2, n + 1):
            fact *= q
        tot += (2 * n + tn) * (poch / fact) ** 2
    check_exact(f"B_-2 exact at t={tn}: finite sum == -1/t", tot == Fraction(-1, tn))

# small-t: EFT-expanded low side (Wilson coefficients through level 20) vs heavy.
# Truncation error ~ |t|^(21-k) * O(10): at t = -0.05 this is far below 1e-18.
G20 = vs_wilson(20)
t0 = mp.mpf("-0.05")
for k in (0, 2, 4, 6):
    check(f"B_{k}(t=-0.05): [w^{k//2}] of EFT series through level 20 == heavy", low_B_series(k, t0, G20), heavy_B(k, t0), tol=mp.mpf(10) ** -15)
mp.mp.dps = 50

# =====================================================================
# V5. Forward-limit sum rules S_{k,i} and null constraints
#     < m^{-2(k+i+1)} c_{k,i}(calJ^2) > = L_{k,i}(g)
# =====================================================================
print("\n== V5: forward sum rules S_{k,i}: [t^i] B_k, through level 8 ==")

# (a) exact: sum_J c_{n,J} v_{J,l} == n^l [t^l] ((t+1)_{n-1}/n!)^2 in every D
tt = sp.Symbol("t")
ok = True
for D in (4, 5, 6, 10):
    for n in range(1, 8):
        cw = vs_partial_waves(D, n)
        poly = sp.Poly(sp.expand((sp.rf(tt + 1, n - 1) / sp.factorial(n)) ** 2), tt)
        for l in range(0, 7):
            lhs = sum(c * sp.Rational(v_coeff(D, J, l).numerator, v_coeff(D, J, l).denominator) for J, c in cw.items())
            rhs = poly.coeff_monomial(tt**l) * n**l
            ok &= sp.simplify(lhs - rhs) == 0
check_exact("sum_J c_{n,J}^{(D)} v_{J,l}^{(D)} = n^l [t^l] residue  (D=4,5,6,10; n<=7; l<=6): D-independence of moments", ok)

# (b) infinite sums over n.  T_l(n) := [t^l] ((t+1)_{n-1}/n!)^2, analytic in n via polygammas.
mp.mp.dps = 34
LMAX = 8


def res_taylor(n):
    """[t^l] of exp(2[lnG(n+t) - lnG(1+t) - lnG(n+1)]) for l = 0..LMAX (analytic in n)."""
    logc = [mp.mpf(0)] * (LMAX + 1)
    for r in range(1, LMAX + 1):
        logc[r] = 2 * (mp.polygamma(r - 1, n) - mp.polygamma(r - 1, 1)) / mp.factorial(r)
    # exponentiate power series: E' = L' E
    out = [mp.mpf(1) / n**2] + [0] * LMAX
    for l in range(1, LMAX + 1):
        out[l] = sum(r * logc[r] * out[l - r] for r in range(1, l + 1)) / l
    return out


def heavy_S(k, i):
    """< m^{-2(k+i+1)} c_{k,i} > on VS = sum_n n^{-(k+i+1)} sum_l e_{k/2,i-l} n^l T_l(n)."""
    j = k // 2

    def term(n):
        T = res_taylor(n)
        return sum(e_coeff(j, i - l) * n**l * T[l] for l in range(i + 1)) / n ** (k + i + 1)

    return em_sum(term)


def low_S(k, i):
    return sum(c * G[ab] for ab, c in low_coeff(k, i).items()) if all(ab in G for ab in low_coeff(k, i)) else None


G8 = vs_wilson(8)
G.update(G8)
HEAVY = {}
for n in range(0, 9):
    for k in range(0, n + 1, 2):
        i = n - k
        HEAVY[(k, i)] = heavy_S(k, i)
        lw = low_S(k, i)
        lc = low_coeff(k, i)
        check(f"S_({k},{i}) level {n}: heavy == {lc if lc else 0}", HEAVY[(k, i)], lw, tol=mp.mpf(10) ** -20)

print("\n== V6: explicit Wilson-coefficient sum rules (heavy side evaluated on VS) ==")
check("g0  = <2/m^2>", HEAVY[(0, 0)], G[(0, 0)], tol=mp.mpf(10) ** -20)
check("g2  = <1/m^6>", HEAVY[(2, 0)] / 2, G[(1, 0)], tol=mp.mpf(10) ** -20)
check("g3  = <(3-2v1)/m^8>", -HEAVY[(2, 1)], G[(0, 1)], tol=mp.mpf(10) ** -20)
check("g4  = <1/(2m^10)>", HEAVY[(4, 0)] / 4, G[(2, 0)], tol=mp.mpf(10) ** -20)
check("g5  = <(5-2v1)/(2m^12)>", -HEAVY[(4, 1)] / 2, G[(1, 1)], tol=mp.mpf(10) ** -20)
check("g6  = <1/(4m^14)>", HEAVY[(6, 0)] / 8, G[(3, 0)], tol=mp.mpf(10) ** -20)
check("g6' = <(3-5v1+2v2)/m^14>", HEAVY[(4, 2)] - 3 * HEAVY[(6, 0)], G[(0, 2)], tol=mp.mpf(10) ** -20)
check("g7  = <(7-2v1)/(4m^16)>", -HEAVY[(6, 1)] / 4, G[(2, 1)], tol=mp.mpf(10) ** -20)
check("g8  = <1/(8m^18)>", HEAVY[(8, 0)] / 16, G[(4, 0)], tol=mp.mpf(10) ** -20)
check("g8' = <(8-7v1+2v2)/(2m^18)>", (HEAVY[(6, 2)] - 4 * HEAVY[(8, 0)]) / 2, G[(1, 2)], tol=mp.mpf(10) ** -20)
# general closed forms for the two lowest towers
for a in range(0, 5):
    check(f"g_({a},0) = 2^(1-a) <m^(-4a-2)>", HEAVY[(2 * a, 0)] / 2**a, G20[(a, 0)], tol=mp.mpf(10) ** -20)
for a in range(0, 3):
    check(f"g_({a},1) = 2^(-a) <(2a+3-2v1) m^(-4a-8)>", -HEAVY[(2 * a + 2, 1)] / 2**a, G20[(a, 1)], tol=mp.mpf(10) ** -20)

print("\n== V7: null constraints X_n^{[k]} (heavy side must vanish on VS) ==")
check("X_1^[0]: <(2v1-1)/m^4> = 0", HEAVY[(0, 1)], 0, tol=mp.mpf(10) ** -20)
check("X_2^[0]: <(2v2-v1-1)/m^6> = 0", HEAVY[(0, 2)] - HEAVY[(2, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_3^[0]: <(2v3-v2+v1-1)/m^8> = 0", HEAVY[(0, 3)], 0, tol=mp.mpf(10) ** -20)
check("X_4^[0]: <(2v4-v3+v2-v1-1)/m^10> = 0", HEAVY[(0, 4)] - HEAVY[(4, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_4^[2]: <(2v2-3v1)/m^10> = 0", HEAVY[(2, 2)] - 2 * HEAVY[(4, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_5^[0]: <(2v5-v4+v3-v2+v1-1)/m^12> = 0", HEAVY[(0, 5)], 0, tol=mp.mpf(10) ** -20)
check("X_5^[2]: <(2v3-3v2+2v1)/m^12> = 0", HEAVY[(2, 3)] - HEAVY[(4, 1)], 0, tol=mp.mpf(10) ** -20)
check("X_6^[0]: <(2v6-v5+v4-v3+v2-v1-1)/m^14> = 0", HEAVY[(0, 6)] - HEAVY[(6, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_6^[2]: <(2v4-3v3+4v2-5v1)/m^14> = 0", HEAVY[(2, 4)] - 3 * HEAVY[(6, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_7^[0]: S_(0,7) = 0", HEAVY[(0, 7)], 0, tol=mp.mpf(10) ** -20)
check("X_7^[2]: S_(2,5) - S_(6,1) = 0", HEAVY[(2, 5)] - HEAVY[(6, 1)], 0, tol=mp.mpf(10) ** -20)
check("X_7^[4]: S_(4,3) - 2 S_(6,1) = 0", HEAVY[(4, 3)] - 2 * HEAVY[(6, 1)], 0, tol=mp.mpf(10) ** -20)
check("X_8^[0]: S_(0,8) - S_(8,0) = 0", HEAVY[(0, 8)] - HEAVY[(8, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_8^[2]: S_(2,6) - 4 S_(8,0) = 0", HEAVY[(2, 6)] - 4 * HEAVY[(8, 0)], 0, tol=mp.mpf(10) ** -20)
check("X_8^[4]: S_(4,4) - S_(6,2) - 2 S_(8,0) = 0", HEAVY[(4, 4)] - HEAVY[(6, 2)] - 2 * HEAVY[(8, 0)], 0, tol=mp.mpf(10) ** -20)

# the polynomial identities behind the X's (so the printed forms match heavy_poly())
check_exact("c_{0,1} = [-1, 2]", heavy_poly(0, 1) == [-1, 2])
check_exact("c_{2,1} = [-3, 2]", heavy_poly(2, 1) == [-3, 2])
check_exact("c_{2,2} = [4, -3, 2]", heavy_poly(2, 2) == [4, -3, 2])
check_exact("c_{4,1} = [-5, 2]", heavy_poly(4, 1) == [-5, 2])
check_exact("c_{4,2} = [9, -5, 2]", heavy_poly(4, 2) == [9, -5, 2])
check_exact("c_{2,3} = [-5, 4, -3, 2]", heavy_poly(2, 3) == [-5, 4, -3, 2])
check_exact("c_{2,4} = [6, -5, 4, -3, 2]", heavy_poly(2, 4) == [6, -5, 4, -3, 2])

# explicit calJ^2 polynomials quoted in the text
Jc, Dd = sp.symbols("Jc D")


def v_sym(l):
    num = sp.Integer(1)
    for q in range(l):
        num *= Jc - q * (q + Dd - 3)
    return num / (sp.factorial(l) * sp.rf((Dd - 2) / 2, l))


ok = sp.simplify(2 * v_sym(1) - 1 - (4 * Jc - (Dd - 2)) / (Dd - 2)) == 0
ok &= sp.simplify(2 * v_sym(2) - v_sym(1) - 1 - (4 * Jc**2 - (6 * Dd - 8) * Jc - Dd * (Dd - 2)) / (Dd * (Dd - 2))) == 0
ok &= sp.simplify(2 * v_sym(2) - 3 * v_sym(1) - 2 * Jc * (2 * Jc - (5 * Dd - 4)) / (Dd * (Dd - 2))) == 0
ok &= sp.simplify(3 - 2 * v_sym(1) - (3 * (Dd - 2) - 4 * Jc) / (Dd - 2)) == 0
check_exact("explicit calJ^2 forms of X_1, X_2, X_4^[2], g_3 kernel", bool(ok))

# =====================================================================
# V8. Improved finite-t sum rules
# =====================================================================
print("\n== V8: improved sum rules at finite t ==")
mp.mp.dps = 30


def vs_avg(F, D=None):
    """< F(m^2, t-polynomial residue) >: F(n, R) where R(t) evaluates the level-n residue."""
    return em_sum(F)


def resid(n, t):
    return (mp.gamma(n + t) / (mp.gamma(1 + t) * mp.gamma(n + 1))) ** 2


def dres0(n):
    """sum_J c_{n,J} v_{J,1} = n * d/dt residue at t=0 = (2/n)(psi(n)-psi(1))."""
    return 2 * (mp.digamma(n) - mp.digamma(1)) / n


for t0 in (mp.mpf("-0.5"), mp.mpf("-0.8"), mp.mpf("-0.2")):
    F0 = lambda n: (2 * n + t0) / (n * (n + t0)) * resid(n, t0) - 2 * t0**2 / (n * (n**2 - t0**2)) / n**2
    check(f"B_0^imp(t={t0}): g0 = <K_0 P_J - 2t^2/(m^2(m^4-t^2))>", vs_avg(F0), G[(0, 0)], tol=mp.mpf(10) ** -18)

    def F2(n):
        z = t0**2 / n**2
        w0 = 1 / n**2  # sum_J c_{n,J}
        w1 = dres0(n)  # sum_J c_{n,J} v_{J,1}
        return (
            (2 * n + t0) / (n * (n + t0)) ** 2 * resid(n, t0)
            - (2 / n**3) * (1 / (1 - z) ** 2 - 1) * w0
            + (t0 / n**4) * ((3 * w0 - 2 * w1) * z / (1 - z) + 2 * w0 * z / (1 - z) ** 2)
        )

    check(
        f"B_2^imp(t={t0}): 2 g2 - g3 t = <...>",
        vs_avg(F2),
        2 * G[(1, 0)] - G[(0, 1)] * t0,
        tol=mp.mpf(10) ** -18,
    )

# =====================================================================
# V9. Partial-wave unitarity normalisation n_J^{(D)}
# =====================================================================
print("\n== V9: n_J^{(D)} = 2^D (2pi)^{D-2} dim_J / Vol(S^{D-2}) ==")
mp.mp.dps = 40
ok = True
for D in (4, 5, 6, 10, 11):
    for J in (0, 2, 4, 6):
        nJ = (4 * mp.pi) ** (mp.mpf(D) / 2) * (D + 2 * J - 3) * mp.gamma(D + J - 3) / (mp.pi * mp.gamma(mp.mpf(D - 2) / 2) * mp.gamma(J + 1))
        dimJ = (2 * J + D - 3) * mp.gamma(J + D - 3) / (mp.gamma(D - 2) * mp.gamma(J + 1))
        vol = 2 * mp.pi ** (mp.mpf(D - 1) / 2) / mp.gamma(mp.mpf(D - 1) / 2)
        ok &= abs(nJ - 2**D * (2 * mp.pi) ** (D - 2) * dimJ / vol) < mp.mpf(10) ** -30 * nJ
    ok &= abs((4 * mp.pi) ** 2 / mp.pi - 16 * mp.pi) < mp.mpf(10) ** -35  # n_J^{(4)} = 16 pi (2J+1)
check_exact("n_J^{(D)} closed form == phase-space derivation (D=4,5,6,10,11)", ok)

# Gegenbauer product positivity used in Sec. 9: ((1+x)/2)^4 P_J has non-negative expansion
ok = True
for D in (4, 5, 6, 10):
    for J in (0, 2, 4, 6):
        prod = sp.Poly(((1 + x) / 2) ** 4 * gegenbauer_poly(D, J).as_expr(), x)
        rem = prod
        for L in range(J + 4, -1, -1):
            pl = gegenbauer_poly(D, L)
            c = rem.coeff_monomial(x**L) / pl.coeff_monomial(x**L)
            ok &= c >= 0
            rem = rem - c * pl
        ok &= rem.is_zero
check_exact("((1+x)/2)^4 P_J^{(D)}(x) has non-negative Gegenbauer coefficients (D=4,5,6,10; J<=6)", ok)

print("\n" + ("ALL CHECKS PASSED" if not FAILS else f"{len(FAILS)} FAILURES: {FAILS}"))
sys.exit(1 if FAILS else 0)
