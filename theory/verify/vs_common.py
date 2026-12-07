"""Shared helpers for verifying theory/*.md against the Virasoro-Shapiro amplitude.

Conventions are those of RESEARCH_SPEC.md:
  s + t + u = 0,  sigma_2 = s^2+t^2+u^2,  sigma_3 = stu,  M = 1, 8 pi G = 1,
  f_VS = -G(-s)G(-t)G(-u) / (G(1+s)G(1+t)G(1+u)),
  P_J^{(D)}(x) = C_J^{(alpha)}(x)/C_J^{(alpha)}(1),  alpha = (D-3)/2.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


# ---------------------------------------------------------------- amplitude
def f_vs(s, t):
    u = -s - t
    return -(mp.gamma(-s) * mp.gamma(-t) * mp.gamma(-u)) / (
        mp.gamma(1 + s) * mp.gamma(1 + t) * mp.gamma(1 + u)
    )


def vs_wilson_symbolic(max_level=12):
    """Exact VS Wilson coefficients as sympy expressions in zeta values.

    Returns {(a, b): g_{a,b}} = coefficient of sigma_2^a sigma_3^b in f_VS - 1/(stu),
    for all 2a + 3b <= max_level.  Derivation: stu f_VS = exp(2 sum_k zeta(2k+1) p_{2k+1}/(2k+1)),
    with power sums p_m = (sigma_2/2) p_{m-2} + sigma_3 p_{m-3}  (Newton, e_1 = 0).
    """
    s2, s3, eps = sp.symbols("sigma2 sigma3 epsilon")
    top = max_level + 3
    p = {0: sp.Integer(3), 1: sp.Integer(0), 2: s2}
    for m in range(3, top + 1):
        p[m] = sp.expand(s2 / 2 * p[m - 2] + s3 * p[m - 3])
    # grade by Mandelstam degree: sigma_2 -> eps^2, sigma_3 -> eps^3
    grade = {s2: eps**2 * s2, s3: eps**3 * s3}
    logh = sum(2 * sp.zeta(m) / m * p[m].subs(grade, simultaneous=True) for m in range(3, top + 1, 2))
    h = sp.Integer(1)
    term = sp.Integer(1)
    for r in range(1, top // 3 + 1):
        term = sp.expand(term * logh / r)
        term = sum(term.coeff(eps, d) * eps**d for d in range(0, top + 1))
        h += term
    h = sp.expand(h)
    out = {}
    for b in range(0, max_level // 3 + 1):
        for a in range(0, (max_level - 3 * b) // 2 + 1):
            c = sp.Poly(h.coeff(eps, 2 * a + 3 * b + 3), s2, s3).coeff_monomial(s2**a * s3 ** (b + 1))
            out[(a, b)] = sp.simplify(c)
    return out


def vs_wilson(max_level=6):
    """Numerical (mpf) VS Wilson coefficients g_{a,b} for 2a + 3b <= max_level."""
    return {ab: mp.mpf(sp.N(c, mp.mp.dps + 10)) for ab, c in vs_wilson_symbolic(max_level).items()}


def vs_residue(n, t):
    """-Res_{s=n} f_VS(s,t) = [(t+1)_{n-1}/n!]^2  (the level-n spectral polynomial)."""
    return (mp.rf(t + 1, n - 1) / mp.factorial(n)) ** 2


# ------------------------------------------------------------- Gegenbauers
def v_coeff(D, J, k):
    """Taylor coefficient v_{J,k}^{(D)}: P_J^{(D)}(1+2 tau) = sum_k v_{J,k} tau^k.

    v_{J,k} = prod_{i<k} [calJ^2 - i(i+D-3)] / (k! ((D-2)/2)_k),  calJ^2 = J(J+D-3).
    Exact rational (Fraction) for integer D, J.
    """
    cas = J * (J + D - 3)
    num = Fraction(1)
    for i in range(k):
        num *= cas - i * (i + D - 3)
    den = Fraction(1)
    for i in range(k):
        den *= (Fraction(D - 2, 2) + i) * (i + 1)
    return num / den


@lru_cache(maxsize=None)
def gegenbauer_poly(D, J):
    """Normalized P_J^{(D)}(x) as an exact sympy polynomial in x (P_J(1) = 1)."""
    x = sp.Symbol("x")
    if D == 3:
        return sp.Poly(sp.chebyshevt(J, x), x)
    alpha = sp.Rational(D - 3, 2)
    p = sp.gegenbauer(J, alpha, x)
    return sp.Poly(sp.expand(p / p.subs(x, 1)), x)


@lru_cache(maxsize=None)
def vs_partial_waves(D, n):
    """Exact c_{n,J}^{(D)} with [(t+1)_{n-1}/n!]^2 = sum_J c_{n,J} P_J^{(D)}(1+2t/n)."""
    x = sp.Symbol("x")
    t = sp.Rational(n, 2) * (x - 1)
    target = sp.Poly(
        sp.expand((sp.rf(t + 1, n - 1) / sp.factorial(n)) ** 2), x
    )
    coeffs = {}
    rem = target
    for J in range(2 * n - 2, -1, -1):
        pj = gegenbauer_poly(D, J)
        c = rem.coeff_monomial(x**J) / pj.coeff_monomial(x**J)
        coeffs[J] = sp.Rational(c)
        rem = rem - c * pj
    assert rem.is_zero, (D, n)
    return coeffs


# ------------------------------------------------ sum-rule combinatorics
def e_coeff(j, r):
    """[tau^r] (2+tau)(1+tau)^{-j-1} = (-1)^r [C(j+r-1,r) + C(j+r,r)]."""
    a = comb(j + r - 1, r) if j + r - 1 >= 0 else (1 if r == 0 else 0)
    if j == 0:
        a = 1 if r == 0 else 0
    return (-1) ** r * (a + comb(j + r, r))


def low_coeff(k, i):
    """L_{k,i}: dict {(a,b): coefficient} such that the low-energy side of S_{k,i} is
    sum coefficient * g_{a,b}.  (k = -2 handled separately: pure graviton pole.)"""
    j = k // 2
    n = k + i
    out = {}
    for b in range(0, n // 3 + 1):
        if (n - 3 * b) % 2:
            continue
        a = (n - 3 * b) // 2
        if b <= j <= a + b:
            out[(a, b)] = 2**a * (-1) ** b * comb(a, j - b)
    return out


def heavy_poly(k, i):
    """c_{k,i} as a list [coeff of v_0, ..., coeff of v_i]: c_{k,i} = sum_l e_{k/2,i-l} v_l."""
    j = k // 2
    return [e_coeff(j, i - l) for l in range(i + 1)]


# ------------------------------------------------------- fast tail summation
def em_sum(term, N=40, R=14):
    """sum_{n>=1} term(n) for a term analytic in n with algebraic(-log) decay.

    Direct sum for n < N, then Euler-Maclaurin for the tail:
      sum_{n>=N} T(n) = int_N^inf T + T(N)/2 - sum_{r=1}^R B_{2r}/(2r)! T^{(2r-1)}(N).
    Error ~ (2R)!/(2 pi)^{2R} N^{-2R} relative to the tail.
    """
    head = mp.fsum(term(mp.mpf(n)) for n in range(1, N))
    Nf = mp.mpf(N)
    integral = mp.quad(lambda u: term(Nf / u) * Nf / u**2, mp.linspace(0, 1, 5))
    derivs = mp.taylor(term, Nf, 2 * R - 1)  # derivs[q] = T^{(q)}(N)/q!
    corr = mp.mpf(0)
    for r in range(1, R + 1):
        corr += mp.bernoulli(2 * r) / (2 * r) * derivs[2 * r - 1]
    return head + integral + term(Nf) / 2 - corr
