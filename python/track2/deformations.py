#!/usr/bin/env python3
"""
Track 2 — Probing String Theory Uniqueness: Non-String Deformations & Unitarity No-Go Analysis
==============================================================================================

Independent exact symbolic (sympy.Rational) and 50-digit (mpmath) partial-wave decomposition
engine for D-dimensional gravitational S-matrix amplitudes f(s, t) with M_4 = R^4 f(s, t).

Canonical Conventions (RESEARCH_SPEC.md):
  - Kinematics: s + t + u = 0, mass gap M = 1 (lightest massive state has m^2 >= 1).
  - Invariants: sigma_2 = s^2 + t^2 + u^2 = 2(s^2 + st + t^2), sigma_3 = stu = -st(s+t).
  - Stripped amplitude:
        f(s,t) = 1/(stu) + g_0 + g_2*sigma_2 + g_3*sigma_3
                 + g_4*sigma_2^2 + g_5*sigma_2*sigma_3
                 + g_6*sigma_2^3 + g'_6*sigma_3^2 + ...
  - Virasoro-Shapiro benchmark:
        f_VS(s,t) = -Gamma(-s)Gamma(-t)Gamma(-u) / (Gamma(1+s)Gamma(1+t)Gamma(1+u))
  - D-dimensional normalized Gegenbauer polynomials:
        P_J^{(D)}(x) = C_J^{(alpha)}(x) / C_J^{(alpha)}(1),   alpha = (D - 3)/2,
        x = cos(theta) = 1 + 2t/m^2,   P_J^{(D)}(1) = 1.
  - Absorptive partial-wave expansion:
        R_n(x) = -Res_{s = m_n^2} f(s, t(x)) = sum_J rho_{n,J}^{(D)} P_J^{(D)}(x),
        unitarity requires rho_{n,J}^{(D)} >= 0 for all n >= 1 and all J.

Outputs:
  - results/track2_unitarity_map.json   : 50-digit EFT coordinates of VS & unitary models
  - results/track2_nogo_witnesses.json  : Exact rational witnesses for Lean 4 no-go theorems
"""

from __future__ import annotations

import json
import os
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import mpmath as mp
import sympy as sp

# Set global mpmath precision to 60 digits (guarantees >50 accurate digits after arithmetic)
mp.mp.dps = 60

ROOT = Path(__file__).resolve().parents[2]
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

X_SYM = sp.Symbol("x")
T_SYM = sp.Symbol("t")
D_SYM = sp.Symbol("D")


# =============================================================================
# 1. Exact Symbolic (sympy.Rational) & 50-Digit (mpmath) Gegenbauer Engines
# =============================================================================

def gegenbauer_P_sym(J: int, D_val: int, x_sym: sp.Symbol = X_SYM) -> sp.Expr:
    """Return exact normalized D-dim Gegenbauer polynomial P_J^{(D)}(x) in Q[x]."""
    if D_val < 3:
        raise ValueError(f"Spacetime dimension D must be >= 3, got {D_val}")
    if D_val == 3:
        return sp.expand(sp.chebyshevt(J, x_sym))
    alpha = sp.Rational(D_val - 3, 2)
    cj = sp.gegenbauer(J, alpha, x_sym)
    cj1 = sp.gegenbauer(J, alpha, 1)
    return sp.expand(sp.simplify(cj / cj1))


def gegenbauer_P_table_mp(max_J: int, D_val: int) -> List[List[mp.mpf]]:
    """
    Build exact-recurrence 60-digit coefficient lists for P_0^{(D)}(x), ..., P_{max_J}^{(D)}(x).
    Entry C[J][k] is the coefficient of x^k in P_J^{(D)}(x).
    """
    if D_val == 3:
        T: List[List[mp.mpf]] = [[mp.mpf(1)]]
        if max_J >= 1:
            T.append([mp.mpf(0), mp.mpf(1)])
        for j in range(2, max_J + 1):
            cur = [mp.mpf(0)] * (j + 1)
            for i, v in enumerate(T[j - 1]):
                cur[i + 1] += 2 * v
            for i, v in enumerate(T[j - 2]):
                cur[i] -= v
            T.append(cur)
        return T

    alpha = mp.mpf(D_val - 3) / 2
    C: List[List[mp.mpf]] = [[mp.mpf(1)]]
    if max_J >= 1:
        C.append([mp.mpf(0), 2 * alpha])
    for j in range(2, max_J + 1):
        prev1, prev2 = C[j - 1], C[j - 2]
        cur = [mp.mpf(0)] * (j + 1)
        f1 = 2 * (j + alpha - 1) / j
        f2 = (j + 2 * alpha - 2) / j
        for i, v in enumerate(prev1):
            cur[i + 1] += f1 * v
        for i, v in enumerate(prev2):
            cur[i] -= f2 * v
        C.append(cur)
    P: List[List[mp.mpf]] = []
    for j in range(max_J + 1):
        norm = sum(C[j])
        P.append([v / norm for v in C[j]])
    return P


def decompose_gegenbauer_sym(
    poly_x: sp.Expr, D_val: int, max_J: Optional[int] = None, even_only: bool = False
) -> Dict[int, sp.Rational]:
    """
    Exact rational partial-wave decomposition of poly_x in Q[x] into P_J^{(D)}(x).
    Verifies exact polynomial reconstruction identity sum_J rho_J * P_J^{(D)}(x) == poly_x.
    """
    poly_expanded = sp.expand(poly_x)
    if poly_expanded == 0:
        return {0: sp.Rational(0)}
    p = sp.Poly(poly_expanded, X_SYM)
    deg = p.degree()
    if max_J is None:
        max_J = deg
    rem = poly_expanded
    coeffs: Dict[int, sp.Rational] = {}
    step = 2 if even_only else 1
    for J in range(max_J, -1, -step):
        PJ_expr = gegenbauer_P_sym(J, D_val, X_SYM)
        PJ_poly = sp.Poly(PJ_expr, X_SYM)
        if rem == 0:
            coeffs[J] = sp.Rational(0)
            continue
        r_poly = sp.Poly(rem, X_SYM)
        if r_poly.degree() == J:
            c = sp.Rational(sp.simplify(r_poly.LC() / PJ_poly.LC()))
            coeffs[J] = c
            rem = sp.expand(rem - c * PJ_expr)
        else:
            coeffs[J] = sp.Rational(0)
    if sp.expand(rem) != 0:
        raise AssertionError(
            f"Exact Gegenbauer decomposition left nonzero remainder {rem} (D={D_val}, even_only={even_only})"
        )
    return dict(sorted(coeffs.items()))


def decompose_gegenbauer_mp(
    poly_x_coeffs: List[mp.mpf], D_val: int, even_only: bool = False
) -> Dict[int, mp.mpf]:
    """
    High-precision (60-digit) Gegenbauer decomposition of a polynomial given as
    a coefficient list [a_0, a_1, ..., a_deg] for sum_k a_k x^k.
    """
    deg = len(poly_x_coeffs) - 1
    while deg > 0 and abs(poly_x_coeffs[deg]) == 0:
        deg -= 1
    P_table = gegenbauer_P_table_mp(deg, D_val)
    rem = list(poly_x_coeffs[: deg + 1])
    coeffs: Dict[int, mp.mpf] = {}
    step = 2 if even_only else 1
    for J in range(deg, -1, -step):
        c = rem[J] / P_table[J][J]
        coeffs[J] = c
        for i in range(J + 1):
            rem[i] -= c * P_table[J][i]
    # Verify negligible remainder
    max_rem = max(abs(v) for v in rem)
    scale = max((abs(v) for v in poly_x_coeffs), default=mp.mpf(1))
    if scale > 0 and max_rem > mp.mpf("1e-35") * scale:
        raise AssertionError(f"mpmath decomposition remainder too large: {max_rem} (scale {scale})")
    return dict(sorted(coeffs.items()))


def decompose_jacobi_sym(poly_x: sp.Expr, a: int, b: int, max_k: Optional[int] = None) -> Dict[int, sp.Rational]:
    """Exact rational decomposition in Jacobi polynomials P_k^{(a,b)}(x) (for D=4 spinning helicity)."""
    poly_expanded = sp.expand(poly_x)
    p = sp.Poly(poly_expanded, X_SYM)
    deg = p.degree()
    if max_k is None:
        max_k = deg
    rem = poly_expanded
    coeffs: Dict[int, sp.Rational] = {}
    for k in range(max_k, -1, -1):
        Pk_expr = sp.expand(sp.jacobi(k, a, b, X_SYM))
        Pk_poly = sp.Poly(Pk_expr, X_SYM)
        if rem == 0:
            coeffs[k] = sp.Rational(0)
            continue
        r_poly = sp.Poly(rem, X_SYM)
        if r_poly.degree() == k:
            c = sp.Rational(sp.simplify(r_poly.LC() / Pk_poly.LC()))
            coeffs[k] = c
            rem = sp.expand(rem - c * Pk_expr)
        else:
            coeffs[k] = sp.Rational(0)
    assert sp.expand(rem) == 0, f"Jacobi remainder nonzero: {rem}"
    return dict(sorted(coeffs.items()))


def poly_x_coeffs_from_sym(poly_x: sp.Expr) -> List[List[int]]:
    """Convert poly_x in Q[x] to exact rational list [[num, den], ...] for powers x^0, x^1, ..."""
    p = sp.Poly(sp.expand(poly_x), X_SYM)
    deg = p.degree()
    out: List[List[int]] = []
    for k in range(deg + 1):
        c = sp.Rational(p.coeff_monomial(X_SYM**k))
        out.append([int(c.p), int(c.q)])
    return out


def rat_pair(r: sp.Rational) -> Dict[str, Any]:
    r = sp.Rational(r)
    return {"num": int(r.p), "den": int(r.q), "decimal": float(r)}


# =============================================================================
# 2. Polynomial Helpers (mpmath)
# =============================================================================

def poly_mul_linear_mp(p: List[mp.mpf], c0: mp.mpf, c1: mp.mpf) -> List[mp.mpf]:
    """Multiply polynomial p(x) by (c0 + c1 * x)."""
    res = [mp.mpf(0)] * (len(p) + 1)
    for i, a in enumerate(p):
        res[i] += a * c0
        res[i + 1] += a * c1
    return res


def poly_mul_even_quad_mp(p: List[mp.mpf], c0: mp.mpf, c2: mp.mpf) -> List[mp.mpf]:
    """Multiply polynomial p(x) by (c0 + c2 * x^2)."""
    res = [mp.mpf(0)] * (len(p) + 2)
    for i, a in enumerate(p):
        res[i] += a * c0
        res[i + 2] += a * c2
    return res


def rf_mp(a: mp.mpf, k: int) -> mp.mpf:
    """Rising factorial (a)_k in mpmath."""
    v = mp.mpf(1)
    for i in range(k):
        v *= a + i
    return v


# =============================================================================
# 3. Residue Builders (Exact Symbolic & 60-Digit mpmath)
# =============================================================================

def residue_vs_sym(n: int) -> sp.Expr:
    """-Res_{s=n} f_VS(s, t) as exact polynomial in Q[x], x = 1 + 2t/n."""
    t_x = sp.Rational(n, 2) * (X_SYM - 1)
    return sp.expand(
        sp.Rational(1, sp.factorial(n) ** 2) * sp.prod((t_x + k) ** 2 for k in range(1, n))
    )


def residue_open_sym(n: int) -> sp.Expr:
    """-Res_{s=n} A_open(s, t) = (1/n!) prod_{k=1}^{n-1} (t + k) in Q[x]."""
    t_x = sp.Rational(n, 2) * (X_SYM - 1)
    return sp.expand(sp.Rational(1, sp.factorial(n)) * sp.prod(t_x + k for k in range(1, n)))


def residue_fk_sym(n: int, k: int) -> sp.Expr:
    """
    -Res_{s=n} f^{(k)}(s, t) for satellite f^{(k)}(s,t) = -Gamma(k-s)Gamma(k-t)Gamma(k-u)/(Gamma(1+k+s)Gamma(1+k+t)Gamma(1+k+u)).
    Zero for n < k; for n >= k:
        (-1)^k / ((n-k)!(n+k)!) * prod_{j=1}^{n-1} (t + j - k)(t + j + k).
    """
    if n < k:
        return sp.Integer(0)
    t_x = sp.Rational(n, 2) * (X_SYM - 1)
    pref = sp.Rational((-1) ** k, sp.factorial(n - k) * sp.factorial(n + k))
    return sp.expand(pref * sp.prod((t_x + j - k) * (t_x + j + k) for j in range(1, n)))


def residue_fk_mp(n: int, k: int) -> List[mp.mpf]:
    """60-digit coefficient list of -Res_{s=n} f^{(k)}(s, t(x)) in x."""
    if n < k:
        return [mp.mpf(0)] * (2 * n - 1)
    pref = mp.mpf((-1) ** k) / (mp.factorial(n - k) * mp.factorial(n + k))
    poly = [pref]
    c2 = (mp.mpf(n) / 2) ** 2
    for j in range(1, n):
        c0 = -((mp.mpf(j) - mp.mpf(k) - mp.mpf(n) / 2) ** 2)
        poly = poly_mul_even_quad_mp(poly, c0, c2)
    return poly


def residue_open_cr_sym(n: int, r_val: sp.Rational) -> sp.Expr:
    """Exact residue at s=n of open Cheung-Remmen 3F2(-s,-t,1; 1-s-t, 1+r; 1)."""
    t_x = sp.Rational(n, 2) * (X_SYM - 1)
    tot = sp.Integer(0)
    for k in range(n + 1):
        w = sp.Rational((-1) ** k, sp.factorial(n - k)) / sp.rf(1 + r_val, k)
        tot += w * sp.prod(t_x + j - k for j in range(1, n))
    return sp.expand(tot)


def residue_closed_hvs_sym(n: int, r_val: sp.Rational, eta: int = 1, power: int = 1) -> sp.Expr:
    """Exact residue at s=n of f_HVS(s,t; r, eta, power) = sum_{k=0}^inf (eta^k / ((1+r)_k)^power) f^{(k)}(s,t)."""
    tot = sp.Integer(0)
    for k in range(n + 1):
        w = (sp.Integer(eta) ** k) / (sp.rf(1 + r_val, k) ** power)
        tot += w * residue_fk_sym(n, k)
    return sp.expand(tot)


def residue_closed_hvs_mp(n: int, r_val: mp.mpf, eta: int = 1, power: int = 1) -> List[mp.mpf]:
    poly = [mp.mpf(0)] * (2 * n - 1)
    for k in range(n + 1):
        w = (mp.mpf(eta) ** k) / (rf_mp(1 + r_val, k) ** power)
        pk = residue_fk_mp(n, k)
        for i, v in enumerate(pk):
            poly[i] += w * v
    return poly


def qnum_sym(j: int, q_val: sp.Rational) -> sp.Rational:
    return sp.Rational(sum(q_val**i for i in range(j)))


def residue_coon_open_sym(n: int, q_val: sp.Rational) -> sp.Expr:
    """
    Exact residue at s=[n]_q of open-string Coon amplitude (up to positive q^{binom(n,2)}):
      R_n^{open Coon}(t; q) = (1/[n]_q!) * prod_{j=1}^{n-1} (q^j t + [j]_q),
    with t = ([n]_q / 2)(x - 1).
    """
    mn2 = qnum_sym(n, q_val)
    t_x = mn2 * (X_SYM - 1) / 2
    norm = sp.prod(qnum_sym(j, q_val) for j in range(1, n + 1))
    return sp.expand(sp.prod(q_val**j * t_x + qnum_sym(j, q_val) for j in range(1, n)) / norm)


def residue_coon_closed_b1_sym(n: int, q_val: sp.Rational) -> sp.Expr:
    """
    Family B1: Symmetrized double-copy closed Coon residue at s=[n]_q:
      R_n^{B1}(t; q) = ((-1)^{n-1} / ([n]_q!)^2) * prod_{j=1}^{n-1} (q^j t + [j]_q)(q^j u + [j]_q),
    where u = -[n]_q - t = -([n]_q / 2)(x + 1).
    """
    mn2 = qnum_sym(n, q_val)
    t_x = mn2 * (X_SYM - 1) / 2
    u_x = -mn2 * (X_SYM + 1) / 2
    norm = sp.prod(qnum_sym(j, q_val) for j in range(1, n + 1)) ** 2
    return sp.expand(
        ((-1) ** (n - 1))
        * sp.prod((q_val**j * t_x + qnum_sym(j, q_val)) * (q_val**j * u_x + qnum_sym(j, q_val)) for j in range(1, n))
        / norm
    )


def residue_coon_closed_b2_sym(n: int, q_val: sp.Rational) -> sp.Expr:
    """
    Family B2: Symmetric-root logarithmic closed Coon residue at s=[n]_q:
      R_n^{B2}(t; q) = (1 / ([n]_q!)^2) * prod_{j=1}^{n-1} (t + [j]_q)(t + [n]_q - [j]_q).
    """
    mn2 = qnum_sym(n, q_val)
    t_x = mn2 * (X_SYM - 1) / 2
    norm = sp.prod(qnum_sym(j, q_val) for j in range(1, n + 1)) ** 2
    return sp.expand(
        sp.prod((t_x + qnum_sym(j, q_val)) * (t_x + mn2 - qnum_sym(j, q_val)) for j in range(1, n)) / norm
    )


# =============================================================================
# 4. Exact 50-Digit Wilson Coefficient Calculators
# =============================================================================

def wilson_vs_exact_mp() -> Dict[str, mp.mpf]:
    """Exact analytic 60-digit Wilson coefficients of f_VS(s,t)."""
    z3 = mp.zeta(3)
    z5 = mp.zeta(5)
    z7 = mp.zeta(7)
    z9 = mp.zeta(9)
    return {
        "g0": 2 * z3,
        "g2": z5,
        "g3": 2 * z3**2,
        "g4": z7 / 2,
        "g5": 2 * z3 * z5,
        "g6": z9 / 4,
        "g6p": mp.mpf(2) / 3 * z9 + mp.mpf(4) / 3 * z3**3,
    }


def verify_vs_wilson_by_contour_mp() -> Dict[str, Any]:
    """
    Independently verify all 7 Virasoro-Shapiro Wilson coefficients to 50 digits via
    direct 2D Cauchy contour integration of h(s,t) = f_VS(s,t) - 1/(stu) on circles |s|=r1, |t|=r2!
    """
    def h_vs(s: mp.mpc, t: mp.mpc) -> mp.mpc:
        u = -s - t
        f_val = -mp.gamma(-s) * mp.gamma(-t) * mp.gamma(-u) / (
            mp.gamma(1 + s) * mp.gamma(1 + t) * mp.gamma(1 + u)
        )
        return f_val - 1 / (s * t * u)

    # Extract Taylor coeffs c_{a,b} of h(s,t) = sum c_{a,b} s^a t^b via 2D DFT on |s|=r_s, |t|=r_t
    # Use r_s=0.08, r_t=0.05, N=52: |u| >= 0.03 > 0, |u| <= 0.13 < 1, aliasing ~ (0.13)^52 ~ 1e-46 (use N=60 -> 1e-53!)
    with mp.workdps(80):
        N = 60
        r_s = mp.mpf("0.08")
        r_t = mp.mpf("0.05")
        grid = [[mp.mpc(0)] * N for _ in range(N)]
        twopi_i = 2j * mp.pi
        for p in range(N):
            s_val = r_s * mp.exp(twopi_i * p / N)
            for q_i in range(N):
                t_val = r_t * mp.exp(twopi_i * q_i / N)
                grid[p][q_i] = h_vs(s_val, t_val)

        def coeff_ab(a: int, b: int) -> mp.mpf:
            total = mp.mpc(0)
            for p in range(N):
                ep = mp.exp(-twopi_i * a * p / N)
                for q_i in range(N):
                    total += grid[p][q_i] * ep * mp.exp(-twopi_i * b * q_i / N)
            val = total / (N * N * (r_s**a) * (r_t**b))
            return mp.re(val)

        c00 = coeff_ab(0, 0)
        c20 = coeff_ab(2, 0)
        c21 = coeff_ab(2, 1)
        c40 = coeff_ab(4, 0)
        c41 = coeff_ab(4, 1)
        c60 = coeff_ab(6, 0)
        c33 = coeff_ab(3, 3)

        num_w = {
            "g0": c00,
            "g2": c20 / 2,
            "g3": -c21,
            "g4": c40 / 4,
            "g5": -c41 / 2,
            "g6": c60 / 8,
            "g6p": (c33 - 7 * c60) / 2,
        }
        exact_w = wilson_vs_exact_mp()
        report = {}
        for k in exact_w:
            err = abs(num_w[k] - exact_w[k])
            assert err < mp.mpf("1e-50"), f"Contour verification failed for {k}: err={err}"
            report[k] = {
                "exact_50d": mp.nstr(exact_w[k], 52),
                "float": float(exact_w[k]),
                "contour_abs_error": mp.nstr(err, 6),
            }
        return report


def wilson_satellite_fk_mp(k_max: int) -> List[Dict[str, mp.mpf]]:
    """
    Compute exact 60-digit Wilson coefficients (g0, g2, g3, g4, g5, g6, g6p) of
    f^{(0)} = f_VS, f^{(1)}, ..., f^{(k_max)} using the exact invariant factorization:
      f^{(k)}(s,t) = f_VS(s,t) * prod_{j=0}^{k-1} (j^3 - (j/2)*S2 - S3) / ((j+1)^3 - ((j+1)/2)*S2 + S3).
    """
    # Represent bivariate series in (S2, S3) truncated to weighted degree <= 6 (S2 has wt 2, S3 has wt 3):
    # Monomials of weighted degree <= 6:
    #   (0,0): wt 0; (1,0): wt 2; (0,1): wt 3; (2,0): wt 4; (1,1): wt 5; (3,0): wt 6; (0,2): wt 6
    # Wait: f_VS has a 1/S3 pole, so we track S3 * f^{(k)} up to weighted degree <= 9!
    # Monomials (a, b) for S2^a * S3^b with 2a + 3b <= 9:
    mons = [(a, b) for a in range(5) for b in range(4) if 2 * a + 3 * b <= 9]

    def mul_ser(A: Dict[Tuple[int, int], mp.mpf], B: Dict[Tuple[int, int], mp.mpf]) -> Dict[Tuple[int, int], mp.mpf]:
        out = {m: mp.mpf(0) for m in mons}
        for (a1, b1), v1 in A.items():
            if v1 == 0:
                continue
            for (a2, b2), v2 in B.items():
                if v2 == 0:
                    continue
                if 2 * (a1 + a2) + 3 * (b1 + b2) <= 9:
                    out[(a1 + a2, b1 + b2)] += v1 * v2
        return out

    def inv_lin(c0: mp.mpf, c_s2: mp.mpf, c_s3: mp.mpf) -> Dict[Tuple[int, int], mp.mpf]:
        """Series of 1 / (c0 + c_s2*S2 + c_s3*S3) = (1/c0) * sum_{m>=0} (-(c_s2/c0)*S2 - (c_s3/c0)*S3)^m."""
        x_ser = {m: mp.mpf(0) for m in mons}
        x_ser[(1, 0)] = -c_s2 / c0
        x_ser[(0, 1)] = -c_s3 / c0
        out = {m: mp.mpf(0) for m in mons}
        out[(0, 0)] = mp.mpf(1)
        pwr = dict(out)
        for _ in range(1, 5):
            pwr = mul_ser(pwr, x_ser)
            for m in mons:
                out[m] += pwr[m]
        for m in mons:
            out[m] /= c0
        return out

    # Start with S3 * f_VS(s,t) = 1 + g0*S3 + g2*S2*S3 + g3*S3^2 + g4*S2^2*S3 + g5*S2*S3^2 + g6*S2^3*S3 + g6p*S3^3
    vs_w = wilson_vs_exact_mp()
    cur = {m: mp.mpf(0) for m in mons}
    cur[(0, 0)] = mp.mpf(1)
    cur[(0, 1)] = vs_w["g0"]
    cur[(1, 1)] = vs_w["g2"]
    cur[(0, 2)] = vs_w["g3"]
    cur[(2, 1)] = vs_w["g4"]
    cur[(1, 2)] = vs_w["g5"]
    cur[(3, 1)] = vs_w["g6"]
    cur[(0, 3)] = vs_w["g6p"]

    def extract(ser: Dict[Tuple[int, int], mp.mpf]) -> Dict[str, mp.mpf]:
        return {
            "g0": ser[(0, 1)],
            "g2": ser[(1, 1)],
            "g3": ser[(0, 2)],
            "g4": ser[(2, 1)],
            "g5": ser[(1, 2)],
            "g6": ser[(3, 1)],
            "g6p": ser[(0, 3)],
        }

    results = [extract(cur)]
    for j in range(k_max):
        num = {m: mp.mpf(0) for m in mons}
        num[(0, 0)] = mp.mpf(j) ** 3
        num[(1, 0)] = -mp.mpf(j) / 2
        num[(0, 1)] = mp.mpf(-1)
        den_inv = inv_lin(mp.mpf(j + 1) ** 3, -mp.mpf(j + 1) / 2, mp.mpf(1))
        factor = mul_ser(num, den_inv)
        cur = mul_ser(cur, factor)
        results.append(extract(cur))

    # Cross-check f^(1) exact symbolic values: g0=-1, g2=-1/2, g4=-1/4, g6=-1/8
    assert abs(results[1]["g0"] - (-1)) < mp.mpf("1e-55")
    assert abs(results[1]["g2"] - mp.mpf("-0.5")) < mp.mpf("1e-55")
    assert abs(results[1]["g4"] - mp.mpf("-0.25")) < mp.mpf("1e-55")
    assert abs(results[1]["g3"] - (1 - 2 * mp.zeta(3))) < mp.mpf("1e-55")
    assert abs(results[2]["g0"] - mp.mpf("-0.125")) < mp.mpf("1e-55")
    return results


def wilson_massive_box_exact(D_val: int) -> Dict[str, sp.Rational]:
    """
    Exact rational ratios g_k / g_0 of the 1-loop massive box integral
      f_box^{(D)}(s,t) = I(s,t) + I(t,u) + I(u,s),  m = 1/2 (threshold M = 2m = 1)
    for D in {4, 5, 6}.
    """
    s, t = sp.symbols("s t")
    u = -s - t
    s2 = sp.expand(s**2 + t**2 + u**2)
    s3 = sp.expand(s * t * u)
    p = sp.Rational(8 - D_val, 2)

    def I_box(a: sp.Expr, b: sp.Expr) -> sp.Expr:
        res = sp.Integer(0)
        for k in range(7):
            pref = (sp.Integer(4) ** (p + k)) * sp.rf(p, k) / sp.factorial(k)
            for i in range(k + 1):
                j = k - i
                res += (
                    pref
                    * sp.binomial(k, i)
                    * (a**i)
                    * (b**j)
                    * (sp.factorial(i) ** 2)
                    * (sp.factorial(j) ** 2)
                    / sp.factorial(2 * k + 3)
                )
        return sp.expand(res)

    f_box = sp.expand(I_box(s, t) + I_box(t, u) + I_box(u, s))
    g0, g2, g3, g4, g5, g6, g6p = sp.symbols("g0 g2 g3 g4 g5 g6 g6p")
    ansatz = sp.expand(g0 + g2 * s2 + g3 * s3 + g4 * s2**2 + g5 * s2 * s3 + g6 * s2**3 + g6p * s3**2)
    sol = sp.solve(sp.Poly(f_box - ansatz, s, t).coeffs(), [g0, g2, g3, g4, g5, g6, g6p])
    g0_v = sol[g0]
    return {
        "g0": sp.Rational(1),
        "g2": sp.Rational(sp.simplify(sol[g2] / g0_v)),
        "g3": sp.Rational(sp.simplify(sol[g3] / g0_v)),
        "g4": sp.Rational(sp.simplify(sol[g4] / g0_v)),
        "g5": sp.Rational(sp.simplify(sol[g5] / g0_v)),
        "g6": sp.Rational(sp.simplify(sol[g6] / g0_v)),
        "g6p": sp.Rational(sp.simplify(sol[g6p] / g0_v)),
    }


def format_wilson_entry(
    model_id: str,
    family: str,
    label: str,
    wilson: Dict[str, mp.mpf],
    has_graviton_pole: bool,
    superconvergent: bool,
    crossing_symmetric: bool,
    dimension_valid_up_to: Optional[int],
    parameters: Dict[str, Any],
    unitarity_status: str,
    notes: str = "",
) -> Dict[str, Any]:
    g0 = wilson["g0"]
    ratios = {}
    for k in ["g2", "g3", "g4", "g5", "g6", "g6p"]:
        if k in wilson and g0 != 0:
            ratios[f"{k}_over_g0"] = float(wilson[k] / g0)
    # Sanity-check universal dispersion inequalities for superconvergent/B0 unitary models with M >= 1
    if unitarity_status.startswith("unitary") and g0 > 0:
        assert wilson["g2"] >= 0, f"Negative g2 in {model_id}"
        assert wilson["g2"] / g0 <= mp.mpf("0.5") + mp.mpf("1e-40"), f"g2/g0 > 1/2 in {model_id}"
        if "g4" in wilson:
            assert wilson["g2"] ** 2 <= g0 * wilson["g4"] + mp.mpf("1e-40"), f"Cauchy-Schwarz failed in {model_id}"
    return {
        "model_id": model_id,
        "family": family,
        "label": label,
        "parameters": parameters,
        "has_graviton_pole_8piG_eq_1": has_graviton_pole,
        "superconvergent_o_s_minus_2": superconvergent,
        "s3_crossing_symmetric": crossing_symmetric,
        "dimension_valid_up_to": dimension_valid_up_to,
        "unitarity_status": unitarity_status,
        "wilson_float": {k: float(v) for k, v in wilson.items()},
        "wilson_50d": {k: mp.nstr(v, 52) for k, v in wilson.items()},
        "ratios_float": ratios,
        "notes": notes,
    }


# =============================================================================
# 5. Witness Builder (Exact Rational Certificates for Lean 4)
# =============================================================================

def build_nogo_witness(
    witness_id: str,
    family: str,
    theorem_statement: str,
    D_val: int,
    n: int,
    target_J: int,
    parameter: Dict[str, Any],
    poly_x: sp.Expr,
    even_only: bool,
    lean_proof_hint: str,
) -> Dict[str, Any]:
    """
    Construct and verify an exact rational counterexample witness for Lean 4 formalization.
    Cross-checks symbolic Q[x] decomposition against 60-digit mpmath decomposition.
    """
    coeffs_sym = decompose_gegenbauer_sym(poly_x, D_val, even_only=even_only)
    assert target_J in coeffs_sym, f"target_J={target_J} missing in witness {witness_id}"
    neg_val = coeffs_sym[target_J]
    assert neg_val < 0, f"Witness {witness_id} is NOT negative: rho_{n},{target_J} = {neg_val}"

    # Cross-check with mpmath
    p_sym = sp.Poly(sp.expand(poly_x), X_SYM)
    deg = p_sym.degree()
    poly_mp = [mp.mpf(int(sp.Rational(p_sym.coeff_monomial(X_SYM**k)).p)) / int(sp.Rational(p_sym.coeff_monomial(X_SYM**k)).q) for k in range(deg + 1)]
    coeffs_mp = decompose_gegenbauer_mp(poly_mp, D_val, even_only=even_only)
    for J, v_sym in coeffs_sym.items():
        v_mp_expected = mp.mpf(int(v_sym.p)) / int(v_sym.q)
        assert abs(coeffs_mp[J] - v_mp_expected) < mp.mpf("1e-45"), (
            f"sympy vs mpmath mismatch in {witness_id} at J={J}"
        )

    # Verify exact algebraic polynomial identity sum_J rho_J * P_J^{(D)}(x) == poly_x
    recon = sp.expand(sum(v * gegenbauer_P_sym(J, D_val, X_SYM) for J, v in coeffs_sym.items()))
    assert sp.expand(recon - sp.expand(poly_x)) == 0, f"Reconstruction failed for {witness_id}"

    return {
        "witness_id": witness_id,
        "family": family,
        "theorem_statement": theorem_statement,
        "D": D_val,
        "n": n,
        "J": target_J,
        "even_only": even_only,
        "parameter": parameter,
        "residue_poly_x_coeffs": poly_x_coeffs_from_sym(poly_x),
        "gegenbauer_decomp": {str(J): rat_pair(v) for J, v in coeffs_sym.items()},
        "negative_coeff": {"J": target_J, **rat_pair(neg_val)},
        "lean_proof_hint": lean_proof_hint,
    }


# =============================================================================
# 6. Full Track 2 Verification, Sweep, and Export Pipeline
# =============================================================================

def run_benchmark_validation() -> Dict[str, Any]:
    """Validate Virasoro-Shapiro, Open Superstring, and D=4 Graviton Helicity Jacobi."""
    print("[1/5] Validating benchmark Virasoro-Shapiro & Open Superstring...")

    # 1a. Verify all 7 VS Wilson coefficients to 50 digits via contour integration
    vs_wilson_check = verify_vs_wilson_by_contour_mp()
    print("  ✓ Virasoro-Shapiro Wilson coefficients (g0..g6p) verified to >50 digits via 2D contour!")

    # 1b. Exact rational VS Gegenbauer coefficients for n=1..10, D=4..14
    vs_min_by_D: Dict[str, Any] = {}
    vs_sample_D10: Dict[str, Dict[str, str]] = {}
    for D_val in range(4, 15):
        min_rho = sp.Rational(10**9)
        min_loc = (0, 0)
        for n in range(1, 11):
            R_n = residue_vs_sym(n)
            cs = decompose_gegenbauer_sym(R_n, D_val, even_only=True)
            for J, v in cs.items():
                assert v >= 0, f"VS negative at D={D_val}, n={n}, J={J}: {v}"
                if v < min_rho:
                    min_rho = v
                    min_loc = (n, J)
            if D_val == 10 and n <= 5:
                vs_sample_D10[f"n={n}"] = {f"J={J}": str(v) for J, v in cs.items()}
        vs_min_by_D[f"D={D_val}"] = {
            "all_positive_n_1_to_10": True,
            "min_rho_float": float(min_rho),
            "min_loc": {"n": min_loc[0], "J": min_loc[1]},
        }
    print("  ✓ Exact rational VS Gegenbauer decomposition verified positive for n=1..10, D=4..14!")

    # 1c. Scalar critical dimension of f_VS: D=23 (zero at n=4, J=4) -> D=24 (negative!)
    c_vs_23_4 = decompose_gegenbauer_sym(residue_vs_sym(4), 23, even_only=True)
    c_vs_24_4 = decompose_gegenbauer_sym(residue_vs_sym(4), 24, even_only=True)
    assert c_vs_23_4[4] == 0 and c_vs_24_4[4] < 0
    print(f"  ✓ Scalar-channel f_VS critical dimension: rho_(4,4)(D=23) = 0, rho_(4,4)(D=24) = {c_vs_24_4[4]} < 0")

    # 1d. Open superstring A_open exact critical dimension: D=10 (zero at n=3, J=0) -> D=11 (-1/240)
    c_open_10_3 = decompose_gegenbauer_sym(residue_open_sym(3), 10, even_only=False)
    c_open_11_3 = decompose_gegenbauer_sym(residue_open_sym(3), 11, even_only=False)
    assert c_open_10_3[0] == 0 and c_open_11_3[0] == sp.Rational(-1, 240)
    print(f"  ✓ Open superstring A_open critical dimension: rho_(3,0)(D=10) = 0, rho_(3,0)(D=11) = {c_open_11_3[0]} < 0")

    # 1e. D=4 graviton helicity Jacobi P_{J'-4}^{(0,8)}(x) verification
    # Show every even Legendre P_J^{(4)}(x) expands strictly positively in P_k^{(0,8)}(x)
    legendre_to_jacobi = {}
    for J in [0, 2, 4, 6, 8]:
        PJ = gegenbauer_P_sym(J, 4, X_SYM)
        jc = decompose_jacobi_sym(PJ, 0, 8, max_k=J)
        assert all(v > 0 for v in jc.values()), f"Non-positive Jacobi coeff for P_{J}^(4)"
        legendre_to_jacobi[f"P_{J}^(4)"] = {f"J_comp={k+4}": str(v) for k, v in jc.items()}
    for n in range(1, 6):
        jc_vs = decompose_jacobi_sym(residue_vs_sym(n), 0, 8)
        assert all(v > 0 for v in jc_vs.values())
    print("  ✓ D=4 supermultiplet/helicity check: P_J^(4) -> P_{J'-4}^{(0,8)} strictly positive for J=0,2,4,6,8!")

    return {
        "vs_wilson_50d_contour_verified": vs_wilson_check,
        "vs_exact_D10_n1_to_5": vs_sample_D10,
        "vs_positivity_D4_to_14": vs_min_by_D,
        "vs_scalar_critical_dim": {
            "D_crit_scalar": 23,
            "zero_at": {"D": 23, "n": 4, "J": 4, "rho": "0"},
            "first_negative": {"D": 24, "n": 4, "J": 4, "rho": str(c_vs_24_4[4])},
        },
        "open_superstring_critical_dim": {
            "D_crit": 10,
            "zero_at": {"D": 10, "n": 3, "J": 0, "rho": "0"},
            "first_negative": {"D": 11, "n": 3, "J": 0, "rho": str(c_open_11_3[0])},
        },
        "d4_legendre_to_helicity_jacobi": legendre_to_jacobi,
    }


def sweep_satellites_and_hypergeometric() -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """
    Sweep Family C (satellite combinations) and Family A (closed hypergeometric HVS / HVS-sq),
    verify unitarity up to n=25..35, and compute exact 50-digit EFT coordinates.
    """
    print("[2/5] Sweeping Family C (satellites) and Family A (closed hypergeometric)...")
    fk_wilsons = wilson_satellite_fk_mp(45)
    vs_w = fk_wilsons[0]
    f1_w = fk_wilsons[1]
    f2_w = fk_wilsons[2]

    models: List[Dict[str, Any]] = []

    # 1. Benchmark Virasoro-Shapiro (M_s = 1)
    models.append(
        format_wilson_entry(
            model_id="VS_M1",
            family="Benchmark",
            label="Type II Virasoro-Shapiro (M_s = 1)",
            wilson=vs_w,
            has_graviton_pole=True,
            superconvergent=True,
            crossing_symmetric=True,
            dimension_valid_up_to=10,
            parameters={"M_s": 1.0},
            unitarity_status="unitary_proven_D_le_10",
            notes="Scalar Gegenbauer holds up to D<=23; full superstring critical dim D<=10.",
        )
    )

    # 2. Rescaled Virasoro-Shapiro curve M_s > 1 (all valid UV completions with gap >= 1)
    for M_str in ["1.05", "1.1", "1.25", "1.5", "2.0", "3.0"]:
        M = mp.mpf(M_str)
        w_scaled = {
            "g0": vs_w["g0"] / (M**6),
            "g2": vs_w["g2"] / (M**10),
            "g3": vs_w["g3"] / (M**12),
            "g4": vs_w["g4"] / (M**14),
            "g5": vs_w["g5"] / (M**16),
            "g6": vs_w["g6"] / (M**18),
            "g6p": vs_w["g6p"] / (M**18),
        }
        models.append(
            format_wilson_entry(
                model_id=f"VS_M{M_str.replace('.', 'p')}",
                family="Benchmark_Rescaled",
                label=f"Rescaled Virasoro-Shapiro (M_s = {M_str})",
                wilson=w_scaled,
                has_graviton_pole=True,
                superconvergent=True,
                crossing_symmetric=True,
                dimension_valid_up_to=10,
                parameters={"M_s": float(M)},
                unitarity_status="unitary_proven_D_le_10",
                notes="Rescaling M_s -> inf sends all Wilson coeffs -> 0+ while keeping 8piG=1.",
            )
        )

    # 3. Family C1: Proven-unitary satellite f_sat1(eps) = f_VS + eps * f^(1)
    # Check exact eps window up to n=35 for D=4, 5, 6, 10
    sat1_windows: Dict[str, Any] = {}
    for D_val in [4, 5, 6, 10]:
        eps_min_exact = sp.Rational(-3, 2 * (D_val - 2))
        # Verify numerically at both endpoints eps = eps_min_exact and eps = 1 up to n=35
        for tag, eps_mp in [("min", mp.mpf(int(eps_min_exact.p)) / int(eps_min_exact.q)), ("max", mp.mpf(1))]:
            for n in range(1, 36):
                p0 = residue_fk_mp(n, 0)
                p1 = residue_fk_mp(n, 1)
                ptot = [p0[i] + eps_mp * p1[i] for i in range(len(p0))]
                cs = decompose_gegenbauer_mp(ptot, D_val, even_only=True)
                min_c = min(cs.values())
                assert min_c >= -mp.mpf("1e-45"), f"sat1 failed at D={D_val}, eps={tag}, n={n}: min={min_c}"
        sat1_windows[f"D={D_val}"] = {
            "eps_min_exact": str(eps_min_exact),
            "eps_min_float": float(eps_min_exact),
            "eps_max_exact": "1",
            "eps_max_float": 1.0,
            "verified_up_to_n": 35,
            "analytic_proof_range": "[0, 1] proven for ALL n>=1, D<=10 via exact factorization + Gegenbauer dilatation + Gasper",
        }
    print("  ✓ Family C1 f_VS + eps*f^(1) verified unitary on [-3/(2(D-2)), 1] up to n=35 for D=4,5,6,10!")

    # Add key points of Family C1 to unitarity map
    c1_points = [
        ("C1_eps_neg3over4_D4", sp.Rational(-3, 4), 4, "unitary_verified_n35_D4", "Upper-g0 endpoint in D=4 (eps=-3/4)"),
        ("C1_eps_neg3over8_D6", sp.Rational(-3, 8), 6, "unitary_verified_n35_D6", "Upper-g0 endpoint in D=6 (eps=-3/8)"),
        ("C1_eps_neg3over16_D10", sp.Rational(-3, 16), 10, "unitary_verified_n35_D10", "Upper-g0 endpoint in D=10 (eps=-3/16)"),
        ("C1_eps_0p25", sp.Rational(1, 4), 10, "unitary_proven_D_le_10", "Proven unitary interior point (eps=1/4)"),
        ("C1_eps_0p5", sp.Rational(1, 2), 10, "unitary_proven_D_le_10", "Proven unitary interior point (eps=1/2)"),
        ("C1_eps_0p75", sp.Rational(3, 4), 10, "unitary_proven_D_le_10", "Proven unitary interior point (eps=3/4)"),
        ("C1_eps_1p0_D10crit", sp.Rational(1, 1), 10, "unitary_proven_D_le_10", "Proven unitary endpoint (eps=1); exact scalar critical dim D<=10!"),
    ]
    for mid, eps_q, d_max, status, note in c1_points:
        eps_mp = mp.mpf(int(eps_q.p)) / int(eps_q.q)
        w = {k: vs_w[k] + eps_mp * f1_w[k] for k in vs_w}
        models.append(
            format_wilson_entry(
                model_id=mid,
                family="Family_C1_Satellite_k1",
                label=f"Satellite VS: f_VS + ({eps_q})*f^(1)",
                wilson=w,
                has_graviton_pole=True,
                superconvergent=True,
                crossing_symmetric=True,
                dimension_valid_up_to=d_max,
                parameters={"eps1": float(eps_q), "eps1_exact": str(eps_q)},
                unitarity_status=status,
                notes=note,
            )
        )

    # 4. Family C2: k=2 satellite f_VS + eps2 * f^(2) — find exact window up to n=25
    sat2_windows: Dict[str, Any] = {}
    for D_val in [4, 6, 10]:
        emin, emax = -mp.inf, mp.inf
        min_loc, max_loc = (0, 0), (0, 0)
        for n in range(2, 26):
            c0 = decompose_gegenbauer_mp(residue_fk_mp(n, 0), D_val, even_only=True)
            c2 = decompose_gegenbauer_mp(residue_fk_mp(n, 2), D_val, even_only=True)
            for J in range(0, 2 * n - 1, 2):
                a, b = c0[J], c2[J]
                if b > mp.mpf("1e-50"):
                    bnd = -a / b
                    if bnd > emin:
                        emin, min_loc = bnd, (n, J)
                elif b < -mp.mpf("1e-50"):
                    bnd = -a / b
                    if bnd < emax:
                        emax, max_loc = bnd, (n, J)
        sat2_windows[f"D={D_val}"] = {
            "eps2_min": float(emin),
            "min_binding": {"n": min_loc[0], "J": min_loc[1]},
            "eps2_max": float(emax),
            "max_binding": {"n": max_loc[0], "J": max_loc[1]},
            "verified_up_to_n": 25,
        }
    # Add C2 endpoints for D=4 and D=10
    for mid, eps2_q, d_max in [
        ("C2_eps2_neg0p25_D4", sp.Rational(-1, 4), 4),
        ("C2_eps2_pos0p5_D4", sp.Rational(1, 2), 4),
        ("C2_eps2_neg0p025_D10", sp.Rational(-1, 40), 10),
        ("C2_eps2_pos0p025_D10", sp.Rational(1, 40), 10),
    ]:
        e2 = mp.mpf(int(eps2_q.p)) / int(eps2_q.q)
        # verify up to n=25
        for n in range(1, 26):
            p0 = residue_fk_mp(n, 0)
            p2 = residue_fk_mp(n, 2)
            cs = decompose_gegenbauer_mp([p0[i] + e2 * p2[i] for i in range(len(p0))], d_max, even_only=True)
            assert min(cs.values()) >= -mp.mpf("1e-45")
        w = {k: vs_w[k] + e2 * f2_w[k] for k in vs_w}
        models.append(
            format_wilson_entry(
                model_id=mid,
                family="Family_C2_Satellite_k2",
                label=f"Satellite VS: f_VS + ({eps2_q})*f^(2)",
                wilson=w,
                has_graviton_pole=True,
                superconvergent=True,
                crossing_symmetric=True,
                dimension_valid_up_to=d_max,
                parameters={"eps2": float(eps2_q), "eps2_exact": str(eps2_q)},
                unitarity_status=f"unitary_verified_n25_D{d_max}",
            )
        )

    # 5. Family C3: Multi-satellite corner (eps1 = 1, eps2 = max allowed at eps1=1 in D=4 and D=10)
    for D_val, eps2_q in [(4, sp.Rational(1, 2)), (10, sp.Rational(1, 10))]:
        e1, e2 = mp.mpf(1), mp.mpf(int(eps2_q.p)) / int(eps2_q.q)
        ok = True
        for n in range(1, 22):
            p0, p1, p2 = residue_fk_mp(n, 0), residue_fk_mp(n, 1), residue_fk_mp(n, 2)
            cs = decompose_gegenbauer_mp([p0[i] + e1 * p1[i] + e2 * p2[i] for i in range(len(p0))], D_val, even_only=True)
            if min(cs.values()) < -mp.mpf("1e-45"):
                ok = False
                break
        if ok:
            w = {k: vs_w[k] + e1 * f1_w[k] + e2 * f2_w[k] for k in vs_w}
            models.append(
                format_wilson_entry(
                    model_id=f"C3_eps1_1_eps2_{str(eps2_q).replace('/', 'over')}_D{D_val}",
                    family="Family_C3_MultiSatellite",
                    label=f"Multi-satellite: f_VS + f^(1) + ({eps2_q})*f^(2)",
                    wilson=w,
                    has_graviton_pole=True,
                    superconvergent=True,
                    crossing_symmetric=True,
                    dimension_valid_up_to=D_val,
                    parameters={"eps1": 1.0, "eps2": float(eps2_q)},
                    unitarity_status=f"unitary_verified_n21_D{D_val}",
                    notes="Pushes g0 even further below f_sat1(eps=1) while preserving crossing & o(s^-2) Regge bound.",
                )
            )

    # 6. Family A2 & A3: Closed-string Hypergeometric VS f_HVS(r) and f_HVS-sq(r)
    hvs_configs = [
        ("A2_HVS_r0_D4", 1, mp.mpf(0), 4),
        ("A2_HVS_r1_D4", 1, mp.mpf(1), 4),
        ("A2_HVS_r4_D10", 1, mp.mpf(4), 10),
        ("A2_HVS_r10_D10", 1, mp.mpf(10), 10),
        ("A3_HVSsq_r0_D4", 2, mp.mpf(0), 4),
        ("A3_HVSsq_r1_D10", 2, mp.mpf(1), 10),
        ("A3_HVSsq_r3_D10", 2, mp.mpf(3), 10),
    ]
    for mid, power, r_val, d_max in hvs_configs:
        for n in range(1, 21):
            p = residue_closed_hvs_mp(n, r_val, eta=1, power=power)
            cs = decompose_gegenbauer_mp(p, d_max, even_only=True)
            assert min(cs.values()) >= -mp.mpf("1e-45"), f"{mid} failed at n={n}"
        # Compute 50-digit Wilson coeffs by summing k=0..45 (series converges super-exponentially!)
        w = {key: mp.mpf(0) for key in vs_w}
        for k in range(46):
            wt = mp.mpf(1) / (rf_mp(1 + r_val, k) ** power)
            for key in vs_w:
                w[key] += wt * fk_wilsons[k][key]
        # Verify truncation error < 1e-55
        tail_est = abs(fk_wilsons[45]["g0"] / (rf_mp(1 + r_val, 45) ** power))
        assert tail_est < mp.mpf("1e-55"), f"HVS tail too large: {tail_est}"
        fam = "Family_A2_Closed_HVS" if power == 1 else "Family_A3_Closed_HVS_sq"
        models.append(
            format_wilson_entry(
                model_id=mid,
                family=fam,
                label=f"Closed Hypergeometric VS (p={power}, r={float(r_val):g})",
                wilson=w,
                has_graviton_pole=True,
                superconvergent=True,
                crossing_symmetric=True,
                dimension_valid_up_to=d_max,
                parameters={"r": float(r_val), "pochhammer_power": power, "eta": 1},
                unitarity_status=f"unitary_verified_n20_D{d_max}",
                notes="S3-symmetric, local graviton pole, polynomial residues, O(s^{2t-2}) Regge bound.",
            )
        )
    print("  ✓ Family A2 (Closed HVS) & A3 (Closed HVS-sq) unitary points verified & Wilson coeffs computed to 50 digits!")

    # 7. Family D: Physical 1-loop massive box & extremal dispersion-relation vertices
    for D_val in [4, 5, 6]:
        box_rat = wilson_massive_box_exact(D_val)
        box_mp = {k: mp.mpf(int(v.p)) / int(v.q) for k, v in box_rat.items()}
        models.append(
            format_wilson_entry(
                model_id=f"D_MassiveBox_1loop_D{D_val}",
                family="Family_D_1Loop_MassiveBox",
                label=f"1-Loop Massive Supermultiplet Box (D={D_val}, m=1/2, M=1)",
                wilson=box_mp,
                has_graviton_pole=False,
                superconvergent=False,
                crossing_symmetric=True,
                dimension_valid_up_to=D_val,
                parameters={"D": D_val, "mass": 0.5, "threshold": 1.0, "normalized_g0": 1.0},
                unitarity_status="unitary_1loop_B0_only",
                notes="Exact rational ratios g_k/g_0 (normalized to g0=1). Decays as O(s^{-1} ln s) at fixed t<0: satisfies B0/gravity-independent bounds, NOT B_{-2} superconvergence.",
            )
        )

    # Extremal spectral atoms (projective ratios g_k/g_0 for single-mass m=1 spectra)
    # Pure spin-0 atom at m=1: g0=2, g2=1, g3=3, g4=1/2, g5=5/2 (normalized to g0=1)
    spin0_w = {
        "g0": mp.mpf(1),
        "g2": mp.mpf("0.5"),
        "g3": mp.mpf("1.5"),
        "g4": mp.mpf("0.25"),
        "g5": mp.mpf("1.25"),
    }
    models.append(
        format_wilson_entry(
            model_id="D_Extremal_Spin0_Atom",
            family="Family_D_Extremal_Spectral_Atom",
            label="Pure Spin-0 Spectral Atom (m=1, J=0; normalized g0=1)",
            wilson=spin0_w,
            has_graviton_pole=False,
            superconvergent=False,
            crossing_symmetric=False,
            dimension_valid_up_to=None,
            parameters={"m": 1.0, "J": 0, "normalized_g0": 1.0},
            unitarity_status="spectral_atom_non_crossing",
            notes="Upper projective corner (g2/g0=1/2, g3/g0=3/2, g4/g0=1/4, g5/g0=5/4). Violates X1=0 alone; approached by spin-0 at m=1 + high-spin balancing at m->inf.",
        )
    )

    # Minimal X1-balanced spin-(0,2) spectrum at m=1: 2<v1>=1 => g2/g0=1/2, g3/g0=1, g4/g0=1/4, g5/g0=1
    spin02_w = {
        "g0": mp.mpf(1),
        "g2": mp.mpf("0.5"),
        "g3": mp.mpf("1.0"),
        "g4": mp.mpf("0.25"),
        "g5": mp.mpf("1.0"),
    }
    models.append(
        format_wilson_entry(
            model_id="D_Extremal_X1Balanced_Spin02",
            family="Family_D_Extremal_Spectral_Atom",
            label="X1-Balanced Spin-(0,2) Spectrum at m=1 (normalized g0=1)",
            wilson=spin02_w,
            has_graviton_pole=False,
            superconvergent=False,
            crossing_symmetric=False,
            dimension_valid_up_to=None,
            parameters={"m": 1.0, "spins": [0, 2], "w2_formula": "(D-2)/(8(D-1))", "normalized_g0": 1.0},
            unitarity_status="spectral_atom_X1_balanced",
            notes="Satisfies first crossing null constraint X1=0 at single mass m=1; yields universal (g2/g0, g3/g0, g4/g0, g5/g0) = (1/2, 1, 1/4, 1) independent of D.",
        )
    )

    print("  ✓ Family D (1-loop massive box & extremal spectral atoms) computed!")

    summary_windows = {
        "family_C1_sat1_windows": sat1_windows,
        "family_C2_sat2_windows": sat2_windows,
    }
    return models, summary_windows


def build_all_nogo_witnesses() -> List[Dict[str, Any]]:
    """
    Generate and verify a comprehensive suite of exact rational Lean-4-ready
    unitarity no-go counterexample witnesses across all deformation families.
    """
    print("[3/5] Constructing & verifying exact rational Lean-4 no-go witnesses...")
    witnesses: List[Dict[str, Any]] = []

    # W1: Open Superstring Critical Dimension D >= 11 (n=3, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W01_OpenSuperstring_D11_n3_J0",
            family="Benchmark_OpenSuperstring",
            theorem_statement="Open superstring A_open(s,t) = -Gamma(-s)Gamma(-t)/Gamma(1-s-t) violates partial-wave unitarity in D=11 at level n=3, spin J=0: rho_{3,0}^{(11)} = -1/240 < 0 (general formula: (10-D)/(24(D-1))).",
            D_val=11,
            n=3,
            target_J=0,
            parameter={"amplitude": "A_open", "critical_D": 10},
            poly_x=residue_open_sym(3),
            even_only=False,
            lean_proof_hint="Expand R_3(x) = (9/24)*x^2 - 1/24 = (1/6)*((9/4)*x^2 - 1/4) in D=11 Gegenbauer P_0^(11)=1, P_2^(11)=(10x^2-1)/9: R_3(x) = (-1/240)*P_0^(11) + (27/80)*P_2^(11). Prove by ring + norm_num.",
        )
    )

    # W2: Closed Superstring Scalar-Channel Critical Dimension D >= 24 (n=4, J=4)
    witnesses.append(
        build_nogo_witness(
            witness_id="W02_ClosedVS_Scalar_D24_n4_J4",
            family="Benchmark_ClosedVS_Scalar",
            theorem_statement="Stripped Virasoro-Shapiro f_VS(s,t) violates D-dim scalar Gegenbauer unitarity in D=24 at level n=4, spin J=4: rho_{4,4}^{(24)} = -88/62775 < 0 (general formula: D(23-D)(D-2)/(18(D+1)(D+3)(D+7))).",
            D_val=24,
            n=4,
            target_J=4,
            parameter={"amplitude": "f_VS", "scalar_critical_D": 23},
            poly_x=residue_vs_sym(4),
            even_only=True,
            lean_proof_hint="Degree-6 even polynomial R_4(x) = (1/144)*x^2*(4x^2-1)^2. Match against P_0, P_2, P_4, P_6^(24) by ring + norm_num.",
        )
    )

    # W3: Closed Superstring Scalar-Channel D=25 at even simpler level n=3, J=2!
    witnesses.append(
        build_nogo_witness(
            witness_id="W03_ClosedVS_Scalar_D25_n3_J2",
            family="Benchmark_ClosedVS_Scalar",
            theorem_statement="Stripped Virasoro-Shapiro f_VS(s,t) violates D-dim scalar Gegenbauer unitarity in D=25 at level n=3, spin J=2: rho_{3,2}^{(25)} = -23/21504 < 0 (general formula: (24-D)(D-2)/(32(D-1)(D+3))).",
            D_val=25,
            n=3,
            target_J=2,
            parameter={"amplitude": "f_VS", "n3_critical_D": 24},
            poly_x=residue_vs_sym(3),
            even_only=True,
            lean_proof_hint="Degree-4 even polynomial R_3(x) = (1/36)*((9/4)*x^2 - 1/4)^2. Match against P_0,P_2,P_4^(25) by ring + norm_num.",
        )
    )

    # W4: Family C1 Satellite endpoint eps=1 has EXACT scalar critical dimension D <= 10 (fails D=11, n=3, J=0)!
    witnesses.append(
        build_nogo_witness(
            witness_id="W04_Sat1_eps1_D11_n3_J0",
            family="Family_C1_Satellite_k1",
            theorem_statement="Satellite-deformed Virasoro-Shapiro f_VS + f^(1) (proven unitary for D<=10) violates scalar Gegenbauer unitarity in D=11 at level n=3, spin J=0: rho_{3,0}^{(11)} = -47/92160 < 0.",
            D_val=11,
            n=3,
            target_J=0,
            parameter={"eps1": "1", "critical_D": 10},
            poly_x=sp.expand(residue_vs_sym(3) + residue_fk_sym(3, 1)),
            even_only=True,
            lean_proof_hint="Degree-4 even polynomial R_3(x; eps=1) = (1/36)*((9/4)*x^2 - 1/4)*((9/16)*x^2 + 23/16). Match in D=11 Gegenbauer by ring + norm_num.",
        )
    )

    # W5: Family C1 Satellite lower-bound violation in D=10: eps = -1/4 < -3/16 (n=2, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W05_Sat1_D10_eps_neg1over4_n2_J0",
            family="Family_C1_Satellite_k1",
            theorem_statement="Satellite deformation f_VS + eps*f^(1) in D=10 violates unitarity for all eps < -3/16 at (n=2, J=0): rho_{2,0}^{(10)}(eps) = (16*eps + 3)/108. At eps = -1/4, rho_{2,0}^{(10)} = -1/108 < 0.",
            D_val=10,
            n=2,
            target_J=0,
            parameter={"eps1": "-1/4", "threshold": "-3/16"},
            poly_x=sp.expand(residue_vs_sym(2) + sp.Rational(-1, 4) * residue_fk_sym(2, 1)),
            even_only=True,
            lean_proof_hint="Degree-2 polynomial R_2(x; -1/4) = (7/24)*x^2 - 1/24. In D=10, P_2^(10)=(9x^2-1)/8, giving rho_0 = -1/108 < 0. Immediate 3-line Lean proof!",
        )
    )

    # W6: Family C1 Satellite lower-bound violation in D=4: eps = -1 < -3/4 (n=2, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W06_Sat1_D4_eps_neg1_n2_J0",
            family="Family_C1_Satellite_k1",
            theorem_statement="Satellite deformation f_VS + eps*f^(1) in D=4 violates unitarity for all eps < -3/4 at (n=2, J=0): rho_{2,0}^{(4)}(eps) = (4*eps + 3)/36. At eps = -1, rho_{2,0}^{(4)} = -1/36 < 0.",
            D_val=4,
            n=2,
            target_J=0,
            parameter={"eps1": "-1", "threshold": "-3/4"},
            poly_x=sp.expand(residue_vs_sym(2) - residue_fk_sym(2, 1)),
            even_only=True,
            lean_proof_hint="Degree-2 polynomial R_2(x; -1) = (5/12)*x^2 - 1/6. In D=4 (Legendre P_2=(3x^2-1)/2), rho_0 = -1/36 < 0.",
        )
    )

    # W7: Family C1 Satellite upper-bound violation in ANY D (e.g. D=4 and D=10): eps = 3/2 > 1 (n=3, J=4)
    witnesses.append(
        build_nogo_witness(
            witness_id="W07_Sat1_D10_eps_3over2_n3_J4",
            family="Family_C1_Satellite_k1",
            theorem_statement="Satellite deformation f_VS + eps*f^(1) violates unitarity in EVERY dimension D>=4 for eps > 1 on the leading Regge trajectory J=2n-2 (factor 1 - eps*n/(n+1) < 0 for n > 1/(eps-1)). At eps=3/2, D=10, (n=3, J=4): rho_{3,4}^{(10)} = -45/4576 < 0.",
            D_val=10,
            n=3,
            target_J=4,
            parameter={"eps1": "3/2", "threshold": "1"},
            poly_x=sp.expand(residue_vs_sym(3) + sp.Rational(3, 2) * residue_fk_sym(3, 1)),
            even_only=True,
            lean_proof_hint="Leading x^4 coefficient of R_3(x; 3/2) is negative: (9/16)*(1 - (3/2)*(3/4))/36 < 0, forcing rho_{3,4}^{(D)} < 0 in EVERY D >= 3!",
        )
    )

    # W8: Family C2 Satellite k=2 violation in D=10 at eps2 = 1/10 (n=4, J=0) and eps2 = -1/10 (n=3, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W08_Sat2_D10_eps2_neg1over10_n3_J0",
            family="Family_C2_Satellite_k2",
            theorem_statement="Second satellite deformation f_VS + eps2*f^(2) in D=10 violates unitarity at (n=3, J=0) for eps2 = -1/10: rho_{3,0}^{(10)} = -299/39600 < 0.",
            D_val=10,
            n=3,
            target_J=0,
            parameter={"eps2": "-1/10"},
            poly_x=sp.expand(residue_vs_sym(3) + sp.Rational(-1, 10) * residue_fk_sym(3, 2)),
            even_only=True,
            lean_proof_hint="Degree-4 even polynomial in D=10 Gegenbauer basis; verify by ring + norm_num.",
        )
    )

    # W9: Family A1 Open Cheung-Remmen Hypergeometric in D=10, r=4 (n=3, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W09_OpenCR_D10_r4_n3_J0",
            family="Family_A1_Open_CheungRemmen",
            theorem_statement="Open-string Cheung-Remmen hypergeometric amplitude A_CR(s,t; r) violates unitarity in D=10 for ALL r > 3 at (n=3, J=0): rho_{3,0}^{(10)}(r) = -r(r-3)/(2(r+1)(r+2)(r+3)). At r=4, rho_{3,0}^{(10)} = -1/105 < 0.",
            D_val=10,
            n=3,
            target_J=0,
            parameter={"r": "4", "threshold_n3": "3"},
            poly_x=residue_open_cr_sym(3, sp.Rational(4)),
            even_only=False,
            lean_proof_hint="Degree-2 polynomial in x expanded in D=10 Gegenbauer P_0, P_1, P_2^(10). rho_0 = -1/105 < 0.",
        )
    )

    # W10: Family A1 Open Cheung-Remmen in D=10, r=2 (n=4, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W10_OpenCR_D10_r2_n4_J0",
            family="Family_A1_Open_CheungRemmen",
            theorem_statement="Open-string Cheung-Remmen hypergeometric amplitude A_CR(s,t; r=2) violates unitarity in D=10 at (n=4, J=0): rho_{4,0}^{(10)} = -1/540 < 0.",
            D_val=10,
            n=4,
            target_J=0,
            parameter={"r": "2"},
            poly_x=residue_open_cr_sym(4, sp.Rational(2)),
            even_only=False,
            lean_proof_hint="Degree-3 polynomial in x expanded in D=10 Gegenbauer P_0..P_3^(10). rho_0 = -1/540 < 0.",
        )
    )

    # W11: Family A2 Closed Hypergeometric VS (eta=-1) in D=10, r=1 (n=2, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W11_ClosedHVS_etaNeg1_D10_r1_n2_J0",
            family="Family_A2_Closed_HVS",
            theorem_statement="Alternating-sign closed hypergeometric Virasoro-Shapiro f_HVS(s,t; r=1, eta=-1) violates unitarity in D=10 at (n=2, J=0): rho_{2,0}^{(10)} = -95/1296 < 0.",
            D_val=10,
            n=2,
            target_J=0,
            parameter={"r": "1", "eta": -1, "power": 1},
            poly_x=residue_closed_hvs_sym(2, sp.Rational(1), eta=-1, power=1),
            even_only=True,
            lean_proof_hint="Degree-2 even polynomial in D=10 Gegenbauer basis; immediate 3-line Lean proof!",
        )
    )

    # W12: Family A2 Closed Hypergeometric VS (eta=+1) in D=10, r=1 (n=5, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W12_ClosedHVS_etaPos1_D10_r1_n5_J0",
            family="Family_A2_Closed_HVS",
            theorem_statement="Closed hypergeometric Virasoro-Shapiro f_HVS(s,t; r=1, eta=+1) violates unitarity in D=10 at (n=5, J=0): rho_{5,0}^{(10)} = -2170243189/6725182464000 < 0 (while remaining unitary in D=4).",
            D_val=10,
            n=5,
            target_J=0,
            parameter={"r": "1", "eta": 1, "power": 1},
            poly_x=residue_closed_hvs_sym(5, sp.Rational(1), eta=1, power=1),
            even_only=True,
            lean_proof_hint="Degree-8 even polynomial in D=10 Gegenbauer basis; exact rational rho_{5,0}^{(10)} < 0.",
        )
    )

    # W13: Family A3 Closed Squared-Pochhammer HVS-sq in D=10, r=0 (n=4, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W13_ClosedHVSsq_D10_r0_n4_J0",
            family="Family_A3_Closed_HVS_sq",
            theorem_statement="Squared-Pochhammer closed hypergeometric Virasoro-Shapiro f_HVS-sq(s,t; r=0) violates unitarity in D=10 at (n=4, J=0): rho_{4,0}^{(10)} = -1141969/1494484992 < 0 (while remaining unitary in D=4).",
            D_val=10,
            n=4,
            target_J=0,
            parameter={"r": "0", "eta": 1, "power": 2},
            poly_x=residue_closed_hvs_sym(4, sp.Rational(0), eta=1, power=2),
            even_only=True,
            lean_proof_hint="Degree-6 even polynomial in D=10 Gegenbauer basis; exact rational rho_{4,0}^{(10)} < 0.",
        )
    )

    # W14: Family B1 Closed Symmetrized Coon Double-Copy in D=10, q=1/2 (n=2, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W14_ClosedCoon_B1_D10_q1over2_n2_J0",
            family="Family_B1_ClosedCoon_DoubleCopy",
            theorem_statement="Closed-string symmetrized Coon double-copy (Family B1) violates unitarity in D=10 for all 0 < q < (sqrt(7)-1)/2 at (n=2, J=0): rho_{2,0}^{(10)}(q) = -(q^2+q-3)(2q^2+2q-3)/(9(q+1)^2). At q=1/2, rho_{2,0}^{(10)} = -1/6 < 0.",
            D_val=10,
            n=2,
            target_J=0,
            parameter={"q": "1/2"},
            poly_x=residue_coon_closed_b1_sym(2, sp.Rational(1, 2)),
            even_only=True,
            lean_proof_hint="Degree-2 even polynomial R_2(x; 1/2) = (1/16)*x^2 - 25/144. In D=10, rho_0 = -1/6 < 0. Immediate 3-line Lean proof!",
        )
    )

    # W15: Family B1 Closed Symmetrized Coon Double-Copy in D=4, q=1/2 (n=2, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W15_ClosedCoon_B1_D4_q1over2_n2_J0",
            family="Family_B1_ClosedCoon_DoubleCopy",
            theorem_statement="Closed-string symmetrized Coon double-copy (Family B1) violates unitarity even in D=4 at q=1/2, (n=2, J=0): rho_{2,0}^{(4)} = -11/72 < 0.",
            D_val=4,
            n=2,
            target_J=0,
            parameter={"q": "1/2"},
            poly_x=residue_coon_closed_b1_sym(2, sp.Rational(1, 2)),
            even_only=True,
            lean_proof_hint="Degree-2 even polynomial in D=4 Legendre basis P_0=1, P_2=(3x^2-1)/2: rho_0 = -11/72 < 0.",
        )
    )

    # W16: Family B2 Closed Symmetric-Root Logarithmic Coon in D=10, q=1/3 (n=2, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W16_ClosedCoon_B2_D10_q1over3_n2_J0",
            family="Family_B2_ClosedCoon_SymRoot",
            theorem_statement="Closed-string symmetric-root logarithmic Coon (Family B2) violates unitarity in D=10 for ALL 0 < q < 1/2 at (n=2, J=0): rho_{2,0}^{(10)}(q) = -(q-2)(2q-1)/(9(q+1)^2). At q=1/3, rho_{2,0}^{(10)} = -5/144 < 0.",
            D_val=10,
            n=2,
            target_J=0,
            parameter={"q": "1/3", "threshold_n2": "1/2"},
            poly_x=residue_coon_closed_b2_sym(2, sp.Rational(1, 3)),
            even_only=True,
            lean_proof_hint="Degree-2 even polynomial R_2(x; 1/3) = (1/4)*x^2 - 1/16. In D=10, rho_0 = -5/144 < 0. Immediate 3-line Lean proof!",
        )
    )

    # W17: Family B2 Closed Symmetric-Root Logarithmic Coon in D=10, q=1/2 (n=3, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W17_ClosedCoon_B2_D10_q1over2_n3_J0",
            family="Family_B2_ClosedCoon_SymRoot",
            theorem_statement="Even at the n=2 threshold q=1/2, Family B2 violates unitarity in D=10 at the very next level (n=3, J=0): rho_{3,0}^{(10)} = -271/174636 < 0.",
            D_val=10,
            n=3,
            target_J=0,
            parameter={"q": "1/2"},
            poly_x=residue_coon_closed_b2_sym(3, sp.Rational(1, 2)),
            even_only=True,
            lean_proof_hint="Degree-4 even polynomial in D=10 Gegenbauer basis; exact rational rho_{3,0}^{(10)} < 0.",
        )
    )

    # W18: Family B3 Open-String Coon in D=10, q=9/10 (n=3, J=0) — Infinitesimal Coon No-Go in D=10!
    witnesses.append(
        build_nogo_witness(
            witness_id="W18_OpenCoon_D10_q9over10_n3_J0",
            family="Family_B3_OpenCoon",
            theorem_statement="In D=10, the open-string Coon amplitude violates unitarity for ALL q in (0.8711, 1) at (n=3, J=0): rho_{3,0}^{(10)}(q) = (q-1)(5q^6+15q^5+30q^4+22q^3-27q-18)/(18(q+1)(q^2+q+1)) < 0. Any infinitesimal q-deformation of the 10D open superstring immediately introduces a ghost! At q=9/10, rho_{3,0}^{(10)} = -109679/20596000 < 0.",
            D_val=10,
            n=3,
            target_J=0,
            parameter={"q": "9/10", "infinitesimal_nogo_interval": "(0.87107..., 1)"},
            poly_x=residue_coon_open_sym(3, sp.Rational(9, 10)),
            even_only=False,
            lean_proof_hint="Degree-2 polynomial in x expanded in D=10 Gegenbauer P_0, P_1, P_2^(10). Exact rational rho_{3,0}^{(10)} < 0 by ring + norm_num.",
        )
    )

    # W19: Family B3 Open-String Coon in D=10, q=19/20 (n=3, J=0)
    witnesses.append(
        build_nogo_witness(
            witness_id="W19_OpenCoon_D10_q19over20_n3_J0",
            family="Family_B3_OpenCoon",
            theorem_statement="Open-string Coon amplitude at q=19/20 in D=10 violates unitarity at (n=3, J=0): rho_{3,0}^{(10)} = -191099021/25631424000 < 0.",
            D_val=10,
            n=3,
            target_J=0,
            parameter={"q": "19/20"},
            poly_x=residue_coon_open_sym(3, sp.Rational(19, 20)),
            even_only=False,
            lean_proof_hint="Degree-2 polynomial in x expanded in D=10 Gegenbauer P_0, P_1, P_2^(10).",
        )
    )

    print(f"  ✓ Constructed & cross-verified {len(witnesses)} exact rational Lean-4 no-go witnesses!")
    return witnesses


def run_all() -> None:
    bench = run_benchmark_validation()
    models, windows = sweep_satellites_and_hypergeometric()
    witnesses = build_all_nogo_witnesses()

    # Export results/track2_unitarity_map.json
    print("[4/5] Exporting results/track2_unitarity_map.json...")
    unitarity_map = {
        "metadata": {
            "description": "Exact 50-digit EFT Wilson coefficients (g0, g2, g3, g4, g5, g6, g6p) of Virasoro-Shapiro and Track 2 unitary deformations / extremal models.",
            "conventions": {
                "kinematics": "s + t + u = 0, mass gap M = 1, 8*pi*G = 1",
                "invariants": "sigma_2 = s^2 + t^2 + u^2 = 2(s^2 + st + t^2), sigma_3 = stu",
                "expansion": "f(s,t) = 1/(stu) + g0 + g2*sigma_2 + g3*sigma_3 + g4*sigma_2^2 + g5*sigma_2*sigma_3 + g6*sigma_2^3 + g6p*sigma_3^2 + ...",
                "gegenbauer": "P_J^{(D)}(x) = C_J^{(alpha)}(x) / C_J^{(alpha)}(1), alpha = (D-3)/2, P_J^{(D)}(1) = 1",
            },
        },
        "benchmark_validation": bench,
        "deformation_windows": windows,
        "models": models,
    }
    map_path = RESULTS_DIR / "track2_unitarity_map.json"
    with open(map_path, "w", encoding="utf-8") as f:
        json.dump(unitarity_map, f, indent=2)

    # Export results/track2_nogo_witnesses.json
    print("[5/5] Exporting results/track2_nogo_witnesses.json...")
    nogo_payload = {
        "metadata": {
            "description": "Exact rational partial-wave unitarity counterexample witnesses (rho_{n,J}^{(D)} < 0) formatted for zero-sorry Lean 4 formalization.",
            "gegenbauer_convention": "P_J^{(D)}(x) = C_J^{((D-3)/2)}(x) / C_J^{((D-3)/2)}(1), normalized so P_J^{(D)}(1) = 1.",
            "polynomial_convention": "residue_poly_x_coeffs[k] = [num, den] is the exact rational coefficient of x^k in R_n(x) = -Res_{s=m_n^2} f(s, t(x)).",
            "verification_guarantee": "Every witness was verified identically in Q[x] (sum_J rho_J * P_J^{(D)}(x) == R_n(x)) AND cross-checked against 60-digit mpmath to < 1e-45.",
            "total_witnesses": len(witnesses),
        },
        "witnesses": witnesses,
    }
    witness_path = RESULTS_DIR / "track2_nogo_witnesses.json"
    with open(witness_path, "w", encoding="utf-8") as f:
        json.dump(nogo_payload, f, indent=2)

    print("\n=== TRACK 2 SUMMARY ===")
    print(f"Wrote {map_path} ({len(models)} models)")
    print(f"Wrote {witness_path} ({len(witnesses)} exact rational witnesses)")
    print("\nKey EFT Coordinates (g0, g2, g3, g4, g5) & Ratios (g2/g0, g3/g0):")
    print(f"{'Model ID':36s} | {'g0':>9s} | {'g2':>9s} | {'g3':>9s} | {'g4':>9s} | {'g2/g0':>8s} | {'g3/g0':>8s}")
    print("-" * 105)
    for m in models:
        wf = m["wilson_float"]
        rf = m["ratios_float"]
        print(
            f"{m['model_id']:36s} | {wf['g0']:9.5f} | {wf['g2']:9.5f} | {wf['g3']:9.5f} | {wf['g4']:9.5f} | "
            f"{rf['g2_over_g0']:8.5f} | {rf['g3_over_g0']:8.5f}"
        )

    print("\nExact Rational No-Go Witnesses:")
    for w in witnesses:
        nc = w["negative_coeff"]
        print(
            f"  {w['witness_id']:40s}: D={w['D']:2d}, n={w['n']}, J={w['J']} -> rho = {nc['num']}/{nc['den']} ({nc['decimal']:.6e})"
        )


if __name__ == "__main__":
    run_all()
