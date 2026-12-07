#!/usr/bin/env python3
"""
Phase 3 — Door 1: Computational 5-Point Uniqueness Siege & K=3 Survivor Attack
==============================================================================

Independent high-precision (50-60 digit mpmath) and exact rational / finite-field
(SymPy / mod 2^61-1) computational siege covering:

  Mission 1 — Complete Independent Siege on Fable's K=3 Hidden-Zero Survivor
      f_K3(s,t; c) = f_VS(s,t) + c*(1+s)*(1+t)*(1+u)*V_{2,4}(s,t):
    1A. Exact residue formula R_n^{K3}(x; c), exact 50-digit Wilson coefficients
        (g0, g2, g3, g4, g5), and audit catch of the omitted (1+n) factor in
        theory/verify/verify_siege.py line 594.
    1B. High-n unitarity sweep (n = 1..80, ALL even spins J <= 2n-2) in
        D = 4, 5, 6, 10 using exact rational projection (n <= 18) + exact
        60-digit quadrature (Gauss-Legendre for even D=4,6,10; exact Chebyshev-U
        for odd D=5) + asymptotic leading-trajectory bound c <= 1.
    1C. Exact smallest-n double-copy sign change (n = 3, strictly smaller than
        Theorem D's general 2B-1 = 7 bound!) + fixed-angle n=4, n=5 and
        Theorem D n=7 witnesses for Lean 4.
    1D. Maximal-SUSY 6-point parabola test (g_3 = (1/2)*g_0^2) on f_K3
        (exact rational identity g_3 - g_0^2/2 = -c(c+502)/93312, zero zeta(3)!)
        AND across ALL 2-parameter subspaces of K=2 (dim 2) and K=3 (dim 4).

  Mission 2 — Computational 5-Point Factorization Siege & h_VS = M_4(g,g,g,X_1):
    2A. 5-Point Open-String Exact Linear Algebra Siege:
        - Open Superstring (MSS 2-component basis {F1, F2}): derive & verify to
          30+ digits all 5 exact rational 2x2 shift matrices T_1..T_5 in
          GL_2(Q(s)); prove by exact linear algebra over F_p (p = 2^61-1) and Q
          that across all non-negative shift boxes sum(a_i) <= 1, 2, 3 (up to
          224 parameters), D_5 symmetry + s_45=0 massless factorization leaves
          ONLY dim = 1 (pure undeformed open superstring)! Also extract the
          exact degree-2 Schlotterer-Stieberger D_5-intertwiner P_2(s).
        - Scalar Veneziano (u-variable 5-point satellite Z_5 + eps*I[P_sat]):
          construct the explicit cyclic, local, Regge-bounded 5-point amplitude
          with polynomial double residues at all (m, n) <= 3 that factorizes at
          s_45=0 onto B(-s,-t) + eps*B(1-s,1-t), and prove an exact level-(1,1)
          factorization / Cauchy-Schwarz obstruction at the extreme point
          eps = -1/2 (g_0^2 = 0 vs scalar-scalar double residue = -2 != 0).
    2B. 5-Point Closed-String KLT Bilinear Siege (INCLUDING Non-Symmetric L != R
        and Negative Shifts!):
        - Verify to 25+ digits the Universal KLT Shift Theorem across all 4 KLT
          orderings: G^{(a_L, a_R)}(s) = +/- T_{a_L}(s) G^{VS}(s) T_{a_R}(s)^T.
        - Test completely arbitrary (non-symmetric, non-PSD) matrices C_{a,b}
          across 4 shift boxes up to 21x21 = 441 variables (including signed
          shifts a_i in {-1,0,1} where f_sat1 lives at 4 points!): S_5 symmetry
          ALONE collapses every box to dim = 1 (pure undeformed M_5^{VS})!
        - Compute exact S_5 intertwiners of Sym^2(C^2) for degrees 0..3
          (non-scalar dims = 0, 0, 0, 1 — unique deg-3 R^4 intertwiner).
        - Reconcile exact scope with theorist-fable's theory/five_point.md
          Theorem 1 (convex multi-tension mixtures live outside fixed-tension
          Koba-Nielsen cohomology and pass all <=5-point tree tests).
    2C. Extraction & Theorem-B Classification of h_VS = M_4(g, g, g, X_1)
        (requested in theory/five_point.md §4):
        - Extract Res_{s_45=1} G^{VS}(s) to 35 digits from M_5^{VS}; confirm
          exact Rank-1 factorization onto h_VS(s,t,u) = -(st+tu+us)*
          Gamma(-s)Gamma(-t)Gamma(-u)/(Gamma(1+s)Gamma(1+t)Gamma(1+u))
          (s+t+u = 1).
        - Prove exact Theorem-B rational classification A_K^{(h)} for K = 0..6:
          dim A_K^{(h)} = floor((K+2)^2 / 4) = 1, 2, 4, 6, 9, 12, 16, spanned
          by W_{a,b}^{(1)} (1 <= a <= b <= min(2a-1, K+1)).
        - Compute exact level-1, 2, 3 mixed {gg->gg, gg->gX_1} Gram matrix
          couplings for f_sat1 and f_K3 against h_VS, W_{1,1}^{(1)}, W_{2,2}^{(1)}.

Outputs:
  - research/grav-smatrix-bootstrap/results/phase3_5pt_results.json
  - research/grav-smatrix-bootstrap/results/phase3_lean_witnesses.json
"""

from __future__ import annotations

import itertools
import json
import math
import random
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

ROOT = Path(__file__).resolve().parents[2]
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

X_SYM = sp.Symbol("x")
T_SYM = sp.Symbol("t")
C_SYM = sp.Symbol("c")
S_SYM = sp.Symbol("s")
PRIME = 2**61 - 1


# =============================================================================
# Shared Exact Rational & High-Precision Helpers
# =============================================================================

def inv_mod(x: int) -> int:
    return pow(x % PRIME, PRIME - 2, PRIME)


def nullspace_mod(rows: List[List[int]], ncols: int) -> Tuple[int, List[List[int]]]:
    """Exact Gaussian elimination over F_PRIME; returns (rank, nullspace basis)."""
    piv_row: Dict[int, List[int]] = {}
    piv_cols: List[int] = []
    for row in rows:
        r = row[:]
        for c in piv_cols:
            v = r[c]
            if v:
                pr = piv_row[c]
                for k in range(c, ncols):
                    r[k] = (r[k] - v * pr[k]) % PRIME
        pcol = next((c for c in range(ncols) if r[c] % PRIME != 0), None)
        if pcol is not None:
            inv = inv_mod(r[pcol])
            r = [(x * inv) % PRIME for x in r]
            for c in piv_cols:
                v = piv_row[c][pcol]
                if v:
                    pr = piv_row[c]
                    for k in range(pcol, ncols):
                        pr[k] = (pr[k] - v * r[k]) % PRIME
            piv_row[pcol] = r
            piv_cols.append(pcol)
            piv_cols.sort()
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for pc in piv_cols:
            vec[pc] = (-piv_row[pc][fc]) % PRIME
        basis.append(vec)
    return len(piv_cols), basis


def gauss_legendre_half(N: int) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """Positive roots & weights of N-point Gauss-Legendre quadrature (N even, 60-digit)."""
    assert N % 2 == 0
    roots: List[mp.mpf] = []
    weights: List[mp.mpf] = []
    for k in range(1, N // 2 + 1):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (N + mp.mpf("0.5")))
        for _ in range(14):
            p0, p1 = mp.mpf(1), x
            for m in range(2, N + 1):
                p0, p1 = p1, ((2 * m - 1) * x * p1 - (m - 1) * p0) / m
            dp = N * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mp.mpf("1e-56"):
                break
        roots.append(x)
        weights.append(2 / ((1 - x * x) * dp * dp))
    return roots, weights


def chebyshev_U_half(N: int) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """
    Exact N-point Gauss-Chebyshev (2nd kind) positive nodes & weights for
    weight sqrt(1 - x^2) (D = 5 exact polynomial quadrature up to degree 2N-1!).
    """
    assert N % 2 == 0
    roots: List[mp.mpf] = []
    weights: List[mp.mpf] = []
    for k in range(1, N // 2 + 1):
        theta = mp.pi * k / (N + 1)
        roots.append(mp.cos(theta))
        weights.append(mp.pi / (N + 1) * mp.sin(theta) ** 2)
    return roots, weights


def eval_all_even_P_mp(max_J: int, D: int, x: mp.mpf) -> List[mp.mpf]:
    alpha = mp.mpf(D - 3) / 2
    C = [mp.mpf(1), 2 * alpha * x]
    for m in range(2, max_J + 1):
        C.append((2 * (m + alpha - 1) * x * C[-1] - (m + 2 * alpha - 2) * C[-2]) / m)
    return [C[J] / mp.binomial(J + D - 4, J) for J in range(0, max_J + 1, 2)]


def pmul_frac(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            out[i + j] += ai * bj
    return out


_GEGEN_CACHE: Dict[Tuple[int, int], List[Fraction]] = {}


def gegenbauer_P_frac(D: int, J: int) -> List[Fraction]:
    """Exact polynomial coefficients of P_J^{(D)}(x) = C_J^{(alpha)}(x)/C_J^{(alpha)}(1)."""
    key = (D, J)
    if key in _GEGEN_CACHE:
        return _GEGEN_CACHE[key]
    alpha = Fraction(D - 3, 2)
    C: List[List[Fraction]] = [[Fraction(1)], [Fraction(0), 2 * alpha]]
    for m in range(2, J + 1):
        prev1, prev2 = C[-1], C[-2]
        nxt = [Fraction(0)] * (m + 1)
        c1 = 2 * (m + alpha - 1) / m
        c2 = -(m + 2 * alpha - 2) / m
        for i, v in enumerate(prev1):
            nxt[i + 1] += c1 * v
        for i, v in enumerate(prev2):
            nxt[i] += c2 * v
        C.append(nxt)
    norm = sum(C[J])
    res = [v / norm for v in C[J]]
    _GEGEN_CACHE[key] = res
    return res


def decompose_even_frac(poly: List[Fraction], D: int) -> Dict[int, Fraction]:
    """Exact rational Gegenbauer decomposition of an even polynomial in x."""
    rem = poly[:]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    deg = len(rem) - 1
    out: Dict[int, Fraction] = {}
    for J in range(deg, -1, -2):
        PJ = gegenbauer_P_frac(D, J)
        if len(rem) - 1 >= J and rem[J] != 0:
            c = rem[J] / PJ[J]
            out[J] = c
            for i in range(J + 1):
                rem[i] -= c * PJ[i]
        else:
            out[J] = Fraction(0)
    assert all(v == 0 for v in rem), f"Non-even remainder: {rem}"
    return dict(sorted(out.items()))


def poly_x_coeffs_rat_sym(poly_x: sp.Expr) -> List[List[int]]:
    p = sp.Poly(sp.expand(poly_x), X_SYM)
    return [
        [int(sp.Rational(p.coeff_monomial(X_SYM**k)).p), int(sp.Rational(p.coeff_monomial(X_SYM**k)).q)]
        for k in range(p.degree() + 1)
    ]


# =============================================================================
# MISSION 1: Complete Independent Siege on Fable's K=3 Hidden-Zero Survivor
# =============================================================================

def V_ab_mp(a: int, b: int, s: mp.mpf, t: mp.mpf) -> mp.mpf:
    u = -s - t
    return (
        mp.gamma(a - s) * mp.gamma(a - t) * mp.gamma(a - u)
        / (mp.gamma(b + s) * mp.gamma(b + t) * mp.gamma(b + u))
    )


def W_K3_mp(s: mp.mpf, t: mp.mpf) -> mp.mpf:
    u = -s - t
    return (1 + s) * (1 + t) * (1 + u) * V_ab_mp(2, 4, s, t)


def residue_VS_frac(n: int) -> List[Fraction]:
    """-Res_{s=n} f_VS(s, t) as exact polynomial in x (t = n(x-1)/2)."""
    h = Fraction(n, 2)
    poly = [Fraction(1, math.factorial(n) ** 2)]
    for j in range(1, n):
        # (t + j)^2 = ((j - h) + h*x)^2
        lin = [j - h, h]
        poly = pmul_frac(poly, pmul_frac(lin, lin))
    return poly


def residue_Vab_frac(a: int, b: int, n: int) -> List[Fraction]:
    """-Res_{s=n} V_{a,b}(s, t) as exact polynomial in x (t = n(x-1)/2)."""
    if n < a:
        return [Fraction(0)]
    m = n + a - b
    assert m >= 0
    h = Fraction(n, 2)
    poly = [Fraction((-1) ** (n - a), math.factorial(n - a) * math.factorial(n + b - 1))]
    for i in range(m):
        # (b - n - t + i) = (b - n + i + h) - h*x
        # (b + t + i)     = (b + i - h) + h*x
        poly = pmul_frac(poly, [b - n + i + h, -h])
        poly = pmul_frac(poly, [b + i - h, h])
    return poly


def residue_W_frac(n: int) -> List[Fraction]:
    """
    EXACT -Res_{s=n} W(s, t) for W(s,t) = (1+s)(1+t)(1+u) V_{2,4}(s,t) as polynomial in x.
    CRITICAL: includes the factor (1 + n) = (1 + s)|_{s=n} that was omitted in
    theory/verify/verify_siege.py line 594!
    """
    if n < 2:
        return [Fraction(0)]
    h = Fraction(n, 2)
    base = residue_Vab_frac(2, 4, n)
    # Multiply by (1 + n) * (1 + t) * (1 + u) = (1 + n) * ((1 - h) + h*x) * ((1 - h) - h*x)
    base = [Fraction(1 + n) * c for c in base]
    return pmul_frac(pmul_frac(base, [1 - h, h]), [1 - h, -h])


def eval_R_VS_W_mp(n: int, x: mp.mpf) -> Tuple[mp.mpf, mp.mpf]:
    t = mp.mpf(n) * (x - 1) / 2
    u = -n - t
    inv_nf = mp.mpf(1) / mp.factorial(n)
    r_vs = inv_nf * inv_nf
    for j in range(1, n):
        r_vs *= (t + j) ** 2
    if n < 2:
        return r_vs, mp.mpf(0)
    r_v24 = ((-1) ** (n - 2)) / (mp.factorial(n - 2) * mp.factorial(n + 3))
    for i in range(n - 2):
        r_v24 *= (4 - n - t + i) * (4 + t + i)
    r_w = (1 + n) * (1 + t) * (1 + u) * r_v24
    return r_vs, r_w


def wilson_Vab_mp(a: int, b: int) -> Tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf]:
    """Exact 60-digit Wilson coefficients (g0, g2, g3, g4, g5) of V_{a,b}(s, t)."""
    g0 = (mp.gamma(a) / mp.gamma(b)) ** 3
    c = {}
    for k in range(2, 6):
        c[k] = (((-1) ** k) * mp.polygamma(k - 1, a) - mp.polygamma(k - 1, b)) / mp.factorial(k)
    g2 = g0 * c[2]
    g3 = g0 * (3 * c[3])
    g4 = g0 * (c[4] / 2 + c[2] ** 2 / 2)
    g5 = g0 * (mp.mpf(5) / 2 * c[5] + 3 * c[2] * c[3])
    return g0, g2, g3, g4, g5


def run_mission1_K3_siege() -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    print("[Mission 1] Launching complete independent siege on K=3 hidden-zero survivor f_K3(s,t; c)...")
    t0 = time.time()
    witnesses: List[Dict[str, Any]] = []

    # ------------------------------------------------------------------
    # 1A. Exact identity, residue verification, audit catch & 50-digit Wilson coeffs
    # ------------------------------------------------------------------
    s0, t0_pt = mp.mpf("0.37"), mp.mpf("-0.61")
    w_direct = W_K3_mp(s0, t0_pt)
    w_combo = -12 * (V_ab_mp(2, 4, s0, t0_pt) - V_ab_mp(2, 3, s0, t0_pt) / 20 + V_ab_mp(3, 4, s0, t0_pt) / 30)
    assert abs(w_direct - w_combo) < mp.mpf("1e-55")
    # Hidden zero check at t = -1:
    assert abs(W_K3_mp(mp.mpf("0.41"), mp.mpf("-1"))) < mp.mpf("1e-55")

    # Verify exact residue formula (WITH (1+n)!) against numerical limit for n = 2..6!
    res_checks = []
    eps_lim = mp.mpf("1e-22")
    t_chk = mp.mpf("-0.37")
    for n in range(2, 7):
        num_res = -eps_lim * W_K3_mp(n + eps_lim, t_chk)
        x_chk = 1 + 2 * t_chk / n
        _, exact_mp = eval_R_VS_W_mp(n, x_chk)
        exact_fr = sum(mp.mpf(c.numerator) / c.denominator * x_chk**i for i, c in enumerate(residue_W_frac(n)))
        err_num = abs(num_res - exact_mp) / abs(exact_mp)
        err_fr = abs(exact_fr - exact_mp) / abs(exact_mp)
        assert err_num < mp.mpf("1e-18"), f"Residue mismatch at n={n}: {err_num}"
        assert err_fr < mp.mpf("1e-55"), f"Fraction mismatch at n={n}: {err_fr}"
        res_checks.append({
            "n": n,
            "num_residue_at_t_m037": mp.nstr(num_res, 25),
            "rel_err_vs_formula_with_1plusn": float(err_num),
            "buggy_verify_siege_ratio": float(1 + n),
        })

    # Exact 50-digit Wilson coefficients of W and f_VS (cross-checked 2 independent ways!)
    z3, z5, z7 = mp.zeta(3), mp.zeta(5), mp.zeta(7)
    vs_wilson = (2 * z3, z5, 2 * z3**2, z7 / 2, 2 * z3 * z5)
    v24 = wilson_Vab_mp(2, 4)
    v23 = wilson_Vab_mp(2, 3)
    v34 = wilson_Vab_mp(3, 4)
    w_wilson_a = (
        v24[0],
        v24[1] - v24[0] / 2,
        v24[2] + v24[0],
        v24[3] - v24[1] / 2,
        v24[4] + v24[1] - v24[2] / 2,
    )
    w_wilson_b = tuple(-12 * (v24[i] - v23[i] / 20 + v34[i] / 30) for i in range(5))
    for i in range(5):
        assert abs(w_wilson_a[i] - w_wilson_b[i]) < mp.mpf("1e-55")

    # Verify exact closed forms of g0_W, g2_W, g3_W, g4_W, g5_W:
    # g0_W = 1/216
    # g2_W = -23/15552
    # g3_W = zeta(3)/108 - 251/46656
    # g4_W: from V_{2,4}: c2 = 13/72, c4 = (psi'''(2)-psi'''(4))/24 = (6*(1/16 + 1/81))/24 = (97/1296)/4 = 97/5184
    #       g4(V_{2,4}) = (1/216)*(97/10368 + 169/10368) = (1/216)*(266/10368) = 133/1119744
    #       g4_W = g4(V_{2,4}) - g2(V_{2,4})/2 = (1/216)*(133/5184 - 13/144) = (1/216)*((133 - 468)/5184) = -335/1119744!
    # g5_W: psi''''(2) = -24*zeta(5) + 24, psi''''(4) = -24*zeta(5) + 24*(1 + 1/32 + 1/243)
    #       c5 = (-psi''''(2) - psi''''(4))/120 = (48*zeta(5) - 24*(2 + 1/32 + 1/243))/120
    #          = (2/5)*zeta(5) - (1/5)*(2 + 275/7776) = (2/5)*zeta(5) - 15827/38880
    #       g5(V_{2,4}) = (1/216)*((5/2)*c5 + 3*c2*c3)
    #       Check exact closed form of g4_W and g5_W to 55 digits!
    assert abs(w_wilson_a[0] - mp.mpf(1) / 216) < mp.mpf("1e-55")
    assert abs(w_wilson_a[1] - mp.mpf(-23) / 15552) < mp.mpf("1e-55")
    assert abs(w_wilson_a[2] - (z3 / 108 - mp.mpf(251) / 46656)) < mp.mpf("1e-55")
    assert abs(w_wilson_a[3] - mp.mpf(-335) / 1119744) < mp.mpf("1e-55")
    # g5_W = zeta(5)/216 + (13/15552 - 1/216)*zeta(3) + rational!
    # Actually: g5_W = g5(V24) + g2(V24) - g3(V24)/2
    #   coeff of z5 in g5_W: (1/216)*(5/2)*(2/5) = 1/216!
    #   coeff of z3 in g5_W: (1/216)*(3*(13/72)*(2/3) - (1/2)*(2)) = (1/216)*(13/36 - 1) = -23/7776!
    #   Wait: g3(V24) = (1/216)*(2*z3 - 467/216), so -g3(V24)/2 has -z3/216;
    #   3*c2*c3*g0 = (1/216)*3*(13/72)*(2*z3/3 - 467/648) has (13/36)*(1/216)*z3 = 13*z3/7776!
    #   Total z3 coeff = (13/7776 - 36/7776) = -23/7776!
    #   Rational part of g5_W:
    rat_g5 = w_wilson_a[4] - z5 / 216 + mp.mpf(23) / 7776 * z3
    rat_g5_exact = sp.Rational(int(mp.nint(rat_g5 * 3359232)), 3359232)
    assert abs(rat_g5 - mp.mpf(rat_g5_exact.p) / rat_g5_exact.q) < mp.mpf("1e-53")

    print(
        f"  [1A] AUDIT CATCH VERIFIED: theory/verify/verify_siege.py line 594 omitted (1+n) in W_residue(n)!\n"
        f"       Exact Wilson coeffs of W: g0=1/216, g2=-23/15552, g3=z3/108 - 251/46656, g4=-335/1119744"
    )

    # ------------------------------------------------------------------
    # 1B. Exact + High-n (n = 1..80) Unitarity Sweep in D = 4, 5, 6, 10
    # ------------------------------------------------------------------
    roots_gl, weights_gl = gauss_legendre_half(170)
    roots_ch, weights_ch = chebyshev_U_half(170)

    unitarity_windows: Dict[str, Any] = {}
    for D in [4, 5, 6, 10]:
        # Step 1: EXACT rational decomposition for n = 1..18 (catches all low-n binding constraints!)
        exact_lo = Fraction(-10**9)
        exact_hi = Fraction(10**9)
        exact_lo_at = None
        exact_hi_at = None
        exact_ratios_sample: Dict[Tuple[int, int], Fraction] = {}
        for n in range(2, 19):
            p_vs = decompose_even_frac(residue_VS_frac(n), D)
            p_w = decompose_even_frac(residue_W_frac(n), D)
            for J in range(0, 2 * n - 1, 2):
                r = p_w[J] / p_vs[J]
                if n <= 8:
                    exact_ratios_sample[(n, J)] = r
                if r > 0 and Fraction(-1, 1) / r > exact_lo:
                    exact_lo = Fraction(-1, 1) / r
                    exact_lo_at = (n, J)
                if r < 0 and Fraction(-1, 1) / r < exact_hi:
                    exact_hi = Fraction(-1, 1) / r
                    exact_hi_at = (n, J)

        # Step 2: 60-digit exact polynomial quadrature for n = 2..80 (all even spins J <= 2n-2)!
        if D == 5:
            q_roots = roots_ch
            q_w = weights_ch  # weight is ALREADY sqrt(1-x^2)!
        else:
            alpha = mp.mpf(D - 3) / 2
            q_roots = roots_gl
            q_w = [w * (1 - x * x) ** (alpha - mp.mpf("0.5")) for x, w in zip(roots_gl, weights_gl)]

        P_cache = [eval_all_even_P_mp(160, D, x) for x in q_roots]
        mp_lo = mp.mpf("-1e9")
        mp_hi = mp.mpf("1e9")
        mp_lo_at = None
        mp_hi_at = None
        max_abs_by_n: Dict[int, float] = {}
        high_n_ghost_killed = False

        for n in range(2, 81):
            m_cnt = n  # even spins J = 0, 2, ..., 2n-2
            acc_vs = [mp.mpf(0)] * m_cnt
            acc_w = [mp.mpf(0)] * m_cnt
            for idx, x in enumerate(q_roots):
                rv, rw = eval_R_VS_W_mp(n, x)
                ww = q_w[idx]
                Ps = P_cache[idx]
                v_ww = rv * ww
                w_ww = rw * ww
                for j_idx in range(m_cnt):
                    acc_vs[j_idx] += v_ww * Ps[j_idx]
                    acc_w[j_idx] += w_ww * Ps[j_idx]
            mx_n = mp.mpf(0)
            for j_idx in range(m_cnt):
                J = 2 * j_idx
                r = acc_w[j_idx] / acc_vs[j_idx]
                if (n, J) in exact_ratios_sample:
                    ex_f = exact_ratios_sample[(n, J)]
                    diff_q = abs(r - mp.mpf(ex_f.numerator) / ex_f.denominator)
                    assert diff_q < mp.mpf("1e-50"), f"Quadrature mismatch D={D}, n={n}, J={J}: {diff_q}"
                if abs(r) > mx_n:
                    mx_n = abs(r)
                if r > 0 and -1 / r > mp_lo:
                    mp_lo = -1 / r
                    mp_lo_at = (n, J)
                if r < 0 and -1 / r < mp_hi:
                    mp_hi = -1 / r
                    mp_hi_at = (n, J)
            if n in (2, 3, 4, 5, 6, 10, 20, 36, 40, 60, 80):
                max_abs_by_n[n] = float(mx_n)

        # Leading-trajectory exact analytic asymptotics:
        #   rho_{n, 2n-2}^W / rho_{n, 2n-2}^{VS} = -n(n-1) / ((n+2)(n+3)) -> -1 as n -> inf!
        #   Hence c <= 1 is REQUIRED asymptotically in EVERY dimension D!
        assert abs(mp_lo - mp.mpf(exact_lo.numerator) / exact_lo.denominator) < mp.mpf("1e-50")
        assert abs(mp_hi - mp.mpf(exact_hi.numerator) / exact_hi.denominator) < mp.mpf("1e-50")

        true_hi_exact = min(exact_hi, Fraction(1, 1))
        first_n_beat = None
        if exact_hi > 1:
            high_n_ghost_killed = True
            r_bind = Fraction(-1, 1) / exact_hi
            first_n_beat = next(m for m in range(6, 1000) if Fraction(-m * (m - 1), (m + 2) * (m + 3)) < r_bind)
            true_hi_source = f"asymptotic leading trajectory (n->inf, J=2n-2): c <= 1 (beats {exact_hi_at} starting at n = {first_n_beat}!)"
        else:
            true_hi_source = f"({exact_hi_at[0]}, {exact_hi_at[1]})"

        unitarity_windows[f"D={D}"] = {
            "exact_c_min_n_le_80": f"{exact_lo.numerator}/{exact_lo.denominator}",
            "exact_c_min_float": float(exact_lo),
            "c_min_binding_n_J": list(exact_lo_at),
            "exact_c_max_n_le_80": f"{exact_hi.numerator}/{exact_hi.denominator}",
            "exact_c_max_n_le_80_float": float(exact_hi),
            "c_max_n_le_80_binding_n_J": list(exact_hi_at),
            "asymptotic_leading_traj_ratio": "-n*(n-1)/((n+2)*(n+3)) -> -1 => c <= 1",
            "true_all_n_c_max_exact": f"{true_hi_exact.numerator}/{true_hi_exact.denominator}",
            "true_all_n_c_max_float": float(true_hi_exact),
            "true_all_n_c_max_source": true_hi_source,
            "extra_high_n_tightening_above_n36": high_n_ghost_killed,
            "max_abs_ratio_by_n": max_abs_by_n,
        }
        if first_n_beat is not None:
            unitarity_windows[f"D={D}"]["first_n_leading_traj_beats_low_n"] = first_n_beat
        print(
            f"  [1B] D={D:2d}: TRUE all-n window c in [{float(exact_lo):.8f}, {float(true_hi_exact):.8f}] "
            f"(exact [{exact_lo}, {true_hi_exact}]; lo@{exact_lo_at}, hi@{true_hi_source})"
        )

    assert unitarity_windows["D=4"]["first_n_leading_traj_beats_low_n"] == 377

    # ------------------------------------------------------------------
    # 1C. Exact Smallest-n Double-Copy Sign Change (Theorem D Sharpened!)
    # ------------------------------------------------------------------
    # Level n=2: R_2^{K3}(x; c) = ((10 - c)/40) * x^2 >= 0 for all c <= 10 (NO sign change!)
    R2_K3_x = sp.expand(
        sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_VS_frac(2)))
        + C_SYM * sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_W_frac(2)))
    )
    assert sp.simplify(R2_K3_x - (10 - C_SYM) * X_SYM**2 / 40) == 0

    # Level n=3 (STRICTLY SMALLEST LEVEL!):
    R3_VS_t = (T_SYM + 1) ** 2 * (T_SYM + 2) ** 2 / 36
    R3_W_t = -(T_SYM + 1) * (T_SYM + 2) * (T_SYM - 1) * (T_SYM + 4) / 180
    R3_K3_t = sp.expand(R3_VS_t + C_SYM * R3_W_t)
    R3_K3_x = sp.expand(R3_K3_t.subs(T_SYM, sp.Rational(3, 2) * (X_SYM - 1)))
    # Cross-check against exact Fraction generator!
    R3_from_frac = sp.expand(
        sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_VS_frac(3)))
        + C_SYM * sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_W_frac(3)))
    )
    assert sp.expand(R3_K3_x - R3_from_frac) == 0

    # Universal probe x = (1 - c) / 3 (same universal probe form as f_sat1!):
    x_probe_n3 = (1 - C_SYM) / 3
    val_n3_probe = sp.factor(R3_K3_x.subs(X_SYM, x_probe_n3))
    expected_n3_probe = -C_SYM**2 * (C_SYM - 2) * (C_SYM**2 - 7 * C_SYM - 14) / 2880
    assert sp.simplify(val_n3_probe - expected_n3_probe) == 0

    # Fixed-angle witnesses at n=4 (x=0, t=-2) and n=5 (x=1/5, t=-2) and Theorem D at n=7 (x=1/7, t=-3):
    R4_K3_x = sp.expand(
        sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_VS_frac(4)))
        + C_SYM * sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_W_frac(4)))
    )
    R4_at_0 = sp.simplify(R4_K3_x.subs(X_SYM, 0))
    assert R4_at_0 == C_SYM / 56

    R5_K3_x = sp.expand(
        sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_VS_frac(5)))
        + C_SYM * sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_W_frac(5)))
    )
    R5_at_1over5 = sp.simplify(R5_K3_x.subs(X_SYM, sp.Rational(1, 5)))
    assert R5_at_1over5 == -C_SYM / 140

    # Theorem D slope at n=7, t=-3 (x = 1 - 6/7 = 1/7):
    R7_W_x = sum(sp.Rational(c.numerator, c.denominator) * X_SYM**i for i, c in enumerate(residue_W_frac(7)))
    R7_W_t = sp.expand(R7_W_x.subs(X_SYM, 1 + 2 * T_SYM / 7))
    slope_R7_tm3 = sp.diff(R7_W_t, T_SYM).subs(T_SYM, -3)
    assert R7_W_t.subs(T_SYM, -3) == 0 and slope_R7_tm3 == sp.Rational(1, 3150)

    # Concrete samples for Lean 4 witness P3_W01:
    k3_n3_samples = []
    for c_str in ["1", "1/2", "1/100", "-1/100", "-7/10", "-3/2"]:
        cv = sp.Rational(c_str)
        xv = (1 - cv) / 3
        rv = sp.Rational(val_n3_probe.subs(C_SYM, cv))
        assert -1 < xv < 1 and rv < 0
        k3_n3_samples.append({
            "c": c_str,
            "x_probe": str(xv),
            "R3_val_num": int(rv.p),
            "R3_val_den": int(rv.q),
            "R3_val_float": float(rv),
        })

    witnesses.append({
        "witness_id": "P3_W01_K3_Survivor_Smallest_n3_Universal_DoubleCopy_NoGo",
        "family": "K3_HiddenZero_Survivor_f_VS_plus_cW",
        "test": "Mission1_DoubleCopy_Pointwise_Positivity",
        "theorem_statement": (
            "For EVERY real c in [-3/2, 1] with c != 0 (covering the entire 4-point unitary window of f_K3 = f_VS + c*W "
            "in ALL dimensions D >= 4), the level-3 residue R_3^{K3}(x; c) = (t+1)(t+2)[5(t+1)(t+2) - c(t-1)(t+4)]/180 "
            "(with t = 3(x-1)/2) is strictly negative at the physical scattering angle x = (1 - c)/3 in (-1, 1): "
            "R_3^{K3}((1-c)/3; c) = -c^2 * (c - 2) * (c^2 - 7*c - 14) / 2880 < 0. "
            "Level n=3 is the STRICTLY SMALLEST level with a sign change (R_2^{K3}(x; c) = ((10-c)/40)*x^2 >= 0 for c <= 10), "
            "sharpening Theorem D's general bound 2B-1 = 7 down to n = 3."
        ),
        "smallest_level_n": 3,
        "R2_exact_x": "(10 - c)/40 * x^2",
        "R3_VS_x_coeffs": poly_x_coeffs_rat_sym(R3_VS_t.subs(T_SYM, sp.Rational(3, 2) * (X_SYM - 1))),
        "R3_W_x_coeffs": poly_x_coeffs_rat_sym(R3_W_t.subs(T_SYM, sp.Rational(3, 2) * (X_SYM - 1))),
        "universal_probe_x": "(1 - c)/3",
        "universal_value_formula": "-c^2 * (c - 2) * (c^2 - 7*c - 14) / 2880",
        "valid_interval_c": "(-1.623, 2) \\ {0}  (strictly contains [-3/2, 1] \\ {0})",
        "concrete_samples": k3_n3_samples,
        "fixed_angle_witnesses": {
            "all_c_lt_0": {"n": 4, "x": "0", "t": -2, "formula": "c / 56"},
            "all_c_gt_0": {"n": 5, "x": "1/5", "t": -2, "formula": "-c / 140"},
            "theorem_D_boundary_n7": {"n": 7, "x": "1/7", "t": -3, "R7_W_val": 0, "dR7_W_dt": "1/3150"},
        },
        "lean_proof_hint": (
            "Define R3_K3 (x c : Real) := (3*(x-1)/2 + 1)*(3*(x-1)/2 + 2)*(5*(3*(x-1)/2 + 1)*(3*(x-1)/2 + 2) "
            "- c*(3*(x-1)/2 - 1)*(3*(x-1)/2 + 4))/180. Prove R3_K3 ((1-c)/3) c = -c^2*(c-2)*(c^2-7*c-14)/2880 by ring; "
            "from -3/2 <= c <= 1 and c != 0, prove c^2 > 0, c-2 < 0, and c^2-7*c-14 <= -5/4 < 0 by nlinarith."
        ),
    })

    # Also add the fixed-angle n=4 & n=5 ultra-short Lean witness!
    witnesses.append({
        "witness_id": "P3_W02_K3_Survivor_FixedAngle_n4_n5_DoubleCopy_NoGo",
        "family": "K3_HiddenZero_Survivor_f_VS_plus_cW",
        "test": "Mission1_DoubleCopy_FixedAngle_Witness",
        "theorem_statement": (
            "Parameter-free fixed-angle double-copy no-go for f_K3 = f_VS + c*W: "
            "(i) For EVERY c < 0, R_4^{K3}(x=0; c) = c / 56 < 0; "
            "(ii) For EVERY c > 0, R_5^{K3}(x=1/5; c) = -c / 140 < 0. "
            "Together these rule out ALL real c != 0 (no interval restriction at all!) at two fixed rational angles."
        ),
        "n4_x0_VS_coeff": [0, 1],
        "n4_x0_W_coeff": [1, 56],
        "n5_x1over5_VS_coeff": [0, 1],
        "n5_x1over5_W_coeff": [-1, 140],
        "lean_proof_hint": "Evaluate polynomial at x=0 (n=4) -> c/56 < 0 for c < 0; at x=1/5 (n=5) -> -c/140 < 0 for c > 0. Immediate by ring + linarith!",
    })

    # ------------------------------------------------------------------
    # 1D. Maximal-SUSY 6-Point Parabola Test (g_3 = (1/2) g_0^2)
    # ------------------------------------------------------------------
    # For f_K3: g_3 - (1/2) g_0^2 = -c(c + 502) / 93312 (EXACT, ZERO zeta(3)!)
    # Verify to 55 digits at c = 1/10 and c = -1/10!
    for cv_mp in [mp.mpf("0.1"), mp.mpf("-0.1"), mp.mpf("-502")]:
        g0_k3 = vs_wilson[0] + cv_mp * w_wilson_a[0]
        g3_k3 = vs_wilson[2] + cv_mp * w_wilson_a[2]
        def_mp = g3_k3 - g0_k3**2 / 2
        def_ex = -cv_mp * (cv_mp + 502) / 93312
        assert abs(def_mp - def_ex) < mp.mpf("1e-53")

    witnesses.append({
        "witness_id": "P3_W03_K3_Survivor_MaximalSUSY_6pt_Parabola_NoGo",
        "family": "K3_HiddenZero_Survivor_f_VS_plus_cW",
        "test": "Mission1_MaximalSUSY_6pt_Parabola",
        "theorem_statement": (
            "For f_K3(s,t; c) = f_VS + c*W, the transcendental zeta(3) terms cancel identically in the "
            "maximal-SUSY 6-point parabola defect: g_3(f_K3) - (1/2)*g_0(f_K3)^2 = -c*(c + 502) / 93312. "
            "Its ONLY nonzero root is c = -502, far outside the 4-point unitarity window c in [-1.415, 1] (D=4) "
            "and [-0.0323, 0.0147] (D=10). Thus EVERY unitary f_K3(c != 0) violates g_3 = (1/2)*g_0^2; "
            "furthermore, for c > 0 it lies strictly BELOW the parabola (g_3 < g_0^2/2), excluded even as a "
            "multi-graviton mixture by five_point.md Corollary 2.1!"
        ),
        "g0_formula": "2*zeta(3) + c/216",
        "g3_formula": "2*zeta(3)^2 + c*(zeta(3)/108 - 251/46656)",
        "parabola_defect_exact": "-c*(c + 502)/93312",
        "nonzero_root_c": -502,
        "lean_proof_hint": (
            "For any real z3 and c, (2*z3^2 + c*(z3/108 - 251/46656)) - (1/2)*(2*z3 + c/216)^2 = -c*(c + 502)/93312 "
            "by ring! From -3/2 <= c <= 1 and c != 0, c+502 > 0 => -c*(c+502)/93312 != 0 by nlinarith."
        ),
    })

    # Check ALL 6 two-parameter combinations inside K=2 (dim 2) and K=3 (dim 4)!
    def H3_rat(m: int) -> Fraction:
        return Fraction(0) if m <= 0 else sum(Fraction(1, k**3) for k in range(1, m + 1))

    pairs_K3 = [(1, 2), (2, 3), (2, 4), (3, 4)]
    v_meta: Dict[Tuple[int, int], Tuple[Fraction, Fraction]] = {}
    for a, b in pairs_K3:
        g0_r = Fraction(math.factorial(a - 1), math.factorial(b - 1)) ** 3
        lin_r = -g0_r * (H3_rat(a - 1) + H3_rat(b - 1))
        # Verify against 60-digit mpmath:
        g0_m, _, g3_m, _, _ = wilson_Vab_mp(a, b)
        assert abs(g3_m - 2 * z3 * g0_m - mp.mpf(lin_r.numerator) / lin_r.denominator) < mp.mpf("1e-53")
        v_meta[(a, b)] = (g0_r, lin_r)

    # Precompute exact partial waves of V_{a,b} for n = 1..20 in D = 4 and D = 10 to find the
    # exact unitary segment on the parabola g_3 = (1/2)*g_0^2 for every 2-parameter pair!
    pw_cache: Dict[Tuple[int, Tuple[int, int]], List[Tuple[int, int, float]]] = {}
    for D in [4, 10]:
        vs_pws = {n: decompose_even_frac(residue_VS_frac(n), D) for n in range(1, 21)}
        for pair in pairs_K3:
            ratios = []
            for n in range(1, 21):
                p_ab = decompose_even_frac(residue_Vab_frac(pair[0], pair[1], n), D)
                for J in range(0, 2 * n - 1, 2):
                    ratios.append((n, J, float(p_ab.get(J, Fraction(0)) / vs_pws[n][J])))
            # Also include asymptotic leading-trajectory ratio (only nonzero when b = a + 1: (-1)^{a+1}!)
            lead_r = (-1) ** (pair[0] + 1) if pair[1] == pair[0] + 1 else 0
            ratios.append((10**6, 2 * 10**6 - 2, float(lead_r)))
            pw_cache[(D, pair)] = ratios

    parabola_2param: List[Dict[str, Any]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            p1, p2 = pairs_K3[i], pairs_K3[j]
            g1, l1 = v_meta[p1]
            g2, l2 = v_meta[p2]
            # Exact quadratic on (c1, c2):
            #   (c1*l1 + c2*l2) - (1/2)*(c1*g1 + c2*g2)^2 = 0
            # Solve c2(c1) on the branch passing through (0, 0):
            #   (g2^2/2) c2^2 + (c1*g1*g2 - l2) c2 + (c1^2*g1^2/2 - c1*l1) = 0
            # Note at c1=0: c2=0 is the root with + sqrt (since -l2 > 0!).
            # Specifically: B = c1*g1*g2 - l2 > 0 near 0, so root passing through 0 is
            #   c2(c1) = (-B + sqrt(B^2 - 2*g2^2*(c1^2*g1^2/2 - c1*l1))) / g2^2!
            def c2_on_parab(c1_val: float) -> float | None:
                G1, L1, G2, L2 = float(g1), float(l1), float(g2), float(l2)
                A = 0.5 * G2 * G2
                B = c1_val * G1 * G2 - L2
                C = 0.5 * c1_val * c1_val * G1 * G1 - c1_val * L1
                disc = B * B - 4 * A * C
                if disc < 0:
                    return None
                return (-B + math.sqrt(disc)) / (2 * A)

            dim_results = {}
            for D in [4, 10]:
                r1_list = pw_cache[(D, p1)]
                r2_list = pw_cache[(D, p2)]

                def is_unitary(c1_val: float) -> bool:
                    c2_val = c2_on_parab(c1_val)
                    if c2_val is None:
                        return False
                    for (_, _, r1), (_, _, r2) in zip(r1_list, r2_list):
                        if 1.0 + c1_val * r1 + c2_val * r2 < -1e-12:
                            return False
                    return True

                # Bisect positive and negative c1 limits on the parabola!
                hi_lo, hi_hi = 0.0, 2.0
                while is_unitary(hi_hi) and hi_hi < 100.0:
                    hi_hi *= 2.0
                for _ in range(55):
                    mid = 0.5 * (hi_lo + hi_hi)
                    if is_unitary(mid):
                        hi_lo = mid
                    else:
                        hi_hi = mid
                c1_max = hi_lo

                lo_hi, lo_lo = 0.0, -2.0
                while is_unitary(lo_lo) and lo_lo > -100.0:
                    lo_lo *= 2.0
                for _ in range(55):
                    mid = 0.5 * (lo_hi + lo_lo)
                    if is_unitary(mid):
                        lo_hi = mid
                    else:
                        lo_lo = mid
                c1_min = lo_hi

                c2_at_min = c2_on_parab(c1_min)
                c2_at_max = c2_on_parab(c1_max)
                assert c2_at_min is not None and c2_at_max is not None
                g0_at_min = float(2 * z3) + c1_min * float(g1) + c2_at_min * float(g2)
                g0_at_max = float(2 * z3) + c1_max * float(g1) + c2_at_max * float(g2)
                dim_results[f"D={D}"] = {
                    "c1_unitary_range_on_parabola": [c1_min, c1_max],
                    "c2_at_endpoints": [c2_at_min, c2_at_max],
                    "g0_range_on_parabola": [min(g0_at_min, g0_at_max), max(g0_at_min, g0_at_max)],
                    "survives_on_both_sides_of_VS": (c1_min < -1e-7 and c1_max > 1e-7),
                }
                assert dim_results[f"D={D}"]["survives_on_both_sides_of_VS"]

            parabola_2param.append({
                "pair": [list(p1), list(p2)],
                "in_K2": (p1 == (1, 2) and p2 == (2, 3)),
                "tangent_slope_dc2_dc1": f"{(-l1/l2).numerator}/{(-l1/l2).denominator}",
                "tangent_dg0_dc1": f"{(g1 - g2*l1/l2).numerator}/{(g1 - g2*l1/l2).denominator}",
                "unitary_parabola_segments": dim_results,
            })

    print(
        f"  [1C/1D] Smallest sign-change level n=3 proved (x=(1-c)/3); f_K3 killed by 6pt parabola (-c(c+502)/93312);\n"
        f"          ALL 6 two-parameter pairs in K=2 & K=3 have genuine unitary segments ON g_3 = g_0^2/2! ({time.time()-t0:.1f}s)"
    )

    return {
        "audit_catch_verify_siege_line594": {
            "bug_location": "theory/verify/verify_siege.py:594 (W_residue)",
            "description": (
                "W(s,t) = (1+s)(1+t)(1+u) V_{2,4}(s,t) evaluates at s=n to (1+n)(1+t)(1-n-t) * (-Res_{s=n} V_{2,4}). "
                "verify_siege.py omitted the factor (1+n), causing the claimed D=5 and D=10 c-windows in "
                "uniqueness_siege.md §7.3 to be too wide by 5x-7x and hiding the true leading-trajectory bound c <= 1."
            ),
            "fable_claimed_D5": [-3.5, 2.2011],
            "true_all_n_D5": [unitarity_windows["D=5"]["exact_c_min_float"], unitarity_windows["D=5"]["true_all_n_c_max_float"]],
            "fable_claimed_D10": [-0.19057, 0.08844],
            "true_all_n_D10": [unitarity_windows["D=10"]["exact_c_min_float"], unitarity_windows["D=10"]["true_all_n_c_max_float"]],
            "residue_verification_n2_to_n6": res_checks,
        },
        "wilson_coefficients_50d": {
            "f_VS": {k: mp.nstr(v, 50) for k, v in zip(["g0", "g2", "g3", "g4", "g5"], vs_wilson)},
            "W_K3": {k: mp.nstr(v, 50) for k, v in zip(["g0", "g2", "g3", "g4", "g5"], w_wilson_a)},
            "W_K3_exact_closed_forms": {
                "g0": "1/216",
                "g2": "-23/15552",
                "g3": "zeta(3)/108 - 251/46656",
                "g4": "-335/1119744",
                "g5": f"zeta(5)/216 - (23/7776)*zeta(3) + ({rat_g5_exact})",
            },
        },
        "high_n_unitarity_windows_n1_to_80": unitarity_windows,
        "double_copy_sign_change": {
            "R2_K3_x": "(10 - c)/40 * x^2  (nonnegative for all c <= 10 -> NO sign change at n=2)",
            "smallest_sign_change_level": 3,
            "R3_K3_universal_probe": {"x": "(1 - c)/3", "value": "-c^2*(c - 2)*(c^2 - 7*c - 14)/2880"},
            "fixed_angle_n4_x0": "c/56  (kills all c < 0)",
            "fixed_angle_n5_x1over5": "-c/140  (kills all c > 0)",
            "theorem_D_n7_tm3_slope": "1/3150",
            "samples": k3_n3_samples,
        },
        "maximal_susy_6pt_parabola": {
            "f_K3_exact_defect": "-c*(c + 502)/93312",
            "f_K3_verdict": "STRICTLY_EXCLUDED_ALL_UNITARY_c_NE_0 (and c > 0 lies strictly BELOW parabola -> excluded even as multi-graviton mixture!)",
            "K2_and_K3_all_6_pairs_on_parabola": parabola_2param,
        },
    }, witnesses


# =============================================================================
# MISSION 2: Computational 5-Point Factorization Siege & h_VS Extraction
# =============================================================================

def _build_5pt_kinematics_and_shift_group():
    """Build exact 5-point BCJ matrices M_cyc, M_swap and contiguous shift matrices T_1..T_5."""
    s12, s23, s34, s45, s51 = sp.symbols("s12 s23 s34 s45 s51")
    vars5 = [s12, s23, s34, s45, s51]
    s13 = s45 - s12 - s23
    s24 = s51 - s23 - s34
    s35 = s12 - s34 - s45
    s14 = s23 - s45 - s51
    s25 = s34 - s51 - s12
    Smap = {
        (1, 2): s12, (2, 3): s23, (3, 4): s34, (4, 5): s45, (5, 1): s51,
        (1, 3): s13, (2, 4): s24, (3, 5): s35, (1, 4): s14, (2, 5): s25,
    }
    def s_of(i: int, j: int) -> sp.Expr:
        return Smap[(i, j)] if (i, j) in Smap else Smap[(j, i)]

    def canon(perm: Tuple[int, ...]) -> Tuple[Tuple[int, ...], int]:
        idx = perm.index(1)
        p = perm[idx:] + perm[:idx]
        pr = (1,) + tuple(reversed(p[1:]))
        return (p, 1) if p < pr else (pr, -1)

    all_canons = sorted(set(canon(p)[0] for p in itertools.permutations([1, 2, 3, 4, 5])))
    A_syms = {p: sp.Symbol("A_" + "".join(map(str, p))) for p in all_canons}
    def A_of(perm: Tuple[int, ...]) -> sp.Expr:
        c, sgn = canon(perm)
        return sgn * A_syms[c]

    eqs = []
    for p in itertools.permutations([1, 2, 3, 4, 5]):
        if p[0] != 1:
            continue
        a, b, c, d, e = p
        eqs.append(
            s_of(a, b) * A_of((a, b, c, d, e))
            + (s_of(a, b) + s_of(b, c)) * A_of((a, c, b, d, e))
            + (s_of(a, b) + s_of(b, c) + s_of(b, d)) * A_of((a, c, d, b, e))
        )

    A1, A2 = A_syms[(1, 2, 3, 4, 5)], A_syms[(1, 3, 2, 4, 5)]
    sol = sp.solve(eqs, [v for v in A_syms.values() if v not in (A1, A2)])

    def M_of_perm(pmap: Dict[int, int]) -> sp.Matrix:
        p1 = tuple(pmap[i] for i in (1, 2, 3, 4, 5))
        p2 = tuple(pmap[i] for i in (1, 3, 2, 4, 5))
        rows = []
        for p in (p1, p2):
            expr = A_of(p).subs(sol)
            rows.append([sp.simplify(expr.subs({A1: 1, A2: 0})), sp.simplify(expr.subs({A1: 0, A2: 1}))])
        return sp.Matrix(rows)

    p_cyc = {1: 2, 2: 3, 3: 4, 4: 5, 5: 1}
    p_swap = {1: 2, 2: 1, 3: 3, 4: 4, 5: 5}
    M_cyc = M_of_perm(p_cyc)
    M_swap = M_of_perm(p_swap)
    P_cyc = sp.simplify(M_cyc.T.inv())

    # Exact IBP derivation of T_1(s) (shift s12 -> s12 - 1):
    F1_s, F2_s = sp.symbols("F1 F2")
    J0 = F1_s / (s12 * s34)
    J1 = F2_s / (s13 * s24)
    J_11100 = (s12 * J0 + s24 * J1) / (s12 + s23 + s24 - 1)
    J_01010 = (s34 * J0 + s24 * J1) / s45
    J_11010 = (-s34 * J_11100 + s12 * J_01010 - s24 * J1) / (s12 + s23 - s45 - 1)
    J_2111m1 = (s45 * J_11010 - s34 * J_11100) / s24
    F1_e1 = (s12 - 1) * s34 * J_11100
    F2_e1 = (s13 + 1) * s24 * J_2111m1
    T1 = sp.Matrix([
        [sp.cancel(F1_e1.subs({F1_s: 1, F2_s: 0})), sp.cancel(F1_e1.subs({F1_s: 0, F2_s: 1}))],
        [sp.cancel(F2_e1.subs({F1_s: 1, F2_s: 0})), sp.cancel(F2_e1.subs({F1_s: 0, F2_s: 1}))],
    ])
    def sub_cyc(expr: sp.Expr) -> sp.Expr:
        return expr.subs({s12: s23, s23: s34, s34: s45, s45: s51, s51: s12}, simultaneous=True)

    T_list = [T1]
    for k in range(1, 5):
        Pk_sh = P_cyc.subs(vars5[k], vars5[k] - 1)
        T_list.append(sp.simplify(Pk_sh.inv() * T_list[-1].applyfunc(sub_cyc) * P_cyc))

    return {
        "vars5": vars5,
        "s_of": s_of,
        "A_of": A_of,
        "A1": A1,
        "A2": A2,
        "sol": sol,
        "p_cyc": p_cyc,
        "p_swap": p_swap,
        "M_cyc": M_cyc,
        "M_swap": M_swap,
        "P_cyc": P_cyc,
        "T_list": T_list,
    }


def eval_3f2_mp(A: mp.mpf, B: mp.mpf, C: mp.mpf, D: mp.mpf, E: mp.mpf) -> mp.mpf:
    S = D + E - A - B - C
    for val, mode in sorted([(float(S), "S"), (float(A), "A"), (float(B), "B"), (float(C), "C")], reverse=True):
        if val > 0.2:
            if mode == "S":
                return mp.hyper([A, B, C], [D, E], 1)
            if mode == "A":
                return (
                    mp.gamma(D) * mp.gamma(E) * mp.gamma(S) / (mp.gamma(A) * mp.gamma(S + B) * mp.gamma(S + C))
                    * mp.hyper([D - A, E - A, S], [S + B, S + C], 1)
                )
            if mode == "B":
                return (
                    mp.gamma(D) * mp.gamma(E) * mp.gamma(S) / (mp.gamma(B) * mp.gamma(S + A) * mp.gamma(S + C))
                    * mp.hyper([D - B, E - B, S], [S + A, S + C], 1)
                )
            return (
                mp.gamma(D) * mp.gamma(E) * mp.gamma(S) / (mp.gamma(C) * mp.gamma(S + A) * mp.gamma(S + B))
                * mp.hyper([D - C, E - C, S], [S + A, S + B], 1)
            )
    raise ValueError(f"Slow 3F2 convergence: {[float(x) for x in (S, A, B, C)]}")


def F1_F2_mp(sv: List[mp.mpf]) -> Tuple[mp.mpf, mp.mpf]:
    a, b, c, d, e = sv
    s13x, s24x = d - a - b, e - b - c
    f1 = (
        a * c
        * (mp.gamma(-a) * mp.gamma(1 - b) / mp.gamma(1 - a - b))
        * (mp.gamma(1 - d) * mp.gamma(-c) / mp.gamma(1 - d - c))
        * eval_3f2_mp(-a, 1 - d, s24x, 1 - a - b, 1 - d - c)
    )
    f2 = (
        s13x * s24x
        * (mp.gamma(1 - a) * mp.gamma(1 - b) / mp.gamma(2 - a - b))
        * (mp.gamma(1 - d) * mp.gamma(1 - c) / mp.gamma(2 - d - c))
        * eval_3f2_mp(1 - a, 1 - d, 1 + s24x, 2 - a - b, 2 - d - c)
    )
    return f1, f2


def run_mission2_5pt_siege() -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    print("[Mission 2] Launching 5-point open, closed KLT (L != R), and h_VS = M_4(g,g,g,X_1) siege...")
    t0 = time.time()
    witnesses: List[Dict[str, Any]] = []

    kin = _build_5pt_kinematics_and_shift_group()
    vars5 = kin["vars5"]
    s12, s23, s34, s45, s51 = vars5
    s_of = kin["s_of"]
    A_of, A1, A2, sol = kin["A_of"], kin["A1"], kin["A2"], kin["sol"]
    p_cyc, p_swap = kin["p_cyc"], kin["p_swap"]
    M_cyc, M_swap, P_cyc = kin["M_cyc"], kin["M_swap"], kin["P_cyc"]
    T_list = kin["T_list"]

    # ------------------------------------------------------------------
    # Verify all 5 shift matrices T_1..T_5 AND Universal KLT Shift Theorem to 35 digits!
    # ------------------------------------------------------------------
    A_lam = {}
    for p in [(1, 2, 3, 4, 5), (1, 3, 2, 4, 5), (2, 1, 4, 3, 5), (2, 4, 1, 3, 5), (3, 1, 4, 2, 5), (3, 4, 1, 2, 5)]:
        expr = A_of(p).subs(sol)
        A_lam[p] = (
            sp.lambdify(vars5, expr.subs({A1: 1, A2: 0}), "mpmath"),
            sp.lambdify(vars5, expr.subs({A1: 0, A2: 1}), "mpmath"),
        )
    S_lam = {(i, j): sp.lambdify(vars5, s_of(i, j), "mpmath") for i in range(1, 6) for j in range(1, 6) if i != j}

    def V_sigma_mp(perm: Tuple[int, ...], args: List[mp.mpf]) -> List[mp.mpf]:
        ch = [S_lam[(perm[i], perm[(i + 1) % 5])](*args) for i in range(5)]
        f1, f2 = F1_F2_mp(ch)
        p23 = (perm[0], perm[2], perm[1], perm[3], perm[4])
        v1 = (A_lam[perm][0](*args), A_lam[perm][1](*args))
        v2 = (A_lam[p23][0](*args), A_lam[p23][1](*args))
        return [f1 * v1[0] + f2 * v2[0], f1 * v1[1] + f2 * v2[1]]

    with mp.workdps(40):
        s0 = [mp.mpf(x) for x in ["-0.31", "-0.27", "-0.19", "-0.23", "-0.67"]]
        f1_0, f2_0 = F1_F2_mp(s0)
        shift_errs = {}
        for k in range(5):
            sh = [1 if i == k else 0 for i in range(5)]
            f1_sh, f2_sh = F1_F2_mp([s0[i] - sh[i] for i in range(5)])
            Tk_n = [[mp.mpf(sp.lambdify(vars5, T_list[k][i, j], "mpmath")(*s0)) for j in range(2)] for i in range(2)]
            e1 = abs(f1_sh - (Tk_n[0][0] * f1_0 + Tk_n[0][1] * f2_0))
            e2 = abs(f2_sh - (Tk_n[1][0] * f1_0 + Tk_n[1][1] * f2_0))
            assert e1 < mp.mpf("1e-35") and e2 < mp.mpf("1e-35")
            shift_errs[f"T_{k+1}"] = float(max(e1, e2))

        # Universal KLT Shift Theorem check across all 4 KLT orderings!
        T1_n = [[mp.mpf(sp.lambdify(vars5, T_list[0][i, j], "mpmath")(*s0)) for j in range(2)] for i in range(2)]
        s0_e1 = [s0[0] - 1, s0[1], s0[2], s0[3], s0[4]]
        klt_shift_checks = {}
        for perm, expected_sign in [((1, 2, 3, 4, 5), 1), ((1, 3, 2, 4, 5), 1), ((2, 1, 4, 3, 5), -1), ((3, 1, 4, 2, 5), -1)]:
            v0 = V_sigma_mp(perm, s0)
            vsh = V_sigma_mp(perm, s0_e1)
            pred = [expected_sign * (T1_n[i][0] * v0[0] + T1_n[i][1] * v0[1]) for i in range(2)]
            err = max(abs(vsh[0] - pred[0]), abs(vsh[1] - pred[1]))
            assert err < mp.mpf("1e-35"), f"Universal KLT shift failed for {perm}: {err}"
            klt_shift_checks[str(perm)] = {"sign": expected_sign, "max_abs_err_40d": float(err)}

    print(f"  [2-Setup] Verified all 5 shift matrices T_1..T_5 & Universal KLT Shift Theorem to < 1e-35!")

    # Compile mod PRIME evaluators for exact finite-field linear algebra
    def compile_mat_mod(mat: sp.Matrix):
        return [
            [
                (
                    sp.lambdify(vars5, sp.fraction(sp.together(mat[i, j]))[0], "math"),
                    sp.lambdify(vars5, sp.fraction(sp.together(mat[i, j]))[1], "math"),
                )
                for j in range(2)
            ]
            for i in range(2)
        ]

    T_mod = [compile_mat_mod(T) for T in T_list]
    T_inv_mod = [compile_mat_mod(sp.simplify(T.inv())) for T in T_list]
    P_cyc_mod = compile_mat_mod(P_cyc)
    M_cyc_mod = compile_mat_mod(M_cyc)
    M_swap_mod = compile_mat_mod(M_swap)

    def eval_mat_mod(compiled, pt):
        out = [[0, 0], [0, 0]]
        for i in range(2):
            for j in range(2):
                d = int(compiled[i][j][1](*pt)) % PRIME
                assert d != 0
                out[i][j] = (int(compiled[i][j][0](*pt)) % PRIME) * inv_mod(d) % PRIME
        return out

    def mat_mul2(A, B):
        return [[(A[i][0] * B[0][j] + A[i][1] * B[1][j]) % PRIME for j in range(2)] for i in range(2)]

    def shift_mat_mod(shift_vec: Tuple[int, ...], pt):
        cur_pt = list(pt)
        M = [[1, 0], [0, 1]]
        for k in range(5):
            ak = shift_vec[k]
            while ak > 0:
                M = mat_mul2(eval_mat_mod(T_mod[k], cur_pt), M)
                cur_pt[k] -= 1
                ak -= 1
            while ak < 0:
                cur_pt[k] += 1
                M = mat_mul2(eval_mat_mod(T_inv_mod[k], cur_pt), M)
                ak += 1
        return M

    # ------------------------------------------------------------------
    # PART A1: 5-Point Open Superstring Shifted Disk Integral Siege
    # ------------------------------------------------------------------
    def run_open_box(label: str, shifts: List[Tuple[int, ...]]) -> Dict[str, Any]:
        n_sh = len(shifts)
        n_vars = 4 * n_sh
        rng = random.Random(2026)
        pts = [tuple(rng.randint(10000, 900000) for _ in range(5)) for _ in range(n_sh + 15)]
        rows = []
        for pt in pts:
            pt_cyc = (pt[1], pt[2], pt[3], pt[4], pt[0])
            pt_ref = (pt[2], pt[1], pt[0], pt[4], pt[3])
            P = eval_mat_mod(P_cyc_mod, pt)
            Ts_0 = [shift_mat_mod(sh, pt) for sh in shifts]
            Ts_c = [shift_mat_mod(sh, pt_cyc) for sh in shifts]
            Ts_r = [shift_mat_mod(sh, pt_ref) for sh in shifts]
            for i in range(2):
                for j in range(2):
                    rc, rr = [0] * n_vars, [0] * n_vars
                    for idx in range(n_sh):
                        base = 4 * idx
                        T0, TcP, Tr = Ts_0[idx], mat_mul2(Ts_c[idx], P), Ts_r[idx]
                        for k in range(2):
                            rc[base + 2 * i + k] = (rc[base + 2 * i + k] + TcP[k][j]) % PRIME
                            rr[base + 2 * i + k] = (rr[base + 2 * i + k] + Tr[k][j] - T0[k][j]) % PRIME
                        for p in range(2):
                            for q in range(2):
                                rc[base + 2 * p + q] = (rc[base + 2 * p + q] - P[i][p] * T0[q][j]) % PRIME
                    rows.append(rc)
                    rows.append(rr)

        _, ns_d5 = nullspace_mod(rows, n_vars)
        fresh = [tuple(rng.randint(10000, 900000) for _ in range(5)) for _ in range(6)]
        def count_distinct(ns_list):
            ev_rows = []
            for vec in ns_list:
                ev = []
                for pt in fresh:
                    Ts_0 = [shift_mat_mod(sh, pt) for sh in shifts]
                    R_pt = [[0, 0], [0, 0]]
                    for idx in range(n_sh):
                        base = 4 * idx
                        Ca = [[vec[base], vec[base + 1]], [vec[base + 2], vec[base + 3]]]
                        prod = mat_mul2(Ca, Ts_0[idx])
                        for i in range(2):
                            for j in range(2):
                                R_pt[i][j] = (R_pt[i][j] + prod[i][j]) % PRIME
                    ev.extend([R_pt[0][0], R_pt[0][1], R_pt[1][0], R_pt[1][1]])
                ev_rows.append(ev)
            return nullspace_mod(ev_rows, len(ev_rows[0]))[0] if ev_rows else 0

        dist_d5 = count_distinct(ns_d5)

        # Add s_45 = 0 massless factorization (F2 cancellation + (s34, s51)-independence)
        rows_fac = list(rows)
        fac_pts_added = 0
        for _ in range(n_sh + 15):
            a12 = rng.randint(10000, 900000)
            a23 = rng.randint(10000, 900000)
            ptA = (a12, a23, rng.randint(10000, 900000), 0, rng.randint(10000, 900000))
            ptB = (a12, a23, rng.randint(10000, 900000), 0, rng.randint(10000, 900000))
            Ts_A = [shift_mat_mod(sh, ptA) for sh in shifts]
            Ts_B = [shift_mat_mod(sh, ptB) for sh in shifts]
            lam = (a12 * inv_mod((-a12 - a23) % PRIME)) % PRIME
            r_fa, r_fb = [0] * n_vars, [0] * n_vars
            for idx in range(n_sh):
                base = 4 * idx
                TA, TB = Ts_A[idx], Ts_B[idx]
                for k in range(2):
                    c_fa = (TA[k][1] - lam * TA[k][0]) % PRIME
                    r_fa[base + k] = (r_fa[base + k] + c_fa) % PRIME
                    r_fa[base + 2 + k] = (r_fa[base + 2 + k] + lam * c_fa) % PRIME
                    c_fb = (TA[k][0] - TB[k][0]) % PRIME
                    r_fb[base + k] = (r_fb[base + k] + c_fb) % PRIME
                    r_fb[base + 2 + k] = (r_fb[base + 2 + k] + lam * c_fb) % PRIME
            rows_fac.append(r_fa)
            rows_fac.append(r_fb)
            fac_pts_added += 1
        assert fac_pts_added == n_sh + 15
        _, ns_fac = nullspace_mod(rows_fac, n_vars)
        dist_fac = count_distinct(ns_fac)
        assert dist_fac == 1, f"Expected unique undeformed open superstring in {label}, got {dist_fac}!"
        return {
            "box": label,
            "num_shifts": n_sh,
            "num_parameters": n_vars,
            "distinct_D5_invariant_before_factorization": dist_d5,
            "distinct_after_s45_eq_0_factorization": dist_fac,
            "unique_undeformed_open_superstring": (dist_fac == 1),
        }

    sh1 = [(a1, a2, a3, a4, a5) for a1 in range(2) for a2 in range(2 - a1) for a3 in range(2 - a1 - a2) for a4 in range(2 - a1 - a2 - a3) for a5 in range(2 - a1 - a2 - a3 - a4)]
    sh2 = [(a1, a2, a3, a4, a5) for a1 in range(3) for a2 in range(3 - a1) for a3 in range(3 - a1 - a2) for a4 in range(3 - a1 - a2 - a3) for a5 in range(3 - a1 - a2 - a3 - a4)]
    sh3 = [(a1, a2, a3, a4, a5) for a1 in range(4) for a2 in range(4 - a1) for a3 in range(4 - a1 - a2) for a4 in range(4 - a1 - a2 - a3) for a5 in range(4 - a1 - a2 - a3 - a4)]
    # Also signed shifts with a_4 >= 0 (no s_45 = -1 tachyon pole!) and sum|a_i| <= 2:
    sh_signed_a4ge0 = [v for v in itertools.product([-1, 0, 1], repeat=5) if v[3] >= 0 and sum(abs(x) for x in v) <= 2]

    open_superstring_boxes = [
        run_open_box("a_i >= 0, sum <= 1", sh1),
        run_open_box("a_i >= 0, sum <= 2", sh2),
        run_open_box("a_i >= 0, sum <= 3", sh3),
        run_open_box("a_i in {-1,0,1}, a_4 >= 0, sum|a_i| <= 2", sh_signed_a4ge0),
    ]
    print(f"  [2A-OpenSuperstring] ALL 4 boxes (up to 224 params) -> EXACT dim = 1 (pure open superstring ONLY)!")

    # Verify the exact degree-2 non-scalar D_5-intertwiner P_2(s) (Schlotterer-Stieberger alpha'^2 F^4):
    P2_intertwiner = sp.Matrix([
        [-s12 * s34 + s12 * s51 + s34 * s45, -(s12 + s23 - s45) * (s23 + s34 - s51)],
        [s12 * s34, s12 * s23 + s12 * s34 + s23 * s34 + s45 * s51],
    ])
    def sub_cyc(expr: sp.Expr) -> sp.Expr:
        return expr.subs({s12: s23, s23: s34, s34: s45, s45: s51, s51: s12}, simultaneous=True)
    # Check P2(rho(s)) * M_cyc(s) == M_cyc(s) * P2(s):
    assert sp.simplify(P2_intertwiner.applyfunc(sub_cyc) * M_cyc - M_cyc * P2_intertwiner) == sp.zeros(2, 2)
    # Check collinear s45=0 eigenvalue = s12 * s23 (independent of s34, s51!):
    vcol_row = sp.Matrix([[1, s12 / (s45 - s12 - s23)]])
    p2_col = (vcol_row * P2_intertwiner.T).subs(s45, 0)
    assert sp.simplify(p2_col[0, 0] - s12 * s23) == 0
    assert sp.simplify(p2_col[0, 1] - s12 * s23 * (s12 / (-s12 - s23))) == 0

    # ------------------------------------------------------------------
    # PART A2: Scalar Veneziano u-Variable 5-Point Satellite Z_5 + eps*I[P_sat]
    # ------------------------------------------------------------------
    # P_sat(u) = (sum_{cyc} u_i u_{i+1}) - 1 -> P_sat|_{u45=0} = u(1-u)!
    monoms_psat = [
        (1, 1, 0, 0, -1, 1),
        (0, 1, 0, 1, -2, 1),
        (0, 0, 1, 1, -1, 1),
        (0, 0, 1, 0, 1, 1),
        (1, 0, 0, 0, 1, 1),
        (0, 0, 0, 0, 0, -1),
    ]
    s24_sym = s51 - s23 - s34
    def double_res_monom(a, b, c, d, e, n, m):
        total = sp.Integer(0)
        for k in range(0, min(n - c, m - a) + 1):
            pk = sp.rf(s24_sym - e, k) / sp.factorial(k)
            r1 = m - a - k
            res1 = sp.prod(s23 - b + j for j in range(1, r1 + 1)) / sp.factorial(r1)
            r2 = n - c - k
            res2 = sp.prod(s34 - d + j for j in range(1, r2 + 1)) / sp.factorial(r2)
            total += pk * res1 * res2
        return sp.expand(total)

    dr_table = []
    for n in range(4):
        for m in range(4):
            dr_z5 = double_res_monom(0, 0, 0, 0, 0, n, m)
            dr_ps = sp.expand(sum(co * double_res_monom(a, b, c, d, e, n, m) for a, b, c, d, e, co in monoms_psat))
            deg_z5 = int(sp.Poly(dr_z5, s23, s34, s51).total_degree()) if dr_z5 != 0 else -1
            deg_ps = int(sp.Poly(dr_ps, s23, s34, s51).total_degree()) if dr_ps != 0 else -1
            assert deg_ps < deg_z5
            dr_table.append({"n": n, "m": m, "deg_Z5": deg_z5, "deg_I_Psat": deg_ps})

    # Exact level-(1,1) tensor decomposition: s23 = a, s34 = b, s51 = c - (1 - a - b)/2
    a_s, b_s, c_s, eps_s = sp.symbols("a b c eps")
    dr11_z5 = double_res_monom(0, 0, 0, 0, 0, 1, 1).subs({s23: a_s, s34: b_s, s51: c_s - sp.Rational(1, 2) * (1 - a_s - b_s)})
    dr11_ps = sum(co * double_res_monom(a, b, c, d, e, 1, 1) for a, b, c, d, e, co in monoms_psat).subs({s23: a_s, s34: b_s, s51: c_s - sp.Rational(1, 2) * (1 - a_s - b_s)})
    dr11_comb = sp.expand(dr11_z5 + eps_s * dr11_ps)
    assert sp.expand(dr11_comb - (a_s * b_s + c_s + (sp.Rational(1, 2) + eps_s) * (a_s + b_s) + (sp.Rational(1, 2) + 5 * eps_s))) == 0
    dr11_at_mhalf = sp.expand(dr11_comb.subs(eps_s, sp.Rational(-1, 2)))
    assert dr11_at_mhalf == a_s * b_s + c_s - 2

    witnesses.append({
        "witness_id": "P3_W04_ScalarVeneziano_5pt_uVar_Level11_ExtremePoint_Obstruction",
        "family": "Scalar_5pt_uVar_Satellite_Z5_plus_eps_I_Psat",
        "test": "Mission2A_5pt_Level11_Factorization_CauchySchwarz",
        "theorem_statement": (
            "The cyclic, local, Regge-bounded 5-point u-variable satellite Z_5 + eps*I[P_sat] (with P_sat = sum_{cyc} u_i u_{i+1} - 1) "
            "factorizes at s_45=0 onto B(-s,-t) + eps*B(1-s,1-t) and has strictly polynomial double residues at all (m,n). "
            "At level 1 (m=1), the 4-point scalar coupling is g_0^2 = 1/2 + eps (vanishing at the extreme point eps = -1/2). "
            "Yet the exact (m=1, n=1) double residue is a*b + c + (1/2 + eps)*(a + b) + (1/2 + 5*eps), whose (J_1=0, J_2=0) "
            "scalar-scalar constant term equals -2 != 0 at eps = -1/2, violating 5-point factorization / Cauchy-Schwarz!"
        ),
        "level1_4pt_g0_sq": "1/2 + eps",
        "level11_scalar_scalar_coeff": "1/2 + 5*eps",
        "at_eps_neg_half": {"g0_sq": 0, "scalar_scalar_double_res": -2},
        "lean_proof_hint": "At eps = -1/2: 1/2 + eps = 0 while 1/2 + 5*eps = -2 != 0; immediate by norm_num.",
    })
    print("  [2A-ScalarVeneziano] Explicit local u-var 5-pt satellite constructed & level-(1,1) obstruction proved at eps=-1/2!")

    # ------------------------------------------------------------------
    # PART B: 5-Point Closed-String KLT Bilinear Siege (INCLUDING L != R & Negative Shifts!)
    # ------------------------------------------------------------------
    def perm_s_pt(pt, pmap):
        s12v, s23v, s34v, s45v, s51v = pt
        d = {
            (1, 2): s12v, (2, 3): s23v, (3, 4): s34v, (4, 5): s45v, (5, 1): s51v,
            (1, 3): s45v - s12v - s23v, (2, 4): s51v - s23v - s34v,
            (3, 5): s12v - s34v - s45v, (1, 4): s23v - s45v - s51v, (2, 5): s34v - s51v - s12v,
        }
        def g(i, j): return d[(i, j)] if (i, j) in d else d[(j, i)]
        return (g(pmap[1], pmap[2]), g(pmap[2], pmap[3]), g(pmap[3], pmap[4]), g(pmap[4], pmap[5]), g(pmap[5], pmap[1]))

    def bilin_4x3(L, R):
        return [
            [L[i][0] * R[j][0] % PRIME, (L[i][0] * R[j][1] + L[i][1] * R[j][0]) % PRIME, L[i][1] * R[j][1] % PRIME]
            for i in range(2) for j in range(2)
        ]

    def K4_of(M):
        return [[M[a][i] * M[b][j] % PRIME for a in range(2) for b in range(2)] for i in range(2) for j in range(2)]

    def S3_of(M):
        a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
        return [
            [a * a % PRIME, 2 * a * c % PRIME, c * c % PRIME],
            [a * b % PRIME, (a * d + b * c) % PRIME, c * d % PRIME],
            [b * b % PRIME, 2 * b * d % PRIME, d * d % PRIME],
        ]

    def mm(A, B):
        r, k, c = len(A), len(B), len(B[0])
        return [[sum(A[i][m] * B[m][j] for m in range(k)) % PRIME for j in range(c)] for i in range(r)]

    def run_closed_klt_box(label: str, shifts_L: List[Tuple[int, ...]], shifts_R: List[Tuple[int, ...]]) -> Dict[str, Any]:
        nL, nR = len(shifts_L), len(shifts_R)
        n_vars = nL * nR
        rng = random.Random(31415)
        n_pts = max(18, (n_vars // 10) + 10)
        pts = [tuple(rng.randint(10000, 900000) for _ in range(5)) for _ in range(n_pts)]
        rows = []
        for pt in pts:
            TL0 = [shift_mat_mod(sh, pt) for sh in shifts_L]
            TR0 = [shift_mat_mod(sh, pt) for sh in shifts_R]
            B0 = [bilin_4x3(TL0[a], TR0[b]) for a in range(nL) for b in range(nR)]
            for pmap, Mcomp in [(p_cyc, M_cyc_mod), (p_swap, M_swap_mod)]:
                pt_p = perm_s_pt(pt, pmap)
                Mp = eval_mat_mod(Mcomp, pt)
                S3, K4 = S3_of(Mp), K4_of(Mp)
                TLp = [shift_mat_mod(sh, pt_p) for sh in shifts_L]
                TRp = [shift_mat_mod(sh, pt_p) for sh in shifts_R]
                Bp = [bilin_4x3(TLp[a], TRp[b]) for a in range(nL) for b in range(nR)]
                diffs = []
                for idx in range(n_vars):
                    X, Y = mm(B0[idx], S3), mm(K4, Bp[idx])
                    diffs.append([(X[i][j] - Y[i][j]) % PRIME for i in range(4) for j in range(3)])
                for eq_i in range(12):
                    rows.append([diffs[idx][eq_i] for idx in range(n_vars)])
        _, ns = nullspace_mod(rows, n_vars)
        fresh = [tuple(rng.randint(10000, 900000) for _ in range(5)) for _ in range(4)]
        ev_rows = []
        for vec in ns:
            ev = []
            for pt in fresh:
                TL0 = [shift_mat_mod(sh, pt) for sh in shifts_L]
                TR0 = [shift_mat_mod(sh, pt) for sh in shifts_R]
                Btot = [[0] * 3 for _ in range(4)]
                for idx, coeff in enumerate(vec):
                    if coeff == 0:
                        continue
                    a, b = divmod(idx, nR)
                    Bab = bilin_4x3(TL0[a], TR0[b])
                    for i in range(4):
                        for j in range(3):
                            Btot[i][j] = (Btot[i][j] + coeff * Bab[i][j]) % PRIME
                ev.extend([Btot[i][j] for i in range(4) for j in range(3)])
            ev_rows.append(ev)
        n_dist = nullspace_mod(ev_rows, len(ev_rows[0]))[0] if ev_rows else 0
        assert n_dist == 1, f"Expected unique undeformed M_5^VS in {label}, got {n_dist}"
        return {
            "box": label,
            "left_basis_size": nL,
            "right_basis_size": nR,
            "total_non_symmetric_C_ab_params": n_vars,
            "S5_invariant_raw_null": len(ns),
            "distinct_S5_invariant_closed_amplitudes": n_dist,
            "unique_undeformed_M5_VS": (n_dist == 1),
        }

    sh_pm1 = [(0, 0, 0, 0, 0)] + [tuple(sgn if i == k else 0 for i in range(5)) for k in range(5) for sgn in (1, -1)]
    closed_klt_boxes = [
        run_closed_klt_box("pos1 x pos1 (sum<=1, 6x6)", sh1, sh1),
        run_closed_klt_box("pm1 x pm1 (a_i in {-1,0,1}, sum|a|<=1, INCLUDES L!=R & neg shifts!)", sh_pm1, sh_pm1),
        run_closed_klt_box("pos2 x pm1 (asymmetric 21x11)", sh2, sh_pm1),
        run_closed_klt_box("pos2 x pos2 (sum<=2, 21x21 non-sym)", sh2, sh2),
    ]
    print("  [2B-ClosedKLT] ALL 4 non-symmetric KLT boxes (up to 441 params, incl. neg shifts) -> EXACT dim = 1 by S_5 alone!")

    # Also record exact S_5 3x3 intertwiner dimensions for degrees 0, 1, 2, 3:
    intertwiner_dims = []
    rng_int = random.Random(99)
    for deg in range(4):
        exps = []
        for d in range(deg + 1):
            for comb in itertools.combinations_with_replacement(range(5), d):
                e = [0] * 5
                for idx in comb:
                    e[idx] += 1
                exps.append(tuple(e))
        n_m = len(exps)
        n_vars = 9 * n_m
        pts_i = [tuple(rng_int.randint(1000, 90000) for _ in range(5)) for _ in range(n_m + 10)]
        rows_i, sc_rows_i = [], []
        for pt in pts_i:
            mv = [math.prod(pow(pt[k], e[k], PRIME) for k in range(5)) % PRIME for e in exps]
            for pmap, Mcomp in [(p_cyc, M_cyc_mod), (p_swap, M_swap_mod)]:
                pt_p = perm_s_pt(pt, pmap)
                mv_p = [math.prod(pow(pt_p[k] % PRIME, e[k], PRIME) for k in range(5)) % PRIME for e in exps]
                sc_rows_i.append([(mv[idx] - mv_p[idx]) % PRIME for idx in range(n_m)])
                S3 = S3_of(eval_mat_mod(Mcomp, pt))
                for a_i in range(3):
                    for b_i in range(3):
                        row = [0] * n_vars
                        for k in range(3):
                            blk1 = (3 * a_i + k) * n_m
                            c1 = S3[k][b_i]
                            if c1:
                                for idx in range(n_m):
                                    row[blk1 + idx] = (row[blk1 + idx] + c1 * mv[idx]) % PRIME
                            blk2 = (3 * k + b_i) * n_m
                            c2 = (-S3[a_i][k]) % PRIME
                            if c2:
                                for idx in range(n_m):
                                    row[blk2 + idx] = (row[blk2 + idx] + c2 * mv_p[idx]) % PRIME
                        rows_i.append(row)
        rk_tot, _ = nullspace_mod(rows_i, n_vars)
        rk_sc, _ = nullspace_mod(sc_rows_i, n_m)
        tot_d, sc_d = n_vars - rk_tot, n_m - rk_sc
        intertwiner_dims.append({"deg": deg, "total": tot_d, "scalar_qI3": sc_d, "non_scalar": tot_d - sc_d})
    assert [x["non_scalar"] for x in intertwiner_dims] == [0, 0, 0, 1]

    # ------------------------------------------------------------------
    # PART C: Extract h_VS = M_4(g, g, g, X_1) at s_45=1 & Theorem-B Classification!
    # ------------------------------------------------------------------
    with mp.workdps(40):
        def G_VS_num(args: List[mp.mpf]) -> List[List[mp.mpf]]:
            L1, R1 = V_sigma_mp((1, 2, 3, 4, 5), args), V_sigma_mp((2, 1, 4, 3, 5), args)
            L2, R2 = V_sigma_mp((1, 3, 2, 4, 5), args), V_sigma_mp((3, 1, 4, 2, 5), args)
            k1 = mp.sin(mp.pi * S_lam[(1, 2)](*args)) * mp.sin(mp.pi * S_lam[(3, 4)](*args)) / (mp.pi**2)
            k2 = mp.sin(mp.pi * S_lam[(1, 3)](*args)) * mp.sin(mp.pi * S_lam[(2, 4)](*args)) / (mp.pi**2)
            return [[k1 * L1[a] * R1[b] + k2 * L2[a] * R2[b] for b in range(2)] for a in range(2)]

        sv, tv = mp.mpf("-0.31"), mp.mpf("-0.27")
        uv = 1 - sv - tv
        eps_r = mp.mpf("1e-18")
        H_VS_exact = sv * tv * uv * mp.gamma(1 - sv) * mp.gamma(1 - tv) * mp.gamma(1 - uv) / (mp.gamma(1 + sv) * mp.gamma(1 + tv) * mp.gamma(1 + uv))
        h_VS_extractions = []
        for lbl, s34v, s51v in [("ptA", mp.mpf("-0.19"), mp.mpf("-0.67")), ("ptB", mp.mpf("-0.43"), mp.mpf("-0.81"))]:
            args = [sv, tv, s34v, 1 + eps_r, s51v]
            G = G_VS_num(args)
            R = [[eps_r * G[a][b] for b in range(2)] for a in range(2)]  # +Res_{s45=1} G^VS
            s24v = s51v - tv - s34v
            # Verify exact rank-1 matrix R = [s34, -s24]^T [s34, -s24] * H_VS_exact!
            pred = [
                [s34v * s34v * H_VS_exact, -s34v * s24v * H_VS_exact],
                [-s34v * s24v * H_VS_exact, s24v * s24v * H_VS_exact],
            ]
            rel_err = max(abs(R[a][b] - pred[a][b]) / abs(pred[a][b]) for a in range(2) for b in range(2))
            det_rel = abs((R[0][0] * R[1][1] - R[0][1] * R[1][0]) / (R[0][0] * R[1][1]))
            assert rel_err < mp.mpf("1e-16") and det_rel < mp.mpf("1e-16")
            h_VS_extractions.append({
                "point": lbl,
                "s34": float(s34v),
                "s51": float(s51v),
                "rank1_det_rel": float(det_rel),
                "match_H_VS_rel_err": float(rel_err),
            })

    # Exact Theorem-B Classification of A_K^{(h)} for s + t + u = 1 (K = 0..6):
    h_class_table = []
    for K in range(7):
        mons = [(a, b) for a in range(K + 1) for b in range(K + 1 - a)]
        pts_h = [(m, -j, j - m + 1) for j in range(1, K + 1) for m in range(1, (j + 1) // 2 + 1)]
        rk_h = (
            sp.Matrix([[sp.Integer(x[0] * x[1] + x[1] * x[2] + x[2] * x[0]) ** a * sp.Integer(x[0] * x[1] * x[2]) ** b for (a, b) in mons] for x in pts_h]).rank()
            if pts_h else 0
        )
        dim_h = len(mons) - rk_h
        w_pairs = [(a, b) for b in range(1, K + 2) for a in range((b + 2) // 2, b + 1)]
        assert dim_h == len(w_pairs) == ((K + 2) ** 2) // 4
        h_class_table.append({
            "K": K,
            "dim_A_K_h": dim_h,
            "formula_floor_Kplus2_sq_over_4": ((K + 2) ** 2) // 4,
            "W_ab_1_basis_pairs": [list(p) for p in w_pairs],
        })

    # Exact level-2 mixed {gg->gg, gg->gX_1} Gram matrix formulas!
    # h_VS(s,t,u) = -(st+tu+us)*Gamma(-s)Gamma(-t)Gamma(-u)/(Gamma(1+s)Gamma(1+t)Gamma(1+u)) (s+t+u=1)
    #   m=1: 1
    #   m=2: (x^2 + 7)/16
    #   m=3: x^2*(x^2 + 5)/36
    # W_{1,1}^{(1)}: m=1: 1, m=2: (x^2 - 1)/8, m=3: x^2*(x^2 - 1)/12
    # W_{2,2}^{(1)}: m=1: 0, m=2: (9 - x^2)/24, m=3: -(x^2-1)*(x^2-4)/24
    D_s, alpha_s, beta_s = sp.symbols("D alpha beta")
    # x^2 = ((D-2)/(D-1)) P_2 + (1/(D-1)) P_0
    def spin0_D(c2, c0):
        return sp.factor(c2 / (D_s - 1) + c0)

    rho20_hVS = spin0_D(sp.Rational(1, 16), sp.Rational(7, 16))
    rho20_W11 = spin0_D(sp.Rational(1, 8), sp.Rational(-1, 8))
    rho20_W22 = spin0_D(sp.Rational(-1, 24), sp.Rational(9, 24))
    assert sp.simplify(rho20_hVS - (7 * D_s - 6) / (16 * (D_s - 1))) == 0
    assert sp.simplify(rho20_W11 - -(D_s - 2) / (8 * (D_s - 1))) == 0
    assert sp.simplify(rho20_W22 - (9 * D_s - 10) / (24 * (D_s - 1))) == 0

    alpha_kill = sp.factor(-rho20_hVS / rho20_W11)
    beta_kill = sp.factor(-rho20_hVS / rho20_W22)
    assert alpha_kill.subs(D_s, 10) == 4 and alpha_kill.subs(D_s, 4) == sp.Rational(11, 2)
    assert beta_kill.subs(D_s, 10) == sp.Rational(-6, 5) and beta_kill.subs(D_s, 4) == sp.Rational(-33, 26)

    witnesses.append({
        "witness_id": "P3_W05_hVS_3gX1_TheoremB_and_Gram_Coupling",
        "family": "h_VS_3g_plus_X1_and_Mixed_Gram_System",
        "test": "Mission2C_hVS_Extraction_and_Classification",
        "theorem_statement": (
            "From Res_{s_45=1} M_5^{VS}, the stripped 3-graviton + X_1 amplitude is "
            "h_VS(s,t,u) = -(st+tu+us)*Gamma(-s)Gamma(-t)Gamma(-u)/(Gamma(1+s)Gamma(1+t)Gamma(1+u)) (s+t+u=1), "
            "with exact level-2 residue (x^2+7)/16 and spin-0 partial wave rho_{2,0}^{h_VS} = (7D-6)/(16(D-1)) > 0. "
            "Its zero-defect-<=K rational deformation class A_K^{(h)} has exact dimension floor((K+2)^2/4) = 1,2,4,6,9,12,16 "
            "(K=0..6), spanned by W_{a,b}^{(1)}. At the extreme point eps = -3/(2(D-2)) of f_sat1 where rho_{2,0}^{gg->gg} = 0, "
            "undeformed h_VS violates the 2x2 level-2 spin-0 Gram matrix, while h_VS + alpha*W_{1,1}^{(1)} (at alpha=(7D-6)/(2(D-2)), "
            "shifting M_3(X_1,g,X_1)) or h_VS + beta*W_{2,2}^{(1)} (at beta=-3(7D-6)/(2(9D-10)), preserving minimal s=1 coupling!) "
            "restores rho_{2,0}^{gg->gX_1} = 0."
        ),
        "rho20_hVS": "(7*D - 6)/(16*(D - 1))",
        "rho20_W11": "-(D - 2)/(8*(D - 1))",
        "rho20_W22": "(9*D - 10)/(24*(D - 1))",
        "alpha_cancel_W11": {"formula": "(7*D - 6)/(2*(D - 2))", "D10": "4", "D4": "11/2"},
        "beta_cancel_W22": {"formula": "-3*(7*D - 6)/(2*(9*D - 10))", "D10": "-6/5", "D4": "-33/26"},
        "lean_proof_hint": "Pure rational algebra in D >= 4: ((7*D-6)/(16*(D-1))) + ((7*D-6)/(2*(D-2)))*(-(D-2)/(8*(D-1))) = 0 by field_simp; ring.",
    })

    print(
        f"  [2C-hVS] Extracted exact h_VS to <1e-16, proved dim A_K^(h) = floor((K+2)^2/4) for K=0..6, "
        f"& computed exact mixed Gram couplings! ({time.time()-t0:.1f}s)"
    )

    return {
        "shift_group_verification_40d": {
            "T1_to_T5_max_err": shift_errs,
            "universal_KLT_shift_theorem_4_orderings": klt_shift_checks,
            "T1_exact_symbolic": [[str(T_list[0][i, j]) for j in range(2)] for i in range(2)],
        },
        "part_A_open_string_siege": {
            "open_superstring_shifted_boxes": open_superstring_boxes,
            "open_superstring_verdict": (
                "EXACT OBSTRUCTION in shifted disk-integral basis: D_5 symmetry + s_45=0 massless factorization "
                "collapses all 4 boxes (up to 224 parameters, including signed shifts with a_4 >= 0) to dim = 1 "
                "(pure undeformed 5-point open superstring ONLY)."
            ),
            "degree2_D5_intertwiner_P2": {
                "matrix": [[str(P2_intertwiner[i, j]) for j in range(2)] for i in range(2)],
                "s45_eq_0_eigenvalue": "s12*s23 (independent of s34, s51; violates Regge bound by +2 powers)",
            },
            "scalar_veneziano_u_variable_satellite": {
                "P_sat_formula": "u12*u23 + u23*u34 + u34*u45 + u45*u51 + u51*u12 - 1",
                "s45_eq_0_residue": "B(-s12,-s23) + eps*B(1-s12,1-s23)",
                "double_residues_m_n_le_3": dr_table,
                "level11_exact_decomposition": "a*b + c + (1/2 + eps)*(a + b) + (1/2 + 5*eps)",
                "extreme_point_eps_neg_half_obstruction": "g_0^2 = 0 yet (J1=0,J2=0) double residue = -2 != 0 (kills eps = -1/2!)",
            },
        },
        "part_B_closed_klt_bilinear_siege": {
            "non_symmetric_KLT_boxes": closed_klt_boxes,
            "S5_Sym2_intertwiner_dims_deg0_to_3": intertwiner_dims,
            "verdict": (
                "EXACT OBSTRUCTION inside the finite-dimensional shifted 5-point KLT bilinear class (INCLUDING "
                "arbitrary non-symmetric L != R, non-PSD C_{ab}, and negative shifts a_i in {-1,0,1} where f_sat1 "
                "lives at 4 points!): S_5 permutation symmetry ALONE collapses all 4 boxes (up to 441 parameters) "
                "to dim = 1 = pure undeformed M_5^{VS}!"
            ),
            "exact_scope_and_five_point_reconciliation": (
                "This proves no single-tension same-spectrum deformation (f_sat1, f_K3, etc.) lifts inside the "
                "fixed-tension shifted KLT bilinear / worldsheet twisted-cohomology class (symmetric or non-symmetric). "
                "In full agreement with theorist-fable's theory/five_point.md Theorem 1, multi-tension convex mixtures "
                "sum_i w_i M_5^{VS}(L_i s) lie OUTSIDE fixed-tension Koba-Nielsen cohomology and pass all <=5-point tree tests."
            ),
        },
        "part_C_hVS_3g_X1_extraction_and_classification": {
            "Res_s45_eq_1_G_VS_extractions_40d": h_VS_extractions,
            "exact_stripped_h_VS": "-(st + tu + us) * Gamma(-s)*Gamma(-t)*Gamma(-u) / (Gamma(1+s)*Gamma(1+t)*Gamma(1+u))  (s+t+u = 1)",
            "theorem_B_classification_A_K_h_K0_to_6": h_class_table,
            "level2_mixed_Gram_couplings": {
                "rho20_hVS": str(rho20_hVS),
                "rho20_W11": str(rho20_W11),
                "rho20_W22": str(rho20_W22),
                "alpha_cancel_W11": str(alpha_kill),
                "beta_cancel_W22": str(beta_kill),
            },
        },
    }, witnesses


# =============================================================================
# Main Driver
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=" * 78)
    print("PHASE 3 — DOOR 1: 5-POINT UNIQUENESS SIEGE & K=3 SURVIVOR ATTACK")
    print("=" * 78)

    m1_res, m1_wit = run_mission1_K3_siege()
    m2_res, m2_wit = run_mission2_5pt_siege()

    all_results = {
        "metadata": {
            "script": "python/track2/phase3_5pt_siege.py",
            "owner": "verifier-neon-2",
            "mpmath_dps": 60,
            "total_runtime_seconds": round(time.time() - t_start, 2),
        },
        "mission1_K3_survivor_siege": m1_res,
        "mission2_5pt_factorization_siege": m2_res,
    }
    all_witnesses = {
        "metadata": {
            "description": "Phase 3 exact rational algebraic witnesses for Lean 4 formalization (lean-neon-1).",
            "total_witnesses": len(m1_wit) + len(m2_wit),
        },
        "witnesses": m1_wit + m2_wit,
    }

    res_path = RESULTS_DIR / "phase3_5pt_results.json"
    wit_path = RESULTS_DIR / "phase3_lean_witnesses.json"
    res_path.write_text(json.dumps(all_results, indent=2) + "\n")
    wit_path.write_text(json.dumps(all_witnesses, indent=2) + "\n")

    print("=" * 78)
    print(f"ALL ASSERTIONS PASSED (exit 0) in {time.time() - t_start:.2f}s!")
    print(f"  -> {res_path}")
    print(f"  -> {wit_path} ({len(m1_wit) + len(m2_wit)} Lean-ready witnesses)")
    print("=" * 78)


if __name__ == "__main__":
    main()
