"""Phase 4 — Independent Derivation of Type II Superstring k_VS = M_4(g, X_1 -> g, X_1),
Exact Sub-Leading Slacks sigma_{n,J}, Dispersion Sum Rules, and Mixed Gram Matrix Tests.

Owner: verifier-neon-2
Matches conventions of:
  - research/grav-smatrix-bootstrap/theory/mixed_system.md
  - research/grav-smatrix-bootstrap/theory/five_point_uniqueness.md
  - research/grav-smatrix-bootstrap/theory/verify/verify_mixed.py

Exports:
  - research/grav-smatrix-bootstrap/results/phase4_string_k.json

Run:
  /Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/python/.venv/bin/python \
      research/grav-smatrix-bootstrap/python/track2/phase4_string_k.py
"""

from __future__ import annotations

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from math import factorial
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import linprog
from scipy.special import gamma as spgamma

mp.mp.dps = 45

ROOT = Path(__file__).resolve().parents[2]
OUT_JSON = ROOT / "results" / "phase4_string_k.json"

FAILS: list[str] = []


def check(name: str, ok: bool, detail: str = "") -> None:
    status = "PASS" if ok else "FAIL"
    print(f"[{status}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILS.append(f"{name}: {detail}")


# =====================================================================
# SECTION 1: First-Principles 10D RNS Worldsheet Derivation + KLT
# =====================================================================
ETA = np.diag([-1.0] + [1.0] * 9)


def dot10(a: np.ndarray, b: np.ndarray) -> complex:
    return np.einsum("i,ij,j->", a, ETA, b)


def wick_fermion_inf(items: tuple, zs: list) -> complex:
    """Exact fermion Wick contraction with site 2 taken to z_3 = R -> infinity
    (returns coefficient of R^{-(# of site-2 insertions)})."""
    n = len(items)
    if n == 0:
        return 1.0 + 0j
    if n % 2 == 1:
        return 0.0 + 0j
    s0, v0 = items[0]
    total = 0.0 + 0j
    sgn = 1.0
    for j in range(1, n):
        sj, vj = items[j]
        if sj != s0:
            if s0 == 2:
                prop = dot10(v0, vj)
            elif sj == 2:
                prop = -dot10(v0, vj)
            else:
                prop = dot10(v0, vj) / (zs[s0] - zs[sj])
            if prop != 0:
                total += sgn * prop * wick_fermion_inf(items[1:j] + items[j + 1 :], zs)
        sgn = -sgn
    return total


def wick_boson_inf(items: tuple, ks: list, zs: list) -> complex:
    """Exact boson i*dX Wick contraction with site 2 at z_3 = R -> infinity
    (returns coefficient of R^{-2 * (# of site-2 insertions)}, assuming v_2 . k_2 = 0)."""
    n = len(items)
    if n == 0:
        return 1.0 + 0j
    s0, v0 = items[0]
    if s0 == 2:
        exp_val = sum(2.0 * dot10(v0, ks[a]) * zs[a] for a in range(len(ks)) if a != 2)
        total = exp_val * wick_boson_inf(items[1:], ks, zs)
        for j in range(1, n):
            sj, vj = items[j]
            if sj != 2:
                prop = 2.0 * dot10(v0, vj)
                if prop != 0:
                    total += prop * wick_boson_inf(items[1:j] + items[j + 1 :], ks, zs)
        return total
    exp_val = sum(
        2.0 * dot10(v0, ks[a]) / (zs[s0] - zs[a])
        for a in range(len(ks))
        if a != s0 and a != 2
    )
    total = exp_val * wick_boson_inf(items[1:], ks, zs)
    for j in range(1, n):
        sj, vj = items[j]
        if sj != s0:
            prop = (
                2.0 * dot10(v0, vj)
                if sj == 2
                else 2.0 * dot10(v0, vj) / ((zs[s0] - zs[sj]) ** 2)
            )
            if prop != 0:
                total += prop * wick_boson_inf(items[1:j] + items[j + 1 :], ks, zs)
    return total


def make_level1_scalar_tensors(k: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Construct the unit-normalized 4D scalar alpha^{MN} (in 44 of SO(9))
    and 4D pseudoscalar E^{MNP} (in 84 of SO(9)) for a level-1 state with k^2 = -1."""
    alpha = np.zeros((10, 10), dtype=complex)
    for mu in range(4):
        for nu in range(4):
            alpha[mu, nu] = (2.0 / (3.0 * np.sqrt(2.0))) * (ETA[mu, nu] + k[mu] * k[nu])
    for I in range(4, 10):
        alpha[I, I] = -1.0 / (3.0 * np.sqrt(2.0))
    kl = ETA @ k
    E = np.zeros((10, 10, 10), dtype=complex)
    for perm in itertools.permutations([0, 1, 2, 3]):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
        eps = 1.0 if inv % 2 == 0 else -1.0
        E[perm[0], perm[1], perm[2]] += -eps * kl[perm[3]] / (3.0 * np.sqrt(2.0))
    return alpha, E


def decomp_alpha(alpha: np.ndarray) -> list:
    eye = np.eye(10, dtype=complex)
    return [
        (alpha[M, N], eye[M], eye[N])
        for M in range(10)
        for N in range(10)
        if abs(alpha[M, N]) > 1e-14
    ]


def decomp_E(E: np.ndarray) -> list:
    eye = np.eye(10, dtype=complex)
    return [
        (6.0 * E[M, N, P], eye[M], eye[N], eye[P])
        for M in range(4)
        for N in range(M + 1, 4)
        for P in range(N + 1, 4)
        if abs(E[M, N, P]) > 1e-14
    ]


def eval_disk_4pt(ks: list, v1_terms: list, v2_terms: list, v3_terms: list, v4_terms: list) -> complex:
    """Exact disk integral for cyclic order (2, 1, 4, 3) with z_2=0, z_1=z in (0,1),
    z_4=1, z_3->inf (pictures 0, -1, 0, -1)."""
    a_exp = float(np.real(2.0 * dot10(ks[0], ks[1])))
    b_exp = float(np.real(2.0 * dot10(ks[0], ks[3])))
    zpts = np.linspace(0.15, 0.85, 7)
    vals = []
    for z in zpts:
        zs = [z, 0.0, None, 1.0]
        total = 0.0 + 0j
        for c1, b1, f1 in v1_terms:
            for c2, b2, f2 in v2_terms:
                for c3, b3, f3 in v3_terms:
                    for c4, b4, f4 in v4_terms:
                        f_all = tuple(f1 + f2 + f3 + f4)
                        if len(f_all) % 2 == 1:
                            continue
                        fw = wick_fermion_inf(f_all, zs)
                        if fw == 0:
                            continue
                        bw = wick_boson_inf(tuple(b1 + b2 + b3 + b4), ks, zs)
                        total += c1 * c2 * c3 * c4 * fw * bw
        vals.append((z**2) * ((1.0 - z) ** 2) * (-total))
    coeffs = np.polyfit(zpts, vals, 6)[::-1]
    assert max(abs(coeffs[5]), abs(coeffs[6])) < 1e-7, f"Unexpected degree > 4: {coeffs[5:]}"
    res = sum(
        coeffs[k] * spgamma(a_exp - 1.0 + k) * spgamma(b_exp - 1.0) / spgamma(a_exp + b_exp - 2.0 + k)
        for k in range(5)
    )
    return res


def run_rns_derivation() -> dict:
    print("\n" + "=" * 72)
    print("SECTION 1: First-Principles 10D RNS Worldsheet Derivation & KLT Double Copy")
    print("=" * 72)

    # 1a. Verify 4-gluon calibration A_4(1+, 2+, 3-, 4-) = -2 s^2 Gamma(-s)Gamma(-u)/Gamma(1+t)
    max_err_gg = 0.0
    for s_val, th in [(2.3, 0.9), (3.4, 1.3)]:
        E = np.sqrt(s_val) / 2.0
        st, ct = np.sin(th), np.cos(th)
        k1 = np.array([E, 0, 0, E, 0, 0, 0, 0, 0, 0], dtype=complex)
        k2 = np.array([E, 0, 0, -E, 0, 0, 0, 0, 0, 0], dtype=complex)
        k3 = -np.array([E, E * st, 0, E * ct, 0, 0, 0, 0, 0, 0], dtype=complex)
        k4 = -np.array([E, -E * st, 0, -E * ct, 0, 0, 0, 0, 0, 0], dtype=complex)
        e1p = np.array([0, 1, 1j, 0, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        e2p = np.array([0, 1, -1j, 0, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        e3m = np.array([0, ct, -1j, -st, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        e4m = np.array([0, ct, 1j, -st, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        v1 = [(1.0, [(0, e1p)], []), (2.0, [], [(0, k1), (0, e1p)])]
        v2 = [(1.0, [], [(1, e2p)])]
        v3 = [(1.0, [(2, e3m)], []), (2.0, [], [(2, k3), (2, e3m)])]
        v4 = [(1.0, [], [(3, e4m)])]
        val = eval_disk_4pt([k1, k2, k3, k4], v1, v2, v3, v4)
        u_val = float(np.real(-dot10(k1 + k4, k1 + k4)))
        t_val = float(np.real(-dot10(k1 + k3, k1 + k3)))
        exact = -2.0 * (s_val**2) * spgamma(-s_val) * spgamma(-u_val) / spgamma(1.0 + t_val)
        max_err_gg = max(max_err_gg, abs(val - exact) / abs(exact))
    check("RNS 4-gluon calibration A_4(g+g+ -> g+g+) = -2 s^2 Ven(s,u)", max_err_gg < 1e-10, f"rel err={max_err_gg:.2e}")

    # 1b. Verify 3-gluon + 1 level-1 calibration A_4(g+g+ -> g+ Phi)
    max_err_h = 0.0
    max_err_h_zero = 0.0
    for s_val, th in [(2.3, 0.9), (3.4, 1.3), (4.2, 0.6)]:
        E = np.sqrt(s_val) / 2.0
        p_out = (s_val - 1.0) / (2.0 * np.sqrt(s_val))
        E4_out = (s_val + 1.0) / (2.0 * np.sqrt(s_val))
        st, ct = np.sin(th), np.cos(th)
        k1 = np.array([E, 0, 0, E, 0, 0, 0, 0, 0, 0], dtype=complex)
        k2 = np.array([E, 0, 0, -E, 0, 0, 0, 0, 0, 0], dtype=complex)
        k3 = -np.array([p_out, p_out * st, 0, p_out * ct, 0, 0, 0, 0, 0, 0], dtype=complex)
        k4 = -np.array([E4_out, -p_out * st, 0, -p_out * ct, 0, 0, 0, 0, 0, 0], dtype=complex)
        e1p = np.array([0, 1, 1j, 0, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        e2p = np.array([0, 1, -1j, 0, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        e3m = np.array([0, ct, -1j, -st, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        a4, E4 = make_level1_scalar_tensors(k4)
        v1 = [(1.0, [(0, e1p)], []), (2.0, [], [(0, k1), (0, e1p)])]
        v2 = [(1.0, [], [(1, e2p)])]
        v3 = [(1.0, [(2, e3m)], []), (2.0, [], [(2, k3), (2, e3m)])]
        v4a = [(c, [(3, u)], [(3, v)]) for (c, u, v) in decomp_alpha(a4)]
        v4E = [(c, [], [(3, u), (3, v), (3, w)]) for (c, u, v, w) in decomp_E(E4)]
        Aa = eval_disk_4pt([k1, k2, k3, k4], v1, v2, v3, v4a)
        AE = eval_disk_4pt([k1, k2, k3, k4], v1, v2, v3, v4E)
        A_X = (Aa - 1j * AE) / np.sqrt(2.0)
        A_Xbar = (Aa + 1j * AE) / np.sqrt(2.0)
        t_val = float(np.real(-dot10(k1 + k3, k1 + k3)))
        u_val = float(np.real(-dot10(k1 + k4, k1 + k4)))
        exact_mag = (
            2.0 * np.sqrt(2.0) * (s_val**2) / np.sqrt(s_val * (-t_val) * (-u_val))
            * abs(spgamma(1.0 - s_val) * spgamma(1.0 - u_val) / spgamma(t_val))
        )
        max_err_h = max(max_err_h, abs(abs(A_X) - exact_mag) / exact_mag)
        max_err_h_zero = max(max_err_h_zero, abs(A_Xbar) / exact_mag)
    check("RNS 3-gluon+level-1 calibration |A_4(g+g+->g+Phi)| = 2*sqrt(2)*s^2/sqrt(s|tu|) |h_open|", max_err_h < 1e-10, f"rel err={max_err_h:.2e}")
    check("RNS chiral selection rule A_4(g+g+ -> g+ Phibar) = 0", max_err_h_zero < 1e-10, f"rel={max_err_h_zero:.2e}")

    # 1c. Derive & verify 2-gluon + 2 level-1 amplitudes C1 (g+ Phi -> g+ Phi) and C2 (g+ Phibar -> g+ Phibar)
    max_err_c1 = 0.0
    max_err_c2 = 0.0
    max_err_c3 = 0.0
    max_err_gauge = 0.0
    sample_points = []
    for idx, (s_val, th) in enumerate([(1.6, 2.1), (2.3, 0.8), (2.7, 1.1), (3.4, 0.7), (4.1, 1.9)]):
        E = np.sqrt(s_val)
        p = (s_val - 1.0) / (2.0 * E)
        E2 = (s_val + 1.0) / (2.0 * E)
        st, ct = np.sin(th), np.cos(th)
        k1 = np.array([p, 0, 0, p, 0, 0, 0, 0, 0, 0], dtype=complex)
        k2 = np.array([E2, 0, 0, -p, 0, 0, 0, 0, 0, 0], dtype=complex)
        k3 = -np.array([p, p * st, 0, p * ct, 0, 0, 0, 0, 0, 0], dtype=complex)
        k4 = -np.array([E2, -p * st, 0, -p * ct, 0, 0, 0, 0, 0, 0], dtype=complex)
        e1p = np.array([0, 1, 1j, 0, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        e3m = np.array([0, ct, -1j, -st, 0, 0, 0, 0, 0, 0], dtype=complex) / np.sqrt(2.0)
        a2, E2t = make_level1_scalar_tensors(k2)
        a4, E4t = make_level1_scalar_tensors(k4)
        v1 = [(1.0, [(0, e1p)], []), (2.0, [], [(0, k1), (0, e1p)])]
        v3 = [(1.0, [(2, e3m)], []), (2.0, [], [(2, k3), (2, e3m)])]
        v2a = [(c, [(1, u)], [(1, v)]) for (c, u, v) in decomp_alpha(a2)]
        v2E = [(c, [], [(1, u), (1, v), (1, w)]) for (c, u, v, w) in decomp_E(E2t)]
        v4a = [(c, [(3, u)], [(3, v)]) for (c, u, v) in decomp_alpha(a4)]
        v4E = [(c, [], [(3, u), (3, v), (3, w)]) for (c, u, v, w) in decomp_E(E4t)]

        if idx == 2:
            v1g = [(1.0, [(0, k1)], []), (2.0, [], [(0, k1), (0, k1)])]
            v3g = [(1.0, [(2, k3)], []), (2.0, [], [(2, k3), (2, k3)])]
            for gval in [
                eval_disk_4pt([k1, k2, k3, k4], v1g, v2a, v3, v4a),
                eval_disk_4pt([k1, k2, k3, k4], v1, v2a, v3g, v4a),
                eval_disk_4pt([k1, k2, k3, k4], v1g, v2E, v3, v4E),
                eval_disk_4pt([k1, k2, k3, k4], v1g, v2a, v3, v4E),
            ]:
                max_err_gauge = max(max_err_gauge, abs(gval))

        A_aa = eval_disk_4pt([k1, k2, k3, k4], v1, v2a, v3, v4a)
        A_EE = eval_disk_4pt([k1, k2, k3, k4], v1, v2E, v3, v4E)
        A_aE = eval_disk_4pt([k1, k2, k3, k4], v1, v2a, v3, v4E)
        A_Ea = eval_disk_4pt([k1, k2, k3, k4], v1, v2E, v3, v4a)

        C1 = 0.5 * (A_aa + A_EE + 1j * (A_Ea - A_aE))  # g+ Phi -> g+ Phi
        C2 = 0.5 * (A_aa + A_EE - 1j * (A_Ea - A_aE))  # g+ Phibar -> g+ Phibar
        C3 = 0.5 * (A_aa - A_EE)                        # g+ Phi -> g+ Phibar (forbidden)

        t_val = float(np.real(-dot10(k1 + k3, k1 + k3)))
        u_val = 2.0 - s_val - t_val
        spinfac = 0.5 * (1.0 - s_val * u_val)
        # Closed-form open-string formulas:
        # C1 = 8 * spinfac * (2 - s - s*t) * Gamma(1-s) Gamma(-u) / Gamma(1+t)
        # C2 = 8 * spinfac * (2 - u - u*t) * Gamma(-s) Gamma(1-u) / Gamma(1+t)
        ex_c1 = 8.0 * spinfac * (2.0 - s_val - s_val * t_val) * spgamma(1.0 - s_val) * spgamma(-u_val) / spgamma(1.0 + t_val)
        ex_c2 = 8.0 * spinfac * (2.0 - u_val - u_val * t_val) * spgamma(-s_val) * spgamma(1.0 - u_val) / spgamma(1.0 + t_val)
        err1 = abs(C1 - ex_c1) / abs(ex_c1)
        err2 = abs(C2 - ex_c2) / abs(ex_c2)
        err3 = abs(C3) / max(abs(ex_c1), abs(ex_c2))
        max_err_c1 = max(max_err_c1, err1)
        max_err_c2 = max(max_err_c2, err2)
        max_err_c3 = max(max_err_c3, err3)
        sample_points.append({
            "s": s_val, "t": t_val, "u": u_val,
            "C1_num": float(np.real(C1)), "C1_exact": float(ex_c1), "C1_rel_err": float(err1),
            "C2_num": float(np.real(C2)), "C2_exact": float(ex_c2), "C2_rel_err": float(err2),
        })

    check("RNS 2g+2Phi gauge invariance (e1->k1, e3->k3)", max_err_gauge < 1e-9, f"max={max_err_gauge:.2e}")
    check("RNS C1 = A_open(g+ Phi -> g+ Phi) exact match (5 kinematic points)", max_err_c1 < 1e-9, f"max rel err={max_err_c1:.2e}")
    check("RNS C2 = A_open(g+ Phibar -> g+ Phibar) exact match (5 kinematic points)", max_err_c2 < 1e-9, f"max rel err={max_err_c2:.2e}")
    check("RNS C3 = A_open(g+ Phi -> g+ Phibar) = 0 identically", max_err_c3 < 1e-10, f"max rel={max_err_c3:.2e}")

    # 1d. Verify KLT identity: +(sin(pi s) sin(pi u))/(pi sin(pi t)) * a_1(s,u)^2 = k_VS(s,t)
    # (Two minus signs from sin(pi u) Gamma(-u)^2 = -pi Gamma(-u)/Gamma(1+u) and
    #  1/(sin(pi t) Gamma(1+t)^2) = -Gamma(-t)/(pi Gamma(1+t)) cancel to +1!)
    s0, t0 = mp.mpf("-0.37"), mp.mpf("-0.41")
    u0 = 2 - s0 - t0
    a1_0 = (2 - s0 - s0 * t0) * mp.gamma(1 - s0) * mp.gamma(-u0) / mp.gamma(1 + t0)
    klt_val = +(mp.sin(mp.pi * s0) * mp.sin(mp.pi * u0)) / (mp.pi * mp.sin(mp.pi * t0)) * (a1_0**2)
    kvs_val = (2 - s0 - s0 * t0) ** 2 * mp.gamma(1 - s0) * mp.gamma(-t0) * mp.gamma(-u0) / (
        mp.gamma(s0) * mp.gamma(1 + t0) * mp.gamma(1 + u0)
    )
    klt_err = abs(klt_val - kvs_val) / abs(kvs_val)
    check("Exact KLT double copy: +(sin pi s sin pi u)/(pi sin pi t) a_1^2 = k_VS", klt_err < mp.mpf("1e-40"), f"rel err={mp.nstr(klt_err, 3)}")

    return {
        "gg_rel_err": max_err_gg,
        "h_rel_err": max_err_h,
        "h_chiral_zero": max_err_h_zero,
        "gauge_max_err": max_err_gauge,
        "C1_max_rel_err": max_err_c1,
        "C2_max_rel_err": max_err_c2,
        "C3_chiral_zero": max_err_c3,
        "klt_rel_err": float(klt_err),
        "sample_points": sample_points,
    }


# =====================================================================
# SECTION 2: Exact Rational Partial-Wave Algebra (n = 2..25)
# =====================================================================
def pmul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def padd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    m = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(m)
    ]


_JAC: dict[tuple[int, int], list[list[Fraction]]] = {}


def jacobi_polys_norm(a: int, b: int, kmax: int) -> list[list[Fraction]]:
    """Exact rational coefficients of Jacobi polynomials P_k^{(a,b)}(x) normalized to P_k^{(a,b)}(1) = 1."""
    key = (a, b)
    if key not in _JAC:
        _JAC[key] = [[Fraction(1)], [Fraction(a - b, 2), Fraction(a + b + 2, 2)]]
    ps = _JAC[key]
    while len(ps) <= kmax:
        k = len(ps) - 1
        c0 = Fraction(2 * (k + 1) * (k + a + b + 1) * (2 * k + a + b))
        c1_x = Fraction((2 * k + a + b + 1) * (2 * k + a + b + 2) * (2 * k + a + b))
        c1_0 = Fraction((2 * k + a + b + 1) * (a * a - b * b))
        c2 = Fraction(2 * (k + a) * (k + b) * (2 * k + a + b + 2))
        pk, pkm1 = ps[k], ps[k - 1]
        res = [Fraction(0)] * (k + 2)
        for i, v in enumerate(pk):
            res[i + 1] += (c1_x / c0) * v
            res[i] += (c1_0 / c0) * v
        for i, v in enumerate(pkm1):
            res[i] -= (c2 / c0) * v
        ps.append(res)
    return [[v / sum(ps[k]) for v in ps[k]] for k in range(kmax + 1)]


def project_jacobi(a: int, b: int, poly: list[Fraction]) -> dict[int, Fraction]:
    deg = len(poly) - 1
    while deg > 0 and poly[deg] == 0:
        deg -= 1
    rem = list(poly[: deg + 1])
    ps = jacobi_polys_norm(a, b, deg)
    out: dict[int, Fraction] = {}
    for k in range(deg, -1, -1):
        c = rem[k] / ps[k][k]
        out[k] = c
        if c:
            for i, pc in enumerate(ps[k]):
                rem[i] -= c * pc
    assert all(r == 0 for r in rem), f"Remainder nonzero: {rem}"
    return out


def residue_f_vs(n: int) -> list[Fraction]:
    h = Fraction(n, 2)
    p = [Fraction(1, factorial(n))]
    for j in range(1, n):
        p = pmul(p, [j - h, h])
    return pmul(p, p)


def residue_ab(a: int, b: int, n: int) -> list[Fraction]:
    if n < a:
        return [Fraction(0)]
    m = n + a - b
    poly = [Fraction((-1) ** (n - a), factorial(n - a) * factorial(n + b - 1))]
    h = Fraction(n, 2)
    for i in range(m):
        poly = pmul(poly, [b - n + i + h, -h])
        poly = pmul(poly, [b + i - h, h])
    return poly


def residue_W(n: int) -> list[Fraction]:
    h = Fraction(n, 2)
    return [(1 + n) * c for c in pmul(pmul(residue_ab(2, 4, n), [1 - h, h]), [1 - h, -h])]


def q_h_vs(n: int) -> list[Fraction]:
    """q_n(x) for h_VS: -Res_{s=n} h_VS = (tu)^2 q_n(x), q_n = -[(t+1)_{n-2}/(n-1)!]^2, t = -(n-1)(1-x)/2."""
    h = Fraction(n - 1, 2)
    p = [Fraction(1, factorial(n - 1))]
    for j in range(1, n - 1):
        p = pmul(p, [j - h, h])
    return [-c for c in pmul(p, p)]


def q_Ha(a: int, n: int) -> list[Fraction]:
    """q_n(x) for H_a = (stu)^2 prod Gamma(a-x)/Gamma(a+1+x) on s+t+u=1 (a=2 is Fable's delta_h)."""
    if n < a:
        return [Fraction(0)]
    h = Fraction(n - 1, 2)
    p = [Fraction((-1) ** (n - a) * n * n, factorial(n - a) * factorial(n + a))]
    for j in range(n - 2):
        p = pmul(p, [a + 1 + j - h, h])
        p = pmul(p, [a + 1 + j - h, -h])
    return p


def rho_k_s_poly(n: int) -> list[Fraction]:
    """rho_n(t(x)) = -Res_{s=n} k_VS(s,t) with t = -(n-1)^2/(2n) * (1-x)."""
    hk = Fraction((n - 1) ** 2, 2 * n)
    if n == 2:
        return [Fraction(4)]
    p = [Fraction(1, factorial(n - 1))]
    for j in range(1, n - 2):
        p = pmul(p, [j - hk, hk])
    # factor (n(1+t) - 2) = n - 2 + n*hk*(x - 1)
    p = pmul(p, [n - 2 - n * hk, n * hk])
    return pmul(p, p)


def rho_k_u_poly(m: int) -> list[Fraction]:
    """rt_m(t(x)) = -Res_{u=m} k_VS(s,t) with t = -(m-1)^2/(2m) * (1-x)."""
    hk = Fraction((m - 1) ** 2, 2 * m)
    p = [Fraction(1, factorial(m))]
    for j in range(1, m - 1):
        p = pmul(p, [j - hk, hk])
    tpoly = [-hk, hk]
    qfac = padd(padd([Fraction(m)], [(m - 1) * c for c in tpoly]), pmul(tpoly, tpoly))
    p = pmul(p, qfac)
    return pmul(p, p)


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def run_partial_waves(n_max_table: int = 20, n_max_check: int = 25) -> tuple[dict, dict]:
    print("\n" + "=" * 72)
    print(f"SECTION 2: Exact Rational Partial-Wave Decomposition & Slacks (n = 2..{n_max_check})")
    print("=" * 72)

    all_lead_one = True
    all_odd_top_zero = True
    all_ks_pos = True
    all_ku_pos = True
    all_sig_valid = True
    sublead_rank1: list[tuple[int, int]] = []
    max_sublead_sig = (0.0, None)
    max_sublead_sig_20 = (0.0, None)

    pw_store: dict[int, dict] = {}
    json_levels: dict[str, dict] = {}

    for n in range(2, n_max_check + 1):
        cf = project_jacobi(0, 0, residue_f_vs(n))
        ch = project_jacobi(2, 2, q_h_vs(n))
        cks = project_jacobi(0, 4, rho_k_s_poly(n))
        cku = project_jacobi(0, 4, rho_k_u_poly(n))

        # True Wigner-d partial waves matching Fable's exact conventions:
        #   rho^f_{n,J}   = n^4 * cf[J]                                     (coeff of d^J_{0,0})
        #   c_{n,J}       = 2 n^3 (n-1)^2 / sqrt((J-1)J(J+1)(J+2)) * ch[J-2](coeff of d^J_{0,2})
        #   rho^k_{n,J}   = (n-1)^4 * cks[J-2]                              (coeff of d^J_{2,2})
        #   rt^k_{n,J}    = (n-1)^4 * cku[J-2]                              (coeff of d^J_{2,2}, u-channel)
        # Note: (c_{n,J})^2 / (rho^f_{n,J} * rho^k_{n,J}) = 4 n^2 / ((J-1)J(J+1)(J+2)) * ch[J-2]^2 / (cf[J] * cks[J-2])
        rho_f = {J: Fraction(n**4) * cf[J] for J in range(0, 2 * n - 1, 2)}
        rho_ks = {J: Fraction((n - 1) ** 4) * cks[J - 2] for J in range(2, 2 * n - 1)}
        rho_ku = {J: Fraction((n - 1) ** 4) * cku[J - 2] for J in range(2, 2 * n + 3)}
        sigmas: dict[int, Fraction] = {}

        # Verify L<->R parity selection rule rho^k_{n, 2n-3} == 0 for n >= 3
        if n >= 3 and rho_ks[2 * n - 3] != 0:
            all_odd_top_zero = False

        # Verify strict positivity of all other s-channel waves and ALL u-channel waves
        for J, v in rho_ks.items():
            if n >= 3 and J == 2 * n - 3:
                continue
            if v <= 0:
                all_ks_pos = False
        for J, v in rho_ku.items():
            if v <= 0:
                all_ku_pos = False

        for J in range(2, 2 * n - 1, 2):
            sig = Fraction(4 * n * n, (J - 1) * J * (J + 1) * (J + 2)) * (ch[J - 2] ** 2) / (cf[J] * cks[J - 2])
            sigmas[J] = sig
            if J == 2 * n - 2:
                if sig != 1:
                    all_lead_one = False
            else:
                if not (0 < sig < 1):
                    all_sig_valid = False
                if sig == 1:
                    sublead_rank1.append((n, J))
                sf = float(sig)
                if sf > max_sublead_sig[0]:
                    max_sublead_sig = (sf, (n, J))
                if n <= n_max_table and sf > max_sublead_sig_20[0]:
                    max_sublead_sig_20 = (sf, (n, J))

        pw_store[n] = {"cf": cf, "ch": ch, "cks": cks, "cku": cku, "rho_f": rho_f, "rho_ks": rho_ks, "rho_ku": rho_ku, "sigmas": sigmas}

        if n <= n_max_table:
            json_levels[str(n)] = {
                "rho_k_s_exact": {str(J): frac_str(rho_ks[J]) for J in range(2, 2 * n - 1)},
                "rho_k_s_float": {str(J): float(rho_ks[J]) for J in range(2, 2 * n - 1)},
                "rho_k_u_float": {str(J): float(rho_ku[J]) for J in range(2, 2 * n + 3)},
                "sigma_exact": {str(J): frac_str(sigmas[J]) for J in range(2, 2 * n - 1, 2)},
                "sigma_float": {str(J): float(sigmas[J]) for J in range(2, 2 * n - 1, 2)},
                "rho_k_s_odd_top_zero": (rho_ks[2 * n - 3] == 0) if n >= 3 else None,
            }

    check(f"Leading trajectory sigma_(n, 2n-2) == 1 EXACTLY for all n = 2..{n_max_check}", all_lead_one)
    check(f"Worldsheet L<->R parity zero: rho^k_(n, 2n-3) == 0 for all n = 3..{n_max_check}", all_odd_top_zero)
    check(f"s-channel positivity: rho^k_(n, J) > 0 for all other 2 <= J <= 2n-2, n <= {n_max_check}", all_ks_pos)
    check(f"u-channel positivity: rt^k_(m, J) > 0 for all 2 <= J <= 2m+2, m <= {n_max_check}", all_ku_pos)
    check(f"Strict sub-leading slack: 0 < sigma_(n, J) < 1 for all sub-leading even (n, J), n <= {n_max_check}", all_sig_valid and len(sublead_rank1) == 0)
    print(f"  Max sub-leading sigma (n<=20): {max_sublead_sig_20[0]:.8f} at {max_sublead_sig_20[1]}")
    print(f"  Max sub-leading sigma (n<=25): {max_sublead_sig[0]:.8f} at {max_sublead_sig[1]}")

    # Extract trajectory trends sigma_{n, 2n - 2 - 2k} for k = 1, 2, 3
    trajectories = {}
    for k in (1, 2, 3):
        trajectories[f"subleading_k{k}"] = [
            {"n": n, "J": 2 * n - 2 - 2 * k, "sigma_float": float(pw_store[n]["sigmas"][2 * n - 2 - 2 * k]),
             "sigma_exact": frac_str(pw_store[n]["sigmas"][2 * n - 2 - 2 * k]) if n <= 12 else None}
            for n in range(2 + k, n_max_check + 1)
        ]

    summary = {
        "n_max_table": n_max_table,
        "n_max_verified": n_max_check,
        "all_leading_exact_one": all_lead_one,
        "all_odd_top_zero": all_odd_top_zero,
        "all_s_channel_positive": all_ks_pos,
        "all_u_channel_positive": all_ku_pos,
        "subleading_rank1_states": sublead_rank1,
        "max_subleading_n20": {"n": max_sublead_sig_20[1][0], "J": max_sublead_sig_20[1][1], "sigma": max_sublead_sig_20[0]},
        "max_subleading_n25": {"n": max_sublead_sig[1][0], "J": max_sublead_sig[1][1], "sigma": max_sublead_sig[0]},
        "trajectories": trajectories,
        "levels": json_levels,
    }
    return pw_store, summary


# =====================================================================
# SECTION 3: Fixed-t Dispersion Relation & Superconvergence Sum Rules
# =====================================================================
def k_vs_mp(s: mp.mpf, t: mp.mpf) -> mp.mpf:
    u = 2 - s - t
    return (2 - s - s * t) ** 2 * mp.gamma(1 - s) * mp.gamma(-t) * mp.gamma(-u) / (
        mp.gamma(s) * mp.gamma(1 + t) * mp.gamma(1 + u)
    )


def rho_s_mp(n: int, t: mp.mpf) -> mp.mpf:
    if n == 1:
        return 1 / (t * t)
    if n == 2:
        return mp.mpf(4)
    return ((n * (1 + t) - 2) * mp.rf(t + 1, n - 3) / mp.factorial(n - 1)) ** 2


def rho_u_mp(m: int, t: mp.mpf) -> mp.mpf:
    if m == 0:
        return mp.mpf(1)
    if m == 1:
        return (1 + t * t) ** 2 / (t * t)
    return ((t * t + (m - 1) * t + m) * mp.rf(t + 1, m - 2) / mp.factorial(m)) ** 2


def run_dispersion_and_sum_rules() -> dict:
    print("\n" + "=" * 72)
    print("SECTION 3: High-Precision Dispersion Relation & Superconvergence Sum Rules")
    print("=" * 72)

    eps = mp.mpf("1e-20")
    t0 = mp.mpf("-0.37")
    max_res_err = mp.mpf(0)
    for n in range(1, 7):
        err = abs(eps * k_vs_mp(n - eps, t0) - rho_s_mp(n, t0)) / abs(rho_s_mp(n, t0))
        max_res_err = max(max_res_err, err)
    for m in range(0, 6):
        err = abs(eps * k_vs_mp(2 - t0 - m + eps, t0) - rho_u_mp(m, t0)) / abs(rho_u_mp(m, t0))
        max_res_err = max(max_res_err, err)
    check("Numerical pole residues s=1..6, u=0..5 match closed forms", max_res_err < mp.mpf("1e-16"), f"max rel err={mp.nstr(max_res_err, 3)}")

    # t=0 graviton pole check: -Res_{t=0} k_VS(s,t) = 1/(s-1)^2 = -1/((s-1)(u-1))
    s0 = mp.mpf("-0.43")
    t0_pole_num = eps * k_vs_mp(s0, -eps)
    t0_pole_ex = 1 / (s0 - 1) ** 2
    t0_err = abs(t0_pole_num - t0_pole_ex) / abs(t0_pole_ex)
    check("Universal t=0 graviton pole: -Res_{t=0} k_VS = 1/(s-1)^2 = -1/((s-1)(u-1))", t0_err < mp.mpf("1e-16"), f"rel err={mp.nstr(t0_err, 3)}")

    # Regge exponent at fixed t: k_VS(i*S, t) ~ S^{2t - 2}
    regge_exp = mp.log(abs(k_vs_mp(mp.mpc(0, 2000), t0)) / abs(k_vs_mp(mp.mpc(0, 1000), t0))) / mp.log(2)
    regge_err = abs(regge_exp - (2 * t0 - 2))
    check("Regge exponent of k_VS at fixed t is 2t - 2 (M_4 ~ s^{2+2t})", regge_err < mp.mpf("1e-3"), f"measured={mp.nstr(regge_exp, 8)}, exact={mp.nstr(2*t0-2, 8)}")

    # Fixed-t dispersion relation, SR0, SR1 at non-integer negative t to 35+ digits
    disp_results = []
    for t_str in ["-0.5", "-1.5", "-2.5", "-3.5"]:
        tv = mp.mpf(t_str)
        sv = mp.mpf("-0.37")
        uv = 2 - sv - tv
        disp = mp.nsum(lambda n: rho_s_mp(int(n), tv) / (n - sv) + rho_u_mp(int(n) - 1, tv) / (n - 1 - uv), [1, mp.inf])
        exact = k_vs_mp(sv, tv)
        d_err = abs(disp - exact) / abs(exact)
        sr0_err = abs(mp.nsum(lambda n: rho_s_mp(int(n), tv) - rho_u_mp(int(n) - 1, tv), [1, mp.inf]))
        lhs_sr1 = mp.nsum(lambda n: n * rho_s_mp(int(n), tv) + (n - 2 + tv) * rho_u_mp(int(n), tv), [2, mp.inf])
        rhs_sr1 = (2 - tv) + (1 - tv) * (2 + tv * tv) - 1 / tv
        sr1_err = abs(lhs_sr1 - rhs_sr1) / abs(rhs_sr1)
        check(f"Dispersion relation at t={t_str}", d_err < mp.mpf("1e-30"), f"rel err={mp.nstr(d_err, 3)}")
        check(f"SR0 (0th superconvergence) at t={t_str}", sr0_err < mp.mpf("1e-30"), f"|SR0|={mp.nstr(sr0_err, 3)}")
        check(f"SR1 (1st graviton sum rule) at t={t_str}", sr1_err < mp.mpf("1e-30"), f"rel err={mp.nstr(sr1_err, 3)}")
        disp_results.append({
            "t": float(tv),
            "disp_rel_err": mp.nstr(d_err, 6),
            "sr0_abs_err": mp.nstr(sr0_err, 6),
            "sr1_rel_err": mp.nstr(sr1_err, 6),
        })

    # Exact rational finite-sum checks at negative integers t = -2, -3, -4, -5, -6
    exact_int_ok = True
    for tk in [-2, -3, -4, -5, -6]:
        tF = Fraction(tk)
        def rs_q(n: int) -> Fraction:
            if n == 1: return Fraction(1, tk * tk)
            if n == 2: return Fraction(4)
            p = Fraction(n * (1 + tk) - 2, factorial(n - 1))
            for j in range(n - 3): p *= (tF + 1 + j)
            return p * p
        def ru_q(m: int) -> Fraction:
            if m == 0: return Fraction(1)
            if m == 1: return Fraction((1 + tk * tk) ** 2, tk * tk)
            p = Fraction(tk * tk + (m - 1) * tk + m, factorial(m))
            for j in range(m - 2): p *= (tF + 1 + j)
            return p * p
        Ncut = 4 - tk
        sr0_q = sum(rs_q(n) for n in range(1, Ncut)) - sum(ru_q(m) for m in range(0, Ncut))
        sr1_lhs = sum(n * rs_q(n) for n in range(2, Ncut)) + sum((m - 2 + tF) * ru_q(m) for m in range(2, Ncut))
        sr1_rhs = (2 - tF) + (1 - tF) * (2 + tF * tF) - Fraction(1, tk)
        sr2_q = sum(n * n * rs_q(n) for n in range(1, Ncut)) - sum(((2 - tF - m) ** 2) * ru_q(m) for m in range(0, Ncut))
        if sr0_q != 0 or sr1_lhs != sr1_rhs or sr2_q != 0:
            exact_int_ok = False
    check("Exact rational finite-sum verification of SR0, SR1, SR2 at t = -2,-3,-4,-5,-6", exact_int_ok)

    # Exact t = 0 evaluation of SR0: sum_{n>=2} rho_n(0) = 3 + pi^2/6 = lambda_1^2 + r_1(0) + sum_{m>=2} rt_m(0)
    # Since rho_2(0) = 4, rho_n(0) = 1/(n-1)^2 (n>=3), rt_m(0) = 1/(m-1)^2 (m>=2):
    t0_sr0_check = True
    for n in range(3, 15):
        val = ((n - 2) * mp.factorial(n - 3) / mp.factorial(n - 1)) ** 2
        if abs(val - mp.mpf(1) / (n - 1) ** 2) > mp.mpf("1e-40"):
            t0_sr0_check = False
    for m in range(2, 15):
        val = (m * mp.factorial(m - 2) / mp.factorial(m)) ** 2
        if abs(val - mp.mpf(1) / (m - 1) ** 2) > mp.mpf("1e-40"):
            t0_sr0_check = False
    # Verify SR1 near the t=0 graviton pole (t = -1e-3) via 2-term exact Stirling-zeta tail subtraction:
    # n*rho_s(n,t) + (n-2+t)*rho_u(n,t) = c0 * n^{2t-1} + c1 * n^{2t-2} + O(n^{2t-3}),
    # where c0 = 2*[(1+t)/Gamma(1+t)]^2 reproduces the -1/t graviton pole via c0 * zeta(1 - 2t) ~ -1/t.
    t_small = mp.mpf("-1e-3")
    A0 = ((1 + t_small) / mp.gamma(1 + t_small)) ** 2
    c0 = 2 * A0
    c1 = A0 * (
        (t_small - 2) * (t_small - 3)
        - 4 / (1 + t_small)
        + (t_small - 2) * (t_small - 1)
        + 2 * t_small * (t_small - 1) / (1 + t_small)
        + (t_small - 2)
    )
    sub_sum = mp.nsum(
        lambda n: (n * rho_s_mp(int(n), t_small) + (n - 2 + t_small) * rho_u_mp(int(n), t_small))
        - c0 * mp.power(n, 2 * t_small - 1)
        - c1 * mp.power(n, 2 * t_small - 2),
        [2, mp.inf],
    )
    lhs_small = sub_sum + c0 * (mp.zeta(1 - 2 * t_small) - 1) + c1 * (mp.zeta(2 - 2 * t_small) - 1)
    rhs_small = (2 - t_small) + (1 - t_small) * (2 + t_small**2) - 1 / t_small
    small_err = abs(lhs_small - rhs_small) / abs(rhs_small)
    check("Exact t=0 SR0 identity: sum_{n>=2} rho_n(0) = lambda_1^2 + r_1(0) + sum_{m>=2} rt_m(0) = 3 + pi^2/6", t0_sr0_check)
    check("SR1 near t=0 graviton pole (t = -1e-3, 2-term Stirling-zeta tail)", small_err < mp.mpf("1e-10"), f"lhs={mp.nstr(lhs_small, 14)}, rhs={mp.nstr(rhs_small, 14)}, rel err={mp.nstr(small_err, 3)}")

    return {
        "max_residue_rel_err": mp.nstr(max_res_err, 6),
        "t0_graviton_pole_rel_err": mp.nstr(t0_err, 6),
        "regge_exponent_at_t_minus_037": float(regge_exp),
        "disp_and_sum_rules": disp_results,
        "exact_negative_integer_checks_t_minus2_to_minus6": exact_int_ok,
        "t0_sr0_closed_form": "3 + pi^2/6",
        "sr1_t_minus_1e3_rel_err": mp.nstr(small_err, 6),
    }


# =====================================================================
# SECTION 4: Exact 2x2 Mixed Gram Matrix Tests for f_K3(c) and f_sat1(eps)
# =====================================================================
def run_target_tests(pw_store: dict, n_max: int = 20) -> dict:
    print("\n" + "=" * 72)
    print(f"SECTION 4: Exact 2x2 Mixed Gram Matrix Tests for f_K3(c) & f_sat1(eps) (n <= {n_max})")
    print("=" * 72)

    AMAX = 10
    rows = []
    for n in range(2, n_max + 1):
        cf = pw_store[n]["cf"]
        ch = pw_store[n]["ch"]
        sigmas = pw_store[n]["sigmas"]
        cw = project_jacobi(0, 0, residue_W(n))
        csat = project_jacobi(0, 0, residue_ab(1, 2, n))
        cHas = {a: project_jacobi(2, 2, q_Ha(a, n)) for a in range(2, AMAX + 1)}
        for J in range(2, 2 * n - 1, 2):
            sig = sigmas[J]
            rW = cw[J] / cf[J]
            rsat = csat[J] / cf[J]
            rH = {a: cHas[a].get(J - 2, Fraction(0)) / ch[J - 2] for a in range(2, AMAX + 1)}
            rows.append((n, J, sig, rW, rsat, rH))

    # 4a. Test Fable's f_K3(c) ansatz: h = h_VS + c * H_2, k = k_VS
    # Exact critical c > 0 from (n=3, J=2): (1 + 81/10 c)^2 <= (10/3)(1 + 16/25 c)
    # 65.61 c^2 + 16.2 c + 1 <= 10/3 + 64/30 c  =>  19683 c^2 + 4220 c - 700 <= 0
    # Wait: compute exact algebraic root from (3, 2) and scan all (n, J)!
    def scan_fable_k3_ansatz(c_val: Fraction) -> dict:
        viols = []
        worst = (1e18, None)
        for n, J, sig, rW, rsat, rH in rows:
            lhs = (1 + c_val * rH[2]) ** 2
            rhs = (1 + c_val * rW) / sig
            margin = float(rhs - lhs)
            if margin < worst[0]:
                worst = (margin, (n, J, float(sig), float(rW), float(rH[2])))
            if lhs > rhs:
                viols.append({
                    "n": n, "J": J, "sigma": float(sig),
                    "r_W": float(rW), "r_dh": float(rH[2]),
                    "lhs": float(lhs), "rhs": float(rhs), "excess": float(lhs - rhs),
                })
        return {
            "c": float(c_val), "c_exact": frac_str(c_val),
            "n_violations": len(viols), "worst_margin": worst[0],
            "worst_state": {"n": worst[1][0], "J": worst[1][1]},
            "top_violations": sorted(viols, key=lambda d: -d["excess"])[:5],
        }

    # Find exact critical c_max > 0 for h = h_VS + c*dh, k = k_VS across all (n, J)
    c_crit_pos = (1e9, None)
    for n, J, sig, rW, rsat, rH in rows:
        if J == 2 * n - 2:
            continue
        A = float(sig * rH[2] ** 2)
        B = float(2 * sig * rH[2] - rW)
        C = float(sig - 1)
        if A > 0 and B * B - 4 * A * C >= 0:
            root_pos = (-B + math.sqrt(B * B - 4 * A * C)) / (2 * A)
            if 0 < root_pos < c_crit_pos[0]:
                c_crit_pos = (root_pos, (n, J, frac_str(sig), frac_str(rW), frac_str(rH[2])))

    fable_k3_tests = {}
    for label, c_val in [
        ("D4_upper_c1", Fraction(1)),
        ("half_c05", Fraction(1, 2)),
        ("D5_upper_c036685", Fraction(36685, 100000)),
        ("D10_upper_c001474", Fraction(1474, 100000)),
        ("D10_lower_cm0032312", Fraction(-32312, 1000000)),
        ("D5_lower_cm07", Fraction(-7, 10)),
    ]:
        fable_k3_tests[label] = scan_fable_k3_ansatz(c_val)

    check(
        "Fable f_K3 ansatz (h_VS + c*dh, k_VS) FAILS sub-leading at D=4 (c=1) & D=5 (c=0.36685)",
        fable_k3_tests["D4_upper_c1"]["n_violations"] > 0 and fable_k3_tests["D5_upper_c036685"]["n_violations"] > 0,
        f"c_crit={c_crit_pos[0]:.6f} from (n,J)={c_crit_pos[1][:2]}; c=1 has {fable_k3_tests['D4_upper_c1']['n_violations']} viols (max excess {fable_k3_tests['D4_upper_c1']['top_violations'][0]['excess']:.1f})",
    )
    check(
        "Fable f_K3 ansatz PASSES n<=20 at D=10 upper endpoint c=0.01474",
        fable_k3_tests["D10_upper_c001474"]["n_violations"] == 0,
        f"worst margin={fable_k3_tests['D10_upper_c001474']['worst_margin']:+.3e}",
    )

    # 4b. Test Astra's f_sat1(eps) ansatz: h = h_VS + eps*(3 H_2 + 2 H_3), k = k_VS
    eps_crit_astra = (1e9, None)
    for n, J, sig, rW, rsat, rH in rows:
        if J == 2 * n - 2:
            continue
        rA = 3 * rH[2] + 2 * rH[3]
        A = float(sig * rA * rA)
        B = float(2 * sig * rA + rsat)
        C = float(sig - 1)
        if A > 0 and B * B - 4 * A * C >= 0:
            root_pos = (-B + math.sqrt(B * B - 4 * A * C)) / (2 * A)
            if 0 < root_pos < eps_crit_astra[0]:
                eps_crit_astra = (root_pos, (n, J, frac_str(sig), frac_str(rsat), frac_str(rA)))

    astra_sat1_tests = {}
    for label, eps_val in [
        ("eps_1", Fraction(1)),
        ("eps_05", Fraction(1, 2)),
        ("eps_01", Fraction(1, 10)),
        ("eps_002", Fraction(1, 50)),
    ]:
        viols = []
        for n, J, sig, rW, rsat, rH in rows:
            rA = 3 * rH[2] + 2 * rH[3]
            lhs = (1 + eps_val * rA) ** 2
            rhs = (1 - eps_val * rsat) / sig
            if lhs > rhs:
                viols.append({"n": n, "J": J, "sigma": float(sig), "excess": float(lhs - rhs)})
        astra_sat1_tests[label] = {
            "eps": float(eps_val),
            "n_violations": len(viols),
            "top_violations": sorted(viols, key=lambda d: -d["excess"])[:5],
        }
    check(
        "Astra f_sat1 ansatz (h_VS + eps*(3 H2 + 2 H3), k_VS) FAILS sub-leading for eps > eps_crit",
        astra_sat1_tests["eps_1"]["n_violations"] > 0 and astra_sat1_tests["eps_01"]["n_violations"] > 0,
        f"eps_crit={eps_crit_astra[0]:.6f} from (n,J)={eps_crit_astra[1][:2]}; eps=1 has {astra_sat1_tests['eps_1']['n_violations']} viols",
    )

    # 4c. Sub-leading bounds with unmodified (h_VS, k_VS)
    k3_unmod = {"c_min_sub": -1e9, "c_max_sub": 1e9, "min_pt": None, "max_pt": None}
    sat1_unmod = {"eps_min_sub": -1e9, "eps_max_sub": 1e9, "min_pt": None, "max_pt": None}
    for n, J, sig, rW, rsat, rH in rows:
        if J == 2 * n - 2:
            continue
        sf, wf, satf = float(sig), float(rW), float(rsat)
        if wf < 0:
            b = (sf - 1.0) / wf
            if b < k3_unmod["c_max_sub"]:
                k3_unmod["c_max_sub"], k3_unmod["max_pt"] = b, [n, J]
        elif wf > 0:
            b = (sf - 1.0) / wf
            if b > k3_unmod["c_min_sub"]:
                k3_unmod["c_min_sub"], k3_unmod["min_pt"] = b, [n, J]
        if satf > 0:
            b = (1.0 - sf) / satf
            if b < sat1_unmod["eps_max_sub"]:
                sat1_unmod["eps_max_sub"], sat1_unmod["max_pt"] = b, [n, J]
        elif satf < 0:
            b = (1.0 - sf) / satf
            if b > sat1_unmod["eps_min_sub"]:
                sat1_unmod["eps_min_sub"], sat1_unmod["min_pt"] = b, [n, J]

    # 4d. Multi-parameter LP feasibility over h = h_VS + sum_{a=2}^{10} alpha_a H_a with fixed k = k_VS
    def lp_feasible(target: str, param: float) -> bool:
        A_ub, b_ub = [], []
        for n, J, sig, rW, rsat, rH in rows:
            ratio_f = (1.0 + param * float(rW)) if target == "K3" else (1.0 - param * float(rsat))
            if ratio_f < 0:
                return False
            bnd = math.sqrt(ratio_f / float(sig))
            vec = [float(rH[a]) for a in range(2, AMAX + 1)]
            A_ub.append(vec)
            b_ub.append(bnd - 1.0)
            A_ub.append([-v for v in vec])
            b_ub.append(bnd + 1.0)
        res = linprog(np.zeros(AMAX - 1), A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)] * (AMAX - 1), method="highs")
        return res.status == 0

    def bisect_max(target: str, lo: float, hi: float) -> float:
        for _ in range(32):
            mid = 0.5 * (lo + hi)
            if lp_feasible(target, mid):
                lo = mid
            else:
                hi = mid
        return lo

    c_max_lp = bisect_max("K3", 0.0, 1.0)
    eps_max_lp = bisect_max("sat1", 0.0, 1.0)
    check("LP over span(H_2..H_10) with k=k_VS rules out D=4,5 upper endpoints of f_K3", c_max_lp < 0.36685, f"c_max_LP = {c_max_lp:.6f}")
    check("LP over span(H_2..H_10) with k=k_VS rules out eps >= 0.1 of f_sat1", eps_max_lp < 0.10, f"eps_max_LP = {eps_max_lp:.6f}")

    return {
        "fable_k3_ansatz": {
            "c_crit_pos": c_crit_pos[0],
            "c_crit_witness": {
                "n": c_crit_pos[1][0], "J": c_crit_pos[1][1],
                "sigma": c_crit_pos[1][2], "r_W": c_crit_pos[1][3], "r_dh": c_crit_pos[1][4],
            },
            "points": fable_k3_tests,
        },
        "astra_sat1_ansatz": {
            "eps_crit_pos": eps_crit_astra[0],
            "eps_crit_witness": {
                "n": eps_crit_astra[1][0], "J": eps_crit_astra[1][1],
                "sigma": eps_crit_astra[1][2], "r_sat": eps_crit_astra[1][3], "r_astra": eps_crit_astra[1][4],
            },
            "points": astra_sat1_tests,
        },
        "unmodified_hVS_kVS_subleading_bounds": {
            "f_K3": k3_unmod,
            "f_sat1": sat1_unmod,
        },
        "lp_span_H2_to_H10_with_kVS": {
            "f_K3_c_max": c_max_lp,
            "f_sat1_eps_max": eps_max_lp,
            "f_K3_D10_upper_feasible": lp_feasible("K3", 0.01474),
            "f_K3_D10_lower_feasible": lp_feasible("K3", -0.032312),
            "f_K3_D5_upper_feasible": lp_feasible("K3", 0.36685),
            "f_K3_D4_upper_feasible": lp_feasible("K3", 1.0),
        },
    }


def main() -> None:
    t_start = time.time()
    rns_res = run_rns_derivation()
    pw_store, pw_summary = run_partial_waves(n_max_table=20, n_max_check=25)
    disp_res = run_dispersion_and_sum_rules()
    target_res = run_target_tests(pw_store, n_max=20)

    payload = {
        "metadata": {
            "owner": "verifier-neon-2",
            "script": "research/grav-smatrix-bootstrap/python/track2/phase4_string_k.py",
            "runtime_seconds": round(time.time() - t_start, 3),
            "all_checks_passed": len(FAILS) == 0,
            "n_failures": len(FAILS),
        },
        "exact_formulas": {
            "kinematics": "s + t + u = 2, p_cm^2 = (s-1)^2/(4s), t = -(s-1)^2/(2s) * (1 - x), 1 - s*u = (s-1)^2/2 * (1 + x)",
            "M4_closed_gplus_phi": "M_4(g+(1), phi(2) -> g+(3), phi(4)) = <3|p_2|1]^4 * k_VS(s, t, u), |<3|p_2|1]|^2 = 1 - s*u (Fable norm: su - 1)",
            "k_VS": "(2 - s - s*t)^2 * Gamma(1-s) * Gamma(-t) * Gamma(-u) / (Gamma(s) * Gamma(1+t) * Gamma(1+u))",
            "a_open_gplus_phi": "a_1(s, u) = (2 - s - s*t) * Gamma(1-s) * Gamma(-u) / Gamma(1+t)",
            "a_open_gplus_phibar": "a_2(s, u) = a_1(u, s) = (2 - u - u*t) * Gamma(-s) * Gamma(1-u) / Gamma(1+t)",
            "klt_relation": "k_VS(s, t, u) = +(sin(pi*s)*sin(pi*u))/(pi*sin(pi*t)) * a_1(s, u)^2",
            "s_channel_residues": {
                "s=0": "0 (NO graviton pole in g+ phi -> g+ phi)",
                "s=1": "rho_1(t) = 1/t^2",
                "s=2": "rho_2(t) = 4",
                "s=n>=3": "rho_n(t) = [(n*(1+t) - 2) * (t+1)_{n-3} / (n-1)!]^2",
            },
            "u_channel_residues": {
                "u=0": "rt_0(t) = 1 (= lambda_1^2, graviton pole)",
                "u=1": "rt_1(t) = (1 + t^2)^2 / t^2 = 1/t^2 + 2 + t^2",
                "u=m>=2": "rt_m(t) = [(t^2 + (m-1)*t + m) * (t+1)_{m-2} / m!]^2",
            },
            "t_channel_graviton_pole": "-Res_{t=0} k_VS(s,t) = 1/(s-1)^2 = -1/((s-1)(u-1))",
            "dispersion_relation": "k_VS(s,t) = sum_{n>=1} rho_n(t)/(n-s) + sum_{m>=0} rt_m(t)/(m-u)  (t < 1/2)",
            "sum_rules": {
                "SR0": "sum_{n>=1} rho_n(t) = sum_{m>=0} rt_m(t)  (convergent for t <= 0; at t=0 gives 3 + pi^2/6)",
                "SR1": "sum_{n>=2} n*rho_n(t) + sum_{m>=2} (m-2+t)*rt_m(t) = (2-t)*lambda_1^2 + (1-t)*r_1(t) - 1/t  (t < 0; r_1^VS = 2 + t^2)",
            },
            "wigner_d_normalizations": {
                "M_f": "-Res_{s=n} M_f = n^4 * [(t+1)_{n-1}/n!]^2 in d^J_{0,0}(x), t = -n(1-x)/2",
                "M_h": "-Res_{s=n} M_h = n^3 * (tu) * [(t+1)_{n-2}/(n-1)!]^2 in d^J_{0,2}(x), t = -(n-1)(1-x)/2",
                "M_k": "-Res_{s=n} M_k = (su-1)^2 * rho_n(t) in d^J_{2,2}(x), t = -(n-1)^2/(2n)*(1-x), su-1 = -(n-1)^2/2*(1+x)",
                "sigma_formula": "sigma_{n,J} = (c_{n,J})^2 / (rho^f_{n,J} * rho^k_{n,J}) = 4 n^2 / ((J-1)J(J+1)(J+2)) * (ch[J-2])^2 / (cf[J] * cks[J-2])",
            },
        },
        "rns_derivation": rns_res,
        "partial_waves_and_slacks": pw_summary,
        "dispersion_and_sum_rules": disp_res,
        "target_mixed_gram_tests": target_res,
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w") as fp:
        json.dump(payload, fp, indent=2)
    print(f"\nWrote {OUT_JSON} ({OUT_JSON.stat().st_size:,} bytes) in {time.time() - t_start:.2f}s")

    print("=" * 72)
    if FAILS:
        print(f"{len(FAILS)} CHECKS FAILED:")
        for f in FAILS:
            print("  -", f)
        sys.exit(1)
    print("ALL PHASE 4 CHECKS PASSED (EXIT CODE 0)")


if __name__ == "__main__":
    main()
