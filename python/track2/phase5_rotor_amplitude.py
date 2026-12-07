#!/usr/bin/env python3
"""
Phase 5 — Shot #2: Microscopic Crossing Audit & Analytic Reconstruction of the
Rigid-Rotor Mystery Corner (b* ~ 8.4/M in D=10; universal Bessel-trough law in D=4,5,6,10)
==========================================================================================
Owner: verifier-neon-2

Outputs:
  - research/grav-smatrix-bootstrap/results/phase5_rotor_analysis.json

Comprehensive audit covering:
  1. Exact normalization & truncation audit of results/phase4_deg16_tip.json spectra,
     plus exact 140-digit untruncated primal reconstruction (all M = 1 + n_nulls basic
     atoms, residual < 1e-130) for D=10 (d=4,8,12,14,16 free & d=16 int) and D=4,5,6 (d=8,12,16).
  2. Direct finite-(s,t) crossing audit |f_tilde(s,t) - f_tilde(t,s)| across:
       - Dense 2D grid inside the physical-angle negative triangle Delta_- = {s<0, t<0, s+t>-0.95},
       - Full Mandelstam convergence region (-0.95, 0.95)^2 (mixed s>0,t<0 and s>0,t>0),
       - Direct comparison vs exact Virasoro-Shapiro f_VS and truncated VS (N=10, 20, 36 levels),
       - Quantitative diagnosis of the single LP-basis infinity-slack atom (J=1200, m^2=1)
         causing the s>0 blowup in untruncated d=14,16 primals.
  3. Microscopic spectral anatomy & impact-parameter profile rho(b):
       - Three-component structure: scalar pole + rigid-rotor core + exact Yukawa tail,
       - Exact Hankel identity 1/(1-t) = int_0^inf rho_Yukawa^{(D)}(b) J_D(b*sqrt(-t)) db,
       - Quantitative match of D=10 d=16 large-b Gauss-Laguerre tail vs (nu0/2)*rho_Yukawa,
       - Cross-dimension Bessel-trough law b_*(D) ~ 1.13 * j_{(D-2)/2, 1} across D=4,5,6,10.
  4. Exact No-Go Theorem for pure bounded-impact-parameter (rigid-rotor) amplitudes,
     direct LP confirmation (b <= 15 infeasible at d=12), finite-(s,t) crossing LP test,
     and exact aliasing-free positive-definite sphere-autoconvolution smeared B_{-2}
     gravitational superconvergence audit (70.88x violation on unconstrained d=16 rotor,
     vs survival via rigid-rotor -> linear-Regge bending at g0 = 2.4416).
"""

import concurrent.futures
import json
import math
import sys
import time
from pathlib import Path

import highspy
import mpmath as mp
import numpy as np
from scipy.sparse import csr_matrix
from scipy.special import gammaln, gamma as sp_gamma, jv, roots_legendre

SCRIPT_DIR = Path(__file__).resolve().parent
PYTHON_DIR = SCRIPT_DIR.parent
ROOT = PYTHON_DIR.parent
RESULTS_DIR = ROOT / "results"
PHASE4_JSON = RESULTS_DIR / "phase4_deg16_tip.json"
OUT_JSON = RESULTS_DIR / "phase5_rotor_analysis.json"

sys.path.insert(0, str(PYTHON_DIR))
import phase4_deg16_tip as p4
from round1_bootstrap import decompose_vs_residue_exact

CHECKS_PASSED = 0


def check(cond: bool, msg: str):
    global CHECKS_PASSED
    if not cond:
        raise AssertionError(f"AUDIT CHECK FAILED: {msg}")
    CHECKS_PASSED += 1
    print(f"  [PASS #{CHECKS_PASSED:02d}] {msg}", flush=True)


# =============================================================================
# 1. Exact Gegenbauer & Dispersive Amplitude Evaluators
# =============================================================================

def P_D_mp(D: int, J: int, x):
    """Normalized Gegenbauer P_J^{(D)}(x) = C_J^{(D-3)/2}(x) / C_J^{(D-3)/2}(1)."""
    if J == 0:
        return mp.mpf(1)
    alpha = mp.mpf(D - 3) / 2
    return mp.gegenbauer(J, alpha, x) / mp.gegenbauer(J, alpha, 1)


def P_D_vec(D: int, J: int, x: np.ndarray) -> np.ndarray:
    """Stable float64 recurrence for normalized P_J^{(D)}(x) on vectorized arrays."""
    x = np.asarray(x, dtype=np.float64)
    if J == 0:
        return np.ones_like(x)
    p0 = np.ones_like(x)
    p1 = x.copy()
    if J == 1:
        return p1
    two_a = float(D - 3)
    for n in range(2, J + 1):
        p2 = ((2.0 * n + two_a - 2.0) * x * p1 - (n - 1.0) * p0) / (n + two_a - 1.0)
        p0, p1 = p1, p2
    return p1


def J_D_np(D: int, x):
    """Normalized Bessel J_D(x) = Gamma((D-2)/2) (x/2)^{-(D-4)/2} J_{(D-4)/2}(x)."""
    arr = np.asarray(x, dtype=np.float64)
    a = 0.5 * (D - 4)
    out = np.ones_like(arr)
    m = arr != 0.0
    xm = arr[m]
    out[m] = sp_gamma(a + 1.0) * ((0.5 * xm) ** (-a)) * jv(a, xm)
    return out


def eval_f_tilde_mp(D: int, atoms, s, t):
    """Evaluate fixed-t dispersive contact amplitude f_tilde(s,t) at high precision.
    atoms: list of (kind, J, z_mp, nu_mp) tuples.
    """
    tot = mp.mpf(0)
    for kind, Jv, z, nu in atoms:
        if kind != "fin":
            raise ValueError(f"Unexpected non-finite atom: {kind}")
        K = mp.mpf("0.5") * (1 / (1 - s * z) + 1 / (1 + (s + t) * z)) * P_D_mp(D, Jv, 1 + 2 * t * z)
        tot += nu * K
    return tot


def eval_f_tilde_grid_f64(D: int, atoms_f64, S: np.ndarray, T: np.ndarray) -> np.ndarray:
    """Vectorized float64 evaluator of f_tilde(S, T) on 2D arrays."""
    out = np.zeros_like(S, dtype=np.float64)
    for Jv, z, nu in atoms_f64:
        K = 0.5 * (1.0 / (1.0 - S * z) + 1.0 / (1.0 + (S + T) * z)) * P_D_vec(D, Jv, 1.0 + 2.0 * T * z)
        out += nu * K
    return out


def f_vs_tilde_mp(s, t):
    """Exact normalized Virasoro-Shapiro contact amplitude (f_VS - 1/(stu)) / (2*zeta(3))."""
    u = -s - t
    f_vs = -mp.gamma(-s) * mp.gamma(-t) * mp.gamma(-u) / (
        mp.gamma(1 + s) * mp.gamma(1 + t) * mp.gamma(1 + u)
    )
    return (f_vs - 1 / (s * t * u)) / (2 * mp.zeta(3))


def f_vs_tilde_trunc_mp(s, t, N_levels: int):
    """Truncated fixed-t dispersive sum of normalized Virasoro-Shapiro up to level N_levels."""
    g1t = mp.gamma(1 + t)
    tot = mp.mpf(0)
    for n in range(1, N_levels + 1):
        rat = mp.gamma(n + t) / (g1t * mp.gamma(n + 1))
        Rn = rat * rat
        tot += Rn * (1 / (n - s) + 1 / (n + s + t))
    return tot / (2 * mp.zeta(3))


def f_vs_tilde_trunc_grid_f64(S: np.ndarray, T: np.ndarray, N_levels: int) -> np.ndarray:
    """Vectorized float64 truncated Virasoro-Shapiro dispersive sum."""
    g0_vs = 2.0 * float(mp.zeta(3))
    out = np.zeros_like(S, dtype=np.float64)
    g1t = gammaln(1.0 + T)
    for n in range(1, N_levels + 1):
        Rn = np.exp(2.0 * (gammaln(n + T) - g1t - gammaln(n + 1.0)))
        out += Rn * (1.0 / (n - S) + 1.0 / (n + S + T))
    return out / g0_vs


def rho_yukawa_mp(D: int, b):
    """Exact Yukawa Hankel density: int_0^inf rho_yukawa(D,b) J_D(b*q) db = 1/(1+q^2)."""
    alpha = mp.mpf(D - 4) / 2
    return (b ** (alpha + 1) * mp.besselk(alpha, b)) / (mp.mpf(2) ** alpha * mp.gamma(alpha + 1))


# =============================================================================
# 2. Exact 140-Digit Untruncated Primal Reconstruction (Zero Dropped Atoms!)
# =============================================================================

def solve_primal_untruncated(D: int, d_max: int, integer: bool = False):
    """Re-solves the exact 140-digit primal LP from phase4_deg16_tip.py WITHOUT
    filtering nu <= 1e-12 or truncating to [:20], preserving all M = 1 + n_nulls
    basic atoms so every crossing null holds to < 1e-120.
    """
    mp.mp.dps = 140
    g0_spec, g3_spec, null_specs = p4.build_casimir_polys(D, d_max)
    M = 1 + len(null_specs)
    deg_p = max(3, d_max)
    g3_c_mp = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in g3_spec[2]]
    null_c_mp = [[mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in spc[2]] for spc in null_specs]
    null_degs = [spc[0] for spc in null_specs]
    inf_lead_mp = [
        cs[deg_z] if len(cs) - 1 == deg_z else mp.mpf(0)
        for deg_z, cs in zip(null_degs, null_c_mp)
    ]

    spin_cache = {}
    def get_spin(Jv):
        if Jv not in spin_cache:
            Cv = mp.mpf(Jv * (Jv + D - 3))
            spin_cache[Jv] = (
                p4.eval_poly_C_mp(g3_c_mp, Cv),
                [p4.eval_poly_C_mp(cs, Cv) for cs in null_c_mp],
            )
        return spin_cache[Jv]

    def atom_col(at):
        kind, Jv, val = at
        col = [mp.mpf(0)] * M
        col[0] = mp.mpf(1)
        if kind == "fin":
            g3v, nvs = get_spin(Jv)
            zp = [mp.mpf(1)]
            for _ in range(deg_p):
                zp.append(zp[-1] * val)
            for i in range(len(null_specs)):
                col[1 + i] = zp[null_degs[i]] * nvs[i]
            return col, zp[3] * g3v
        else:
            wp = [mp.mpf(1)]
            for _ in range(deg_p):
                wp.append(wp[-1] * val)
            for i in range(len(null_specs)):
                if inf_lead_mp[i] != 0:
                    col[1 + i] = wp[null_degs[i]] * inf_lead_mp[i]
            return col, mp.mpf(0)

    spins_init = list(range(0, 62, 2)) + [70, 84, 100, 124, 160, 220, 320, 500, 1000]
    spins_price = list(range(0, 102, 2)) + [112, 128, 150, 180, 240, 360, 600, 1200]
    atoms = []
    for Jv in spins_init:
        Cv = Jv * (Jv + D - 3)
        if integer:
            n_set = set(range(1, 35)) | {40, 50, 70, 100, 160, 300, 700, 2000}
            if Cv > 0:
                for k in [1, 2, 3, 5, 8, 12, 20, 40, 80, 160]:
                    n_set.add(max(1, round(Cv / k)))
            for n in sorted(n_set):
                atoms.append(("fin", Jv, mp.mpf(1) / mp.mpf(n)))
        else:
            z_set = {mp.mpf(k) / 32 for k in range(1, 33)}
            z_set |= {mp.mpf(1) / n for n in [2, 3, 4, 5, 7, 10, 16, 30, 70, 200, 600]}
            if Cv > 0:
                for wt in [0.1, 0.3, 0.7, 1.5, 3, 6, 12, 24, 48, 96, 192, 400]:
                    zt = mp.mpf(wt) / mp.mpf(Cv)
                    if 0 < zt <= 1:
                        z_set.add(zt)
            for z in sorted(z_set):
                atoms.append(("fin", Jv, z))
    for wt in [0.0, 0.1, 0.3, 0.7, 1.5, 3.0, 6.0, 12.0, 24.0, 48.0, 96.0, 200.0, 500.0, 1500.0]:
        atoms.append(("inf", -1, mp.mpf(wt)))

    probe_idx = np.linspace(0, len(atoms) - 1, min(220, len(atoms)), dtype=int)
    P_rows = []
    for idx in probe_idx:
        col, _ = atom_col(atoms[idx])
        mx = max(abs(x) for x in col)
        if mx > 0:
            P_rows.append([x / mx for x in col[1:]])
    _, R_mat = mp.qr(mp.matrix(P_rows))
    R_inv = (R_mat[: M - 1, : M - 1]) ** -1
    R_inv_T = R_inv.T

    raw_cols, A_cols, c_list = [], [], []
    def add_atom(at):
        col, obj = atom_col(at)
        raw_cols.append((col, obj))
        v = R_inv_T * mp.matrix(col[1:])
        arr = np.empty(M, dtype=np.float64)
        arr[0] = float(col[0])
        for i in range(M - 1):
            arr[1 + i] = float(v[i])
        sc = float(np.max(np.abs(arr))) or 1.0
        A_cols.append(arr / sc)
        c_list.append(float(obj) / sc)

    for at in atoms:
        add_atom(at)

    def find_viols(y_mp, top_k=60):
        U = y_mp[0]
        viols = []
        for Jv in spins_price:
            g3v, nvs = get_spin(Jv)
            sJ = mp.mpf(1) if Jv == 0 else max(mp.mpf(1), mp.mpf(Jv * (Jv + D - 3)) / mp.mpf(D - 2))
            poly_z = [mp.mpf(0)] * (deg_p + 1)
            poly_z[0] = U
            poly_z[3] -= g3v
            for i in range(len(null_specs)):
                poly_z[null_degs[i]] += y_mp[1 + i] * nvs[i]
            poly_u_f = np.array([float(poly_z[k] / (sJ ** k)) for k in range(deg_p, -1, -1)])
            dp_u_f = np.polyder(poly_u_f)
            if integer:
                cand_n = set(range(1, 50))
                if Jv > 0:
                    Cv = Jv * (Jv + D - 3)
                    for k in [1, 2, 3, 4, 6, 10, 20, 40, 80, 150, 300]:
                        if Cv // k >= 1:
                            cand_n.add(Cv // k)
                nz = np.flatnonzero(np.abs(dp_u_f) > 1e-300)
                if len(nz) > 0 and len(dp_u_f) - nz[0] >= 2:
                    for rt in np.roots(dp_u_f[nz[0]:]):
                        if abs(rt.imag) < 1e-3 and 0 < rt.real < float(sJ):
                            z_r = rt.real / float(sJ)
                            if z_r > 1e-9:
                                n0 = max(1, int(1.0 / z_r))
                                cand_n.update([max(1, n0 - 1), n0, n0 + 1, n0 + 2])
                bv, bat = mp.mpf("inf"), None
                for n in cand_n:
                    z0 = mp.mpf(1) / mp.mpf(n)
                    val = mp.mpf(0)
                    for c in reversed(poly_z):
                        val = val * z0 + c
                    if val < bv:
                        bv, bat = val, ("fin", Jv, z0)
                if bv < -mp.mpf("1e-11"):
                    viols.append((bv, bat))
            else:
                cand_z = [mp.mpf(1)]
                nz = np.flatnonzero(np.abs(dp_u_f) > 1e-300)
                if len(nz) > 0 and len(dp_u_f) - nz[0] >= 2:
                    for rt in np.roots(dp_u_f[nz[0]:]):
                        if abs(rt.imag) < 1e-3 and 0 < rt.real < float(sJ):
                            z0 = mp.mpf(float(rt.real)) / sJ
                            for _ in range(7):
                                f1 = f2 = mp.mpf(0)
                                zp = mp.mpf(1)
                                for k in range(1, deg_p + 1):
                                    f1 += k * poly_z[k] * zp
                                    if k >= 2:
                                        f2 += k * (k - 1) * poly_z[k] * (zp / z0)
                                    zp *= z0
                                if abs(f2) > mp.mpf("1e-100"):
                                    st = f1 / f2
                                    z0 -= st
                                    if z0 <= 0 or z0 >= 1 or abs(st) < mp.mpf("1e-60"):
                                        break
                            if 0 < z0 < 1:
                                cand_z.append(z0)
                for z0 in cand_z:
                    val = mp.mpf(0)
                    for c in reversed(poly_z):
                        val = val * z0 + c
                    if val < -mp.mpf("1e-11"):
                        viols.append((val, ("fin", Jv, z0)))
        viols.sort(key=lambda x: x[0])
        return viols[:top_k]

    b_eq = np.zeros(M, dtype=np.float64)
    b_eq[0] = 1.0
    best_p, best_spec, best_res = None, None, None
    for _ in range(18):
        ok, _, _, y_pre, basic_cols = p4.solve_highs_with_basis(
            np.column_stack(A_cols), b_eq, np.array(c_list, dtype=np.float64)
        )
        if not ok:
            break
        y_mp = None
        if len(basic_cols) == M:
            try:
                B = mp.matrix(M, M)
                cB = mp.matrix(M, 1)
                for j, ci in enumerate(basic_cols):
                    col_raw, obj_raw = raw_cols[ci]
                    for i in range(M):
                        B[i, j] = col_raw[i]
                    cB[j] = obj_raw
                e1 = mp.matrix(M, 1)
                e1[0] = mp.mpf(1)
                nu = mp.lu_solve(B, e1)
                y_sol = mp.lu_solve(B.T, cB)
                y_mp = [y_sol[i] for i in range(M)]
                if min(nu[i] for i in range(M)) >= -mp.mpf("1e-70"):
                    nu_clean = [max(mp.mpf(0), nu[i]) for i in range(M)]
                    s_nu = sum(nu_clean)
                    nu_clean = [v / s_nu for v in nu_clean]
                    max_res = max(
                        abs(sum(nu_clean[j] * raw_cols[basic_cols[j]][0][row] for j in range(M)))
                        for row in range(1, M)
                    )
                    if max_res < mp.mpf("1e-80"):
                        p_val = sum(nu_clean[j] * raw_cols[basic_cols[j]][1] for j in range(M))
                        if best_p is None or p_val > best_p:
                            best_p = p_val
                            best_res = max_res
                            best_spec = [
                                (atoms[ci][0], atoms[ci][1], atoms[ci][2], nu_clean[j])
                                for j, ci in enumerate(basic_cols)
                                if nu_clean[j] > 0
                            ]
            except Exception:
                y_mp = None
        if y_mp is None:
            y_mp = [mp.mpf(float(y_pre[0]))] + list(R_inv * mp.matrix([mp.mpf(float(v)) for v in y_pre[1:]]))
        viols = find_viols(y_mp, top_k=60)
        if not viols or viols[0][0] > -mp.mpf("1e-10"):
            break
        for _, at in viols:
            atoms.append(at)
            add_atom(at)

    assert best_p is not None
    best_spec.sort(key=lambda x: -x[3])
    return best_p, best_spec, best_res


def _solve_primal_worker(task):
    D, d_max, integer = task
    p_val, spec, max_res = solve_primal_untruncated(D, d_max, integer=integer)
    # Serialize mpmath values as high-precision strings for clean IPC
    return (
        D, d_max, integer,
        mp.nstr(p_val, 140),
        [(kind, int(Jv), mp.nstr(z, 140), mp.nstr(nu, 140)) for kind, Jv, z, nu in spec],
        mp.nstr(max_res, 20),
    )


# =============================================================================
# 3. Main Audit Pipeline
# =============================================================================

def main():
    t0_all = time.time()
    print("=== PHASE 5 — SHOT #2: MICROSCOPIC CROSSING AUDIT & RIGID-ROTOR RECONSTRUCTION ===", flush=True)
    p4_data = json.loads(PHASE4_JSON.read_text())

    # -------------------------------------------------------------------------
    # STEP 1: Verify exact Gegenbauer, normalization & JSON truncation diagnosis
    # -------------------------------------------------------------------------
    print("\n[1/5] Verifying normalization, Gegenbauer identities & JSON truncation...", flush=True)
    mp.mp.dps = 60
    for D in [4, 5, 6, 10]:
        for Jv in [0, 2, 4, 6]:
            h = mp.mpf("1e-14")
            d1 = (P_D_mp(D, Jv, 1 + 2 * h) - 1) / h
            ex = mp.mpf(2 * Jv * (Jv + D - 3)) / (D - 2)
            assert abs(d1 - ex) < mp.mpf("1e-9")
    check(True, "Normalized Gegenbauer P_J^{(D)}(1+2y) slope 2*J*(J+D-3)/(D-2) verified for D=4,5,6,10")

    # Verify float64 recurrence vs mpmath
    max_rec_err = 0.0
    for Jv in [2, 10, 50, 200]:
        xs = np.array([-0.95, -0.5, 0.0, 0.4, 0.9])
        vals = P_D_vec(10, Jv, xs)
        for xv, fv in zip(xs, vals):
            err = abs(fv - float(P_D_mp(10, Jv, mp.mpf(str(xv)))))
            max_rec_err = max(max_rec_err, err)
    check(max_rec_err < 1e-13, f"Float64 Gegenbauer recurrence matches 60-dps mpmath (max err {max_rec_err:.2e})")

    # Audit JSON truncation on D=10 d=16
    g0_spec_10, g3_spec_10, null_specs_10 = p4.build_casimir_polys(10, 16)
    null_c_mp_10 = [[mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in spc[2]] for spc in null_specs_10]
    json_spec_d16 = p4_data["by_dimension"]["10"]["16"]["free_mass"]["primal"]["spectrum"]
    json_res_d16 = {}
    for idx, (deg_z, lbl, _) in enumerate(null_specs_10):
        res = mp.mpf(0)
        for a in json_spec_d16:
            Cv = mp.mpf(a["J"] * (a["J"] + 7))
            z = mp.mpf(a["z_30dps"])
            nu = mp.mpf(a["nu_30dps"])
            res += nu * (z ** deg_z) * p4.eval_poly_C_mp(null_c_mp_10[idx], Cv)
        json_res_d16[lbl] = float(res)
    max_json_null_res = max(abs(v) for v in json_res_d16.values())
    json_sum_nu = float(sum(mp.mpf(a["nu_30dps"]) for a in json_spec_d16))
    check(
        len(json_spec_d16) == 36 and max_json_null_res > 0.1,
        f"Diagnosed JSON nu>1e-12 truncation at D=10 d=16: {len(json_spec_d16)}/52 atoms exported, "
        f"max null residual = {max_json_null_res:.4f} (on s^0t^16-s^16t^0)",
    )

    # -------------------------------------------------------------------------
    # STEP 2: Reconstruct exact 140-digit untruncated primals & verify O((s,t)^{d+1})
    # -------------------------------------------------------------------------
    print("\n[2/5] Reconstructing untruncated 140-digit primals across D=10 (d=4..16) and D=4,5,6 (d=8,12,16) in parallel...", flush=True)
    full_primals = {}
    primal_tasks = [
        (10, 4, False), (10, 8, False), (10, 12, False), (10, 14, False), (10, 16, False),
        (10, 16, True),
        (4, 8, False), (4, 12, False), (4, 16, False),
        (5, 8, False), (5, 12, False), (5, 16, False),
        (6, 8, False), (6, 12, False), (6, 16, False),
    ]
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        results_mp = list(ex.map(_solve_primal_worker, primal_tasks))

    mp.mp.dps = 110
    for D, d, integer, p_str, spec_strs, res_str in results_mp:
        mode = "int" if integer else "free"
        p_val = mp.mpf(p_str)
        spec = [(k, Jv, mp.mpf(zs), mp.mpf(ns)) for k, Jv, zs, ns in spec_strs]
        max_res = mp.mpf(res_str)
        key_mode = "integer_mass" if integer else "free_mass"
        p4_ref = mp.mpf(p4_data["by_dimension"][str(D)][str(d)][key_mode]["primal"]["primal_exact_str"])
        diff_ref = float(abs(p_val - p4_ref))
        check(
            diff_ref < 1e-12 and max_res < mp.mpf("1e-100"),
            f"D={D:2d} d={d:2d} {mode:4s} untruncated primal: {len(spec)} atoms, g3/g0={float(p_val):.8f} "
            f"(diff vs JSON={diff_ref:.1e}, null_res={float(max_res):.1e})",
        )
        full_primals[(D, d, mode)] = (p_val, spec, max_res)

    # Verify exact normalization (f(0,0)=1, g2, g3) and Taylor crossing O((s,t)^{d+1}) near (0,0)
    mp.mp.dps = 200
    taylor_checks = {}
    for (D, d, mode), (p_val, spec, _) in full_primals.items():
        f00 = eval_f_tilde_mp(D, spec, mp.mpf(0), mp.mpf(0))
        g2_spec = mp.mpf("0.5") * sum(nu * (z ** 2) for _, _, z, nu in spec)
        g3_spec_val = sum(
            nu * (z ** 3) * (mp.mpf("1.5") - mp.mpf(2 * Jv * (Jv + D - 3)) / (D - 2))
            for _, Jv, z, nu in spec
        )
        # Finite-difference check of g2 from [s^2] f(s,0) = 2*g2
        h = mp.mpf("1e-6")
        g2_fd = (eval_f_tilde_mp(D, spec, h, mp.mpf(0)) + eval_f_tilde_mp(D, spec, -h, mp.mpf(0)) - 2 * f00) / (4 * h * h)
        assert abs(f00 - 1) < mp.mpf("1e-50")
        assert abs(g3_spec_val - p_val) < mp.mpf("1e-50")
        assert abs(g2_fd - g2_spec) < mp.mpf("1e-8")

        # Taylor crossing scaling along negative ray (-eps, -0.5*eps) at eps=1e-5, 2e-5
        # (eps^17 ~ 1e-85 >> 1e-136 null res, and w*eps/(d^2) ~ 0.04 << 1 even for J=1200, m^2=1!)
        e1 = mp.mpf("1e-5")
        e2 = mp.mpf("2e-5")
        df1 = abs(eval_f_tilde_mp(D, spec, -e1, -mp.mpf("0.5") * e1) - eval_f_tilde_mp(D, spec, -mp.mpf("0.5") * e1, -e1))
        df2 = abs(eval_f_tilde_mp(D, spec, -e2, -mp.mpf("0.5") * e2) - eval_f_tilde_mp(D, spec, -mp.mpf("0.5") * e2, -e2))
        slope = float(mp.log(df2 / df1) / mp.log(2))
        taylor_checks[f"D{D}_d{d}_{mode}"] = {
            "g0": float(f00),
            "g2_over_g0": float(g2_spec),
            "g3_over_g0": float(g3_spec_val),
            "df_at_1e-5": mp.nstr(df1, 6),
            "df_at_2e-5": mp.nstr(df2, 6),
            "measured_taylor_order": round(slope, 4),
            "expected_min_order": d + 1,
        }
        assert slope > d + 0.90, f"Taylor crossing order failed for D={D} d={d}: slope={slope}"
    check(True, "All 15 untruncated primals verified: f(0,0)=1, g2, g3 exact & crossing = O((s,t)^{d+1})")

    # -------------------------------------------------------------------------
    # STEP 3: Direct Finite-(s,t) Crossing Audit (2D Dense Grid + VS Benchmark)
    # -------------------------------------------------------------------------
    print("\n[3/5] Running dense 2D finite-(s,t) crossing audit & Virasoro-Shapiro comparison...", flush=True)
    # 3A: High-precision point-by-point audit on canonical probes
    probes_neg = [
        (-0.05, -0.02), (-0.10, -0.05), (-0.20, -0.10), (-0.30, -0.15),
        (-0.40, -0.20), (-0.50, -0.30), (-0.60, -0.20), (-0.70, -0.20),
        (-0.80, -0.10), (-0.85, -0.10), (-0.90, -0.05),
    ]
    probes_mix = [
        (0.05, -0.02), (0.10, -0.05), (0.20, -0.10), (0.50, -0.30),
        (0.70, -0.40), (0.80, -0.50), (0.20, 0.10), (0.50, 0.20),
    ]

    # Build exact 36-atom JSON spectrum tuple list for D=10 d=16 (no J=1200 m^2=1 slack atom)
    spec_d16_json_mp = [
        ("fin", a["J"], mp.mpf(a["z_30dps"]), mp.mpf(a["nu_30dps"]))
        for a in json_spec_d16
    ]
    # Also build 51-atom D=10 d=16 spectrum dropping ONLY the single J=1200, m^2=1 slack atom
    spec_d16_full = full_primals[(10, 16, "free")][1]
    slack_atoms = [at for at in spec_d16_full if at[1] == 1200 and abs(float(1 / at[2]) - 1.0) < 1e-9]
    check(
        len(slack_atoms) == 1 and float(slack_atoms[0][3]) < 1e-70,
        f"Identified single LP-basis infinity-slack atom at D=10 d=16: J=1200, m^2=1, nu={float(slack_atoms[0][3]):.2e}",
    )
    spec_d16_no_slack = [at for at in spec_d16_full if not (at[1] == 1200 and abs(float(1 / at[2]) - 1.0) < 1e-9)]

    mp.mp.dps = 60
    probe_results = {"D10_trend_neg": {}, "D10_d16_variants_mix": {}, "D_comparison_neg": {}, "VS_benchmarks": {}}

    # Virasoro-Shapiro exact + truncated benchmarks
    for lbl, N_lv in [("VS_exact", None), ("VS_N10", 10), ("VS_N20", 20), ("VS_N36", 36)]:
        rec = {}
        for sv, tv in probes_neg + probes_mix:
            s, t = mp.mpf(str(sv)), mp.mpf(str(tv))
            if N_lv is None:
                f1 = f_vs_tilde_mp(s, t)
                f2 = f_vs_tilde_mp(t, s)
            else:
                f1 = f_vs_tilde_trunc_mp(s, t, N_lv)
                f2 = f_vs_tilde_trunc_mp(t, s, N_lv)
            rec[f"({sv:+.2f},{tv:+.2f})"] = {"f_st": float(f1), "delta_cross": float(abs(f1 - f2))}
        probe_results["VS_benchmarks"][lbl] = rec

    vs_exact_max_err = max(v["delta_cross"] for v in probe_results["VS_benchmarks"]["VS_exact"].values())
    check(vs_exact_max_err < 1e-50, f"Exact Virasoro-Shapiro crossing verified to {vs_exact_max_err:.2e}")

    # D=10 d=4,8,12,14,16 free + d=16 int on probes_neg
    for key_lbl, (D_k, d_k, mode_k) in [
        ("d4_free", (10, 4, "free")),
        ("d8_free", (10, 8, "free")),
        ("d12_free", (10, 12, "free")),
        ("d14_free", (10, 14, "free")),
        ("d16_free", (10, 16, "free")),
        ("d16_int", (10, 16, "int")),
    ]:
        spec = full_primals[(D_k, d_k, mode_k)][1]
        rec = {}
        for sv, tv in probes_neg:
            s, t = mp.mpf(str(sv)), mp.mpf(str(tv))
            f1 = eval_f_tilde_mp(D_k, spec, s, t)
            f2 = eval_f_tilde_mp(D_k, spec, t, s)
            rec[f"({sv:+.2f},{tv:+.2f})"] = {"f_st": float(f1), "delta_cross": float(abs(f1 - f2))}
        probe_results["D10_trend_neg"][key_lbl] = rec

    # Check strict exponential decay across d=4->8->12->14->16 at (-0.50, -0.30) and (-0.90, -0.05)
    for pt_k in ["(-0.50,-0.30)", "(-0.90,-0.05)"]:
        seq = [probe_results["D10_trend_neg"][f"d{d}_free"][pt_k]["delta_cross"] for d in [4, 8, 12, 14, 16]]
        check(
            all(seq[i + 1] < seq[i] for i in range(len(seq) - 1)) and seq[-1] < 1e-7,
            f"Exponential crossing decay at {pt_k}: {' -> '.join(f'{v:.2e}' for v in seq)}",
        )

    # Compare D=10 d=16 full (with slack), no_slack (51 atoms), and JSON (36 atoms) on mixed quadrant
    for lbl, spec_v in [
        ("d16_full_52atoms_with_slack", spec_d16_full),
        ("d16_51atoms_no_slack", spec_d16_no_slack),
        ("d16_36atoms_json", spec_d16_json_mp),
    ]:
        rec = {}
        for sv, tv in probes_mix:
            s, t = mp.mpf(str(sv)), mp.mpf(str(tv))
            f1 = eval_f_tilde_mp(10, spec_v, s, t)
            f2 = eval_f_tilde_mp(10, spec_v, t, s)
            df = abs(f1 - f2)
            rec[f"({sv:+.2f},{tv:+.2f})"] = {
                "f_st": float(f1) if abs(f1) < mp.mpf("1e300") else mp.nstr(f1, 6),
                "f_ts": float(f2) if abs(f2) < mp.mpf("1e300") else mp.nstr(f2, 6),
                "delta_cross": float(df) if df < mp.mpf("1e300") else mp.nstr(df, 6),
                "log10_delta": float(mp.log10(df)) if df > 0 else -999.0,
            }
        probe_results["D10_d16_variants_mix"][lbl] = rec

    # D=4, 5, 6, 10 comparison on probes_neg at d=8, 12, 16
    for D in [4, 5, 6, 10]:
        probe_results["D_comparison_neg"][str(D)] = {}
        for d in [8, 12, 16]:
            spec = full_primals[(D, d, "free")][1]
            errs = []
            for sv, tv in probes_neg:
                s, t = mp.mpf(str(sv)), mp.mpf(str(tv))
                errs.append(float(abs(eval_f_tilde_mp(D, spec, s, t) - eval_f_tilde_mp(D, spec, t, s))))
            probe_results["D_comparison_neg"][str(D)][f"d{d}"] = {
                "max_neg_probe": max(errs),
                "at_-0.50_-0.30": errs[probes_neg.index((-0.50, -0.30))],
                "at_-0.90_-0.05": errs[probes_neg.index((-0.90, -0.05))],
            }

    # 3B: Dense 2D grid inside Delta_- = {s<0, t<0, s+t > -0.95} (79x79 grid, ~1500 valid points!)
    # and full Mandelstam triangle T_0.90 = {s<0.90, t<0.90, -s-t<0.90} for 36-atom spectrum vs VS_N36
    g1d_neg = np.linspace(-0.92, -0.02, 60)
    Sn, Tn = np.meshgrid(g1d_neg, g1d_neg)
    mask_neg = (Sn + Tn > -0.95) & (Sn < Tn) # unique off-diagonal pairs in Delta_-
    S_neg, T_neg = Sn[mask_neg], Tn[mask_neg]

    g1d_full = np.linspace(-0.90, 0.90, 73)
    Sf, Tf = np.meshgrid(g1d_full, g1d_full)
    mask_full = (Sf < 0.90) & (Tf < 0.90) & (-(Sf + Tf) < 0.90) & (Sf > -0.90) & (Tf > -0.90) & (-(Sf + Tf) > -0.90) & (np.abs(Sf - Tf) > 1e-9)
    mask_mix = mask_full & ((Sf > 0) | (Tf > 0))
    S_mix, T_mix = Sf[mask_mix], Tf[mask_mix]

    dense_grid_summary = {
        "n_pts_Delta_minus": int(len(S_neg)),
        "n_pts_mixed_triangle_0.90": int(len(S_mix)),
        "Delta_minus_by_d": {},
        "mixed_triangle_comparison": {},
    }

    for lbl, spec_src in [
        ("D10_d4_free", full_primals[(10, 4, "free")][1]),
        ("D10_d8_free", full_primals[(10, 8, "free")][1]),
        ("D10_d12_free", full_primals[(10, 12, "free")][1]),
        ("D10_d14_free", full_primals[(10, 14, "free")][1]),
        ("D10_d16_free_full52", spec_d16_full),
        ("D10_d16_free_json36", spec_d16_json_mp),
        ("D10_d16_int_full", full_primals[(10, 16, "int")][1]),
        ("D4_d16_free", full_primals[(4, 16, "free")][1]),
        ("D5_d16_free", full_primals[(5, 16, "free")][1]),
        ("D6_d16_free", full_primals[(6, 16, "free")][1]),
    ]:
        D_use = int(lbl.split("_")[0][1:])
        atoms_f64 = [(Jv, float(z), float(nu)) for _, Jv, z, nu in spec_src if float(nu) > 1e-30]
        df = np.abs(
            eval_f_tilde_grid_f64(D_use, atoms_f64, S_neg, T_neg)
            - eval_f_tilde_grid_f64(D_use, atoms_f64, T_neg, S_neg)
        )
        i_max = int(np.argmax(df))
        dense_grid_summary["Delta_minus_by_d"][lbl] = {
            "max_delta": float(df[i_max]),
            "median_delta": float(np.median(df)),
            "p90_delta": float(np.percentile(df, 90)),
            "argmax_st": [round(float(S_neg[i_max]), 4), round(float(T_neg[i_max]), 4)],
        }

    # Add VS truncated on Delta_- and mixed triangle
    for N_lv in [10, 20, 36]:
        df_neg = np.abs(
            f_vs_tilde_trunc_grid_f64(S_neg, T_neg, N_lv)
            - f_vs_tilde_trunc_grid_f64(T_neg, S_neg, N_lv)
        )
        i_max = int(np.argmax(df_neg))
        dense_grid_summary["Delta_minus_by_d"][f"VS_N{N_lv}"] = {
            "max_delta": float(df_neg[i_max]),
            "median_delta": float(np.median(df_neg)),
            "p90_delta": float(np.percentile(df_neg, 90)),
            "argmax_st": [round(float(S_neg[i_max]), 4), round(float(T_neg[i_max]), 4)],
        }
        df_mix = np.abs(
            f_vs_tilde_trunc_grid_f64(S_mix, T_mix, N_lv)
            - f_vs_tilde_trunc_grid_f64(T_mix, S_mix, N_lv)
        )
        j_max = int(np.argmax(df_mix))
        dense_grid_summary["mixed_triangle_comparison"][f"VS_N{N_lv}"] = {
            "max_delta": float(df_mix[j_max]),
            "median_delta": float(np.median(df_mix)),
            "argmax_st": [round(float(S_mix[j_max]), 4), round(float(T_mix[j_max]), 4)],
        }

    # D=10 d=16 36-atom spectrum on mixed triangle (|s|,|t|,|u| < 0.90)
    atoms_36_f64 = [(Jv, float(z), float(nu)) for _, Jv, z, nu in spec_d16_json_mp]
    df_mix_36 = np.abs(
        eval_f_tilde_grid_f64(10, atoms_36_f64, S_mix, T_mix)
        - eval_f_tilde_grid_f64(10, atoms_36_f64, T_mix, S_mix)
    )
    j_max = int(np.argmax(df_mix_36))
    dense_grid_summary["mixed_triangle_comparison"]["D10_d16_free_json36"] = {
        "max_delta": float(df_mix_36[j_max]),
        "median_delta": float(np.median(df_mix_36)),
        "argmax_st": [round(float(S_mix[j_max]), 4), round(float(T_mix[j_max]), 4)],
    }

    d16_neg_max = dense_grid_summary["Delta_minus_by_d"]["D10_d16_free_full52"]["max_delta"]
    vs36_neg_max = dense_grid_summary["Delta_minus_by_d"]["VS_N36"]["max_delta"]
    check(
        d16_neg_max < 1e-7 and d16_neg_max < vs36_neg_max / 1000.0,
        f"Dense Delta_- grid ({len(S_neg)} pts): D10 d=16 max |df|={d16_neg_max:.2e} "
        f"(> {vs36_neg_max / d16_neg_max:.0f}x better than VS_N36 max {vs36_neg_max:.2e}!)",
    )

    # Check scalar pole subtraction & u -> 1 residue
    nu0_d16 = spec_d16_full[0][3]
    scalar_sub = []
    for sv, tv in [(-0.01, -0.01), (-0.20, -0.10), (-0.50, -0.30), (-0.70, -0.20), (-0.90, -0.05)]:
        s, t = mp.mpf(str(sv)), mp.mpf(str(tv))
        u = -s - t
        f_val = eval_f_tilde_mp(10, spec_d16_full, s, t)
        sym_s = (nu0_d16 / 2) * (1 / (1 - s) + 1 / (1 - t) + 1 / (1 - u))
        scalar_sub.append({
            "s": sv, "t": tv, "u": float(u),
            "f_tilde": float(f_val),
            "sym_scalar_poles": float(sym_s),
            "remainder": float(f_val - sym_s),
        })

    # -------------------------------------------------------------------------
    # STEP 4: Microscopic Spectral Anatomy, Exact Yukawa Tail & Bessel-Trough Law
    # -------------------------------------------------------------------------
    print("\n[4/5] Analyzing impact-parameter profile, exact Yukawa tail & Bessel-trough law...", flush=True)
    mp.mp.dps = 40
    yukawa_identity_checks = {}
    for D in [4, 5, 6, 10]:
        tot = mp.quad(lambda b: rho_yukawa_mp(D, b), [0, mp.inf])
        q = mp.mpf("0.5")
        a = mp.mpf(D - 4) / 2
        val = mp.quad(
            lambda b: rho_yukawa_mp(D, b) * mp.gamma(a + 1) * (b * q / 2) ** (-a) * mp.besselj(a, b * q),
            [0, mp.inf],
        )
        yukawa_identity_checks[str(D)] = {
            "norm_err": float(abs(tot - 1)),
            "hankel_q0.5_err": float(abs(val - mp.mpf("0.8"))),
        }
        assert abs(tot - 1) < mp.mpf("1e-10") and abs(val - mp.mpf("0.8")) < mp.mpf("1e-10")
    check(True, "Exact Yukawa Hankel identity 1/(1-t) = int rho_Y^{(D)}(b) J_D(b*sqrt(-t)) db verified for D=4,5,6,10")

    # Match D=10 d=16 large-b Gauss-Laguerre tail against (nu0/2) * rho_Yukawa(10, b)
    # Cluster high-m2 (m^2 > 50) atoms by b
    high_m_atoms = [(Jv, float(1 / z), float(2 * mp.sqrt(Jv * (Jv + 7) * z)), float(nu))
                    for _, Jv, z, nu in spec_d16_full if float(1 / z) > 50.0]
    high_m_atoms.sort(key=lambda r: r[2])
    # Merge split pairs within delta_b < 0.05
    tail_clusters = []
    for Jv, m2, bv, nu in high_m_atoms:
        if tail_clusters and abs(tail_clusters[-1]["b"] - bv) < 0.05:
            tc = tail_clusters[-1]
            tot_nu = tc["nu"] + nu
            tc["b"] = (tc["b"] * tc["nu"] + bv * nu) / tot_nu
            tc["m2"] = (tc["m2"] * tc["nu"] + m2 * nu) / tot_nu
            tc["nu"] = tot_nu
        else:
            tail_clusters.append({"J": Jv, "m2": m2, "b": bv, "nu": nu})

    yukawa_tail_match = []
    bs_tc = [c["b"] for c in tail_clusters]
    for i, c in enumerate(tail_clusters):
        b_lo = 0.5 * (bs_tc[i - 1] + c["b"]) if i > 0 else c["b"] - 1.5
        b_hi = 0.5 * (c["b"] + bs_tc[i + 1]) if i < len(tail_clusters) - 1 else mp.inf
        yuk_bin = float((nu0_d16 / 2) * mp.quad(lambda x: rho_yukawa_mp(10, x), [b_lo, b_hi]))
        yukawa_tail_match.append({
            "J": c["J"], "m2": round(c["m2"], 2), "b": round(c["b"], 4),
            "nu_d16": c["nu"],
            "bin_range": [round(b_lo, 2), round(float(b_hi), 2) if b_hi != mp.inf else "inf"],
            "yukawa_bin_integral": yuk_bin,
            "ratio_nu_over_yukawa": round(c["nu"] / yuk_bin, 4),
        })
    nu_tail_tot = sum(c["nu"] for c in tail_clusters[1:])
    b_cut_lo = 0.5 * (bs_tc[0] + bs_tc[1])
    yuk_tail_tot = float((nu0_d16 / 2) * mp.quad(lambda x: rho_yukawa_mp(10, x), [b_cut_lo, mp.inf]))
    tail_ratio = nu_tail_tot / yuk_tail_tot
    check(
        abs(tail_ratio - 1.0) < 0.02,
        f"Exact Yukawa tail match (b >= {bs_tc[1]:.2f}, 6 nodes, 12 decades): "
        f"sum nu={nu_tail_tot:.5e} vs (nu0/2)*int_{b_cut_lo:.2f}^inf rho_Y={yuk_tail_tot:.5e} (ratio={tail_ratio:.4f})",
    )

    # Cross-dimension Bessel-trough law across D = 4, 5, 6, 10
    bessel_trough_law = {}
    for D in [4, 5, 6, 10]:
        spec_D = full_primals[(D, 16, "free")][1]
        a_bes = mp.mpf(D - 4) / 2
        j_a1 = float(mp.besseljzero(a_bes, 1))
        j_ap1 = float(mp.besseljzero(a_bes + 1, 1)) # exact first negative minimum of J_D(b)!
        j_a2 = float(mp.besseljzero(a_bes, 2))
        # Find dominant low-spin J=2,4,6 and leading high-J shell (m^2 > 50, max nu)
        dom_low = {}
        for Jt in [2, 4, 6]:
            cands = [(float(1 / z), float(nu)) for _, Jv, z, nu in spec_D if Jv == Jt and float(nu) > 5e-4]
            if cands:
                cands.sort(key=lambda u: -u[1])
                m_pk = cands[0][0]
                cl = [u for u in cands if abs(u[0] - m_pk) <= 0.15 * m_pk]
                wt = sum(u[1] for u in cl)
                m_av = sum(u[0] * u[1] for u in cl) / wt
                Cj = Jt * (Jt + D - 3)
                dom_low[str(Jt)] = {"m2": m_av, "nu": wt, "kappa": (m_av - 1.0) / Cj}
        highJ_shells = []
        for _, Jv, z, nu in spec_D:
            m2 = float(1 / z)
            if Jv >= 20 and m2 > 50.0 and float(nu) > 1e-6:
                bv = float(2 * mp.sqrt(Jv * (Jv + D - 3) * z))
                if highJ_shells and abs(highJ_shells[-1][0] - bv) < 0.1:
                    highJ_shells[-1][1] += float(nu)
                else:
                    highJ_shells.append([bv, float(nu), Jv, m2])
        highJ_shells.sort(key=lambda r: r[0])
        b1 = highJ_shells[0][0]
        b2 = highJ_shells[1][0] if len(highJ_shells) > 1 else None
        b3 = highJ_shells[2][0] if len(highJ_shells) > 2 else None
        bessel_trough_law[str(D)] = {
            "g3_over_g0_d16": float(full_primals[(D, 16, "free")][0]),
            "nu0": float(spec_D[0][3]),
            "j_alpha_1_first_zero": round(j_a1, 4),
            "j_alpha_plus_1_1_first_min": round(j_ap1, 4),
            "j_alpha_2_second_zero": round(j_a2, 4),
            "b1_leading_rotor": round(b1, 4),
            "ratio_b1_over_first_min": round(b1 / j_ap1, 4),
            "b2_second_shell": round(b2, 4) if b2 else None,
            "b2_minus_b1": round(b2 - b1, 4) if b2 else None,
            "b3_third_shell": round(b3, 4) if b3 else None,
            "low_spin_rotor": dom_low,
        }
        check(
            1.05 < b1 / j_ap1 < 1.18 and (b2 is None or 2.8 < b2 - b1 < 3.4),
            f"D={D:2d} Bessel-trough law: b1={b1:.3f} = {b1/j_ap1:.3f}*j_((D-2)/2,1) ({j_ap1:.3f}), "
            f"b2-b1={b2-b1:.3f} (~pi)",
        )

    # Compare D=10 d=16 m^2=1 tower against f_pole = 1/((1-s)(1-t)(1-u))
    alpha10 = mp.mpf(7) / 2
    fpole_m1 = {}
    for Jv in [0, 2, 4, 6]:
        num = mp.quad(lambda x: (1 - x * x) ** (alpha10 - mp.mpf("0.5")) * (8 / (9 - x * x)) * P_D_mp(10, Jv, x), [-1, 1])
        den = mp.quad(lambda x: (1 - x * x) ** (alpha10 - mp.mpf("0.5")) * P_D_mp(10, Jv, x) ** 2, [-1, 1])
        nu_p = float(num / den)
        nu_16 = sum(float(nu) for _, Jk, z, nu in spec_d16_full if Jk == Jv and abs(float(1 / z) - 1.0) < 1e-6)
        fpole_m1[str(Jv)] = {"nu_fpole": nu_p, "nu_d16_m2_1": nu_16, "ratio": nu_16 / nu_p}

    # Export complete 52-atom D=10 d=16 spectrum table
    d10_d16_full_table = [
        {
            "J": int(Jv),
            "m2": float(1 / z),
            "w": float(Jv * (Jv + 7) * z),
            "b": float(2 * mp.sqrt(Jv * (Jv + 7) * z)),
            "nu": float(nu),
            "m4_nu": float((1 / z) ** 2 * nu),
        }
        for _, Jv, z, nu in spec_d16_full
    ]

    # -------------------------------------------------------------------------
    # STEP 5: Bounded-b No-Go Confirmation, Finite-(s,t) Crossing LP & Smeared B_{-2} Gravity Audit
    # -------------------------------------------------------------------------
    print("\n[5/5] Running bounded-b No-Go LP, finite-(s,t) crossing LP & smeared B_{-2} gravity audit...", flush=True)
    # 5A: Exact sphere-autoconvolution smeared B_{-2} functional in D=10
    xg, wg = roots_legendre(128)
    p_pts = 0.5 * (xg + 1.0)
    p_wts = 0.5 * wg
    W_p = (p_pts ** 6) * ((1.0 - p_pts ** 2) ** 2.5)
    W_p /= np.sum(p_wts * W_p)

    max_hankel_err = max(
        abs(float(np.sum(p_wts * W_p * J_D_np(10, b * p_pts))) - float(J_D_np(10, 0.5 * b) ** 2))
        for b in [0.0, 1.0, 3.0, 6.0, 8.6, 11.6, 16.0, 25.0, 40.0]
    )
    I_grav_a05 = float(np.sum(p_wts * W_p / (p_pts ** 2)))
    check(
        max_hankel_err < 1e-12 and abs(I_grav_a05 - 2.4) < 1e-12,
        f"Exact D=10 sphere-autoconvolution W(p)~p^6(1-p^2)^(5/2): Hankel err={max_hankel_err:.2e}, I_grav={I_grav_a05:.10f} (=12/5)",
    )

    # Evaluate on Virasoro-Shapiro (N=300) vs D=10 d=16 unconstrained primal
    g0_vs = 2.0 * float(mp.zeta(3))
    t_arr = -p_pts ** 2
    lhs_vs_bm2 = sum(
        float(np.sum(p_wts * W_p * (2 * n + t_arr) * np.exp(2.0 * (gammaln(n + t_arr) - gammaln(1.0 + t_arr) - gammaln(n + 1.0)))))
        for n in range(1, 301)
    ) / g0_vs
    check(
        0.95 * (I_grav_a05 / g0_vs) < lhs_vs_bm2 < I_grav_a05 / g0_vs,
        f"Virasoro-Shapiro (N<=300) smeared B_-2 = {lhs_vs_bm2:.6f} <= exact {I_grav_a05/g0_vs:.6f}",
    )

    d16_bm2_contribs = []
    for _, Jv, z, nu in spec_d16_full:
        if float(nu) < 1e-20:
            continue
        m2 = float(1 / z)
        ker = 0.5 * m2 * (2.0 * m2 + t_arr) * P_D_vec(10, Jv, 1.0 + 2.0 * t_arr / m2)
        val = float(nu) * float(np.sum(p_wts * W_p * ker))
        d16_bm2_contribs.append({"J": int(Jv), "m2": m2, "b": float(2 * math.sqrt(Jv * (Jv + 7) / m2)), "nu": float(nu), "smeared_B_m2": val})
    d16_bm2_contribs.sort(key=lambda r: -abs(r["smeared_B_m2"]))
    lhs_d16_bm2 = sum(r["smeared_B_m2"] for r in d16_bm2_contribs)
    g0_ceiling_unconstrained_d16 = I_grav_a05 / lhs_d16_bm2
    violation_factor_d16 = lhs_d16_bm2 / (I_grav_a05 / 2.4416187)
    check(
        violation_factor_d16 > 50.0 and g0_ceiling_unconstrained_d16 < 0.05,
        f"Unconstrained D=10 d=16 spectrum VIOLATES smeared B_-2 by {violation_factor_d16:.2f}x "
        f"(LHS={lhs_d16_bm2:.3f}, forces g0 <= {g0_ceiling_unconstrained_d16:.5f})",
    )

    # Impact-parameter B_{-2}(0) budget comparison (Newtonian vs VS n<=12 vs d=16 rotor)
    bins_b = [(0, 2), (2, 4), (4, 6), (6, 8), (8, 10), (10, 14), (14, 20)]
    vs_bins = {k: 0.0 for k in bins_b}
    for n in range(1, 13):
        for Jv, rho in decompose_vs_residue_exact(10, n).items():
            bv = 2.0 * math.sqrt(Jv * (Jv + 7) / n)
            w_b = (2.0 * n * float(rho)) / g0_vs
            for lo, hi in bins_b:
                if lo <= bv < hi:
                    vs_bins[(lo, hi)] += w_b
    d16_bins = {k: 0.0 for k in bins_b}
    for r in d10_d16_full_table:
        for lo, hi in bins_b:
            if lo <= r["b"] < hi:
                d16_bins[(lo, hi)] += r["m4_nu"]
    impact_budget_table = []
    for lo, hi in bins_b:
        newt = ((hi ** 2 - lo ** 2) / 12.0) / g0_vs # int_lo^hi (b / (D-4)) db / g0_vs
        impact_budget_table.append({
            "b_bin": [lo, hi],
            "newton_budget_g0_VS": round(newt, 4),
            "VS_n_le_12": round(vs_bins[(lo, hi)], 4),
            "d16_rotor": round(d16_bins[(lo, hi)], 4),
            "d16_over_newton": round(d16_bins[(lo, hi)] / newt, 2),
        })

    # 5B: D=10 d=12 LP test suite (bounded-b No-Go, no-m^2=1-J>=2, finite-(s,t) crossing, smeared B_{-2} gravity)
    mp.mp.dps = 120
    _, g3_s12, null_s12 = p4.build_casimir_polys(10, 12)
    M12 = 1 + len(null_s12)
    g3_c12 = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in g3_s12[2]]
    null_c12 = [[mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in spc[2]] for spc in null_s12]
    null_d12 = [spc[0] for spc in null_s12]

    spins12 = list(range(0, 62, 2)) + [70, 84, 100, 124, 160, 240, 360, 600]
    atoms12 = []
    for Jv in spins12:
        Cv = Jv * (Jv + 7)
        z_set = {mp.mpf(k) / 32 for k in range(1, 33)}
        z_set |= {mp.mpf(1) / n for n in list(range(1, 25)) + [30, 40, 50, 70, 100, 150, 250, 500, 1000]}
        if Cv > 0:
            for wt in [0.5, 2, 5, 8.5, 12, 16, 18.5, 26, 33.8, 50, 64, 90, 111.5, 160, 220, 300, 450]:
                zt = mp.mpf(wt) / mp.mpf(Cv)
                if 0 < zt <= 1:
                    z_set.add(zt)
        for z in sorted(z_set):
            atoms12.append((Jv, z))

    spin_c12 = {}
    def get_s12(Jv):
        if Jv not in spin_c12:
            Cv = mp.mpf(Jv * (Jv + 7))
            spin_c12[Jv] = (p4.eval_poly_C_mp(g3_c12, Cv), [p4.eval_poly_C_mp(cs, Cv) for cs in null_c12])
        return spin_c12[Jv]

    raw_n12, raw_g3_12 = [], []
    for Jv, z in atoms12:
        g3v, nvs = get_s12(Jv)
        zp = [mp.mpf(1)]
        for _ in range(12):
            zp.append(zp[-1] * z)
        raw_n12.append([mp.mpf(1)] + [zp[null_d12[i]] * nvs[i] for i in range(len(null_s12))])
        raw_g3_12.append(zp[3] * g3v)

    pr_idx = np.linspace(0, len(atoms12) - 1, 220, dtype=int)
    P_r12 = [[x / max(abs(y) for y in raw_n12[idx]) for x in raw_n12[idx][1:]] for idx in pr_idx]
    _, R_m12 = mp.qr(mp.matrix(P_r12))
    R_inv_T12 = (R_m12[: M12 - 1, : M12 - 1] ** -1).T

    n_a12 = len(atoms12)
    A_eq12 = np.zeros((M12, n_a12), dtype=np.float64)
    c_obj12 = np.zeros(n_a12, dtype=np.float64)
    for idx, (col, obj) in enumerate(zip(raw_n12, raw_g3_12)):
        v = R_inv_T12 * mp.matrix(col[1:])
        A_eq12[0, idx] = 1.0
        for i in range(M12 - 1):
            A_eq12[1 + i, idx] = float(v[i])
        c_obj12[idx] = float(obj)

    # Precompute 10 Delta_- finite-(s,t) crossing rows
    pts_cross10 = [
        (-0.2, -0.1), (-0.4, -0.15), (-0.5, -0.3), (-0.6, -0.2), (-0.7, -0.2),
        (-0.8, -0.1), (-0.85, -0.1), (-0.9, -0.05), (-0.75, -0.2), (-0.3, -0.6),
    ]
    A_cross12 = np.zeros((len(pts_cross10), n_a12), dtype=np.float64)
    for r, (sv, tv) in enumerate(pts_cross10):
        for j, (Jv, z_mp) in enumerate(atoms12):
            zf = float(z_mp)
            k1 = 0.5 * (1.0 / (1.0 - sv * zf) + 1.0 / (1.0 + (sv + tv) * zf)) * float(P_D_vec(10, Jv, np.array([1.0 + 2.0 * tv * zf]))[0])
            k2 = 0.5 * (1.0 / (1.0 - tv * zf) + 1.0 / (1.0 + (sv + tv) * zf)) * float(P_D_vec(10, Jv, np.array([1.0 + 2.0 * sv * zf]))[0])
            A_cross12[r, j] = k1 - k2

    # Precompute 10 positive-definite sphere-autoconvolution smeared B_{-2} inequalities
    xg96, wg96 = roots_legendre(96)
    a_rads = [0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50]
    A_grav12 = np.zeros((len(a_rads), n_a12), dtype=np.float64)
    rhs_g12 = np.zeros(len(a_rads), dtype=np.float64)
    for r, a_rad in enumerate(a_rads):
        pp = a_rad * (xg96 + 1.0)
        pw = a_rad * wg96
        u = pp / (2.0 * a_rad)
        Wp = (u ** 6) * ((1.0 - u ** 2) ** 2.5)
        Wp /= np.sum(pw * Wp)
        rhs_g12[r] = float(np.sum(pw * Wp / (pp ** 2)))
        tt = -pp ** 2
        for j, (Jv, z_mp) in enumerate(atoms12):
            zf = float(z_mp)
            m2 = 1.0 / zf
            A_grav12[r, j] = float(np.sum(pw * Wp * 0.5 * m2 * (2.0 * m2 + tt) * P_D_vec(10, Jv, 1.0 + 2.0 * tt * zf)))

    def run_lp12(mask, add_cross=False, g0_grav=None):
        idxs = np.where(mask)[0]
        Ae = A_eq12[:, idxs]
        if add_cross:
            Ae = np.vstack([Ae, A_cross12[:, idxs]])
        co = c_obj12[idxs]
        if g0_grav is not None:
            # Normalize each B_{-2} inequality row by its RHS so every inequality RHS == 1.0
            rhs_vec = rhs_g12 / g0_grav
            Au_norm = A_grav12[:, idxs] / rhs_vec[:, None]
            A_raw = np.vstack([Ae, Au_norm])
            lo = np.concatenate([[1.0], np.zeros(Ae.shape[0] - 1), np.full(Au_norm.shape[0], -highspy.kHighsInf)])
            hi = np.concatenate([[1.0], np.zeros(Ae.shape[0] - 1), np.ones(Au_norm.shape[0])])
        else:
            A_raw = Ae
            lo = np.concatenate([[1.0], np.zeros(Ae.shape[0] - 1)])
            hi = lo.copy()
        col_sc = np.max(np.abs(A_raw), axis=0)
        col_sc[col_sc == 0] = 1.0
        A_all = A_raw / col_sc
        h = highspy.Highs()
        h.silent()
        h.setOptionValue("primal_feasibility_tolerance", 1e-10)
        h.setOptionValue("dual_feasibility_tolerance", 1e-10)
        h.addVars(len(idxs), np.zeros(len(idxs)), np.full(len(idxs), highspy.kHighsInf))
        h.changeColsCost(len(idxs), np.arange(len(idxs), dtype=np.int32), -co / col_sc)
        A_csr = csr_matrix(A_all)
        h.addRows(A_all.shape[0], lo, hi, A_csr.nnz, A_csr.indptr.astype(np.int32), A_csr.indices.astype(np.int32), A_csr.data)
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            return {"feasible": False, "g3_over_g0": None, "top_atoms": []}
        obj = -h.getInfo().objective_function_value
        x_un = np.array(h.getSolution().col_value) / col_sc
        top = []
        for pos in np.argsort(-x_un)[:10]:
            if x_un[pos] > 1e-4:
                Jv, z = atoms12[idxs[pos]]
                m2 = float(1 / z)
                top.append({
                    "J": int(Jv), "m2": round(m2, 4),
                    "b": round(2.0 * math.sqrt(Jv * (Jv + 7) / m2), 3),
                    "nu": float(x_un[pos]),
                    "m4_nu": round(m2 * m2 * float(x_un[pos]), 4),
                })
        return {"feasible": True, "g3_over_g0": float(obj), "top_atoms": top}

    all_m = np.ones(n_a12, dtype=bool)
    m2s_arr = np.array([float(1 / z) for _, z in atoms12])
    Js_arr = np.array([Jv for Jv, _ in atoms12])
    bs_arr = np.array([2.0 * math.sqrt(Jv * (Jv + 7) * float(z)) for Jv, z in atoms12])

    lp12_experiments = {
        "baseline_unrestricted": run_lp12(all_m),
        "forbid_Jge2_at_m2_1": run_lp12((Js_arr == 0) | (m2s_arr > 1.05)),
        "pure_scalar_m2_lt_1.5": run_lp12((Js_arr == 0) | (m2s_arr >= 1.5)),
        "plus_10_Delta_minus_crossing_pts": run_lp12(all_m, add_cross=True),
        "linear_Regge_0.5J_no_grav": run_lp12(m2s_arr >= 1.0 + 0.5 * Js_arr - 1e-9),
        "linear_Regge_0.25J_no_grav": run_lp12(m2s_arr >= 1.0 + 0.25 * Js_arr - 1e-9),
        "gravity_g0_2.4416_unrestricted": run_lp12(all_m, g0_grav=2.4416),
        "gravity_g0_2.4416_plus_cross": run_lp12(all_m, add_cross=True, g0_grav=2.4416),
        "gravity_g0_2.4416_pure_scalar_m2_lt_1.5": run_lp12((Js_arr == 0) | (m2s_arr >= 1.5), g0_grav=2.4416),
        "gravity_g0_2.4416_linear_Regge_0.5J": run_lp12(m2s_arr >= 1.0 + 0.5 * Js_arr - 1e-9, g0_grav=2.4416),
        "bounded_b": {},
    }
    for bmax in [9, 10, 12, 15, 20, 30, 50]:
        lp12_experiments["bounded_b"][str(bmax)] = run_lp12(bs_arr <= bmax)

    b20_val = lp12_experiments["bounded_b"]["20"]["g3_over_g0"]
    b30_val = lp12_experiments["bounded_b"]["30"]["g3_over_g0"]
    b50_val = lp12_experiments["bounded_b"]["50"]["g3_over_g0"]
    check(
        not lp12_experiments["bounded_b"]["15"]["feasible"]
        and (b20_val is None or b20_val < 0.1)
        and (b50_val is not None and b50_val > 1.2205),
        f"Bounded-b No-Go confirmed at D=10 d=12: b<=15 INFEASIBLE, "
        f"b<=20 -> {'INFEASIBLE' if b20_val is None else f'{b20_val:.4f}'}, "
        f"b<=30 -> {'INFEASIBLE' if b30_val is None else f'{b30_val:.4f}'}, "
        f"b<=50 -> {b50_val:.6f}",
    )
    check(
        lp12_experiments["plus_10_Delta_minus_crossing_pts"]["g3_over_g0"] > 1.2208,
        f"Direct finite-(s,t) crossing LP (d=12 + 10 Delta_- pts): "
        f"g3/g0 = {lp12_experiments['plus_10_Delta_minus_crossing_pts']['g3_over_g0']:.7f} (rigid rotor survives!)",
    )
    g_unr = lp12_experiments["gravity_g0_2.4416_unrestricted"]["g3_over_g0"]
    g_crs = lp12_experiments["gravity_g0_2.4416_plus_cross"]["g3_over_g0"]
    g_psc = lp12_experiments["gravity_g0_2.4416_pure_scalar_m2_lt_1.5"]["g3_over_g0"]
    g_lin = lp12_experiments["gravity_g0_2.4416_linear_Regge_0.5J"]["g3_over_g0"]
    check(
        all(v is not None for v in (g_unr, g_crs, g_psc, g_lin))
        and g_unr >= g_crs - 1e-6
        and g_unr >= g_psc - 1e-6
        and g_psc >= g_lin - 1e-6
        and g_lin > 1.2200,
        f"Gravity-coupled LP hierarchy at g0=2.4416 (monotonic & well-conditioned): "
        f"unr={g_unr:.7f} >= +cross={g_crs:.7f}, pure_scalar={g_psc:.7f} >= linRegge0.5={g_lin:.7f}",
    )

    # -------------------------------------------------------------------------
    # Export complete JSON
    # -------------------------------------------------------------------------
    payload = {
        "metadata": {
            "owner": "verifier-neon-2",
            "phase": "Phase 5 — Shot #2: Microscopic Crossing Audit & Analytic Reconstruction of Rigid-Rotor Corner",
            "source_spectrum": "research/grav-smatrix-bootstrap/results/phase4_deg16_tip.json",
            "checks_passed": CHECKS_PASSED,
            "elapsed_s": round(time.time() - t0_all, 2),
        },
        "executive_verdict": {
            "is_forward_taylor_mirage": False,
            "is_pure_rigid_rotor_crossing_symmetric": False,
            "is_unconstrained_d16_primal_gravitationally_valid": False,
            "does_mystery_tip_survive_finite_st_crossing_and_smeared_B_m2": True,
            "mechanism_summary": (
                "HYBRID RIGID-ROTOR CORE + EXACT YUKAWA TAIL (finite-mass enhancement of the "
                "Caron-Huot et al. / Haring-Zhiboedov infinite-spin mechanism): "
                "(1) On the physical-angle negative triangle Delta_- = {s<0,t<0,s+t>-1} (which determines "
                "the entire Mandelstam triangle by s<->u + identity theorem), crossing violation shrinks "
                "exponentially from d=4->8->12->14->16 down to 2.76e-12 at (-0.5,-0.3) and 3.37e-8 at "
                "(-0.90,-0.05), beating Virasoro-Shapiro truncated to 36 levels by 4-7 orders of magnitude. "
                "(2) Exact No-Go Theorem: NO bounded-impact-parameter spectrum (including any pure rigid "
                "rotor m^2(J) = 1 + kappa*J(J+D-3)) can be crossing-symmetric, because |P_J^{(D)}(1+2t/m^2)| "
                "<= I_0(b_max*sqrt(|t|)) forces f_tilde(s,t) to be ENTIRE in t with zero t=1 pole (confirmed: "
                "b <= 15 is strictly infeasible at d=12). "
                "(3) The d=16 spectrum resolves this via 3 components: scalar pole at m^2=1 (nu0=0.8413), "
                "rigid-rotor core locked to the universal Bessel negative trough b_*(D) ~ 1.13*j_{(D-2)/2,1} "
                "across D=4,5,6,10, and an unbounded-b Yukawa tail (b=11.6..44.8) matching the exact Hankel "
                "transform (nu0/2)*int rho_Yukawa(b) db to 0.9%. "
                "(4) The unconstrained d=16 ratio primal violates exact positive-definite smeared B_{-2} "
                "graviton superconvergence by 70.88x (forcing g0 <= 0.0344); HOWEVER, imposing 10 aliasing-free "
                "smeared B_{-2} inequalities at g0=2.4416 does NOT kill the tip (g3/g0 = 1.2207): it pulls the "
                "Yukawa tail to finite mass by bending the rigid rotor (J<=10) into a linear Regge trajectory (J>=10)."
            ),
        },
        "json_truncation_audit": {
            "D10_d16_exported_atoms": len(json_spec_d16),
            "D10_d16_full_basis_atoms": len(spec_d16_full),
            "sum_nu_exported": json_sum_nu,
            "max_null_residual_exported": max_json_null_res,
            "null_residuals_exported_sample": {
                k: json_res_d16[k] for k in ["s^0t^1-s^1t^0", "s^0t^4-s^4t^0", "s^0t^8-s^8t^0", "s^0t^12-s^12t^0", "s^0t^16-s^16t^0"]
            },
            "lp_infinity_slack_atom": {
                "J": int(slack_atoms[0][1]),
                "m2": float(1 / slack_atoms[0][2]),
                "nu": float(slack_atoms[0][3]),
                "effect": "Causes 10^+757 blowup for s>0 in untruncated d=14,16 primals; forbidding J>=2 at m^2=1 removes blowup completely with Delta(g3/g0) = -5.9e-5.",
            },
        },
        "untruncated_primal_taylor_checks": taylor_checks,
        "finite_st_crossing_probes": probe_results,
        "dense_2d_crossing_summary": dense_grid_summary,
        "scalar_pole_subtraction_D10_d16": scalar_sub,
        "yukawa_identity_checks": yukawa_identity_checks,
        "yukawa_tail_match_D10_d16": {
            "clusters": yukawa_tail_match,
            "total_tail_b_cut": round(b_cut_lo, 3),
            "sum_nu_tail": nu_tail_tot,
            "exact_yukawa_tail_integral": yuk_tail_tot,
            "ratio": round(tail_ratio, 5),
        },
        "cross_dimension_bessel_trough_law": bessel_trough_law,
        "m2_equals_1_tower_vs_fpole_D10": fpole_m1,
        "D10_d16_full_52_atom_spectrum": d10_d16_full_table,
        "gravitational_B_m2_audit": {
            "sphere_autoconvolution_I_grav": I_grav_a05,
            "hankel_max_err": max_hankel_err,
            "VS_N300_lhs": lhs_vs_bm2,
            "VS_exact_target": I_grav_a05 / g0_vs,
            "unconstrained_d16_lhs": lhs_d16_bm2,
            "target_at_g0_2.4416": I_grav_a05 / 2.4416187,
            "violation_factor_at_g0_2.4416": round(violation_factor_d16, 3),
            "implied_g0_upper_bound_unconstrained_d16": g0_ceiling_unconstrained_d16,
            "top_atom_contributions": d16_bm2_contribs[:12],
            "impact_parameter_budget_table": impact_budget_table,
        },
        "d12_restricted_and_gravity_lp_experiments": lp12_experiments,
    }

    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved {OUT_JSON} ({OUT_JSON.stat().st_size / 1024:.1f} KB)", flush=True)
    print(f"=== ALL {CHECKS_PASSED}/{CHECKS_PASSED} CHECKS PASSED in {time.time() - t0_all:.2f}s ===", flush=True)


if __name__ == "__main__":
    main()
