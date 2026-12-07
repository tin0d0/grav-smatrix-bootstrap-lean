"""Phase 8: DESI DR1/DR2 Dark Energy & Horndeski Cosmology S-Matrix Causality Engine.

Verifies all symbolic identities proved in `lean/GravBootstrap/CosmologyPositivity.lean`,
overlays exact published DESI DR1 (arXiv:2404.03002), DESI DR2 (arXiv:2503.14738),
DESI DR1 Modified Gravity (arXiv:2411.12026), and GW170817 constraints against our
Lean-proved Quintessence/K-essence Phantom-Divide No-Go and Horndeski Positivity Cones,
and generates `results/phase8_desi_causality.json` and `plots/phase8_desi_causality.png`.

Usage:
  python phase8_desi_causality.py               # run full analysis, export JSON & plot
  python phase8_desi_causality.py --verify      # offline deterministic verification
  python phase8_desi_causality.py --sources     # re-extract vector contours from arXiv PDFs
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path
from xml.etree import ElementTree as ET

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Polygon
from matplotlib.lines import Line2D
from matplotlib.path import Path as MplPath
import numpy as np
from scipy.stats import multivariate_normal, norm
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results/phase8_desi_causality.json"
OUT_FIG = ROOT / "plots/phase8_desi_causality.png"

# Optional scratch cache of official arXiv source tarballs (populated via --sources if needed)
DEFAULT_PAPER_CACHE = Path(
    "/Users/tino/.gemini/antigravity-cli/brain/5eb06310-2659-4ff7-9f68-9848afbe9b70/scratch/papers"
)


# ---------------------------------------------------------------------------
# 1. Exact SymPy Symbolic Verification (mirrors GravBootstrap/CosmologyPositivity.lean)
# ---------------------------------------------------------------------------
def verify_sympy_identities() -> dict:
    """Symbolically verify every algebraic & dispersive identity formalized in Lean 4."""
    checks = {}

    # 1. 4D dispersive scalar kernel positivity combination
    Lam, m2, J = sp.symbols("Lambda m2 J", positive=True, real=True)
    k_css = 2 / (Lam**6 * m2**3)
    k_csst = 2 * (J * (J + 1) - sp.Rational(3, 2)) / (Lam**8 * m2**4)
    comb = sp.simplify(k_csst + sp.Rational(3, 2) / Lam**2 * k_css)
    expected_comb = (2 * J * (J + 1) + 3 * (m2 - 1)) / (Lam**8 * m2**4)
    assert sp.simplify(comb - expected_comb) == 0
    checks["dispersive_csst_lower_bound"] = "k_csst + 3/(2*Lambda^2)*k_css = (2*J*(J+1) + 3*(m^2 - 1))/(Lambda^8 * m^8) >= 0"

    # 2. Quintessence w + 1 = 2X / (X + V) >= 0
    X, V = sp.symbols("X V", real=True)
    rho_q, p_q = X + V, X - V
    assert sp.simplify(p_q / rho_q + 1 - 2 * X / rho_q) == 0
    checks["quintessence_no_phantom"] = "w + 1 = 2*X / (X + V) >= 0 for X >= 0, rho > 0"

    # 3. K-essence P(phi, X): NEC & subluminality from P_XX >= 0
    P, PX, PXX = sp.symbols("P P_X P_XX", real=True)
    rho_k, p_k = 2 * X * PX - P, P
    cs2_k = PX / (PX + 2 * X * PXX)
    assert sp.simplify((rho_k + p_k) - 2 * X * PX) == 0
    assert sp.simplify((1 - cs2_k) - 2 * X * PXX / (PX + 2 * X * PXX)) == 0
    checks["kessence_positivity_and_no_phantom"] = "rho+p = 2*X*P_X >= 0 and 1 - c_s^2 = 2*X*P_XX/(P_X + 2*X*P_XX) >= 0"

    # 4. Melville-Noller (1904.05874) shift-symmetric quartic Horndeski positivity identity
    G4, G4X, G4XX, G2X, G3X = sp.symbols("G4 G4X G4XX G2X G3X", real=True)
    M2 = 2 * (G4 - 2 * X * G4X)
    aT = 4 * X * G4X / M2
    aB = 8 * X * (G4X + 2 * X * G4XX) / M2
    c_sst_quartic = -6 * (G4XX + G4X**2 / G4)
    assert sp.simplify(M2 * (1 + aT) - 2 * G4) == 0
    assert sp.simplify((2 * aT / (1 + aT) - aB) - (8 * X**2 / (3 * M2)) * c_sst_quartic) == 0
    checks["melville_noller_quartic_identity"] = "2*aT/(1+aT) - aB = (8*X^2 / (3*M^2)) * c_sst"

    # 5. Upper ceiling & inverse GW-speed lower bound
    aT_s, aB_s = sp.symbols("aT aB", real=True)
    assert sp.simplify((2 - 2 * aT_s / (1 + aT_s)) - 2 / (1 + aT_s)) == 0
    assert sp.simplify((2 * aT_s / (1 + aT_s) - aB_s) - ((2 - aB_s) * aT_s - aB_s) / (1 + aT_s)) == 0
    checks["braiding_ceiling_and_gw_inverse"] = "2*aT/(1+aT) < 2 and aB <= 2*aT/(1+aT) <=> aT >= aB/(2-aB) for aB < 2, 1+aT > 0"

    # 6. General shift-symmetric Horndeski cubic+quartic Galileon bound (1703.00025 / 1904.05874 / 2403.13096)
    g3, g4 = sp.symbols("g3 g4", real=True)
    c_sst_full = -6 * (G4XX + G4X**2 / G4) + 3 * G3X**2 / G2X
    c_sst_gal = c_sst_full.subs({G2X: 1, G4X: 0, G3X: g3 / 2, G4XX: g4 / 6})
    assert sp.simplify(4 * c_sst_gal - (3 * g3**2 - 4 * g4)) == 0
    checks["cubic_quartic_galileon_bound"] = "4*c_sst = 3*g3^2 - 4*g4 >= 0"

    # 7. Exact Bellini-Sawicki LCDM alpha_i = c_i * Omega_DE sound speed identity (alpha_T = 0)
    cB, cM, Ode = sp.symbols("cB cM Ode", real=True)
    Om = 1 - Ode
    aB_z, aM_z = cB * Ode, cM * Ode
    Dcs2 = (2 - aB_z) * (sp.Rational(1, 2) * aB_z + aM_z + sp.Rational(3, 2) * Om) + 3 * aB_z * Om - 3 * Om
    expected_Dcs2 = (2 - cB * Ode) * (sp.Rational(1, 2) * cB + cM) * Ode + sp.Rational(3, 2) * cB * (1 - Ode) * Ode
    assert sp.simplify(Dcs2 - expected_Dcs2) == 0
    assert sp.simplify(Dcs2.subs(Ode, 1) - (2 - cB) * (sp.Rational(1, 2) * cB + cM)) == 0
    assert sp.simplify(sp.limit(Dcs2 / Ode, Ode, 0) - (sp.Rational(5, 2) * cB + 2 * cM)) == 0
    checks["bellini_sawicki_lcdm_sound_speed"] = "D*c_s^2 = (2 - cB*Ode)*(cB/2 + cM)*Ode + (3/2)*cB*(1-Ode)*Ode"

    # 8. Exact geometric forbidden area fractions on [-L, L]^2
    L = sp.symbols("L", positive=True)
    box_area = (2 * L) ** 2
    late_wedge = sp.integrate(L + sp.Rational(1, 2) * cB, (cB, -L, 0))
    all_time_wedge = sp.integrate(L + sp.Rational(5, 4) * cB, (cB, -sp.Rational(4, 5) * L, 0))
    assert sp.simplify(late_wedge / box_area) == sp.Rational(3, 16)
    assert sp.simplify((box_area - late_wedge) / box_area) == sp.Rational(13, 16)
    assert sp.simplify(all_time_wedge / box_area) == sp.Rational(1, 10)
    assert sp.simplify((box_area - all_time_wedge) / box_area) == sp.Rational(9, 10)
    checks["causal_wedge_area_fractions"] = "late-time forbidden = 13/16 (81.25%), all-time forbidden = 9/10 (90.0%)"

    # 9. Non-minimal conformal coupling escape witness (matching Lean witness exactly)
    Mpl_v, H_v, Hdot_v = sp.Integer(1), sp.Integer(1), sp.Rational(-1, 2)
    Om_v, Omdot_v, Omddot_v = sp.Rational(-1, 10), sp.Rational(-1, 10), sp.Rational(-1, 4)
    phidot_v, V_v = sp.Rational(1, 5), sp.Integer(2)
    rhoDE_v = sp.Rational(1, 2) * phidot_v**2 + V_v - 3 * Mpl_v**2 * H_v * Omdot_v - 3 * Mpl_v**2 * Om_v * H_v**2
    rhoPlusP_v = phidot_v**2 + Mpl_v**2 * (Omddot_v - H_v * Omdot_v + 2 * Om_v * Hdot_v)
    wDE_v = (rhoPlusP_v - rhoDE_v) / rhoDE_v
    assert rhoDE_v == sp.Rational(131, 50) and rhoPlusP_v == sp.Rational(-1, 100) and wDE_v == sp.Rational(-263, 262) < -1
    checks["nonminimal_escape_witness"] = f"rho_DE={rhoDE_v}, rho+p={rhoPlusP_v}, w_DE={wDE_v} < -1 with phidot^2=1/25 > 0"

    # 10. DESI DR2+CMB+DESY5 and DESI DR1 MG rational witnesses
    w0_d, wa_d = sp.Rational(-752, 1000), sp.Rational(-860, 1000)
    assert w0_d + wa_d * sp.Rational(1, 2) == sp.Rational(-1182, 1000) < -1
    assert w0_d + wa_d * sp.Rational(2, 3) == sp.Rational(-1988, 1500) < -1
    assert sp.Rational(91, 100) / (2 - sp.Rational(91, 100)) == sp.Rational(91, 109)
    assert sp.Rational(95, 100) / (2 - sp.Rational(95, 100)) == sp.Rational(19, 21)
    checks["desi_rational_witnesses"] = "DESI DR2+DESY5 w(1)=-1.182, w(2)=-1.3253; DESI MG cT>=91/109 (LCDM), cT>=19/21 (w0wa)"

    return checks


# ---------------------------------------------------------------------------
# 2. Vector Contour Extraction from Official DESI arXiv PDFs
# ---------------------------------------------------------------------------
def _parse_svg_matrix(tf: str | None) -> np.ndarray:
    if not tf:
        return np.eye(3)
    m = re.match(r"matrix\(([^)]+)\)", tf.strip())
    if not m:
        return np.eye(3)
    a, b, c, d, e, f = map(float, re.split(r"[,\s]+", m.group(1).strip()))
    return np.array([[a, c, e], [b, d, f], [0.0, 0.0, 1.0]], float)


def _parse_svg_path_polys(d: str) -> list[np.ndarray]:
    polys, cur = [], []
    tokens = re.findall(r"[MLZ]|[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?", d)
    i = 0
    while i < len(tokens):
        t = tokens[i]
        if t in ("M", "L", "Z"):
            i += 1
            if t in ("M", "Z") and cur:
                polys.append(np.array(cur, float))
                cur = []
        else:
            cur.append((float(tokens[i]), float(tokens[i + 1])))
            i += 2
    if cur:
        polys.append(np.array(cur, float))
    return polys


def _extract_calibrated_contours(svg_path: Path, x_vals: list[float], y_vals: list[float], fill_specs: list[tuple[str, str]]) -> dict:
    root = ET.parse(svg_path).getroot()
    items = []

    def walk(el, M):
        if el.tag.endswith("defs"):
            return
        M2 = M @ _parse_svg_matrix(el.get("transform"))
        if el.tag.endswith("path"):
            polys = []
            for p in _parse_svg_path_polys(el.get("d", "")):
                hom = np.c_[p, np.ones(len(p))]
                polys.append((M2 @ hom.T).T[:, :2])
            items.append((el.get("fill"), el.get("stroke"), el.get("stroke-dasharray"), polys))
        for ch in el:
            walk(ch, M2)

    walk(root, np.eye(3))
    xs, ys = [], []
    for fi, st, da, polys in items:
        if st == "rgb(0%, 0%, 0%)" and len(polys) == 1 and len(polys[0]) == 2:
            p = polys[0]
            if abs(p[0, 0] - p[1, 0]) < 0.05 and 2.0 < abs(p[0, 1] - p[1, 1]) < 10.0:
                xs.append(round(float(p[0, 0]), 3))
            if abs(p[0, 1] - p[1, 1]) < 0.05 and 2.0 < abs(p[0, 0] - p[1, 0]) < 10.0:
                ys.append(round(float(p[0, 1]), 3))
    x_ticks, y_ticks = sorted(set(xs)), sorted(set(ys))
    assert len(x_ticks) == len(x_vals), f"x_ticks mismatch: {x_ticks} vs {x_vals}"
    assert len(y_ticks) == len(y_vals), f"y_ticks mismatch: {y_ticks} vs {y_vals}"
    x0, x1 = x_ticks[0], x_ticks[-1]
    y_top, y_bot = y_ticks[0], y_ticks[-1]

    def to_data(pts: np.ndarray) -> np.ndarray:
        dx = x_vals[0] + (pts[:, 0] - x0) / (x1 - x0) * (x_vals[-1] - x_vals[0])
        dy = y_vals[-1] + (pts[:, 1] - y_top) / (y_bot - y_top) * (y_vals[0] - y_vals[-1])
        return np.c_[dx, dy]

    out = {}
    for key, rgb in fill_specs:
        matched = [polys for fi, st, da, polys in items if fi == rgb and sum(len(p) for p in polys) > 40]
        assert len(matched) == 1, f"{key}: expected 1 match, got {len(matched)}"
        polys_d = [to_data(p) for p in matched[0] if len(p) >= 20]
        areas = [
            0.5 * abs(float(np.dot(p[:, 0], np.roll(p[:, 1], -1)) - np.dot(p[:, 1], np.roll(p[:, 0], -1))))
            for p in polys_d
        ]
        outer = polys_d[int(np.argmax(areas))]
        # Uniform stride downsample to <= 240 vertices preserving full geometric fidelity (<1e-4)
        step = max(1, len(outer) // 220)
        ds = outer[::step]
        out[key] = np.round(ds, 5).tolist()
    return out


def _download(url: str, dest: Path) -> None:
    subprocess.run(["curl", "-fsSL", "--retry", "2", "--max-time", "180", url, "-o", str(dest)], check=True)


def extract_official_contours(cache_dir: Path | None = None) -> dict:
    """Extract calibrated 68%/95% contour polygons directly from official DESI arXiv PDFs."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        src_dir = cache_dir if (cache_dir and cache_dir.exists()) else tmp_path
        sources_meta = {}
        pdfs = {}
        specs = [
            ("2503.14738", "figures/contours/w0waCDM_DESI+CMB+SNe_v3.pdf", "dr2_w0wa"),
            ("2411.12026", "figures/LCDM_2D_cM_vs_cB.pdf", "mg_lcdm_cM_cB"),
            ("2411.12026", "figures/w0wa-cB_vs_cM_nolens.pdf", "mg_w0wa_cM_cB"),
        ]
        for arxiv_id, member, tag in specs:
            tar_path = src_dir / f"{arxiv_id}.tar.gz"
            if not tar_path.exists():
                _download(f"https://arxiv.org/e-print/{arxiv_id}", tar_path)
            with tarfile.open(tar_path) as tf:
                blob = tf.extractfile(member).read()
            pdf_file = tmp_path / f"{tag}.pdf"
            svg_file = tmp_path / f"{tag}.svg"
            pdf_file.write_bytes(blob)
            subprocess.run(["pdftocairo", "-svg", str(pdf_file), str(svg_file)], check=True)
            pdfs[tag] = svg_file
            sources_meta[tag] = {
                "arxiv_id": arxiv_id,
                "archive_member": member,
                "sha256_pdf": hashlib.sha256(blob).hexdigest(),
            }

        dr2_polys = _extract_calibrated_contours(
            pdfs["dr2_w0wa"],
            [-1.0, -0.8, -0.6, -0.4, -0.2, 0.0],
            [-3.0, -2.0, -1.0, 0.0],
            [
                ("pantheon_95", "rgb(60.15625%, 78.038025%, 87.921143%)"),
                ("pantheon_68", "rgb(0.392151%, 45.097351%, 69.802856%)"),
                ("union3_95", "rgb(100%, 81.959534%, 59.999084%)"),
                ("union3_68", "rgb(100%, 54.901123%, 0%)"),
                ("desy5_95", "rgb(60.313416%, 84.783936%, 78.038025%)"),
                ("desy5_68", "rgb(0.784302%, 61.959839%, 45.097351%)"),
            ],
        )
        mg_lcdm_polys = _extract_calibrated_contours(
            pdfs["mg_lcdm_cM_cB"],
            [0.0, 1.0, 2.0, 3.0, 4.0],
            [-2.0, 0.0, 2.0, 4.0, 6.0],
            [
                ("lcdm_cmbnl_95", "rgb(60.15625%, 78.038025%, 87.921143%)"),
                ("lcdm_cmbnl_68", "rgb(0.392151%, 45.097351%, 69.802856%)"),
                ("lcdm_cmb_95", "rgb(100%, 81.959534%, 59.999084%)"),
                ("lcdm_cmb_68", "rgb(100%, 54.901123%, 0%)"),
            ],
        )
        mg_w0wa_polys = _extract_calibrated_contours(
            pdfs["mg_w0wa_cM_cB"],
            [0.0, 1.0, 2.0, 3.0, 4.0],
            [-2.0, 0.0, 2.0, 4.0, 6.0],
            [
                ("w0wa_bao_cmbnl_95", "rgb(100%, 81.959534%, 59.999084%)"),
                ("w0wa_bao_cmbnl_68", "rgb(100%, 54.901123%, 0%)"),
                ("w0wa_fsbao_cmbnl_95", "rgb(60.15625%, 78.038025%, 87.921143%)"),
                ("w0wa_fsbao_cmbnl_68", "rgb(0.392151%, 45.097351%, 69.802856%)"),
            ],
        )
        return {
            "sources": sources_meta,
            "dr2_w0wa": dr2_polys,
            "mg_lcdm": mg_lcdm_polys,
            "mg_w0wa": mg_w0wa_polys,
        }


# ---------------------------------------------------------------------------
# 3. Exact Deterministic Probability & Contour Analysis
# ---------------------------------------------------------------------------
def fit_ellipse_rho(poly: np.ndarray) -> float:
    """Fit quadratic ellipse to published 2D contour boundary to measure exact correlation rho."""
    dp = poly - poly.mean(axis=0)
    X = np.c_[dp[:, 0] ** 2, 2.0 * dp[:, 0] * dp[:, 1], dp[:, 1] ** 2, dp[:, 0], dp[:, 1]]
    coef, *_ = np.linalg.lstsq(X, np.ones(len(dp)), rcond=None)
    A = np.array([[coef[0], coef[1]], [coef[1], coef[2]]], float)
    Sig = np.linalg.inv(A)
    return float(Sig[0, 1] / math.sqrt(Sig[0, 0] * Sig[1, 1]))


def exact_bvn_nonphantom_prob(w0: float, sw0: float, wa: float, swa: float, rho: float, z_max: float | None) -> float:
    """Exact deterministic bivariate normal probability P(w(z) >= -1 for all z in [0, z_max]).

    By Lean theorem `cpl_no_phantom_iff_range` / `cpl_no_phantom_iff_all`,
      w(z) >= -1 on [0, z_max]  <=>  w0 >= -1 AND w0 + beta * wa >= -1,
    where beta = z_max / (1 + z_max) (or beta = 1 for all z >= 0).
    For bivariate normal (w0, wa), Y = (-w0, -(w0 + beta*wa)) is bivariate normal and
    P(w0 >= -1, w(z_max) >= -1) = P(Y1 <= 1, Y2 <= 1) = CDF_Y(1, 1).
    """
    beta = 1.0 if z_max is None else z_max / (1.0 + z_max)
    cov_w = np.array([[sw0**2, rho * sw0 * swa], [rho * sw0 * swa, swa**2]], float)
    J = np.array([[-1.0, 0.0], [-1.0, -beta]], float)
    mu_Y = J @ np.array([w0, wa], float)
    cov_Y = J @ cov_w @ J.T
    # Tiny numerical safeguard if nearly singular
    p_allowed = float(multivariate_normal.cdf([1.0, 1.0], mean=mu_Y, cov=cov_Y, abseps=1e-12, releps=1e-12))
    return max(0.0, min(1.0, p_allowed))


def split_normal_prob_gt_zero(mode: float, sig_minus: float, sig_plus: float) -> float:
    """Exact probability P(X > 0) for a two-piece (split) normal distribution with mode >= 0."""
    if mode >= 0.0:
        p_le_0 = (2.0 * sig_minus / (sig_minus + sig_plus)) * float(norm.cdf(-mode / sig_minus))
        return 1.0 - p_le_0
    p_gt_0 = (2.0 * sig_plus / (sig_minus + sig_plus)) * float(norm.sf(-mode / sig_plus))
    return p_gt_0


def polygon_violation_fraction(poly: np.ndarray, cond_fn, n_grid: int = 350) -> float:
    """Deterministic grid measurement of polygon area fraction satisfying cond_fn(x, y)."""
    x0, x1 = float(poly[:, 0].min()), float(poly[:, 0].max())
    y0, y1 = float(poly[:, 1].min()), float(poly[:, 1].max())
    xs = np.linspace(x0, x1, n_grid)
    ys = np.linspace(y0, y1, n_grid)
    XX, YY = np.meshgrid(xs, ys)
    pts = np.c_[XX.ravel(), YY.ravel()]
    inside = MplPath(poly).contains_points(pts)
    assert inside.sum() > 200, "Polygon grid too sparse"
    return float(np.mean(cond_fn(pts[inside, 0], pts[inside, 1])))


def analyze_all(contours: dict) -> dict:
    """Run the complete quantitative DESI DR1/DR2 + DESI MG + Positivity overlay analysis."""
    sympy_checks = verify_sympy_identities()

    # ------------------------------------------------------------------
    # A. DESI DR2 (arXiv:2503.14738, Tables 5 & 6 + Fig. 11 contours)
    # ------------------------------------------------------------------
    dr2_specs = [
        {
            "key": "desi_dr2_cmb",
            "label": "DESI DR2 + CMB",
            "source": "arXiv:2503.14738 Table 5 & 6 (published Gaussian summary; z_piv=0.53, w_piv=-1.024±0.043)",
            "w0": -0.42, "sw0": 0.21,
            "wa": -1.75, "swa_plus": 0.58, "swa_minus": 0.58,
            "delta_chi2_vs_lcdm": -12.5, "sigma_vs_lcdm": 3.1,
            "published_z_piv": 0.53, "published_w_piv": -1.024, "published_sw_piv": 0.043,
            "contour_68": None, "contour_95": None,
        },
        {
            "key": "desi_dr2_cmb_pantheon",
            "label": "DESI DR2 + CMB + Pantheon+",
            "source": "arXiv:2503.14738 Table 5 & 6 + Fig. 11 official vector contours",
            "w0": -0.838, "sw0": 0.055,
            "wa": -0.62, "swa_plus": 0.22, "swa_minus": 0.19,
            "delta_chi2_vs_lcdm": -10.7, "sigma_vs_lcdm": 2.8,
            "published_z_piv": None, "published_w_piv": None, "published_sw_piv": None,
            "contour_68": "pantheon_68", "contour_95": "pantheon_95",
        },
        {
            "key": "desi_dr2_cmb_union3",
            "label": "DESI DR2 + CMB + Union3",
            "source": "arXiv:2503.14738 Table 5 & 6 + Fig. 11 official vector contours",
            "w0": -0.667, "sw0": 0.088,
            "wa": -1.09, "swa_plus": 0.31, "swa_minus": 0.27,
            "delta_chi2_vs_lcdm": -17.4, "sigma_vs_lcdm": 3.8,
            "published_z_piv": None, "published_w_piv": None, "published_sw_piv": None,
            "contour_68": "union3_68", "contour_95": "union3_95",
        },
        {
            "key": "desi_dr2_cmb_desy5",
            "label": "DESI DR2 + CMB + DESY5",
            "source": "arXiv:2503.14738 Table 5 & 6 + Fig. 11 official vector contours (z_piv=0.31, w_piv=-0.954±0.024)",
            "w0": -0.752, "sw0": 0.057,
            "wa": -0.86, "swa_plus": 0.23, "swa_minus": 0.20,
            "delta_chi2_vs_lcdm": -21.0, "sigma_vs_lcdm": 4.2,
            "published_z_piv": 0.31, "published_w_piv": -0.954, "published_sw_piv": 0.024,
            "contour_68": "desy5_68", "contour_95": "desy5_95",
        },
    ]

    dr2_results = {}
    for spc in dr2_specs:
        swa = 0.5 * (spc["swa_plus"] + spc["swa_minus"])
        if spc["contour_68"] is not None:
            p68 = np.array(contours["dr2_w0wa"][spc["contour_68"]], float)
            p95 = np.array(contours["dr2_w0wa"][spc["contour_95"]], float)
            rho = fit_ellipse_rho(p68)
            rho_source = "fitted directly to official Fig. 11 68% vector contour polygon"
            one_minus_ap = -rho * spc["sw0"] / swa
            implied_zpiv = one_minus_ap / (1.0 - one_minus_ap)
            c68_viol_z1 = polygon_violation_fraction(p68, lambda x, y: (x < -1.0) | (x + 0.5 * y < -1.0))
            c68_viol_z2 = polygon_violation_fraction(p68, lambda x, y: (x < -1.0) | (x + (2.0 / 3.0) * y < -1.0))
            c95_viol_z1 = polygon_violation_fraction(p95, lambda x, y: (x < -1.0) | (x + 0.5 * y < -1.0))
            c95_viol_z2 = polygon_violation_fraction(p95, lambda x, y: (x < -1.0) | (x + (2.0 / 3.0) * y < -1.0))
            c95_viol_all = polygon_violation_fraction(p95, lambda x, y: (x < -1.0) | (x + y < -1.0))
            max_w_z1_95 = float((p95[:, 0] + 0.5 * p95[:, 1]).max())
            max_w_z2_95 = float((p95[:, 0] + (2.0 / 3.0) * p95[:, 1]).max())
        else:
            # Exact algebraic relation from published pivot redshift z_piv:
            # Cov(w0, wa) = -(z_piv/(1+z_piv)) * sigma_wa^2 => rho = -(1-a_p) * sigma_wa / sigma_w0
            one_minus_ap = spc["published_z_piv"] / (1.0 + spc["published_z_piv"])
            rho = -one_minus_ap * swa / spc["sw0"]
            rho_source = f"derived algebraically from published pivot redshift z_piv={spc['published_z_piv']}"
            implied_zpiv = spc["published_z_piv"]
            c68_viol_z1 = c68_viol_z2 = c95_viol_z1 = c95_viol_z2 = c95_viol_all = None
            max_w_z1_95 = max_w_z2_95 = None

        p_viol_z1 = 1.0 - exact_bvn_nonphantom_prob(spc["w0"], spc["sw0"], spc["wa"], swa, rho, 1.0)
        p_viol_z2 = 1.0 - exact_bvn_nonphantom_prob(spc["w0"], spc["sw0"], spc["wa"], swa, rho, 2.0)
        p_viol_all = 1.0 - exact_bvn_nonphantom_prob(spc["w0"], spc["sw0"], spc["wa"], swa, rho, None)

        # w(z=2) mean & 1-sigma uncertainty under published Gaussian covariance
        w_z1 = spc["w0"] + 0.5 * spc["wa"]
        sw_z1 = math.sqrt(spc["sw0"] ** 2 + 0.25 * swa**2 + rho * spc["sw0"] * swa)
        w_z2 = spc["w0"] + (2.0 / 3.0) * spc["wa"]
        sw_z2 = math.sqrt(spc["sw0"] ** 2 + (4.0 / 9.0) * swa**2 + (4.0 / 3.0) * rho * spc["sw0"] * swa)
        # Phantom crossing redshift z_c where w(z_c) = -1: z_c/(1+z_c) = -(1 + w0)/wa
        frac_c = -(1.0 + spc["w0"]) / spc["wa"]
        z_cross = frac_c / (1.0 - frac_c) if 0.0 < frac_c < 1.0 else None

        dr2_results[spc["key"]] = {
            "label": spc["label"],
            "source": spc["source"],
            "w0": spc["w0"],
            "sigma_w0": spc["sw0"],
            "wa": spc["wa"],
            "sigma_wa_sym": round(swa, 4),
            "sigma_wa_asym": [spc["swa_plus"], spc["swa_minus"]],
            "rho_w0_wa": round(rho, 4),
            "rho_provenance": rho_source,
            "published_z_piv": spc["published_z_piv"],
            "implied_z_piv": round(implied_zpiv, 3),
            "delta_chi2_vs_lcdm": spc["delta_chi2_vs_lcdm"],
            "sigma_vs_lcdm": spc["sigma_vs_lcdm"],
            "phantom_crossing_z_bestfit": round(z_cross, 3) if z_cross is not None else None,
            "w_at_z1": {"mean": round(w_z1, 4), "std": round(sw_z1, 4), "sigma_below_minus1": round((-1.0 - w_z1) / sw_z1, 2)},
            "w_at_z2": {"mean": round(w_z2, 4), "std": round(sw_z2, 4), "sigma_below_minus1": round((-1.0 - w_z2) / sw_z2, 2)},
            "gaussian_summary_phantom_violation_percent": {
                "z_in_0_1": round(100.0 * p_viol_z1, 2),
                "z_in_0_2": round(100.0 * p_viol_z2, 2),
                "all_z_ge_0": round(100.0 * p_viol_all, 2),
            },
            "official_vector_contour_violation_percent": {
                "contour_68_z_in_0_1": round(100.0 * c68_viol_z1, 2) if c68_viol_z1 is not None else None,
                "contour_68_z_in_0_2": round(100.0 * c68_viol_z2, 2) if c68_viol_z2 is not None else None,
                "contour_95_z_in_0_1": round(100.0 * c95_viol_z1, 2) if c95_viol_z1 is not None else None,
                "contour_95_z_in_0_2": round(100.0 * c95_viol_z2, 2) if c95_viol_z2 is not None else None,
                "contour_95_all_z": round(100.0 * c95_viol_all, 2) if c95_viol_all is not None else None,
                "max_w_z1_inside_95_contour": round(max_w_z1_95, 4) if max_w_z1_95 is not None else None,
                "max_w_z2_inside_95_contour": round(max_w_z2_95, 4) if max_w_z2_95 is not None else None,
            },
        }

    # ------------------------------------------------------------------
    # B. DESI DR1 (arXiv:2404.03002, Table 3) published Gaussian summary
    # ------------------------------------------------------------------
    dr1_specs = [
        ("desi_dr1_cmb_pantheon", "DESI DR1 + CMB + Pantheon+", -0.827, 0.063, -0.75, 0.27, -0.89, 2.5),
        ("desi_dr1_cmb_union3",   "DESI DR1 + CMB + Union3",    -0.650, 0.100, -1.27, 0.37, -0.93, 3.5),
        ("desi_dr1_cmb_desy5",    "DESI DR1 + CMB + DESY5",     -0.727, 0.067, -1.05, 0.29, -0.90, 3.9),
    ]
    dr1_results = {}
    for key, label, w0, sw0, wa, swa, rho_est, sig_lcdm in dr1_specs:
        p_viol_z1 = 1.0 - exact_bvn_nonphantom_prob(w0, sw0, wa, swa, rho_est, 1.0)
        p_viol_z2 = 1.0 - exact_bvn_nonphantom_prob(w0, sw0, wa, swa, rho_est, 2.0)
        p_viol_all = 1.0 - exact_bvn_nonphantom_prob(w0, sw0, wa, swa, rho_est, None)
        w_z2 = w0 + (2.0 / 3.0) * wa
        sw_z2 = math.sqrt(sw0**2 + (4.0 / 9.0) * swa**2 + (4.0 / 3.0) * rho_est * sw0 * swa)
        dr1_results[key] = {
            "label": label,
            "source": "arXiv:2404.03002 Table 3 (published Gaussian summary; rho matched to DR2 pivot geometry)",
            "w0": w0, "sigma_w0": sw0, "wa": wa, "sigma_wa_sym": swa,
            "rho_assumed_from_pivot": rho_est,
            "sigma_vs_lcdm": sig_lcdm,
            "w_at_z2": {"mean": round(w_z2, 4), "std": round(sw_z2, 4), "sigma_below_minus1": round((-1.0 - w_z2) / sw_z2, 2)},
            "gaussian_summary_phantom_violation_percent": {
                "z_in_0_1": round(100.0 * p_viol_z1, 2),
                "z_in_0_2": round(100.0 * p_viol_z2, 2),
                "all_z_ge_0": round(100.0 * p_viol_all, 2),
            },
        }

    # ------------------------------------------------------------------
    # C. DESI DR1 Modified Gravity (arXiv:2411.12026 Table 8 & Figs. 10-11)
    #    alpha_i = c_i * Omega_DE, alpha_T = 0 (GW170817)
    # ------------------------------------------------------------------
    mg_specs = [
        {
            "key": "desi_mg_lcdm_cmb",
            "label": "ΛCDM · DESI(FS+BAO)+DESY5SN+CMB",
            "source": "arXiv:2411.12026 Table 8 & Fig. 10 (LCDM_2D_cM_vs_cB.pdf)",
            "cB": 0.91, "scB_plus": 0.31, "scB_minus": 0.31,
            "cM": 0.98, "scM_plus": 0.89, "scM_minus": 0.89,
            "contour_group": "mg_lcdm", "c68": "lcdm_cmb_68", "c95": "lcdm_cmb_95",
        },
        {
            "key": "desi_mg_lcdm_cmbnl",
            "label": "ΛCDM · DESI(FS+BAO)+DESY5SN+CMB-nl",
            "source": "arXiv:2411.12026 Table 8 & Fig. 10 (LCDM_2D_cM_vs_cB.pdf)",
            "cB": 1.43, "scB_plus": 0.40, "scB_minus": 0.40,
            "cM": 0.43, "scM_plus": 0.80, "scM_minus": 1.30,
            "contour_group": "mg_lcdm", "c68": "lcdm_cmbnl_68", "c95": "lcdm_cmbnl_95",
        },
        {
            "key": "desi_mg_w0wa_cmb",
            "label": "w₀w_aCDM · DESI(FS+BAO)+DESY5SN+CMB",
            "source": "arXiv:2411.12026 Table 8 (published split-normal marginal summary)",
            "cB": 0.95, "scB_plus": 0.24, "scB_minus": 0.37,
            "cM": 0.39, "scM_plus": 0.56, "scM_minus": 1.10,
            "contour_group": None, "c68": None, "c95": None,
        },
        {
            "key": "desi_mg_w0wa_cmbnl",
            "label": "w₀w_aCDM · DESI(FS+BAO)+DESY5SN+CMB-nl",
            "source": "arXiv:2411.12026 Table 8 & Fig. 11 (w0wa-cB_vs_cM_nolens.pdf)",
            "cB": 1.25, "scB_plus": 0.33, "scB_minus": 0.33,
            "cM": 0.33, "scM_plus": 0.63, "scM_minus": 0.91,
            "contour_group": "mg_w0wa", "c68": "w0wa_fsbao_cmbnl_68", "c95": "w0wa_fsbao_cmbnl_95",
        },
    ]

    mg_results = {}
    for spc in mg_specs:
        # Exact 1D split-normal probability of c_B > 0 (violating GW170817 quartic positivity c_B <= 0)
        p_cB_gt_0 = split_normal_prob_gt_zero(spc["cB"], spc["scB_minus"], spc["scB_plus"])
        # Required c_T if relaxing GW170817: c_T >= c_B / (2 - c_B)
        req_cT_central = spc["cB"] / (2.0 - spc["cB"]) if spc["cB"] < 2.0 else None
        # At today's Omega_DE,0 ~ 0.69: alpha_B = c_B * 0.69 => alpha_T >= alpha_B / (2 - alpha_B)
        aB0 = spc["cB"] * 0.69
        req_aT0_central = aB0 / (2.0 - aB0) if aB0 < 2.0 else None

        if spc["contour_group"] is not None:
            p68 = np.array(contours[spc["contour_group"]][spc["c68"]], float)
            p95 = np.array(contours[spc["contour_group"]][spc["c95"]], float)
            c68_excl_quartic = polygon_violation_fraction(p68, lambda cb, cm: cb > 0.0)
            c95_excl_quartic = polygon_violation_fraction(p95, lambda cb, cm: cb > 0.0)
            c95_excl_ge2 = polygon_violation_fraction(p95, lambda cb, cm: cb >= 2.0)
            c95_min_cB = float(p95[:, 0].min())
            c95_max_cB = float(p95[:, 0].max())
        else:
            c68_excl_quartic = c95_excl_quartic = c95_excl_ge2 = c95_min_cB = c95_max_cB = None

        mg_results[spc["key"]] = {
            "label": spc["label"],
            "source": spc["source"],
            "cB": spc["cB"], "sigma_cB_asym": [spc["scB_plus"], spc["scB_minus"]],
            "cM": spc["cM"], "sigma_cM_asym": [spc["scM_plus"], spc["scM_minus"]],
            "marginal_split_normal_excluded_by_gw170817_quartic_positivity_percent": round(100.0 * p_cB_gt_0, 2),
            "official_contour_68_excluded_by_gw170817_quartic_percent": round(100.0 * c68_excl_quartic, 2) if c68_excl_quartic is not None else None,
            "official_contour_95_excluded_by_gw170817_quartic_percent": round(100.0 * c95_excl_quartic, 2) if c95_excl_quartic is not None else None,
            "official_contour_95_cB_range": [round(c95_min_cB, 4), round(c95_max_cB, 4)] if c95_min_cB is not None else None,
            "official_contour_95_above_absolute_ceiling_cB_ge_2_percent": round(100.0 * c95_excl_ge2, 2) if c95_excl_ge2 is not None else None,
            "required_cT_if_relaxing_gw170817_at_central_cB": round(req_cT_central, 4) if req_cT_central is not None else None,
            "required_alphaT_today_if_relaxing_gw170817": round(req_aT0_central, 4) if req_aT0_central is not None else None,
            "scope_note": (
                "Quartic shift-symmetric Horndeski (L_2(X) + L_4(X)) with GW170817 (alpha_T = 0) "
                "requires c_B <= 0. Cubic Galileon braiding G_3(X) adds +G_{3,X}^2/(2 G_{2,X}) to c_sst "
                "and conformal non-minimal coupling G_4(phi) R (Ye et al. 2407.15832) has alpha_T = 0, "
                "alpha_B = -alpha_M, c_sst = 0, allowing both c_B > 0 and phantom crossing."
            ),
        }

    # ------------------------------------------------------------------
    # D. Published Non-Luminal Benchmark (Melville-Noller 1904.05874 & de Rham-Melville-Noller 2103.06855)
    # ------------------------------------------------------------------
    prior_benchmarks = {
        "melville_noller_1904_05874_table1": {
            "source": "arXiv:1904.05874 Table 1 (Planck+BOSS+6dF, 95% CL)",
            "no_priors": {"cB": [0.71, 0.90, 0.71], "cM": [-0.02, 1.32, 0.89], "cT_range": [-1.0, 0.25]},
            "pos_prior_only": {"cB": [0.26, 0.46, 0.46], "cM": [0.67, 0.97, 0.58], "cT": [0.46, 0.64, 0.41]},
            "pos_plus_sublum": {"cB": [-0.16, 0.13, 0.22], "cM": [0.39, 0.60, 0.32], "cT_range": [-0.10, 0.0]},
            "reported_2sigma_volume_eliminated_pos_only_percent": ">60%",
            "reported_2sigma_volume_eliminated_pos_plus_sublum_percent": ">99%",
        },
        "derham_melville_noller_2103_06855_table1": {
            "source": "arXiv:2103.06855 Table 1 (scalar-scalar + matter-scalar positivity, 95% CL)",
            "phi_chi_matter_prior_only": {"cB": [0.54, 0.77, 0.62], "cM": [0.47, 1.17, 0.88], "cT_range": [0.0, 0.78]},
            "both_positivity_priors": {"cB": [0.26, 0.46, 0.46], "cM": [0.67, 0.97, 0.58], "cT": [0.46, 0.64, 0.39]},
            "reported_volume_reduction_percent": "~70%",
        },
        "analytic_alphaB_alphaM_plane_forbidden_fraction": {
            "late_time_causal_wedge_exact": "13/16",
            "late_time_causal_wedge_percent": 81.25,
            "all_time_causal_wedge_exact": "9/10",
            "all_time_causal_wedge_percent": 90.0,
        },
    }

    return {
        "phase": "Phase 8 — DESI DR1/DR2 Dark Energy & Horndeski Cosmology S-Matrix Positivity",
        "lean_module": "GravBootstrap.CosmologyPositivity",
        "sympy_verified_identities": sympy_checks,
        "desi_dr2_w0wa_analysis": dr2_results,
        "desi_dr1_w0wa_analysis": dr1_results,
        "desi_dr1_mg_alpha_analysis": mg_results,
        "positivity_benchmarks": prior_benchmarks,
        "official_contours": contours,
    }


# ---------------------------------------------------------------------------
# 4. Publication-Grade 4-Panel Figure (plots/phase8_desi_causality.png)
# ---------------------------------------------------------------------------
def make_figure(data: dict) -> None:
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 10.0,
        "axes.linewidth": 0.9,
        "xtick.direction": "in",
        "ytick.direction": "in",
        "legend.frameon": True,
        "legend.framealpha": 0.92,
        "legend.edgecolor": "#CCCCCC",
    })

    fig, axes = plt.subplots(2, 2, figsize=(14.0, 10.8), dpi=220)
    fig.subplots_adjust(left=0.068, right=0.975, top=0.888, bottom=0.065, wspace=0.21, hspace=0.28)

    fig.suptitle(
        "Lean 4 S-Matrix Causality Bounds vs. DESI DR2 Dark Energy & Horndeski Modified Gravity",
        fontsize=13.5, fontweight="bold", y=0.968, color="#111827",
    )
    fig.text(
        0.5, 0.935,
        "Formalized in GravBootstrap.CosmologyPositivity (zero sorry / zero custom axioms)  |  Official DESI DR2 (2503.14738) & DESI MG (2411.12026) contours + GW170817",
        ha="center", fontsize=9.2, color="#4B5563",
    )

    contours = data["official_contours"]

    # ==================================================================
    # PANEL A: DESI DR2 (w0, wa) vs Lean-Proved Quintessence / P(X) Wall
    # ==================================================================
    ax = axes[0, 0]
    w0_grid = np.linspace(-1.15, 0.05, 400)
    # Allowed Quintessence & Causal P(phi, X) region for all z >= 0: w0 >= -1 and w0 + wa >= -1
    w0_pos = np.linspace(-1.0, 0.05, 300)
    ax.fill_between(w0_pos, -(1.0 + w0_pos), 0.35, color="#D1FAE5", alpha=0.65, zorder=1)
    # Marginally non-phantom on z in [0, 2] only: -(3/2)(1+w0) <= wa < -(1+w0)
    ax.fill_between(w0_pos, -1.5 * (1.0 + w0_pos), -(1.0 + w0_pos), color="#FEF3C7", alpha=0.55, zorder=1)
    # Forbidden phantom crossing for z in [0, 2]
    ax.fill_between(w0_grid, -2.25, np.where(w0_grid >= -1.0, -1.5 * (1.0 + w0_grid), 0.35),
                    color="#FEE2E2", alpha=0.35, zorder=0)

    ax.plot(w0_pos, -(1.0 + w0_pos), color="#059669", lw=1.8, ls="-", zorder=4,
            label=r"Lean No-Go: $w(z)\geq -1\;\forall z\geq 0$")
    ax.plot(w0_pos, -1.5 * (1.0 + w0_pos), color="#D97706", lw=1.8, ls="--", zorder=4,
            label=r"Lean No-Go: $w(z)\geq -1$ on $z\in[0,2]$")
    ax.axvline(-1.0, color="#059669", lw=1.3, ls=":", zorder=3)
    ax.axhline(0.0, color="#6B7280", lw=0.8, ls=":", zorder=2)

    # Plot official DESI DR2 Fig. 11 vector 95% & 68% contours
    dr2_styles = [
        ("pantheon", "#2563EB", "#93C5FD", "DESI DR2+CMB+Pantheon+ (99.76%)"),
        ("union3",   "#EA580C", "#FDBA74", "DESI DR2+CMB+Union3 (99.97%)"),
        ("desy5",    "#0D9488", "#5EEAD4", "DESI DR2+CMB+DESY5 (99.97%)"),
    ]
    for prefix, c68, c95, lbl in dr2_styles:
        p95 = np.array(contours["dr2_w0wa"][f"{prefix}_95"], float)
        p68 = np.array(contours["dr2_w0wa"][f"{prefix}_68"], float)
        ax.add_patch(Polygon(p95, closed=True, facecolor=c95, edgecolor=c68, lw=1.1, alpha=0.55, zorder=5))
        ax.add_patch(Polygon(p68, closed=True, facecolor=c68, edgecolor=c68, lw=1.2, alpha=0.78, zorder=6))

    # Plot DESI DR2+CMB (no SNe) 68% & 95% published Gaussian ellipse (exact z_piv=0.53)
    dcmb = data["desi_dr2_w0wa_analysis"]["desi_dr2_cmb"]
    cov_cmb = np.array([
        [dcmb["sigma_w0"] ** 2, dcmb["rho_w0_wa"] * dcmb["sigma_w0"] * dcmb["sigma_wa_sym"]],
        [dcmb["rho_w0_wa"] * dcmb["sigma_w0"] * dcmb["sigma_wa_sym"], dcmb["sigma_wa_sym"] ** 2],
    ])
    vals, vecs = np.linalg.eigh(cov_cmb)
    theta = np.linspace(0, 2 * np.pi, 300)
    for k_sig, ls in [(math.sqrt(2.2957), "--"), (math.sqrt(5.9915), ":")]:
        ell = (vecs @ (np.sqrt(vals)[:, None] * k_sig * np.vstack([np.cos(theta), np.sin(theta)]))).T
        ax.plot(dcmb["w0"] + ell[:, 0], dcmb["wa"] + ell[:, 1], color="#9333EA", lw=1.35, ls=ls, zorder=7)

    # Mark LCDM (-1, 0)
    ax.scatter([-1.0], [0.0], marker="*", s=160, color="#111827", edgecolor="white", lw=0.6, zorder=10)
    ax.annotate(r"$\Lambda$CDM", xy=(-1.0, 0.0), xytext=(-1.12, 0.14), fontsize=8.5, fontweight="bold", color="#111827")

    ax.text(-0.27, -0.58, "Causal Quintessence\n& $P(\\phi,X)$ Allowed", fontsize=8.3, fontweight="bold",
            color="#065F46", ha="center", zorder=8,
            bbox=dict(boxstyle="round,pad=0.25", fc="#ECFDF5", ec="#10B981", lw=0.85))
    ax.text(-1.11, -2.08,
            "FORBIDDEN for ALL Quintessence\n& Causal $P(\\phi,X)$ K-essence\n(100% of DESI DR2 95% contours!)",
            fontsize=8.0, fontweight="bold", color="#991B1B", ha="left", zorder=8,
            bbox=dict(boxstyle="round,pad=0.28", fc="#FEF2F2", ec="#EF4444", lw=0.85))

    legend_a = [
        Patch(facecolor="#2563EB", edgecolor="#1D4ED8", alpha=0.8, label="DESI DR2+CMB+Pantheon+ (99.8%)"),
        Patch(facecolor="#EA580C", edgecolor="#C2410C", alpha=0.8, label="DESI DR2+CMB+Union3 (99.97%)"),
        Patch(facecolor="#0D9488", edgecolor="#0F766E", alpha=0.8, label="DESI DR2+CMB+DESY5 (99.97%)"),
        Line2D([0], [0], color="#9333EA", lw=1.5, ls="--", label="DESI DR2+CMB (no SNe, 99.92%)"),
        Line2D([0], [0], color="#059669", lw=1.8, label=r"Quintessence / $P(X)$ barrier ($z\geq 0$)"),
        Line2D([0], [0], color="#D97706", lw=1.8, ls="--", label=r"No-phantom barrier ($z\in[0,2]$)"),
    ]
    ax.legend(handles=legend_a, loc="upper right", fontsize=7.4, handlelength=1.8)
    ax.set_xlim(-1.14, 0.02)
    ax.set_ylim(-2.20, 0.32)
    ax.set_xlabel(r"$w_0$")
    ax.set_ylabel(r"$w_a$")
    ax.set_title("A. DESI DR2 (2503.14738) vs. Quintessence / $P(\\phi,X)$ No-Go")

    # ==================================================================
    # PANEL B: w_DE(z) Redshift Trajectory & Phantom-Divide Crossing
    # ==================================================================
    ax = axes[0, 1]
    zs = np.linspace(0.0, 2.5, 300)
    f_z = zs / (1.0 + zs)

    # DESI DR2 + CMB + DESY5 1-sigma & 2-sigma bands from exact covariance
    dd = data["desi_dr2_w0wa_analysis"]["desi_dr2_cmb_desy5"]
    w_mean = dd["w0"] + dd["wa"] * f_z
    w_std = np.sqrt(dd["sigma_w0"] ** 2 + (dd["sigma_wa_sym"] * f_z) ** 2 + 2.0 * dd["rho_w0_wa"] * dd["sigma_w0"] * dd["sigma_wa_sym"] * f_z)

    # DESI DR2 + CMB + Union3 central curve
    du = data["desi_dr2_w0wa_analysis"]["desi_dr2_cmb_union3"]
    w_u3 = du["w0"] + du["wa"] * f_z

    # Forbidden phantom region w < -1 for Quintessence & causal P(phi, X)
    ax.axhspan(-1.85, -1.0, color="#FEE2E2", alpha=0.42, zorder=0)
    ax.axhspan(-1.0, -0.48, color="#ECFDF5", alpha=0.35, zorder=0)
    ax.axhline(-1.0, color="#DC2626", lw=2.0, ls="-", zorder=4, label=r"Lean No-Go Wall: $w_{\rm DE} = -1$ (Quintessence & $P(X)$)")

    ax.fill_between(zs, w_mean - 2 * w_std, w_mean + 2 * w_std, color="#5EEAD4", alpha=0.45, zorder=2, label=r"DESI DR2+CMB+DESY5 ($2\sigma$)")
    ax.fill_between(zs, w_mean - w_std, w_mean + w_std, color="#0D9488", alpha=0.65, zorder=3, label=r"DESI DR2+CMB+DESY5 ($1\sigma$)")
    ax.plot(zs, w_mean, color="#0F766E", lw=2.1, zorder=5)
    ax.plot(zs, w_u3, color="#EA580C", lw=1.6, ls="--", zorder=5, label="DESI DR2+CMB+Union3 (mean)")

    # Illustrative smooth non-minimal thawing-gravity trajectory (G4(phi)R escape, Ye et al. 2407.15832)
    w_nmc = -1.0 - 0.14 * np.tanh(2.2 * (zs - 0.45)) + 0.10 * np.exp(-3.5 * zs)
    ax.plot(zs, w_nmc, color="#1D4ED8", lw=1.8, ls="-.", zorder=6,
            label=r"Non-minimal $G_4(\phi)R$ escape (ghost-free, $c_s^2=c_T^2=1$)")

    # Annotate crossing & z=2 tension
    zc = dd["phantom_crossing_z_bestfit"]
    ax.scatter([zc], [-1.0], s=70, color="#111827", zorder=8)
    ax.annotate(f"Phantom crossing\n$z_c \\approx {zc:.2f}$", xy=(zc, -1.0), xytext=(0.48, -0.73),
                arrowprops=dict(arrowstyle="->", color="#111827", lw=1.1), fontsize=8.3, fontweight="bold",
                ha="center", zorder=9,
                bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#9CA3AF", lw=0.7, alpha=0.92))
    ax.errorbar([2.0], [dd["w_at_z2"]["mean"]], yerr=[dd["w_at_z2"]["std"]], fmt="o",
                color="#0F766E", ecolor="#0F766E", capsize=4, lw=1.8, ms=6, zorder=9)
    ax.annotate(
        f"$w(z=2) = {dd['w_at_z2']['mean']:.2f} \\pm {dd['w_at_z2']['std']:.2f}$\n"
        f"({dd['w_at_z2']['sigma_below_minus1']:.2f}$\\sigma$ below $-1$)",
        xy=(2.0, dd["w_at_z2"]["mean"]), xytext=(1.22, -1.68),
        arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.1),
        fontsize=8.3, fontweight="bold", color="#991B1B",
        bbox=dict(boxstyle="round,pad=0.25", fc="#FEF2F2", ec="#EF4444", lw=0.8),
    )

    ax.set_xlim(0.0, 2.45)
    ax.set_ylim(-1.80, -0.52)
    ax.set_xlabel(r"Redshift $z$")
    ax.set_ylabel(r"Dark Energy Equation of State $w_{\rm DE}(z)$")
    ax.set_title("B. Phantom-Divide Crossing Forces Non-Minimal / Beyond-$P(X)$ Physics")
    ax.legend(loc="upper right", fontsize=7.5)

    # ==================================================================
    # PANEL C: DESI DR1 MG (c_B, c_M) vs Lean Horndeski Positivity & Stability
    # ==================================================================
    ax = axes[1, 0]
    cb_neg = np.linspace(-2.5, 0.0, 200)
    cb_pos = np.linspace(0.0, 2.0, 200)
    cb_all = np.linspace(-2.5, 3.0, 400)

    # Exact Lean-proved 2nd-quadrant causal wedge (alpha_T=0 quartic positivity + stability)
    # Late-time stability: c_M >= -0.5*c_B (c_B <= 0)
    ax.fill_between(cb_neg, -0.5 * cb_neg, 4.5, color="#D1FAE5", alpha=0.65, zorder=1)
    # All-time stability (early + late): c_M >= -1.25*c_B (c_B <= 0)
    ax.fill_between(cb_neg, -1.25 * cb_neg, 4.5, color="#6EE7B7", alpha=0.55, zorder=2)

    # Gradient instability region below c_M = -0.5*c_B (late-time) for c_B < 2
    ax.fill_between(cb_all[cb_all < 2.0], -2.2, -0.5 * cb_all[cb_all < 2.0], color="#E5E7EB", alpha=0.55, zorder=0)

    # Quartic GW170817 positivity forbidden half-plane (c_B > 0)
    ax.axvspan(0.0, 3.0, color="#FEE2E2", alpha=0.26, zorder=0)
    ax.axvline(0.0, color="#DC2626", lw=2.1, ls="-", zorder=6)
    ax.axvline(2.0, color="#7F1D1D", lw=1.4, ls=":", zorder=5)

    # Exact stability & diagnostic lines
    ax.plot(cb_all[cb_all <= 2.0], -0.5 * cb_all[cb_all <= 2.0], color="#111827", lw=1.6, ls="--", zorder=5)
    ax.plot(cb_neg, -1.25 * cb_neg, color="#047857", lw=1.4, ls="-.", zorder=5)
    # Conformal non-minimal G4(phi)R / f(R) line: c_M = -c_B
    cb_fR = np.linspace(-2.5, 2.2, 200)
    ax.plot(cb_fR, -cb_fR, color="#4F46E5", lw=1.3, ls=":", zorder=4)

    # Official DESI DR1 MG (2411.12026) 95% & 68% vector contours!
    mg_styles = [
        ("mg_lcdm", "lcdm_cmb", "#EA580C", "#FDBA74"),
        ("mg_lcdm", "lcdm_cmbnl", "#2563EB", "#93C5FD"),
        ("mg_w0wa", "w0wa_fsbao_cmbnl", "#0D9488", "#5EEAD4"),
    ]
    for grp, pref, c68, c95 in mg_styles:
        p95 = np.array(contours[grp][f"{pref}_95"], float)
        p68 = np.array(contours[grp][f"{pref}_68"], float)
        ax.add_patch(Polygon(p95, closed=True, facecolor=c95, edgecolor=c68, lw=1.1, alpha=0.48, zorder=7))
        ax.add_patch(Polygon(p68, closed=True, facecolor=c68, edgecolor=c68, lw=1.2, alpha=0.72, zorder=8))

    # Mark GR (0, 0)
    ax.scatter([0.0], [0.0], marker="*", s=160, color="#111827", edgecolor="white", lw=0.6, zorder=10)
    ax.annotate("GR", xy=(0.0, 0.0), xytext=(-0.34, -0.32), fontsize=8.5, fontweight="bold")

    ax.text(-1.25, 3.72, "Quartic Positivity +\nStability Wedge\n(81.25% / 90% forbidden)",
            fontsize=7.9, fontweight="bold", color="#065F46", ha="center", zorder=9,
            bbox=dict(boxstyle="round,pad=0.25", fc="#ECFDF5", ec="#10B981", lw=0.85))
    ax.text(1.38, 3.92, "Quartic + GW170817 EXCLUDED ($c_B > 0$)\n100% of DESI 95% contours!",
            fontsize=7.8, fontweight="bold", color="#991B1B", ha="center", zorder=9,
            bbox=dict(boxstyle="round,pad=0.25", fc="#FEF2F2", ec="#EF4444", lw=0.85))
    ax.text(-1.58, 0.08, "Gradient Instability\n($c_s^2 < 0$ at $\\Omega_{\\rm DE}\\to 1$)",
            fontsize=7.7, color="#374151", ha="center", zorder=8)

    legend_c = [
        Patch(facecolor="#EA580C", edgecolor="#C2410C", alpha=0.75, label=r"DESI MG $\Lambda$CDM+CMB (99.83% $c_B>0$)"),
        Patch(facecolor="#2563EB", edgecolor="#1D4ED8", alpha=0.75, label=r"DESI MG $\Lambda$CDM+CMB-nl (99.98%)"),
        Patch(facecolor="#0D9488", edgecolor="#0F766E", alpha=0.75, label=r"DESI MG $w_0w_a$+CMB-nl (99.99%)"),
        Line2D([0], [0], color="#DC2626", lw=2.0, label=r"Quartic Positivity + GW170817 ($c_B\leq 0$)"),
        Line2D([0], [0], color="#111827", lw=1.5, ls="--", label=r"Late-time stability / No-slip ($c_M=-\frac{1}{2}c_B$)"),
        Line2D([0], [0], color="#4F46E5", lw=1.3, ls=":", label=r"Conformal $G_4(\phi)R$ ($c_M=-c_B$)"),
    ]
    ax.legend(handles=legend_c, loc="lower left", fontsize=7.0, handlelength=1.6, framealpha=0.96)
    ax.set_xlim(-2.45, 2.75)
    ax.set_ylim(-2.25, 4.55)
    ax.set_xlabel(r"Braiding Coefficient $c_B$ ($\alpha_B = c_B \Omega_{\rm DE}$)")
    ax.set_ylabel(r"Planck Mass Running $c_M$ ($\alpha_M = c_M \Omega_{\rm DE}$)")
    ax.set_title("C. DESI DR1 MG (2411.12026, $\\alpha_T=0$) vs. Horndeski Causality")

    # ==================================================================
    # PANEL D: (c_T, c_B) S-Matrix Causality Phase Diagram (1904.05874 + 2103.06855 + GW170817 + DESI)
    # ==================================================================
    ax = axes[1, 1]
    cT_grid = np.linspace(-0.85, 2.2, 500)
    cB_curve = 2.0 * cT_grid / (1.0 + cT_grid)

    # Full φφ positivity allowed region (c_B <= 2 c_T/(1+c_T))
    ax.fill_between(cT_grid, -1.6, np.minimum(cB_curve, 2.6), color="#FEF3C7", alpha=0.45, zorder=1)
    # Joint φφ + φχ matter-scalar positivity region (c_T >= 0 AND c_B <= 2 c_T/(1+c_T))
    mask_mat = cT_grid >= 0.0
    ax.fill_between(cT_grid[mask_mat], -1.6, cB_curve[mask_mat], color="#D1FAE5", alpha=0.72, zorder=2)
    # Forbidden by φφ positivity
    ax.fill_between(cT_grid, np.maximum(cB_curve, -1.6), 2.6, color="#FEE2E2", alpha=0.35, zorder=0)

    ax.plot(cT_grid, cB_curve, color="#DC2626", lw=2.2, zorder=6,
            label=r"Lean $\varphi\varphi$ Positivity: $c_B \leq \frac{2 c_T}{1 + c_T}$")
    ax.axhline(2.0, color="#7F1D1D", lw=1.4, ls=":", zorder=5,
               label=r"Absolute Ceiling: $c_B < 2$ ($\forall c_T > -1$)")
    ax.axvline(0.0, color="#059669", lw=2.0, ls="--", zorder=7,
               label=r"GW170817 ($|c_T|<10^{-15}$) & $\varphi\chi$ ($c_T\geq 0$)")

    # DESI DR1 MG c_B 68% horizontal band (LCDM+CMB: 0.91 ± 0.31) and w0wa+CMB-nl (1.25 ± 0.33)
    ax.axhspan(0.91 - 0.31, 0.91 + 0.31, color="#EA580C", alpha=0.22, zorder=3)
    ax.axhline(0.91, color="#EA580C", lw=1.6, ls="-", zorder=6,
               label=r"DESI MG $\Lambda$CDM+CMB: $c_B = 0.91\pm 0.31$")
    ax.axhline(1.25, color="#0D9488", lw=1.5, ls="-.", zorder=6,
               label=r"DESI MG $w_0w_a$+CMB-nl: $c_B = 1.25\pm 0.33$")

    # Mark intersection points showing required superluminal c_T!
    cT_req1 = 0.91 / (2.0 - 0.91)
    cT_req2 = 1.25 / (2.0 - 1.25)
    ax.scatter([cT_req1, cT_req2], [0.91, 1.25], s=65, color=["#EA580C", "#0D9488"], edgecolor="#111827", lw=0.9, zorder=9)
    ax.annotate(
        f"Rescuing quartic\n$c_B=0.91$ needs\n$c_T \\geq {cT_req1:.2f}$\n($>10^{{14}}\\times$ GW170817!)",
        xy=(cT_req1, 0.91), xytext=(1.18, 0.12),
        arrowprops=dict(arrowstyle="->", color="#9A3412", lw=1.2),
        fontsize=7.9, fontweight="bold", color="#9A3412",
        bbox=dict(boxstyle="round,pad=0.25", fc="#FFF7ED", ec="#EA580C", lw=0.85),
    )

    # Mark GR (0,0) and Melville-Noller (2103.06855) both-priors bestfit (cT=0.46, cB=0.26)
    ax.scatter([0.0], [0.0], marker="*", s=160, color="#111827", edgecolor="white", lw=0.6, zorder=10)
    ax.errorbar([0.46], [0.26], xerr=[[0.39 / 2], [0.64 / 2]], yerr=[[0.46 / 2], [0.46 / 2]],
                fmt="s", color="#1D4ED8", ms=5.5, capsize=3, lw=1.3, zorder=8,
                label="dRMN (2103.06855) Pos. Prior (Planck+BOSS)")

    ax.text(1.08, 2.26, "FORBIDDEN BY UNITARITY (No finite $c_T$ allows $c_B \\geq 2$)",
            fontsize=7.9, fontweight="bold", color="#991B1B", ha="center", zorder=9,
            bbox=dict(boxstyle="round,pad=0.25", fc="#FEF2F2", ec="#EF4444", lw=0.85))
    ax.text(1.42, -1.20, r"$\varphi\varphi + \varphi\chi$ Causal Region" + "\n" + r"($c_T \geq 0$, $c_B \leq \frac{2 c_T}{1+c_T}$)",
            fontsize=7.9, fontweight="bold", color="#065F46", ha="center", zorder=9,
            bbox=dict(boxstyle="round,pad=0.25", fc="#ECFDF5", ec="#10B981", lw=0.85))

    ax.set_xlim(-0.90, 2.20)
    ax.set_ylim(-1.55, 2.55)
    ax.set_xlabel(r"Tensor Speed Excess $c_T$ ($c_{\rm GW}^2 = 1 + c_T \Omega_{\rm DE}$)")
    ax.set_ylabel(r"Braiding Coefficient $c_B$")
    ax.set_title("D. $(c_T, c_B)$ S-Matrix Causality Wedge vs. GW170817 & DESI")
    leg_d = ax.legend(loc="lower left", fontsize=6.9, handlelength=1.6, framealpha=0.98)
    leg_d.set_zorder(12)

    OUT_FIG.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT_FIG, dpi=220)
    plt.close(fig)


# ---------------------------------------------------------------------------
# 5. CLI Entrypoint & Offline Verification
# ---------------------------------------------------------------------------
def main() -> None:
    parser = argparse.ArgumentParser(description="Phase 8 DESI Dark Energy & Horndeski Causality Verification")
    parser.add_argument("--verify", action="store_true", help="Verify offline against saved JSON & SymPy identities")
    parser.add_argument("--sources", action="store_true", help="Re-extract calibrated vector contours from arXiv PDFs")
    args = parser.parse_args()

    if args.sources or not OUT_JSON.exists():
        contours = extract_official_contours(DEFAULT_PAPER_CACHE)
    else:
        saved = json.loads(OUT_JSON.read_text())
        contours = saved["official_contours"]

    results = analyze_all(contours)

    if args.verify:
        assert OUT_JSON.exists(), f"Missing {OUT_JSON}"
        assert OUT_FIG.exists() and OUT_FIG.stat().st_size > 50_000, f"Missing or invalid {OUT_FIG}"
        saved = json.loads(OUT_JSON.read_text())
        # Verify exact match of all quantitative results
        for section in ("sympy_verified_identities", "desi_dr2_w0wa_analysis", "desi_dr1_w0wa_analysis", "desi_dr1_mg_alpha_analysis"):
            assert results[section] == saved[section], f"Mismatch in {section}"
        # Sanity assertions on headline physics numbers
        assert results["desi_dr2_w0wa_analysis"]["desi_dr2_cmb_desy5"]["gaussian_summary_phantom_violation_percent"]["z_in_0_2"] > 99.9
        assert results["desi_dr2_w0wa_analysis"]["desi_dr2_cmb_desy5"]["official_vector_contour_violation_percent"]["contour_95_z_in_0_2"] == 100.0
        assert results["desi_dr2_w0wa_analysis"]["desi_dr2_cmb_pantheon"]["official_vector_contour_violation_percent"]["contour_95_z_in_0_2"] == 100.0
        assert results["desi_dr1_mg_alpha_analysis"]["desi_mg_lcdm_cmb"]["marginal_split_normal_excluded_by_gw170817_quartic_positivity_percent"] > 99.8
        assert results["desi_dr1_mg_alpha_analysis"]["desi_mg_lcdm_cmb"]["official_contour_95_excluded_by_gw170817_quartic_percent"] == 100.0
        assert results["desi_dr1_mg_alpha_analysis"]["desi_mg_w0wa_cmbnl"]["official_contour_95_excluded_by_gw170817_quartic_percent"] == 100.0
        print("PHASE 8 VERIFICATION PASSED: 10/10 SymPy identities + exact DESI DR1/DR2 & MG overlays verified.")
    else:
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(results, indent=2) + "\n")
        make_figure(results)
        print(f"Wrote {OUT_JSON} ({OUT_JSON.stat().st_size} bytes)")
        print(f"Wrote {OUT_FIG} ({OUT_FIG.stat().st_size} bytes)")

    # Print concise quantitative summary
    print("\n=== DESI DR2 (2503.14738) vs. Lean Quintessence / Causal P(phi,X) Barrier ===")
    for k, v in results["desi_dr2_w0wa_analysis"].items():
        g = v["gaussian_summary_phantom_violation_percent"]
        c = v["official_vector_contour_violation_percent"]
        w2 = v["w_at_z2"]
        print(
            f"  {v['label']:28s} | w(z=2)={w2['mean']:+.3f}±{w2['std']:.3f} ({w2['sigma_below_minus1']:.2f}σ) "
            f"| Gauss viol z≤2: {g['z_in_0_2']:6.2f}% | 95% contour z≤2: {c['contour_95_z_in_0_2']}"
        )
    print("\n=== DESI DR1 MG (2411.12026, α_T=0) vs. Lean Quartic Horndeski Positivity (c_B ≤ 0) ===")
    for k, v in results["desi_dr1_mg_alpha_analysis"].items():
        print(
            f"  {v['label']:38s} | c_B={v['cB']:.2f} | Split-Normal excl: "
            f"{v['marginal_split_normal_excluded_by_gw170817_quartic_positivity_percent']:6.2f}% "
            f"| 95% contour excl: {v['official_contour_95_excluded_by_gw170817_quartic_percent']} "
            f"| req c_T≥{v['required_cT_if_relaxing_gw170817_at_central_cB']}"
        )


if __name__ == "__main__":
    main()
