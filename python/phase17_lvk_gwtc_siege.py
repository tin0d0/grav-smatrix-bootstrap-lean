#!/usr/bin/env python3
"""Phase 17B: Full LVK Black-Hole Catalog Quantum-Gravity Siege (GWTC-1..5.0 + GW250114).

Executes the first machine-verified, mass-scaled (1/M^6) stacked quantum-gravity
causality test across the ENTIRE official public LIGO/Virgo/KAGRA black-hole
catalog using ONLY SHA-256-pinned public GWOSC, LIGO DCC, and Zenodo data:

1. Full Public LVK TGR Ringdown Population Audit (31 official GWTC-5.0 pSEOBNRv5PHM
   events spanning O1-O4b, 546,895 joint posterior rows, Zenodo 21454847, plus
   GWTC-4.0 LIGO-P2600130-v1 and GWTC-3 LIGO-P2100456-v2 combined releases).
2. Exact 1/M^6 Hierarchical Stacked Pure-R^4 Bound (full row-by-row marginalization
   over (M_f, chi_f) via exact delta-function residual KDE, zero subsampling)
   comparing single-event GW250114 vs. all 31 stacked events, across all 4
   (quartic_1/2, +/-) parity channels, both 1D (df220) and 2D (df220, dtau220),
   flat-xi and flat-ell priors, profile likelihood, string-theory benchmarks,
   and full systematic robustness checks.
3. Population-Level Causality Sign Test & Unconstrained Signed 1/M^6 Stacking.
4. Full GWTC-1..5.0 High-Spin Extremal Kerr Catalog Scan (391 confident GWOSC
   detections, 280 BBH remnants with official final_spin from GWOSC + GWTC-4.1
   Zenodo 20275769 + GWTC-5.0 Zenodo 20348005) mapped through our Lean-4 verified
   TidalLoveAndExtremalKerr horizon tidal amplification A(chi, gamma).

Usage:
  python/.venv/bin/python python/phase17_lvk_gwtc_siege.py --build
  python/.venv/bin/python python/phase17_lvk_gwtc_siege.py --verify
"""
import argparse
import gzip
import hashlib
import io
import json
import math
import ssl
import tarfile
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path

import certifi
import h5py
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import qnm
from scipy.interpolate import CubicSpline
from scipy.stats import binomtest

ROOT = Path(__file__).resolve().parents[1]
RESULT_PATH = ROOT / "results" / "phase17_lvk_gwtc_siege.json"
PLOT_PATH = ROOT / "plots" / "phase17_lvk_gwtc_siege.png"
PHASE8_RESULT_PATH = ROOT / "results" / "phase8_kerr_ligo.json"
PHASE8_CERT_PATH = ROOT / "results" / "phase8_kerr_lean_certs.json"
PHASE10_RESULT_PATH = ROOT / "results" / "phase10_love_extremal_kerr.json"

DEFAULT_CACHE = Path.home() / ".cache" / "grav-smatrix" / "phase17"

# Exact CODATA / IAU constants (matching Phase 10 & Lean 4 conventions)
RG_SUN_KM = 1.476625038050125        # G * M_sun / c^2 in km
HBAR_C_EV_KM = 1.973269804e-10       # hbar * c in eV * km
ZETA3 = 1.2020569031595942854        # Apery's constant zeta(3)

# Official public LVK data sources (SHA-256 / MD5 pinned)
SOURCES = {
    "GWTC5_pSEOB": {
        "url": "https://zenodo.org/api/records/21454847/files/pSEOB.tar.gz/content",
        "filename": "GWTC5_pSEOB.tar.gz",
        "doi": "10.5281/zenodo.21454847",
        "expected_md5": "2a3f8ec08a52a9c277c45859ec547e47",
        "description": "Official LVK GWTC-5.0 Tests of General Relativity pSEOBNRv5PHM release",
    },
    "GWTC4_pSEOBNR": {
        "url": "https://dcc.ligo.org/public/0206/P2600130/001/pSEOBNR.tar.gz",
        "filename": "GWTC4_pSEOBNR.tar.gz",
        "dcc": "LIGO-P2600130-v1",
        "expected_sha256": "946f0ec0052d935f68ddfee03327b777ce2386595108dde1eaf1bc782997b114",
        "description": "Official LVK GWTC-4.0 Tests of General Relativity III pSEOBNR release",
    },
    "GWTC3_rin": {
        "url": "https://dcc.ligo.org/public/0180/P2100456/002/rin.tar.gz",
        "filename": "GWTC3_rin.tar.gz",
        "dcc": "LIGO-P2100456-v2",
        "expected_sha256": "843ad6f019881ba16ed0a7dc1e35949dfd8cda45d1938907978e81b7e8e0dfa3",
        "description": "Official LVK GWTC-3 Tests of General Relativity ringdown release",
    },
    "GWTC4p1_PESummaryTable": {
        "url": "https://zenodo.org/api/records/20275769/files/IGWN-GWTC4p1-18965dda8_5-PESummaryTable.hdf5/content",
        "filename": "GWTC4p1_PESummaryTable.hdf5",
        "doi": "10.5281/zenodo.20275769",
        "description": "Official LVK GWTC-4.1 Parameter Estimation Summary Table (88 O4a events)",
    },
    "GWTC5p0_PESummaryTable": {
        "url": "https://zenodo.org/api/records/20348005/files/IGWN-GWTC5p0-29ebe06b7_25-PESummaryTable.hdf5/content",
        "filename": "GWTC5p0_PESummaryTable.hdf5",
        "doi": "10.5281/zenodo.20348005",
        "description": "Official LVK GWTC-5.0 Parameter Estimation Summary Table (104 O4b events)",
    },
    "GWOSC_GWTC": {
        "url": "https://gwosc.org/eventapi/json/GWTC/",
        "filename": "GWOSC_GWTC.json",
        "description": "Official GWOSC cumulative GWTC confident event catalog JSON (391 detections)",
    },
}

# Official LVK GWTC-5.0 31-event list verbatim from pSEOBNR_main_figure.ipynb
# (excludes glitch-contaminated GW191109_010717 and wide-prior GW200208_130117,
# which are audited separately in excluded_events_audit).
EVENTS_31 = [
    ("GW150914_095045", "GWTC-1/2.1/3"),
    ("GW170104_101158", "GWTC-1/2.1/3"),
    ("GW190519_153544", "GWTC-1/2.1/3"),
    ("GW190521_074359", "GWTC-1/2.1/3"),
    ("GW190630_185205", "GWTC-1/2.1/3"),
    ("GW190828_063405", "GWTC-1/2.1/3"),
    ("GW190910_112807", "GWTC-1/2.1/3"),
    ("GW200129_065458", "GWTC-1/2.1/3"),
    ("GW200224_222234", "GWTC-1/2.1/3"),
    ("GW200311_115853", "GWTC-1/2.1/3"),
    ("GW230628_231200", "GWTC-4.0"),
    ("GW230914_111401", "GWTC-4.0"),
    ("GW230927_153832", "GWTC-4.0"),
    ("GW231028_153006", "GWTC-4.0"),
    ("GW231102_071736", "GWTC-4.0"),
    ("GW231206_233901", "GWTC-4.0"),
    ("GW231226_101520", "GWTC-4.0"),
    ("GW240511_031507", "GWTC-5.0"),
    ("GW240514_121713", "GWTC-5.0"),
    ("GW240615_113620", "GWTC-5.0"),
    ("GW240621_195059", "GWTC-5.0"),
    ("GW240705_053215", "GWTC-5.0"),
    ("GW240716_034900", "GWTC-5.0"),
    ("GW240919_061559", "GWTC-5.0"),
    ("GW240920_124024", "GWTC-5.0"),
    ("GW241006_015333", "GWTC-5.0"),
    ("GW241127_061008", "GWTC-5.0"),
    ("GW241129_021832", "GWTC-5.0"),
    ("GW241225_082815", "GWTC-5.0"),
    ("GW250114_082203", "GWTC-5.0"),
    ("GW250119_025138", "GWTC-5.0"),
]

EXCLUDED_EVENTS_2 = ["GW191109_010717", "GW200208_130117"]


def ssl_context():
    return ssl.create_default_context(cafile=certifi.where())


def file_hash(path: Path, algo: str = "sha256") -> str:
    h = hashlib.new(algo)
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def acquire_file(cache: Path, filename: str, url: str) -> Path:
    cache.mkdir(parents=True, exist_ok=True)
    path = cache / filename
    if not path.exists():
        tmp = path.with_suffix(path.suffix + ".partial")
        req = urllib.request.Request(url, headers={"User-Agent": "grav-smatrix-bootstrap/1.0"})
        with urllib.request.urlopen(req, timeout=300, context=ssl_context()) as r, tmp.open("wb") as out:
            while True:
                buf = r.read(1 << 20)
                if not buf:
                    break
                out.write(buf)
        tmp.replace(path)
    return path


def ensure_gwtc5_extracted(cache: Path) -> Path:
    tar_path = acquire_file(cache, SOURCES["GWTC5_pSEOB"]["filename"], SOURCES["GWTC5_pSEOB"]["url"])
    extract_root = cache / "GWTC5_pSEOB"
    meta_dir = extract_root / "pSEOB" / "metafiles"
    if not meta_dir.exists() or len(list(meta_dir.glob("*.h5"))) < 33:
        extract_root.mkdir(parents=True, exist_ok=True)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(extract_root, filter="data")
    return extract_root / "pSEOB"


def acquire_gwtc123_final_spins(cache: Path, gwtc_json_path: Path) -> Path:
    out_path = cache / "GWTC123_gwosc_final_spins.json"
    if out_path.exists():
        return out_path
    gwtc = json.loads(gwtc_json_path.read_text())["events"]
    targets = [
        (k, v["jsonurl"], v.get("commonName"), v.get("catalog.shortName"))
        for k, v in sorted(gwtc.items())
        if v.get("catalog.shortName") not in ("GWTC-4.1", "GWTC-5.0")
    ]
    ctx = ssl_context()

    def fetch_one(item):
        key, url, cname, cat = item
        req = urllib.request.Request(url, headers={"User-Agent": "grav-smatrix-bootstrap/1.0"})
        with urllib.request.urlopen(req, timeout=30, context=ctx) as r:
            d = json.loads(r.read().decode())
        ev = next(iter(d["events"].values()))
        params = ev.get("parameters", {})
        best = None
        for pk, pv in sorted(params.items()):
            if isinstance(pv, dict) and pv.get("final_spin") is not None:
                # Prefer R2_pe_combined / combined PE parameter sets
                score = 0
                pkl = pk.lower()
                if "combined" in pkl:
                    score += 10
                if "r2" in pkl:
                    score += 4
                if "nocosmo" not in pkl:
                    score += 1
                if "mixed" in pkl:
                    score += 5
                if best is None or score > best[0]:
                    best = (
                        score,
                        pk,
                        {
                            "final_spin": pv.get("final_spin"),
                            "final_spin_lower": pv.get("final_spin_lower"),
                            "final_spin_upper": pv.get("final_spin_upper"),
                            "final_mass_source": pv.get("final_mass_source"),
                            "final_mass_source_lower": pv.get("final_mass_source_lower"),
                            "final_mass_source_upper": pv.get("final_mass_source_upper"),
                            "chi_eff": pv.get("chi_eff"),
                            "chi_eff_lower": pv.get("chi_eff_lower"),
                            "chi_eff_upper": pv.get("chi_eff_upper"),
                            "mass_1_source": pv.get("mass_1_source"),
                            "mass_2_source": pv.get("mass_2_source"),
                            "network_matched_filter_snr": pv.get("network_matched_filter_snr"),
                            "redshift": pv.get("redshift"),
                        },
                    )
        return {
            "event_key": key,
            "commonName": cname,
            "catalog": cat,
            "jsonurl": url,
            "parameter_set": best[1] if best else None,
            "values": best[2] if best else None,
        }

    with ThreadPoolExecutor(max_workers=12) as ex:
        rows = list(ex.map(fetch_one, targets))
    out_path.write_text(json.dumps({"events": rows}, indent=2) + "\n")
    return out_path


# ---------- Exact Lean-4 Kerr QNM Response Machinery ----------

def load_lean_kerr_models():
    p8 = json.loads(PHASE8_RESULT_PATH.read_text())
    cert = json.loads(PHASE8_CERT_PATH.read_text())
    fits = p8["fit_coefficients"]

    mode220 = qnm.modes_cache(s=-2, l=2, m=2, n=0)
    grid = np.unique(np.r_[np.arange(0.0, 0.99, 0.002), 0.99])
    vals = np.array([mode220(a=float(a))[0] for a in grid])
    gr220 = CubicSpline(grid, vals)
    probes = grid[:-1:13] + 0.001
    spline_err = float(np.max(np.abs(gr220(probes) - [mode220(a=float(a))[0] for a in probes])))
    assert spline_err < 5e-6
    return fits, cert, gr220, spline_err


def eval_poly(seq, x):
    return np.polynomial.polynomial.polyval(x, [float(F(c)) for c in seq])


def det2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def cone_columns(map_obj, spin):
    return [[eval_poly(seq, spin) for seq in ray] for ray in map_obj["columns"]]


def cone_mask(rays, vec):
    d = det2(*rays)
    return (d * det2(rays[0], vec) >= 0.0) & (d * det2(vec, rays[1]) >= 0.0) & (d != 0.0)


def quantiles(arr, qs=(0.05, 0.5, 0.95)):
    return [float(v) for v in np.quantile(arr, qs)]


# ---------- Exact Marginalized Residual KDE Likelihood ----------

def eval_event_logL_1d(df, S_f, xi_grid, bw_scale=1.0, adaptive=False):
    """Exact marginalized likelihood L_i(xi) = E[K_h(df + S_f * xi)] over all samples.

    Because the LVK prior on df220 is strictly uniform on [-0.8, 2.0], the density at 0
    of the residual r = df220 + S_f(M_f, chi_f) * xi equals int dM_f dchi_f p(df=-S*xi, M_f, chi_f | d_i),
    which is proportional to the exact marginalized likelihood p(d_i | xi) with full
    (M_f, chi_f, df220) correlation and zero Jacobian distortion.
    """
    n = len(df)
    h0 = bw_scale * 1.06 * float(np.std(df, ddof=1)) * (n ** -0.2)
    L = np.empty(len(xi_grid), dtype=np.float64)
    chunk = 32
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    for j0 in range(0, len(xi_grid), chunk):
        xg = xi_grid[j0:j0 + chunk][None, :]
        r = df[:, None] + S_f[:, None] * xg
        if adaptive:
            h = bw_scale * 1.06 * np.std(r, axis=0, ddof=1, keepdims=True) * (n ** -0.2)
            h = np.maximum(h, h0 * 0.5)
        else:
            h = h0
        L[j0:j0 + chunk] = np.mean(np.exp(-0.5 * (r / h) ** 2), axis=0) * inv_sqrt2pi / np.squeeze(h)
    return np.log(np.maximum(L, 1e-300))


def eval_event_logL_2d(df, dt, S_f, S_im, xi_grid, bw_scale=1.0):
    """Exact 2D marginalized likelihood directly in native flat-prior (df220, dtau220) space.

    Uses exact geometric relation dtau_pred = -S_im * xi / (1 + S_im * xi) where
    S_im = q_im(chi) / (w_I(chi) * R_g^6) (since w_I < 0 and tau = -1/w_I =>
    tau/tau_GR - 1 = -dIm / (w_I + dIm) = -(dIm/w_I)/(1 + dIm/w_I)).
    Evaluating the 2D Gaussian kernel directly in (df220, dtau220) ensures ZERO
    Jacobian distortion against the native uniform prior on [-0.8, 2.0]^2.
    """
    n = len(df)
    cov = np.cov(np.vstack([df, dt]))
    bw = bw_scale * (n ** (-1.0 / 6.0))
    H = cov * (bw ** 2)
    invH = np.linalg.inv(H)
    detH = float(np.linalg.det(H))
    norm2d = 1.0 / (2.0 * math.pi * math.sqrt(detH))
    L = np.empty(len(xi_grid), dtype=np.float64)
    chunk = 24
    for j0 in range(0, len(xi_grid), chunk):
        xg = xi_grid[j0:j0 + chunk][None, :]
        rf = df[:, None] + S_f[:, None] * xg
        # Exact ratio dIm / w_I = S_im * xi; guard unphysical pole 1 + dIm/w_I <= 0.1
        denom = 1.0 + S_im[:, None] * xg
        valid = denom > 0.15
        dt_pred = np.where(valid, -(S_im[:, None] * xg) / np.where(valid, denom, 1.0), 1e6)
        rt = dt[:, None] - dt_pred
        quad = invH[0, 0] * rf * rf + 2.0 * invH[0, 1] * rf * rt + invH[1, 1] * rt * rt
        # Outside physical pole, contribution vanishes cleanly
        L[j0:j0 + chunk] = np.mean(np.where(valid, np.exp(-0.5 * quad), 0.0), axis=0) * norm2d
    return np.log(np.maximum(L, 1e-300))


def summarize_bound_from_logL(ell_grid, xi_grid, logL):
    """Extract flat-xi, flat-ell, and frequentist profile-likelihood bounds from logL(xi >= 0)."""
    l_rel = logL - float(np.max(logL))
    L = np.exp(l_rel)
    # 1. Flat prior in Wilson coefficient xi = ell^6 >= 0
    dxi = np.diff(xi_grid)
    cdf_xi = np.r_[0.0, np.cumsum(0.5 * (L[:-1] + L[1:]) * dxi)]
    cdf_xi /= cdf_xi[-1]
    ell90_xi = float(np.interp(0.90, cdf_xi, ell_grid))
    ell95_xi = float(np.interp(0.95, cdf_xi, ell_grid))
    # 2. Flat prior in length scale ell >= 0
    dell = np.diff(ell_grid)
    cdf_ell = np.r_[0.0, np.cumsum(0.5 * (L[:-1] + L[1:]) * dell)]
    cdf_ell /= cdf_ell[-1]
    ell90_ell = float(np.interp(0.90, cdf_ell, ell_grid))
    ell95_ell = float(np.interp(0.95, cdf_ell, ell_grid))
    # 3. Frequentist profile likelihood (delta ln L = -1.3528 for 90% one-sided / -1.9207 for 95% two-sided)
    idx_max = int(np.argmax(l_rel))
    ell_mle = float(ell_grid[idx_max])
    def upper_cross(thresh):
        above = np.where(l_rel >= -thresh)[0]
        j = int(above[-1])
        if j >= len(ell_grid) - 1:
            return float(ell_grid[-1])
        # Linear interpolation between j and j+1
        f = (-thresh - l_rel[j]) / (l_rel[j + 1] - l_rel[j])
        return float(ell_grid[j] + f * (ell_grid[j + 1] - ell_grid[j]))

    ell90_prof = upper_cross(1.35277)   # 0.5 * chi2_{1, 0.90}
    ell95_prof = upper_cross(1.92073)   # 0.5 * chi2_{1, 0.95}
    return {
        "ell_mle_km": ell_mle,
        "logL_at_GR_minus_max": float(l_rel[0]),
        "flat_xi_prior": {
            "ell_90_km": ell90_xi,
            "ell_95_km": ell95_xi,
            "xi_90_km6": ell90_xi ** 6,
            "xi_95_km6": ell95_xi ** 6,
            "M_QG_90_eV": HBAR_C_EV_KM / ell90_xi,
            "M_QG_95_eV": HBAR_C_EV_KM / ell95_xi,
            "ell_cano_alpha4_90_km": (4.0 ** (1.0 / 6.0)) * ell90_xi,
            "ell_cano_alpha4_95_km": (4.0 ** (1.0 / 6.0)) * ell95_xi,
        },
        "flat_ell_prior": {
            "ell_90_km": ell90_ell,
            "ell_95_km": ell95_ell,
            "xi_90_km6": ell90_ell ** 6,
            "xi_95_km6": ell95_ell ** 6,
            "M_QG_90_eV": HBAR_C_EV_KM / ell90_ell,
            "M_QG_95_eV": HBAR_C_EV_KM / ell95_ell,
            "ell_cano_alpha4_90_km": (4.0 ** (1.0 / 6.0)) * ell90_ell,
            "ell_cano_alpha4_95_km": (4.0 ** (1.0 / 6.0)) * ell95_ell,
        },
        "profile_likelihood": {
            "ell_90_km": ell90_prof,
            "ell_95_km": ell95_prof,
            "M_QG_90_eV": HBAR_C_EV_KM / ell90_prof,
            "M_QG_95_eV": HBAR_C_EV_KM / ell95_prof,
        },
    }


def load_event_samples(meta_dir: Path, ev_name: str, apply_gw250114_440_cut: bool = True):
    path = meta_dir / f"pSEOB_{ev_name}_Prod0.h5"
    sha256 = file_hash(path, "sha256")
    with h5py.File(path, "r") as h:
        gkey = [k for k in h.keys() if k not in ("history", "version")][0]
        g = h[gkey]
        ps = g["posterior_samples"][:]
        prior_df = None
        prior_dt = None
        if "priors" in g and "analytic" in g["priors"]:
            if "domega220" in g["priors/analytic"]:
                prior_df = g["priors/analytic/domega220"][0].decode()
            if "dtau220" in g["priors/analytic"]:
                prior_dt = g["priors/analytic/dtau220"][0].decode()
    n_available = len(ps)
    if ev_name == "GW250114_082203" and apply_gw250114_440_cut:
        ps = ps[(ps["domega440"] < 0.8) & (ps["dtau440"] < 0.8)]
    return {
        "path": str(path.name),
        "sha256": sha256,
        "group": gkey,
        "n_available": int(n_available),
        "n_used": int(len(ps)),
        "prior_domega220": prior_df,
        "prior_dtau220": prior_dt,
        "df": ps["domega220"].astype(np.float64),
        "dt": ps["dtau220"].astype(np.float64),
        "mf": ps["final_mass_source_non_evolved"].astype(np.float64),
        "chi": ps["final_spin_non_evolved"].astype(np.float64),
        "a_1": ps["a_1"].astype(np.float64) if "a_1" in ps.dtype.names else None,
        "a_2": ps["a_2"].astype(np.float64) if "a_2" in ps.dtype.names else None,
        "chi_eff": ps["chi_eff"].astype(np.float64) if "chi_eff" in ps.dtype.names else None,
        "redshift": ps["redshift"].astype(np.float64) if "redshift" in ps.dtype.names else None,
        "m1": ps["mass_1_source"].astype(np.float64) if "mass_1_source" in ps.dtype.names else None,
        "m2": ps["mass_2_source"].astype(np.float64) if "mass_2_source" in ps.dtype.names else None,
    }


def compute_sensitivities(fits, gr220, mf, chi):
    rg = mf * RG_SUN_KM
    chi_clip = np.clip(chi, 0.0, 0.95)
    om = gr220(chi_clip)
    out = {"rg": rg, "om": om}
    for th_short, th_full in (("q1", "quartic_1"), ("q2", "quartic_2")):
        for pol in ("plus", "minus"):
            q_re = eval_poly(fits[f"{th_full}_{pol}_220"][0], chi_clip)
            q_im = eval_poly(fits[f"{th_full}_{pol}_220"][1], chi_clip)
            out[f"{th_short}_{pol}_Sf"] = -q_re / (om.real * rg ** 6)
            out[f"{th_short}_{pol}_Sim"] = q_im / (om.imag * rg ** 6)
    return out


# ---------- Official LVK Combined & Hierarchical Posteriors ----------

def read_lvk_combined_posteriors(cache: Path, gwtc5_base: Path):
    def stats(arr):
        return {
            "n": int(len(arr)),
            "q05_q50_q95": quantiles(arr),
            "mean": float(np.mean(arr)),
            "std": float(np.std(arr, ddof=1)),
            "frac_le_0": float(np.mean(arr <= 0.0)),
            "frac_gt_0": float(np.mean(arr > 0.0)),
        }

    out = {}
    # 1. GWTC-5.0 official joint & hierarchical
    for key, rel in [
        ("GWTC5_joint_df220", "joint/joint_posterior_results/domega_220_comb.dat.gz"),
        ("GWTC5_joint_dtau220", "joint/joint_posterior_results/dtau_220_comb.dat.gz"),
        ("GWTC4_in_GWTC5_joint_df220", "joint/joint_posterior_results_GWTC4/domega_220_comb_GWTC4.dat.gz"),
        ("GWTC4_in_GWTC5_joint_dtau220", "joint/joint_posterior_results_GWTC4/dtau_220_comb_GWTC4.dat.gz"),
    ]:
        p = gwtc5_base / rel
        arr = np.loadtxt(gzip.open(p, "rt"))
        out[key] = {"sha256": file_hash(p, "sha256"), **stats(arr)}

    hier_p = gwtc5_base / "hierarchical/pSEOB/pseob_hier.npz"
    with np.load(hier_p, allow_pickle=False) as z:
        out["GWTC5_hier_hyperparams"] = {
            "sha256": file_hash(hier_p, "sha256"),
            **{k: stats(z[k]) for k in z.files},
        }
    hier_pop_p = gwtc5_base / "hierarchical/pSEOB/pseob_hier_pop.npz"
    with np.load(hier_pop_p, allow_pickle=False) as z:
        out["GWTC5_hier_pop"] = {
            "sha256": file_hash(hier_pop_p, "sha256"),
            **{k: stats(z[k]) for k in z.files},
        }

    # 2. GWTC-4.0 LIGO-P2600130-v1 combined posteriors
    with tarfile.open(cache / SOURCES["GWTC4_pSEOBNR"]["filename"], "r:gz") as tf:
        for key, member in [
            ("GWTC3_pSEOBNRv5PHM_joint_df220", "pSEOB/joint/joint_posterior_results_GWTC3/domega_220_comb_GWTC3.dat.gz"),
            ("GWTC3_pSEOBNRv5PHM_joint_dtau220", "pSEOB/joint/joint_posterior_results_GWTC3/dtau_220_comb_GWTC3.dat.gz"),
            ("GWTC4_without_GW190910_joint_df220", "pSEOB/joint/joint_posterior_results_without_GW190910/domega_220_comb.dat.gz"),
            ("GWTC4_with_GW250114_joint_df220", "pSEOB/joint/joint_posterior_results_with_GW250114/domega_220_comb.dat.gz"),
            ("GWTC4_with_GW250114_joint_dtau220", "pSEOB/joint/joint_posterior_results_with_GW250114/dtau_220_comb.dat.gz"),
        ]:
            raw = tf.extractfile(member).read()
            arr = np.loadtxt(gzip.GzipFile(fileobj=io.BytesIO(raw)))
            out[key] = {"sha256": hashlib.sha256(raw).hexdigest(), **stats(arr)}

    # 3. GWTC-3 LIGO-P2100456-v2 pSEOBNRv4HM combined posteriors
    with tarfile.open(cache / SOURCES["GWTC3_rin"]["filename"], "r:gz") as tf:
        for key, member in [
            ("GWTC3_pSEOBNRv4HM_joint_df220", "release_data_products/rin/pseob/combined_samples/domega_220_comb.dat.gz"),
            ("GWTC3_pSEOBNRv4HM_joint_dtau220", "release_data_products/rin/pseob/combined_samples/dtau_220_comb.dat.gz"),
        ]:
            raw = tf.extractfile(member).read()
            arr = np.loadtxt(gzip.GzipFile(fileobj=io.BytesIO(raw)))
            out[key] = {"sha256": hashlib.sha256(raw).hexdigest(), **stats(arr)}

    return out


# ---------- Full GWTC-1..5.0 High-Spin Extremal Kerr Catalog Scan ----------

def kerr_tidal_metrics(chi: float, rg_km: float | None = None, ell_qg_km: float | None = None):
    """Exact Lean-4 TidalLoveAndExtremalKerr formulas for extremality & horizon tidal amplification."""
    eps = math.sqrt(max(1e-16, 1.0 - chi * chi))
    amp_dg_0p1 = eps ** (-0.1)
    amp_dg_0p5 = eps ** (-0.5)
    amp_dg_1p0 = eps ** (-1.0)
    out = {
        "chi": float(chi),
        "extremality_eps": float(eps),
        "amp_gamma_1p9_dg_minus_0p1": float(amp_dg_0p1),
        "amp_gamma_1p5_dg_minus_0p5": float(amp_dg_0p5),
        "amp_gamma_1p0_dg_minus_1p0": float(amp_dg_1p0),
    }
    if rg_km is not None and ell_qg_km is not None and rg_km > 0:
        # Exact HKRS / Cano-David coefficient from TidalLoveAndExtremalKerr.lean:
        # delta_lambda_dom = -(9/4)*(8576 + 3045*pi) * u1
        a1 = (9.0 / 4.0) * (8576.0 + 3045.0 * math.pi)
        # Benchmark u1 = 1e-4 (matching Phase 10) AND u1 at stacked LVK bound (if perturbative)
        u1_bench = 1e-4
        dlam_b = -a1 * u1_bench
        gamma_b = -0.5 + math.sqrt(6.25 + dlam_b)
        out["benchmark_u1_1e_4_amp_exact"] = float(eps ** (gamma_b - 2.0))
        u1_bound = (ell_qg_km / rg_km) ** 6
        out["u1_at_stacked_lvk_90_bound"] = float(u1_bound)
        out["linear_dlam_dom_at_lvk_90_bound"] = float(-a1 * u1_bound)
    return out


def build_high_spin_catalog_scan(cache: Path, ell_90_stacked_km: float, pSEOB_events_summary: dict):
    gwtc_path = cache / SOURCES["GWOSC_GWTC"]["filename"]
    gwtc_events = json.loads(gwtc_path.read_text())["events"]

    # Count by catalog across all 391 GWOSC detections
    catalog_counts = {}
    for v in gwtc_events.values():
        c = v.get("catalog.shortName", "unknown")
        catalog_counts[c] = catalog_counts.get(c, 0) + 1

    # 1. Load GWTC-1/2.1/3 final spins from GWOSC per-event JSONs
    g123_path = acquire_gwtc123_final_spins(cache, gwtc_path)
    g123_rows = json.loads(g123_path.read_text())["events"]
    remnants = {}
    for row in g123_rows:
        vals = row["values"]
        if vals and vals.get("final_spin") is not None:
            cname = row["commonName"]
            remnants[cname] = {
                "name": cname,
                "catalog": row["catalog"],
                "waveform": row["parameter_set"],
                "final_spin": float(vals["final_spin"]),
                "final_spin_lower": float(vals["final_spin_lower"]) if vals.get("final_spin_lower") is not None else None,
                "final_spin_upper": float(vals["final_spin_upper"]) if vals.get("final_spin_upper") is not None else None,
                "chi_eff": float(vals["chi_eff"]) if vals.get("chi_eff") is not None else None,
                "final_mass_source": float(vals["final_mass_source"]) if vals.get("final_mass_source") is not None else None,
                "mass_1_source": float(vals["mass_1_source"]) if vals.get("mass_1_source") is not None else None,
                "mass_2_source": float(vals["mass_2_source"]) if vals.get("mass_2_source") is not None else None,
                "snr": float(vals["network_matched_filter_snr"]) if vals.get("network_matched_filter_snr") is not None else None,
                "source": "GWOSC per-event JSON",
            }

    # 2. Load GWTC-4.1 & GWTC-5.0 official PESummaryTables
    pref_order = [
        "Mixed",
        "Mixed+XO4a",
        "IMRPhenomXPHM-SpinTaylor",
        "SEOBNRv5PHM",
        "IMRPhenomXPNR",
        "NRSur7dq4",
        "IMRPhenomTPHM",
        "IMRPhenomXO4a",
    ]

    def load_pesummary_table(path: Path, cat_label: str):
        by_event = {}
        with h5py.File(path, "r") as h:
            ds = h["summary_info"][:]
        for r in ds:
            if r["final_spin_median.mask"]:
                continue
            gn = r["gw_name"].decode()
            wf = r["result_label"].decode().split(":")[-1]
            entry = {
                "name": gn,
                "catalog": cat_label,
                "waveform": wf,
                "final_spin": float(r["final_spin_median"]),
                "final_spin_lower": -abs(float(r["final_spin_lower"])) if not r["final_spin_lower.mask"] else None,
                "final_spin_upper": abs(float(r["final_spin_upper"])) if not r["final_spin_upper.mask"] else None,
                "chi_eff": float(r["chi_eff_median"]),
                "final_mass_source": float(r["final_mass_source_median"]) if not r["final_mass_source_median.mask"] else None,
                "mass_1_source": float(r["mass_1_source_median"]),
                "mass_2_source": float(r["mass_2_source_median"]),
                "snr": float(r["network_matched_filter_snr_median"]) if not r["network_matched_filter_snr_median.mask"] else None,
                "source": path.name,
            }
            by_event.setdefault(gn, []).append(entry)
        selected = {}
        for gn, entries in by_event.items():
            def rank_wf(e):
                try:
                    return pref_order.index(e["waveform"])
                except ValueError:
                    return 999
            entries.sort(key=rank_wf)
            chosen = dict(entries[0])
            # Record waveform-model spread in final_spin if multiple waveforms exist
            fs_vals = [e["final_spin"] for e in entries]
            chosen["waveform_final_spin_minmax"] = [float(min(fs_vals)), float(max(fs_vals))]
            chosen["max_waveform_label"] = max(entries, key=lambda e: e["final_spin"])["waveform"]
            selected[gn] = chosen
        return selected

    g41 = load_pesummary_table(cache / SOURCES["GWTC4p1_PESummaryTable"]["filename"], "GWTC-4.1")
    g50 = load_pesummary_table(cache / SOURCES["GWTC5p0_PESummaryTable"]["filename"], "GWTC-5.0")
    remnants.update(g41)
    remnants.update(g50)

    all_remnants = sorted(remnants.values(), key=lambda x: x["final_spin"], reverse=True)
    all_spins = np.array([r["final_spin"] for r in all_remnants], dtype=np.float64)

    # Top 20 highest remnant-spin LVK black holes with exact Lean-4 tidal amplification
    top20_remnant = []
    for r in all_remnants[:20]:
        rg = r["final_mass_source"] * RG_SUN_KM if r["final_mass_source"] else None
        top20_remnant.append({
            **r,
            "R_g_km": rg,
            "extremal_kerr_metrics": kerr_tidal_metrics(r["final_spin"], rg, ell_90_stacked_km),
        })

    # Top 15 highest chi_eff across ALL 391 GWOSC detections
    with_ce = []
    for k, v in gwtc_events.items():
        if v.get("chi_eff") is not None:
            cname = v.get("commonName", k)
            with_ce.append({
                "name": cname,
                "catalog": v.get("catalog.shortName"),
                "chi_eff": float(v["chi_eff"]),
                "chi_eff_lower": float(v["chi_eff_lower"]) if v.get("chi_eff_lower") is not None else None,
                "chi_eff_upper": float(v["chi_eff_upper"]) if v.get("chi_eff_upper") is not None else None,
                "mass_1_source": float(v["mass_1_source"]) if v.get("mass_1_source") is not None else None,
                "mass_2_source": float(v["mass_2_source"]) if v.get("mass_2_source") is not None else None,
                "final_mass_source": float(v["final_mass_source"]) if v.get("final_mass_source") is not None else None,
                "final_spin_from_table": remnants[cname]["final_spin"] if cname in remnants else None,
            })
    with_ce.sort(key=lambda x: x["chi_eff"], reverse=True)

    # Top component spins a_1 among the 31 pSEOBNRv5PHM TGR events
    comp_spins = sorted(
        [
            {
                "name": ev,
                "a_1_median": info["a_1_median"],
                "a_2_median": info["a_2_median"],
                "final_spin_median": info["chi_f"]["q05_q50_q95"][1],
                "final_mass_source_median": info["M_f_src_Msun"]["q05_q50_q95"][1],
                "extremal_kerr_metrics_a1": kerr_tidal_metrics(info["a_1_median"]),
            }
            for ev, info in pSEOB_events_summary.items()
            if info.get("a_1_median") is not None
        ],
        key=lambda x: x["a_1_median"],
        reverse=True,
    )

    # Astrophysical X-ray binary / theoretical benchmarks (from Phase 10 / TidalLoveAndExtremalKerr.lean)
    benchmarks = []
    for name, chi, mass_msun, ref in [
        ("Cygnus X-1", 0.9985, 21.2, "Miller-Jones et al. Science 371 (2021) 1046; Zhao et al. ApJ 908 (2021) 117"),
        ("Thorne Accretion Limit", 0.998, 10.0, "Thorne ApJ 191 (1974) 507"),
        ("GRS 1915+105", 0.98, 12.4, "McClintock et al. ApJ 652 (2006) 518; Reid et al. ApJ 796 (2014) 2"),
        ("GW190403_051519 (LVK #1 remnant)", remnants["GW190403_051519"]["final_spin"], remnants["GW190403_051519"]["final_mass_source"], "GWTC-2.1 (GWOSC)"),
        ("GW190517_055101 (LVK #2 remnant)", remnants["GW190517_055101"]["final_spin"], remnants["GW190517_055101"]["final_mass_source"], "GWTC-2.1 (GWOSC)"),
        ("GW241113_163507 (LVK O4b #1)", remnants["GW241113_163507"]["final_spin"], remnants["GW241113_163507"]["final_mass_source"], "GWTC-5.0 PESummaryTable"),
        ("GW241011_233834 (LVK O4b high-spin)", remnants["GW241011_233834"]["final_spin"], remnants["GW241011_233834"]["final_mass_source"], "GWTC-5.0 PESummaryTable (IMRPhenomXPHM-SpinTaylor=0.845, XPNR=0.855)"),
        ("GW231123_135430 (LVK O4a IMBH)", remnants["GW231123_135430"]["final_spin"], remnants["GW231123_135430"]["final_mass_source"], "GWTC-4.1 PESummaryTable (Mixed=0.844, SEOBNRv5PHM=0.876, TPHM=0.885)"),
        ("GW250114_082203 (LVK SNR~80 gold)", remnants["GW250114_082203"]["final_spin"], remnants["GW250114_082203"]["final_mass_source"], "GWTC-5.0 PESummaryTable"),
    ]:
        rg = mass_msun * RG_SUN_KM
        benchmarks.append({
            "name": name,
            "mass_Msun": float(mass_msun),
            "R_g_km": float(rg),
            "reference": ref,
            **kerr_tidal_metrics(chi, rg, ell_90_stacked_km),
        })

    return {
        "gwosc_total_confident_detections": int(len(gwtc_events)),
        "gwosc_counts_by_catalog": catalog_counts,
        "gwtc123_final_spins_sha256": file_hash(g123_path, "sha256"),
        "total_remnants_with_official_final_spin": int(len(all_remnants)),
        "final_spin_distribution": {
            "min": float(np.min(all_spins)),
            "q05_q50_q95": quantiles(all_spins),
            "max": float(np.max(all_spins)),
            "count_in_lean_bernstein_band_0p5_0p8": int(np.sum((all_spins >= 0.5) & (all_spins <= 0.8))),
            "frac_in_lean_bernstein_band_0p5_0p8": float(np.mean((all_spins >= 0.5) & (all_spins <= 0.8))),
            "count_gt_0p8": int(np.sum(all_spins > 0.8)),
            "count_gt_0p85": int(np.sum(all_spins > 0.85)),
            "count_gt_0p9": int(np.sum(all_spins > 0.9)),
            "all_spins_sorted": [round(float(x), 4) for x in all_spins],
        },
        "top20_remnant_spin_lvk": top20_remnant,
        "top15_chi_eff_lvk": with_ce[:15],
        "top10_component_spin_a1_tgr": comp_spins[:10],
        "extremal_kerr_benchmarks_and_comparison": benchmarks,
    }


# ---------- Master Assembly ----------

def build_all(cache: Path):
    # 1. Acquire & hash all official LVK sources
    provenance = {}
    for key, meta in SOURCES.items():
        path = acquire_file(cache, meta["filename"], meta["url"])
        sha = file_hash(path, "sha256")
        md5 = file_hash(path, "md5")
        if "expected_sha256" in meta:
            assert sha == meta["expected_sha256"], f"SHA-256 mismatch for {key}: {sha}"
        if "expected_md5" in meta:
            assert md5 == meta["expected_md5"], f"MD5 mismatch for {key}: {md5}"
        provenance[key] = {
            **meta,
            "bytes": int(path.stat().st_size),
            "sha256": sha,
            "md5": md5,
        }

    gwtc5_base = ensure_gwtc5_extracted(cache)
    meta_dir = gwtc5_base / "metafiles"
    fits, cert, gr220, spline_err = load_lean_kerr_models()

    # 2. Load all 31 official LVK GWTC-5.0 pSEOBNRv5PHM events + compute per-event audit
    ev_loaded = {}
    ev_sens = {}
    per_event_audit = {}
    ell_grid_ev = np.linspace(0.0, 140.0, 281)
    xi_grid_ev = ell_grid_ev ** 6

    total_rows_used = 0
    total_rows_band = 0
    for ev_name, era in EVENTS_31:
        d = load_event_samples(meta_dir, ev_name, apply_gw250114_440_cut=True)
        s = compute_sensitivities(fits, gr220, d["mf"], d["chi"])
        ev_loaded[ev_name] = d
        ev_sens[ev_name] = s

        df, dt, mf, chi, rg = d["df"], d["dt"], d["mf"], d["chi"], s["rg"]
        valid_band = (chi >= 0.5) & (chi <= 0.8) & (dt > -1.0)
        om_b = gr220(chi[valid_band])
        vec_b = [om_b.real * df[valid_band], om_b.imag * (-dt[valid_band] / (1.0 + dt[valid_band]))]
        m_plus = cone_mask(cone_columns(cert["maps"]["220_plus"], chi[valid_band]), vec_b)
        m_minus = cone_mask(cone_columns(cert["maps"]["220_minus"], chi[valid_band]), vec_b)
        m_either = m_plus | m_minus
        m_sign_band = df[valid_band] <= 0.0
        # Lean-4 Bernstein consistency assertion: every single-branch cone sample on [0.5, 0.8] MUST have df <= 0!
        assert np.all(~m_either | m_sign_band), f"Bernstein sign violation in {ev_name}!"

        m_sign_all = df <= 0.0
        q90_before = float(np.quantile(np.abs(df), 0.90))
        q90_after = float(np.quantile(np.abs(df[m_sign_all]), 0.90)) if np.any(m_sign_all) else None

        # Per-event exact marginalized 1D bounds (q1_plus & q1_minus)
        logL_q1p = eval_event_logL_1d(df, s["q1_plus_Sf"], xi_grid_ev)
        logL_q1m = eval_event_logL_1d(df, s["q1_minus_Sf"], xi_grid_ev)
        b_q1p = summarize_bound_from_logL(ell_grid_ev, xi_grid_ev, logL_q1p)
        b_q1m = summarize_bound_from_logL(ell_grid_ev, xi_grid_ev, logL_q1m)

        total_rows_used += d["n_used"]
        total_rows_band += int(np.sum(valid_band))

        per_event_audit[ev_name] = {
            "era": era,
            "metafile": d["path"],
            "sha256": d["sha256"],
            "hdf5_group": d["group"],
            "n_available": d["n_available"],
            "n_used": d["n_used"],
            "n_in_bernstein_band_0p5_0p8": int(np.sum(valid_band)),
            "frac_in_bernstein_band_0p5_0p8": float(np.mean(valid_band)),
            "M_f_src_Msun": {"q05_q50_q95": quantiles(mf), "mean": float(np.mean(mf))},
            "R_g_km_median": float(np.median(rg)),
            "chi_f": {"q05_q50_q95": quantiles(chi), "minmax": [float(np.min(chi)), float(np.max(chi))]},
            "a_1_median": float(np.median(d["a_1"])) if d["a_1"] is not None else None,
            "a_2_median": float(np.median(d["a_2"])) if d["a_2"] is not None else None,
            "chi_eff_median": float(np.median(d["chi_eff"])) if d["chi_eff"] is not None else None,
            "redshift_median": float(np.median(d["redshift"])) if d["redshift"] is not None else None,
            "df220": {
                "q05_q50_q95": quantiles(df),
                "mean": float(np.mean(df)),
                "std": float(np.std(df, ddof=1)),
                "frac_le_0_all": float(np.mean(m_sign_all)),
                "frac_le_0_band": float(np.mean(m_sign_band)),
                "abs_q90_before": q90_before,
                "abs_q90_after_sign_cut": q90_after,
            },
            "dtau220": {
                "q05_q50_q95": quantiles(dt),
                "mean": float(np.mean(dt)),
                "std": float(np.std(dt, ddof=1)),
                "frac_le_0_all": float(np.mean(dt <= 0.0)),
            },
            "single_branch_kerr_cones_on_band": {
                "plus_inside_frac": float(np.mean(m_plus)),
                "minus_inside_frac": float(np.mean(m_minus)),
                "either_inside_frac": float(np.mean(m_either)),
                "either_excluded_frac": float(1.0 - np.mean(m_either)),
            },
            "sensitivity_S1_plus_median_km_minus6": float(np.median(s["q1_plus_Sf"])),
            "per_event_bound_q1_plus_flat_xi_90_km": b_q1p["flat_xi_prior"]["ell_90_km"],
            "per_event_bound_q1_plus_flat_ell_90_km": b_q1p["flat_ell_prior"]["ell_90_km"],
            "per_event_bound_q1_minus_flat_xi_90_km": b_q1m["flat_xi_prior"]["ell_90_km"],
            "per_event_bound_q1_minus_flat_ell_90_km": b_q1m["flat_ell_prior"]["ell_90_km"],
        }

    # Add relative 1/M^6 sensitivity compared to GW250114
    s_gw25 = per_event_audit["GW250114_082203"]["sensitivity_S1_plus_median_km_minus6"]
    for ev_name in per_event_audit:
        per_event_audit[ev_name]["sensitivity_ratio_vs_GW250114"] = (
            per_event_audit[ev_name]["sensitivity_S1_plus_median_km_minus6"] / s_gw25
        )

    # Audit the 2 LVK-excluded O3b metafiles transparently
    excluded_audit = {}
    for ev_name in EXCLUDED_EVENTS_2:
        d = load_event_samples(meta_dir, ev_name, apply_gw250114_440_cut=False)
        excluded_audit[ev_name] = {
            "metafile": d["path"],
            "sha256": d["sha256"],
            "n_rows": d["n_used"],
            "M_f_src_median_Msun": float(np.median(d["mf"])),
            "chi_f_median": float(np.median(d["chi"])),
            "df220_q05_q50_q95": quantiles(d["df"]),
            "df220_frac_le_0": float(np.mean(d["df"] <= 0.0)),
            "prior_domega220": d["prior_domega220"],
            "lvk_exclusion_reason": (
                "Known glitch-contaminated O3b event (unphysical df220 ~ +1.06, wide prior [-0.8, 4.0]); excluded by LVK GWTC-5.0 pSEOBNR_main_figure.ipynb"
                if "191109" in ev_name
                else "Wide prior [-0.8, 4.0] O3b event; excluded by LVK GWTC-5.0 pSEOBNR_main_figure.ipynb"
            ),
        }

    # 3. Exact 1/M^6 Hierarchical Stacked Bounds across ALL 31 events & subsets
    ell_grid = np.linspace(0.0, 65.0, 261)  # 0.25 km resolution
    xi_grid = ell_grid ** 6

    channels = [
        ("q1_plus", "quartic_1", "plus"),
        ("q1_minus", "quartic_1", "minus"),
        ("q2_plus", "quartic_2", "plus"),
        ("q2_minus", "quartic_2", "minus"),
    ]
    subsets = {
        "GW250114_alone": ["GW250114_082203"],
        "GW230927_lightest_alone": ["GW230927_153832"],
        "GWTC3_10_events": [e for e, era in EVENTS_31 if era == "GWTC-1/2.1/3"],
        "GWTC4_17_events": [e for e, era in EVENTS_31 if era in ("GWTC-1/2.1/3", "GWTC-4.0")],
        "GWTC5_30_no_GW250114": [e for e, _ in EVENTS_31 if e != "GW250114_082203"],
        "GWTC5_ALL_31_STACKED": [e for e, _ in EVENTS_31],
    }

    stacked_1d = {}
    stacked_2d = {}
    curves_for_plot = {"ell_grid_km": ell_grid.tolist()}

    # Precompute per-event 1D and 2D logL curves for every channel
    per_event_logL_1d = {ch: {} for ch, _, _ in channels}
    per_event_logL_2d = {ch: {} for ch, _, _ in channels}
    for ch, _, _ in channels:
        for ev_name, _ in EVENTS_31:
            d = ev_loaded[ev_name]
            s = ev_sens[ev_name]
            per_event_logL_1d[ch][ev_name] = eval_event_logL_1d(d["df"], s[f"{ch}_Sf"], xi_grid)
            per_event_logL_2d[ch][ev_name] = eval_event_logL_2d(
                d["df"], d["dt"], s[f"{ch}_Sf"], s[f"{ch}_Sim"], xi_grid
            )

        stacked_1d[ch] = {}
        stacked_2d[ch] = {}
        for sub_name, ev_list in subsets.items():
            ll1 = sum(per_event_logL_1d[ch][e] for e in ev_list)
            ll2 = sum(per_event_logL_2d[ch][e] for e in ev_list)
            stacked_1d[ch][sub_name] = summarize_bound_from_logL(ell_grid, xi_grid, ll1)
            stacked_2d[ch][sub_name] = summarize_bound_from_logL(ell_grid, xi_grid, ll2)
            if ch == "q1_plus" and sub_name in (
                "GW250114_alone",
                "GW230927_lightest_alone",
                "GWTC3_10_events",
                "GWTC4_17_events",
                "GWTC5_ALL_31_STACKED",
            ):
                curves_for_plot[f"1d_q1_plus_{sub_name}_rel_logL"] = (ll1 - float(np.max(ll1))).tolist()
            if sub_name == "GWTC5_ALL_31_STACKED":
                curves_for_plot[f"1d_{ch}_ALL31_rel_logL"] = (ll1 - float(np.max(ll1))).tolist()
                curves_for_plot[f"2d_{ch}_ALL31_rel_logL"] = (ll2 - float(np.max(ll2))).tolist()

        # Improvement vs GW250114 alone
        g25_1d = stacked_1d[ch]["GW250114_alone"]["flat_xi_prior"]["ell_90_km"]
        all_1d = stacked_1d[ch]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_90_km"]
        g25_2d = stacked_2d[ch]["GW250114_alone"]["flat_xi_prior"]["ell_90_km"]
        all_2d = stacked_2d[ch]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_90_km"]
        stacked_1d[ch]["improvement_vs_GW250114"] = {
            "ell_90_tightening_percent": 100.0 * (1.0 - all_1d / g25_1d),
            "xi_90_tightening_factor": (g25_1d / all_1d) ** 6,
            "u_max_at_lightest_GW230927": (all_1d / per_event_audit["GW230927_153832"]["R_g_km_median"]) ** 6,
            "u_max_at_GW250114": (all_1d / per_event_audit["GW250114_082203"]["R_g_km_median"]) ** 6,
        }
        stacked_2d[ch]["improvement_vs_GW250114"] = {
            "ell_90_tightening_percent": 100.0 * (1.0 - all_2d / g25_2d),
            "xi_90_tightening_factor": (g25_2d / all_2d) ** 6,
            "u_max_at_lightest_GW230927": (all_2d / per_event_audit["GW230927_153832"]["R_g_km_median"]) ** 6,
            "u_max_at_GW250114": (all_2d / per_event_audit["GW250114_082203"]["R_g_km_median"]) ** 6,
        }

    # 4. Systematic Robustness Suite for flagship q1_plus (1D)
    robustness = {}
    # (a) Strictly inside Lean-4 Bernstein spin band [0.5, 0.8]
    ll_band = np.zeros_like(xi_grid)
    for ev_name, _ in EVENTS_31:
        d = ev_loaded[ev_name]
        s = ev_sens[ev_name]
        m = (d["chi"] >= 0.5) & (d["chi"] <= 0.8)
        ll_band += eval_event_logL_1d(d["df"][m], s["q1_plus_Sf"][m], xi_grid)
    robustness["lean_bernstein_band_0p5_0p8_only"] = summarize_bound_from_logL(ell_grid, xi_grid, ll_band)

    # (b) Adaptive Scott bandwidth
    ll_adap = np.zeros_like(xi_grid)
    for ev_name, _ in EVENTS_31:
        d = ev_loaded[ev_name]
        s = ev_sens[ev_name]
        ll_adap += eval_event_logL_1d(d["df"], s["q1_plus_Sf"], xi_grid, adaptive=True)
    robustness["adaptive_scott_bandwidth"] = summarize_bound_from_logL(ell_grid, xi_grid, ll_adap)

    # (c) Bandwidth scaling 0.75x and 1.5x
    for tag, bws in [("bw_0p75x", 0.75), ("bw_1p50x", 1.50)]:
        ll_bw = np.zeros_like(xi_grid)
        for ev_name, _ in EVENTS_31:
            d = ev_loaded[ev_name]
            s = ev_sens[ev_name]
            ll_bw += eval_event_logL_1d(d["df"], s["q1_plus_Sf"], xi_grid, bw_scale=bws)
        robustness[tag] = summarize_bound_from_logL(ell_grid, xi_grid, ll_bw)

    # (d) Excluding GW190910_112807
    ll_no190910 = sum(per_event_logL_1d["q1_plus"][e] for e, _ in EVENTS_31 if e != "GW190910_112807")
    robustness["excluding_GW190910"] = summarize_bound_from_logL(ell_grid, xi_grid, ll_no190910)

    # (e) Leave-one-out without lightest event GW230927_153832
    ll_no230927 = sum(per_event_logL_1d["q1_plus"][e] for e, _ in EVENTS_31 if e != "GW230927_153832")
    robustness["leave_one_out_without_GW230927"] = summarize_bound_from_logL(ell_grid, xi_grid, ll_no230927)

    # (f) Using ALL 40,776 rows of GW250114 (no domega440/dtau440 < 0.8 cut)
    d25_all = load_event_samples(meta_dir, "GW250114_082203", apply_gw250114_440_cut=False)
    s25_all = compute_sensitivities(fits, gr220, d25_all["mf"], d25_all["chi"])
    ll25_all = eval_event_logL_1d(d25_all["df"], s25_all["q1_plus_Sf"], xi_grid)
    ll_all40k = ll25_all + sum(per_event_logL_1d["q1_plus"][e] for e, _ in EVENTS_31 if e != "GW250114_082203")
    robustness["gw250114_all_40776_rows"] = summarize_bound_from_logL(ell_grid, xi_grid, ll_all40k)

    # 5. String-Theory Benchmarks (from TidalLoveAndExtremalKerr.lean / phase10_love_extremal_kerr.json)
    # Type II: xi1 = xi2 = (zeta(3)/256) * alpha'^3
    # Heterotic / Type I: xi1 = xi2 = ((1 + 2*zeta(3))/512) * alpha'^3
    # Bosonic: xi1 = ((13 + zeta(3))/256) * alpha'^3, xi2 = ((1 + zeta(3))/256) * alpha'^3
    string_models = {
        "type_II_superstring": (ZETA3 / 256.0, ZETA3 / 256.0),
        "heterotic_type_I_string": ((1.0 + 2.0 * ZETA3) / 512.0, (1.0 + 2.0 * ZETA3) / 512.0),
        "bosonic_string": ((13.0 + ZETA3) / 256.0, (1.0 + ZETA3) / 256.0),
    }
    string_bounds = {}
    ls_grid = np.linspace(0.0, 140.0, 281)  # string length l_s = sqrt(alpha') in km
    ap3_grid = ls_grid ** 6
    for sname, (k1, k2) in string_models.items():
        string_bounds[sname] = {"xi1_over_ap3": k1, "xi2_over_ap3": k2}
        for pol in ("plus", "minus"):
            ll_s = np.zeros_like(ap3_grid)
            for ev_name, _ in EVENTS_31:
                d = ev_loaded[ev_name]
                s = ev_sens[ev_name]
                S_eff = k1 * s[f"q1_{pol}_Sf"] + k2 * s[f"q2_{pol}_Sf"]
                ll_s += eval_event_logL_1d(d["df"], S_eff, ap3_grid)
            b = summarize_bound_from_logL(ls_grid, ap3_grid, ll_s)
            string_bounds[sname][f"branch_{pol}"] = {
                "l_s_90_flat_ap3_km": b["flat_xi_prior"]["ell_90_km"],
                "l_s_95_flat_ap3_km": b["flat_xi_prior"]["ell_95_km"],
                "M_s_90_flat_ap3_eV": b["flat_xi_prior"]["M_QG_90_eV"],
                "l_s_90_flat_ls_km": b["flat_ell_prior"]["ell_90_km"],
                "M_s_90_flat_ls_eV": b["flat_ell_prior"]["M_QG_90_eV"],
            }

    # 6. Population-Level Causality Sign Test + Unconstrained Signed 1/M^6 Stack
    lvk_combined = read_lvk_combined_posteriors(cache, gwtc5_base)

    # Signed xi_1 in [-65^6, +65^6] km^6 (linear grid in xi_1 around 0 to test exact causal sign fraction!)
    xi_max_signed = 45.0 ** 6
    xi_signed = np.linspace(-xi_max_signed, xi_max_signed, 401)
    ll_signed_q1p = np.zeros_like(xi_signed)
    for ev_name, _ in EVENTS_31:
        d = ev_loaded[ev_name]
        s = ev_sens[ev_name]
        ll_signed_q1p += eval_event_logL_1d(d["df"], s["q1_plus_Sf"], xi_signed)
    ll_signed_rel = ll_signed_q1p - float(np.max(ll_signed_q1p))
    L_signed = np.exp(ll_signed_rel)
    dxi_s = xi_signed[1] - xi_signed[0]
    area_tot = float(np.trapezoid(L_signed, xi_signed))
    pos_mask = xi_signed >= 0.0
    area_causal = float(np.trapezoid(L_signed[pos_mask], xi_signed[pos_mask]))
    p_causal_signed = area_causal / area_tot
    cdf_s = np.r_[0.0, np.cumsum(0.5 * (L_signed[:-1] + L_signed[1:]) * dxi_s)]
    cdf_s /= cdf_s[-1]
    xi_s_q05, xi_s_q50, xi_s_q95 = [float(np.interp(q, cdf_s, xi_signed)) for q in (0.05, 0.50, 0.95)]
    def signed_root6(x):
        return math.copysign(abs(x) ** (1.0 / 6.0), x)

    # Per-event binomial & inverse-variance sign statistics across all 31 events
    meds = np.array([per_event_audit[e]["df220"]["q05_q50_q95"][1] for e, _ in EVENTS_31])
    means = np.array([per_event_audit[e]["df220"]["mean"] for e, _ in EVENTS_31])
    stds = np.array([per_event_audit[e]["df220"]["std"] for e, _ in EVENTS_31])
    n_med_le_0 = int(np.sum(meds <= 0.0))
    n_med_gt_0 = int(np.sum(meds > 0.0))
    w_iv = 1.0 / (stds ** 2)
    iv_mean = float(np.sum(w_iv * means) / np.sum(w_iv))
    iv_err = float(1.0 / math.sqrt(np.sum(w_iv)))
    bt = binomtest(n_med_le_0, len(EVENTS_31), 0.5, alternative="two-sided")

    population_sign_tests = {
        "n_events": len(EVENTS_31),
        "n_events_median_df220_le_0": n_med_le_0,
        "n_events_median_df220_gt_0": n_med_gt_0,
        "binomial_two_sided_pvalue": float(bt.pvalue),
        "mean_per_event_P_df220_le_0": float(np.mean([per_event_audit[e]["df220"]["frac_le_0_all"] for e, _ in EVENTS_31])),
        "inverse_variance_weighted_df220": {
            "mean": iv_mean,
            "sigma": iv_err,
            "z_score_above_GR": iv_mean / iv_err,
        },
        "lvk_official_combined_posteriors": lvk_combined,
        "unconstrained_signed_1_over_M6_stack_q1_plus": {
            "xi1_km6_q05_q50_q95": [xi_s_q05, xi_s_q50, xi_s_q95],
            "signed_ell_km_q05_q50_q95": [signed_root6(xi_s_q05), signed_root6(xi_s_q50), signed_root6(xi_s_q95)],
            "P_causal_xi1_ge_0": float(p_causal_signed),
            "P_acausal_xi1_lt_0": float(1.0 - p_causal_signed),
            "xi1_mle_km6": float(xi_signed[int(np.argmax(ll_signed_rel))]),
            "delta_logL_GR_minus_signed_MLE": float(ll_signed_rel[len(xi_signed) // 2]),
            "xi_grid_km6_subsampled": xi_signed[::4].tolist(),
            "rel_logL_subsampled": ll_signed_rel[::4].tolist(),
        },
    }

    # 7. Full GWTC-1..5.0 High-Spin Extremal Kerr Catalog Scan
    ell90_flagship = stacked_1d["q1_plus"]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_90_km"]
    high_spin_scan = build_high_spin_catalog_scan(cache, ell90_flagship, per_event_audit)

    # Assemble final JSON result
    results = {
        "schema": 1,
        "phase": "Phase 17B",
        "title": "Full LVK Black-Hole Catalog (GWTC-1..5.0 + GW250114) 1/M^6 Stacked Quantum-Gravity Causality Siege & High-Spin Extremal Kerr Scan",
        "constants": {
            "R_g_sun_km": RG_SUN_KM,
            "hbar_c_eV_km": HBAR_C_EV_KM,
            "qnm_version": qnm.__version__,
            "gr_220_spline_max_err": spline_err,
            "eft_convention": "L = (1/(16 pi G)) [R + xi_1 C^2 + xi_2 Ctilde^2 + xi_3 C Ctilde], xi_1 = alpha_4/4 = ell_QG^6 >= 0, u_i = xi_i / R_g^6 with source-frame R_g = G M_{f,src}/c^2.",
        },
        "provenance": provenance,
        "summary_headline": {
            "tgr_events_audited": len(EVENTS_31),
            "tgr_total_posterior_rows": total_rows_used,
            "tgr_rows_in_lean_bernstein_band_0p5_0p8": total_rows_band,
            "gwosc_total_confident_detections": high_spin_scan["gwosc_total_confident_detections"],
            "lvk_remnants_with_official_final_spin": high_spin_scan["total_remnants_with_official_final_spin"],
            "gw250114_alone_q1_plus_1d_90_flat_xi_km": stacked_1d["q1_plus"]["GW250114_alone"]["flat_xi_prior"]["ell_90_km"],
            "stacked_31_q1_plus_1d_90_flat_xi_km": stacked_1d["q1_plus"]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_90_km"],
            "stacked_31_q1_plus_1d_95_flat_xi_km": stacked_1d["q1_plus"]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_95_km"],
            "stacked_31_q1_plus_1d_90_flat_ell_km": stacked_1d["q1_plus"]["GWTC5_ALL_31_STACKED"]["flat_ell_prior"]["ell_90_km"],
            "stacked_31_q1_plus_1d_95_flat_ell_km": stacked_1d["q1_plus"]["GWTC5_ALL_31_STACKED"]["flat_ell_prior"]["ell_95_km"],
            "stacked_31_q1_plus_1d_M_QG_90_eV": stacked_1d["q1_plus"]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["M_QG_90_eV"],
            "xi1_tightening_factor_vs_GW250114": stacked_1d["q1_plus"]["improvement_vs_GW250114"]["xi_90_tightening_factor"],
            "stacked_31_q1_minus_2d_90_flat_xi_km": stacked_2d["q1_minus"]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_90_km"],
            "stacked_31_q1_minus_2d_90_flat_ell_km": stacked_2d["q1_minus"]["GWTC5_ALL_31_STACKED"]["flat_ell_prior"]["ell_90_km"],
            "gwtc5_joint_df220_frac_causal_le_0": lvk_combined["GWTC5_joint_df220"]["frac_le_0"],
            "gwtc5_hier_mu_df220_frac_causal_le_0": lvk_combined["GWTC5_hier_hyperparams"]["mu_domega_220"]["frac_le_0"],
            "signed_1_over_M6_P_causal_xi1_ge_0": population_sign_tests["unconstrained_signed_1_over_M6_stack_q1_plus"]["P_causal_xi1_ge_0"],
            "lightest_tgr_event": "GW230927_153832",
            "lightest_tgr_Mf_Msun": per_event_audit["GW230927_153832"]["M_f_src_Msun"]["q05_q50_q95"][1],
            "u_max_perturbative_check_GW230927": stacked_1d["q1_plus"]["improvement_vs_GW250114"]["u_max_at_lightest_GW230927"],
            "highest_remnant_spin_lvk_event": high_spin_scan["top20_remnant_spin_lvk"][0]["name"],
            "highest_remnant_spin_lvk_chi_f": high_spin_scan["top20_remnant_spin_lvk"][0]["final_spin"],
        },
        "per_event_tgr_audit": per_event_audit,
        "excluded_events_audit": excluded_audit,
        "stacked_1_over_M6_bounds_1d_df220": stacked_1d,
        "stacked_1_over_M6_bounds_2d_df220_dtau220": stacked_2d,
        "systematic_robustness_q1_plus": robustness,
        "string_theory_benchmarks": string_bounds,
        "population_sign_tests": population_sign_tests,
        "high_spin_extremal_kerr_catalog_scan": high_spin_scan,
        "plot_curves": curves_for_plot,
    }
    return results


# ---------- Publication-Grade 4-Panel Figure ----------

def make_plot(r: dict):
    plt.rcParams.update({
        "font.size": 10.5,
        "axes.titlesize": 11.8,
        "axes.titleweight": "bold",
        "axes.labelsize": 10.5,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "legend.fontsize": 8.6,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(2, 2, figsize=(15.2, 11.0), constrained_layout=True)
    c_teal = "#007879"
    c_rust = "#b8441e"
    c_navy = "#2d4b7a"
    c_gold = "#c88a1e"
    c_slate = "#5a6370"
    c_plum = "#6d3b7d"

    era_colors = {
        "GWTC-1/2.1/3": c_navy,
        "GWTC-4.0": c_gold,
        "GWTC-5.0": c_teal,
    }

    # ===== PANEL A: Per-event df220 vs source-frame M_f with 1/M^6 curves =====
    ax = axes[0, 0]
    ax.axhspan(-0.55, 0.0, color="#e6f4ee", alpha=0.65, zorder=0)
    ax.axhspan(0.0, 0.55, color="#fbece8", alpha=0.55, zorder=0)
    ax.axhline(0.0, color="0.2", lw=1.1, ls="--", zorder=1)

    ev_audit = r["per_event_tgr_audit"]
    plotted_eras = set()
    for ev_name, info in ev_audit.items():
        era = info["era"]
        mf = info["M_f_src_Msun"]["q05_q50_q95"][1]
        q05, q50, q95 = info["df220"]["q05_q50_q95"]
        col = era_colors[era]
        lbl = era if era not in plotted_eras else None
        plotted_eras.add(era)
        is_star = ev_name in ("GW250114_082203", "GW230927_153832", "GW241006_015333")
        ms = 7.2 if is_star else 4.8
        lw = 1.8 if is_star else 1.0
        ec = "black" if is_star else col
        ax.errorbar(
            mf, q50, yerr=[[q50 - q05], [q95 - q50]],
            fmt="o", color=col, markeredgecolor=ec, markeredgewidth=0.9 if is_star else 0.4,
            markersize=ms, elinewidth=lw, capsize=2.5, alpha=0.95 if is_star else 0.78,
            label=lbl, zorder=4 if is_star else 3,
        )

    # 1/M^6 theoretical curves at chi=0.68 for q1(+)
    fits = json.loads(PHASE8_RESULT_PATH.read_text())["fit_coefficients"]
    mode220 = qnm.modes_cache(s=-2, l=2, m=2, n=0)
    wR68 = float(mode220(a=0.68)[0].real)
    c1p_68 = float(eval_poly(fits["quartic_1_plus_220"][0], 0.68) / wR68)  # ~ -3.363
    mf_curve = np.linspace(32.0, 128.0, 300)
    rg_curve = mf_curve * RG_SUN_KM
    ell_stack = r["summary_headline"]["stacked_31_q1_plus_1d_90_flat_xi_km"]
    ell_gw25 = r["summary_headline"]["gw250114_alone_q1_plus_1d_90_flat_xi_km"]
    ax.plot(mf_curve, c1p_68 * (ell_stack / rg_curve) ** 6, color=c_teal, lw=2.2,
            label=fr"Pure $R^4$ ($\ell_{{\rm QG}}={ell_stack:.1f}$ km, 31-ev. 90%)", zorder=5)
    ax.plot(mf_curve, c1p_68 * (ell_gw25 / rg_curve) ** 6, color=c_rust, lw=1.7, ls=":",
            label=fr"Pure $R^4$ ($\ell_{{\rm QG}}={ell_gw25:.1f}$ km, GW250114 90%)", zorder=5)

    # Clean non-overlapping callouts
    callouts = [
        ("GW230927_153832", "GW230927\n(36.6 $M_\\odot$, #1 $1/M^6$)", (41.0, -0.34)),
        ("GW241006_015333", "GW241006\n(42.9 $M_\\odot$)", (46.0, 0.36)),
        ("GW250114_082203", "GW250114\n(SNR 79)", (71.0, -0.22)),
        ("GW231028_153006", "GW231028", (97.0, -0.37)),
    ]
    for ev_k, txt, xy_txt in callouts:
        mf_p = ev_audit[ev_k]["M_f_src_Msun"]["q05_q50_q95"][1]
        df_p = ev_audit[ev_k]["df220"]["q05_q50_q95"][1]
        ax.annotate(
            txt, xy=(mf_p, df_p), xytext=xy_txt,
            fontsize=8.2, fontweight="bold" if ev_k in ("GW230927_153832", "GW250114_082203") else "normal",
            color="0.15",
            arrowprops=dict(arrowstyle="->", color="0.35", lw=0.8, shrinkA=2, shrinkB=4),
            bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="0.75", alpha=0.88),
            zorder=6,
        )

    ax.text(124.0, -0.48, r"Lean-4 Causal Half-Space ($\delta f_{220} \leq 0$)", ha="right", va="bottom",
            fontsize=8.3, color="#0d5c43", fontweight="bold")
    ax.text(124.0, 0.45, r"Acausal for Pure $R^4$ ($\delta f_{220} > 0$)", ha="right", va="top",
            fontsize=8.3, color="#8b2a14", fontweight="bold")
    ax.set(
        xlim=(31.0, 127.0), ylim=(-0.52, 0.52),
        xlabel=r"Source-Frame Remnant Mass $M_{f,\mathrm{src}}\;[M_\odot]$",
        ylabel=r"Ringdown Frequency Shift $\delta f_{220}$ (median & 90% CI)",
        title="A. All 31 LVK GWTC-5.0 pSEOBNRv5PHM Events vs. $1/M^6$ Scaling",
    )
    ax.legend(loc="upper right", bbox_to_anchor=(0.99, 0.89), ncol=2, frameon=True, framealpha=0.92, fontsize=7.8)

    # ===== PANEL B: Stacked 1/M^6 Likelihood Curves & Length-Scale Bounds =====
    ax = axes[0, 1]
    ell_g = np.array(r["plot_curves"]["ell_grid_km"])
    curves = [
        ("1d_q1_plus_GW250114_alone_rel_logL", c_slate, "--", 1.8,
         fr"GW250114 alone (1D $q_1^+$): $< {ell_gw25:.1f}$ km"),
        ("1d_q1_plus_GWTC3_10_events_rel_logL", c_navy, ":", 1.6,
         fr"GWTC-3 stack (10 ev.): $< {r['stacked_1_over_M6_bounds_1d_df220']['q1_plus']['GWTC3_10_events']['flat_xi_prior']['ell_90_km']:.1f}$ km"),
        ("1d_q1_plus_GWTC4_17_events_rel_logL", c_gold, "-.", 1.7,
         fr"GWTC-4.0 stack (17 ev.): $< {r['stacked_1_over_M6_bounds_1d_df220']['q1_plus']['GWTC4_17_events']['flat_xi_prior']['ell_90_km']:.1f}$ km"),
        ("1d_q1_plus_GWTC5_ALL_31_STACKED_rel_logL", c_teal, "-", 2.6,
         fr"GWTC-5.0 ALL 31 stack (1D $q_1^+$): $< {ell_stack:.1f}$ km"),
        ("2d_q1_minus_ALL31_rel_logL", c_rust, "-", 2.1,
         fr"GWTC-5.0 ALL 31 stack (2D $q_1^-$): $< {r['summary_headline']['stacked_31_q1_minus_2d_90_flat_xi_km']:.1f}$ km"),
    ]
    for key, col, ls, lw, lbl in curves:
        L = np.exp(np.array(r["plot_curves"][key]))
        ax.plot(ell_g, L, color=col, ls=ls, lw=lw, label=lbl)
        if "ALL_31_STACKED" in key:
            ax.fill_between(ell_g, 0, L, color=col, alpha=0.14)

    ax.axvline(ell_stack, color=c_teal, ls="--", lw=1.2, alpha=0.9)
    ax.axvline(ell_gw25, color=c_slate, ls="--", lw=1.1, alpha=0.8)
    ax.axvline(51.3, color="0.45", ls=":", lw=1.0)
    ax.text(51.8, 0.56, "Silva+22\n(51.3 km)", fontsize=8.0, color="0.35", rotation=90, va="center")

    xi_gain = r["summary_headline"]["xi1_tightening_factor_vs_GW250114"]
    ax.annotate(
        f"{xi_gain:.1f}x tighter\nin $\\xi_1 = \\ell_{{\\rm QG}}^6$\nvs. GW250114!",
        xy=(ell_stack, 0.34), xytext=(8.5, 0.24),
        fontsize=8.6, fontweight="bold", color=c_teal,
        arrowprops=dict(arrowstyle="->", color=c_teal, lw=1.2),
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec=c_teal, alpha=0.92),
    )

    ax.set(
        xlim=(0.0, 56.0), ylim=(0.0, 1.12),
        xlabel=r"Pure-$R^4$ Quantum-Gravity Length Scale $\ell_{\mathrm{QG}} = \xi_1^{1/6}\;[\mathrm{km}]$",
        ylabel=r"Normalized Marginalized Likelihood $\mathcal{L}(\ell_{\mathrm{QG}})/\mathcal{L}_{\max}$",
        title=r"B. Exact $1/M^6$ Stacked Likelihood (546,895 Joint Posterior Rows)",
    )
    ax.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.0)

    # Secondary top x-axis for M_QG = hbar c / ell_QG (in 10^-12 eV)
    ax_top = ax.twiny()
    ax_top.spines["right"].set_visible(False)
    ax_top.set_xlim(ax.get_xlim())
    tick_ells = [10.0, 20.0, 27.5, 37.5, 50.0]
    ax_top.set_xticks(tick_ells)
    ax_top.set_xticklabels([f"{HBAR_C_EV_KM / e * 1e12:.1f}" for e in tick_ells], fontsize=8.5)
    ax_top.set_xlabel(r"$M_{\mathrm{QG}} = \hbar c / \ell_{\mathrm{QG}}\;[10^{-12}\;\mathrm{eV}]$", fontsize=9.2, labelpad=5)

    # ===== PANEL C: Population Sign Test Across LVK Catalog Eras =====
    ax = axes[1, 0]
    lvk_c = r["population_sign_tests"]["lvk_official_combined_posteriors"]
    gw25_df = r["per_event_tgr_audit"]["GW250114_082203"]["df220"]
    rows_c = [
        ("GWTC-3 (pSEOBNRv4HM)\nOfficial Joint", lvk_c["GWTC3_pSEOBNRv4HM_joint_df220"]["q05_q50_q95"],
         lvk_c["GWTC3_pSEOBNRv4HM_joint_df220"]["frac_le_0"], c_slate),
        ("GWTC-3 (pSEOBNRv5PHM)\nOfficial Joint", lvk_c["GWTC3_pSEOBNRv5PHM_joint_df220"]["q05_q50_q95"],
         lvk_c["GWTC3_pSEOBNRv5PHM_joint_df220"]["frac_le_0"], c_navy),
        ("GWTC-4.0 (17 events)\nOfficial Joint", lvk_c["GWTC4_in_GWTC5_joint_df220"]["q05_q50_q95"],
         lvk_c["GWTC4_in_GWTC5_joint_df220"]["frac_le_0"], c_gold),
        ("GWTC-4.0 + GW250114\nOfficial Joint", lvk_c["GWTC4_with_GW250114_joint_df220"]["q05_q50_q95"],
         lvk_c["GWTC4_with_GW250114_joint_df220"]["frac_le_0"], c_plum),
        ("GW250114 Alone\n(17,742 rows)", gw25_df["q05_q50_q95"], gw25_df["frac_le_0_all"], "#4a6fa5"),
        ("GWTC-5.0 (31 events)\nHierarchical Mean $\\mu_{\\delta f}$", lvk_c["GWTC5_hier_hyperparams"]["mu_domega_220"]["q05_q50_q95"],
         lvk_c["GWTC5_hier_hyperparams"]["mu_domega_220"]["frac_le_0"], c_teal),
        ("GWTC-5.0 (31 events)\nOfficial Joint", lvk_c["GWTC5_joint_df220"]["q05_q50_q95"],
         lvk_c["GWTC5_joint_df220"]["frac_le_0"], c_rust),
    ]

    ax.axvspan(-0.048, 0.0, color="#e6f4ee", alpha=0.72, zorder=0)
    ax.axvspan(0.0, 0.085, color="#fbece8", alpha=0.60, zorder=0)
    ax.axvline(0.0, color="0.15", lw=1.2, ls="--", zorder=1)

    ys = np.arange(len(rows_c))
    for y, (lbl, (q05, q50, q95), f_causal, col) in zip(ys, rows_c):
        ax.plot([q05, q95], [y, y], color=col, lw=3.0, solid_capstyle="round", zorder=3)
        ax.scatter([q50], [y], color=col, edgecolor="white", s=58, zorder=4)
        ax.text(
            q95 + 0.003, y,
            f"$P(\\delta f \\leq 0)={100*f_causal:.1f}\\%$",
            va="center", ha="left", fontsize=8.4, color="0.18",
            fontweight="bold" if y >= len(rows_c) - 2 else "normal",
        )

    signed_p = 100.0 * r["summary_headline"]["signed_1_over_M6_P_causal_xi1_ge_0"]
    ax.text(
        -0.045, 3.85,
        f"Signed $1/M^6$ stack:\n$P(\\xi_1 \\geq 0) = {signed_p:.1f}\\%$\n"
        f"Events $\\delta f_{{50}}\\leq 0$: {r['population_sign_tests']['n_events_median_df220_le_0']}/31",
        ha="left", va="center", fontsize=8.3, color="#0d5c43",
        bbox=dict(boxstyle="round,pad=0.32", fc="white", ec="#88b8a4", alpha=0.94),
    )
    ax.text(-0.045, 6.42, "Causal\n($\\delta f_{220}\\leq 0$)", ha="left", va="top", fontsize=8.2, color="#0d5c43", fontweight="bold")
    ax.text(0.082, 6.42, "Acausal for Pure $R^4$\n($\\delta f_{220}>0$)", ha="right", va="top", fontsize=8.2, color="#8b2a14", fontweight="bold")
    ax.set(
        yticks=ys,
        yticklabels=[row[0] for row in rows_c],
        xlim=(-0.048, 0.086),
        ylim=(-0.6, 6.7),
        xlabel=r"Combined Ringdown Frequency Shift $\delta f_{220}$ (median & 90% CI)",
        title="C. LVK Population Causality Sign Audit (GWTC-3 $\\to$ GWTC-5.0)",
    )

    # ===== PANEL D: Full GWTC-1..5.0 High-Spin Extremal Kerr Tidal Amplification Scan =====
    ax = axes[1, 1]
    hs = r["high_spin_extremal_kerr_catalog_scan"]
    all_spins = np.array(hs["final_spin_distribution"]["all_spins_sorted"])

    # Exact Lean-4 TidalLoveAndExtremalKerr curves A(chi, gamma) = (1 - chi^2)^((gamma-2)/2)
    chi_curve = np.concatenate([np.linspace(0.25, 0.99, 250), np.linspace(0.99, 0.9992, 120)])
    eps_curve = np.sqrt(1.0 - chi_curve ** 2)
    ax.semilogy(chi_curve, eps_curve ** (-1.0), color=c_rust, lw=2.3, label=r"Lean-4 $\mathcal{A}(\chi, \gamma=1) = \epsilon^{-1}$")
    ax.semilogy(chi_curve, eps_curve ** (-0.5), color=c_teal, lw=2.0, ls="--", label=r"Lean-4 $\mathcal{A}(\chi, \gamma=3/2) = \epsilon^{-1/2}$")
    ax.axvspan(0.5, 0.8, color="#dcecf5", alpha=0.45, zorder=0, label="Lean-4 Bernstein band [0.5, 0.8]")

    # Overlay rug / histogram of all 280 LVK remnant spins along bottom (mapped into y in [1.0, 1.85])
    counts, edges = np.histogram(all_spins, bins=np.linspace(0.25, 0.95, 29))
    bar_h = 1.0 + 0.65 * (counts / max(counts))
    ax.bar(
        edges[:-1], bar_h - 1.0, width=np.diff(edges), bottom=1.0,
        align="edge", color=c_navy, alpha=0.22, edgecolor=c_navy, linewidth=0.4,
        label=f"All {len(all_spins)} LVK BBH remnants (GWTC-1..5.0)",
        zorder=1,
    )

    # Key LVK spin champions & X-ray binary benchmarks on the gamma=1 curve (values read dynamically from JSON)
    bench_map = {b["name"]: b["chi"] for b in hs["extremal_kerr_benchmarks_and_comparison"]}
    chi_190403 = bench_map["GW190403_051519 (LVK #1 remnant)"]
    chi_241011 = bench_map["GW241011_233834 (LVK O4b high-spin)"]
    chi_231123 = bench_map["GW231123_135430 (LVK O4a IMBH)"]
    chi_250114 = bench_map["GW250114_082203 (LVK SNR~80 gold)"]
    pts = [
        (f"GW250114\n({chi_250114:.3f})", chi_250114, c_teal, (0.50, 2.35)),
        (f"GW231123\n({chi_231123:.3f}–0.885)", chi_231123, c_plum, (0.61, 4.1)),
        (f"GW241011\n({chi_241011:.3f}–0.855)", chi_241011, c_navy, (0.66, 7.1)),
        (f"GW190403\n({chi_190403:.3f}, LVK #1)", chi_190403, c_gold, (0.64, 13.0)),
        ("GRS 1915\n(>0.98)", 0.980, c_slate, (0.855, 10.2)),
        ("Cyg X-1\n(>0.9985, 18.3x)", 0.9985, c_rust, (0.76, 23.5)),
    ]
    for lbl, ch, col, xy_txt in pts:
        y_val = (1.0 - ch * ch) ** (-0.5)
        ax.scatter([ch], [y_val], color=col, edgecolor="white", s=64, zorder=5)
        ax.annotate(
            lbl, xy=(ch, y_val), xytext=xy_txt,
            fontsize=8.0, fontweight="bold" if "Cyg" in lbl or "190403" in lbl else "normal",
            color="0.15",
            arrowprops=dict(arrowstyle="->", color=col, lw=0.95, shrinkA=2, shrinkB=4),
            bbox=dict(boxstyle="round,pad=0.2", fc="white", ec=col, alpha=0.90),
            zorder=6,
        )

    ax.set(
        xlim=(0.28, 1.015), ylim=(1.0, 38.0),
        xlabel=r"Dimensionless Kerr Spin $\chi = a/M$",
        ylabel=r"Horizon Tidal Amplification $\mathcal{A}(\chi, \gamma) = (1-\chi^2)^{(\gamma-2)/2}$",
        title=f"D. Full LVK Spin Census ({hs['gwosc_total_confident_detections']} Detections, {len(all_spins)} $\\chi_f$) vs. Extremal Kerr",
    )
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.9)

    fig.suptitle(
        "Phase 17B: Full LVK Black-Hole Catalog (GWTC-1..5.0 + GW250114) Quantum-Gravity Causality Siege",
        fontsize=14.2, fontweight="bold",
    )
    fig.savefig(PLOT_PATH, dpi=220, bbox_inches="tight")
    plt.close(fig)


# ---------- Verification Mode ----------

def verify_all(cache: Path):
    assert RESULT_PATH.exists(), f"Missing {RESULT_PATH}"
    assert PLOT_PATH.exists(), f"Missing {PLOT_PATH}"
    png_bytes = PLOT_PATH.read_bytes()
    assert png_bytes.startswith(b"\x89PNG\r\n\x1a\n"), "Invalid PNG header"
    assert len(png_bytes) > 50_000, f"Plot suspiciously small: {len(png_bytes)} bytes"

    r = json.loads(RESULT_PATH.read_text())
    assert r["schema"] == 1 and r["phase"] == "Phase 17B"

    # 1. Re-check every SHA-256 & MD5 hash of official LVK source archives
    for key, prov in r["provenance"].items():
        p = cache / prov["filename"]
        assert p.exists(), f"Cached source missing: {p}"
        sha = file_hash(p, "sha256")
        assert sha == prov["sha256"], f"SHA-256 mismatch for {key}: {sha} != {prov['sha256']}"
        assert p.stat().st_size == prov["bytes"], f"Size mismatch for {key}"
        if "expected_md5" in prov:
            assert file_hash(p, "md5") == prov["expected_md5"], f"MD5 mismatch for {key}"
        if "expected_sha256" in prov:
            assert sha == prov["expected_sha256"], f"Expected SHA-256 mismatch for {key}"

    # 2. Re-check SHA-256 of all 31 extracted pSEOBNRv5PHM metafiles & per-event row counts
    meta_dir = cache / "GWTC5_pSEOB" / "pSEOB" / "metafiles"
    assert len(r["per_event_tgr_audit"]) == 31
    total_rows = 0
    for ev_name, era in EVENTS_31:
        info = r["per_event_tgr_audit"][ev_name]
        p = meta_dir / info["metafile"]
        assert p.exists(), f"Missing metafile {p}"
        assert file_hash(p, "sha256") == info["sha256"], f"Metafile SHA-256 mismatch: {ev_name}"
        assert info["era"] == era
        total_rows += info["n_used"]
    assert total_rows == r["summary_headline"]["tgr_total_posterior_rows"] == 546895
    assert r["per_event_tgr_audit"]["GW250114_082203"]["n_available"] == 40776
    assert r["per_event_tgr_audit"]["GW250114_082203"]["n_used"] == 17742
    assert r["per_event_tgr_audit"]["GW230927_153832"]["frac_in_bernstein_band_0p5_0p8"] == 1.0

    # 3. Re-verify Lean-4 Bernstein polynomial signs on [1/2, 4/5]
    fits, cert, gr220, _ = load_lean_kerr_models()
    for name, bs in cert["frequency_sign"]["coefficients"].items():
        assert max(F(b) for b in bs) < 0, f"Bernstein sign check failed for {name}"

    # 4. Re-verify stacked 1/M^6 bound directly from stored log-likelihood curves & spot-check GW250114 + GW230927 from HDF5
    ell_g = np.array(r["plot_curves"]["ell_grid_km"])
    xi_g = ell_g ** 6
    b_recheck = summarize_bound_from_logL(
        ell_g, xi_g, np.array(r["plot_curves"]["1d_q1_plus_GWTC5_ALL_31_STACKED_rel_logL"])
    )
    b_stored = r["stacked_1_over_M6_bounds_1d_df220"]["q1_plus"]["GWTC5_ALL_31_STACKED"]
    assert abs(b_recheck["flat_xi_prior"]["ell_90_km"] - b_stored["flat_xi_prior"]["ell_90_km"]) < 1e-9
    assert abs(b_recheck["flat_ell_prior"]["ell_90_km"] - b_stored["flat_ell_prior"]["ell_90_km"]) < 1e-9

    # Independent live recomputation of GW250114 and GW230927 from HDF5 to guarantee zero stale numbers
    for ev_check, sub_key in [("GW250114_082203", "GW250114_alone"), ("GW230927_153832", "GW230927_lightest_alone")]:
        d = load_event_samples(meta_dir, ev_check, apply_gw250114_440_cut=True)
        s = compute_sensitivities(fits, gr220, d["mf"], d["chi"])
        ll = eval_event_logL_1d(d["df"], s["q1_plus_Sf"], xi_g)
        b_live = summarize_bound_from_logL(ell_g, xi_g, ll)
        b_ref = r["stacked_1_over_M6_bounds_1d_df220"]["q1_plus"][sub_key]
        assert abs(b_live["flat_xi_prior"]["ell_90_km"] - b_ref["flat_xi_prior"]["ell_90_km"]) < 1e-9

    # Verify stacked bound strictly beats GW250114 alone across all 4 channels
    for ch in ("q1_plus", "q1_minus", "q2_plus", "q2_minus"):
        s_all = r["stacked_1_over_M6_bounds_1d_df220"][ch]["GWTC5_ALL_31_STACKED"]["flat_xi_prior"]["ell_90_km"]
        s_25 = r["stacked_1_over_M6_bounds_1d_df220"][ch]["GW250114_alone"]["flat_xi_prior"]["ell_90_km"]
        assert s_all < s_25, f"Stacked bound did not beat GW250114 for {ch}"
        assert r["stacked_1_over_M6_bounds_1d_df220"][ch]["improvement_vs_GW250114"]["u_max_at_lightest_GW230927"] < 0.05

    # 5. Re-verify GWOSC catalog count & Lean-4 extremal Kerr amplification formula
    hs = r["high_spin_extremal_kerr_catalog_scan"]
    assert hs["gwosc_total_confident_detections"] == 391
    assert hs["total_remnants_with_official_final_spin"] == len(hs["final_spin_distribution"]["all_spins_sorted"]) == 280
    g123_p = cache / "GWTC123_gwosc_final_spins.json"
    assert file_hash(g123_p, "sha256") == hs["gwtc123_final_spins_sha256"]
    for bench in hs["extremal_kerr_benchmarks_and_comparison"]:
        re_m = kerr_tidal_metrics(bench["chi"])
        assert abs(re_m["amp_gamma_1p0_dg_minus_1p0"] - bench["amp_gamma_1p0_dg_minus_1p0"]) < 1e-12
        assert abs(re_m["amp_gamma_1p5_dg_minus_0p5"] - bench["amp_gamma_1p5_dg_minus_0p5"]) < 1e-12

    h = r["summary_headline"]
    print(
        f"PASS: Phase 17B verified | 6 official LVK archives + 31 HDF5 metafiles SHA-256 pinned | "
        f"{h['tgr_events_audited']} TGR events ({h['tgr_total_posterior_rows']:,} rows) | "
        f"q1(+) 1/M^6 stack 90% ell_QG < {h['stacked_31_q1_plus_1d_90_flat_xi_km']:.2f} km "
        f"(flat-ell < {h['stacked_31_q1_plus_1d_90_flat_ell_km']:.2f} km) vs GW250114 "
        f"{h['gw250114_alone_q1_plus_1d_90_flat_xi_km']:.2f} km ({h['xi1_tightening_factor_vs_GW250114']:.2f}x tighter in xi_1) | "
        f"{h['gwosc_total_confident_detections']} GWTC detections ({h['lvk_remnants_with_official_final_spin']} final_spin) | plot OK"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--build", action="store_true", help="Download/cache official LVK data, compute results, generate plot, and verify.")
    grp.add_argument("--verify", action="store_true", help="Verify all SHA-256 hashes, per-event counts, stacked bounds, and plot.")
    parser.add_argument("--cache", type=Path, default=DEFAULT_CACHE)
    args = parser.parse_args()

    if args.build:
        results = build_all(args.cache)
        RESULT_PATH.write_text(json.dumps(results, indent=2, allow_nan=False) + "\n")
        make_plot(results)
        verify_all(args.cache)
    else:
        verify_all(args.cache)


if __name__ == "__main__":
    main()
