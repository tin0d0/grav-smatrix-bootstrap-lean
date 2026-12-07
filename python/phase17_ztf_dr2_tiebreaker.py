"""Replay the public ZTF SN Ia DR2 overlap, relative Hubble diagram and floating-anchor tests."""

import argparse
import csv
import hashlib
import json
import os
from collections import Counter
from pathlib import Path
from urllib.request import urlopen

os.environ.setdefault("OMP_NUM_THREADS", "1")
import camb
import matplotlib.pyplot as plt
import numpy as np
from scipy.linalg import cholesky, solve_triangular
from scipy.optimize import least_squares
from scipy.spatial import cKDTree
from scipy.stats import chi2

import phase15_dovekie_smoking_gun as des

CACHE = Path("/tmp/p17a")
RESULT = des.p.ROOT / "results/phase17_ztf_dr2_tiebreaker.json"
FIGURE = des.p.ROOT / "plots/phase17_ztf_dr2_tiebreaker.png"
C = 299792.458
K = 5 / np.log(10)
PINS = {
    "snia_data.csv": "00235b02cea086603fe3e6c7436ae2605e33500fc9c7b661373ac7dcd175fa9e",
    "snia_data_phase-10to40_gr_salt2-T21.csv": "c8f3203652712bacf2f113a520c03cc14581a21e4e1eedc5ff16e1aeff41a7ad",
    "snia_data_phase-10to40_gri_salt3.csv": "2c3f9d8b32df833d2d8c3c7f05dc711d13b7bf731d76c2f47b40a5f0496462b6",
    "globalhost_data.csv": "d042e87d34b54daf62413ee089149c9e929b8ad2ceed1942af94a21730e03a4a",
}
CMB = {"Planck PR4": ("pr4base.tgz", "PR4"), "ACT DR6 + tau prior": ("act.tgz", "ACT tau")}
NORMALIZATION = 10.635  # conventional -2.5 log10 x0 additive constant; no cross-calibration
ALPHA, BETA = 0.14, 3.1  # fixed error propagation only; mean relations fitted below
SALT_TERMS = ["intercept", "x1", "c", "host_mass_ge_10", "host_mass_missing"]


def pinned_table(name, sources):
    url = "https://ztfcosmo.in2p3.fr/download/tables__" + ("extra__" if "phase-10" in name else "") + name
    CACHE.mkdir(parents=True, exist_ok=True)
    path = CACHE / name
    data = path.read_bytes() if path.exists() else urlopen(url, timeout=90).read()
    if hashlib.sha256(data).hexdigest() != PINS[name]:
        raise ValueError(f"ZTF release digest changed for {name}")
    if not path.exists():
        path.write_bytes(data)
    sources[name] = {"url": url, "sha256": PINS[name]}
    with path.open() as f:
        return list(csv.DictReader(f))


def vectors(ra, dec):
    ra, dec = np.deg2rad([ra, dec])
    return np.stack([np.cos(dec) * np.cos(ra), np.cos(dec) * np.sin(ra), np.sin(dec)], axis=-1)


def mb(row):
    return NORMALIZATION - 2.5 * np.log10(float(row["x0"]))


def normname(value):
    s = value.strip().casefold()
    for prefix in ["sn", "at"]:
        if s.startswith(prefix) and s[2:3].isdigit():
            return s[2:]
    return s


def matches(ztf, catalog):
    pos = vectors([float(r["ra"]) for r in ztf], [float(r["dec"]) for r in ztf])
    tree = cKDTree(pos)
    aliases = {}
    for i, r in enumerate(ztf):
        for k in ("ztfname", "iau_name"):
            if r[k]:
                aliases.setdefault(normname(r[k]), set()).add(i)
    confirmed, rejected = [], []
    for r in catalog:
        xyz, _ = des.position(r)
        nearby = tree.query_ball_point(xyz, 2 * np.sin(np.deg2rad(30 / 3600) / 2))
        named = aliases.get(normname(r["CID"]), set())
        for i in sorted(set(nearby) | named):
            s = ztf[i]
            arcsec = np.rad2deg(2 * np.arcsin(min(1.0, np.linalg.norm(pos[i] - xyz) / 2))) * 3600
            days = abs(float(s["t0"]) - float(r["PKMJD"])) if s["t0"] else None
            dz = abs(float(s["redshift"]) - float(r["zHEL"])) if s["redshift"] else None
            evidence = dict(
                ztfname=s["ztfname"],
                IAU=s["iau_name"],
                CID=r["CID"],
                IDSURVEY=int(r["IDSURVEY"]),
                arcsec=arcsec,
                days=days,
                abs_delta_zhel=dz,
                name_agrees=i in named,
            )
            if days is None or dz is None or days > 7 or dz > 0.005 or arcsec > 15:
                rejected.append(evidence)
                continue
            diff = {
                "delta_x1": float(s["x1"]) - float(r["x1"]),
                "delta_c": float(s["c"]) - float(r["c"]),
                "delta_raw_mB_conventional_mag": mb(s) - float(r["mB"]),
            }
            diff["delta_common_Tripp_mag"] = (
                diff["delta_raw_mB_conventional_mag"] + ALPHA * diff["delta_x1"] - BETA * diff["delta_c"]
            )
            if "m_b_corr" in r:

                def fit_variance(cat, keys):
                    ex, es, ec, cxs, cxc, csc = [float(cat[key]) for key in keys]
                    jac = -K / (2 * float(cat["x0"]))
                    return (
                        (ex * jac) ** 2
                        + (ALPHA * es) ** 2
                        + (BETA * ec) ** 2
                        + 2 * jac * ALPHA * cxs
                        - 2 * jac * BETA * cxc
                        - 2 * ALPHA * BETA * csc
                    )

                zvar = fit_variance(s, ["x0_err", "x1_err", "c_err", "cov_x0_x1", "cov_x0_c", "cov_x1_c"])
                pvar = fit_variance(r, ["x0ERR", "x1ERR", "cERR", "COV_x1_x0", "COV_c_x0", "COV_x1_c"])
                diff["independent_fit_only_SE_common_Tripp_mag"] = np.sqrt(zvar + pvar)
                diff["ZTF_Tripp_minus_P_corrected_apparent_mag"] = (
                    mb(s) + ALPHA * float(s["x1"]) - BETA * float(s["c"]) - float(r["m_b_corr"])
                )
                diff["P_published_MU_SH0ES"] = float(r["MU_SH0ES"])
            confirmed.append(dict(**evidence, **diff, calibrated_delta_mu=None))
    return dict(
        matches=confirmed,
        rejected_candidates=rejected,
        n_catalog_rows=len(catalog),
        n_distinct_matched=len({r["ztfname"] for r in confirmed}),
    )


def arrays(rows, hosts):
    def col(k):
        return np.array([float(r[k]) for r in rows])

    lon, lat = col("ra"), col("dec")
    pos = vectors(lon, lat)
    # Planck solar CMB dipole, ICRS (167.942, -6.944) degrees, v=369.82 km/s.
    beta = 369.82 / C
    z = col("redshift")
    zcmb = (1 + z) * (1 + beta * (pos @ vectors(167.942, -6.944))) / np.sqrt(1 - beta**2) - 1
    mass = np.array([float(hosts[r["ztfname"]]["mass"] or "nan") for r in rows])
    design = np.column_stack([np.ones(len(rows)), col("x1"), col("c"), mass >= 10.0, ~np.isfinite(mass)])
    dm = -K / (2 * col("x0"))
    salt_var = (
        (dm * col("x0_err")) ** 2
        + (ALPHA * col("x1_err")) ** 2
        + (BETA * col("c_err")) ** 2
        + 2 * dm * ALPHA * col("cov_x0_x1")
        - 2 * dm * BETA * col("cov_x0_c")
        - 2 * ALPHA * BETA * col("cov_x1_c")
    )
    if np.any(salt_var <= 0):
        raise ValueError("Nonpositive propagated SALT variance")
    # Differential of the low-z comoving distance in a fixed reference model, at fixed zhel.
    ref = background([0.68, 0.0224, 0.12], "LCDM")
    dchi = C / ref.hubble_parameter(zcmb) / ref.comoving_radial_distance(zcmb)
    sigma = np.sqrt(
        salt_var + 0.145**2 + (K * dchi) ** 2 * (col("redshift_err") ** 2 + ((1 + zcmb) * 300 / C) ** 2)
    )
    return dict(
        z=z,
        zcmb=zcmb,
        ra=lon,
        dec=lat,
        pos=pos,
        t0=col("t0"),
        x=design,
        mag=np.array([mb(r) for r in rows]),
        sigma=sigma,
        galaxy_z=np.array([r["source"] in {"z_gal", "z_nonSEDm", "z_SEDm"} for r in rows]),
        normal=np.array([r["sub_type"] == "norm" for r in rows]),
    )


def background(x, model):
    h, wb, wc = x[:3]
    pars = camb.CAMBparams()
    pars.set_cosmology(H0=100 * h, ombh2=wb, omch2=wc, mnu=0.06, nnu=3.044)
    if model == "CPL":
        pars.set_dark_energy(w=x[3], wa=x[4], dark_energy_model="ppf")
    return camb.get_background(pars)


def pred(result, zhel, zcos):
    return 25 + 5 * np.log10((1 + zhel) * result.comoving_radial_distance(zcos))


def weighted_fit(x, y, sigma):
    aw, yw = x / sigma[:, None], y / sigma
    coef, _, rank, _ = np.linalg.lstsq(aw, yw, rcond=None)
    if rank != x.shape[1]:
        raise ValueError("Degenerate design")
    resid = yw - aw @ coef
    covariance = np.linalg.inv(aw.T @ aw)
    # HC3 is insensitive to a misspecified diagonal variance but does not model sky correlations.
    proj = covariance @ aw.T
    leverage = np.einsum("ij,ji->i", aw, proj)
    sandwich = (proj * (resid / (1 - leverage)) ** 2) @ proj.T
    return coef, resid, covariance, sandwich


def internal(sample, selection, frame="CMB"):
    a = {k: v[selection] for k, v in sample.items()}
    zcos = a["zcmb"] if frame == "CMB" else a["z"]
    distance = pred(background([0.68, 0.0224, 0.12], "LCDM"), a["z"], zcos)
    y = a["mag"] - distance
    sigma = a["sigma"]
    x = a["x"]
    keep = np.any(x != 0, axis=0)
    x = x[:, keep]
    zterm = (a["z"] - 0.04) / 0.01
    # Fit the radial slope, three-component angular dipole and light-curve terms simultaneously.
    design = np.column_stack([x, zterm, a["pos"]])
    coef, res, cov, hc = weighted_fit(design, y, sigma)
    _, no_dip, _, _ = weighted_fit(design[:, :-3], y, sigma)
    _, no_slope, _, _ = weighted_fit(np.column_stack([x, a["pos"]]), y, sigma)
    _, r0, _, _ = weighted_fit(x, y, sigma)
    d = coef[-3:]
    amplitude = np.linalg.norm(d)
    delta = float(no_dip @ no_dip - res @ res)
    stat = float(d @ np.linalg.solve(hc[-3:, -3:], d))
    return dict(
        n=len(y),
        frame=frame,
        coefficients=dict(
            zip(
                [k for k, b in zip(SALT_TERMS, keep) if b]
                + ["slope_per_0.01", "dipole_x", "dipole_y", "dipole_z"],
                coef,
            )
        ),
        slope_mmag_per_0p01=1000 * coef[-4],
        slope_diagonal_se_mmag=1000 * np.sqrt(cov[-4, -4]),
        slope_HC3_se_mmag=1000 * np.sqrt(hc[-4, -4]),
        slope_delta_chi2=float(no_slope @ no_slope - res @ res),
        dipole_mmag=1000 * amplitude,
        dipole_RA_deg=np.degrees(np.arctan2(d[1], d[0])) % 360,
        dipole_Dec_deg=np.degrees(np.arcsin(d[2] / amplitude)),
        dipole_delta_chi2=delta,
        dipole_p_df3=chi2.sf(delta, 3),
        dipole_HC3_p=chi2.sf(stat, 3),
        joint_chi2=float(res @ res),
        baseline_chi2=float(r0 @ r0),
        dof=len(y) - len(coef),
        bin_means=bin_means(a["z"], y - x @ coef[: x.shape[1]] - a["pos"] @ d, sigma),
    )


def bin_means(z, y, sig):
    edges = [0.015, 0.025, 0.035, 0.045, 0.055, 0.06]
    result = []
    for lo, hi in zip(edges, edges[1:]):
        use = (z >= lo) & (z < hi)
        if use.any():
            wt = sig[use] ** -2
            result.append(
                dict(
                    z=np.average(z[use], weights=wt),
                    mmag=1000 * np.average(y[use], weights=wt),
                    se=1000 / np.sqrt(wt.sum()),
                    n=int(use.sum()),
                )
            )
    return result


def lightcurve_sensitivity(selected, hosts, sources):
    result = {}
    for filename in PINS:
        if "phase-10" not in filename:
            continue
        by_name = {r["ztfname"]: r for r in pinned_table(filename, sources)}
        comparison = []
        original = []
        for row in selected:
            alt = by_name.get(row["ztfname"])
            if (
                alt
                and alt["x0"]
                and float(alt["x0"]) > 0
                and alt["fitquality_flag"] == alt["lccoverage_flag"] == "1.0"
            ):
                comparison.append({**row, **alt})
                original.append(row)
        mask = np.ones(len(original), dtype=bool)
        result[filename] = {
            "original_same_events": internal(arrays(original, hosts), mask),
            "alternate_same_events": internal(arrays(comparison, hosts), mask),
        }
    return result


def sky_sensitivity(sample):
    # Equal-solid-angle patches in RA and sin(Dec); remove whole patches to expose footprint sensitivity.
    patch = (sample["ra"] // 60).astype(int) + 6 * np.minimum(
        2, (1.5 * (1 + sample["pos"][:, 2])).astype(int)
    )
    estimates = []
    for cell in np.unique(patch):
        mask = patch != cell
        fit = internal(sample, mask)
        estimates.append(
            dict(
                cell=int(cell),
                removed=int(sum(~mask)),
                slope=fit["slope_mmag_per_0p01"],
                dipole=fit["dipole_mmag"],
                RA=fit["dipole_RA_deg"],
                Dec=fit["dipole_Dec_deg"],
            )
        )
    ref = background([0.68, 0.0224, 0.12], "LCDM")
    z = sample["zcmb"]
    radial = -K * (1 + z) / ref.hubble_parameter(z) / ref.comoving_radial_distance(z)
    velocity_columns = sample["pos"] * radial[:, None] * 100
    design = np.column_stack([sample["x"], (sample["z"] - 0.04) / 0.01, velocity_columns])
    y = sample["mag"] - pred(ref, sample["z"], z)
    vel, rv, _, _ = weighted_fit(design, y, sample["sigma"])
    both, rb, _, _ = weighted_fit(np.column_stack([design, sample["pos"]]), y, sample["sigma"])
    gain = float(rv @ rv - rb @ rb)
    return dict(
        leave_one_sky_patch_out=estimates,
        patch_scheme="6 RA x 3 equal intervals in sin(Dec); occupied cells only.",
        bulk_velocity_only_km_s=(100 * vel[-3:]).tolist(),
        adding_constant_dipole_delta_chi2=gain,
        adding_constant_dipole_p_df3=chi2.sf(gain, 3),
        conditional_constant_dipole_mmag=1000 * np.linalg.norm(both[-3:]),
        interpretation="Bulk velocity template is the first-order CMB redshift perturbation at fixed heliocentric luminosity prefactor. It is a fitted coherent flow, not an external velocity reconstruction. A constant magnitude dipole has a different redshift dependence.",
    )


class JointFit:
    """Same BAO/CMB and DES likelihood at each anchor choice. Profile every SN intercept."""

    def __init__(self, sky, ztf):
        self.sky = sky
        self.high = des.subset(sky, (sky.ids == 10) & (np.expm1(-sky.nz) >= 0.1))
        self.ztf = ztf
        self.zdesign = ztf["x"] / ztf["sigma"][:, None]
        self.xplus = np.linalg.pinv(self.zdesign)

    def fit(self, name, compression, anchor, initial=None):
        prior_mean = np.array(compression["mean"][:3])
        prior_chol = cholesky(np.array(compression["cov"])[:3, :3], lower=True)
        use_ztf = anchor.startswith("ZTF")
        sn = self.sky if anchor == "legacy" else self.high
        zcos = np.expm1(-sn.nz)
        az = self.ztf
        full_z = np.r_[zcos, az["zcmb"]] if use_ztf else zcos
        full_hel = np.r_[sn.zhel, az["z"]] if use_ztf else sn.zhel
        x = self.zdesign
        if anchor == "ZTF with free radial trend":
            x = np.column_stack([x, (az["z"] - 0.04) / (0.01 * az["sigma"])])
        pinv = self.xplus if x is self.zdesign else np.linalg.pinv(x)

        def components(pars):
            r = background(pars, name)
            z = sn.bao["f0"]
            dm = r.comoving_radial_distance(z)
            dh = C / r.hubble_parameter(z)
            drag = r.get_derived_params()["rdrag"]
            bp = (
                np.select(
                    [sn.bao["f2"] == "DM_over_rs", sn.bao["f2"] == "DH_over_rs"],
                    [dm, dh],
                    default=np.cbrt(z * dh * dm**2),
                )
                / drag
            )
            primary = np.array([pars[1], pars[2], 100 * r.cosmomc_theta()])
            distances = pred(r, full_hel, full_z)
            dy = solve_triangular(sn.sn_chol, sn.mb - distances[: len(zcos)], lower=True, check_finite=False)
            md = sn.ones @ dy / (sn.ones @ sn.ones)
            blocks = dict(
                BAO=des.t.white(sn.bao_chol, bp - sn.bao["f1"]),
                primary=des.t.white(prior_chol, primary - prior_mean),
                DES=dy - md * sn.ones,
            )
            fitted = {}
            if use_ztf:
                dz = (az["mag"] - distances[len(zcos) :]) / az["sigma"]
                beta = pinv @ dz
                blocks["ZTF"] = dz - x @ beta
                fitted = dict(zip(SALT_TERMS + (["slope_per_0p01"] if x.shape[1] > 5 else []), beta))
            return blocks, md, fitted

        def fun(pars):
            return np.concatenate(list(components(pars)[0].values()))

        start = [0.68, 0.0224, 0.12] + ([-0.8, -0.65] if name == "CPL" else [])
        # Bounds ensure dark energy is negligible at recombination near the reported optima.
        bounds = (
            [0.48, 0.018, 0.085] + ([-1.6, -3.5] if name == "CPL" else []),
            [0.85, 0.027, 0.17] + ([-0.2, 0.1] if name == "CPL" else []),
        )
        fit = least_squares(
            fun,
            initial if initial is not None else start,
            bounds=bounds,
            x_scale="jac",
            diff_step=1e-5,
            ftol=1e-10,
            xtol=1e-10,
        )
        if not fit.success or np.any(fit.active_mask):
            raise ValueError(f"Joint fit failed or reached a parameter bound: {fit.message} {fit.x}")
        blocks, md, coef = components(fit.x)
        return dict(
            parameters=dict(
                zip(["h", "omega_b", "omega_c"] + (["w0", "wa"] if name == "CPL" else []), fit.x)
            ),
            chi2=float(fit.fun @ fit.fun),
            chi2_blocks={k: float(v @ v) for k, v in blocks.items()},
            n=sum(map(len, blocks.values())),
            DES_intercept_mag=md,
            ZTF_coefficients=coef,
        )


def collect():
    sources, skies, cats = des.inputs()
    rows = pinned_table("snia_data.csv", sources)
    hosts = {r["ztfname"]: r for r in pinned_table("globalhost_data.csv", sources)}
    if len({r["ztfname"] for r in rows}) != len(rows) or set(hosts) != {r["ztfname"] for r in rows}:
        raise ValueError("ZTF and host keys disagree")
    pair = {name: matches(rows, cats[name]) for name in ["Dovekie", "Pantheon+"]}
    shared = pair["Pantheon+"]["matches"]
    if len(shared) != 2:
        raise ValueError("The two-event differential needs exactly two confirmed public matches")
    inv_var = np.array([r["independent_fit_only_SE_common_Tripp_mag"] ** -2 for r in shared])
    paired_mean = np.average([r["delta_common_Tripp_mag"] for r in shared], weights=inv_var)
    ztf_relative = mb(next(r for r in rows if r["ztfname"] == shared[1]["ztfname"])) - mb(
        next(r for r in rows if r["ztfname"] == shared[0]["ztfname"])
    )
    by_name = {r["ztfname"]: r for r in rows}
    stretch_diff = float(by_name[shared[1]["ztfname"]]["x1"]) - float(by_name[shared[0]["ztfname"]]["x1"])
    color_diff = float(by_name[shared[1]["ztfname"]]["c"]) - float(by_name[shared[0]["ztfname"]]["c"])
    ztf_relative += ALPHA * stretch_diff - BETA * color_diff
    pantheon_relative = shared[1]["P_published_MU_SH0ES"] - shared[0]["P_published_MU_SH0ES"]
    flags = [r for r in rows if r["lccoverage_flag"] == "1.0" and r["fitquality_flag"] == "1.0"]
    near = [r for r in flags if r["redshift"] and 0 < float(r["redshift"]) < 0.06]
    selected = [r for r in near if r["sn_type"] != "snia-pec" and r["x0"] and float(r["x0"]) > 0]
    sample = arrays(selected, hosts)
    all_rows = np.ones(len(selected), dtype=bool)
    masks = {
        "all": all_rows,
        "before_Oct_2019": sample["t0"] < 58757,
        "host_redshift": sample["galaxy_z"],
        "normal_subtype": sample["normal"],
        "z_at_least_0.025": sample["z"] >= 0.025,
    }
    diag = {label: internal(sample, mask) for label, mask in masks.items()}
    diag["heliocentric_sensitivity"] = internal(sample, all_rows, "heliocentric")
    alternate = lightcurve_sensitivity(selected, hosts, sources)
    angular = sky_sensitivity(sample)
    joint = JointFit(skies["Dovekie"], sample)
    np.testing.assert_allclose(
        np.expm1(-skies["Dovekie"].nz), [float(r["zHD"]) for r in cats["Dovekie"]], atol=2e-14
    )
    delta = 0.123
    probe = sample["mag"] / sample["sigma"]
    projected = probe - joint.zdesign @ (joint.xplus @ probe)
    shifted = probe + delta / sample["sigma"]
    np.testing.assert_allclose(shifted - joint.zdesign @ (joint.xplus @ shifted), projected, atol=1e-10)
    analysis = {}
    for cmb_name, (filename, source_name) in CMB.items():
        record = des.prior.SOURCES[filename]
        with (des.C14 / filename).open("rb") as archive:
            if hashlib.file_digest(archive, "sha256").hexdigest() != record["sha256"]:
                raise ValueError(f"Incorrect CMB file: {filename}")
        sources[filename] = record
        compression = des.prior.chain_prior(des.C14, des.C12, source_name, "LCDM")
        fits = {}
        for choice in ["DES only", "legacy", "ZTF free intercept", "ZTF with free radial trend"]:
            fits[choice] = {m: joint.fit(m, compression, choice) for m in ("LCDM", "CPL")}
            fits[choice]["CPL_chi2_gain"] = fits[choice]["LCDM"]["chi2"] - fits[choice]["CPL"]["chi2"]
            fits[choice]["gain_relative_to_DES_only"] = (
                fits[choice]["CPL_chi2_gain"] - fits["DES only"]["CPL_chi2_gain"]
            )
        analysis[cmb_name] = dict(compression=compression, fits=fits)
    return dict(
        sources=sources,
        articles={
            "release": "https://arxiv.org/abs/2409.04346",
            "scene_photometry": "https://arxiv.org/abs/2509.04073",
            "conditional_H0_analysis": "https://arxiv.org/abs/2610.36051",
            "collaboration_calibration_response": "https://arxiv.org/abs/2611.07794",
        },
        counts=dict(
            release=len(rows),
            both_public_flags=len(flags),
            both_flags_z_lt_006=len(near),
            near_flagged_peculiar=sum(r["sn_type"] == "snia-pec" for r in near),
            near_nonpeculiar_missing_x0=sum(not r["x0"] for r in near if r["sn_type"] != "snia-pec"),
            after_removing_peculiar_and_unavailable_amplitude=len(selected),
            nearby_legacy_removed=len(joint.sky.mb) - len(joint.high.mb),
            DES_retained=len(joint.high.mb),
            ZTF_zhel_interval=[float(sample["z"].min()), float(sample["z"].max())],
            selected_class=dict(Counter(r["sn_type"] for r in selected)),
            selected_redshift_sources=dict(Counter(r["source"] for r in selected)),
        ),
        selected_ztf_ids=[r["ztfname"] for r in selected],
        overlap=pair,
        direct_comparison="Matched by IAU/ZTF alias or transient coordinates (30 arcsec candidate search); confirmed within 15 arcsec, seven peak days and 0.005 in heliocentric redshift. mB = 10.635 - 2.5 log10(x0). Raw magnitudes and common alpha=0.14, beta=3.1 Tripp contrasts retain an unknown relative intercept. Calibrated distance differences are unidentified. Two shared stars also permit an intercept-free difference of their contrasts.",
        paired_differential=dict(
            order=[r["IAU"] for r in shared],
            conditional_two_star_common_Tripp_offset_mag=paired_mean,
            conditional_two_star_fit_only_SE_mag=1 / np.sqrt(inv_var.sum()),
            two_star_assumptions="Shared Tripp slopes, unit transfer of the two fitted SALT systems, independent measurement covariance; excludes color-law, bandpass, calibration and other shared systematic uncertainties. Relative to Pantheon+ catalog magnitudes; no direct DES calibrator.",
            ZTF_Tripp_second_minus_first_mag=ztf_relative,
            P_published_MU_second_minus_first_mag=pantheon_relative,
            delta_relative_distance_mag=ztf_relative - pantheon_relative,
            second_minus_first_common_Tripp_mag=float(
                np.diff([r["delta_common_Tripp_mag"] for r in pair["Pantheon+"]["matches"]])[0]
            ),
        ),
        internal=diag,
        alternate_lightcurve_fits=alternate,
        sky_sensitivity=angular,
        joint=analysis,
        methods=dict(
            sample="Public quality and coverage flags both 1, heliocentric 0<z<0.06, explicit peculiar classes excluded, positive available x0. Includes untyped snia as well as snia-cosmo. No residual clipping. The release withholds light curves of very nearby normal events. Release overview counts refer to the authors' version/cuts. The volume-completeness argument for normal SNe does not remove calibration or redshift error.",
            internal="Flat LCDM reference H0=68, physical baryon and CDM densities 0.0224,0.12; sum mnu=0.06 eV. Use heliocentric luminosity prefactor, Solar CMB dipole correction to comoving redshift, no reconstructed velocity field. Fit mB minus predicted distance with profiled intercept, stretch, color, high-mass indicator (logmass >=10) and missing host indicator. Fit an additive redshift slope and equatorial Cartesian magnitude dipole simultaneously. Positive dipole direction means fainter. HC3 and diagonal three-dof tests omit correlated flows, spatial calibration structure and look-elsewhere effects.",
            uncertainties="Fixed diagonal SALT covariance propagated at alpha=0.14, beta=3.1 including all three off-diagonals; add 0.145 mag intrinsic scatter, published redshift error and 300 km/s uncorrelated peculiar velocity in quadrature. Mean standardization coefficients independently profiled. No ZTF systematic covariance or cross-survey calibration prior supplied. Diagnostics conditional on this working covariance.",
            joint="DES high subset is IDSURVEY=10 and zHD >=0.1 with the corresponding marginal block of the full Dovekie covariance. Each catalog has its own intercept. Compare 13 DESI DR2 BAO plus either a Planck PR4 HiLLiPoP or an ACT DR6 + tau-prior Gaussian compression from official LCDM chains in (omega_b,omega_c,100*theta_MC), marginalized over log amplitude. CAMB background recomputed at every trial. Flat geometry, fixed early physics. No secondary CMB lensing or growth likelihood. Cross-block covariance assumed zero. CPL adds (w0,wa). The extra radial nuisance is an empirical diagnostic of redshift-dependent systematics. Formal chi-square gains are conditional on the compression and covariance, not posterior odds.",
            calibration="An additive shift to every ZTF magnitude is exactly absorbed by its own intercept. A separate instrumental correction (forced vs scene photometry) cannot establish the DES/ZTF zero point. The collaboration also reports field-, epoch-, and bandpass-dependent effects. The two shared Pantheon+ events do not establish a precision transfer to the DES scale.",
        ),
    )


def plot(d):
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False})
    fig, panels = plt.subplots(2, 2, figsize=(12, 8.8), layout="constrained")
    a, b, c, e = panels.flat
    dark = "#073f50"
    teal = "#007e78"
    clay = "#ab5133"
    grey = "#586975"
    fig.suptitle(
        "Can ZTF supply an independent nearby distance anchor?",
        x=0.03,
        ha="left",
        fontsize=21,
        fontweight="bold",
        color=dark,
    )
    a.set_title("Shared explosions with ZTF DR2", loc="left", fontweight="bold")
    names = ["Dovekie", "Pantheon+"]
    for i, n in enumerate(names):
        m = d["overlap"][n]["matches"]
        a.barh(i, len(m), height=0.36, color=teal)
        a.text(len(m) + 0.05, i, str(len(m)), va="center", fontweight="bold")
    a.set(
        yticks=[0, 1],
        yticklabels=names,
        xlim=(0, 2.7),
        xticks=[0, 1, 2],
        xlabel="Distinct events passing position, date and redshift checks",
    )
    a.invert_yaxis()
    b.set_title("Relative Hubble residuals", loc="left", fontweight="bold")
    for label, title, col in [
        ("all", "All selected", teal),
        ("before_Oct_2019", "Before October 2019", clay),
    ]:
        fit = d["internal"][label]
        bins = fit["bin_means"]
        z = np.array([r["z"] for r in bins])
        b.errorbar(
            z, [r["mmag"] for r in bins], yerr=[r["se"] for r in bins], fmt="o", ms=4, color=col, label=title
        )
        b.plot(z, (z - 0.04) / 0.01 * fit["slope_mmag_per_0p01"], c=col, alpha=0.7)
    b.axhline(0, c=grey, lw=0.6)
    b.set(xlabel="Heliocentric redshift", ylabel="Standardized residual (mmag)")
    b.legend(frameon=False)
    c.set_title("Angular residual dipole in the CMB frame", loc="left", fontweight="bold")
    for i, (k, label) in enumerate(
        [
            ("all", "All selected"),
            ("before_Oct_2019", "Before Oct. 2019"),
            ("host_redshift", "Galaxy redshift"),
            ("normal_subtype", "Normal subtype"),
        ]
    ):
        r = d["internal"][k]
        c.barh(i, r["dipole_mmag"], height=0.4, color=teal)
        c.text(r["dipole_mmag"] + 0.5, i, f"p = {r['dipole_p_df3']:.2g}", va="center", fontsize=9)
    c.set(
        yticks=range(4),
        yticklabels=["All selected", "Before Oct. 2019", "Galaxy redshift", "Normal subtype"],
        xlabel="Best-fit dipole amplitude (mmag)",
    )
    c.set_xlim(0, c.get_xlim()[1] * 1.4)
    c.invert_yaxis()
    e.set_title("Joint fits with high-redshift DES and BAO", loc="left", fontweight="bold")
    for i, (k, group) in enumerate(d["joint"].items()):
        choices = ["DES only", "legacy", "ZTF free intercept", "ZTF with free radial trend"]
        e.plot(
            [group["fits"][w]["CPL_chi2_gain"] for w in choices],
            np.arange(4) + 0.15 * (i - 0.5),
            "o" if i == 0 else "D",
            ms=6,
            color=[teal, clay][i],
            label=k,
        )
    e.set(
        yticks=range(4),
        yticklabels=[
            "No nearby anchor",
            "Legacy anchor",
            "ZTF, free zero point",
            "ZTF, free zero point + slope",
        ],
        xlabel="χ² improvement from two evolving-dark-energy parameters",
    )
    e.invert_yaxis()
    e.legend(frameon=False, fontsize=8, loc="lower center", bbox_to_anchor=(0.5, -0.34), ncol=2)
    fig.supxlabel(
        "Floating ZTF zero point  ·  Dipole p-values assume diagonal errors and omit correlated flows  ·  CMB posteriors compressed to three parameters",
        fontsize=8,
        color=grey,
    )
    for ax in panels.flat:
        ax.spines[["left", "bottom"]].set_color("#9eaaad")
    fig.savefig(FIGURE, dpi=180, facecolor="white")
    plt.close(fig)


def verify(result):
    replay = collect()
    des.equivalent(replay, result)
    dd = result["paired_differential"]
    raw = np.diff(
        [r["ZTF_Tripp_minus_P_corrected_apparent_mag"] for r in result["overlap"]["Pantheon+"]["matches"]]
    )[0]
    np.testing.assert_allclose(raw, dd["delta_relative_distance_mag"], atol=1e-10)
    assert result["counts"]["release"] == 3628
    assert result["overlap"]["Dovekie"]["n_distinct_matched"] == 0
    assert {r["IAU"] for r in result["overlap"]["Pantheon+"]["matches"]} == {"2018aye", "2018fop"}
    assert len(set(result["selected_ztf_ids"])) == result["internal"]["all"]["n"]
    assert result["counts"]["DES_retained"] + result["counts"]["nearby_legacy_removed"] == 1820
    for group in result["joint"].values():
        for row in group["fits"].values():
            for m in ("LCDM", "CPL"):
                assert np.isclose(sum(row[m]["chi2_blocks"].values()), row[m]["chi2"])
            assert row["CPL_chi2_gain"] >= -1e-6
        for m in ("LCDM", "CPL"):
            assert (
                group["fits"]["ZTF with free radial trend"][m]["chi2"]
                <= group["fits"]["ZTF free intercept"][m]["chi2"] + 1e-6
            )
    assert FIGURE.read_bytes().startswith(b"\x89PNG")
    print(
        f"Verified {len(result['sources'])} source hashes, matching and exclusion ledger, ZTF diagnostics, all 16 joint fits and figure."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.build:
        output = collect()
        RESULT.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n")
        plot(output)
    if args.verify or not args.build:
        verify(json.loads(RESULT.read_text()))
