#!/usr/bin/env python3
"""
Round 1 Publication-Quality Plots (sdp-neon-3)
===============================================
Generates:
  1. plots/round1_island_g2_g3.png : 2D (g_2/g_0, g_3/g_0) EFT islands in D = 4, 5, 10
     as null constraints N_null = 1, 2, 5, 9 shrink around Virasoro-Shapiro.
  2. plots/round1_grav_bound_D.png : Gravitational g_0 M^6 / (8 pi G) upper bounds vs
     dimension D = 4..10 (strict D >= 5 autoconvolution + Askey rational certs +
     IR-regulated D = 4 bounds) vs Virasoro-Shapiro (2 zeta(3) = 2.4041).
  3. plots/round1_4d_smearing.png  : 2x2 figure of optimal D = 4 smearing functions,
     impact-parameter Hankel positivity (including Bochner negative witness for b > b_max),
     (m, J) spectral positivity heatmap, and logarithmic IR-cutoff scaling.
"""

import json
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Polygon

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
RESULTS_DIR = os.path.join(ROOT, "results")
PLOTS_DIR = os.path.join(ROOT, "plots")
os.makedirs(PLOTS_DIR, exist_ok=True)

# Clean publication styling
plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10.5,
    "axes.titlesize": 12,
    "axes.titleweight": "bold",
    "axes.labelsize": 11,
    "legend.fontsize": 9,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "figure.dpi": 200,
})


def plot_island_g2_g3(sdp_data, certs_data):
    vs = sdp_data["formula_verification"]["virasoro_shapiro_exact"]
    vs_x, vs_y = vs["g2_over_g0"], vs["g3_over_g0"]

    fig, axes = plt.subplots(1, 3, figsize=(15.5, 5.2), sharey=True)
    dims = [4, 5, 10]
    d_levels = [
        ("1", r"$N_{\mathrm{null}}=1\ (d\leq 1)$", "#b3cde3", "#6497b1", 0.45),
        ("2", r"$N_{\mathrm{null}}=2\ (d\leq 2)$", "#6baed6", "#3182bd", 0.55),
        ("4", r"$N_{\mathrm{null}}=5\ (d\leq 4)$", "#2171b5", "#08519c", 0.65),
        ("6", r"$N_{\mathrm{null}}=9\ (d\leq 6)$", "#08306b", "#041a3d", 0.80),
    ]

    for ax, D in zip(axes, dims):
        isl_D = sdp_data["islands_2d_g2_g3"][str(D)]
        for d_key, label, fc, ec, alpha in d_levels:
            if d_key not in isl_D:
                continue
            verts = np.array(isl_D[d_key]["vertices"])
            area = isl_D[d_key]["area"]
            poly = Polygon(
                verts,
                closed=True,
                facecolor=fc,
                edgecolor=ec,
                linewidth=1.5 if d_key != "6" else 2.0,
                alpha=alpha,
                label=f"{label} (A={area:.3f})",
            )
            ax.add_patch(poly)

        # Virasoro-Shapiro star
        ax.scatter(
            [vs_x], [vs_y],
            marker="*", s=260, color="#f5b800", edgecolor="#222222", linewidth=1.1,
            zorder=10, label=r"Virasoro–Shapiro ($\zeta(5)/2\zeta(3), \zeta(3)$)" if D == 4 else None,
        )
        # Unitary pole model f_pole = 1/((1-s)(1-t)(1-u))
        ax.scatter(
            [0.5], [1.0],
            marker="D", s=65, color="#e63946", edgecolor="#222222", linewidth=0.9,
            zorder=9, label=r"$f_{\mathrm{pole}} = [(1-s)(1-t)(1-u)]^{-1}$" if D == 4 else None,
        )

        # Annotate tightest g3/g0 bound
        u3_d6 = sdp_data["ratio_bounds"][str(D)]["6"]["g3_over_g0"][1]
        ax.axhline(u3_d6, color="#08306b", linestyle=":", linewidth=1.0, alpha=0.8)
        ax.text(
            0.015, u3_d6 + 0.025,
            rf"$\max(g_3/g_0) \leq {u3_d6:.4f}$",
            fontsize=9, color="#08306b", fontweight="bold",
        )

        ax.set_title(rf"$D = {D}$ Spacetime Dimensions")
        ax.set_xlabel(r"$g_2 / g_0$")
        ax.set_xlim(-0.02, 0.54)
        ax.set_ylim(-0.18, 1.56)
        ax.legend(loc="lower right", framealpha=0.92, fontsize=8.3)

    axes[0].set_ylabel(r"$g_3 / g_0$")
    fig.suptitle(
        r"2D Gravitational EFT Islands in $(g_2/g_0,\, g_3/g_0)$ Space via Crossing Null Constraints",
        fontsize=13.5, fontweight="bold", y=0.99,
    )
    plt.tight_layout(rect=[0, 0, 1, 0.95])
    out_path = os.path.join(PLOTS_DIR, "round1_island_g2_g3.png")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved -> {out_path}")


def plot_grav_bound_D(sdp_data, certs_data, smearing_4d):
    vs_g0 = sdp_data["formula_verification"]["virasoro_shapiro_exact"]["g0"]

    dims_5_10 = [5, 6, 7, 8, 9, 10]
    sdp_vals = [sdp_data["grav_bounds_D_ge_5"][str(D)]["g0_upper_bound"] for D in dims_5_10]

    # Exact rational Askey certs
    askey_dims = [int(k) for k in sorted(certs_data["grav_certs_askey"].keys(), key=int)]
    askey_vals = [certs_data["grav_certs_askey"][str(D)]["bound_float"] for D in askey_dims]

    fig, ax = plt.subplots(figsize=(9.5, 5.8))

    # Shaded excluded region for D >= 5
    ax.fill_between(dims_5_10, sdp_vals, 22.0, color="#d62828", alpha=0.10, label=r"Excluded ($D \geq 5$, IR-finite SDP)")

    # Main D >= 5 autoconvolution SDP curve
    ax.plot(
        dims_5_10, sdp_vals,
        "o-", color="#1d3557", linewidth=2.4, markersize=8,
        label=r"Autoconvolution SDP upper bound ($D \geq 5$, $\forall b \geq 0$)",
        zorder=6,
    )
    for D, val in zip(dims_5_10, sdp_vals):
        ax.annotate(
            f"{val:.2f}",
            xy=(D, val), xytext=(0, 8), textcoords="offset points",
            ha="center", fontsize=9, fontweight="bold", color="#1d3557",
        )

    # Exact rational 50-dps Askey Lean certificates
    ax.scatter(
        askey_dims, askey_vals,
        marker="D", s=75, color="#2a9d8f", edgecolor="#111111", linewidth=0.9, zorder=7,
        label=r"50-digit certified exact rational Askey bound ($\mathbb{Q}$, Lean-ready)",
    )
    for D, val in zip(askey_dims, askey_vals):
        ax.annotate(
            f"{val:.2f} (Q)",
            xy=(D, val), xytext=(14, 2), textcoords="offset points",
            ha="left", fontsize=8.5, color="#1b6b61",
        )

    # D = 4 IR-regulated bounds (explicitly labeled!)
    if smearing_4d is not None:
        scr = smearing_4d["method_A_strict_autoconv"]["screened_pole_bounds"]
        d4_show = [r for r in scr if r["m_IR"] in (0.2, 0.1, 0.05)]
        d4_colors = ["#e76f51", "#f4a261", "#e9c46a"]
        d4_markers = ["s", "^", "v"]
        for row, col, mk in zip(d4_show, d4_colors, d4_markers):
            if row["g0_upper_bound"] <= 21.0:
                ax.scatter(
                    [4.0], [row["g0_upper_bound"]],
                    marker=mk, s=90, color=col, edgecolor="#222222", linewidth=0.9, zorder=8,
                    label=rf"$D=4$ IR-screened ($m_{{\mathrm{{IR}}}}/M={row['m_IR']:g}$): $\leq {row['g0_upper_bound']:.2f}$",
                )
        # Also mark Method B b_max = 10, 20 if finite and in range
        bm = smearing_4d["method_B_massless_bmax"]["b_max_bounds"]
        for row in bm[:2]:
            if row["g0_upper_bound"] <= 21.0:
                ax.scatter(
                    [4.12], [row["g0_upper_bound"]],
                    marker="P", s=85, color="#6d597a", edgecolor="#222222", linewidth=0.8, zorder=8,
                    label=rf"$D=4$ massless $b \leq {int(row['b_max'])}$: $\leq {row['g0_upper_bound']:.2f}$",
                )
        ax.axvline(4.5, color="#888888", linestyle=":", linewidth=1.1)
        ax.text(
            4.05, 15.6,
            "D=4 IR-log\nregime\n(Bochner\nobstruction)",
            fontsize=8.3, ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.3", facecolor="#fff3e0", edgecolor="#e76f51", alpha=0.92),
        )

    # Virasoro-Shapiro line
    ax.axhline(vs_g0, color="#f5b800", linestyle="--", linewidth=2.2, zorder=5,
               label=rf"Virasoro–Shapiro: $g_0 = 2\zeta(3) \approx {vs_g0:.4f}$")
    ax.axhline(0.0, color="#222222", linewidth=1.0)

    ax.set_xlabel(r"Spacetime Dimension $D$")
    ax.set_ylabel(r"Gravitational Wilson Coupling $g_0 M^6 / (8\pi G)$")
    ax.set_title(r"Gravitational Upper Bounds on $g_0 M^6 / (8\pi G)$ vs Spacetime Dimension $D$")
    ax.set_xticks([4, 5, 6, 7, 8, 9, 10])
    ax.set_xlim(3.55, 10.65)
    ax.set_ylim(0.0, 21.5)
    ax.legend(loc="upper right", framealpha=0.94, fontsize=8.4)

    plt.tight_layout()
    out_path = os.path.join(PLOTS_DIR, "round1_grav_bound_D.png")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved -> {out_path}")


def plot_4d_smearing(smearing_4d):
    vs_g0 = smearing_4d["virasoro_shapiro_g0"]
    prof_A = smearing_4d["method_A_strict_autoconv"]["featured_profile_mIR_1e-2"]
    prof_B = smearing_4d["method_B_massless_bmax"]["featured_bmax_40"]
    scr_rows = smearing_4d["method_A_strict_autoconv"]["screened_pole_bounds"]
    bm_rows = smearing_4d["method_B_massless_bmax"]["b_max_bounds"]
    c_log_min = smearing_4d["method_A_strict_autoconv"]["universal_c_log_min"]
    c0_min = smearing_4d["method_A_strict_autoconv"]["universal_c0_at_min_clog"]

    fig, axes = plt.subplots(2, 2, figsize=(13.5, 10.2))

    # Panel (a): Optimal D=4 smearing functions f_{-2}(p) and f_0(p)
    ax = axes[0, 0]
    p_A = np.array(prof_A["p"])
    f_m2_A = np.array(prof_A["f_m2"])
    f_0_A = np.array(prof_A["f_0"])
    # Normalize each curve by its max for clear visual comparison
    ax.plot(p_A, f_m2_A / np.max(np.abs(f_m2_A)), color="#1d3557", linewidth=2.2,
            label=r"Method A: $f_{-2}(p) / \max f_{-2}$ ($m_{\mathrm{IR}}=10^{-2}$)")
    ax.plot(p_A, f_0_A / np.max(np.abs(f_0_A)), color="#e63946", linewidth=2.0, linestyle="--",
            label=r"Method A: $f_0(p) / \max f_0$ ($\int f_0 = 1$)")
    if prof_B is not None:
        p_B = np.array(prof_B["p"])
        f_m2_B = np.array(prof_B["f_m2"])
        ax.plot(p_B, f_m2_B / np.max(np.abs(f_m2_B)), color="#2a9d8f", linewidth=1.8, linestyle=":",
                label=r"Method B: $f_{-2}(p)/\max$ ($b_{\max}=40$, $O(p^2)$)")
    ax.set_title(r"(a) Optimal $D=4$ Momentum-Space Smearing Functions")
    ax.set_xlabel(r"Momentum transfer $p = \sqrt{-t} / M \in [0, 1]$")
    ax.set_ylabel(r"Normalized smearing amplitude")
    ax.set_xlim(0.0, 1.0)
    ax.legend(loc="upper right", framealpha=0.92, fontsize=8.5)

    # Panel (b): Impact-parameter Hankel transform f_hat(b)
    ax = axes[0, 1]
    b_A = np.array(prof_A["b_grid"])
    fh_A = np.array(prof_A["f_hat"])
    ax.plot(b_A, fh_A / fh_A[0], color="#1d3557", linewidth=2.2,
            label=r"Method A: $\hat{f}_{-2}(b)/\hat{f}_{-2}(0) \geq 0$ ($\forall b \geq 0$)")
    if prof_B is not None:
        b_B = np.array(prof_B["b_grid"])
        fh_B = np.array(prof_B["f_hat"])
        # Zoom inset or dual plotting: scale by fh_B[0]
        ax.plot(b_B, fh_B / max(1e-12, abs(fh_B[0])), color="#e76f51", linewidth=1.8, linestyle="--",
                label=r"Method B ($b_{\max}=40$): negative Bochner tail at $b>40$")
        ax.axvline(40.0, color="#e76f51", linestyle=":", linewidth=1.3, alpha=0.8)
        # Inset zoom showing Method A >= 0 vs Method B negative Bochner witness at b > 40
        axins = ax.inset_axes([0.38, 0.28, 0.57, 0.36])
        axins.plot(b_A, fh_A / fh_A[0], color="#1d3557", linewidth=1.6)
        axins.plot(b_B, fh_B / max(1e-12, abs(fh_B[0])), color="#e76f51", linewidth=1.5, linestyle="--")
        axins.axvline(40.0, color="#e76f51", linestyle=":", linewidth=1.1)
        axins.axhline(0.0, color="#222222", linewidth=0.9)
        axins.set_xlim(32.0, 75.0)
        axins.set_ylim(-0.006, 0.006)
        axins.set_title("Zoom: Bochner dip ($b > 40$)", fontsize=8.0, pad=2)
        axins.tick_params(labelsize=7.5)
    ax.axhline(0.0, color="#222222", linewidth=1.0)
    ax.set_title(r"(b) Impact-Parameter Hankel Transform $\hat{f}_{-2}(b) = \int_0^1 f_{-2}(p) J_0(pb)\, dp$")
    ax.set_xlabel(r"Impact parameter $b = 2J/m$")
    ax.set_ylabel(r"Normalized $\hat{f}_{-2}(b)$")
    ax.set_xlim(0.0, 80.0)
    ax.set_ylim(-0.08, 1.08)
    ax.legend(loc="upper right", framealpha=0.92, fontsize=8.5)

    # Panel (c): Spectral positivity heatmap across (m, J)
    ax = axes[1, 0]
    m_plot = np.array(prof_A["m_plot"])
    J_plot = np.array(prof_A["J_plot"])
    spec = np.array(prof_A["spec_grid"])
    # Plot log10(max(spec, 1e-10)) so all positive orders of magnitude are visible
    spec_log = np.log10(np.maximum(spec, 1e-8))
    im = ax.pcolormesh(m_plot, J_plot, spec_log, shading="auto", cmap="viridis")
    cbar = fig.colorbar(im, ax=ax, pad=0.02)
    cbar.set_label(r"$\log_{10} \Lambda(m^2, J)$  (strictly $> 0$ everywhere)")
    ax.set_xscale("log")
    ax.set_title(r"(c) $D=4$ Spectral Positivity Profile $\Lambda(m^2, J) \geq 0$ ($m_{\mathrm{IR}}=10^{-2}$)")
    ax.set_xlabel(r"Mass $m / M$")
    ax.set_ylabel(r"Even Spin $J$")

    # Panel (d): Logarithmic IR-cutoff scaling vs Virasoro-Shapiro
    ax = axes[1, 1]
    logs_A = [r["log_M_over_mIR"] for r in scr_rows]
    vals_A = [r["g0_upper_bound"] for r in scr_rows]
    ax.plot(logs_A, vals_A, "o-", color="#1d3557", linewidth=2.2, markersize=7,
            label=r"Method A: Screened pole $1/(p^2+m_{\mathrm{IR}}^2)$ ($\forall b \geq 0$)")

    # Asymptotic universal slope line
    x_line = np.linspace(1.5, max(logs_A), 50)
    y_asymp = c_log_min * x_line + c0_min
    ax.plot(x_line, y_asymp, "--", color="#457b9d", linewidth=1.6,
            label=rf"Asymptotic slope $c_{{\log}}^{{\min}} \log(M/m_{{\mathrm{{IR}}}}) + c_0$ ($c_{{\log}}={c_log_min:.2f}$)")

    if bm_rows:
        logs_B = [r["log_b_max"] for r in bm_rows]
        vals_B = [r["g0_upper_bound"] for r in bm_rows]
        ax.plot(logs_B, vals_B, "s--", color="#2a9d8f", linewidth=2.0, markersize=7,
                label=r"Method B: Massless $1/p^2$ on $b \leq b_{\max}$ vs $\log(b_{\max})$")

    ax.axhline(vs_g0, color="#f5b800", linestyle="--", linewidth=2.2,
               label=rf"Virasoro–Shapiro: $g_0 = 2\zeta(3) \approx {vs_g0:.4f}$")
    ax.set_title(r"(d) $D=4$ Logarithmic IR Scaling of $g_0 M^6 / (8\pi G)$ Upper Bound")
    ax.set_xlabel(r"IR log scale: $\log(M / m_{\mathrm{IR}})$ or $\log(b_{\max})$")
    ax.set_ylabel(r"Upper bound on $g_0 M^6 / (8\pi G)$")
    ax.set_yscale("log")
    ax.legend(loc="lower right", framealpha=0.92, fontsize=8.3)

    fig.suptitle(
        r"$D = 4$ Smeared Gravitational S-Matrix Bootstrap: IR Regularization, Hankel Positivity & Bochner Obstruction",
        fontsize=13, fontweight="bold", y=0.99,
    )
    plt.tight_layout(rect=[0, 0, 1, 0.96])
    out_path = os.path.join(PLOTS_DIR, "round1_4d_smearing.png")
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved -> {out_path}")


def main():
    with open(os.path.join(RESULTS_DIR, "round1_sdp_bounds.json")) as f:
        sdp_data = json.load(f)
    with open(os.path.join(RESULTS_DIR, "round1_lean_certs.json")) as f:
        certs_data = json.load(f)
    smearing_path = os.path.join(RESULTS_DIR, "round1_4d_smearing_data.json")
    smearing_4d = None
    if os.path.exists(smearing_path):
        with open(smearing_path) as f:
            smearing_4d = json.load(f)

    plot_island_g2_g3(sdp_data, certs_data)
    plot_grav_bound_D(sdp_data, certs_data, smearing_4d)
    if smearing_4d is not None:
        plot_4d_smearing(smearing_4d)


if __name__ == "__main__":
    main()
