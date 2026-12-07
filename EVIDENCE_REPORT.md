# Gravitational S-Matrix Bootstrap — Verified Evidence Report

**Date:** 2026-12-06
**Workspace:** `research/grav-smatrix-bootstrap/`
**Team:**
- **`theorist-fable`** (Claude Fable 5.2, High): Analytic $D$-dimensional dispersion relations, crossing null hierarchy, $D=4$ smearing theory, and the exact Virasoro–Shapiro truncated telescoping identity (143+ numerical verification checks to $\le 10^{-18}$).
- **`solver-astra`** (GPT Astra 6.2, High): Exact rational SDP/LP bootstrap across Rounds 1–3, $D \ge 5$ Askey/Euclidean-ball-autocorrelation tensor-Bernstein certificates, degree-8 crossing-null islands, $D=4$ flat-space obstruction + screened-pole certificates, and master synthesis plots.
- **`lean-neon-1`** (Gemini 4 Neon, High): **4,762 lines of Lean 4.36 + Mathlib** across 7 modules (`lake build`: 7,110 jobs, **zero `sorry`, zero custom axioms, zero `native_decide`**).
- **`verifier-neon-2`** (Gemini 4 Neon, High): Track 2 non-string deformation sweep (31 EFT models verified to 50 digits via 2D Cauchy contour integration) + **19 exact rational partial-wave unitarity counterexample witnesses** (`Q[x]` identical + `< 1e-45` `mpmath` cross-checked).
- **`sdp-neon-3`** (Gemini 4 Neon, High): Independent fixed-$t$ / $D=4..10$ strict all-$b \ge 0$ Jacobi autoconvolution SDP, breaking below $5.0$ in $D=10$ (exact $\mathbb{Q}$ Askey bound $4.9651$, SDP $3.4004$), $D=10$ $g_3/g_0 \le 1.2237$ (1.8% from string theory), and $D=4$ Bochner dip visualization.

---

## Executive Answer: What Did We Prove About String Theory & Quantum Gravity?

We attacked the $\mathcal{R}^4$-stripped maximally supersymmetric 4-graviton scattering amplitude $f(s,t) = \frac{1}{stu} + g_0 + g_2\sigma_2 + g_3\sigma_3 + g_4\sigma_2^2 + \dots$ ($8\pi G = 1$, UV mass gap $M = 1$, $\sigma_2 = s^2+t^2+u^2$, $\sigma_3 = stu$), with Type II closed superstring (Virasoro–Shapiro) at:
$$g_0^{\text{VS}} = 2\zeta(3) \approx 2.404114, \qquad \frac{g_2^{\text{VS}}}{g_0^{\text{VS}}} = \frac{\zeta(5)}{2\zeta(3)} \approx 0.431314, \qquad \frac{g_3^{\text{VS}}}{g_0^{\text{VS}}} = \zeta(3) \approx 1.202057, \qquad \frac{g_4^{\text{VS}}}{g_0^{\text{VS}}} = \frac{\zeta(7)}{4\zeta(3)} \approx 0.209713.$$

### Four Hard, Machine-Verified Conclusions

1. **Causality + unitarity + crossing compress gravitational EFT into a razor-thin sliver right around String Theory — and Lean 4 formally proves it.**
   - In $D=10$, degree-8 crossing-null constraints force $g_3 / g_0 \ge -\frac{9}{500000} = -0.0000180$ (**proven inside the Lean 4 kernel**, `BoundsR2.g3_lower_deg8_D10`; Astra's exact $\mathbb{Q}$ witness reaches $-0.000016498$), while $g_3 / g_0 \le \frac{127}{100} = 1.270$ is proven in Lean (`Bounds.g3_upper_D10`) and $d_{\max}=6$ SDP pushes the ceiling to **$1.2237$** — within **1.8%** of Virasoro–Shapiro's $1.2021$.
   - Absolute gravitational upper bounds on $g_0 M^6 / (8\pi G)$ shrink dramatically with spacetime dimension $D$:

   | Dimension $D$ | Virasoro–Shapiro $g_0^{\text{VS}}$ | Strict All-$b \ge 0$ SDP Upper Bound | Best 50-dps / Replay-Certified Exact $\mathbb{Q}$ Bound | Lean 4 Kernel-Proven $g_3/g_0$ Interval |
   |---:|---:|---:|---:|:---:|
   | **4** | $2.4041$ | IR-log obstructed ($c_{\log}^{\min} = 9.757$ screened) | $\le \frac{70}{3}\log(1/\mu)$ (screened, **Lean-proved!**) | $\left[-\frac{11}{500000},\; \frac{67}{50}\right] = [-0.000022,\; 1.340]$ |
   | **5** | $2.4041$ | **$10.7150$** | **$13.4274$** (`sdp-neon-3`) / $16.0129$ (`solver-astra`) | $\left[-\frac{11}{500000},\; \frac{263}{200}\right] = [-0.000022,\; 1.315]$ |
   | **6** | $2.4041$ | **$5.9191$** | **$8.8762$** (`solver-astra`) / $9.0187$ (`sdp-neon-3`) | $\left[-\frac{3}{125000},\; \frac{13}{10}\right] = [-0.000024,\; 1.300]$ |
   | **7** | $2.4041$ | **$4.3844$** | — | — |
   | **8** | $2.4041$ | **$3.7173$** | — | — |
   | **9** | $2.4041$ | **$3.4309$** | — | — |
   | **10** | $2.4041$ | **$3.4004$** ($1.41\times$ VS!) | **$4.9651$** (`sdp-neon-3`) / $5.5617$ (`solver-astra`) | $\left[-\frac{9}{500000},\; \frac{127}{100}\right] = [-0.000018,\; 1.270]$ |

2. **String Theory is NOT unique at the 4-point tree level (explicit analytic proof).**
   - The 1-parameter crossing-symmetric, local, massless-graviton-pole-preserving, superconvergent ($o(s^{-2})$) satellite family
     $$f_{\text{sat1}}(s,t;\epsilon) = \left(1 - \epsilon \frac{stu}{(1+s)(1+t)(1+u)}\right) f_{\text{VS}}(s,t)$$
     is **analytically proven 100% partial-wave unitary for ALL $n \ge 1$, all even $J$, and all $D \le 10$ on $\epsilon \in [0, 1]$** (via exact residue factorization + Gegenbauer dilatation positivity + Gasper's linearization theorem), and numerically verified up to $n = 35$ on $\epsilon \in [-\frac{3}{2(D-2)}, 1]$.
   - It slides continuously along the razor-thin upper edge of the certified EFT island both below ($g_0 = 1.4041$ at $\epsilon = 1$) and above ($g_0 = 2.5916$ in $D=10$, $3.1541$ in $D=4$) Virasoro–Shapiro.
   - **Implication:** 4-point massless tree-level causality, crossing, and partial-wave unitarity alone cannot isolate String Theory uniquely — uniqueness (if it holds) requires additional constraints such as 5-point factorization, multi-particle/loop unitarity, or sharper Regge behavior.

3. **Conversely, $q$-deformed (Coon) logarithmic trajectories and super-critical dimensions are rigorously ruled out — proven in Lean 4.**
   - **Superstring critical dimension $D \le 10$:** Lean 4 proves `NoGo.open_superstring_nogo_D_ge_11` (no unitary expansion of $R_3^{\text{open}}$ for ANY $D \ge 11$).
   - **Infinitesimal 10D Coon no-go:** Lean 4 proves `NoGo.open_coon_D10_infinitesimal_nogo` — EVERY $q \in [9/10, 1)$ creates a negative-norm ghost at $(n=3, J=0)$ in $D=10$ (exact threshold $q > 0.87107$).
   - **Closed Coon families B1 & B2, $\eta=-1$ hypergeometric VS, Cheung–Remmen $r=4$, and out-of-range satellite $\epsilon \notin [-\frac{3}{2(D-2)}, 1]$:** All ruled out by exact rational Lean 4 no-go theorems in `GravBootstrap/NoGo.lean`.

4. **4D IR graviton-pole obstruction + exact Virasoro–Shapiro telescoping identity (both proven in Lean 4).**
   - In $D=4$ flat space, any regular radial smear with finite $1/p^2$ action must vanish as $\psi(p)/p \to 0$, forcing negative impact-parameter tails by Bochner/Hankel inversion. Lean 4 formally proves the exact `intervalIntegral` witness `GravityCert.fourD_smear_counterexample_J4_neg` ($\int_0^1 p(1-p)^4\,dp = \frac{1}{30} > 0$, while the $m^2=1, J=4$ kernel equals $-\frac{2047}{3063060} < 0$).
   - Under an explicitly labeled IR-screened graviton pole $\frac{1}{p^2+\mu^2}$, Lean 4 formally proves `GravityCert.g0_upper_screened_4d`: $g_0 \le \frac{70}{3}\log(1/\mu)$ for all $0 < \mu \le \frac{1}{2}$ (66 bivariate Bernstein terms kernel-verified $\ge 0$); strict all-$b$ 2D autoconvolution SDP lowers the minimal log slope to $c_{\log}^{\min} = 9.757$.
   - Lean 4 also formally proves `theorist-fable`'s exact truncated Virasoro–Shapiro telescoping identity (`GravityCert.vs_truncated_graviton_pole_identity`):
     $$\sum_{n=0}^{N-1} (2(n+1)+t)\left[\frac{(t+1)_n}{(n+1)!}\right]^2 = -\frac{1}{t}\left(1 - \left[\frac{(t+1)_N}{N!}\right]^2\right),$$
     showing both that every finite truncation of String Theory gives an exactly solvable IR-screened pole AND that **no finite spectrum can reproduce the exact massless graviton pole $-1/t$** (an infinite UV tower is mathematically mandatory).

---

## Independent Verification Ledger

| Check | Command / Artifact | Result |
|---|---|---|
| **Lean 4 Full Kernel Build** | `cd lean && lake build` | **PASS** — 7,110 jobs, 4,762 LOC across 7 modules |
| **Zero `sorry` / Zero Custom Axioms / Zero `native_decide`** | `grep -rnE "sorry\|axiom \|native_decide" GravBootstrap/` & `#print axioms` | **PASS** — All flagship theorems use ONLY `[propext, Classical.choice, Quot.sound]` |
| **Exact JSON Certificate Replay** | `cd python && .venv/bin/python synthesis.py --verify` | **PASS** — 376 deg-8 crossing faces + 3 $D$-specific gravity certificates + all Track 2 50-digit wall checks |
| **Virasoro–Shapiro Benchmark Sanity** | 50–85 digit `mpmath` + 2D Cauchy contour (`< 1e-50`) | **PASS** — $f_{\text{VS}}$ lies strictly inside every single proven bound and island |
| **Analytic Dispersion & Smearing Suite** | `theory/verify/verify_dispersion.py` (Fable 5.2) | **PASS** — 143+ checks verified to residuals $\le 10^{-18}$ |

## Key Artifacts
- **Lean 4 Library (`lean/GravBootstrap/`):** `Gegenbauer.lean`, `SumRules.lean`, `Bounds.lean`, `BoundsR2.lean`, `GravityCert.lean`, `NoGo.lean`
- **Theory (`theory/`):** `dispersion_sum_rules.md`, `smearing_4d.md`, `verify/verify_dispersion.py`
- **Numerics & Replay (`python/`, `results/`):** `bootstrap_sdp.py`, `bootstrap_round2.py`, `extract_lean_certs.py`, `synthesis.py`, `round1_bootstrap.py`, `round1_smearing_4d.py`, `track2/deformations.py`, `results/sdp_summary.json`, `results/lean_certificates_r2.json`, `results/round1_lean_certs.json`, `results/track2_unitarity_map.json`, `results/track2_nogo_witnesses.json`, `results/audit_track2.md`
- **Figures (`plots/`):** `master_ratio_islands.png`, `master_absolute_islands.png`, `master_g0.png`, `master_summary.png`, `round1_grav_bound_D.png`, `round1_4d_smearing.png`
