# Hostile Referee Audit Report (`referee-neon`)

**Target Manuscript:** `research/grav-smatrix-bootstrap/paper/main.tex` (with `paper/references.bib`, `paper/README.md`, `lean/GravBootstrap/*.lean`, and `results/*.json`)  
**Referee Perspective:** Joint *JHEP* / *Physical Review Letters* / *CPP–ITP (Lean 4 Formal Verification)*  
**Audit Method:** Zero-trust line-by-line inspection of flagship Lean 4 structures and theorems, live `lake build` + `#print axioms` execution, live arXiv API query across all 52 eprints, independent recalculation of geometric wedges and Friedmann equations, and direct cross-check of `paper/main.tex` against disk `.lean` and `.json` artifacts.  
**Overall Verdict:** **MINOR REVISION REQUIRED BEFORE arXiv SUBMISSION** *(Conditional Accept upon fixing 3 Blockers and 5 Major items listed below; ZERO Lean kernel soundness flaws, ZERO `sorry`/custom axioms, and ZERO hallucinated arXiv IDs).*

---

## Executive Triage Table

| ID | Severity | File & Line(s) | Summary of Issue |
|---|---|---|---|
| **B1** | **BLOCKER** | `paper/references.bib:62` | Wrong author first names in `Henriksson2022` (`arXiv:2203.08164`): `McPeak, Ben` → **`McPeak, Brian`**; `Vichi, Andrea` → **`Vichi, Alessandro`**. |
| **B2** | **BLOCKER** | `paper/references.bib:346` | Wrong/fabricated author list in `VMBCERN2021` (`arXiv:2110.03943`): credits non-authors (`Milotti, E.`, `Pengo, R.`) and omits 7 real co-authors (`Soflau`, `Formaggio`, `Crapulli`, `Mariotti`, `Kunc`, `Marinelli`, `Andreotti`). |
| **B3** | **BLOCKER** | `paper/main.tex:480, 489, 503, 504` | Arithmetic error in Schwarzschild QNM damping forbidden plane fraction: manuscript states **`77.62%`** in 3 places, whereas the exact value (and the authors' own `results/phase6_sm_and_experiments.json:474`) is **`78.45%`** (off by $0.83$ pp). Also `81.84%` → **`81.85%`** (`json:466`). |
| **M1** | **MAJOR** | `lean/GravBootstrap/CosmologyPositivity.lean:729-745` | `nonminimal_enables_phantom_crossing` treats `Hdot` as an unconstrained free variable without enforcing the second Friedmann equation; its witness (`Hdot = -1/2`) implies unphysical stiff/superluminal background matter ($p_m = 0.63 > \rho_m = 0.38$, $w_m = 63/38 \approx 1.66$). Fixable cleanly by setting `Hdot = -3/20` (yielding exact dust $p_m = 0, \rho_m = 19/50 > 0, w_{\rm DE} = -135/131 < -1$). |
| **M2** | **MAJOR** | `paper/main.tex:613-616` | Undisclosed decoupling-limit gap: `main.tex` jumps directly from `scalar_csst_lower_bound` ($c_{sst} + \frac{3}{2\Lambda^2}c_{ss} \ge 0$) to $c_B \le 0$ via $c_{sst} \ge 0$, without stating that $c_{sst} \ge 0$ uses the Melville–Noller scale hierarchy $\Lambda_3/\Lambda_2 \to 0$ (suppressing $-\frac{3\Lambda_3^4}{2\Lambda_2^4}c_{ss} \sim -10^{-20}c_{ss}$) or `scalar_csst_nonneg_of_spin_ge_two`. |
| **M3** | **MAJOR** | `paper/main.tex:507` | Undefined/clashing notation in Table 5: writes `16\alpha_2 B^2, 16\alpha_1 B^2` instead of **`16 a_2 B^2, 16 a_1 B^2`** (Eq. (12) defines $a_1, a_2$ with $c_i = 4a_i$; $\alpha_1, \alpha_2$ are undefined and clash with gravitational $\alpha_3, \alpha_4$). |
| **M4** | **MAJOR** | `paper/main.tex:495, 503-504` | Overstated Lean attribution in Table 5 caption: claims all rows are *"proved in `RealWorld4D.lean`"*, but Rows 1–2 (`Re δω₂±` and `δΓ₂±` from Cano et al. 2021) are Python-only (`phase6_sm_benchmarks.py`). `RealWorld4D.lean` proves only the CKMS isospectrality splitting (`bh_ringdown_isospectrality_causal_bound`); `SpinningKerr.lean` proves Cano et al. 2024 $\chi=0$ `220_frequency_pair`. |
| **M5** | **MAJOR** | `paper/README.md:86, 95, 96, 119` | Broken standalone reproduction commands: (a) `#print axioms` fails with 3 `unknownIdentifier` errors due to missing nested namespaces (`InfiniteLevelTower.`, `QuintessenceBg.`, `KEssenceBg.`); (b) line 119 calls nonexistent `python/phase8_wgc_verify.py` instead of `python/track2/phase8_wgc_verify.py`. |
| **m1** | **MINOR** | `paper/main.tex:166, 206` | `InfiniteLevelTower` is attributed to `InfiniteSpectrum.lean`, whereas it is actually defined in `lean/GravBootstrap/UnconditionalGravity.lean:1203`. |
| **m2** | **MINOR** | `paper/main.tex:231-238` | `unconditional_tower_g0_bound_14_3` proves `T.g0 ≤ 14/3` (the `0 ≤ T.g0` half is `g0_nonneg_tower` in `Unconditional4D.lean:4014`), and `unconditional_g0_bound_sharp_D7`/`D10` are corollaries of the *pre-smeared* `InfiniteSpectrum` theorem (`unconditional_quantum_gravity_g0_bound_sharp`), not the pointwise `InfiniteLevelTower` theorem. |
| **m3** | **MINOR** | `paper/main.tex:615` | Writes $P_X \ge 0, P_{XX} \ge 0 \implies \dots, c_s^2 \le 1$; Lean's `kessence_positivity_subluminal` and `kessence_positivity_forbids_phantom` properly require strict $P_X > 0$ (since $P_X = 0$ makes $c_s^2 = 0/0$). |
| **m4** | **MINOR** | `paper/main.tex:384` | States `Unconditional4D.lean` has *"24 exported flagship theorems"*, whereas it has **25** public `theorem` declarations (plus 46 `lemma`s = 71). |
| **m5** | **MINOR** | `paper/main.tex:163, 531, 596` | Three polish slips: (a) line 163 formats model names `\lean{sat1}`, `\lean{HVS-sq}`, `\lean{HVS}` with `\lean{}` though they are not Lean identifiers; (b) line 531 writes `\Lambda_{90\%}` without tilde (cf. `\tilde\Lambda_{90\%}` on line 558); (c) line 596 writes `$|\delta\omega_{440}|, |\delta\tau_{440}| < 0.8$` whereas `phase8_kerr_ligo.py:285` uses one-sided `domega440 < 0.8 & dtau440 < 0.8` (equivalent on the `Uniform(-0.8, 2.0)` prior, but better stated literally). |
| **m6** | **MINOR** | `paper/references.bib:2-3, 358` | Stale pre-Phase-8 title in header comment (`references.bib:2-3`); slight title reordering on `HiBEF2024` (`2405.18063`). |
| **m7** | **MINOR** | `lean/GravBootstrap/Unconditional4DSpinning.lean:46-47` | Header docstring says `witness_4d_spinning_tower` uses `(+-)` spins `J = 4, 5` and `(++)` spin `J = 0`; actual code (lines 3598–3660) uses `(+-)` spin `J = 4` and `(++)` spins `J = 0, 4`. |
| **m8** | **MINOR** | `paper/main.tex:106, 114, 446` | Tone & transparency polish: (a) trim promotional *"world first"* phrasing in Table 1 for JHEP/PRL style; (b) state explicitly in §4.3 (`main.tex:446-469`) that the RN extremality and Wald entropy formulas in `WGC.lean` are encoded as algebraic definitions (independently verified by 64/64 SymPy/GR checks in `phase8_wgc_verify.py`), not derived from 4D Riemannian geometry inside Lean 4. |

---

## Check 1: Vacuous Lean 4 Theorem & Hypothesis Audit

### 1.1 `lean/GravBootstrap/UnconditionalGravity.lean` — **PASS (with Minor caveats m1, m2)**
- **Inspected:** `InfiniteLevelTower` (line 1203), `unconditional_tower_g0_bound_20_3` (line 1314), `unconditional_tower_g0_bound_14_3` (line 1481), `unconditional_g0_bound_sharp_D7`/`D10` (lines 1591–1603).
- **Non-Vacuity & Smuggling Check:**
  - Hypotheses of `unconditional_tower_g0_bound_14_3` are `hD : 7 ≤ D`, `T : InfiniteLevelTower D`, pointwise graviton pole `hbeta`, pointwise improved-$B_0$ `hgamma`, and $L^1$ level summability `hL1`. None of these smuggle in `T.g0 ≤ 14/3` or kernel positivity (`hpos`). The proof genuinely invokes `gravKernelB_nonneg` (proved from `gegenbauer7_intrinsic_sphere_identity` and `gegenbauerP_dim_step`) and `MeasureTheory.integral_tsum`.
  - **Honest Non-Vacuity Note:** `InfiniteSpectrum.lean:319` (`vs_infinite_graviton_pole_sum`) proves `hbeta` for Type II Virasoro–Shapiro, while `hgamma` is not yet formalized in Lean 4 (requires Rogers–Dougall ${}_5F_4$, explicitly disclosed in `main.tex:136, 658`). Thus, unlike $D=4$ below, there is currently no Lean-checked full inhabitant of all three hypotheses of `unconditional_tower_g0_bound_14_3` in $D \ge 7$ (the authors are transparent about this in §1.2 and §6).
  - **Minor discrepancies (`m1`, `m2`):** `InfiniteLevelTower` lives in `UnconditionalGravity.lean:1203`, not `InfiniteSpectrum.lean` (cf. `main.tex:166, 206`). Also `unconditional_tower_g0_bound_14_3` concludes `T.g0 ≤ 14/3` (not `0 ≤ T.g0 ∧ ...`), and `unconditional_g0_bound_sharp_D7`/`D10` wrap the *pre-smeared* `InfiniteSpectrum` theorem (`unconditional_quantum_gravity_g0_bound_sharp`), not the pointwise tower theorem (`main.tex:238`).

### 1.2 `lean/GravBootstrap/Unconditional4D.lean` — **PASS**
- **Inspected:** `unconditional_4d_tower_master_bound` (line 4027), `unconditional_4d_ir_g0_bound_sharp` (line 4150), `unconditional_4d_ir_g0_bound_pure_log` (line 4197), `unconditional_4d_ir_g0_bound_dimensionful` (line 4293), `vs_truncated_pole_le_min` (line 4399), `witness_4d_infinite_tower` (line 4434).
- **Non-Vacuity & Smuggling Check:**
  - Completely non-vacuous and zero-`hpos`. The 3D ball self-convolution identity `ball4D_identity` (line 2775) yields `gravKernel4D_nonneg` (line 3514) for all $J \in \mathbb{N}$ and $m^2 \ge 1$.
  - `witness_4d_infinite_tower` (line 4434) constructs a genuinely infinite tower (`m2 = n + 2`, `J = 0`, `rho = 4^{-(n+2)}`) with `0 < T.g0`, verifying every single hypothesis of `unconditional_4d_tower_master_bound` at $\varepsilon = 1/2$ (`P_IR p ≤ 1/2 ≤ min(1/p², 4)`, `T.g0 ≤ G p`, `hbeta`, `hgamma`, `hL1`) and concluding `T.g0 ≤ (820/51) * log 2 + 82/51`. Note that the witness uses the inequality form `T.g0 ≤ G p` of the master theorem rather than exact `G p = T.g0` (honest and sufficient for non-vacuity of the master framework).

### 1.3 `lean/GravBootstrap/Unconditional4DSpinning.lean` — **PASS (with Minor docstring slip m7)**
- **Inspected:** `jacobiP0_lower` (line 152), `spin4_carrier_legendre_expansion`, `PMState4D`/`PPState4D`/`Spinning4DSpectrum` (lines 2606–2666), `Spinning4DTower` (line 3070), `master_r4_r3_bound` (line 3108), `master_r3_bound` (line 3263), `unconditional_4d_nonsusy_r4_bound_sharp` (line 3541), `unconditional_4d_nonsusy_r3_bound_sharp` (line 3573), `witness_4d_spinning_tower` (line 3624).
- **Non-Vacuity & Smuggling Check:**
  - Completely non-vacuous, zero-`hpos`, all-spin ($J \ge 4$ in `(+-)` and $J \ge 0$ in `(++)`), all-mass ($m^2 \ge 1$). The unit normalization (`hg4 : T.g4 = (α4 + α4') * M^6`, `hc3 : T.c3 = (α3² + α3tilde²) * M^8 / 4` in units $8\pi G = 1$, matching $r = 2\pi G M^2 |\hat g_3|^2 / g_4 = \frac{1}{4}|\hat g_3|^2 M^2 / (\alpha_4 + \alpha_4')$) is consistent with `RealWorld4D.lean` and `theory/unconditional_4d_spinning.md`.
  - `witness_4d_spinning_tower` (line 3624) constructs a genuinely infinite spinning tower (`stPM` at $J=4$, `stPP0` at $J=0$, `stPP4` at $J=4$, $m_n^2 = n+2$, $\rho_n \propto 4^{-(n+2)}$) with strictly positive `0 < T.g4` AND `0 < T.c3`, satisfying all 8 hypotheses of both baseline and sharp $R^4$ and $R^3$ bounds simultaneously at $\varepsilon = 1/2$.
  - **Minor docstring slip (`m7`):** Lines 46–47 claim `J = 4 and J = 5` in `(+-)` and `J = 0` in `(++)`, whereas lines 3598–3660 use `J = 4` in `(+-)` and `J = 0, 4` in `(++)`.

### 1.4 `lean/GravBootstrap/WGC.lean` — **PASS (with Minor scope clarification m8)**
- **Inspected:** Full file (lines 1–1208), including `wgc_goon_penco_identity` (line 193), `wgc_entropy_extremality_equiv` (line 221), `wgc_pure_f4_dyonic_unconditional` (line 301), `wgc_einstein_maxwell_dyonic_iff` (line 505), `wgc_einstein_maxwell_dyonic_criterion` (line 545), `wgc_rf2_violation_witness` (line 589), `wgc_real_universe_qed_and_sm` (line 828), `wgc_r4_gravity_contribution` (line 894), `wgc_combined_f4_r4_unconditional` (line 945), `r4_schwarzschild_wald_entropy_shift` (line 980), `wgc_multi_species_qed_gr_bound` (line 1161).
- **Non-Vacuity & Smuggling Check:**
  - All theorems are algebraically airtight, non-vacuous, and properly linked to `Photon4DSpectrum`, `Gravity4DSpectrum`, and `QEDGRSpecies` from `RealWorld4D.lean` (verified `NonSUSY4DSpectrum` lines 599–735 are trivially inhabited by e.g. single heavy states).
  - The subtle intermediate-angle violation witness at $(c_1, c_2, \gamma) = (7, 1, 5)$ (`wgc_rf2_violation_witness`) genuinely proves electric ($+2>0$), magnetic ($+12>0$), and $45^\circ$-dyonic ($+1>0$) shifts are positive while $\theta_* = \frac{1}{2}\arccos(5/12)$ yields $-1/24 < 0$.
  - **Scope Note (`m8`):** The Einstein–Maxwell + $R^4$ black-hole extremality and Wald entropy formulas (`bhExtremalityShift`, `bhWaldEntropyShift`) are encoded as algebraic definitions (independently verified against GR/Reall–Santos in `python/track2/phase8_wgc_verify.py`, 64/64 checks), not derived from curved-spacetime differential geometry inside Lean 4. `main.tex` §4.3 should note this explicitly (just as §1.2 item 2 does for Kerr QNMs).

### 1.5 `lean/GravBootstrap/SpinningKerr.lean` — **PASS**
- **Inspected:** Lines 1–120 and 1480–2066 (`kerr_both_parities_shift_downward_on_05_08` line 1493, `kerr_both_parities_nonpos_on_05_08` line 1550, `gw250114_both_parities_shift_downward` line 1578, `kerr_upward_shift_falsifies_pure_r4` line 1593, `kerr_nondegenerate_causal_wedges_on_05_08` line 1918, `kerr_chi_zero_matches_schwarzschild` line 1957).
- **Non-Vacuity & Smuggling Check:**
  - Non-vacuous and sound. Each Bernstein identity is verified algebraically by `ring` (`det220Split_eq_bernstein`, etc.) and bounded away from zero on $t \in [0, 1]$ ($\chi = \frac{1}{2} + \frac{3}{10}t \in [0.5, 0.8]$) via `positivity` of strictly positive Bernstein differences. Provenance and linear-fit scope are transparently stated in lines 13–20 and `main.tex:133, 593`.

### 1.6 `lean/GravBootstrap/CosmologyPositivity.lean` — **2 MAJOR ISSUES (`M1`, `M2`) + 1 MINOR (`m3`)**
- **Inspected:** Full file (lines 1–793).
- **`scalar_csst_lower_bound` (line 122), `quintessence_no_phantom_crossing` (line 218), `kessence_positivity_forbids_phantom` (line 281), `horndeski_positivity_braiding_running_wedge` (line 652):** Mathematically sound and non-vacuous. (Note `m3`: `main.tex:615` writes $P_X \ge 0$, whereas Lean properly requires strict $P_X > 0$.)
- **MAJOR `M1` — Unphysical Background Matter in `nonminimal_enables_phantom_crossing` (`CosmologyPositivity.lean:729-745`):**
  - The theorem existentially quantifies over `(Mpl H Hdot Ω Ωdot Ωddot phidot V : ℝ)` without enforcing the second Friedmann equation $-2 M_{\rm Pl}^2 \dot H = \rho_m + p_m + \rho_{\rm DE}^{\rm eff} + p_{\rm DE}^{\rm eff}$ (where $\rho_m = 3 M_{\rm Pl}^2 H^2 - \rho_{\rm DE}^{\rm eff}$).
  - Evaluating the actual witness `(1, 1, -1/2, -1/10, -1/10, -1/4, 1/5, 2)` gives:
    - $3 M_{\rm Pl}^2 H^2 = 3$, $\rho_{\rm DE}^{\rm eff} = 131/50 = 2.62 \implies \rho_m = 19/50 = 0.38 > 0$,
    - $\rho_{\rm DE}^{\rm eff} + p_{\rm DE}^{\rm eff} = -1/100 = -0.01$,
    - $-2 M_{\rm Pl}^2 \dot H = +1.00 \implies p_m = 1.00 - 0.38 - (-0.01) = \mathbf{+0.63 > \rho_m}$!
  - Thus the Lean witness implicitly requires **unphysical superluminal/stiff matter** ($w_m = p_m / \rho_m = 63/38 \approx 1.66 > 1$)!
  - **Clean Fix:** Add the dust Friedmann constraints `0 < 3 * Mpl^2 * H^2 - rhoDE` and `-2 * Mpl^2 * Hdot = (3 * Mpl^2 * H^2 - rhoDE) + rhoPlusP` to the theorem statement, and replace `Hdot = -(1/2)` with **`Hdot = -(3/20)`**. Direct check:
    - $\rho_m = 19/50 > 0$, $p_m = 0$,
    - $\rho_{\rm DE} + p_{\rm DE} = \frac{1}{25} + (-\frac{1}{4} + \frac{1}{10} + 2(-\frac{1}{10})(-\frac{3}{20})) = -\frac{2}{25} = -0.08 < 0$,
    - $-2\dot H = \frac{3}{10} = \frac{19}{50} - \frac{2}{25}$ (exact!),
    - $w_{\rm DE}^{\rm eff} = -1 - \frac{2/25}{131/50} = -\frac{135}{131} < -1$!
    (Update `main.tex:73, 617` accordingly if the witness is updated.)
- **MAJOR `M2` — Undisclosed $\Lambda_3/\Lambda_2 \to 0$ Decoupling Assumption (`paper/main.tex:613-616`):**
  - `main.tex:613` invokes `scalar_csst_lower_bound` ($c_{sst} + \frac{3}{2\Lambda^2}c_{ss} \ge 0$), and line 616 immediately deduces $c_B \le 0$ from $2\alpha_T/(1+\alpha_T) - \alpha_B = \frac{8X^2}{3M^2}c_{sst}$ and $\alpha_T = 0$.
  - However, `scalar_csst_lower_bound` does **not** imply $c_{sst} \ge 0$! In `CosmologyPositivity.lean:588, 619`, `horndeski_gw170817_braiding_nonpos` assumes `0 ≤ s.c_sst` directly. This requires either the Melville–Noller decoupling hierarchy $\Lambda_3 \ll \Lambda_2$ (for dark energy, $\Lambda_3^4/\Lambda_2^4 \sim H_0^{2/3}/M_{\rm Pl}^{2/3} \sim 10^{-40}$ to $10^{-20}$, rendering the negative $-\frac{3\Lambda_3^4}{2\Lambda_2^4}c_{ss}$ correction negligible) OR heavy spins $J \ge 2$ (`scalar_csst_nonneg_of_spin_ge_two`). `main.tex:613-616` MUST state this explicitly so a JHEP/PRL referee does not flag an invalid deductive leap.

---

## Check 2: Text vs. Lean & JSON Consistency Audit

### Verified Exact Matches (**PASS**)
- **Zero stale counts:** `grep -rnE "16,?616|16\{,\}616|28,?9|17 modules|18 modules|19 modules" paper/` returned **0 matches**.
- **Table 2 (`tab:lean-ledger`):** Every single one of the 60 numbers (LOC, Decls, Thms across all 20 files in `lean/GravBootstrap/*.lean`, summing to **29,323 LOC**, **1,443 declarations**, **953 theorems/lemmas**) matches disk **100% exactly**. *(Note: the 20-line root import file `lean/GravBootstrap.lean` brings `wc -l` of all `.lean` files to 29,343; excluding the root aggregator from the 20-module sum is standard and accurate.)*
- **All flagship rational bounds verified exact:** $14/3$, $20/3$, $820/51$, $82/51$, $506/3$, $23/15$, $572/5$, $26/25$, $9438/85$, $1001/850$, $6006/61$, $637/610$, $37/78$, $76/595$, $30537/12500$, $254477/100000$, $2.441619$, $2.541093$, $13/15$, $723649/1000000$ ($3{,}836$ Bernstein coefficients in `results/phase6_lean_certs.json`), $-90/11$, $6$, $64/715$, $321/20$, $40/147$, $1585/218/211/23$, $832/19683$, $-263/262$.
- **All GW250114 HDF5, Phase 7 overlay, and DESI DR1/DR2 numbers verified exact** against `results/phase8_kerr_ligo.json`, `results/phase7_real_data_overlay.json`, and `results/phase8_desi_causality.json`.

### Genuine Discrepancies Caught
1. **BLOCKER `B3` — Schwarzschild QNM Damping Forbidden Percentage (`paper/main.tex:480, 489, 503, 504`):**
   - For $(\delta\Gamma_2^+, \delta\Gamma_2^-) = (+0.245\xi_1, +0.054\xi_1 + 0.354\xi_2)/R_g^6$ with $\xi_1, \xi_2 \ge 0$, the allowed wedge spans from $\theta_1 = \arctan(0.054/0.245) = 12.429^\circ$ to $\theta_2 = 90^\circ$, giving width $77.571^\circ$ and forbidden fraction $(360^\circ - 77.571^\circ)/360^\circ = \mathbf{78.453\% \approx 78.45\%}$.
   - The authors' own `results/phase6_sm_and_experiments.json:473-474` computes `"allowed_wedge_deg": 77.57, "forbidden_plane_pct": 78.45`.
   - Yet `paper/main.tex` erroneously states **`77.62%`** on lines 480, 489, and 504 (off by **0.83 percentage points** — inherited from an outdated `audit_phase6_real4d.md`!).
   - Similarly, for $(\mathrm{Re}\,\delta\omega_2^+, \mathrm{Re}\,\delta\omega_2^-)$, $90^\circ - \arctan(0.079/0.172) = 65.327^\circ \implies \mathbf{81.85\%}$ forbidden (`phase6_sm_and_experiments.json:466`), whereas `main.tex:480, 489, 503` writes `81.84%`.
   - **Fix:** Replace `77.62%` → **`78.45%`** and `81.84%` → **`81.85%`** at `main.tex:480, 489, 503, 504` (and regenerate `plots/phase6_real_universe_islands.png` if the plot text prints `77.62%`).
2. **MAJOR `M3` — Notation Clash in Table 5 (`paper/main.tex:507`):**
   - Line 507 writes `(16\alpha_2 B^2, 16\alpha_1 B^2)` instead of **`(16 a_2 B^2, 16 a_1 B^2)`** (or `(4 c_2 B^2, 4 c_1 B^2)`). Must match Eq. (12) (`main.tex:439`).
3. **MAJOR `M4` — Table 5 Caption Overclaims `RealWorld4D.lean` Scope (`paper/main.tex:495, 503-504`):**
   - Rows 1–2 (`(-0.172\xi_1, -0.079\xi_1 - 0.207\xi_2)` and `(+0.245\xi_1, +0.054\xi_1 + 0.354\xi_2)`) are NOT in `RealWorld4D.lean` (they come from Cano et al. 2021 in `phase6_sm_benchmarks.py`). Either clarify in Table 5's caption that Rows 1–2 are Cano et al. 2021 Python-verified Schwarzschild projections (with the CKMS isospectrality splitting proved in `RealWorld4D.lean` and the Cano et al. 2024 $\chi=0$ frequency-pair cone proved in `SpinningKerr.lean`), or include the exact `bh_ringdown_isospectrality_causal_bound` row explicitly.
4. **MAJOR `M5` — Broken Commands in `paper/README.md` (`paper/README.md:86, 95, 96, 119`):**
   - Running the verbatim `#print axioms` block from `paper/README.md:75-98` against `lake env lean --stdin` fails with:
     ```
     error(lean.unknownIdentifier): Unknown constant `GravBootstrap.unconditional_4d_ir_g0_bound_dimensionful`
     error(lean.unknownIdentifier): Unknown constant `GravBootstrap.quintessence_no_phantom_crossing`
     error(lean.unknownIdentifier): Unknown constant `GravBootstrap.kessence_positivity_forbids_phantom`
     ```
     Fix to `GravBootstrap.InfiniteLevelTower.unconditional_4d_ir_g0_bound_dimensionful`, `GravBootstrap.QuintessenceBg.quintessence_no_phantom_crossing`, and `GravBootstrap.KEssenceBg.kessence_positivity_forbids_phantom`.
   - Line 119 invokes `python/phase8_wgc_verify.py`, which does not exist (`ls` exit 1). Fix to `python/track2/phase8_wgc_verify.py`.
5. **MINOR `m4`, `m5`:** Fix `24 exported flagship theorems` → `25` (`main.tex:384`), `\lean{sat1}`, `\lean{HVS-sq}`, `\lean{HVS}` → `\texttt{...}` (`main.tex:163`), `\Lambda_{90\%}` → `\tilde\Lambda_{90\%}` (`main.tex:531`), and `$|\delta\omega_{440}|, |\delta\tau_{440}| < 0.8$` → `$\delta\omega_{440}, \delta\tau_{440} < 0.8$` (noting `Uniform(-0.8, 2.0)` prior, `main.tex:596`).

---

## Check 3: Citation & Priority Integrity Audit (Live arXiv API Across All 52 Eprints)

Every single one of the **52 arXiv identifiers** in `paper/references.bib` (including all Phase 8 additions: `2409.04517`, `2503.14738`, `2411.12026`, `2109.13937`, `1801.08546`, `1810.03637`, `1903.09156`, `1909.05254`, `1904.05874`, `2103.06855`, `2407.15832`, `2611.34924`, `2603.15770`, `2512.01918`, `2607.15507`, `2603.19019`, `2509.08099`, `2510.12138`, `2502.20185`, `2411.17893`) was queried live against `https://export.arxiv.org/api/query`. All 56 BibTeX entries are cited in `main.tex` (0 missing, 0 unused).

- **arXiv IDs:** **52 / 52 PASS** (zero hallucinated or mismatched arXiv IDs!).
- **Author Attribution — TWO BLOCKERS CAUGHT:**
  1. **BLOCKER `B1` (`paper/references.bib:62`, `Henriksson2022` / `arXiv:2203.08164`):**
     - Current: `author = {Henriksson, Johan and McPeak, Ben and Russo, Francesco and Vichi, Andrea},`
     - Live arXiv (`2203.08164v2`): **Johan Henriksson, Brian McPeak, Francesco Russo, Alessandro Vichi**.
     - Fix: `author = {Henriksson, Johan and McPeak, Brian and Russo, Francesco and Vichi, Alessandro},`
  2. **BLOCKER `B2` (`paper/references.bib:346`, `VMBCERN2021` / `arXiv:2110.03943`):**
     - Current: `author = {Zavattini, G. and Della Valle, F. and Ejlli, A. and Messineo, G. and Milotti, E. and Pengo, R. and Ruoso, G.},` *(erroneously copied from PVLAS!)*
     - Live arXiv (`2110.03943v2`): **G. Zavattini, F. Della Valle, A. M. Soflau, L. Formaggio, G. Crapulli, G. Messineo, E. Mariotti, S. Kunc, A. Ejlli, G. Ruoso, C. Marinelli, M. Andreotti** (12 authors; `E. Milotti` and `R. Pengo` are NOT authors of this paper!).
     - Fix: `author = {Zavattini, G. and Della Valle, F. and Soflau, A. M. and Formaggio, L. and Crapulli, G. and Messineo, G. and Mariotti, E. and Kunc, S. and Ejlli, A. and Ruoso, G. and Marinelli, C. and Andreotti, M.},` (or `Zavattini, G. and others`).
- **Minor (`m6`):** Update stale header title comment in `references.bib:2-3` and exact arXiv title of `HiBEF2024` (`references.bib:358`: `Letter of Intent: Towards a Vacuum Birefringence Experiment at the Helmholtz International Beamline for Extreme Fields`).

---

## Check 4: Overclaiming & Scope-Caveat Audit (`paper/main.tex`)

| Potential Overclaim Trap | Status | Evidence in `paper/main.tex` |
|---|---|---|
| Unconditional massless 4D gravity without $H_{\rm IR}$ / graviton-loop caveat | **PASS** | Explicitly qualified in Abstract (`L70`), §1.2 item 1 (`L132`), §4.2 (`L382`), Theorem 4.2 (`L416`), and §6 (`L657`). |
| Raw detector exclusion odds where only conditional single-mode / Schwarzschild sign cuts exist | **PASS** | Explicitly qualified in §1.2 item 2 (`L133`), §5.3 (`L555-560`), Table 7 (`L564`), §5.4 (`L596`), and §6 (`L660`). |
| Claiming unconditional WGC with arbitrary $R F^2$ without dominance criterion | **PASS** | Explicitly separates unconditional pure-$F^4$/$R^4$ from $F^4 + W F^2$ with iff criterion (`wgc_einstein_maxwell_dyonic_iff`) and honest violation witness (`wgc_rf2_violation_witness`). *(Add minor clarification `m8` that RN formulas are algebraic inputs.)* |
| Claiming DESI excludes all Horndeski models without surviving mechanisms | **PASS** *(fix `M2`)* | Explicitly states cubic Galileon $G_3(X)$ and conformal $G_4(\phi)R$ survive (`L73, L135, L621`). Must fix the decoupling-limit omission (`M2`). |
| Claiming first physics discovery of 2021–2025 bootstrap islands | **PASS** | Table 1 (`L94-125`) gives explicit, thorough attribution to prior literature. *(Tone polish `m8`: soften "world first" wording.)* |

---

## Check 5: Independent Verification Re-Check — **PASS**

1. **Zero cheating / placeholders:**
   ```
   grep -rnE "sorry|axiom |native_decide" research/grav-smatrix-bootstrap/lean/GravBootstrap/
   → ZERO MATCHES
   ```
2. **Full kernel build:**
   ```
   lake build
   → Build completed successfully (7204 jobs), exit code 0 (Lean v4.36.0)
   ```
3. **Kernel `#print axioms` audit (19 flagship theorems across all 8 flagship modules):**
   Every single one of the 19 audited theorems (`unconditional_tower_g0_bound_14_3`, `ball4D_identity`, `unconditional_4d_ir_g0_bound_pure_log`, `unconditional_4d_ir_g0_bound_dimensionful`, `witness_4d_infinite_tower`, `spin4_carrier_legendre_expansion`, `unconditional_4d_nonsusy_r4_bound_sharp`, `unconditional_4d_nonsusy_r3_bound_sharp`, `witness_4d_spinning_tower`, `wgc_pure_f4_dyonic_unconditional`, `wgc_combined_f4_r4_unconditional`, `wgc_einstein_maxwell_dyonic_iff`, `wgc_real_universe_qed_and_sm`, `kerr_both_parities_shift_downward_on_05_08`, `gw250114_both_parities_shift_downward`, `quintessence_no_phantom_crossing`, `kessence_positivity_forbids_phantom`, `horndeski_positivity_braiding_running_wedge`, `nonminimal_enables_phantom_crossing`) reported exclusively:
   ```
   [propext, Classical.choice, Quot.sound]
   ```

---

## Check 6: Final Referee Verdict & Pre-Submission Checklist

**Verdict: MINOR REVISION (Conditional Accept for arXiv / JHEP / CPP).**  
This is an unusually substantial, genuinely kernel-verified formalization: the core Lean 4 mathematics (`UnconditionalGravity`, `Unconditional4D`, `Unconditional4DSpinning`, `WGC`, `SpinningKerr`, `RealWorld4D`) is **non-vacuous, axiom-clean, and mathematically sound**. None of the core unconditional S-matrix dispersion bounds, Bernstein certificates, or WGC/Kerr theorems suffer from vacuous hypotheses or kernel bypasses.

However, the manuscript **MUST NOT** be posted to arXiv until the following **8 mandatory fixes (3 Blockers + 5 Major items)** are applied and `main.pdf` is recompiled:

1. **[B1]** Fix `Henriksson2022` author names in `paper/references.bib:62` (`Brian McPeak`, `Alessandro Vichi`).
2. **[B2]** Fix `VMBCERN2021` author list in `paper/references.bib:346` to the actual 12 authors of `arXiv:2110.03943`.
3. **[B3]** Fix Schwarzschild QNM damping forbidden percentage `77.62%` → **`78.45%`** (and `81.84%` → **`81.85%`**) in `paper/main.tex:480, 489, 503, 504` (and verify/regenerate `plots/phase6_real_universe_islands.png` if labeled there).
4. **[M1]** Strengthen `nonminimal_enables_phantom_crossing` (`CosmologyPositivity.lean:729-745`) to enforce the Friedmann equations with nonnegative dust (`Hdot = -(3/20)`, giving $\rho_m = 19/50 > 0, p_m = 0, w_{\rm DE} = -135/131 < -1$), and sync `main.tex:73, 617`.
5. **[M2]** Explicitly state the Melville–Noller $\Lambda_3/\Lambda_2 \to 0$ (or $J \ge 2$) decoupling hierarchy connecting `scalar_csst_lower_bound` to $c_{sst} \ge 0 \implies c_B \le 0$ in `paper/main.tex:613-616`.
6. **[M3]** Fix `16\alpha_2 B^2, 16\alpha_1 B^2` → **`16 a_2 B^2, 16 a_1 B^2`** in Table 5 (`paper/main.tex:507`).
7. **[M4]** Clarify Table 5 caption (`paper/main.tex:495`) so Rows 1–2 are not misattributed as proved inside `RealWorld4D.lean`.
8. **[M5]** Fix the 3 missing namespaces (`paper/README.md:86, 95, 96`) and broken script path (`paper/README.md:119`: `python/track2/phase8_wgc_verify.py`).
9. *(Recommended)* Clean up the 8 minor items (`m1`–`m8`) in the same pass.
