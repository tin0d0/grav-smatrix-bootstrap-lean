# Final Adversarial Pre-arXiv Referee & AutoTeX Audit Report

- **Auditor:** `final-referee-neon` (Zero-Trust Pre-arXiv Referee & AutoTeX Auditor)
- **Date:** 2026-12-07
- **Target Manuscript:** `research/grav-smatrix-bootstrap/paper/main.tex` (+ `references.bib`, `README.md`, 23 Lean 4.36 modules, Phase 6–9 JSON/theory artifacts)
- **Scope:** Zero-trust adversarial audit of Phase 9 Lean 4 soundness & non-vacuity, full disk/JSON numeric reconciliation, live arXiv API citation check, arXiv AutoTeX `pdflatex` compatibility, and Lean hygiene.

---

## Executive Verdict

> **VERDICT: FIX 2 MAJOR ITEMS BEFORE CLICKING SUBMIT ON arXiv (0 BLOCKERS — mathematically & formally sound, ~5 minutes to arXiv-ready!)**

Every single mathematical proof, Lean 4.36 theorem statement, `#print axioms` check, SymPy cross-check, and arXiv citation **PASSES** with **ZERO BLOCKERS**. No vacuous hypothesis, sign error, factor slip, stale Phase 1–8 count, `sorry`, custom `axiom`, or `native_decide` was found anywhere in the 38,352-line formal library.

Before uploading to arXiv, fix these **2 MAJOR items** (plus optional minor polish below):
1. **MAJOR — DESI DR1/DR2 upper range typo in Abstract (`main.tex:73`) & Section 5.4 (`main.tex:643`):** Prose reports `99.8746%–99.9947%` (and `99.87%–99.995%`), which is only the DR2 maximum (`DR2 + CMB no-SN`), omitting `DR1 + CMB + Union3 = 99.9978%` (correctly listed in Table 6, line 656). Update to **`99.8746%–99.9978%`** (line 643) and **`99.87%–99.998%`** (line 73).
2. **MAJOR — arXiv AutoTeX `pdflatex` & submission-package readiness (`main.tex:1, 57`, `paper/`):**
   - Add `\pdfoutput=1` on line 1 (first 5 lines of `main.tex`) so arXiv AutoTeX forces `pdflatex` (essential because all 8 figures are `.png`, which fail under DVI `latex`).
   - Add `\usepackage[T1]{fontenc}` (for clean, copyable `\textunderscore` inside `\ttfamily` `\lean{...}` under `pdflatex`).
   - Replace the internal workspace path `\texttt{research/grav-smatrix-bootstrap/}` in the author footnote (`main.tex:57`) with the public repository URL (or "the accompanying public repository / arXiv ancillary archive").
   - Generate `main.bbl` (not yet present in `paper/`) and flatten `../plots/*.png` → `plots/*.png` when building the final `.tar.gz` arXiv upload bundle (per `paper/README.md` §2).

---

## Check 1: Phase 9 Lean 4 Deep Vacuity & Soundness Audit — **PASS**

All 23 flagship Phase 9 & Phase 8 theorems were audited line-by-line AND live-checked via `lake env lean --stdin` with `#print axioms`. **Every single one depends exclusively on `[propext, Classical.choice, Quot.sound]`.**

### 1.1 `lean/GravBootstrap/CurvedSpacetimeGR.lean` (2,663 LOC) — **PASS** (1 minor transparency note)
- **`schwarzschild_solves_einstein_eqs` (lines 519–567):** **PASS.** Uses genuine Mathlib `deriv` / `HasDerivAt` (`hasDerivAt_schwarzschildF`, `hasDerivAt_schwarzschildF'`) on `r > r_g > 0`, proves `ricciScalar = 0`, `weylSq = kretschmann = 12 r_g^2 / r^6`, and both vacuum Einstein Euler–Lagrange equations `elA_EH = 0`, `elB_EH = 0` (previously derived from `lagrangianEHM_eff` via `HasDerivAt` in `hasDerivAt_lagrangianEHM_eff_el`, lines 337–483, with exact GHY total-derivative decomposition proved via `HasDerivAt` in `lagrangianEH_total_deriv_decomp`, lines 261–306). Zero `0 = 0` trivialization.
- **`dyonic_rn_solves_einstein_maxwell_eqs` (lines 606–695):** **PASS.** Genuine `deriv` calculus on `r > 0, f(r) > 0`; proves `R = 0`, exact `W_tr`, `weylSq`, `emF2`, `emFFtilde`, `elA_EHM = elB_EHM = 0`, `jEl_EHM = q`, and `-deriv jEl_EHM = 0`.
- **`el_W2Sq_sch_derived` (lines 878–1015):** **PASS (Genuine Differentiation!).** Explicitly differentiates `lagrangianW2Sq` via `HasDerivAt` in all five jet variables `(A, A', A'', B, B')` using `hasDerivAt_W_tr_partials` (lines 801–869), then differentiates `dA1`, `dA2` (twice!), and `dB1` radially via Mathlib `deriv` / `HasDerivAt` to derive `sourceA_W2Sq_sch` and `sourceB_W2Sq_sch` identically. NOT hardcoded.
- **`schwarzschild_r4_metric_solves_perturbed_eom` (lines 1054–1103):** **PASS.** Proves `linEH_A_sch + ξ₁ * sourceA_W2Sq_sch = 0` and `linEH_B_sch + ξ₁ * sourceB_W2Sq_sch = 0` using `deriv` on `schwarzschildDeltaA`/`B` (where `linEH_A_sch`/`B` were genuinely linearized in `ε` at `0` via `HasDerivAt` in `hasDerivAt_linEH_sch`, lines 716–785), plus `Filter.Tendsto` ADM mass preservation (`r * δA → 0`, `r * δB → 0`) and exact `r^9` asymptotics.
- **`schwarzschild_observables_derived_from_metric` (lines 1181–1300):** **PASS.** Proves `δA(r_g) = δB(r_g)`, linearized horizon condition via `HasDerivAt`, exact `=` equality with `RealWorld4D.bhHorizonShift`, Hawking temperature via `HasDerivAt` on `√(A'(r_H) B'(r_H))` equaling `bhHawkingTempShift`, photon-sphere stationarity at `3 r_g / 2`, and shadow/light-ring shifts equaling `bhShadowShift` and `bhLightRingShift`.
- **`reall_santos_exact_integrals` (lines 1484–1541) & `dyonic_rn_wgc_derived_from_action` (lines 1569–1651):** **PASS.** Uses Mathlib FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) and `Filter.Tendsto` (`R → ∞`) to evaluate `∫_{r_+}^{R} 4π r^2 ΔL_EFT dr` for ALL FIVE operators `(F^2)^2, (F F̃)^2, (F^2)(F F̃), W F^2, (M_Pl^2/2) ξ₁ C^2`, proving exact `=` equality with `WGC.bhTempTimesWaldShift`, plus First Law / Gibbs–Duhem (`HasDerivAt`), microcanonical Legendre conversion, and extremal `Tendsto` limit to `WGC.bhExtremalityShift`.
- **`dyonic_rn_perturbed_eom_all_five_ops` (lines 2272–2359) & `dyonic_rn_metric_matches_reall_santos_and_wgc` (lines 2393–2501):** **PASS** (with 1 **MINOR** transparency note).
  - `hasDerivAt_linEHM_rn` (lines 1676–1792) genuinely linearizes `elA_EHM`, `elB_EHM`, `jEl_EHM` via `HasDerivAt`.
  - `el_F4_ops_rn_derived` (lines 1817–1958) genuinely differentiates all three $F^4$ Lagrangians on Dyonic RN via `HasDerivAt`.
  - **MINOR Transparency Note (lines 1960–1983):** For the remaining two operators (`W F^2` and `C^2`) on the *charged* Dyonic RN background, `srcA_WeylFF`, `srcB_WeylFF`, `srcJ_WeylFF`, `srcA_W2sq`, `srcB_W2sq` are stated as closed-form definitions rather than re-differentiated via `HasDerivAt` inside Lean. During this audit, **all 6 expressions were independently cross-checked in SymPy** by taking exact symbolic Euler–Lagrange variations `∂L/∂A - d/dr(∂L/∂A') + d²/dr²(∂L/∂A'')`, `∂L/∂B - d/dr(∂L/∂B')`, and `∂L/∂Φ'` of `vol1D * emWeylFF` and `(M_Pl^2/2) * vol1D * weylSq^2` on Dyonic RN: **all 6 residuals are identically `0`**. Furthermore, inside Lean, their resulting metric solutions are independently cross-checked against the FTC-integrated Reall–Santos action (`dyonic_rn_metric_matches_reall_santos_and_wgc`) and Schwarzschild reduction (`dyonicRN_W2sq_reduces_to_schwarzschild`, lines 2051–2055). The phrasing in `paper/main.tex:471` ("formally solves ... all five perturbed dyonic RN operators") is strictly accurate.
- **`end_to_end_action_to_schwarzschild_causality` (lines 2520–2574) & `end_to_end_action_to_dyonic_wgc` (lines 2596–2660):** **PASS.** Hypotheses `(Sγ : Photon4DSpectrum Mγ) (Sg : Gravity4DSpectrum Mg) (hκγ : 0 < κγ) (hκg : 0 < κg) (hMp : 0 < M_Pl)` are minimal, non-vacuous, and physically consistent (witnessed by any unitary photon and gravity spectra in `RealWorld4D.lean`).

### 1.2 `lean/GravBootstrap/WorldRecordR3.lean` (2,257 LOC) — **PASS**
- **17 Degree-6 Crossed Nulls Faithfulness (lines 55–131):** **PASS.** Independently expanded all $3 \times 17 = 51$ null polynomials across sectors `h0_parity0`, `h4_parity0`, `h4_parity1` symbolically in SymPy from `WorldRecordR3.lean`'s definitions (`mhvNullKernelS/U`, `crossedNullKernelS/U`, `taylorAtomS/U`, `flipCoeffU`) and compared against `results/phase6_lean_certs.json` wall 16 (`gravity_continuum_cubic_degree_6_crossed`, generated by `phase6_real_4d_sdp.py`): **0 mismatches out of 51 polynomials!**
- **Pure-Kernel Bernstein Positivity (`toBernZ`, `toBern2D`, lines 485–1757):** **PASS.** Exact algebraic identities (`worldRecordDualS_eq`, `worldRecordDualU_even_eq`, `worldRecordDualU_odd_eq`) link the first-principles dual slack to integer polynomial tables `polyA_h0`, `polyA_h4e`, `polyA_h4o`. Low spins ($20$ spins $\times 4$ quarters $\times 7 = 560$ coeffs) and infinite high-spin tail $J \ge 16$ ($3$ sectors $\times 4$ quarters $\times 7 \times 13 = 1{,}092$ coeffs; total **$1{,}652$** integer Bernstein coefficients) are verified by pure kernel `decide` (zero `native_decide`, zero unchecked casts).
- **Flagship Theorems (`gravity_cubic_world_record_723649` L1905, `world_record_beats_chiang_2022` L1955, `r3_world_record_uv_cutoff` L1975):** **PASS.** All algebra, signs, and EFT length-scale conversions (`α3² + α3tilde² = 36 ℓ_cEFT^8`, `g4 = 32πG ℓ_qEFT^6`) verified cleanly inside the kernel.
- **Non-Vacuity & Sharpness Witness (`world_record_nonvacuous_witness`, lines 2077–2255):** **PASS.** Explicit 13-state unitary spectrum (`s4, s6, s8, s10`; `u4, u6, u8, u10, u12, u18, u7, u9, u11`), all with `m² = M² ≥ M²` (`le_rfl`), valid spin parity (`Even J` in `s`, `4 ≤ J` in `u`), strictly positive integer weights (`by norm_num`), proved by `norm_num` to satisfy ALL 17 crossing nulls identically (`= 0`), with `g4 = 826491505378992960 > 0`, `rScaled = 598058540486928300 > 0`, and `(723611/1000000) * g4 < rScaled ≤ (723649/1000000) * g4`.

### 1.3 `lean/GravBootstrap/NoGo4D.lean` (4,103 LOC) — **PASS**
- **Elementary Zero-Bessel No-Go Suite (`nogo_4d_hard_cutoff_legendre_signed` L970, `nogo_4d_hard_cutoff_explicit_spin` L1182, `nogo_4d_hard_cutoff_even_spin` L1484, `log_ir_growth_forced` L1595, `nogo_4d_hard_cutoff` L2471, `nogo_4d_spinning_r4_hard_cutoff` L2663, `nogo_4d_spinning_r3_hard_cutoff` L2719):** **PASS.** Completely elementary from the Legendre 3-term recurrence (`half_one_add_pow_eq_sum_legendreP`), Bernstein–Legendre weights `c(N, J) > 0`, and `1 - u ≤ exp(-u)`. All hypotheses (`ContinuousOn ψ [0,1]`, `ψ ≥ 0`, `0 < μ ≤ 1`, `C > 0`, etc.) are non-vacuous and physically faithful.
- **Tier-4 Unconditional Spinning Bounds (`unconditional_4d_nonsusy_r4_bound_tier4` L4013, `unconditional_4d_nonsusy_r3_bound_tier4` L4069):** **PASS.** Verified `master_r4_r3_bound` (L3108) and `master_r3_bound` (L3263) in `Unconditional4DSpinning.lean`: the proofs discharge `∀ m2 J, 1 ≤ m2 → 4 ≤ J → 0 ≤ spin4KernelPM/r3KernelPM ...` and `∀ m2 J, 1 ≤ m2 → 0 ≤ spin4KernelPP/r3KernelPP ...` universally for **ALL spins `J`** and **ALL masses `m ≥ M`** with **ZERO `hpos`**, via `spinning_g4_kernel_pm_tier4_nonneg`, `spinning_g4_kernel_pp_tier4_nonneg`, `spinning_r3_kernel_pm_tier4_nonneg`, and `spinning_r3_kernel_pp_tier4_nonneg` (L3775–4003), plus `pole_integral_min_psiTier4_le` (L2975). Exact numbers (`1600/31 ≈ 51.61`, `128/93 ≈ 1.38`, `3085/11067`, `71400/1769 ≈ 40.36`, `1904/1769 ≈ 1.08`, reductions `53.52%` and `59.01%`) match `theory/nogo_4d_and_sharp_spinning.md` and `paper/main.tex` 100%.

### 1.4 Phase 8 Referee Fix Spot-Check: `lean/GravBootstrap/CosmologyPositivity.lean` — **PASS**
- **`nonminimal_enables_phantom_crossing` (lines 730–751):** **PASS.** Explicit witness (`Mpl=1, H=1, Hdot=-3/20, Ω=-1/10, Ωdot=-1/10, Ωddot=-1/4, phidot=1/5, V=2`) satisfies `1+Ω = 9/10 > 0`, `phidot² = 1/25 > 0`, `rhoDE = 131/50 > 0`, `rhoM = 19/50 > 0`, exact dust Friedmann equation `-2 Mpl² Hdot = 3/10 = 19/50 - 2/25 = rhoM + rhoPlusP`, and `w_DE = pDE / rhoDE = -135/131 < -1`. Cleanly matches `paper/main.tex:639`.

---

## Check 2: `paper/main.tex` vs. Disk & JSON Consistency Check — **1 MAJOR, 1 MINOR**

### 2.1 Lean 4 Module Ledger (Table 2 vs. Disk)
- **LOC:** **PASS (23/23 exact!)** — Disk total = **`38,352`** LOC across 23 modules (`GravBootstrap.lean` imports all 23). Every single module LOC matches Table 2 identically.
- **Theorems & Lemmas:** **PASS (23/23 exact!)** — Disk total (comment-stripped) = **`1,200`**. Every single module matches Table 2 identically.
- **Declarations (`MINOR` — 1-line docstring overcount in `Uniqueness.lean`):**
  - 22/23 modules match disk identically.
  - **`Uniqueness.lean`** has **`53`** actual declarations (not `54`), giving a true library total of **`1,839`** (not `1,840`). Cause: line 9 of `Uniqueness.lean` starts with the English word `structure` inside a `/-! ... -/` module docstring (`structure and sharp unitarity obstructions...`), which a line-based regex counted as a `structure` declaration.
  - **Affected locations (`MINOR`):** `paper/main.tex` lines 67, 106, 164 (`Uniqueness.lean`: `54 → 53`), 180 (`1,840 → 1,839`), 688.

### 2.2 Phase 9 DESI MCMC Numbers (`results/phase9_desi_chains.json` vs. `paper/main.tex`)
- **Table 6 (`main.tex:655–662`):** **PASS (100% exact!)** — Every single retained row count (`52,022`, `53,759`, `57,760`, `54,256`, `70,643`, `76,106`, `42,818`, `60,038`; total **`467,402`**), every `z ∈ [0,2]` percentage (`99.8784%`, `99.9978%`, `99.9856%`, `99.9814%`, `99.8746%`, `99.9930%`, `99.9933%`, `99.9947%`), every kept row count and exact DR2 multiplicity fraction (`250/199,336`, `15/214,142`, `8/118,795`, `9/168,847`), and every `all z ≥ 0` percentage matches `results/phase9_desi_chains.json` to all printed digits!
- **`MAJOR` — Prose & Abstract Upper-Range Typo (`main.tex:73` & `main.tex:643`):**
  - `main.tex:643` states: `"across all eight DR1 and DR2 combinations, \textbf{$99.8746\%\text{--}99.9947\%$} of weighted posterior mass violates $w(z) \ge -1$ on $z \in [0,2]$"`.
  - `main.tex:73` (Abstract) states: `"$99.87\%\text{--}99.995\%$ of weighted posterior mass violates $w(z) \ge -1$ on $z \in [0,2]$"`.
  - **Defect:** `99.9947%` is only the maximum of the four DR2 datasets (`DR2_noSN`), whereas Table 6 line 656 (`DR1 + CMB + Union3`) is **`99.9978%`**!
  - **Exact Fix:** Update `main.tex:643` to `99.8746\%\text{--}99.9978\%` and `main.tex:73` to `99.87\%\text{--}99.998\%`.

### 2.3 GW250114 Kerr Numbers & Stale Count Sweep — **PASS**
- `results/phase8_kerr_ligo.json` matches `main.tex:73, 597, 618` to every digit (`40,776` available, `17,742` post-cut, median `χ = 0.678409`, `[0.641, 0.709]`, `15,779/17,742 = 88.94%`, `1,963` downward, `418` either single-branch (`159` plus, `259` minus), `8662/8871 = 97.64%`, `0.03343 → 0.01833` (`+45.18%` / `45.2%`), frequency-sign-only `0.03343 → 0.01520`).
- **Stale number sweep** across `paper/main.tex` and `paper/README.md` (`20 modules`, `29,323`, `29,329`, `-263/262`, `77.62%`, `81.84%`, `16,616`, `7,204`, `99.9999`, `56 entries`): **0 matches (100% CLEAN).**

---

## Check 3: Live arXiv API Citation Audit — **PASS**

- **Completeness:** `58` entries in `paper/references.bib`, `58` distinct keys cited in `paper/main.tex`, **0 unused, 0 missing**. BibTeX (`main.blg`) produces **0 warnings and 0 errors**.
- **Live arXiv API Verification:**
  - **`DESI2024_DR1` (`arXiv:2404.03002`):** Title (`DESI 2024 VI: Cosmological Constraints from the Measurements of Baryon Acoustic Oscillations`), author (`DESI Collaboration` / A. G. Adame et al.), and arXiv year (`2024`) match **100% verbatim**. *(MINOR optional upgrade: arXiv metadata now lists `journal_ref = JCAP 02 (2025) 021`.)*
  - **`SaponeArratia2026` (`arXiv:2611.12792`):** Authors (`Domenico Sapone`, `Esteban Arratia`), title (`Coupled dark energy and apparent phantom crossing: a potential-independent lower bound`), and year (`2026`, published 2026-11-09) match **100% verbatim**.
  - **Spot-checks (`2503.14738`, `2411.12026`, `2611.34924`):** All three (`DESI2025_DR2`, `DESI2024_MG`, `Chandrasekaran2026`) match live arXiv API titles, authors, and years **100% verbatim**.
- **MINOR:** `paper/references.bib` header comment (lines 2–3) still contains the older Phase 5 subtitle (harmless comment).

---

## Check 4: arXiv AutoTeX (`pdflatex`) & Submission-Package Audit — **1 MAJOR, 2 MINOR**

- **ASCII / Unicode Cleanliness:** **PASS.** `paper/main.tex` has **0 non-ASCII bytes**; `paper/references.bib` has **0 non-ASCII bytes**. Zero risk of `pdflatex` UTF-8 character errors.
- **`\lean{...}` LaTeX3 Macro (`main.tex:22–33`):** **PASS.** Uses `\ExplSyntaxOn`, `\NewDocumentCommand`, `\tl_set:Nx`, `\regex_replace_all:nnN`, and `\mode_if_math:TF`, all preloaded in the standard TeXLive 2023–2025 `pdflatex` LaTeX2e kernel. Verified `\lean{...}` is **never** used inside `\section`/`\subsection` headings (zero `hyperref` PDF-bookmark hazards).
- **`MAJOR` — Missing `\pdfoutput=1` & `fontenc` in `paper/main.tex` Preamble (lines 1–12):**
  - arXiv AutoTeX requires `\pdfoutput=1` within the first 5 lines of `main.tex` to guarantee `pdflatex` compilation (critical because all 8 figures are `.png` images, which fail under DVI `latex`).
  - Adding `\usepackage[T1]{fontenc}` ensures `\textunderscore` inside `\ttfamily` (`\lean{...}`) maps to a proper typewriter underscore glyph in `pdflatex` instead of OT1 fallback rules.
- **`MAJOR` — Submission Tarball Preparation (`main.tex:267, 294, 319, 510, 607, 623, 672, 679` & `paper/`):**
  - All 8 `\includegraphics` paths currently use `../plots/*.png` (all 8 files exist and compile cleanly), and `paper/main.bbl` does **not** currently exist in `paper/`.
  - arXiv rejects `../` parent-directory paths and does **not** run BibTeX on uploaded `.bib` files; the submission archive MUST be packaged with `main.tex` (with `\pdfoutput=1` and `../plots/` rewritten to `plots/`), `main.bbl` (compiled via `pdflatex + bibtex` or `tectonic --keep-intermediates`), and `plots/*.png`.
- **`MAJOR` (Public Preprint Readiness) — Local Path in Author Footnote (`main.tex:57`):**
  - Line 57 reads: `reside in \texttt{research/grav-smatrix-bootstrap/}.`
  - For public arXiv readers, replace this internal workspace path with the public repository URL (or "in the accompanying public code repository and arXiv ancillary files").
- **`MINOR` — Two tiny `Overfull \hbox` warnings (Tectonic test build in `/tmp`):**
  - `main.tex:207` (`4.42pt` overfull) and `main.tex:619` (`4.01pt` overfull). All other warnings are harmless `Underfull \hbox` in narrow cells/URLs; zero undefined references, zero missing citations, zero package errors.
- **`MINOR` — `paper/README.md` §2 (`line 47`):**
  - `cp main.tex references.bib main.bbl arxiv_bundle/` assumes `main.bbl` exists, whereas `tectonic main.tex` (line 18) removes `.bbl` unless `--keep-intermediates` is passed. Adding `tectonic --keep-intermediates main.tex` (or running `pdflatex` + `bibtex`) makes §2 self-contained.

---

## Check 5: Lean Hygiene & `paper/README.md` Verification — **PASS**

- **Hygiene grep** (`\bsorry\b|\baxiom\b|\bnative_decide\b|\badmit\b|\bunsafe\b|\bimplemented_by\b|@[a-z_]*extern`) across all 23 files in `lean/GravBootstrap/`: **0 code matches** (only 1 prose comment hit: `Rigidity.lean:7` `"standard-axiom-only"`).
- **Root import check (`lean/GravBootstrap.lean`):** Imports all **23/23** modules cleanly.
- **`paper/README.md` path & count audit:** All 8 referenced plot files in `../plots/` exist; all 10 referenced Python verification scripts exist (`verify_real_4d.py`, `phase6_sm_benchmarks.py`, `phase6_real_4d_sdp.py`, `verify_uncond_4d.py`, `verify_uncond_4d_spinning.py`, `phase8_wgc_verify.py`, `phase8_kerr_ligo.py`, `phase8_desi_causality.py`, `verify_phase9_4d.py`, `phase9_desi_chains.py`); zero stale numbers (`38,352 LOC`, `23 modules`, `7,224 jobs`, `58 entries`, `1,196+ checks`, `32 raw DESI MCMC chains`, `467,402 rows` all consistent).

---

## Exact Pre-Submit Fix Checklist for Composer

| Priority | File & Line(s) | Exact Fix |
|---|---|---|
| **MAJOR** | `paper/main.tex:73, 643` | Fix DESI DR1+DR2 $z\in[0,2]$ range: `99.87%–99.995%` → `99.87%–99.998%` (L73) and `99.8746%–99.9947%` → `99.8746%–99.9978%` (L643) to include `DR1 + CMB + Union3 = 99.9978%`. |
| **MAJOR** | `paper/main.tex:1` | Add `\pdfoutput=1` on line 1 (before `\documentclass`) and `\usepackage[T1]{fontenc}` in the preamble for guaranteed arXiv AutoTeX `pdflatex` compatibility. |
| **MAJOR** | `paper/main.tex:57` | Replace local path `\texttt{research/grav-smatrix-bootstrap/}` in author footnote with public repository URL / ancillary archive phrasing. |
| **MAJOR** | `paper/` (submission bundle) | Build `main.bbl` (via `tectonic --keep-intermediates main.tex` or `pdflatex + bibtex`), flatten `../plots/` → `plots/`, and package `grav_smatrix_bootstrap_arxiv.tar.gz` per `paper/README.md` §2 before uploading. |
| **MINOR** | `paper/main.tex:67, 106, 164, 180, 688` | Update `Uniqueness.lean` declaration count `54 → 53` and total `1,840 → 1,839` (line 9 of `Uniqueness.lean` was the English word `structure` inside a docstring). |
| **MINOR** | `paper/main.tex:207, 619` | Optionally trim 2 tiny overfull hboxes (`4.42pt` and `4.01pt`). |
| **MINOR** | `paper/README.md:18, 47` | Note `tectonic --keep-intermediates main.tex` so `main.bbl` is emitted for the §2 tarball step. |
