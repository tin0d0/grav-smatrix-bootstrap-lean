# arXiv Paper & Standalone Reproducibility Guide

This directory contains the publication-ready arXiv LaTeX manuscript for the **Gravitational S-Matrix Bootstrap & Lean 4 Machine-Verification** project:

- `main.tex` — Self-contained LaTeX manuscript using only standard arXiv packages (`geometry`, `amsmath`, `amssymb`, `amsthm`, `graphicx`, `booktabs`, `xcolor`, `hyperref`).
- `references.bib` — Complete, verified BibTeX bibliography (43 entries; every arXiv ID and bibliographic field audited directly against workspace reports and live arXiv/journal records).
- `README.md` — This build and standalone reproducibility guide.

---

## 1. Building the PDF Locally

From `research/grav-smatrix-bootstrap/paper/`:

```bash
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

Or with `latexmk`:

```bash
latexmk -pdf -interaction=nonstopmode main.tex
```

All five referenced figures live in `../plots/`:
- `../plots/phase5_historic_summary.png`
- `../plots/phase4_mixed_island.png`
- `../plots/phase5_finite_t_rotor.png`
- `../plots/phase6_real_universe_islands.png`
- `../plots/phase7_real_data_overlay.png`

---

## 2. Packaging a Clean arXiv Submission Tarball

Because arXiv requires all `\includegraphics` paths to reside inside the submitted archive (with no `../` parent traversals) and requires the compiled `.bbl` file when using BibTeX, prepare the submission bundle as follows:

```bash
mkdir -p arxiv_bundle/plots
cp main.tex references.bib main.bbl arxiv_bundle/
cp ../plots/phase5_historic_summary.png \
   ../plots/phase4_mixed_island.png \
   ../plots/phase5_finite_t_rotor.png \
   ../plots/phase6_real_universe_islands.png \
   ../plots/phase7_real_data_overlay.png \
   arxiv_bundle/plots/
sed -i.bak 's|\.\./plots/|plots/|g' arxiv_bundle/main.tex && rm -f arxiv_bundle/main.tex.bak
tar -czf grav_smatrix_bootstrap_arxiv.tar.gz -C arxiv_bundle .
```

Verify that `arxiv_bundle/main.tex` compiles cleanly with `pdflatex` before uploading `grav_smatrix_bootstrap_arxiv.tar.gz` to arXiv.

---

## 3. Standalone Lean 4 Kernel Reproduction (21,271 LOC, 16 Modules)

The formal library lives in `../lean/` (`leanprover/lean4:v4.36.0`, `mathlib v4.36.0`).

### Build all 16 modules from scratch
```bash
cd ../lean
lake build
```
Expected result: `7,196` jobs, exit code `0`.

### Audit zero `sorry`, zero custom `axiom`, zero `native_decide`
```bash
cd ../lean
grep -rnE '\b(sorry|axiom|native_decide)\b' GravBootstrap/
```
Expected result: **0 matches** in declarations/proofs (comments excluded if grepping raw text; verify with `lean` / `#print axioms`).

### Verify axiom purity on flagship theorems
```bash
cd ../lean
lake env lean --stdin <<'EOF'
import GravBootstrap.UnconditionalGravity
import GravBootstrap.Unconditional4D
import GravBootstrap.RealWorld4D
import GravBootstrap.Rigidity
#print axioms GravBootstrap.InfiniteLevelTower.unconditional_tower_g0_bound_14_3
#print axioms GravBootstrap.unconditional_g0_bound_sharp_D10
#print axioms GravBootstrap.ball4D_identity
#print axioms GravBootstrap.unconditional_4d_ir_g0_bound_sharp
#print axioms GravBootstrap.unconditional_4d_ir_g0_bound_dimensionful
#print axioms GravBootstrap.unconditional_4d_ir_g0_bound_pure_log
#print axioms GravBootstrap.unconditional_4d_sharp_cutoff_g0_bound
#print axioms GravBootstrap.vs_truncated_pole_le_min
#print axioms GravBootstrap.witness_4d_infinite_tower
#print axioms GravBootstrap.Gravity4DArcSpectrum.gravity_cubic_sharp_13_15
#print axioms GravBootstrap.bh_love_number_positivity_prediction
#print axioms GravBootstrap.bh_ringdown_isospectrality_causal_bound
#print axioms GravBootstrap.ringdown_r3_forces_new_physics_scale
#print axioms GravBootstrap.vacuum_birefringence_positivity_prediction
#print axioms GravBootstrap.bh_horizon_temp_shadow_causality
EOF
```
Expected result: every theorem reports exclusively `[propext, Classical.choice, Quot.sound]`.

---

## 4. Standalone Python Analytic & Exact-Rational Verification

From `research/grav-smatrix-bootstrap/`:

```bash
# Phase 6 real-world 4D theory verification (55/55 checks)
python/.venv/bin/python theory/verify/verify_real_4d.py

# Phase 6 Standard Model, string & experimental benchmark audit (139/139 checks)
python/.venv/bin/python python/track2/phase6_sm_benchmarks.py

# Phase 6 exact rational SDP & Bernstein certificate replay (including r <= 723649/1000000)
python/.venv/bin/python python/phase6_real_4d_sdp.py --verify

# Phase 7 4D hard-cutoff no-go & elementary ball-convolution verification (41/41 checks)
python/.venv/bin/python theory/verify/verify_uncond_4d.py
```

---

## 5. Phase 7 Integration Status

All Phase 7 deliverables are fully integrated into `main.tex` with zero remaining placeholder hooks:
- `GravBootstrap/Unconditional4D.lean` (4,655 LOC, 84 declarations, 71 theorems/lemmas, 24 exported flagship theorems) is integrated into the Abstract, Section 1, Table 1, Table 2, Section 5.2 (Theorem `thm:unconditional-4d`), and Section 7.
- `results/phase7_real_data_overlay.json` and `plots/phase7_real_data_overlay.png` (GWTC-3, GWTC-4.0, GW250114, Maenaut et al. rotating-EFT fits, GW250114 tidal chain, EHT Sgr A*/M87* shadows, ATLAS/CMS, and PVLAS) are integrated into Section 6.3, Table 7, Figure 5, and `references.bib`.
