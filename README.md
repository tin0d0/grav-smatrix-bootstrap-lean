# Gravitational S-Matrix Bootstrap in Lean 4

Machine-verified non-perturbative Quantum Gravity S-matrix bootstrap bounds in **Lean 4.36.0 + Mathlib** — spanning unconditional infinite-UV-tower dispersion bounds in $D \ge 7$ and $D = 4$, real-world 4D non-supersymmetric spinning gravity ($R^3, R^4$) and Einstein–Maxwell (QED + GR) causality cones, black-hole observational predictions, real experimental posterior overlays (EHT, GWTC-3/4, GW250114, ATLAS/CMS, PVLAS), and a draft arXiv manuscript.

> **Visibility:** Private repository (staged for pre-publication review prior to arXiv submission).

---

## Verified Headline Metrics

| Layer | Metric | Audit Status |
| :--- | :--- | :--- |
| **Lean 4 Library (`lean/GravBootstrap/`)** | **16 modules · 21,271 LOC · 711 theorems/lemmas (1,043 decls)** | `lake build` (**7,196 jobs, exit 0**) · **0 `sorry`** · **0 custom `axiom`** · **0 `native_decide`** · `#print axioms` = exclusively `[propext, Classical.choice, Quot.sound]` |
| **Unconditional $D \ge 7$ Infinite-Tower Gravity** | $0 \le \frac{g_0 M^6}{8\pi G} \le \frac{14}{3}$ (`UnconditionalGravity.lean`) | Elementary $D=7$ intrinsic-sphere Gegenbauer addition + $D \ge 7$ branching + `MeasureTheory.integral_tsum` |
| **Unconditional $D = 4$ IR-Regulated Infinite-Tower Gravity** | $0 \le \frac{g_0 M^6}{8\pi G} \le \frac{820}{51}\log\!\left(\frac{M}{m_{\mathrm{IR}}}\right) + \frac{82}{51}$ (`Unconditional4D.lean`) | Elementary 3D Euclidean ball self-convolution identity (`ball4D_identity`), zero-offset $\frac{820}{51}\log(M/m_{\mathrm{IR}})$ for $m_{\mathrm{IR}}/M \le 5/6$, explicit infinite witness |
| **Real-World 4D Non-SUSY Gravity, QED & Black Holes** | $c_1, c_2 \ge 0,\; c_3^2 \le 4c_1 c_2$; all-spin $r \le \frac{13}{15}$ (Lean) & $r \le \frac{723649}{1000000}$ (exact $\mathbb{Q}$ replay); Love, ringdown, horizon/temperature/shadow & VMB theorems (`RealWorld4D.lean`) | 60 kernel-verified theorems; cross-audited against 1-loop QED, SM matter, Type II / Heterotic / Bosonic strings |
| **Theory & Numerical Verification (`theory/verify/`, `python/`)** | **1,058 / 1,058** symbolic & high-precision checks + exact `--verify` replays | All scripts exit `0` |
| **Manuscript (`paper/main.tex`, `paper/references.bib`)** | **640 lines · 7 tables · 5 figures · 43 verified BibTeX citations** | Static LaTeX validator: **0 errors, 0 warnings** |

---

## Quick Verification

### 1. Lean 4 Kernel Audit
```bash
cd lean
lake exe cache get   # fetch Mathlib v4.36.0 cache
lake build           # 7,196 jobs, exit 0
grep -rnE "sorry|axiom |native_decide" GravBootstrap/   # must return 0 matches
```

### 2. Python Symbolic, High-Precision & Real-Data Replays
```bash
cd python
uv venv .venv && uv pip install numpy scipy sympy mpmath cvxpy clarabel scs highs osqp matplotlib
.venv/bin/python phase6_real_4d_sdp.py --verify
.venv/bin/python phase7_real_data_overlay.py --verify
.venv/bin/python track2/phase6_sm_benchmarks.py
cd ../theory/verify
../../python/.venv/bin/python verify_real_4d.py
../../python/.venv/bin/python verify_uncond_4d.py
```

---

## Repository Structure

- `lean/` — Lean 4.36.0 + Mathlib package (`GravBootstrap/`, 16 modules)
- `theory/` — Analytic derivations (`*.md`) and symbolic/high-precision verifiers (`verify/*.py`)
- `python/` — High-precision SDP solvers, exact rational certificate replays, SM/string benchmarks, and real experimental overlays
- `results/` — Certified rational duals, benchmark tables, and audit logs (`*.json`, `*.md`)
- `plots/` — Publication figures (`*.png`)
- `paper/` — Submission-ready arXiv LaTeX manuscript (`main.tex`, `references.bib`, `README.md`)
