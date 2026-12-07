# Gravitational S-Matrix Bootstrap in Lean 4

**Author:** Valentino Dore  
Machine-verified non-perturbative Quantum Gravity S-matrix bootstrap bounds in **Lean 4.36.0 + Mathlib** — spanning unconditional infinite-UV-tower dispersion bounds in $D \ge 7$, scalar $D = 4$, and non-supersymmetric spinning $D = 4$ ($R^4$ & $R^3$ simultaneously), the first Lean 4 formal proof of the Black-Hole Weak Gravity Conjecture, spinning Kerr black-hole causal cones confronted with GW250114 / GWTC-3/4, cosmological Horndeski positivity confronted with DESI DR1/DR2 & GW170817, and a compiled 24-page arXiv manuscript (`paper/main.pdf`).

> **Visibility:** Private repository (staged for pre-publication review prior to arXiv submission).

---

## Verified Headline Metrics

| Layer | Metric | Audit Status |
| :--- | :--- | :--- |
| **Lean 4 Library (`lean/GravBootstrap/`)** | **20 modules · 29,329 LOC · 1,443 declarations · 953 theorems/lemmas** | `lake build` (**7,204 jobs, exit 0**) · **0 `sorry`** · **0 custom `axiom`** · **0 `native_decide`** · `#print axioms` = exclusively `[propext, Classical.choice, Quot.sound]` |
| **Unconditional $D \ge 7$ Infinite-Tower Gravity** | $0 \le \frac{g_0 M^6}{8\pi G} \le \frac{14}{3}$ (`UnconditionalGravity.lean`) | Elementary $D=7$ intrinsic-sphere Gegenbauer addition + $D \ge 7$ branching + `MeasureTheory.integral_tsum` |
| **Unconditional $D = 4$ IR-Regulated Scalar Gravity** | $0 \le \frac{g_0 M^6}{8\pi G} \le \frac{820}{51}\log\!\left(\frac{M}{m_{\mathrm{IR}}}\right) + \frac{82}{51}$ (`Unconditional4D.lean`) | Elementary 3D Euclidean ball self-convolution (`ball4D_identity`), zero-offset $\frac{820}{51}\log(M/m_{\mathrm{IR}})$ for $m_{\mathrm{IR}}/M \le 5/6$ |
| **Unconditional $D = 4$ Non-SUSY Spinning Gravity ($R^4$ & $R^3$)** | $0 \le (\alpha_4+\alpha_4')M^6 \le \frac{9438}{85}\log\frac{M}{m_{\mathrm{IR}}} + \frac{1001}{850}$, $0 \le \frac{1}{4}(\alpha_3^2+\tilde\alpha_3^2)M^8 \le \frac{6006}{61}\log\frac{M}{m_{\mathrm{IR}}} + \frac{637}{610}$ (`Unconditional4DSpinning.lean`) | 8-step contiguous Jacobi carrier (`spin4_carrier_legendre_expansion`) + hat-mixture lemma + infinite spinning witness |
| **Black-Hole Weak Gravity Conjecture** | Goon–Penco equivalence, unconditional dyonic $F^4+R^4$ WGC, all-charge $\Delta S_{\mathrm{Wald}}|_{R^4} \ge 0$, exact `↔` $F^4+WF^2$ criterion, real QED/SM WGC (`WGC.lean`) | 24 theorems/lemmas + 64/64 independent 3-method SymPy checks (`phase8_wgc_verify.py`) |
| **Spinning Kerr Ringdowns & GW250114 HDF5** | All 8 Cano et al. (`2409.04517`) cones + 4 continuous-spin Bernstein theorems: both $+$/$-$ 220 modes shift downward on $\chi \in [0.5, 0.8]$ (`SpinningKerr.lean`) | 80 theorems/lemmas + SHA-256-pinned GW250114 HDF5 (`17,742` post-cut rows, `418` surviving, `45.2%` conditional tightening) |
| **DESI DR1/DR2 Cosmology Positivity** | Quintessence & causal $P(\phi,X)$ phantom no-gos, Horndeski + GW170817 wedge ($c_B \le 0$), dust-Friedmann conformal $G_4(\phi)R$ escape (`CosmologyPositivity.lean`) | 36 theorems/lemmas + official DESI DR2 (`2503.14738`) & DESI MG (`2411.12026`) vector contour overlays |
| **Compiled arXiv Manuscript (`paper/main.tex`, `paper/main.pdf`)** | **24 pages · 8 tables · 7 figures · 56/56 verified BibTeX citations** | Compiled cleanly with `tectonic main.tex` (0 errors, 0 BibTeX warnings) + independent hostile-referee audit (`REFEREE_AUDIT.md`, all blockers & majors resolved) |

---

## Quick Verification

```bash
# 1. Lean 4 Kernel Audit
cd lean
lake exe cache get
lake build                                              # 7,204 jobs, exit 0
grep -rnE "sorry|axiom |native_decide" GravBootstrap/   # 0 matches

# 2. Paper PDF Build
cd ../paper
tectonic main.tex
```

See `paper/README.md` for full `#print axioms` and Python verification commands (`1,165+` automated checks).
