# Gravitational S-Matrix Bootstrap in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24944450.svg)](https://doi.org/10.5281/zenodo.24944450)

**Author:** Valentino Dore  
**Preprint (Zenodo / CERN):** [https://doi.org/10.5281/zenodo.24944450](https://doi.org/10.5281/zenodo.24944450) ([Record 24944450](https://zenodo.org/records/24944450))  
Machine-verified non-perturbative Quantum Gravity S-matrix bootstrap bounds in **Lean 4.36.0 + Mathlib** — spanning unconditional infinite-UV-tower dispersion bounds in $D \ge 7$, scalar $D = 4$, and non-supersymmetric spinning $D = 4$ ($R^4$ & $R^3$ simultaneously down to $51.61\log$ & $40.36\log$), the zero-Bessel 4D hard-cutoff no-go theorem, our world-record 4D $R^3/R^4$ ceiling $r \le \frac{723649}{1000000}$ inside Lean 4, a first-principles derivation of higher-curvature Schwarzschild & Dyonic Reissner–Nordström General Relativity and the Black-Hole Weak Gravity Conjecture directly from the 4D Einstein–Hilbert–Maxwell action inside Lean 4, spinning Kerr black-hole cones confronted with GW250114 HDF5, cosmological Horndeski positivity confronted with 32 official DESI DR1/DR2 MCMC chains (`467,402` rows), and a compiled 27-page arXiv manuscript (`paper/main.pdf`).

> **License & Access:** Open-access public release (`CC BY 4.0` manuscript; standalone Lean 4.36 formalization, analytic verifiers, and exact rational certificates).

---

## Verified Headline Metrics

| Layer | Metric | Audit Status |
| :--- | :--- | :--- |
| **Lean 4 Library (`lean/GravBootstrap/`)** | **23 modules · 38,352 LOC · 1,840 declarations · 1,200 theorems/lemmas** | `lake build` (**7,224 jobs, exit 0**) · **0 `sorry`** · **0 custom `axiom`** · **0 `native_decide`** · `#print axioms` = exclusively `[propext, Classical.choice, Quot.sound]` |
| **Unconditional $D \ge 7$ & Scalar $D = 4$ Gravity** | $0 \le \frac{g_0 M^6}{8\pi G} \le \frac{14}{3}$ (`UnconditionalGravity.lean`); $0 \le \frac{g_0 M^6}{8\pi G} \le \frac{820}{51}\log\frac{M}{m_{\mathrm{IR}}} + \frac{82}{51}$ (`Unconditional4D.lean`) | Elementary $D=7$ intrinsic-sphere addition + 3D ball self-convolution (`ball4D_identity`) |
| **Unconditional $D = 4$ Non-SUSY Spinning Gravity + 4D IR No-Go** | $0 \le (\alpha_4+\alpha_4')M^6 \le \frac{1600}{31}\log\frac{M}{m_{\mathrm{IR}}} + \frac{128}{93}$ ($51.61\log$), $0 \le \frac{1}{4}(\alpha_3^2+\tilde\alpha_3^2)M^8 \le \frac{71400}{1769}\log\frac{M}{m_{\mathrm{IR}}} + \frac{1904}{1769}$ ($40.36\log$) (`Unconditional4DSpinning.lean`, `NoGo4D.lean`) | 8-step Jacobi carrier + Tier-4 integer Bernstein + zero-Bessel 4D hard-cutoff & log-growth no-go across all 3 full 4D functionals |
| **World-Record 4D $R^3/R^4$ Wall in Lean 4** | $(2\pi G)M^2(\alpha_3^2+\tilde\alpha_3^2) \le \frac{723649}{1000000} g_4 < \frac{72399}{100000} g_4$ (`WorldRecordR3.lean`) | All 17 degree-6 crossing nulls + 1,652 pure-integer Bernstein checks + 13-state witness within $3.8\times 10^{-5}$ |
| **Zero-Bridge Action-to-WGC & Curved-Spacetime GR** | 4D Einstein–Hilbert–Maxwell + $F^4 + WF^2 + R^4$ Euler–Lagrange EOM, Reall–Santos improper FTC integrals, Iyer–Wald entropy, Schwarzschild shifts, and Dyonic Black-Hole WGC (`CurvedSpacetimeGR.lean`, `WGC.lean`) | `end_to_end_action_to_dyonic_wgc` & `end_to_end_action_to_schwarzschild_causality` proved directly from the action inside Lean 4 |
| **Spinning Kerr & Real GW250114 / DESI MCMC Chains** | Both $+$/$-$ Kerr 220 branches shift downward on $\chi \in [0.5, 0.8]$ (`SpinningKerr.lean`); Horndeski + $P(\phi,X)$ phantom no-gos & dust-Friedmann conformal $G_4(\phi)R$ escape (`CosmologyPositivity.lean`) | `17,742` SHA-256-pinned GW250114 rows (`88.94%` upward) + `32` official DESI DR1/DR2 chains (`467,402` rows: `99.9933%` excluded in DR2 DES Y5) |
| **Compiled arXiv Manuscript (`paper/main.tex`, `paper/main.pdf`)** | **27 pages · 8 tables · 8 figures · 58/58 live-verified BibTeX citations** | Compiled via `tectonic main.tex` (0 errors, 0 BibTeX warnings, max overfull `4.42pt`) + verbatim `#print axioms` verification |

---

## Quick Verification

```bash
# 1. Lean 4 Kernel Audit
cd lean
lake exe cache get
lake build                                              # 7,224 jobs, exit 0
grep -rnE "sorry|axiom |native_decide" GravBootstrap/   # 0 matches

# 2. Paper PDF Build
cd ../paper
tectonic main.tex
```

See `paper/README.md` for the full 24-theorem `#print axioms` command and all `1,196+` Python verification commands.
