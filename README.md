# Gravitational S-Matrix Bootstrap in Lean 4

[![Paper 1 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24944450.svg)](https://doi.org/10.5281/zenodo.24944450)
[![Paper 2 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24980550.svg)](https://doi.org/10.5281/zenodo.24980550)
[![Paper 3 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24980705.svg)](https://doi.org/10.5281/zenodo.24980705)

**Author:** Valentino Dore  
**Paper #1 (`v1.0` — Gravitational S-Matrix Bootstrap in Lean 4):** [https://doi.org/10.5281/zenodo.24944450](https://doi.org/10.5281/zenodo.24944450) ([Record 24944450](https://zenodo.org/records/24944450) · `paper/`)  
**Paper #2 (`v2.0` — Cosmic Causality Cages & DESI / Supernova Forensics):** [https://doi.org/10.5281/zenodo.24980550](https://doi.org/10.5281/zenodo.24980550) ([Record 24980550](https://zenodo.org/records/24980550) · `paper2/`)  
**Paper #3 (`v2.0` — Quantum Gravity Frontier, Extremal Kerr, GWTC-5.0 & $D=10$ String Corner):** [https://doi.org/10.5281/zenodo.24980705](https://doi.org/10.5281/zenodo.24980705) ([Record 24980705](https://zenodo.org/records/24980705) · `paper3/`)  
**Release `v2.0`:** Expands the verified Lean 4.36 + Mathlib library to **27 modules · 55,074 LOC · 2,827 declarations · 1,580 theorems/lemmas** (`lake build`: **7,306 jobs, exit 0**, **0 `sorry`**, **0 custom `axiom`**, **0 `native_decide`**; `#print axioms` = exclusively `[propext, Classical.choice, Quot.sound]`), while preserving Paper #1 (`v1.0` tag & `paper/`) completely intact.

> **License & Access:** Open-access public release — code & Lean 4 formalization under the [MIT License](LICENSE); manuscripts under `CC BY 4.0`.

---

## Verified Headline Metrics (`v2.0`)

| Layer | Metric | Audit Status |
| :--- | :--- | :--- |
| **Full Lean 4 Library (`lean/GravBootstrap/`)** | **27 modules · 55,074 LOC · 2,827 declarations · 1,580 theorems/lemmas** | `lake build` (**7,306 jobs, exit 0**) · **0 `sorry`** · **0 custom `axiom`** · **0 `native_decide`** · `[propext, Classical.choice, Quot.sound]` only |
| **Tidal Love ODEs & Extremal Kerr (`TidalLoveAndExtremalKerr.lean`, `v2.0`)** | Static $\ell=2$ GR & pure-$R^4$ Regge–Wheeler/Zerilli/parity-mixing ODEs $\to$ exact $(k_2^+, k_2^-, k_2^{\mathrm{mix}})$ cone; every causal 4D pure-$R^4$ UV completion forces an extremal Kerr horizon tidal singularity + **Cygnus X-1** ($a/M > 0.9985$) amplification | `1,811` LOC · `18` flagship theorems · `phase10_love_and_extremal_kerr.py --verify` PASS |
| **Stacked `GWTC-5.0` $1/M^6$ Black-Hole Bound (`phase17_lvk_gwtc_siege.py`, `v2.0`)** | All **31 official LVK `GWTC-5.0` TGR black holes (`546,895` rows)** + **391 `GWTC-1..5.0` detections (`280` remnants)**: $\ell_{\mathrm{QG}} < 27.46\,\mathrm{km}$ (90% flat-$\xi_1$) / **$23.76\,\mathrm{km}$ (90% flat-$\ell$)** / **$21.31\,\mathrm{km}$ (2D)** — **$6.9\times$ tighter in $\xi_1$ than Maenaut+24** and **$6.58\times$–$10.23\times$ tighter than `GW250114` alone** | 6 official LVK archives + 31 HDF5 metafiles SHA-256-pinned · `--verify` PASS |
| **Universal All-$D \ge 6$ Unconditional Gravity & 1-Loop 4D Obstruction (`SharpUnconditionalAndLoops.lean`, `v2.0`)** | Universal all-$D \ge 4$ Gegenbauer product formula (even & odd $D$); **first-ever unconditional $D=6$ bound** (`6.170`), exact floors through $D=11$ (`4.6355`, `4.1252`, `3.8706`, `3.7180`, `3.6164`), positive-shell $> 28/9$ no-go; **first formal 1-loop 4D $\mathcal{N}=8$ graviton dispersion obstruction** | `6,454` LOC · `28` flagship theorems · `verify_shot3.py` 38/38 PASS |
| **$D = 10$ String-Theory Corner (`StringCornerSiege.lean`, `v2.0`)** | Exact continuum degree-24 + finite-interior-crossing bound $g_3/g_0 \le \frac{1220794113}{1000000000}$ (pure kernel Bernstein trees); finite-grid counterexample at $(m^2=50, J=0)$; analytic satellite $g_3/g_0 > 1.216675 > \zeta(3)$ (`13` top Regge trajectories in Lean 4 + `180,300` exact waves through $n=600$ positive); multi-satellite floor `1.2180534` (`0.22%` gap) | `6,162` LOC · `10` flagship theorems · `phase10_string_corner_siege.py --verify` & `verify_phase12_satellite.py` 31/31 PASS |
| **Cosmic Causality Cage & Multi-Telescope Autopsy (`CosmicCausalityCage.lean`, `v2.0`)** | Action-derived linear cage, canonical sufficiency, stability-only Einstein-frame Sturm–Liouville inequality, boundary-independent weak-form bound, exact $\Sigma = F_*/F$, GW sirens, SN $(\dot G/G)_0$; **`99.57%–100%` of official DESI DR1 $(\mu_0,\Sigma_0)$ template (`2.34M` rows) illegal**; 5-Suspect CLASS trial + DES `tag 1.3` / `Dovekie` / `Pantheon+` / `Union3` / `ZTF DR2` (`3,628` SNe) + `Planck PR4` / `ACT DR6` | `2,295` LOC · `30` flagship theorems · `verify_cosmic_cage.py` 41/41 PASS · `phase11–17` `--verify` PASS |
| **Paper #1 Core (`v1.0` — 23 Modules, Untouched)** | Unconditional $D \ge 7$ ($14/3$), scalar 4D (`ball4D_identity`), non-SUSY spinning 4D (`51.61`/`40.36 log`), zero-Bessel 4D no-go, world-record 4D $R^3/R^4$ ceiling $r \le 723649/1000000$, action-to-Schwarzschild & action-to-dyonic-WGC GR (`CurvedSpacetimeGR.lean`, `WGC.lean`), GW250114 & 32 official DESI chains | `38,352` LOC · `1,200` theorems · `paper/main.pdf` (27p, Zenodo DOI `10.5281/zenodo.24944450`) |

---

## Quick Verification

```bash
# 1. Full 27-Module Lean 4 Kernel Audit
cd lean
lake exe cache get
lake build                                              # 7,306 jobs, exit 0
grep -rnE "\bsorry\b|^[[:space:]]*axiom[[:space:]]|\bnative_decide\b" GravBootstrap/

# 2. Paper #1 PDF Build (v1.0 preserved intact)
cd ../paper
tectonic main.tex
```

Tag `v1.0` marks the exact Paper #1 Zenodo release (`10.5281/zenodo.24944450`); tag `v2.0` adds the four new Lean 4 modules (`TidalLoveAndExtremalKerr`, `StringCornerSiege`, `SharpUnconditionalAndLoops`, `CosmicCausalityCage`) and Phases 10–17 verification suites (`GWTC-5.0`, `DES-Dovekie`, `Union3`, `ZTF DR2`, `ACT DR6`) accompanying Paper #2 (`10.5281/zenodo.24980550`) and Paper #3 (`10.5281/zenodo.24980705`).
