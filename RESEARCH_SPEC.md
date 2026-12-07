# Gravitational S-Matrix Bootstrap — Research & Formal Verification Spec

## Mission
Produce **machine-verified (Lean 4) + high-precision numerical evidence** probing whether **String Theory (Virasoro–Shapiro)** is uniquely forced by causality, unitarity, and crossing symmetry in quantum gravity.

We attack **two synergistic tracks** in an iterative loop:
- **Track 1 (Outer Wall — EFT Bootstrap Bounds):** Derive and tighten rigorous bounds on the dimensionless Wilson coefficients of the maximally supersymmetric 4-graviton EFT (the $\mathcal{R}^4$-stripped crossing-symmetric amplitude) in $D \ge 4$ spacetime dimensions — including fixed-$t$ dispersion relations with crossing null constraints ($D \ge 5$) AND smeared impact-parameter functionals ($D = 4$) — then extract **exact rational dual certificates** and **formally prove the resulting bounds in Lean 4** (zero `sorry`).
- **Track 2 (Inner Wall — Non-String Deformations & Unitarity No-Go Theorems):** Systematically test deformations of the Virasoro–Shapiro amplitude (hypergeometric, $q$-deformed/Coon-like, infinite-product, dual-resonant, and extremal low-spin spectra) for $D$-dimensional partial-wave unitarity, crossing symmetry, and Regge boundedness; map where surviving unitary theories sit inside Track 1's EFT island, and formally prove **Lean 4 unitarity no-go theorems** ruling out non-unitary deformation families via exact negative Gegenbauer coefficients.

---

## Canonical Mathematical Conventions (ALL AGENTS MUST MATCH THESE)

1. **Kinematics:** $s + t + u = 0$, UV cutoff mass gap $M = 1$ (lightest massive state has $m^2 \ge 1$).
2. **Symmetric invariants:**
   $$\sigma_2 := s^2 + t^2 + u^2 = 2(s^2 + st + t^2), \qquad \sigma_3 := stu = -st(s+t).$$
3. **$\mathcal{R}^4$-stripped 4-graviton amplitude:**
   $$\mathcal{M}_4(s,t,u) = \mathcal{R}^4 \, f(s,t),$$
   with full $S_3$ crossing symmetry $f(s,t) = f(t,s) = f(s,u)$ and low-energy expansion (normalizing $8\pi G = 1$, $M = 1$):
   $$f(s,t) = \frac{1}{stu} + g_0 + g_2 \sigma_2 + g_3 \sigma_3 + g_4 \sigma_2^2 + g_5 \sigma_2 \sigma_3 + g_6 \sigma_2^3 + g'_6 \sigma_3^2 + \dots$$
4. **Benchmark: Type II Closed Superstring (Virasoro–Shapiro, $M_s = 1$):**
   $$f_{\text{VS}}(s,t) = -\frac{\Gamma(-s)\Gamma(-t)\Gamma(-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)} = \frac{1}{stu}\exp\!\left(2\sum_{k=1}^{\infty} \frac{\zeta(2k+1)}{2k+1}(s^{2k+1}+t^{2k+1}+u^{2k+1})\right).$$
   Exact benchmark coefficients (with $\sigma_2 = s^2+t^2+u^2$):
   - $g_0^{\text{VS}} = 2\zeta(3) \approx 2.4041138063191885$
   - $g_2^{\text{VS}} = \zeta(5) \approx 1.0369277551433699$
   - $g_3^{\text{VS}} = 2\zeta(3)^2 \approx 2.889881597100185$
   - $g_4^{\text{VS}} = \frac{1}{2}\zeta(7) \approx 0.5041746368953145$
   - $g_5^{\text{VS}} = 2\zeta(3)\zeta(5) \approx 2.4928923519081475$
   (Note: Theorist & Verifier must independently re-verify every coefficient to 30+ digits!)
5. **Partial-Wave Unitarity ($D$ dimensions):**
   In the $s$-channel ($s = m^2 \ge 1$, $\cos\theta = x = 1 + \frac{2t}{m^2}$), the absorptive part expands in $D$-dimensional Gegenbauer polynomials $P_J^{(D)}(x) := \frac{C_J^{(\alpha)}(x)}{C_J^{(\alpha)}(1)}$ with $\alpha = \frac{D-3}{2}$ ($P_J^{(D)}(1) = 1$, $J \in 2\mathbb{Z}_{\ge 0}$ for identical bosons):
   $$\operatorname{Im} f(m^2 + i0, t) = \sum_{J \in 2\mathbb{Z}_{\ge 0}} \rho_J(m^2)\, P_J^{(D)}\!\left(1 + \frac{2t}{m^2}\right), \qquad \rho_J(m^2) \ge 0.$$
   (Also check the supermultiplet / spinning helicity partial waves vs scalar partial waves carefully — Theorist Fable must document the exact relation between the $D$-dim scalar Gegenbauer expansion of $f(s,t)$ and the full maximal supergravity unitarity condition!)
6. **Dispersion Relations & Sum Rules (Regge bound $|f(s,t)| = o(s^{-2})$ at fixed $t \le 0$):**
   Because $\mathcal{M}_4 = \mathcal{R}^4 f$ obeys $|\mathcal{M}_4| \lesssim s^2$ and $\mathcal{R}^4 \sim s^4$, $f(s,t)$ decays at least like $o(s^{-2})$ at fixed $t < 0$ (superconvergence!).
   This yields exact fixed-$t$ dispersion arcs $B_k(t)$ ($k = 0, 2, 4, \dots$, including $B_{-2}(t)$ for the graviton pole $1/(-t)$!), exact positive sum rules for $1 (= 8\pi G), g_0, g_2, g_3, g_4, \dots$, AND crossing null constraints $X_n = 0$!
   In **$D = 4$**, the $1/t$ graviton pole diverges at $t=0$, requiring smeared functionals $\int_0^{p_{\max}} dp\, \psi(p)\, (\cdots)$ that remain finite in the IR and positive for all $(m \ge 1, J \in 2\mathbb{Z}_{\ge 0})$!

---

## Directory & File Ownership (No Collisions!)

Root: `research/grav-smatrix-bootstrap/`
- `theory/` — **Owned by `theorist-fable` (Claude Fable 5.2 High)**
  - `theory/dispersion_sum_rules.md`: Exact derivation of $B_k(t)$, Wilson sum rules for $1, g_0, g_2, g_3, g_4$, crossing null constraints $X_4, X_6, \dots$, $D$-dim Gegenbauer moments $\mathcal{J}^2$, and $D=4$ smeared functional formulation.
  - `theory/analytic_functionals.md`: Exact closed-form & rational dual functionals + proof blueprints for Lean 4.
  - `theory/nogo_theorems.md`: Exact mathematical formulations of non-string deformation no-go theorems.
- `python/` — **Owned by `solver-astra` (GPT Astra 6.2 High)**
  - `python/bootstrap_sdp.py`: High-precision SDP/LP solver (CVXPY/Clarabel + mpmath certification) for $D = 4, 5, 6, 10$ bounds on $(g_0, g_2, g_3, g_4)$ vs $8\pi G / M^6$.
  - `python/smearing_4d.py`: Dedicated $D = 4$ impact-parameter / momentum-space smeared gravitational bootstrap solver (resolving the $1/t$ IR graviton pole!).
  - `python/extract_lean_certs.py`: Converts tight SDP dual functionals into **exact rational (`ℚ`) certificates** and exports `.json` / `.lean` certificate data, verified at 50-digit `mpmath` precision.
  - `python/plot_islands.py`: Generates publication-quality PNG plots in `plots/` comparing our rigorous islands, Virasoro–Shapiro, extremal amplitudes, and deformations.
- `lean/` — **Owned by `lean-neon-1` (Gemini 4 Neon High)**
  - `lean/GravBootstrap/Gegenbauer.lean`: Formal definition of $D$-dimensional Gegenbauer polynomials $P_J^{(D)}(x)$, Taylor coefficients at $x=1$ ($v_{J,k}^{(D)}$ in terms of Casimir $\mathcal{J}^2 = J(J+D-3)$), and exact positivity lemmas.
  - `lean/GravBootstrap/SumRules.lean`: Formal axiomatization of the positive spectral measure (`SpectralMeasure` over $m^2 \ge 1, J \in 2\mathbb{Z}_{\ge 0}$), exact dispersion sum rules for $G_N, g_0, g_2, g_3, g_4$, and crossing null constraints.
  - `lean/GravBootstrap/Bounds.lean`: **Zero-`sorry` Lean 4 proofs** of rigorous EFT bounds using exact rational functionals (starting with analytic closed-form bounds, then scaling up to higher-order null-constraint certificates from `solver-astra`!).
  - `lean/GravBootstrap/NoGo.lean`: **Zero-`sorry` Lean 4 proofs** of unitarity no-go theorems for candidate non-string deformations (and critical dimension bounds!).
- `python/track2/` & `results/audit_*.md` — **Owned by `verifier-neon-2` (Gemini 4 Neon High)**
  - `python/track2/deformations.py`: Systematic Track 2 sweep of Virasoro–Shapiro deformations (Coon-type, hypergeometric ${}_3F_2$, infinite-product / Cheung–Remmen, Regge-shifted, dual-resonant, and extremal low-spin amplitudes) testing crossing + $D$-dim partial-wave unitarity up to high $n, J$.
  - `results/audit_conventions.md`: Independent adversarial audit of all formulas in `theory/`, numerical outputs in `results/`, and Lean theorems in `lean/` (checking for zero `sorry`, zero unsound axioms, exact sign/factor agreement).

## Acceptance Checks (Every Deliverable Must Pass)
1. **Lean 4:** `export PATH="$HOME/.elan/bin:$PATH" && cd research/grav-smatrix-bootstrap/lean && lake build` exits 0, and `grep -rn "sorry\|axiom " GravBootstrap/` shows zero `sorry` and zero unsound axioms.
2. **Python Numerics:** Every bound is independently cross-checked against Virasoro–Shapiro (`f_VS` MUST lie strictly inside every claimed valid EFT island — if VS is ever excluded, there is a bug!) AND verified at 50-digit precision via `mpmath`.
3. **Convergence Loop:** We iterate until we have:
   - Multiple **Lean-4-proven** gravitational EFT bounds (including $g_0, g_2, g_3$ bounds with null constraints AND 4D smeared gravity bounds!),
   - High-precision **2D/3D EFT island plots** showing Virasoro–Shapiro vs extremal spectra vs deformed amplitudes,
   - **Lean-4-proven no-go theorems** + exact numerical maps of where non-string deformations break unitarity (or survive!).
