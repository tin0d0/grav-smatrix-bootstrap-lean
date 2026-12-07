import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Phase 11: The Cosmic Causality Cage for Conformal Scalar–Tensor Dark Energy

This standalone module formally proves all eight theorems (T1–T8) plus the Einstein-frame
Sturm–Liouville cage (weak stability-only and strong `K_X ≥ 0` forms) and the exact `z → 0`
Type Ia supernova candle-mimic `Ġ/G` identity for the conformal scalar–tensor class:
$$S = \int d^4x \sqrt{-g}\,\Big[\tfrac{1}{2} F(\phi) R + K(\phi, X)\Big] + S_m,
\qquad X = -\tfrac{1}{2}(\partial\phi)^2, \quad F > 0.$$

All theorems are verified by the Lean 4 kernel with zero incomplete proofs, zero custom
axioms, and zero kernel-bypassing tactics, depending strictly on standard foundations
`[propext, Classical.choice, Quot.sound]`.

## Summary of Formally Proven Theorems

### Part I — Action-Derived Linear Cage, Sufficiency & Einstein-Frame Sturm–Liouville Cage (T1)
- `minisuperspace_euler_lagrange_friedmann`: Derives BOTH Friedmann equations and their
  eliminated difference `-2 F Ḣ = ρ_m + 2 X K_X + F̈ - H Ḟ` directly via `HasDerivAt` from
  the first-order minisuperspace Lagrangian `L_IBP(N_L, a, ȧ, φ, φ̇)`.
- `minisuperspace_noether_identity`: Exact Noether identity `d/dt E_N = ȧ E_a + φ̇ E_φ`
  ensuring the scalar Klein–Gordon equation holds automatically whenever `E_N = E_a = 0, φ̇ ≠ 0`.
- `conformal_friedmann_linear_cage`: **T1 (Exact Linear Cage)** — via `HasDerivAt` in `N = ln a`,
  `D'' - (1 + ε) D' - 2 ε D = r - 2 X K_X / (F_* H²)` and
  `0 ≤ X K_X ↔ D'' - (1 + ε) D' - 2 ε D ≤ r`, where `r = 3 (1 + w_eff) Ω_DE = 2 ε - 3 Ω_m`.
- `conformal_cage_alphaM_form`: Exact equivalent form in `α_M = F'/F`.
- `cage_strict_sufficiency_canonical`: **T1 (Converse / Sufficiency)** — any smooth `F > 0, H > 0`
  satisfying the strict inequality is realized by a healthy canonical scalar `K(φ, X) = X - V(φ)`
  with strictly positive `φ̇² = 2 X > 0`, strictly monotone invertible `φ(N)`, and explicit `V(N)`.
- `stability_only_einstein_frame_cage`: **T1 (Einstein-Frame `G = F^{-1/2}` Cage)** — under the
  weaker no-ghost condition `2 F K_X + 3 F_φ² ≥ 0` (permitting Jordan-frame `K_X < 0`), derives
  via `HasDerivAt` that `G'' - (1 + ε) G' + ε G ≥ ρ_m G³ / (2 H²)`.
- `stability_only_sturm_liouville_cage` & `sturm_liouville_scale_invariance`:
  **T1 (Sturm–Liouville `t = ln(1+z)` Cage)** — for `U = √(F_*/F)`, `p = e^t H / H_0`,
  `h = d ln H / dt`, derives the exact identity
  `(p U_t)_t + p h U - (3/2) p Ω_m U³ = p U³ (2 X K_X + 3 Ḟ²/(2 F)) / (2 F_* H²)`,
  yielding BOTH the weak stability-only bound `(p U_t)_t + p h U ≥ (3/2) p Ω_m U³` and the
  sharper `K_X ≥ 0` bound `(p U_t)_t + p h U ≥ (3/2) p Ω_m U³ + 3 p U_t² / U`, together with
  exact `F_*`-rescaling invariance (keeping the background inequality cleanly separate from the
  unscreened observable identification `U = d_L^GW / d_L^EM = √(Σ/Σ_0)`).

### Part II — Constant-`F` & Interior-Minimum Bounds (T2)
- `no_drift_no_phantom`: `F ≡ F_*` forbids phantom (`r ≥ 0`).
- `constant_F_phantom_lower_bound`: Constant `F ≡ F_c` forces `F_c / F_* ≥ 1 + (-r)/(2 ε)`.
- `interior_min_D_phantom_bound` & `interior_local_min_D_phantom_bound`: At any interior local
  minimum of `D` (derived via `IsLocalMin` + 1st/2nd derivative tests), `D ≥ -r/(2 ε) > 0`
  wherever `r < 0`.

### Part III — Weak-Form Boundary-Independent Adjoint Integral Lower Bound (T3)
- `weak_form_adjoint_ibp_identity`: Exact Green–Lagrange identity via
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul` applied twice.
- `weak_form_sup_D_lower_bound`: **T3** — for any `C²` test bump `χ ≥ 0` with
  `χ = χ' = 0` at both endpoints (and ZERO boundary conditions on `D` or `D'`, surviving 100%
  Solar-System screening!),
  `sup_{[a,b]} |D| · ∫_a^b |χ'' + ((1+ε)χ)' - 2 ε χ| ≥ ∫_a^b χ (-r)`.
- `weak_form_unscreened_drift_bound`: Unscreened `C¹` drift-rate lower bound on `sup |D'|`.

### Part IV — Unscreened Positive-Green's-Function Upper Envelope (T4)
- `ode_comparison_backward_nonneg`: Elementary backward differential comparison principle on `[a, 0]`.
- `backward_green_function_pos`: Strict positivity `G_0 > 0, G_0' < 0` on `[a, 0)`.
- `unscreened_D_upper_envelope` & `unscreened_D_upper_envelope_with_slope`: **T4** — under
  `D(0) = 0, D'(0) = 0` (and general `D'(0) = -η_0`), proves `D ≤ D_eq` (and `D ≤ D_eq + η_0 G_0`)
  throughout `[a, 0]`.

### Part V — Exact Multi-Field Observables (T5, T6, T7)
- `qs_euler_lagrange_from_action`, `qs_lensing_exact_inv_F`, `qs_growth_and_slip_exact`,
  `qs_growth_bounds`, `qs_brans_dicke_and_fR_limits`: **T5** — exact `3 × 3` quasi-static system
  from the quadratic static action, `Σ = F_*/F` identically for ALL `k, K_X, M²`,
  `Σ ≤ μ ≤ (4/3) Σ` under `2 F K_X + 3 F_φ² > 0` (`K_X ≥ 0`), exact cosmological-variable
  inversion `κ = α_M² (4 Σ - 3 μ)/(6 (μ - Σ))`, and Brans–Dicke / `f(R)` limits.
- `gw_tensor_canonical_rescaling` & `gw_siren_distance_ratio`: **T6** — canonical rescaling
  `χ = a √F h` via `HasDerivAt`, exact GW/EM luminosity distance ratio
  `d_L^GW / d_L^EM = √(F_obs / F_src) = exp((1/2) ∫_0^z α_M / (1+z') dz')`, screening
  cancellation when `F_obs = F_src`, and unscreened identification `1 / √(1 + D)`.
- `sn_chandrasekhar_shift_sign_flip`: **T7** — exact Type Ia magnitude shift
  `Δμ_SN = (5 n_L / 2) log₁₀(F / F_0)` and strict sign reversal between naive Chandrasekhar
  (`n_L = -3/2`) and Wright–Li (`n_L = +1.46`).
- `sn_candle_mimic_Gdot_zero`: Exact `z → 0` derivative identity proving that mimicking apparent
  `w(0)` on true flat `ΛCDM` via unscreened Chandrasekhar drift (`n_L = -3/2`) forces
  `(Ġ/G)_0 = H_0 (1 - Ω_m) (1 + w(0))`.

### Part VI — Cubic Braiding Escape (T8)
- `cubic_braiding_removes_cage`: **T8** — adding `G_3(X) □φ` contributes
  `ρ_G + p_G = G_X φ̇² (φ̈ - 3 H φ̇)` of EITHER sign with `G_X > 0`, realizing phantom `r < 0`
  even at constant `F ≡ F_*` (`D = D' = D'' = 0`) with `X K_X > 0`.
-/

noncomputable section

namespace GravBootstrap
namespace CosmicCausalityCage

open Filter Topology Set MeasureTheory intervalIntegral

/-! ### Part I: Action-Derived Linear Cage, Sufficiency & Sturm–Liouville Cage (T1) -/

section MinisuperspaceAction

/-- First-order minisuperspace Lagrangian (obtained from
`N_L a³ ((1/2) F(φ) R_mini + K(φ, X)) - N_L ρ_m0` by integrating by parts the `ä` term
`d/dt (3 F a² ȧ / N_L)`):
$$L_{\rm IBP}(N_L, a, \dot a, \phi, \dot\phi)
  = -\frac{3 a \dot a^2}{N_L} F(\phi)
    - \frac{3 a^2 \dot a}{N_L} F_\phi(\phi)\dot\phi
    + N_L a^3 K\Big(\phi, \frac{\dot\phi^2}{2 N_L^2}\Big)
    - N_L \rho_{m0}.$$ -/
def minisuperspaceLagrangian (F Fphi : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (ρm0 : ℝ)
    (NL a adot φ φdot : ℝ) : ℝ :=
  -3 * a * adot ^ 2 * F φ / NL
    - 3 * a ^ 2 * adot * (Fphi φ * φdot) / NL
    + NL * a ^ 3 * K φ (φdot ^ 2 / (2 * NL ^ 2))
    - NL * ρm0

/-- Exact lapse derivative `∂L_IBP/∂N_L|_{N_L = 1}` via Mathlib `HasDerivAt`. -/
lemma hasDerivAt_minisuperspace_NL
    (F Fphi : ℝ → ℝ) (K KX : ℝ → ℝ → ℝ) (ρm0 a adot φ φdot : ℝ)
    (hKX : HasDerivAt (fun X => K φ X) (KX φ (φdot ^ 2 / 2)) (φdot ^ 2 / 2)) :
    HasDerivAt
      (fun NL => minisuperspaceLagrangian F Fphi K ρm0 NL a adot φ φdot)
      (3 * a * adot ^ 2 * F φ + 3 * a ^ 2 * adot * (Fphi φ * φdot)
        + a ^ 3 * (K φ (φdot ^ 2 / 2) - 2 * (φdot ^ 2 / 2) * KX φ (φdot ^ 2 / 2))
        - ρm0) 1 := by
  unfold minisuperspaceLagrangian
  have hNL : HasDerivAt (fun NL : ℝ => NL) 1 1 := hasDerivAt_id 1
  have hterm1 : HasDerivAt (fun NL : ℝ => -3 * a * adot ^ 2 * F φ / NL)
      (3 * a * adot ^ 2 * F φ) 1 :=
    ((hasDerivAt_const 1 (-3 * a * adot ^ 2 * F φ)).div hNL (by norm_num)).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun NL : ℝ => 3 * a ^ 2 * adot * (Fphi φ * φdot) / NL)
      (-3 * a ^ 2 * adot * (Fphi φ * φdot)) 1 :=
    ((hasDerivAt_const 1 (3 * a ^ 2 * adot * (Fphi φ * φdot))).div hNL (by norm_num)).congr_deriv (by ring)
  have hXarg : HasDerivAt (fun NL : ℝ => φdot ^ 2 / (2 * NL ^ 2)) (-(φdot ^ 2)) 1 := by
    have hsq : HasDerivAt (fun NL : ℝ => NL ^ 2) 2 1 :=
      (hNL.pow 2).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun NL : ℝ => 2 * NL ^ 2) 4 1 :=
      (hsq.const_mul 2).congr_deriv (by norm_num)
    exact ((hasDerivAt_const 1 (φdot ^ 2)).div hden (by norm_num)).congr_deriv (by ring)
  have hX1 : φdot ^ 2 / (2 * (1 : ℝ) ^ 2) = φdot ^ 2 / 2 := by ring
  have hKX' : HasDerivAt (fun X => K φ X) (KX φ (φdot ^ 2 / 2)) (φdot ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
    rw [hX1]; exact hKX
  have hKcomp : HasDerivAt (fun NL : ℝ => K φ (φdot ^ 2 / (2 * NL ^ 2)))
      (KX φ (φdot ^ 2 / 2) * (-(φdot ^ 2))) 1 :=
    HasDerivAt.comp (1 : ℝ) hKX' hXarg
  have hlin : HasDerivAt (fun NL : ℝ => NL * a ^ 3) (a ^ 3) 1 :=
    (hNL.mul_const (a ^ 3)).congr_deriv (by ring)
  have hterm3 : HasDerivAt (fun NL : ℝ => NL * a ^ 3 * K φ (φdot ^ 2 / (2 * NL ^ 2)))
      (a ^ 3 * K φ (φdot ^ 2 / 2) + a ^ 3 * (KX φ (φdot ^ 2 / 2) * (-(φdot ^ 2)))) 1 :=
    (hlin.mul hKcomp).congr_deriv (by rw [hX1]; ring)
  have hterm4 : HasDerivAt (fun NL : ℝ => NL * ρm0) ρm0 1 :=
    (hNL.mul_const ρm0).congr_deriv (by ring)
  exact (((hterm1.sub hterm2).add hterm3).sub hterm4).congr_deriv (by ring)

/-- **Minisuperspace Action Derivation of Both Friedmann Equations (via `HasDerivAt`)**:
From the first-order minisuperspace Lagrangian `L_IBP` evaluated on gauge `N_L = 1`, we compute
the exact Euler–Lagrange variations `E_N = ∂L/∂N_L` and `E_a = ∂L/∂a - d/dt(∂L/∂ȧ)` via
Mathlib `HasDerivAt`, recovering:
1. Lapse equation `E_N / a³ = 3 F H² + 3 H Ḟ - ρ_m - (2 X K_X - K)`.
2. Scale-factor equation `E_a / (3 a²) = 2 F Ḣ + 3 F H² + F̈ + 2 H Ḟ + K`.
3. Eliminated difference `(E_a / (3 a²) - E_N / a³) = 2 F Ḣ + ρ_m + 2 X K_X + F̈ - H Ḟ`. -/
theorem minisuperspace_euler_lagrange_friedmann
    (F Fphi : ℝ → ℝ) (K KX : ℝ → ℝ → ℝ) (ρm0 : ℝ)
    (a adot adot_fn φ φdot Fdot_fn : ℝ → ℝ) (t : ℝ)
    (ha_pos : 0 < a t)
    -- Time derivatives at `t`:
    (ha : HasDerivAt a (adot t) t)
    (hadot : HasDerivAt adot (adot_fn t) t)
    (hF_comp : HasDerivAt (fun s => F (φ s)) (Fphi (φ t) * φdot t) t)
    (hFdot_eq : ∀ s, Fdot_fn s = Fphi (φ s) * φdot s)
    (hFddot : HasDerivAt Fdot_fn (Fddot) t)
    -- Partial derivative `K_X` with respect to `X` at `(φ t, (φdot t)² / 2)`:
    (hKX : HasDerivAt (fun X => K (φ t) X) (KX (φ t) ((φdot t) ^ 2 / 2)) ((φdot t) ^ 2 / 2)) :
    let H := adot t / a t
    let Hdot := adot_fn t / a t - (adot t / a t) ^ 2
    let Fv := F (φ t)
    let Fdot := Fphi (φ t) * φdot t
    let X := (φdot t) ^ 2 / 2
    let Kv := K (φ t) X
    let KXv := KX (φ t) X
    let ρm := ρm0 / (a t) ^ 3
    let EN := 3 * a t * (adot t) ^ 2 * Fv + 3 * (a t) ^ 2 * adot t * Fdot
                + (a t) ^ 3 * (Kv - 2 * X * KXv) - ρm0
    let dL_da := -3 * (adot t) ^ 2 * Fv - 6 * a t * adot t * Fdot + 3 * (a t) ^ 2 * Kv
    let d_dt_dL_dadot :=
      -6 * Fdot * a t * adot t - 6 * Fv * (adot t) ^ 2 - 6 * Fv * a t * adot_fn t
      - 3 * Fddot * (a t) ^ 2 - 6 * Fdot * a t * adot t
    let Ea := dL_da - d_dt_dL_dadot
    -- (1) Exact partial derivative ∂L/∂N_L|_{N_L=1} = EN
    HasDerivAt (fun NL => minisuperspaceLagrangian F Fphi K ρm0 NL (a t) (adot t) (φ t) (φdot t))
      EN 1 ∧
    -- (2) Exact partial derivative ∂L/∂a|_{N_L=1} = dL_da
    HasDerivAt (fun av => minisuperspaceLagrangian F Fphi K ρm0 1 av (adot t) (φ t) (φdot t))
      dL_da (a t) ∧
    -- (3) Exact time derivative d/dt(∂L/∂ȧ|_{N_L=1}) = d_dt_dL_dadot
    HasDerivAt (fun s => -6 * F (φ s) * a s * adot s - 3 * Fdot_fn s * (a s) ^ 2)
      d_dt_dL_dadot t ∧
    -- (4) Lapse Friedmann equation E_N / a³
    EN / (a t) ^ 3 = 3 * Fv * H ^ 2 + 3 * H * Fdot - ρm - (2 * X * KXv - Kv) ∧
    -- (5) Scale-factor Friedmann equation E_a / (3 a²)
    Ea / (3 * (a t) ^ 2) = 2 * Fv * Hdot + 3 * Fv * H ^ 2 + Fddot + 2 * H * Fdot + Kv ∧
    -- (6) Eliminated difference (independent of K!)
    Ea / (3 * (a t) ^ 2) - EN / (a t) ^ 3 = 2 * Fv * Hdot + ρm + 2 * X * KXv + Fddot - H * Fdot := by
  have ha_ne : a t ≠ 0 := ne_of_gt ha_pos
  have h1 := hasDerivAt_minisuperspace_NL F Fphi K KX ρm0 (a t) (adot t) (φ t) (φdot t) hKX
  -- Step 2: ∂L/∂a at N_L = 1
  have h2 : HasDerivAt
      (fun av => minisuperspaceLagrangian F Fphi K ρm0 1 av (adot t) (φ t) (φdot t))
      (-3 * (adot t) ^ 2 * F (φ t) - 6 * a t * adot t * (Fphi (φ t) * φdot t)
        + 3 * (a t) ^ 2 * K (φ t) ((φdot t) ^ 2 / 2)) (a t) := by
    unfold minisuperspaceLagrangian
    have hid : HasDerivAt (fun av : ℝ => av) 1 (a t) := hasDerivAt_id (a t)
    have hsq : HasDerivAt (fun av : ℝ => av ^ 2) (2 * a t) (a t) := by
      have h : HasDerivAt (fun av : ℝ => av ^ 2) ((2 : ℕ) * (a t) ^ (2 - 1) * 1) (a t) := hid.pow 2
      exact h.congr_deriv (by norm_num)
    have hcu : HasDerivAt (fun av : ℝ => av ^ 3) (3 * (a t) ^ 2) (a t) := by
      have h : HasDerivAt (fun av : ℝ => av ^ 3) ((3 : ℕ) * (a t) ^ (3 - 1) * 1) (a t) := hid.pow 3
      exact h.congr_deriv (by norm_num)
    have ht1 : HasDerivAt (fun av : ℝ => -3 * av * (adot t) ^ 2 * F (φ t) / 1)
        (-3 * (adot t) ^ 2 * F (φ t)) (a t) :=
      ((((hid.const_mul (-3)).mul_const ((adot t) ^ 2)).mul_const (F (φ t))).div_const 1).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun av : ℝ => 3 * av ^ 2 * adot t * (Fphi (φ t) * φdot t) / 1)
        (6 * a t * adot t * (Fphi (φ t) * φdot t)) (a t) :=
      ((((hsq.const_mul 3).mul_const (adot t)).mul_const (Fphi (φ t) * φdot t)).div_const 1).congr_deriv (by ring)
    have ht3 : HasDerivAt (fun av : ℝ => 1 * av ^ 3 * K (φ t) ((φdot t) ^ 2 / (2 * 1 ^ 2)))
        (3 * (a t) ^ 2 * K (φ t) ((φdot t) ^ 2 / 2)) (a t) := by
      have hX1 : (φdot t) ^ 2 / (2 * (1 : ℝ) ^ 2) = (φdot t) ^ 2 / 2 := by ring
      have h := (hcu.const_mul 1).mul_const (K (φ t) ((φdot t) ^ 2 / (2 * 1 ^ 2)))
      exact h.congr_deriv (by rw [hX1]; ring)
    have ht4 : HasDerivAt (fun _ : ℝ => (1 : ℝ) * ρm0) 0 (a t) := hasDerivAt_const (a t) _
    exact (((ht1.sub ht2).add ht3).sub ht4).congr_deriv (by ring)
  -- Step 3: d/dt(∂L/∂ȧ)
  have h3 : HasDerivAt (fun s => -6 * F (φ s) * a s * adot s - 3 * Fdot_fn s * (a s) ^ 2)
      (-6 * (Fphi (φ t) * φdot t) * a t * adot t - 6 * F (φ t) * (adot t) ^ 2
        - 6 * F (φ t) * a t * adot_fn t - 3 * Fddot * (a t) ^ 2
        - 6 * (Fphi (φ t) * φdot t) * a t * adot t) t := by
    have hsq : HasDerivAt (fun s => (a s) ^ 2) (2 * a t * adot t) t := by
      have h : HasDerivAt (fun s => (a s) ^ 2) ((2 : ℕ) * (a t) ^ (2 - 1) * adot t) t := ha.pow 2
      exact h.congr_deriv (by norm_num)
    have hA : HasDerivAt (fun s => -6 * F (φ s) * a s * adot s)
        ((-6 * (Fphi (φ t) * φdot t) * a t + -6 * F (φ t) * adot t) * adot t
          + (-6 * F (φ t) * a t) * adot_fn t) t :=
      ((hF_comp.const_mul (-6)).mul ha).mul hadot
    have hB : HasDerivAt (fun s => 3 * Fdot_fn s * (a s) ^ 2)
        ((3 * Fddot) * (a t) ^ 2 + (3 * Fdot_fn t) * (2 * a t * adot t)) t :=
      (hFddot.const_mul 3).mul hsq
    exact (hA.sub hB).congr_deriv (by rw [hFdot_eq t]; ring)
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · field_simp [ha_ne]; ring
  · field_simp [ha_ne]; ring
  · field_simp [ha_ne]; ring

/-- **Exact Minisuperspace Noether Identity** (reparametrization invariance of cosmic time):
For any canonical scalar `K = X - V(φ)`, the lapse, scale-factor, and scalar Euler–Lagrange
residuals
- `E_N = a³ (3 F H² + 3 H Ḟ - ρ_m - (1/2) φ̇² - V)`,
- `E_a = 3 a² (2 F Ḣ + 3 F H² + F̈ + 2 H Ḟ + (1/2) φ̇² - V)`,
- `E_φ = a³ (-φ̈ - 3 H φ̇ - V_φ + 3 F_φ (Ḣ + 2 H²))`
obey the exact differential identity `d/dt E_N = ȧ E_a + φ̇ E_φ` (given dust conservation
`d/dt(a³ ρ_m) = 0`). In particular, whenever `E_N ≡ 0`, `E_a ≡ 0`, and `φ̇ ≠ 0`, the scalar
Klein–Gordon equation `E_φ = 0` holds automatically! -/
theorem minisuperspace_noether_identity
    (a H Hdot F Fdot Fddot Fphi φdot φddot V Vphi : ℝ) :
    let EN_dot :=
      3 * a ^ 2 * (a * H) * (3 * F * H ^ 2 + 3 * H * Fdot - (1 / 2 : ℝ) * φdot ^ 2 - V)
      + a ^ 3 * (3 * Fdot * H ^ 2 + 6 * F * H * Hdot + 3 * Hdot * Fdot + 3 * H * Fddot
        - φdot * φddot - Vphi * φdot)
    let Ea := 3 * a ^ 2 * (2 * F * Hdot + 3 * F * H ^ 2 + Fddot + 2 * H * Fdot
        + (1 / 2 : ℝ) * φdot ^ 2 - V)
    let Ephi := a ^ 3 * (-φddot - 3 * H * φdot - Vphi + 3 * Fphi * (Hdot + 2 * H ^ 2))
    Fdot = Fphi * φdot →
    EN_dot = (a * H) * Ea + φdot * Ephi := by
  intro EN_dot Ea Ephi hFdot
  dsimp only [EN_dot, Ea, Ephi]
  rw [hFdot]
  ring

end MinisuperspaceAction

section Theorem1LinearCage

/-- The universal second-order linear causality-cage differential operator in e-folding `N = ln a`:
$$\mathcal{L}[f] := f'' - (1 + \epsilon) f' - 2 \epsilon f.$$ -/
def cageOp (ε f f' f'' : ℝ) : ℝ :=
  f'' - (1 + ε) * f' - 2 * ε * f

/-- **Exact Cosmic-Time to E-Folding Chain Rule (via `HasDerivAt`)**:
For `N(t) = ln a(t)` with `ȧ = a H`, smooth `H(N), F(N)`:
1. `dN/dt = H`,
2. `Ḟ = H F'`,
3. `Ḣ = -ε H²` where `ε = -H'/H`,
4. `F̈ = H² (F'' - ε F')`. -/
theorem efold_time_derivatives
    {a H_N F_N F'_N : ℝ → ℝ} {t H' F' F'' : ℝ}
    (ha_pos : 0 < a t) (hH_ne : H_N (Real.log (a t)) ≠ 0)
    (ha : HasDerivAt a (a t * H_N (Real.log (a t))) t)
    (hH : HasDerivAt H_N H' (Real.log (a t)))
    (hF : HasDerivAt F_N F' (Real.log (a t)))
    (hF' : HasDerivAt F'_N F'' (Real.log (a t))) :
    let N := Real.log (a t)
    let H := H_N N
    let ε := -H' / H
    HasDerivAt (fun s => Real.log (a s)) H t ∧
    HasDerivAt (fun s => F_N (Real.log (a s))) (H * F') t ∧
    HasDerivAt (fun s => H_N (Real.log (a s))) (-ε * H ^ 2) t ∧
    HasDerivAt (fun s => H_N (Real.log (a s)) * F'_N (Real.log (a s)))
      (H ^ 2 * (F'' - ε * F'_N N)) t := by
  have ha_ne : a t ≠ 0 := ne_of_gt ha_pos
  have hN : HasDerivAt (fun s => Real.log (a s)) (H_N (Real.log (a t))) t :=
    (ha.log ha_ne).congr_deriv (by field_simp [ha_ne])
  have hFt : HasDerivAt (fun s => F_N (Real.log (a s))) (H_N (Real.log (a t)) * F') t :=
    (hF.comp t hN).congr_deriv (by ring)
  have hHt : HasDerivAt (fun s => H_N (Real.log (a s)))
      (-(-H' / H_N (Real.log (a t))) * (H_N (Real.log (a t))) ^ 2) t :=
    (hH.comp t hN).congr_deriv (by field_simp [hH_ne])
  have hF't : HasDerivAt (fun s => F'_N (Real.log (a s))) (F'' * H_N (Real.log (a t))) t :=
    hF'.comp t hN
  have hFdd : HasDerivAt (fun s => H_N (Real.log (a s)) * F'_N (Real.log (a s)))
      ((H_N (Real.log (a t))) ^ 2 * (F'' - (-H' / H_N (Real.log (a t))) * F'_N (Real.log (a t)))) t := by
    have hHcomp : HasDerivAt (fun s => H_N (Real.log (a s))) (H' * H_N (Real.log (a t))) t :=
      hH.comp t hN
    exact (hHcomp.mul hF't).congr_deriv (by field_simp [hH_ne]; ring)
  exact ⟨hN, hFt, hHt, hFdd⟩

/-- **THEOREM 1 (Exact Model-Independent Action-Derived Linear Cage)**:
For ANY smooth conformal scalar–tensor cosmology `ℒ = (1/2) F(φ) R + K(φ, X) + ℒ_m` with
`F > 0, F_* > 0, H > 0`, `N = ln a`, `ε = -H'/H`, `D = F/F_* - 1`, `Ω_m = ρ_m / (3 F_* H²)`,
and observer effective dark energy `r = 3 (1 + w_eff) Ω_DE = 2 ε - 3 Ω_m`:
1. The time-domain Friedmann difference `-2 F Ḣ = ρ_m + 2 X K_X + F̈ - H Ḟ` transforms
   identically (via `efold_time_derivatives`) into the exact linear second-order identity:
   $$D'' - (1 + \epsilon) D' - 2 \epsilon D = r - \frac{2 X K_X}{F_* H^2}.$$
2. Consequently, the scalar-sector null energy condition `X K_X ≥ 0` is **strictly equivalent**
   to the linear causality cage inequality:
   $$0 \le X K_X \iff D'' - (1 + \epsilon) D' - 2 \epsilon D \le r.$$ -/
theorem conformal_friedmann_linear_cage
    {a H_N F_N F'_N : ℝ → ℝ} {t H' F' F'' Fstar ρm X KX : ℝ}
    (ha_pos : 0 < a t) (hH_pos : 0 < H_N (Real.log (a t))) (hFstar : 0 < Fstar)
    (ha : HasDerivAt a (a t * H_N (Real.log (a t))) t)
    (hH : HasDerivAt H_N H' (Real.log (a t)))
    (hF : HasDerivAt F_N F' (Real.log (a t)))
    (hF' : HasDerivAt F'_N F'' (Real.log (a t)))
    (hF'_match : F'_N (Real.log (a t)) = F')
    -- Subtracted Friedmann equation derived from the action in cosmic time `t`:
    -- -2 F Ḣ = ρ_m + 2 X K_X + F̈ - H Ḟ
    (hFriedmann :
      let N := Real.log (a t)
      let H := H_N N
      let ε := -H' / H
      let Hdot := -ε * H ^ 2
      let Fdot := H * F'
      let Fddot := H ^ 2 * (F'' - ε * F');
      -2 * F_N N * Hdot = ρm + 2 * X * KX + Fddot - H * Fdot) :
    let N := Real.log (a t)
    let H := H_N N
    let ε := -H' / H
    let D := F_N N / Fstar - 1
    let D' := F' / Fstar
    let D'' := F'' / Fstar
    let Ωm := ρm / (3 * Fstar * H ^ 2)
    let r := 2 * ε - 3 * Ωm
    -- First confirm `HasDerivAt` yields the exact time derivatives used in `hFriedmann`:
    HasDerivAt (fun s => F_N (Real.log (a s))) (H * F') t ∧
    HasDerivAt (fun s => H_N (Real.log (a s))) (-ε * H ^ 2) t ∧
    HasDerivAt (fun s => H_N (Real.log (a s)) * F'_N (Real.log (a s))) (H ^ 2 * (F'' - ε * F')) t ∧
    -- Exact linear cage identity:
    cageOp ε D D' D'' = r - (2 * X * KX) / (Fstar * H ^ 2) ∧
    -- Exact equivalence with X K_X ≥ 0:
    (0 ≤ X * KX ↔ cageOp ε D D' D'' ≤ r) := by
  have hH_ne : H_N (Real.log (a t)) ≠ 0 := ne_of_gt hH_pos
  have hFs_ne : Fstar ≠ 0 := ne_of_gt hFstar
  have hderivs := efold_time_derivatives ha_pos hH_ne ha hH hF hF'
  have hFdd_deriv := hderivs.2.2.2
  rw [hF'_match] at hFdd_deriv
  have hid :
      cageOp (-H' / H_N (Real.log (a t))) (F_N (Real.log (a t)) / Fstar - 1) (F' / Fstar) (F'' / Fstar)
      = (2 * (-H' / H_N (Real.log (a t))) - 3 * (ρm / (3 * Fstar * (H_N (Real.log (a t))) ^ 2)))
        - 2 * X * KX / (Fstar * (H_N (Real.log (a t))) ^ 2) := by
    unfold cageOp
    dsimp only at hFriedmann
    field_simp [hFs_ne, hH_ne] at hFriedmann ⊢
    linear_combination -hFriedmann
  refine ⟨hderivs.2.1, hderivs.2.2.1, hFdd_deriv, hid, ?_⟩
  rw [hid]
  have hden : 0 < Fstar * (H_N (Real.log (a t))) ^ 2 := by positivity
  constructor
  · intro hXK
    have hfrac : 0 ≤ 2 * X * KX / (Fstar * (H_N (Real.log (a t))) ^ 2) :=
      div_nonneg (by linarith) (le_of_lt hden)
    linarith
  · intro hle
    have hfrac : 0 ≤ 2 * X * KX / (Fstar * (H_N (Real.log (a t))) ^ 2) := by linarith
    have hnum : 0 ≤ 2 * X * KX := (div_nonneg_iff.mp hfrac).resolve_right (by
      rintro ⟨_, hle0⟩; linarith) |>.1
    linarith

/-- **Equivalent `α_M` Form of the Linear Cage** (check I4 in `verify_cosmic_cage.py`):
With `α_M = F'/F`, `α_M' = F''/F - (F'/F)²`, `κ = 2 X K_X / (3 F H²)`, and
`opw = (1 + w_eff) Ω_DE = (2 ε - 3 Ω_m) / 3`:
$$\frac{1}{3}\big[\alpha_M' + \alpha_M^2 - (1 + \epsilon)\alpha_M\big]
  + \left(\frac{F_*}{F} - 1\right)\Omega_m = (1 + w_{\rm eff})\Omega_{\rm DE} - \kappa.$$ -/
theorem conformal_cage_alphaM_form
    {F F' F'' Fstar H ε ρm X KX : ℝ}
    (hF : 0 < F) (hFstar : 0 < Fstar) (hH : 0 < H)
    (hcage : cageOp ε (F / Fstar - 1) (F' / Fstar) (F'' / Fstar)
      = (2 * ε - 3 * (ρm / (3 * Fstar * H ^ 2))) - 2 * X * KX / (Fstar * H ^ 2)) :
    let αM := F' / F
    let αM' := F'' / F - (F' / F) ^ 2
    let Ωm := ρm / (3 * Fstar * H ^ 2)
    let opw := (2 * ε - 3 * Ωm) / 3
    let κ := 2 * X * KX / (3 * F * H ^ 2)
    (1 / 3 : ℝ) * (αM' + αM ^ 2 - (1 + ε) * αM) + (Fstar / F - 1) * Ωm = opw - κ := by
  have hFne : F ≠ 0 := ne_of_gt hF
  have hFsne : Fstar ≠ 0 := ne_of_gt hFstar
  have hHne : H ≠ 0 := ne_of_gt hH
  unfold cageOp at hcage
  have hcage' : F'' - (1 + ε) * F' - 2 * ε * F + ρm / H ^ 2 = -(2 * X * KX) / H ^ 2 := by
    field_simp [hFsne, hHne] at hcage ⊢
    nlinarith [hcage]
  dsimp only
  field_simp [hFne, hFsne, hHne] at hcage' ⊢
  linear_combination F * Fstar * hcage'

/-- **THEOREM 1 CONVERSE (Exact Canonical Sufficiency / Reconstruction)**:
Let `H, F, F', F'', ρ_m : ℝ → ℝ` be smooth functions on an interval `I = [a, b]` with `H > 0`,
`F > 0`, `F_* > 0`, `ε(N) = -H'(N)/H(N)`, `Ω_m(N) = ρ_m(N)/(3 F_* H(N)²)`, and
`r(N) = 2 ε(N) - 3 Ω_m(N)`.
If `(H, F)` satisfies the **strict** cage inequality everywhere on `[a, b]`,
$$D''(N) - (1 + \epsilon(N)) D'(N) - 2 \epsilon(N) D(N) < r(N),$$
then there exist explicit functions `φ' > 0`, `φ̇ = H φ' > 0`, `X = (1/2) φ̇² > 0`, and `V(N)`
such that the healthy **canonical** scalar–tensor theory `K(φ, X) = X - V(φ)` (`K_X = 1 > 0`):
1. Has strictly positive kinetic energy `φ̇(N)² = 2 X(N) > 0` for every `N ∈ [a, b]`;
2. Has `φ(N) = ∫_a^N φ'(s) ds` strictly increasing (hence injective/invertible on `[a, b]`, so
   `F(φ)` and `V(φ)` are well-defined functions of `φ`!);
3. Solves **both** Friedmann equations identically at every `N ∈ [a, b]`:
   - First Friedmann: `3 F H² + 3 H Ḟ = ρ_m + X + V`,
   - Second Friedmann: `2 F Ḣ + 3 F H² + F̈ + 2 H Ḟ = -(X - V)`.
   (By `minisuperspace_noether_identity` with `φ̇ > 0`, the Klein–Gordon equation holds too.) -/
theorem cage_strict_sufficiency_canonical
    {a b Fstar : ℝ} (hFstar : 0 < Fstar)
    (H H' F F' F'' ρm : ℝ → ℝ)
    (hH_pos : ∀ N ∈ Icc a b, 0 < H N)
    (hF_pos : ∀ N ∈ Icc a b, 0 < F N)
    (hcont_gap : ContinuousOn
      (fun N => -(F'' N - (1 + (-H' N / H N)) * F' N - 2 * (-H' N / H N) * F N + ρm N / (H N) ^ 2))
      (Icc a b))
    (hstrict : ∀ N ∈ Icc a b,
      let ε := -H' N / H N
      let Ωm := ρm N / (3 * Fstar * (H N) ^ 2)
      cageOp ε (F N / Fstar - 1) (F' N / Fstar) (F'' N / Fstar) < 2 * ε - 3 * Ωm) :
    ∃ (φ φ' X V : ℝ → ℝ),
      -- (1) Positive Planck mass and strictly positive canonical kinetic energy X = (1/2) (H φ')² > 0
      (∀ N ∈ Icc a b, 0 < F N ∧ 0 < φ' N ∧ 0 < X N ∧ X N = (1 / 2 : ℝ) * (H N * φ' N) ^ 2) ∧
      -- (2) φ(N) is strictly increasing on [a, b], hence invertible (F(φ), V(φ) well-defined!)
      StrictMonoOn φ (Icc a b) ∧
      -- (3) Both Friedmann equations hold identically for canonical K = X - V
      (∀ N ∈ Icc a b,
        let ε := -H' N / H N
        let Hdot := -ε * (H N) ^ 2
        let Fdot := H N * F' N
        let Fddot := (H N) ^ 2 * (F'' N - ε * F' N)
        3 * F N * (H N) ^ 2 + 3 * H N * Fdot = ρm N + X N + V N ∧
        2 * F N * Hdot + 3 * F N * (H N) ^ 2 + Fddot + 2 * H N * Fdot = -(X N - V N)) := by
  let gap : ℝ → ℝ := fun N =>
    -(F'' N - (1 + (-H' N / H N)) * F' N - 2 * (-H' N / H N) * F N + ρm N / (H N) ^ 2)
  have hgap_pos : ∀ N ∈ Icc a b, 0 < gap N := by
    intro N hN
    have hs := hstrict N hN
    have hHN : 0 < H N := hH_pos N hN
    have hFsne : Fstar ≠ 0 := ne_of_gt hFstar
    have hHne : H N ≠ 0 := ne_of_gt hHN
    unfold cageOp at hs
    dsimp only [gap]
    have hmul : 0 < Fstar * ((2 * (-H' N / H N) - 3 * (ρm N / (3 * Fstar * (H N) ^ 2)))
        - (F'' N / Fstar - (1 + -H' N / H N) * (F' N / Fstar)
          - 2 * (-H' N / H N) * (F N / Fstar - 1))) :=
      mul_pos hFstar (sub_pos.mpr hs)
    have hrew : Fstar * ((2 * (-H' N / H N) - 3 * (ρm N / (3 * Fstar * (H N) ^ 2)))
        - (F'' N / Fstar - (1 + -H' N / H N) * (F' N / Fstar)
          - 2 * (-H' N / H N) * (F N / Fstar - 1)))
        = -(F'' N - (1 + -H' N / H N) * F' N - 2 * (-H' N / H N) * F N + ρm N / (H N) ^ 2) := by
      field_simp [hFsne, hHne]; ring
    linarith
  let φ' : ℝ → ℝ := fun N => Real.sqrt (gap N)
  let φ : ℝ → ℝ := fun N => ∫ s in a..N, φ' s
  let X : ℝ → ℝ := fun N => (1 / 2 : ℝ) * (H N * φ' N) ^ 2
  let V : ℝ → ℝ := fun N => 3 * F N * (H N) ^ 2 + 3 * (H N) ^ 2 * F' N - ρm N - X N
  refine ⟨φ, φ', X, V, ?_, ?_, ?_⟩
  · intro N hN
    have hgp := hgap_pos N hN
    have hφ'p : 0 < φ' N := Real.sqrt_pos.mpr hgp
    have hHN := hH_pos N hN
    refine ⟨hF_pos N hN, hφ'p, ?_, rfl⟩
    dsimp only [X]
    positivity
  · -- Strict monotonicity of φ(N) = ∫_a^N √(gap s) ds on [a, b]
    intro N1 hN1 N2 hN2 hlt
    have hφ'_cont : ContinuousOn φ' (Icc a b) := hcont_gap.sqrt
    have hsub1 : uIcc a N1 ⊆ Icc a b := by
      rw [uIcc_of_le hN1.1]
      exact Icc_subset_Icc_right hN1.2
    have hint1 : IntervalIntegrable φ' volume a N1 := (hφ'_cont.mono hsub1).intervalIntegrable
    have hsub12 : uIcc N1 N2 ⊆ Icc a b := by
      rw [uIcc_of_le (le_of_lt hlt)]
      exact Icc_subset_Icc hN1.1 hN2.2
    have hint12 : IntervalIntegrable φ' volume N1 N2 := (hφ'_cont.mono hsub12).intervalIntegrable
    have hsplit : φ N2 - φ N1 = ∫ s in N1..N2, φ' s := by
      dsimp only [φ]
      have := integral_add_adjacent_intervals hint1 hint12
      linarith
    have hpos_int : 0 < ∫ s in N1..N2, φ' s := by
      apply integral_pos hlt (hφ'_cont.mono (Icc_subset_Icc hN1.1 hN2.2))
      · intro s hs
        exact le_of_lt (Real.sqrt_pos.mpr (hgap_pos s ⟨hN1.1.trans (le_of_lt hs.1), hs.2.trans hN2.2⟩))
      · exact ⟨N1, left_mem_Icc.mpr (le_of_lt hlt), Real.sqrt_pos.mpr (hgap_pos N1 hN1)⟩
    linarith
  · intro N hN
    have hgp := hgap_pos N hN
    have hsq : (φ' N) ^ 2 = gap N := Real.sq_sqrt (le_of_lt hgp)
    have hHN := hH_pos N hN
    have hHne : H N ≠ 0 := ne_of_gt hHN
    constructor
    · dsimp only [V, X]; ring
    · dsimp only [V, X]
      have hX2 : 2 * ((1 / 2 : ℝ) * (H N * φ' N) ^ 2) = (H N) ^ 2 * gap N := by
        rw [← hsq]; ring
      dsimp only [gap] at hX2
      have hX2' : (H N * φ' N) ^ 2 =
          -(H N) ^ 2 * (F'' N - (1 + -H' N / H N) * F' N - 2 * (-H' N / H N) * F N) - ρm N := by
        field_simp [hHne] at hX2 ⊢
        linarith
      linarith

/-- **THEOREM 1 (Stability-Only Einstein-Frame Cage in `G = F^{-1/2}`, via `HasDerivAt`)**:
Under the strictly weaker scalar **no-ghost condition** `2 F K_X + 3 F_φ² ≥ 0` (with `X ≥ 0`,
which allows Jordan-frame `K_X < 0` stabilized by kinetic mixing!), the conformal rescaling
`G(N) = F(N)^{-1/2}` obeys via `HasDerivAt`:
$$G'' - (1 + \epsilon) G' + \epsilon G \ge \frac{\rho_m G^3}{2 H^2}.$$ -/
theorem stability_only_einstein_frame_cage
    {F F' : ℝ → ℝ} {N F'' H ε ρm X KX Fphi : ℝ}
    (hF_pos : 0 < F N) (hH_pos : 0 < H) (hX : 0 ≤ X)
    (hF : HasDerivAt F (F' N) N)
    (hF' : HasDerivAt F' F'' N)
    -- Chain rule linking F' = dF/dN to F_φ: (H F')² = 2 X F_φ²
    (hFdot_sq : (H * F' N) ^ 2 = 2 * X * Fphi ^ 2)
    -- Background Friedmann cage identity: H² (F'' - (1+ε) F' - 2 ε F) + ρ_m = -2 X K_X
    (hFried : H ^ 2 * cageOp ε (F N) (F' N) F'' + ρm = -(2 * X * KX))
    -- Weak Einstein-frame no-ghost stability condition: 2 F K_X + 3 F_φ² ≥ 0
    (hstab : 0 ≤ 2 * F N * KX + 3 * Fphi ^ 2) :
    let G : ℝ → ℝ := fun s => (F s) ^ (-(1 / 2 : ℝ))
    let G' : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * (F s) ^ (-(3 / 2 : ℝ)) * F' s
    let G'' : ℝ := (3 / 4 : ℝ) * (F N) ^ (-(5 / 2 : ℝ)) * (F' N) ^ 2
      - (1 / 2 : ℝ) * (F N) ^ (-(3 / 2 : ℝ)) * F''
    HasDerivAt G (G' N) N ∧
    HasDerivAt G' G'' N ∧
    G'' - (1 + ε) * G' N + ε * G N ≥ ρm * (G N) ^ 3 / (2 * H ^ 2) := by
  have hFne : F N ≠ 0 := ne_of_gt hF_pos
  have hHne : H ≠ 0 := ne_of_gt hH_pos
  have hG : HasDerivAt (fun s => (F s) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (F N) ^ (-(3 / 2 : ℝ)) * F' N) N := by
    have hd := hF.rpow_const (Or.inl hFne) (p := -(1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hG' : HasDerivAt (fun s => -(1 / 2 : ℝ) * (F s) ^ (-(3 / 2 : ℝ)) * F' s)
      ((3 / 4 : ℝ) * (F N) ^ (-(5 / 2 : ℝ)) * (F' N) ^ 2
        - (1 / 2 : ℝ) * (F N) ^ (-(3 / 2 : ℝ)) * F'') N := by
    have hd1 : HasDerivAt (fun s => (F s) ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (F N) ^ (-(5 / 2 : ℝ)) * F' N) N := by
      have hd := hF.rpow_const (Or.inl hFne) (p := -(3 / 2 : ℝ))
      refine hd.congr_deriv ?_
      have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
      rw [hexp]; ring
    exact ((hd1.const_mul (-(1 / 2 : ℝ))).mul hF').congr_deriv (by ring)
  refine ⟨hG, hG', ?_⟩
  -- Power relations for F(N) > 0:
  set g := (F N) ^ (-(1 / 2 : ℝ))
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hF_pos _
  have hg2 : g ^ 2 = (F N)⁻¹ := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hF_pos)]
    norm_num [Real.rpow_neg_one]
  have hg3 : g ^ 3 = (F N) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hF_pos)]
    norm_num
  have hg5 : (F N) ^ (-(5 / 2 : ℝ)) = g ^ 3 / F N := by
    calc (F N) ^ (-(5 / 2 : ℝ))
        = (F N) ^ (-(3 / 2 : ℝ) + (-1 : ℝ)) := by congr 1; norm_num
      _ = (F N) ^ (-(3 / 2 : ℝ)) * (F N) ^ (-1 : ℝ) := Real.rpow_add hF_pos _ _
      _ = g ^ 3 / F N := by rw [← hg3, Real.rpow_neg_one, div_eq_mul_inv]
  -- Rewrite LHS - RHS in terms of g³ and the stability combination
  have hineq_F : cageOp ε (F N) (F' N) F'' + ρm / H ^ 2 ≤ 3 * (F' N) ^ 2 / (2 * F N) := by
    have hmix : 0 ≤ 2 * X * KX + 3 * (H * F' N) ^ 2 / (2 * F N) := by
      rw [hFdot_sq]
      have hrew : 2 * X * KX + 3 * (2 * X * Fphi ^ 2) / (2 * F N)
          = X * (2 * F N * KX + 3 * Fphi ^ 2) / F N := by
        field_simp [hFne]
      rw [hrew]
      exact div_nonneg (mul_nonneg hX hstab) (le_of_lt hF_pos)
    have hH2_pos : 0 < H ^ 2 := by positivity
    have h1 : H ^ 2 * (cageOp ε (F N) (F' N) F'' + ρm / H ^ 2)
        = -(2 * X * KX) := by
      field_simp [hHne]; linarith
    have h2 : H ^ 2 * (3 * (F' N) ^ 2 / (2 * F N)) = 3 * (H * F' N) ^ 2 / (2 * F N) := by
      field_simp [hFne]
    nlinarith
  -- Now multiply -(cageOp + ρm/H² - 3 F'²/(2 F)) ≥ 0 by (1/2) g³ > 0
  have hdiff :
      ((3 / 4 : ℝ) * (F N) ^ (-(5 / 2 : ℝ)) * (F' N) ^ 2
        - (1 / 2 : ℝ) * (F N) ^ (-(3 / 2 : ℝ)) * F'')
      - (1 + ε) * (-(1 / 2 : ℝ) * (F N) ^ (-(3 / 2 : ℝ)) * F' N)
      + ε * g
      - ρm * g ^ 3 / (2 * H ^ 2)
      = (1 / 2 : ℝ) * g ^ 3 * (3 * (F' N) ^ 2 / (2 * F N)
        - (cageOp ε (F N) (F' N) F'' + ρm / H ^ 2)) := by
    rw [hg5, ← hg3]
    have hg_id : ε * g = ε * (g ^ 3 * F N) := by
      have : g ^ 3 * F N = g * (g ^ 2 * F N) := by ring
      rw [this, hg2, inv_mul_cancel₀ hFne, mul_one]
    unfold cageOp
    rw [hg_id]
    field_simp [hFne, hHne]; ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * g ^ 3 *
      (3 * (F' N) ^ 2 / (2 * F N) - (cageOp ε (F N) (F' N) F'' + ρm / H ^ 2)) := by
    exact mul_nonneg (by positivity) (by linarith)
  linarith

/-- **THEOREM 1 (Exact Sturm–Liouville Cage in Redshift Log-Variable `t = ln(1+z) = -N`)**:
Define `U(t) = √(F_* / F(-t))`, `p(t) = e^t H(-t) / H_0`, `h(t) = d ln H(-t) / dt = ε(-t)`,
and `Ω_m(t) = ρ_m(-t) / (3 F_* H(-t)²)`.
1. **Exact Identity (via `HasDerivAt`)**:
   $$(p U_t)_t + p h U - \frac{3}{2} p \Omega_m U^3
     = p U^3 \frac{2 X K_X + \frac{3 \dot F^2}{2 F}}{2 F_* H^2}
     = 3 p \frac{U_t^2}{U} + p U^3 \frac{X K_X}{F_* H^2}.$$
2. **Weak Stability-Only Sturm–Liouville Inequality** (`2 F K_X + 3 F_φ² ≥ 0`, `X ≥ 0`, allowing
   `K_X < 0`!):
   $$(p U_t)_t + p h U \ge \frac{3}{2} p \Omega_m U^3.$$
3. **Strong `K_X ≥ 0` Sturm–Liouville Inequality** (`X K_X ≥ 0`):
   $$(p U_t)_t + p h U \ge \frac{3}{2} p \Omega_m U^3 + 3 p \frac{U_t^2}{U}.$$
Note: This theorem constrains the cosmological background `F(z)` directly; identifying `U` with
the observable `d_L^GW / d_L^EM = √(Σ/Σ_0)` is kept cleanly separate in Part V (as it requires
unscreened cosmological endpoints). -/
theorem stability_only_sturm_liouville_cage
    {H_t F_t F_t' : ℝ → ℝ} {t H_t' F_t'' Fstar H0 ρm X KX Fphi : ℝ}
    (hH_pos : 0 < H_t t) (hF_pos : 0 < F_t t) (hFstar : 0 < Fstar) (hH0 : 0 < H0)
    (hH : HasDerivAt H_t H_t' t)
    (hF : HasDerivAt F_t (F_t' t) t)
    (hF' : HasDerivAt F_t' F_t'' t)
    -- Chain rule in t = -N: Ḟ = -H F_t', so Ḟ² = (H F_t')² = 2 X F_φ²
    (hFdot_sq : (H_t t * F_t' t) ^ 2 = 2 * X * Fphi ^ 2)
    -- Background Friedmann cage in t = -N (F' = -F_t', F'' = F_t'', ε = h = H_t'/H_t):
    (hFried : (H_t t) ^ 2 * cageOp (H_t' / H_t t) (F_t t) (-F_t' t) F_t'' + ρm = -(2 * X * KX)) :
    let U : ℝ → ℝ := fun s => Real.sqrt (Fstar / F_t s)
    let U_t : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t s) * (F_t' s / F_t s)
    let p : ℝ → ℝ := fun s => Real.exp s * H_t s / H0
    let h := H_t' / H_t t
    let p_t := p t * (1 + h)
    let U_tt := Real.sqrt (Fstar / F_t t) *
      ((3 / 4 : ℝ) * (F_t' t / F_t t) ^ 2 - (1 / 2 : ℝ) * (F_t'' / F_t t))
    let pUt_t := p_t * U_t t + p t * U_tt
    let Ωm := ρm / (3 * Fstar * (H_t t) ^ 2)
    let Fdot := -H_t t * F_t' t
    -- (1) Derivatives via HasDerivAt:
    HasDerivAt U (U_t t) t ∧
    HasDerivAt p p_t t ∧
    HasDerivAt (fun s => p s * U_t s) pUt_t t ∧
    -- (2) Exact Sturm–Liouville identity (both forms):
    pUt_t + p t * h * U t - (3 / 2 : ℝ) * p t * Ωm * (U t) ^ 3
      = p t * (U t) ^ 3 * (2 * X * KX + 3 * Fdot ^ 2 / (2 * F_t t)) / (2 * Fstar * (H_t t) ^ 2) ∧
    pUt_t + p t * h * U t - (3 / 2 : ℝ) * p t * Ωm * (U t) ^ 3
      = 3 * p t * (U_t t) ^ 2 / U t + p t * (U t) ^ 3 * (X * KX) / (Fstar * (H_t t) ^ 2) ∧
    -- (3) Weak stability-only inequality (allows K_X < 0!):
    (0 ≤ X → 0 ≤ 2 * F_t t * KX + 3 * Fphi ^ 2 →
      pUt_t + p t * h * U t ≥ (3 / 2 : ℝ) * p t * Ωm * (U t) ^ 3) ∧
    -- (4) Strong K_X ≥ 0 inequality:
    (0 ≤ X * KX →
      pUt_t + p t * h * U t ≥ (3 / 2 : ℝ) * p t * Ωm * (U t) ^ 3 + 3 * p t * (U_t t) ^ 2 / U t) := by
  have hFne : F_t t ≠ 0 := ne_of_gt hF_pos
  have hHne : H_t t ≠ 0 := ne_of_gt hH_pos
  have hFsne : Fstar ≠ 0 := ne_of_gt hFstar
  have hH0ne : H0 ≠ 0 := ne_of_gt hH0
  have hFsF_pos : 0 < Fstar / F_t t := div_pos hFstar hF_pos
  have hU_pos : 0 < Real.sqrt (Fstar / F_t t) := Real.sqrt_pos.mpr hFsF_pos
  have hU_ne : Real.sqrt (Fstar / F_t t) ≠ 0 := ne_of_gt hU_pos
  have hU_sq : (Real.sqrt (Fstar / F_t t)) ^ 2 = Fstar / F_t t :=
    Real.sq_sqrt (le_of_lt hFsF_pos)
  -- Derivative of U(s) = √(Fstar / F_t s)
  have hdivF : HasDerivAt (fun s => Fstar / F_t s) (-Fstar * F_t' t / (F_t t) ^ 2) t :=
    ((hasDerivAt_const t Fstar).div hF hFne).congr_deriv (by ring)
  have hU_deriv : HasDerivAt (fun s => Real.sqrt (Fstar / F_t s))
      (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t)) t := by
    have hd : HasDerivAt (fun s => Real.sqrt (Fstar / F_t s))
        (1 / (2 * Real.sqrt (Fstar / F_t t)) * (-Fstar * F_t' t / (F_t t) ^ 2)) t :=
      (Real.hasDerivAt_sqrt (ne_of_gt hFsF_pos)).comp t hdivF
    refine hd.congr_deriv ?_
    have hdiv_sq : (Fstar / F_t t) / Real.sqrt (Fstar / F_t t) = Real.sqrt (Fstar / F_t t) := by
      rw [div_eq_iff hU_ne, ← sq, hU_sq]
    calc 1 / (2 * Real.sqrt (Fstar / F_t t)) * (-Fstar * F_t' t / (F_t t) ^ 2)
        = -(1 / 2 : ℝ) * ((Fstar / F_t t) / Real.sqrt (Fstar / F_t t)) * (F_t' t / F_t t) := by
            field_simp [hU_ne, hFne]
      _ = -(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t) := by
            rw [hdiv_sq]
  -- Derivative of p(s) = exp s * H_t s / H0
  have hp_deriv : HasDerivAt (fun s => Real.exp s * H_t s / H0)
      ((Real.exp t * H_t t / H0) * (1 + H_t' / H_t t)) t :=
    (((Real.hasDerivAt_exp t).mul hH).div_const H0).congr_deriv (by field_simp [hHne, hH0ne])
  -- Derivative of U_t(s)
  have hF_ratio : HasDerivAt (fun s => F_t' s / F_t s)
      ((F_t'' * F_t t - (F_t' t) ^ 2) / (F_t t) ^ 2) t :=
    (hF'.div hF hFne).congr_deriv (by ring)
  have hUt_deriv : HasDerivAt
      (fun s => -(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t s) * (F_t' s / F_t s))
      (Real.sqrt (Fstar / F_t t) *
        ((3 / 4 : ℝ) * (F_t' t / F_t t) ^ 2 - (1 / 2 : ℝ) * (F_t'' / F_t t))) t :=
    ((hU_deriv.const_mul (-(1 / 2 : ℝ))).mul hF_ratio).congr_deriv (by field_simp [hFne]; ring)
  have hpUt_deriv : HasDerivAt
      (fun s => (Real.exp s * H_t s / H0) * (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t s) * (F_t' s / F_t s)))
      ((Real.exp t * H_t t / H0) * (1 + H_t' / H_t t) *
          (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t))
        + (Real.exp t * H_t t / H0) *
          (Real.sqrt (Fstar / F_t t) *
            ((3 / 4 : ℝ) * (F_t' t / F_t t) ^ 2 - (1 / 2 : ℝ) * (F_t'' / F_t t)))) t :=
    hp_deriv.mul hUt_deriv
  -- Exact identity 1:
  have hid1 :
      ((Real.exp t * H_t t / H0) * (1 + H_t' / H_t t) *
          (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t))
        + (Real.exp t * H_t t / H0) *
          (Real.sqrt (Fstar / F_t t) *
            ((3 / 4 : ℝ) * (F_t' t / F_t t) ^ 2 - (1 / 2 : ℝ) * (F_t'' / F_t t))))
      + (Real.exp t * H_t t / H0) * (H_t' / H_t t) * Real.sqrt (Fstar / F_t t)
      - (3 / 2 : ℝ) * (Real.exp t * H_t t / H0) * (ρm / (3 * Fstar * (H_t t) ^ 2)) *
          (Real.sqrt (Fstar / F_t t)) ^ 3
      = (Real.exp t * H_t t / H0) * (Real.sqrt (Fstar / F_t t)) ^ 3 *
          (2 * X * KX + 3 * (-H_t t * F_t' t) ^ 2 / (2 * F_t t)) / (2 * Fstar * (H_t t) ^ 2) := by
    have hU3 : (Real.sqrt (Fstar / F_t t)) ^ 3 = Real.sqrt (Fstar / F_t t) * (Fstar / F_t t) := by
      have : (Real.sqrt (Fstar / F_t t)) ^ 3 =
          Real.sqrt (Fstar / F_t t) * (Real.sqrt (Fstar / F_t t)) ^ 2 := by ring
      rw [this, hU_sq]
    rw [hU3]
    unfold cageOp at hFried
    have h2XKX : 2 * X * KX =
        -((H_t t) ^ 2 * (F_t'' - (1 + H_t' / H_t t) * (-F_t' t) - 2 * (H_t' / H_t t) * F_t t) + ρm) := by
      linarith
    rw [h2XKX]
    field_simp [hFne, hHne, hFsne, hH0ne]
    ring
  -- Exact identity 2 (splitting off 3 p U_t² / U):
  have hU_part :
      (Real.exp t * H_t t / H0) * (Real.sqrt (Fstar / F_t t)) ^ 3 *
          (3 * (-H_t t * F_t' t) ^ 2 / (2 * F_t t)) / (2 * Fstar * (H_t t) ^ 2)
      = 3 * (Real.exp t * H_t t / H0) *
          (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t)) ^ 2 /
          Real.sqrt (Fstar / F_t t) := by
    have hU3 : (Real.sqrt (Fstar / F_t t)) ^ 3 = Real.sqrt (Fstar / F_t t) * (Fstar / F_t t) := by
      have : (Real.sqrt (Fstar / F_t t)) ^ 3 =
          Real.sqrt (Fstar / F_t t) * (Real.sqrt (Fstar / F_t t)) ^ 2 := by ring
      rw [this, hU_sq]
    rw [hU3]
    field_simp [hFne, hHne, hFsne, hH0ne, hU_ne]
  have hid2 :
      ((Real.exp t * H_t t / H0) * (1 + H_t' / H_t t) *
          (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t))
        + (Real.exp t * H_t t / H0) *
          (Real.sqrt (Fstar / F_t t) *
            ((3 / 4 : ℝ) * (F_t' t / F_t t) ^ 2 - (1 / 2 : ℝ) * (F_t'' / F_t t))))
      + (Real.exp t * H_t t / H0) * (H_t' / H_t t) * Real.sqrt (Fstar / F_t t)
      - (3 / 2 : ℝ) * (Real.exp t * H_t t / H0) * (ρm / (3 * Fstar * (H_t t) ^ 2)) *
          (Real.sqrt (Fstar / F_t t)) ^ 3
      = 3 * (Real.exp t * H_t t / H0) *
          (-(1 / 2 : ℝ) * Real.sqrt (Fstar / F_t t) * (F_t' t / F_t t)) ^ 2 /
          Real.sqrt (Fstar / F_t t)
        + (Real.exp t * H_t t / H0) * (Real.sqrt (Fstar / F_t t)) ^ 3 * (X * KX) /
          (Fstar * (H_t t) ^ 2) := by
    rw [hid1, ← hU_part]
    field_simp [hFne, hHne, hFsne, hH0ne]; ring
  have hp_pos : 0 < Real.exp t * H_t t / H0 := by positivity
  refine ⟨hU_deriv, hp_deriv, hpUt_deriv, hid1, hid2, ?_, ?_⟩
  · -- Weak stability-only bound
    intro hX hstab
    dsimp only
    have hnum : 0 ≤ 2 * X * KX + 3 * (-H_t t * F_t' t) ^ 2 / (2 * F_t t) := by
      have hsq : (-H_t t * F_t' t) ^ 2 = (H_t t * F_t' t) ^ 2 := by ring
      rw [hsq, hFdot_sq]
      have hrew : 2 * X * KX + 3 * (2 * X * Fphi ^ 2) / (2 * F_t t)
          = X * (2 * F_t t * KX + 3 * Fphi ^ 2) / F_t t := by
        field_simp [hFne]
      rw [hrew]
      exact div_nonneg (mul_nonneg hX hstab) (le_of_lt hF_pos)
    have hnonneg : 0 ≤ (Real.exp t * H_t t / H0) * (Real.sqrt (Fstar / F_t t)) ^ 3 *
        (2 * X * KX + 3 * (-H_t t * F_t' t) ^ 2 / (2 * F_t t)) / (2 * Fstar * (H_t t) ^ 2) :=
      div_nonneg (mul_nonneg (by positivity) hnum) (by positivity)
    linarith [hid1]
  · -- Strong K_X ≥ 0 bound
    intro hXK
    dsimp only
    have hnonneg : 0 ≤ (Real.exp t * H_t t / H0) * (Real.sqrt (Fstar / F_t t)) ^ 3 * (X * KX) /
        (Fstar * (H_t t) ^ 2) :=
      div_nonneg (mul_nonneg (by positivity) hXK) (by positivity)
    linarith [hid2]

/-- **Exact `F_*`-Rescaling Invariance of the Sturm–Liouville Cage**:
Under `F_* ↦ c F_*`, `U ↦ √c U`, `U_t ↦ √c U_t`, `(p U_t)_t ↦ √c (p U_t)_t`, `Ω_m ↦ Ω_m / c`
(`c > 0`), both the weak and strong Sturm–Liouville inequalities rescale homogeneously by `√c > 0`,
hence are strictly invariant under arbitrary normalization of `F_*`. -/
theorem sturm_liouville_scale_invariance
    {c p h U Ut pUtt Ωm : ℝ} (hc : 0 < c) :
    let sc := Real.sqrt c
    (sc * pUtt + p * h * (sc * U) ≥ (3 / 2 : ℝ) * p * (Ωm / c) * (sc * U) ^ 3 ↔
      pUtt + p * h * U ≥ (3 / 2 : ℝ) * p * Ωm * U ^ 3) ∧
    (sc * pUtt + p * h * (sc * U) ≥
        (3 / 2 : ℝ) * p * (Ωm / c) * (sc * U) ^ 3 + 3 * p * (sc * Ut) ^ 2 / (sc * U) ↔
      pUtt + p * h * U ≥ (3 / 2 : ℝ) * p * Ωm * U ^ 3 + 3 * p * Ut ^ 2 / U) := by
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt hsc_pos
  have hsc2 : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
  have hcne : c ≠ 0 := ne_of_gt hc
  have hcub : (Ωm / c) * (Real.sqrt c * U) ^ 3 = Real.sqrt c * (Ωm * U ^ 3) := by
    have : (Real.sqrt c * U) ^ 3 = Real.sqrt c * (Real.sqrt c) ^ 2 * U ^ 3 := by ring
    rw [this, hsc2]
    field_simp [hcne]
  have hUt_term : 3 * p * (Real.sqrt c * Ut) ^ 2 / (Real.sqrt c * U)
      = Real.sqrt c * (3 * p * Ut ^ 2 / U) := by
    by_cases hU : U = 0
    · simp [hU]
    · field_simp [hsc_ne, hU]
  constructor
  · rw [show (3 / 2 : ℝ) * p * (Ωm / c) * (Real.sqrt c * U) ^ 3
        = Real.sqrt c * ((3 / 2 : ℝ) * p * Ωm * U ^ 3) by
          calc (3 / 2 : ℝ) * p * (Ωm / c) * (Real.sqrt c * U) ^ 3
              = (3 / 2 : ℝ) * p * ((Ωm / c) * (Real.sqrt c * U) ^ 3) := by ring
            _ = (3 / 2 : ℝ) * p * (Real.sqrt c * (Ωm * U ^ 3)) := by rw [hcub]
            _ = Real.sqrt c * ((3 / 2 : ℝ) * p * Ωm * U ^ 3) := by ring]
    have hlhs : Real.sqrt c * pUtt + p * h * (Real.sqrt c * U)
        = Real.sqrt c * (pUtt + p * h * U) := by ring
    rw [hlhs]
    exact mul_le_mul_iff_right₀ hsc_pos
  · rw [show (3 / 2 : ℝ) * p * (Ωm / c) * (Real.sqrt c * U) ^ 3
        = Real.sqrt c * ((3 / 2 : ℝ) * p * Ωm * U ^ 3) by
          calc (3 / 2 : ℝ) * p * (Ωm / c) * (Real.sqrt c * U) ^ 3
              = (3 / 2 : ℝ) * p * ((Ωm / c) * (Real.sqrt c * U) ^ 3) := by ring
            _ = (3 / 2 : ℝ) * p * (Real.sqrt c * (Ωm * U ^ 3)) := by rw [hcub]
            _ = Real.sqrt c * ((3 / 2 : ℝ) * p * Ωm * U ^ 3) := by ring,
      hUt_term]
    have hlhs : Real.sqrt c * pUtt + p * h * (Real.sqrt c * U)
        = Real.sqrt c * (pUtt + p * h * U) := by ring
    have hrhs : Real.sqrt c * ((3 / 2 : ℝ) * p * Ωm * U ^ 3) + Real.sqrt c * (3 * p * Ut ^ 2 / U)
        = Real.sqrt c * ((3 / 2 : ℝ) * p * Ωm * U ^ 3 + 3 * p * Ut ^ 2 / U) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_iff_right₀ hsc_pos

end Theorem1LinearCage

/-! ### Part II: No-Drift, Constant-`F`, and Interior-Minimum Bounds (T2) -/

section Theorem2PointwiseBounds

/-- **THEOREM 2(a) (No Drift, No Phantom Crossing)**:
If `F ≡ F_*` (`D = D' = D'' = 0`), the linear cage `D'' - (1 + ε) D' - 2 ε D ≤ r` immediately
forces `r = 3 (1 + w_eff) Ω_DE ≥ 0` (no phantom dark energy is possible). -/
theorem no_drift_no_phantom {ε r : ℝ} (hcage : cageOp ε 0 0 0 ≤ r) : 0 ≤ r := by
  unfold cageOp at hcage
  linarith

/-- **THEOREM 2(b) (Constant-`F` Phantom Lower Bound)**:
If `F ≡ F_c` is constant (`D = F_c / F_* - 1`, `D' = D'' = 0`) and `ε > 0`, the linear cage
forces `D ≥ -r / (2 ε)`, i.e. `F_c / F_* ≥ 1 + (-r) / (2 ε)` (strictly `> 1` wherever `r < 0`). -/
theorem constant_F_phantom_lower_bound {Fc Fstar ε r : ℝ}
    (hε : 0 < ε) (hcage : cageOp ε (Fc / Fstar - 1) 0 0 ≤ r) :
    1 + (-r) / (2 * ε) ≤ Fc / Fstar ∧ (r < 0 → 1 < Fc / Fstar) := by
  unfold cageOp at hcage
  have h2ε : 0 < 2 * ε := by linarith
  have hD : -r / (2 * ε) ≤ Fc / Fstar - 1 := by
    rw [div_le_iff₀ h2ε]
    linarith
  refine ⟨by linarith, fun hr => ?_⟩
  have hpos : 0 < (-r) / (2 * ε) := div_pos (by linarith) h2ε
  linarith

/-- **THEOREM 2(c) (Pointwise Interior-Minimum Bound)**:
At any point where `D' = 0`, `D'' ≥ 0`, and `ε > 0`, the linear cage forces
`D ≥ -r / (2 ε)` (hence `D > 0` strictly wherever `r < 0`). -/
theorem interior_min_D_phantom_bound {D D'' ε r : ℝ}
    (hε : 0 < ε) (hD'' : 0 ≤ D'') (hcage : cageOp ε D 0 D'' ≤ r) :
    -r / (2 * ε) ≤ D ∧ (r < 0 → 0 < D) := by
  unfold cageOp at hcage
  have h2ε : 0 < 2 * ε := by linarith
  have hD : -r / (2 * ε) ≤ D := by
    rw [div_le_iff₀ h2ε]
    linarith
  refine ⟨hD, fun hr => ?_⟩
  have hpos : 0 < -r / (2 * ε) := div_pos (by linarith) h2ε
  linarith

/-- Second derivative test for an interior local minimum (`IsLocalMin`), proved directly from
Mathlib `HasDerivAt` and Mean Value Theorem. -/
lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {x₀ f'' : ℝ}
    (hmin : IsLocalMin f x₀)
    (hf : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' f'' x₀) :
    f' x₀ = 0 ∧ 0 ≤ f'' := by
  have hf0 : HasDerivAt f (f' x₀) x₀ := hf.self_of_nhds
  have h0 : f' x₀ = 0 := hmin.hasDerivAt_eq_zero hf0
  refine ⟨h0, ?_⟩
  by_contra hlt
  push Not at hlt
  -- Since f'' < 0 and f'(x₀) = 0, f'(x) < 0 on (x₀, x₀ + δ) for small δ > 0.
  have hslope : Tendsto (slope f' x₀) (𝓝[>] x₀) (𝓝 f'') :=
    (hasDerivAt_iff_tendsto_slope.mp hf').mono_left (nhdsGT_le_nhdsNE x₀)
  have hneg_slope : ∀ᶠ x in 𝓝[>] x₀, slope f' x₀ x < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  -- Extract δ > 0 so that on [x₀, x₀ + δ]:
  -- (i) f(x₀) ≤ f(x), (ii) HasDerivAt f (f' x) x, (iii) f'(x) < 0 for x ∈ (x₀, x₀ + δ].
  have h1 : ∀ᶠ x in 𝓝 x₀, f x₀ ≤ f x := hmin
  rw [Metric.eventually_nhds_iff] at h1 hf
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := h1
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hf
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_slope
  obtain ⟨δ3, hδ3_pos, hδ3⟩ := hneg_slope
  set δ := min (min δ1 δ2) (δ3 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos hδ2_pos) (by linarith)
  have hδ_lt1 : δ ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt2 : δ ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt3 : δ < δ3 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Apply Mean Value Theorem on [x₀, x₀ + δ / 2]
  have hhalf_pos : 0 < δ / 2 := by linarith
  have hdiff_on : ∀ x ∈ Icc x₀ (x₀ + δ / 2), HasDerivAt f (f' x) x := by
    intro x hx
    apply hδ2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hδ_lt2]
  have hcont : ContinuousOn f (Icc x₀ (x₀ + δ / 2)) :=
    fun x hx => (hdiff_on x hx).continuousAt.continuousWithinAt
  have hdiff_oo : DifferentiableOn ℝ f (Ioo x₀ (x₀ + δ / 2)) :=
    fun x hx => (hdiff_on x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope f (by linarith : x₀ < x₀ + δ / 2) hcont hdiff_oo
  have hc_deriv : deriv f c = f' c := (hdiff_on c (Ioo_subset_Icc_self hc)).deriv
  rw [hc_deriv] at hMVT
  have hfc_neg : f' c < 0 := by
    have hdist_c : dist c x₀ < δ3 := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2, hδ_lt3]
    have hs := hδ3 hdist_c hc.1
    rw [slope_def_field, h0, sub_zero] at hs
    have hcx0 : 0 < c - x₀ := sub_pos.mpr hc.1
    exact (div_neg_iff.mp hs).resolve_left (by rintro ⟨_, h⟩; linarith) |>.1
  have hfx_ge : f x₀ ≤ f (x₀ + δ / 2) := by
    apply hδ1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hδ_lt1]
  have hfrac_nonneg : 0 ≤ (f (x₀ + δ / 2) - f x₀) / (x₀ + δ / 2 - x₀) :=
    div_nonneg (sub_nonneg.mpr hfx_ge) (by linarith)
  linarith

/-- **THEOREM 2(c) (Calculus Version from `IsLocalMin`)**:
At any interior local minimum `N₀` of a `C²` function `D` lying in a phantom region (`r N₀ < 0`)
with `ε N₀ > 0`, both `D'(N₀) = 0` and `D''(N₀) ≥ 0` follow from Mathlib `IsLocalMin`, forcing
`D(N₀) ≥ -r(N₀) / (2 ε(N₀)) > 0`. -/
theorem interior_local_min_D_phantom_bound
    {D D' : ℝ → ℝ} {N₀ D'' ε r : ℝ}
    (hmin : IsLocalMin D N₀)
    (hD : ∀ᶠ N in 𝓝 N₀, HasDerivAt D (D' N) N)
    (hD' : HasDerivAt D' D'' N₀)
    (hε : 0 < ε) (hr : r < 0)
    (hcage : cageOp ε (D N₀) (D' N₀) D'' ≤ r) :
    -r / (2 * ε) ≤ D N₀ ∧ 0 < D N₀ := by
  obtain ⟨h0, h2⟩ := second_deriv_nonneg_of_isLocalMin hmin hD hD'
  rw [h0] at hcage
  have hb := interior_min_D_phantom_bound hε h2 hcage
  exact ⟨hb.1, hb.2 hr⟩

end Theorem2PointwiseBounds

/-! ### Part III: Weak-Form Boundary-Independent Adjoint Integral Lower Bound (T3) -/

section Theorem3WeakForm

/-- Formal adjoint operator `L†[χ] = χ'' + ((1 + ε) χ)' - 2 ε χ` of the causality-cage operator
`L[D] = D'' - (1 + ε) D' - 2 ε D`. -/
def cageAdjoint (ε ε' χ χ' χ'' : ℝ) : ℝ :=
  χ'' + ((1 + ε) * χ' + ε' * χ) - 2 * ε * χ

/-- **Exact Green–Lagrange Adjoint Integration-by-Parts Identity (via `integral_mul_deriv_eq_deriv_mul` twice)**:
For any `C²` function `D`, `C²` test bump `χ` with `χ(a) = χ(b) = χ'(a) = χ'(b) = 0`, and `C¹`
`ε` on `[a, b]` (with ZERO boundary conditions on `D` or `D'`!):
$$\int_a^b \chi(N)\,\mathcal{L}[D](N)\,dN = \int_a^b D(N)\,\mathcal{L}^\dagger[\chi](N)\,dN.$$ -/
theorem weak_form_adjoint_ibp_identity
    {a b : ℝ} (hab : a ≤ b)
    {D D' D'' χ χ' χ'' ε ε' : ℝ → ℝ}
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (D' x) x)
    (hD' : ∀ x ∈ Icc a b, HasDerivAt D' (D'' x) x)
    (hχ : ∀ x ∈ Icc a b, HasDerivAt χ (χ' x) x)
    (hχ' : ∀ x ∈ Icc a b, HasDerivAt χ' (χ'' x) x)
    (hε : ∀ x ∈ Icc a b, HasDerivAt ε (ε' x) x)
    (hD''_cont : ContinuousOn D'' (Icc a b))
    (hχ''_cont : ContinuousOn χ'' (Icc a b))
    (hε'_cont : ContinuousOn ε' (Icc a b))
    (hχa : χ a = 0) (hχb : χ b = 0)
    (hχ'a : χ' a = 0) (hχ'b : χ' b = 0) :
    ∫ x in a..b, χ x * cageOp (ε x) (D x) (D' x) (D'' x)
      = ∫ x in a..b, D x * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x) := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hD_cont : ContinuousOn D (Icc a b) := fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hD'_cont : ContinuousOn D' (Icc a b) := fun x hx => (hD' x hx).continuousAt.continuousWithinAt
  have hχ_cont : ContinuousOn χ (Icc a b) := fun x hx => (hχ x hx).continuousAt.continuousWithinAt
  have hχ'_cont : ContinuousOn χ' (Icc a b) := fun x hx => (hχ' x hx).continuousAt.continuousWithinAt
  have hε_cont : ContinuousOn ε (Icc a b) := fun x hx => (hε x hx).continuousAt.continuousWithinAt
  -- Step 1: First integration by parts on ∫ χ D''
  have hibp1 : ∫ x in a..b, χ x * D'' x = - ∫ x in a..b, χ' x * D' x := by
    have h := integral_mul_deriv_eq_deriv_mul
      (u := χ) (u' := χ') (v := D') (v' := D'')
      (fun x hx => hχ x (huIcc ▸ hx))
      (fun x hx => hD' x (huIcc ▸ hx))
      (hχ'_cont.intervalIntegrable_of_Icc hab)
      (hD''_cont.intervalIntegrable_of_Icc hab)
    rw [hχb, hχa] at h
    linarith
  -- Step 2: Second integration by parts on ∫ χ' D'
  have hibp2 : ∫ x in a..b, χ' x * D' x = - ∫ x in a..b, χ'' x * D x := by
    have h := integral_mul_deriv_eq_deriv_mul
      (u := χ') (u' := χ'') (v := D) (v' := D')
      (fun x hx => hχ' x (huIcc ▸ hx))
      (fun x hx => hD x (huIcc ▸ hx))
      (hχ''_cont.intervalIntegrable_of_Icc hab)
      (hD'_cont.intervalIntegrable_of_Icc hab)
    rw [hχ'b, hχ'a] at h
    linarith
  have hterm1 : ∫ x in a..b, χ x * D'' x = ∫ x in a..b, D x * χ'' x := by
    rw [hibp1, hibp2, neg_neg]
    congr 1; ext x; ring
  -- Step 3: Integration by parts on ∫ ((1 + ε) χ) D'
  have h1εχ_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun s => (1 + ε s) * χ s) ((1 + ε x) * χ' x + ε' x * χ x) x := by
    intro x hx
    have hx' : x ∈ Icc a b := huIcc ▸ hx
    have h1 := ((hasDerivAt_const x (1 : ℝ)).add (hε x hx')).mul (hχ x hx')
    exact h1.congr_deriv (by simp only [Pi.add_apply]; ring)
  have h1εχ'_cont : ContinuousOn (fun x => (1 + ε x) * χ' x + ε' x * χ x) (Icc a b) :=
    ((continuousOn_const.add hε_cont).mul hχ'_cont).add (hε'_cont.mul hχ_cont)
  have hibp3 : ∫ x in a..b, ((1 + ε x) * χ x) * D' x
      = - ∫ x in a..b, ((1 + ε x) * χ' x + ε' x * χ x) * D x := by
    have h := integral_mul_deriv_eq_deriv_mul
      (u := fun s => (1 + ε s) * χ s)
      (u' := fun s => (1 + ε s) * χ' s + ε' s * χ s)
      (v := D) (v' := D')
      h1εχ_deriv
      (fun x hx => hD x (huIcc ▸ hx))
      (h1εχ'_cont.intervalIntegrable_of_Icc hab)
      (hD'_cont.intervalIntegrable_of_Icc hab)
    rw [hχb, hχa] at h
    simp only [mul_zero, zero_mul, sub_zero, zero_sub] at h
    exact h
  -- Combine all three terms using linearity of intervalIntegral
  have hi1 : IntervalIntegrable (fun x => χ x * D'' x) volume a b :=
    (hχ_cont.mul hD''_cont).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x => ((1 + ε x) * χ x) * D' x) volume a b :=
    (((continuousOn_const.add hε_cont).mul hχ_cont).mul hD'_cont).intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable (fun x => 2 * ε x * χ x * D x) volume a b :=
    (((continuousOn_const.mul hε_cont).mul hχ_cont).mul hD_cont).intervalIntegrable_of_Icc hab
  have hj1 : IntervalIntegrable (fun x => D x * χ'' x) volume a b :=
    (hD_cont.mul hχ''_cont).intervalIntegrable_of_Icc hab
  have hj2 : IntervalIntegrable (fun x => D x * ((1 + ε x) * χ' x + ε' x * χ x)) volume a b :=
    (hD_cont.mul h1εχ'_cont).intervalIntegrable_of_Icc hab
  have hj3 : IntervalIntegrable (fun x => D x * (2 * ε x * χ x)) volume a b :=
    (hD_cont.mul ((continuousOn_const.mul hε_cont).mul hχ_cont)).intervalIntegrable_of_Icc hab
  have hlhs_eq : (fun x => χ x * cageOp (ε x) (D x) (D' x) (D'' x))
      = fun x => (χ x * D'' x - ((1 + ε x) * χ x) * D' x) - 2 * ε x * χ x * D x := by
    ext x; unfold cageOp; ring
  have hrhs_eq : (fun x => D x * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x))
      = fun x => (D x * χ'' x + D x * ((1 + ε x) * χ' x + ε' x * χ x))
        - D x * (2 * ε x * χ x) := by
    ext x; unfold cageAdjoint; ring
  rw [hlhs_eq, hrhs_eq]
  rw [integral_sub (hi1.sub hi2) hi3, integral_sub hi1 hi2]
  rw [integral_sub (hj1.add hj2) hj3, integral_add hj1 hj2]
  rw [hterm1, hibp3]
  have hmid : -∫ x in a..b, ((1 + ε x) * χ' x + ε' x * χ x) * D x
      = -∫ x in a..b, D x * ((1 + ε x) * χ' x + ε' x * χ x) := by
    congr 1; congr 1; ext x; ring
  have hlast : ∫ x in a..b, 2 * ε x * χ x * D x = ∫ x in a..b, D x * (2 * ε x * χ x) := by
    congr 1; ext x; ring
  rw [hmid, hlast]; ring

/-- **THEOREM 3 (Weak-Form Boundary-Independent Adjoint Integral Lower Bound)**:
For ANY `C²` function `D` satisfying the causality cage `L[D] ≤ r` on `[a, b]` (with **ZERO**
boundary conditions on `D` or `D'`, surviving 100% Solar-System screening!), and ANY `C²`
nonnegative test bump `χ ≥ 0` on `[a, b]` vanishing to first order at the endpoints
(`χ(a) = χ(b) = χ'(a) = χ'(b) = 0`):
$$\left(\sup_{N \in [a, b]} |D(N)|\right) \cdot
  \int_a^b \big|\chi'' + ((1 + \epsilon)\chi)' - 2 \epsilon \chi\big|\,dN
  \;\ge\; \int_a^b \chi\,(-r)\,dN.$$ -/
theorem weak_form_sup_D_lower_bound
    {a b : ℝ} (hab : a ≤ b)
    {D D' D'' χ χ' χ'' ε ε' r : ℝ → ℝ}
    (hD : ∀ x ∈ Icc a b, HasDerivAt D (D' x) x)
    (hD' : ∀ x ∈ Icc a b, HasDerivAt D' (D'' x) x)
    (hχ : ∀ x ∈ Icc a b, HasDerivAt χ (χ' x) x)
    (hχ' : ∀ x ∈ Icc a b, HasDerivAt χ' (χ'' x) x)
    (hε : ∀ x ∈ Icc a b, HasDerivAt ε (ε' x) x)
    (hD''_cont : ContinuousOn D'' (Icc a b))
    (hχ''_cont : ContinuousOn χ'' (Icc a b))
    (hε'_cont : ContinuousOn ε' (Icc a b))
    (hr_cont : ContinuousOn r (Icc a b))
    (hχ_nonneg : ∀ x ∈ Icc a b, 0 ≤ χ x)
    (hχa : χ a = 0) (hχb : χ b = 0)
    (hχ'a : χ' a = 0) (hχ'b : χ' b = 0)
    (hcage : ∀ x ∈ Icc a b, cageOp (ε x) (D x) (D' x) (D'' x) ≤ r x) :
    sSup ((fun N => |D N|) '' Icc a b) *
      (∫ x in a..b, |cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)|)
      ≥ ∫ x in a..b, χ x * (-r x) := by
  have hD_cont : ContinuousOn D (Icc a b) := fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hD'_cont : ContinuousOn D' (Icc a b) := fun x hx => (hD' x hx).continuousAt.continuousWithinAt
  have hχ_cont : ContinuousOn χ (Icc a b) := fun x hx => (hχ x hx).continuousAt.continuousWithinAt
  have hχ'_cont : ContinuousOn χ' (Icc a b) := fun x hx => (hχ' x hx).continuousAt.continuousWithinAt
  have hε_cont : ContinuousOn ε (Icc a b) := fun x hx => (hε x hx).continuousAt.continuousWithinAt
  have hLadj_cont : ContinuousOn (fun x => cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)) (Icc a b) := by
    unfold cageAdjoint
    exact (hχ''_cont.add (((continuousOn_const.add hε_cont).mul hχ'_cont).add
      (hε'_cont.mul hχ_cont))).sub ((continuousOn_const.mul hε_cont).mul hχ_cont)
  have hLD_cont : ContinuousOn (fun x => cageOp (ε x) (D x) (D' x) (D'' x)) (Icc a b) := by
    unfold cageOp
    exact (hD''_cont.sub ((continuousOn_const.add hε_cont).mul hD'_cont)).sub
      ((continuousOn_const.mul hε_cont).mul hD_cont)
  -- Boundedness of |D| on compact [a, b]
  have hbdd : BddAbove ((fun N => |D N|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hD_cont.abs).bddAbove
  set M := sSup ((fun N => |D N|) '' Icc a b)
  have hle_M : ∀ x ∈ Icc a b, |D x| ≤ M :=
    fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  -- Step 1: ∫ χ (-r) ≤ ∫ χ (-L[D]) = - ∫ χ L[D]
  have hstep1 : ∫ x in a..b, χ x * (-r x)
      ≤ ∫ x in a..b, -(χ x * cageOp (ε x) (D x) (D' x) (D'' x)) := by
    apply integral_mono_on hab
      ((hχ_cont.mul hr_cont.neg).intervalIntegrable_of_Icc hab)
      ((hχ_cont.mul hLD_cont).neg.intervalIntegrable_of_Icc hab)
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (hcage x hx) (hχ_nonneg x hx)
    change χ x * (-r x) ≤ -(χ x * cageOp (ε x) (D x) (D' x) (D'' x))
    linarith
  -- Step 2: - ∫ χ L[D] = ∫ (-D) L†[χ]
  have hibp := weak_form_adjoint_ibp_identity hab hD hD' hχ hχ' hε
    hD''_cont hχ''_cont hε'_cont hχa hχb hχ'a hχ'b
  have hstep2 : ∫ x in a..b, -(χ x * cageOp (ε x) (D x) (D' x) (D'' x))
      = ∫ x in a..b, (-D x) * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x) := by
    rw [intervalIntegral.integral_neg, hibp, ← intervalIntegral.integral_neg]
    congr 1; ext x; ring
  -- Step 3: ∫ (-D) L†[χ] ≤ ∫ M * |L†[χ]| = M * ∫ |L†[χ]|
  have hstep3 : ∫ x in a..b, (-D x) * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)
      ≤ ∫ x in a..b, M * |cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)| := by
    apply integral_mono_on hab
      ((hD_cont.neg.mul hLadj_cont).intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul hLadj_cont.abs).intervalIntegrable_of_Icc hab)
    intro x hx
    change (-D x) * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)
      ≤ M * |cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)|
    calc (-D x) * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)
        ≤ |(-D x) * cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)| := le_abs_self _
      _ = |D x| * |cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)| := by rw [abs_mul, abs_neg]
      _ ≤ M * |cageAdjoint (ε x) (ε' x) (χ x) (χ' x) (χ'' x)| :=
          mul_le_mul_of_nonneg_right (hle_M x hx) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hstep3
  linarith

/-- **THEOREM 3 (Unscreened Drift-Rate Lower Bound)**:
If in addition `D(0) = 0` (unscreened today) and `χ ≥ 0` is `C¹` on `[a, b] ⊆ (-∞, 0]` with
`χ(a) = χ(b) = 0` and `ε ≥ 0`, then integrating by parts once gives:
$$\left(\sup_{N \in [a, 0]} |D'(N)|\right) \cdot
  \left(\int_a^b |\chi' + (1 + \epsilon)\chi|\,dN + 2 \int_a^b \epsilon\,\chi\,|N|\,dN\right)
  \;\ge\; \int_a^b \chi\,(-r)\,dN.$$ -/
theorem weak_form_unscreened_drift_bound
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0)
    {D D' D'' χ χ' ε r : ℝ → ℝ}
    (hD : ∀ x ∈ Icc a 0, HasDerivAt D (D' x) x)
    (hD' : ∀ x ∈ Icc a b, HasDerivAt D' (D'' x) x)
    (hχ : ∀ x ∈ Icc a b, HasDerivAt χ (χ' x) x)
    (hD'_cont0 : ContinuousOn D' (Icc a 0))
    (hD''_cont : ContinuousOn D'' (Icc a b))
    (hχ'_cont : ContinuousOn χ' (Icc a b))
    (hε_cont : ContinuousOn ε (Icc a b))
    (hr_cont : ContinuousOn r (Icc a b))
    (hD0 : D 0 = 0)
    (hχ_nonneg : ∀ x ∈ Icc a b, 0 ≤ χ x)
    (hε_nonneg : ∀ x ∈ Icc a b, 0 ≤ ε x)
    (hχa : χ a = 0) (hχb : χ b = 0)
    (hcage : ∀ x ∈ Icc a b, cageOp (ε x) (D x) (D' x) (D'' x) ≤ r x) :
    sSup ((fun N => |D' N|) '' Icc a 0) *
      ((∫ x in a..b, |χ' x + (1 + ε x) * χ x|) + 2 * ∫ x in a..b, ε x * χ x * |x|)
      ≥ ∫ x in a..b, χ x * (-r x) := by
  have ha0 : a ≤ 0 := hab.trans hb0
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hsub0 : Icc a b ⊆ Icc a 0 := Icc_subset_Icc_right hb0
  have hD_cont : ContinuousOn D (Icc a b) :=
    fun x hx => (hD x (hsub0 hx)).continuousAt.continuousWithinAt
  have hD'_cont : ContinuousOn D' (Icc a b) := hD'_cont0.mono hsub0
  have hχ_cont : ContinuousOn χ (Icc a b) := fun x hx => (hχ x hx).continuousAt.continuousWithinAt
  have hbdd : BddAbove ((fun N => |D' N|) '' Icc a 0) :=
    (isCompact_Icc.image_of_continuousOn hD'_cont0.abs).bddAbove
  set A := sSup ((fun N => |D' N|) '' Icc a 0)
  have hle_A : ∀ x ∈ Icc a 0, |D' x| ≤ A :=
    fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  -- Mean Value Theorem bound: for x ∈ [a, 0], |D x| = |D 0 - D x| ≤ A * |x|
  have hD_bound : ∀ x ∈ Icc a b, |D x| ≤ A * |x| := by
    intro x hx
    have hx0 : x ≤ 0 := hx.2.trans hb0
    rcases eq_or_lt_of_le hx0 with rfl | hxlt
    · simp [hD0]
    · have hcont_x0 : ContinuousOn D (Icc x 0) :=
        fun s hs => (hD s ⟨hx.1.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt
      have hdiff_x0 : DifferentiableOn ℝ D (Ioo x 0) :=
        fun s hs => (hD s ⟨hx.1.trans (le_of_lt hs.1), le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope D hxlt hcont_x0 hdiff_x0
      have hc_mem : c ∈ Icc a 0 := ⟨hx.1.trans (le_of_lt hc.1), le_of_lt hc.2⟩
      have hderiv_c : deriv D c = D' c := (hD c hc_mem).deriv
      rw [hderiv_c, hD0, zero_sub, zero_sub] at hMVT
      have hDx_eq : D x = x * D' c := by
        have hxne : -x ≠ 0 := by linarith
        have hmul := congr_arg ((-x) * ·) hMVT
        have hcancel : -x * (-D x / -x) = -D x := mul_div_cancel₀ _ hxne
        rw [hcancel] at hmul
        linarith
      rw [hDx_eq, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hle_A c hc_mem) (abs_nonneg x)
  -- Single integration by parts on ∫ χ D''
  have hibp : ∫ x in a..b, χ x * D'' x = - ∫ x in a..b, χ' x * D' x := by
    have h := integral_mul_deriv_eq_deriv_mul
      (u := χ) (u' := χ') (v := D') (v' := D'')
      (fun x hx => hχ x (huIcc ▸ hx))
      (fun x hx => hD' x (huIcc ▸ hx))
      (hχ'_cont.intervalIntegrable_of_Icc hab)
      (hD''_cont.intervalIntegrable_of_Icc hab)
    rw [hχb, hχa] at h
    linarith
  -- Rewrite -∫ χ L[D] = ∫ (χ' + (1 + ε) χ) D' + 2 ∫ ε χ D
  have hi1 : IntervalIntegrable (fun x => χ x * D'' x) volume a b :=
    (hχ_cont.mul hD''_cont).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x => (1 + ε x) * χ x * D' x) volume a b :=
    (((continuousOn_const.add hε_cont).mul hχ_cont).mul hD'_cont).intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable (fun x => 2 * ε x * χ x * D x) volume a b :=
    (((continuousOn_const.mul hε_cont).mul hχ_cont).mul hD_cont).intervalIntegrable_of_Icc hab
  have hi_chi'D' : IntervalIntegrable (fun x => χ' x * D' x) volume a b :=
    (hχ'_cont.mul hD'_cont).intervalIntegrable_of_Icc hab
  have hLD_cont : ContinuousOn (fun x => cageOp (ε x) (D x) (D' x) (D'' x)) (Icc a b) := by
    unfold cageOp
    exact (hD''_cont.sub ((continuousOn_const.add hε_cont).mul hD'_cont)).sub
      ((continuousOn_const.mul hε_cont).mul hD_cont)
  have hstep1 : ∫ x in a..b, χ x * (-r x)
      ≤ - ∫ x in a..b, χ x * cageOp (ε x) (D x) (D' x) (D'' x) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_mono_on hab
      ((hχ_cont.mul hr_cont.neg).intervalIntegrable_of_Icc hab)
      ((hχ_cont.mul hLD_cont).neg.intervalIntegrable_of_Icc hab)
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (hcage x hx) (hχ_nonneg x hx)
    change χ x * (-r x) ≤ -(χ x * cageOp (ε x) (D x) (D' x) (D'' x))
    linarith
  have hrew : - ∫ x in a..b, χ x * cageOp (ε x) (D x) (D' x) (D'' x)
      = (∫ x in a..b, (χ' x + (1 + ε x) * χ x) * D' x)
        + ∫ x in a..b, 2 * ε x * χ x * D x := by
    have hfun : (fun x => χ x * cageOp (ε x) (D x) (D' x) (D'' x))
        = fun x => (χ x * D'' x - (1 + ε x) * χ x * D' x) - 2 * ε x * χ x * D x := by
      ext x; unfold cageOp; ring
    have hfun2 : (fun x => (χ' x + (1 + ε x) * χ x) * D' x)
        = fun x => χ' x * D' x + (1 + ε x) * χ x * D' x := by
      ext x; ring
    rw [hfun, integral_sub (hi1.sub hi2) hi3, integral_sub hi1 hi2, hibp, hfun2,
      integral_add hi_chi'D' hi2]
    ring
  have hbound1 : ∫ x in a..b, (χ' x + (1 + ε x) * χ x) * D' x
      ≤ A * ∫ x in a..b, |χ' x + (1 + ε x) * χ x| := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab
      (((hχ'_cont.add ((continuousOn_const.add hε_cont).mul hχ_cont)).mul hD'_cont).intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul (hχ'_cont.add ((continuousOn_const.add hε_cont).mul hχ_cont)).abs).intervalIntegrable_of_Icc hab)
    intro x hx
    change (χ' x + (1 + ε x) * χ x) * D' x ≤ A * |χ' x + (1 + ε x) * χ x|
    calc (χ' x + (1 + ε x) * χ x) * D' x
        ≤ |(χ' x + (1 + ε x) * χ x) * D' x| := le_abs_self _
      _ = |χ' x + (1 + ε x) * χ x| * |D' x| := abs_mul _ _
      _ ≤ |χ' x + (1 + ε x) * χ x| * A := mul_le_mul_of_nonneg_left (hle_A x (hsub0 hx)) (abs_nonneg _)
      _ = A * |χ' x + (1 + ε x) * χ x| := mul_comm _ _
  have hbound2 : ∫ x in a..b, 2 * ε x * χ x * D x
      ≤ A * (2 * ∫ x in a..b, ε x * χ x * |x|) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab hi3
      ((continuousOn_const.mul (continuousOn_const.mul ((hε_cont.mul hχ_cont).mul continuousOn_id.abs))).intervalIntegrable_of_Icc hab)
    intro x hx
    have h2εχ : 0 ≤ 2 * ε x * χ x := by
      have := mul_nonneg (hε_nonneg x hx) (hχ_nonneg x hx); linarith
    have hDle : D x ≤ A * |x| := (le_abs_self (D x)).trans (hD_bound x hx)
    have hmul := mul_le_mul_of_nonneg_left hDle h2εχ
    change 2 * ε x * χ x * D x ≤ A * (2 * (ε x * χ x * |x|))
    linarith
  linarith

end Theorem3WeakForm

/-! ### Part IV: Unscreened Positive-Green's-Function Upper Envelope (T4) -/

section Theorem4UpperEnvelope

/-- **Forward Perturbation Lemma for the Backward Cage ODE**:
If `v` is `C²` on `[0, T]` (`T ≥ 0`) with `v(0) > 0`, `v'(0) > 0`, `ε ≥ 0`, and
`v''(t) + (1 + ε(t)) v'(t) - 2 ε(t) v(t) > 0` for all `t ∈ [0, T]`, then
`v'(t) > 0` and `v(t) > 0` for ALL `t ∈ [0, T]`. -/
lemma forward_ode_strict_pos
    {T : ℝ} (hT : 0 ≤ T) {v v' v'' ε : ℝ → ℝ}
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Icc 0 T, HasDerivAt v' (v'' t) t)
    (hv0 : 0 < v 0) (hv'0 : 0 < v' 0)
    (hε : ∀ t ∈ Icc 0 T, 0 ≤ ε t)
    (hode : ∀ t ∈ Icc 0 T, 0 < v'' t + (1 + ε t) * v' t - 2 * ε t * v t) :
    ∀ t ∈ Icc 0 T, 0 < v' t ∧ 0 < v t := by
  have hv'_cont : ContinuousOn v' (Icc 0 T) := fun t ht => (hv' t ht).continuousAt.continuousWithinAt
  have hv'_pos : ∀ t ∈ Icc 0 T, 0 < v' t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_mem, ht₁_le⟩ := hnot
    let S : Set ℝ := {t ∈ Icc 0 T | v' t ≤ 0}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁_mem, ht₁_le⟩
    have hS_closed : IsClosed S :=
      hv'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_Icc : tstar ∈ Icc 0 T := htstar_mem.1
    have htstar_le0 : v' tstar ≤ 0 := htstar_mem.2
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_Icc.1 with h0 | hpos
      · exfalso; rw [← h0] at htstar_le0; linarith
      · exact hpos
    -- For all t ∈ [0, tstar), v'(t) > 0
    have hlt_pos : ∀ t ∈ Ico 0 tstar, 0 < v' t := by
      intro t ht
      by_contra hle
      push Not at hle
      have ht_S : t ∈ S := ⟨⟨ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩, hle⟩
      have := csInf_le hS_bdd ht_S
      linarith [ht.2]
    -- By continuity of v' on [0, tstar], v'(tstar) = 0
    have hv'star_ge0 : 0 ≤ v' tstar := by
      have hcont_at : Tendsto v' (𝓝[<] tstar) (𝓝 (v' tstar)) := by
        have hwithin : ContinuousWithinAt v' (Icc 0 T) tstar := hv'_cont tstar htstar_Icc
        refine hwithin.tendsto.mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsLT htstar_pos] with t ht
        exact ⟨le_of_lt ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩
      apply ge_of_tendsto hcont_at
      filter_upwards [Ioo_mem_nhdsLT htstar_pos] with t ht
      exact le_of_lt (hlt_pos t ⟨le_of_lt ht.1, ht.2⟩)
    have hv'star_eq0 : v' tstar = 0 := le_antisymm htstar_le0 hv'star_ge0
    -- Since v' > 0 on [0, tstar), v is nondecreasing on [0, tstar], so v(tstar) ≥ v(0) > 0
    have hvstar_pos : 0 < v tstar := by
      have hmono : MonotoneOn v (Icc 0 tstar) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar)
        · exact fun t ht => (hv t ⟨ht.1, ht.2.trans htstar_Icc.2⟩).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hv t ⟨le_of_lt ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hv t ⟨le_of_lt ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩).deriv]
          exact le_of_lt (hlt_pos t ⟨le_of_lt ht.1, ht.2⟩)
      have := hmono (left_mem_Icc.mpr (le_of_lt htstar_pos))
        (right_mem_Icc.mpr (le_of_lt htstar_pos)) (le_of_lt htstar_pos)
      linarith
    -- Left slope of v' at tstar is negative on (0, tstar), hence v''(tstar) ≤ 0
    have hv''star_le0 : v'' tstar ≤ 0 := by
      have hslope : Tendsto (slope v' tstar) (𝓝[<] tstar) (𝓝 (v'' tstar)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hv' tstar htstar_Icc)).mono_left (nhdsLT_le_nhdsNE tstar)
      apply le_of_tendsto hslope
      filter_upwards [Ioo_mem_nhdsLT htstar_pos] with t ht
      rw [slope_def_field, hv'star_eq0, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos
        (le_of_lt (hlt_pos t ⟨le_of_lt ht.1, ht.2⟩))
        (sub_nonpos.mpr (le_of_lt ht.2))
    -- Plug tstar into the strict differential inequality for a contradiction!
    have hode_star := hode tstar htstar_Icc
    rw [hv'star_eq0] at hode_star
    have hεstar := hε tstar htstar_Icc
    have hterm : 0 ≤ 2 * ε tstar * v tstar := by positivity
    linarith
  -- Now deduce v(t) > 0 for all t ∈ [0, T] from v'(t) > 0 and v(0) > 0
  intro t ht
  refine ⟨hv'_pos t ht, ?_⟩
  have hmono : MonotoneOn v (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun s hs => (hv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hv s (Ioo_subset_Icc_self hs)).deriv]
      exact le_of_lt (hv'_pos s (Ioo_subset_Icc_self hs))
  have := hmono (left_mem_Icc.mpr hT) ht ht.1
  linarith

/-- **Backward Differential Comparison Principle for the Causality-Cage Operator**:
If `u` is `C²` on `[a, 0]` (`a ≤ 0`) with `u(0) ≥ 0`, `u'(0) ≤ 0`, `ε ≥ 0`, and
`u'' - (1 + ε) u' - 2 ε u ≥ 0` on `[a, 0]`, then `u(N) ≥ 0` AND `u'(N) ≤ 0` for ALL `N ∈ [a, 0]`.
(Proof uses the exact `ε`-independent exponential barrier `w_δ(t) = u(-t) + δ e^{2 t}`, which
satisfies `w_δ'' + (1 + ε) w_δ' - 2 ε w_δ ≥ 6 δ e^{2 t} > 0` for all `δ > 0`!) -/
theorem ode_comparison_backward_nonneg
    {a : ℝ} (ha : a ≤ 0) {u u' u'' ε : ℝ → ℝ}
    (hu : ∀ N ∈ Icc a 0, HasDerivAt u (u' N) N)
    (hu' : ∀ N ∈ Icc a 0, HasDerivAt u' (u'' N) N)
    (hu0 : 0 ≤ u 0) (hu'0 : u' 0 ≤ 0)
    (hε : ∀ N ∈ Icc a 0, 0 ≤ ε N)
    (hode : ∀ N ∈ Icc a 0, 0 ≤ cageOp (ε N) (u N) (u' N) (u'' N)) :
    ∀ N ∈ Icc a 0, 0 ≤ u N ∧ u' N ≤ 0 := by
  have hT : 0 ≤ -a := by linarith
  -- For every δ > 0, w_δ(t) = u(-t) + δ e^{2 t} satisfies the strict forward ODE on [0, -a]
  have hdelta : ∀ δ : ℝ, 0 < δ → ∀ t ∈ Icc 0 (-a),
      0 < -u' (-t) + 2 * δ * Real.exp (2 * t) ∧ 0 < u (-t) + δ * Real.exp (2 * t) := by
    intro δ hδ
    let w : ℝ → ℝ := fun t => u (-t) + δ * Real.exp (2 * t)
    let w' : ℝ → ℝ := fun t => -u' (-t) + 2 * δ * Real.exp (2 * t)
    let w'' : ℝ → ℝ := fun t => u'' (-t) + 4 * δ * Real.exp (2 * t)
    let εt : ℝ → ℝ := fun t => ε (-t)
    have hw : ∀ t ∈ Icc 0 (-a), HasDerivAt w (w' t) t := by
      intro t ht
      have hnt : -t ∈ Icc a 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 : HasDerivAt (fun s => u (-s)) (-u' (-t)) t :=
        ((hu (-t) hnt).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => δ * Real.exp (2 * s)) (2 * δ * Real.exp (2 * t)) t := by
        have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
          ((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)
        exact (((Real.hasDerivAt_exp (2 * t)).comp t h2s).const_mul δ).congr_deriv (by ring)
      exact h1.add h2
    have hw' : ∀ t ∈ Icc 0 (-a), HasDerivAt w' (w'' t) t := by
      intro t ht
      have hnt : -t ∈ Icc a 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 : HasDerivAt (fun s => -u' (-s)) (u'' (-t)) t :=
        (((hu' (-t) hnt).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => 2 * δ * Real.exp (2 * s)) (4 * δ * Real.exp (2 * t)) t := by
        have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
          ((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)
        exact (((Real.hasDerivAt_exp (2 * t)).comp t h2s).const_mul (2 * δ)).congr_deriv (by ring)
      exact h1.add h2
    have hw0 : 0 < w 0 := by dsimp only [w]; simp; linarith
    have hw'0 : 0 < w' 0 := by dsimp only [w']; simp; linarith
    have hεt : ∀ t ∈ Icc 0 (-a), 0 ≤ εt t := fun t ht =>
      hε (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hwode : ∀ t ∈ Icc 0 (-a), 0 < w'' t + (1 + εt t) * w' t - 2 * εt t * w t := by
      intro t ht
      have hnt : -t ∈ Icc a 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have ho := hode (-t) hnt
      unfold cageOp at ho
      have hexp : 0 < Real.exp (2 * t) := Real.exp_pos _
      dsimp only [w, w', w'', εt]
      have hrew :
          (u'' (-t) + 4 * δ * Real.exp (2 * t))
            + (1 + ε (-t)) * (-u' (-t) + 2 * δ * Real.exp (2 * t))
            - 2 * ε (-t) * (u (-t) + δ * Real.exp (2 * t))
          = (u'' (-t) - (1 + ε (-t)) * u' (-t) - 2 * ε (-t) * u (-t))
            + 6 * δ * Real.exp (2 * t) := by ring
      rw [hrew]
      nlinarith
    exact forward_ode_strict_pos hT hw hw' hw0 hw'0 hεt hwode
  -- Send δ → 0⁺
  intro N hN
  have ht : -N ∈ Icc 0 (-a) := ⟨by linarith [hN.2], by linarith [hN.1]⟩
  constructor
  · by_contra hlt
    push Not at hlt
    set δ := (-u N) / (2 * Real.exp (2 * (-N)))
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    have h2 := (hdelta δ hδ (-N) ht).2
    rw [neg_neg] at h2
    have hmul : δ * Real.exp (2 * (-N)) = -u N / 2 := by
      dsimp only [δ]
      have hex : Real.exp (2 * (-N)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hex]
    linarith
  · by_contra hgt
    push Not at hgt
    set δ := (u' N) / (4 * Real.exp (2 * (-N)))
    have hδ : 0 < δ := div_pos hgt (by positivity)
    have h1 := (hdelta δ hδ (-N) ht).1
    rw [neg_neg] at h1
    have hmul : 2 * δ * Real.exp (2 * (-N)) = u' N / 2 := by
      dsimp only [δ]
      have hex : Real.exp (2 * (-N)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hex]; ring
    linarith

/-- **Strict Positivity of the Backward Homogeneous Green Function `G_0` (T4)**:
Let `G_0` solve `L[G_0] = 0` on `[a, 0]` (`a ≤ 0`) with `G_0(0) = 0`, `G_0'(0) = -1`, and `ε > 0`.
Then `G_0'(N) < 0` for all `N ∈ [a, 0]` and `G_0(N) > 0` strictly for all `N ∈ [a, 0)`. -/
theorem backward_green_function_pos
    {a : ℝ} (ha : a ≤ 0) {G0 G0' G0'' ε : ℝ → ℝ}
    (hG : ∀ N ∈ Icc a 0, HasDerivAt G0 (G0' N) N)
    (hG' : ∀ N ∈ Icc a 0, HasDerivAt G0' (G0'' N) N)
    (hG0 : G0 0 = 0) (hG0' : G0' 0 = -1)
    (hε : ∀ N ∈ Icc a 0, 0 < ε N)
    (hode : ∀ N ∈ Icc a 0, cageOp (ε N) (G0 N) (G0' N) (G0'' N) = 0) :
    (∀ N ∈ Icc a 0, G0' N < 0) ∧ (∀ N ∈ Ico a 0, 0 < G0 N) := by
  have hT : 0 ≤ -a := by linarith
  let v : ℝ → ℝ := fun t => G0 (-t)
  let v' : ℝ → ℝ := fun t => -G0' (-t)
  let v'' : ℝ → ℝ := fun t => G0'' (-t)
  have hv : ∀ t ∈ Icc 0 (-a), HasDerivAt v (v' t) t := by
    intro t ht
    have hnt : -t ∈ Icc a 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ((hG (-t) hnt).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have hv' : ∀ t ∈ Icc 0 (-a), HasDerivAt v' (v'' t) t := by
    intro t ht
    have hnt : -t ∈ Icc a 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (((hG' (-t) hnt).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
  have hv'_cont : ContinuousOn v' (Icc 0 (-a)) := fun t ht => (hv' t ht).continuousAt.continuousWithinAt
  have hv0 : v 0 = 0 := by dsimp only [v]; simp [hG0]
  have hv'0 : v' 0 = 1 := by dsimp only [v']; simp [hG0']
  -- Show v'(t) > 0 for all t ∈ [0, -a]
  have hv'_pos : ∀ t ∈ Icc 0 (-a), 0 < v' t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_mem, ht₁_le⟩ := hnot
    let S : Set ℝ := {t ∈ Icc 0 (-a) | v' t ≤ 0}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁_mem, ht₁_le⟩
    have hS_closed : IsClosed S :=
      hv'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_Icc : tstar ∈ Icc 0 (-a) := htstar_mem.1
    have htstar_le0 : v' tstar ≤ 0 := htstar_mem.2
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_Icc.1 with h0 | hpos
      · exfalso; rw [← h0, hv'0] at htstar_le0; linarith
      · exact hpos
    have hlt_pos : ∀ t ∈ Ico 0 tstar, 0 < v' t := by
      intro t ht
      by_contra hle
      push Not at hle
      have ht_S : t ∈ S := ⟨⟨ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩, hle⟩
      linarith [csInf_le hS_bdd ht_S, ht.2]
    have hv'star_ge0 : 0 ≤ v' tstar := by
      have hcont_at : Tendsto v' (𝓝[<] tstar) (𝓝 (v' tstar)) := by
        refine (hv'_cont tstar htstar_Icc).tendsto.mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsLT htstar_pos] with t ht
        exact ⟨le_of_lt ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩
      apply ge_of_tendsto hcont_at
      filter_upwards [Ioo_mem_nhdsLT htstar_pos] with t ht
      exact le_of_lt (hlt_pos t ⟨le_of_lt ht.1, ht.2⟩)
    have hv'star_eq0 : v' tstar = 0 := le_antisymm htstar_le0 hv'star_ge0
    -- Strictly increasing on [0, tstar] with v(0) = 0 gives v(tstar) > 0
    have hvstar_pos : 0 < v tstar := by
      have hstrict : StrictMonoOn v (Icc 0 tstar) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 tstar)
        · exact fun t ht => (hv t ⟨ht.1, ht.2.trans htstar_Icc.2⟩).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hv t ⟨le_of_lt ht.1, (le_of_lt ht.2).trans htstar_Icc.2⟩).deriv]
          exact hlt_pos t ⟨le_of_lt ht.1, ht.2⟩
      have := hstrict (left_mem_Icc.mpr (le_of_lt htstar_pos))
        (right_mem_Icc.mpr (le_of_lt htstar_pos)) htstar_pos
      linarith
    have hv''star_le0 : v'' tstar ≤ 0 := by
      have hslope : Tendsto (slope v' tstar) (𝓝[<] tstar) (𝓝 (v'' tstar)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hv' tstar htstar_Icc)).mono_left (nhdsLT_le_nhdsNE tstar)
      apply le_of_tendsto hslope
      filter_upwards [Ioo_mem_nhdsLT htstar_pos] with t ht
      rw [slope_def_field, hv'star_eq0, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos
        (le_of_lt (hlt_pos t ⟨le_of_lt ht.1, ht.2⟩))
        (sub_nonpos.mpr (le_of_lt ht.2))
    have hnt : -tstar ∈ Icc a 0 := ⟨by linarith [htstar_Icc.2], by linarith [htstar_Icc.1]⟩
    have ho := hode (-tstar) hnt
    unfold cageOp at ho
    have hεstar := hε (-tstar) hnt
    have hG'0 : G0' (-tstar) = 0 := by dsimp only [v'] at hv'star_eq0; linarith
    rw [hG'0] at ho
    have hGpos : 0 < G0 (-tstar) := hvstar_pos
    have hG''le : G0'' (-tstar) ≤ 0 := hv''star_le0
    nlinarith
  constructor
  · intro N hN
    have ht : -N ∈ Icc 0 (-a) := ⟨by linarith [hN.2], by linarith [hN.1]⟩
    have := hv'_pos (-N) ht
    dsimp only [v'] at this
    rw [neg_neg] at this
    linarith
  · intro N hN
    have ht_pos : 0 < -N := by linarith [hN.2]
    have ht_mem : -N ∈ Icc 0 (-a) := ⟨le_of_lt ht_pos, by linarith [hN.1]⟩
    have hstrict : StrictMonoOn v (Icc 0 (-a)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (-a))
      · exact fun t ht => (hv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hv t (Ioo_subset_Icc_self ht)).deriv]
        exact hv'_pos t (Ioo_subset_Icc_self ht)
    have := hstrict (left_mem_Icc.mpr hT) ht_mem ht_pos
    dsimp only [v] at this
    rw [neg_neg] at this
    linarith [hG0]

/-- **THEOREM 4 (Unscreened Positive-Green's-Function Upper Envelope)**:
Under unscreened boundary conditions `D(0) = D'(0) = 0` with `ε > 0` on `[a, 0]` (`a ≤ 0`),
if `D_eq` solves `L[D_eq] = r` with `D_eq(0) = D_eq'(0) = 0` and `D` satisfies the causality cage
`L[D] ≤ r` on `[a, 0]`, then
$$D(N) \le D_{\rm eq}(N) \qquad \text{for all } N \in [a, 0].$$ -/
theorem unscreened_D_upper_envelope
    {a : ℝ} (ha : a ≤ 0) {D D' D'' Deq Deq' Deq'' ε r : ℝ → ℝ}
    (hD : ∀ N ∈ Icc a 0, HasDerivAt D (D' N) N)
    (hD' : ∀ N ∈ Icc a 0, HasDerivAt D' (D'' N) N)
    (hDeq : ∀ N ∈ Icc a 0, HasDerivAt Deq (Deq' N) N)
    (hDeq' : ∀ N ∈ Icc a 0, HasDerivAt Deq' (Deq'' N) N)
    (hD0 : D 0 = 0) (hD'0 : D' 0 = 0)
    (hDeq0 : Deq 0 = 0) (hDeq'0 : Deq' 0 = 0)
    (hε : ∀ N ∈ Icc a 0, 0 < ε N)
    (hDeq_ode : ∀ N ∈ Icc a 0, cageOp (ε N) (Deq N) (Deq' N) (Deq'' N) = r N)
    (hD_cage : ∀ N ∈ Icc a 0, cageOp (ε N) (D N) (D' N) (D'' N) ≤ r N) :
    ∀ N ∈ Icc a 0, D N ≤ Deq N := by
  have hcomp := ode_comparison_backward_nonneg ha
    (u := fun N => Deq N - D N)
    (u' := fun N => Deq' N - D' N)
    (u'' := fun N => Deq'' N - D'' N)
    (ε := ε)
    (fun N hN => (hDeq N hN).sub (hD N hN))
    (fun N hN => (hDeq' N hN).sub (hD' N hN))
    (by simp [hDeq0, hD0])
    (by simp [hDeq'0, hD'0])
    (fun N hN => le_of_lt (hε N hN))
    (fun N hN => by
      have h1 := hDeq_ode N hN
      have h2 := hD_cage N hN
      unfold cageOp at h1 h2 ⊢
      linarith)
  intro N hN
  have := (hcomp N hN).1
  linarith

/-- **THEOREM 4 (General Present-Day Slope Version `D'(0) = -η_0`)**:
With `D(0) = 0`, `D'(0) = -η_0`, `L[D_eq] = r` (`D_eq(0) = D_eq'(0) = 0`), and `L[G_0] = 0`
(`G_0(0) = 0, G_0'(0) = -1`), every cage-admissible solution obeys
`D(N) ≤ D_eq(N) + η_0 G_0(N)` with `G_0(N) > 0` for all `N ∈ [a, 0)`. -/
theorem unscreened_D_upper_envelope_with_slope
    {a η0 : ℝ} (ha : a ≤ 0) {D D' D'' Deq Deq' Deq'' G0 G0' G0'' ε r : ℝ → ℝ}
    (hD : ∀ N ∈ Icc a 0, HasDerivAt D (D' N) N)
    (hD' : ∀ N ∈ Icc a 0, HasDerivAt D' (D'' N) N)
    (hDeq : ∀ N ∈ Icc a 0, HasDerivAt Deq (Deq' N) N)
    (hDeq' : ∀ N ∈ Icc a 0, HasDerivAt Deq' (Deq'' N) N)
    (hG0 : ∀ N ∈ Icc a 0, HasDerivAt G0 (G0' N) N)
    (hG0' : ∀ N ∈ Icc a 0, HasDerivAt G0' (G0'' N) N)
    (hD0 : D 0 = 0) (hD'0 : D' 0 = -η0)
    (hDeq0 : Deq 0 = 0) (hDeq'0 : Deq' 0 = 0)
    (hG0_0 : G0 0 = 0) (hG0'_0 : G0' 0 = -1)
    (hε : ∀ N ∈ Icc a 0, 0 < ε N)
    (hDeq_ode : ∀ N ∈ Icc a 0, cageOp (ε N) (Deq N) (Deq' N) (Deq'' N) = r N)
    (hG0_ode : ∀ N ∈ Icc a 0, cageOp (ε N) (G0 N) (G0' N) (G0'' N) = 0)
    (hD_cage : ∀ N ∈ Icc a 0, cageOp (ε N) (D N) (D' N) (D'' N) ≤ r N) :
    (∀ N ∈ Icc a 0, D N ≤ Deq N + η0 * G0 N) ∧ (∀ N ∈ Ico a 0, 0 < G0 N) := by
  have hcomp := ode_comparison_backward_nonneg ha
    (u := fun N => Deq N + η0 * G0 N - D N)
    (u' := fun N => Deq' N + η0 * G0' N - D' N)
    (u'' := fun N => Deq'' N + η0 * G0'' N - D'' N)
    (ε := ε)
    (fun N hN => ((hDeq N hN).add ((hG0 N hN).const_mul η0)).sub (hD N hN))
    (fun N hN => ((hDeq' N hN).add ((hG0' N hN).const_mul η0)).sub (hD' N hN))
    (by simp [hDeq0, hG0_0, hD0])
    (by simp [hDeq'0, hG0'_0, hD'0])
    (fun N hN => le_of_lt (hε N hN))
    (fun N hN => by
      have h1 := hDeq_ode N hN
      have h2 := hG0_ode N hN
      have h3 := hD_cage N hN
      unfold cageOp at h1 h2 h3 ⊢
      have h2' := congr_arg (η0 * ·) h2
      linarith)
  have hGpos := (backward_green_function_pos ha hG0 hG0' hG0_0 hG0'_0 hε hG0_ode).2
  exact ⟨fun N hN => by linarith [(hcomp N hN).1], hGpos⟩

end Theorem4UpperEnvelope

/-! ### Part V: Exact Multi-Field Observables — Quasi-Static Lensing/Growth, GW Sirens & SNe (T5–T7) -/

section Theorem5QuasiStatic

/-- Quadratic Fourier-space static action density for scalar-metric perturbations `(Ψ, Φ, δφ)`
at wavenumber `k`, derived from `(1/2) F (√(-g) R)^(2) + (1/2) F_φ δφ (√(-g) R)^(1)
- (1/2) K_X (∂ δφ)² - (1/2) M² δφ² - ρ Ψ`:
$$\mathcal{L}_2(\Psi, \Phi, \delta\phi)
  = F k^2 (\Phi^2 - 2 \Psi \Phi) + F_\phi k^2 \delta\phi (\Psi - 2 \Phi)
    - \tfrac{1}{2}(K_X k^2 + M^2)\delta\phi^2 - \rho \Psi.$$ -/
def qsFourierLagrangian (F Fphi KX M2 k ρ Ψ Φ δφ : ℝ) : ℝ :=
  F * k ^ 2 * (Φ ^ 2 - 2 * Ψ * Φ)
    + Fphi * k ^ 2 * δφ * (Ψ - 2 * Φ)
    - (1 / 2 : ℝ) * (KX * k ^ 2 + M2) * δφ ^ 2
    - ρ * Ψ

/-- **Action Derivation of the Quasi-Static `3 × 3` Linear System (via `HasDerivAt`)**:
Stationarity of `qsFourierLagrangian` with respect to `Ψ`, `Φ`, and `δφ` yields the exact
three-equation linear system of Section 3 / `verify_cosmic_cage.py` checks Q1–Q4:
1. `-2 F k² Φ + F_φ k² δφ - ρ = 0`,
2. `2 k² (-F Ψ + F Φ - F_φ δφ) = 0`,
3. `F_φ k² (Ψ - 2 Φ) - (K_X k² + M²) δφ = 0`. -/
theorem qs_euler_lagrange_from_action (F Fphi KX M2 k ρ Ψ Φ δφ : ℝ) :
    HasDerivAt (fun A => qsFourierLagrangian F Fphi KX M2 k ρ A Φ δφ)
      (-2 * F * k ^ 2 * Φ + Fphi * k ^ 2 * δφ - ρ) Ψ ∧
    HasDerivAt (fun B => qsFourierLagrangian F Fphi KX M2 k ρ Ψ B δφ)
      (2 * k ^ 2 * (-F * Ψ + F * Φ - Fphi * δφ)) Φ ∧
    HasDerivAt (fun C => qsFourierLagrangian F Fphi KX M2 k ρ Ψ Φ C)
      (Fphi * k ^ 2 * (Ψ - 2 * Φ) - (KX * k ^ 2 + M2) * δφ) δφ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold qsFourierLagrangian
    have hA := hasDerivAt_id Ψ
    have h1 := ((hasDerivAt_const Ψ (Φ ^ 2)).sub ((hA.const_mul 2).mul_const Φ)).const_mul (F * k ^ 2)
    have h2 := (hA.sub (hasDerivAt_const Ψ (2 * Φ))).const_mul (Fphi * k ^ 2 * δφ)
    have h3 := ((h1.add h2).sub (hasDerivAt_const Ψ ((1 / 2 : ℝ) * (KX * k ^ 2 + M2) * δφ ^ 2))).sub (hA.const_mul ρ)
    exact h3.congr_deriv (by ring)
  · unfold qsFourierLagrangian
    have hB := hasDerivAt_id Φ
    have hB2 : HasDerivAt (fun B : ℝ => B ^ 2) (2 * Φ) Φ :=
      (hB.pow 2).congr_deriv (by norm_num)
    have h1 := (hB2.sub (hB.const_mul (2 * Ψ))).const_mul (F * k ^ 2)
    have h2 := ((hasDerivAt_const Φ Ψ).sub (hB.const_mul 2)).const_mul (Fphi * k ^ 2 * δφ)
    have h3 := ((h1.add h2).sub (hasDerivAt_const Φ ((1 / 2 : ℝ) * (KX * k ^ 2 + M2) * δφ ^ 2))).sub (hasDerivAt_const Φ (ρ * Ψ))
    exact h3.congr_deriv (by ring)
  · unfold qsFourierLagrangian
    have hC := hasDerivAt_id δφ
    have hC2 : HasDerivAt (fun C : ℝ => C ^ 2) (2 * δφ) δφ :=
      (hC.pow 2).congr_deriv (by norm_num)
    have h1 := hasDerivAt_const δφ (F * k ^ 2 * (Φ ^ 2 - 2 * Ψ * Φ))
    have h2 := (hC.const_mul (Fphi * k ^ 2)).mul_const (Ψ - 2 * Φ)
    have h3 := hC2.const_mul ((1 / 2 : ℝ) * (KX * k ^ 2 + M2))
    have h4 := ((h1.add h2).sub h3).sub (hasDerivAt_const δφ (ρ * Ψ))
    exact h4.congr_deriv (by ring)

/-- **THEOREM 5(a) (Exact Lensing Identification `Σ = F_* / F`)**:
From the first two quasi-static equations (`∂L₂/∂Ψ = 0` and `∂L₂/∂Φ = 0`), the lensing
parameter `Σ := (Ψ + Φ) / (2 Ψ_GR)` (with `Ψ_GR = -ρ / (2 F_* k²)`) equals `F_* / F`
**identically for ALL `k ≠ 0`, `K_X`, and scalar mass `M²`** (without even using the scalar
equation!). -/
theorem qs_lensing_exact_inv_F
    {F Fstar Fphi k ρ Ψ Φ δφ : ℝ}
    (hF : F ≠ 0) (hFstar : Fstar ≠ 0) (hk : k ≠ 0) (hρ : ρ ≠ 0)
    (heq1 : -2 * F * k ^ 2 * Φ + Fphi * k ^ 2 * δφ - ρ = 0)
    (heq2 : 2 * k ^ 2 * (-F * Ψ + F * Φ - Fphi * δφ) = 0) :
    let ΨGR := -ρ / (2 * Fstar * k ^ 2)
    (Ψ + Φ) / (2 * ΨGR) = Fstar / F := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have h2k2 : 2 * k ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hk2
  have hslip : Fphi * δφ = F * (Φ - Ψ) := by
    have h := (mul_eq_zero.mp heq2).resolve_left h2k2
    linarith
  have hsum : F * k ^ 2 * (Ψ + Φ) = -ρ := by
    have h1 : Fphi * k ^ 2 * δφ = k ^ 2 * (Fphi * δφ) := by ring
    rw [h1, hslip] at heq1
    linarith
  dsimp only
  field_simp [hF, hFstar, hk2, hρ]
  linarith

/-- **THEOREM 5(b) (Exact Quasi-Static Growth `μ` and Slip `Φ/Ψ`)**:
Solving the full `3 × 3` quasi-static linear system yields exact closed forms for `μ = Ψ / Ψ_GR`
and the gravitational slip `γ = Φ / Ψ`. -/
theorem qs_growth_and_slip_exact
    {F Fstar Fphi KX M2 k ρ Ψ Φ δφ : ℝ}
    (hF : F ≠ 0) (hFstar : Fstar ≠ 0) (hk : k ≠ 0) (hρ : ρ ≠ 0)
    (hden : (2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2 ≠ 0)
    (heq1 : -2 * F * k ^ 2 * Φ + Fphi * k ^ 2 * δφ - ρ = 0)
    (heq2 : 2 * k ^ 2 * (-F * Ψ + F * Φ - Fphi * δφ) = 0)
    (heq3 : Fphi * k ^ 2 * (Ψ - 2 * Φ) - (KX * k ^ 2 + M2) * δφ = 0) :
    let ΨGR := -ρ / (2 * Fstar * k ^ 2)
    let denom := (2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2
    Ψ / ΨGR = (Fstar / F) * (1 + Fphi ^ 2 * k ^ 2 / denom) ∧
    (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2 ≠ 0 →
      Φ / Ψ = (F * KX * k ^ 2 + F * M2 + Fphi ^ 2 * k ^ 2) /
              (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2)) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have h2k2 : 2 * k ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hk2
  have hslip : Fphi * δφ = F * (Φ - Ψ) := by
    have h := (mul_eq_zero.mp heq2).resolve_left h2k2
    linarith
  have hsum : F * k ^ 2 * (Ψ + Φ) = -ρ := by
    have h1 : Fphi * k ^ 2 * δφ = k ^ 2 * (Fphi * δφ) := by ring
    rw [h1, hslip] at heq1
    linarith
  have h3' : Fphi ^ 2 * k ^ 2 * (Ψ - 2 * Φ) - (KX * k ^ 2 + M2) * (F * (Φ - Ψ)) = 0 := by
    have := congr_arg (Fphi * ·) heq3
    simp only [mul_zero] at this
    calc Fphi ^ 2 * k ^ 2 * (Ψ - 2 * Φ) - (KX * k ^ 2 + M2) * (F * (Φ - Ψ))
        = Fphi ^ 2 * k ^ 2 * (Ψ - 2 * Φ) - (KX * k ^ 2 + M2) * (Fphi * δφ) := by rw [hslip]
      _ = Fphi * (Fphi * k ^ 2 * (Ψ - 2 * Φ) - (KX * k ^ 2 + M2) * δφ) := by ring
      _ = 0 := this
  have hrel : (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2) * Φ
      = (F * KX * k ^ 2 + F * M2 + Fphi ^ 2 * k ^ 2) * Ψ := by linarith
  have hΨ_eq : F * k ^ 2 * ((2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2) * Ψ
      = -ρ * (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2) := by
    have h1 : (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2) * (F * k ^ 2 * (Ψ + Φ))
        = (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2) * (-ρ) := by rw [hsum]
    have h2 : (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2) * (Ψ + Φ)
        = ((2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2) * Ψ := by
      linear_combination hrel
    linear_combination h1 - F * k ^ 2 * h2
  constructor
  · have hΨGR_ne : -ρ / (2 * Fstar * k ^ 2) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hρ) (mul_ne_zero (mul_ne_zero (by norm_num) hFstar) hk2)
    rw [div_eq_iff hΨGR_ne]
    set denom := (2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2
    have h1add : 1 + Fphi ^ 2 * k ^ 2 / denom = (denom + Fphi ^ 2 * k ^ 2) / denom :=
      one_add_div hden
    rw [h1add]
    have hden_tot : F * denom * (2 * Fstar * k ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hF hden) (mul_ne_zero (mul_ne_zero (by norm_num) hFstar) hk2)
    have hrew : (Fstar / F) * ((denom + Fphi ^ 2 * k ^ 2) / denom) * (-ρ / (2 * Fstar * k ^ 2))
        = (Fstar * (denom + Fphi ^ 2 * k ^ 2) * (-ρ)) / (F * denom * (2 * Fstar * k ^ 2)) := by
      rw [div_mul_div_comm, div_mul_div_comm]
    rw [hrew, eq_div_iff hden_tot]
    linear_combination 2 * Fstar * hΨ_eq
  · intro hnum_ne
    have hΨ_ne : Ψ ≠ 0 := by
      intro hΨ0
      rw [hΨ0, mul_zero] at hΨ_eq
      have : -ρ * (F * KX * k ^ 2 + F * M2 + 2 * Fphi ^ 2 * k ^ 2) = 0 := hΨ_eq.symm
      rcases mul_eq_zero.mp this with hρ0 | h0
      · exact hρ (by linarith)
      · exact hnum_ne h0
    rw [div_eq_div_iff hΨ_ne hnum_ne]
    linear_combination hrel

/-- **THEOREM 5(c) (Growth Enhancement & `(1, 4/3)` Bracket + Cosmological Inversion)**:
Whenever `F > 0, F_* > 0, M² ≥ 0, k ≠ 0`, and scalar no-ghost `2 F K_X + 3 F_φ² > 0`:
1. `Σ ≤ μ` unconditionally (allowing `K_X < 0` with kinetic-mixing stability!).
2. Under `K_X ≥ 0`, `μ ≤ (4/3) Σ` unconditionally (exact `Σ ≤ μ ≤ (4/3) Σ` wedge!).
3. In massless cosmological variables (`M² = 0`, `κ = 2 X K_X / (3 F H²)`, `α_M = F'/F`):
   $$\frac{\mu}{\Sigma} = 1 + \frac{\alpha_M^2}{3 (2 \kappa + \alpha_M^2)} \in \big[1, \tfrac{4}{3}\big],
     \qquad \kappa = \frac{\alpha_M^2 (4 \Sigma - 3 \mu)}{6 (\mu - \Sigma)}.$$ -/
theorem qs_growth_bounds
    {F Fstar Fphi KX M2 k : ℝ}
    (hF : 0 < F) (hFstar : 0 < Fstar) (hM2 : 0 ≤ M2) (hk : k ≠ 0)
    (hng : 0 < 2 * F * KX + 3 * Fphi ^ 2) :
    let Sig := Fstar / F
    let denom := (2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2
    let μ := Sig * (1 + Fphi ^ 2 * k ^ 2 / denom)
    Sig ≤ μ ∧
    (0 ≤ KX → μ ≤ (4 / 3 : ℝ) * Sig) ∧
    (∀ αM κ : ℝ, 0 < 2 * κ + αM ^ 2 → 0 ≤ κ →
      let μ_cosmo := Sig * (1 + αM ^ 2 / (3 * (2 * κ + αM ^ 2)))
      Sig ≤ μ_cosmo ∧ μ_cosmo ≤ (4 / 3 : ℝ) * Sig ∧
      (αM ≠ 0 → αM ^ 2 * (4 * Sig - 3 * μ_cosmo) / (6 * (μ_cosmo - Sig)) = κ)) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hSig_pos : 0 < Fstar / F := div_pos hFstar hF
  have hden_pos : 0 < (2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have hfrac : 0 ≤ Fphi ^ 2 * k ^ 2 / ((2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2) :=
      div_nonneg (by positivity) (le_of_lt hden_pos)
    nlinarith
  · intro hKX
    have hfrac : Fphi ^ 2 * k ^ 2 / ((2 * F * KX + 3 * Fphi ^ 2) * k ^ 2 + 2 * F * M2) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 0 ≤ 2 * F * KX * k ^ 2 := by positivity
      have h2 : 0 ≤ 2 * F * M2 := by positivity
      linarith
    nlinarith
  · intro αM κ h2k hκ
    have h3den : 0 < 3 * (2 * κ + αM ^ 2) := by linarith
    have hfrac0 : 0 ≤ αM ^ 2 / (3 * (2 * κ + αM ^ 2)) := div_nonneg (sq_nonneg _) (le_of_lt h3den)
    have hfrac1 : αM ^ 2 / (3 * (2 * κ + αM ^ 2)) ≤ 1 / 3 := by
      rw [div_le_iff₀ h3den]; nlinarith
    refine ⟨by nlinarith, by nlinarith, fun hαM => ?_⟩
    have hαM2 : αM ^ 2 ≠ 0 := pow_ne_zero 2 hαM
    have hSig_ne : Fstar / F ≠ 0 := ne_of_gt hSig_pos
    have hdiff_ne : Fstar / F * (1 + αM ^ 2 / (3 * (2 * κ + αM ^ 2))) - Fstar / F ≠ 0 := by
      have hrew : Fstar / F * (1 + αM ^ 2 / (3 * (2 * κ + αM ^ 2))) - Fstar / F
          = (Fstar / F) * (αM ^ 2 / (3 * (2 * κ + αM ^ 2))) := by ring
      rw [hrew]
      exact mul_ne_zero hSig_ne (div_ne_zero hαM2 (ne_of_gt h3den))
    have h3den_ne : 3 * (2 * κ + αM ^ 2) ≠ 0 := ne_of_gt h3den
    field_simp [hdiff_ne, h3den_ne]
    ring

/-- **THEOREM 5(d) (Exact Brans–Dicke and `f(R)` Limits)** (check Q5 in `verify_cosmic_cage.py`):
Setting `F = φ`, `F_φ = 1`, `K_X = ω / φ`, `M² = 0` (`φ > 0, 2 ω + 3 > 0, k ≠ 0`) recovers:
- Brans–Dicke: `μ / F_* = (2 ω + 4) / ((2 ω + 3) φ)` and `γ = (ω + 1) / (ω + 2)`;
- `f(R)` gravity (`ω = 0`): `μ F / F_* = 4/3` and `γ = 1/2`. -/
theorem qs_brans_dicke_and_fR_limits
    {φ ω k Fstar : ℝ} (hφ : 0 < φ) (hω : 0 < 2 * ω + 3) (hk : k ≠ 0) :
    let F := φ
    let Fphi : ℝ := 1
    let KX := ω / φ
    let denom := (2 * F * KX + 3 * Fphi ^ 2) * k ^ 2
    let μ := (Fstar / F) * (1 + Fphi ^ 2 * k ^ 2 / denom)
    let γ := (F * KX * k ^ 2 + Fphi ^ 2 * k ^ 2) / (F * KX * k ^ 2 + 2 * Fphi ^ 2 * k ^ 2)
    μ = Fstar * ((2 * ω + 4) / ((2 * ω + 3) * φ)) ∧
    γ = (ω + 1) / (ω + 2) ∧
    (ω = 0 → μ * F = (4 / 3 : ℝ) * Fstar ∧ γ = 1 / 2) := by
  have hφne : φ ≠ 0 := ne_of_gt hφ
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have h2ω3 : 2 * ω + 3 ≠ 0 := ne_of_gt hω
  have hω2 : ω + 2 ≠ 0 := by linarith
  have hμ : (Fstar / φ) * (1 + 1 ^ 2 * k ^ 2 / ((2 * φ * (ω / φ) + 3 * 1 ^ 2) * k ^ 2))
      = Fstar * ((2 * ω + 4) / ((2 * ω + 3) * φ)) := by
    have hden_eq : (2 * φ * (ω / φ) + 3 * (1 : ℝ) ^ 2) * k ^ 2 = (2 * ω + 3) * k ^ 2 := by
      field_simp [hφne]
    rw [hden_eq]
    field_simp [hφne, h2ω3, hk2]; ring
  have hγ : (φ * (ω / φ) * k ^ 2 + 1 ^ 2 * k ^ 2) / (φ * (ω / φ) * k ^ 2 + 2 * 1 ^ 2 * k ^ 2)
      = (ω + 1) / (ω + 2) := by
    have hn : φ * (ω / φ) * k ^ 2 + (1 : ℝ) ^ 2 * k ^ 2 = (ω + 1) * k ^ 2 := by
      field_simp [hφne]
    have hd : φ * (ω / φ) * k ^ 2 + 2 * (1 : ℝ) ^ 2 * k ^ 2 = (ω + 2) * k ^ 2 := by
      field_simp [hφne]
    rw [hn, hd]
    field_simp [hω2, hk2]
  refine ⟨hμ, hγ, ?_⟩
  intro hω0
  rw [hμ, hγ, hω0]
  constructor
  · field_simp [hφne]; ring
  · norm_num

end Theorem5QuasiStatic

section Theorem6GravitationalWaves

/-- **THEOREM 6(a) (Canonical Tensor Mode Rescaling via `HasDerivAt`)**:
In conformal time `η`, setting `A(η) = a(η) √(F(η))` and `χ(η) = A(η) h(η)` (`h = χ / A`)
transforms the modified-gravity tensor propagation equation
$$h'' + \Big(2\frac{a'}{a} + \frac{F'}{F}\Big) h' + k^2 h = 0$$
identically into the canonical frictionless wave equation
$$\chi'' + \Big(k^2 - \frac{A''}{A}\Big)\chi = 0,$$
proving sub-horizon amplitude scaling `h ∝ 1 / (a √F)`. -/
theorem gw_tensor_canonical_rescaling
    {a a' F F' χ χ' : ℝ → ℝ} {η a'' F'' χ'' k : ℝ}
    (ha_pos : 0 < a η) (hF_pos : 0 < F η)
    (ha : HasDerivAt a (a' η) η) (ha' : HasDerivAt a' a'' η)
    (hF : HasDerivAt F (F' η) η) (hF' : HasDerivAt F' F'' η)
    (hχ : HasDerivAt χ (χ' η) η) (hχ' : HasDerivAt χ' χ'' η) :
    let A : ℝ → ℝ := fun s => a s * Real.sqrt (F s)
    let A' : ℝ → ℝ := fun s => a' s * Real.sqrt (F s) + a s * (F' s / (2 * Real.sqrt (F s)))
    let A'' : ℝ :=
      a'' * Real.sqrt (F η) + a' η * (F' η / (2 * Real.sqrt (F η)))
      + a' η * (F' η / (2 * Real.sqrt (F η)))
      + a η * ((F'' * (2 * Real.sqrt (F η)) - F' η * (F' η / Real.sqrt (F η)))
        / (2 * Real.sqrt (F η)) ^ 2)
    let h' : ℝ := (χ' η * A η - χ η * A' η) / (A η) ^ 2
    let h'' : ℝ :=
      ((χ'' * A η - χ η * A'') * (A η) ^ 2
        - (χ' η * A η - χ η * A' η) * (2 * A η * A' η)) / (A η) ^ 4
    HasDerivAt A (A' η) η ∧
    HasDerivAt A' A'' η ∧
    HasDerivAt (fun s => χ s / A s) h' η ∧
    HasDerivAt (fun s => (χ' s * A s - χ s * A' s) / (A s) ^ 2) h'' η ∧
    A η * (h'' + (2 * a' η / a η + F' η / F η) * h' + k ^ 2 * (χ η / A η))
      = χ'' + (k ^ 2 - A'' / A η) * χ η := by
  have ha_ne : a η ≠ 0 := ne_of_gt ha_pos
  have hF_ne : F η ≠ 0 := ne_of_gt hF_pos
  have hsqF_pos : 0 < Real.sqrt (F η) := Real.sqrt_pos.mpr hF_pos
  have hsqF_ne : Real.sqrt (F η) ≠ 0 := ne_of_gt hsqF_pos
  have hsqF2 : (Real.sqrt (F η)) ^ 2 = F η := Real.sq_sqrt (le_of_lt hF_pos)
  have hA_ne : a η * Real.sqrt (F η) ≠ 0 := mul_ne_zero ha_ne hsqF_ne
  have hsqrtF : HasDerivAt (fun s => Real.sqrt (F s)) (F' η / (2 * Real.sqrt (F η))) η :=
    ((Real.hasDerivAt_sqrt hF_ne).comp η hF).congr_deriv (by ring)
  have hA : HasDerivAt (fun s => a s * Real.sqrt (F s))
      (a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η)))) η :=
    ha.mul hsqrtF
  have hA' : HasDerivAt (fun s => a' s * Real.sqrt (F s) + a s * (F' s / (2 * Real.sqrt (F s))))
      (a'' * Real.sqrt (F η) + a' η * (F' η / (2 * Real.sqrt (F η)))
        + a' η * (F' η / (2 * Real.sqrt (F η)))
        + a η * ((F'' * (2 * Real.sqrt (F η)) - F' η * (F' η / Real.sqrt (F η)))
          / (2 * Real.sqrt (F η)) ^ 2)) η := by
    have h1 := ha'.mul hsqrtF
    have h2den : HasDerivAt (fun s => 2 * Real.sqrt (F s)) (F' η / Real.sqrt (F η)) η :=
      (hsqrtF.const_mul 2).congr_deriv (by field_simp [hsqF_ne])
    have h2frac := hF'.div h2den (mul_ne_zero (by norm_num) hsqF_ne)
    have h2 := ha.mul h2frac
    exact (h1.add h2).congr_deriv (by simp only [Pi.div_apply]; ring)
  have hh' : HasDerivAt (fun s => χ s / (a s * Real.sqrt (F s)))
      ((χ' η * (a η * Real.sqrt (F η)) - χ η * (a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η)))))
        / (a η * Real.sqrt (F η)) ^ 2) η :=
    hχ.div hA hA_ne
  have hh'' : HasDerivAt
      (fun s => (χ' s * (a s * Real.sqrt (F s)) - χ s * (a' s * Real.sqrt (F s) + a s * (F' s / (2 * Real.sqrt (F s)))))
        / (a s * Real.sqrt (F s)) ^ 2)
      (((χ'' * (a η * Real.sqrt (F η)) - χ η * (a'' * Real.sqrt (F η) + a' η * (F' η / (2 * Real.sqrt (F η)))
          + a' η * (F' η / (2 * Real.sqrt (F η)))
          + a η * ((F'' * (2 * Real.sqrt (F η)) - F' η * (F' η / Real.sqrt (F η)))
            / (2 * Real.sqrt (F η)) ^ 2))) * (a η * Real.sqrt (F η)) ^ 2
        - (χ' η * (a η * Real.sqrt (F η)) - χ η * (a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η)))))
          * (2 * (a η * Real.sqrt (F η)) * (a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η))))))
        / (a η * Real.sqrt (F η)) ^ 4) η := by
    have hnum : HasDerivAt
        (fun s => χ' s * (a s * Real.sqrt (F s))
          - χ s * (a' s * Real.sqrt (F s) + a s * (F' s / (2 * Real.sqrt (F s)))))
        (χ'' * (a η * Real.sqrt (F η)) - χ η * (a'' * Real.sqrt (F η) + a' η * (F' η / (2 * Real.sqrt (F η)))
          + a' η * (F' η / (2 * Real.sqrt (F η)))
          + a η * ((F'' * (2 * Real.sqrt (F η)) - F' η * (F' η / Real.sqrt (F η)))
            / (2 * Real.sqrt (F η)) ^ 2))) η :=
      ((hχ'.mul hA).sub (hχ.mul hA')).congr_deriv (by ring)
    have hden2 : HasDerivAt (fun s => (a s * Real.sqrt (F s)) ^ 2)
        (2 * (a η * Real.sqrt (F η)) * (a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η))))) η :=
      (hA.pow 2).congr_deriv (by norm_num)
    exact (hnum.div hden2 (pow_ne_zero 2 hA_ne)).congr_deriv (by ring)
  refine ⟨hA, hA', hh', hh'', ?_⟩
  -- Key identity: A'/A = a'/a + F'/(2 F), so 2 A'/A = 2 a'/a + F'/F
  have hfric : 2 * a' η / a η + F' η / F η
      = 2 * (a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η))))
        / (a η * Real.sqrt (F η)) := by
    have hF_eq : F' η / F η = F' η / (Real.sqrt (F η)) ^ 2 := by rw [hsqF2]
    rw [hF_eq]
    field_simp [ha_ne, hsqF_ne]
  dsimp only
  rw [hfric]
  generalize hAv_eq : a η * Real.sqrt (F η) = Av at hA_ne ⊢
  generalize a' η * Real.sqrt (F η) + a η * (F' η / (2 * Real.sqrt (F η))) = A'v
  generalize a'' * Real.sqrt (F η) + a' η * (F' η / (2 * Real.sqrt (F η)))
    + a' η * (F' η / (2 * Real.sqrt (F η)))
    + a η * ((F'' * (2 * Real.sqrt (F η)) - F' η * (F' η / Real.sqrt (F η)))
      / (2 * Real.sqrt (F η)) ^ 2) = A''v
  field_simp [hA_ne]; ring

/-- **THEOREM 6(b) (Standard-Siren GW/EM Luminosity Distance Ratio & Screening Caveat)**:
For any `C¹` strictly positive `F(z)` on `[0, z]` (`z ≥ 0`) with Planck-mass running
`α_M(z') = -(1 + z') F'(z') / F(z')`:
1. Exact integral formula (via FTC on `Real.log ∘ F`):
   $$\exp\left(\frac{1}{2}\int_0^z \frac{\alpha_M(z')}{1 + z'}\,dz'\right)
     = \sqrt{\frac{F(0)}{F(z)}}.$$
2. For general observer/source values `F_obs, F_src > 0`:
   - `d_L^GW / d_L^EM = √(F_obs / F_src)`;
   - **Screened endpoints** (`F_obs = F_src`): `d_L^GW / d_L^EM = 1` identically regardless of
     cosmological `F(z)`;
   - **Unscreened endpoints** (`F_obs = F_*`, `D = F_src / F_* - 1`):
     `d_L^GW / d_L^EM = 1 / √(1 + D) = √(Σ)` (matching the Sturm–Liouville variable `U`!). -/
theorem gw_siren_distance_ratio
    {z : ℝ} (hz : 0 ≤ z) {F F' : ℝ → ℝ}
    (hF_pos : ∀ s ∈ Icc 0 z, 0 < F s)
    (hF : ∀ s ∈ Icc 0 z, HasDerivAt F (F' s) s)
    (hF'_cont : ContinuousOn F' (Icc 0 z)) :
    Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..z, (-(1 + s) * (F' s / F s)) / (1 + s))
      = Real.sqrt (F 0 / F z) ∧
    (∀ Fobs : ℝ, 0 < Fobs → Real.sqrt (Fobs / Fobs) = 1) ∧
    (∀ Fstar Fsrc : ℝ, 0 < Fstar → 0 < Fsrc →
      let D := Fsrc / Fstar - 1
      let Sig := Fstar / Fsrc
      Real.sqrt (Fstar / Fsrc) = 1 / Real.sqrt (1 + D) ∧
      Real.sqrt (Fstar / Fsrc) = Real.sqrt Sig) := by
  have huIcc : uIcc 0 z = Icc 0 z := uIcc_of_le hz
  have hF_cont : ContinuousOn F (Icc 0 z) := fun s hs => (hF s hs).continuousAt.continuousWithinAt
  have hF0_pos : 0 < F 0 := hF_pos 0 (left_mem_Icc.mpr hz)
  have hFz_pos : 0 < F z := hF_pos z (right_mem_Icc.mpr hz)
  -- Simplify integrand: (-(1 + s) * (F' s / F s)) / (1 + s) = -(F' s / F s) on [0, z]
  have hint_eq : ∫ s in (0 : ℝ)..z, (-(1 + s) * (F' s / F s)) / (1 + s)
      = ∫ s in (0 : ℝ)..z, -(F' s / F s) := by
    apply integral_congr
    intro s hs
    have hs' : s ∈ Icc 0 z := huIcc ▸ hs
    have h1s : 1 + s ≠ 0 := by linarith [hs'.1]
    field_simp [h1s]
  -- Apply Fundamental Theorem of Calculus to g(s) = -log(F(s))
  have hftc : ∫ s in (0 : ℝ)..z, -(F' s / F s) = -Real.log (F z) - (-Real.log (F 0)) := by
    apply integral_eq_sub_of_hasDerivAt
    · intro s hs
      have hs' : s ∈ Icc 0 z := huIcc ▸ hs
      have hne : F s ≠ 0 := ne_of_gt (hF_pos s hs')
      exact ((hF s hs').log hne).neg
    · exact (hF'_cont.div hF_cont (fun s hs => ne_of_gt (hF_pos s hs))).neg.intervalIntegrable_of_Icc hz
  have h1 : Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..z, (-(1 + s) * (F' s / F s)) / (1 + s))
      = Real.sqrt (F 0 / F z) := by
    rw [hint_eq, hftc]
    have hlog_div : -Real.log (F z) - -Real.log (F 0) = Real.log (F 0 / F z) := by
      rw [Real.log_div (ne_of_gt hF0_pos) (ne_of_gt hFz_pos)]; ring
    rw [hlog_div, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hF0_pos hFz_pos)]
    congr 1; ring
  refine ⟨h1, ?_, ?_⟩
  · intro Fobs hpos
    rw [div_self (ne_of_gt hpos), Real.sqrt_one]
  · intro Fstar Fsrc hFs hFsrc
    refine ⟨?_, rfl⟩
    have hD1 : 1 + (Fsrc / Fstar - 1) = Fsrc / Fstar := by ring
    rw [hD1, Real.sqrt_div (le_of_lt hFs), Real.sqrt_div (le_of_lt hFsrc)]
    have hFs_ne : Real.sqrt Fstar ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hFs)
    have hFsrc_ne : Real.sqrt Fsrc ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hFsrc)
    field_simp [hFs_ne, hFsrc_ne]

end Theorem6GravitationalWaves

section Theorem7Supernovae

/-- **THEOREM 7 (Type Ia Supernova Luminosity Shift & Chandrasekhar vs. Wright–Li Sign Flip)**:
For luminosity scaling `L ∝ G_SN^{n_L}` with `G_SN ∝ 1 / F` (`F, F_0 > 0`):
1. Exact magnitude shift:
   $$\Delta\mu_{\rm SN}(n_L)
     := -\frac{5}{2} \log_{10}\!\left(\left(\frac{F}{F_0}\right)^{-n_L}\right)
     = \frac{5 n_L}{2} \log_{10}\!\left(\frac{F}{F_0}\right).$$
2. Strict sign reversal between naive Chandrasekhar (`n_L = -3/2`) and Wright–Li
   (`n_L = +146/100`): for EVERY nontrivial Planck-mass drift `F ≠ F_0`,
   $$\Delta\mu_{\rm SN}(-3/2) \cdot \Delta\mu_{\rm SN}(+146/100) < 0$$
   (and for `F > F_0`: `Δμ_SN(-3/2) < 0 < Δμ_SN(+146/100)`; for `F < F_0`: the exact reverse). -/
theorem sn_chandrasekhar_shift_sign_flip
    {F F0 : ℝ} (hF : 0 < F) (hF0 : 0 < F0) :
    let Δμ (nL : ℝ) : ℝ := -(5 / 2 : ℝ) * Real.logb 10 ((F / F0) ^ (-nL))
    (∀ nL : ℝ, Δμ nL = (5 * nL / 2) * Real.logb 10 (F / F0)) ∧
    (F ≠ F0 → Δμ (-(3 / 2 : ℝ)) * Δμ (146 / 100 : ℝ) < 0) ∧
    (F0 < F → Δμ (-(3 / 2 : ℝ)) < 0 ∧ 0 < Δμ (146 / 100 : ℝ)) ∧
    (F < F0 → 0 < Δμ (-(3 / 2 : ℝ)) ∧ Δμ (146 / 100 : ℝ) < 0) := by
  have hrat_pos : 0 < F / F0 := div_pos hF hF0
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hformula : ∀ nL : ℝ,
      -(5 / 2 : ℝ) * Real.logb 10 ((F / F0) ^ (-nL)) = (5 * nL / 2) * Real.logb 10 (F / F0) := by
    intro nL
    unfold Real.logb
    rw [Real.log_rpow hrat_pos]
    ring
  refine ⟨hformula, ?_, ?_, ?_⟩
  · intro hne
    dsimp only
    rw [hformula (-(3 / 2 : ℝ)), hformula (146 / 100 : ℝ)]
    have hlog_ne : Real.logb 10 (F / F0) ≠ 0 := by
      unfold Real.logb
      have hrat_ne1 : F / F0 ≠ 1 := by
        intro h1; exact hne ((div_eq_one_iff_eq (ne_of_gt hF0)).mp h1)
      have hln_ne : Real.log (F / F0) ≠ 0 := by
        intro h0
        have := (Real.log_eq_zero.mp h0).resolve_left (ne_of_gt hrat_pos)
        exact hrat_ne1 (this.resolve_right (by linarith))
      exact div_ne_zero hln_ne (ne_of_gt hlog10_pos)
    have hsq : 0 < (Real.logb 10 (F / F0)) ^ 2 := sq_pos_of_ne_zero hlog_ne
    have hprod : (5 * -(3 / 2 : ℝ) / 2) * Real.logb 10 (F / F0) *
        ((5 * (146 / 100 : ℝ) / 2) * Real.logb 10 (F / F0))
        = -(219 / 16 : ℝ) * (Real.logb 10 (F / F0)) ^ 2 := by ring
    rw [hprod]
    nlinarith
  · intro hgt
    dsimp only
    rw [hformula (-(3 / 2 : ℝ)), hformula (146 / 100 : ℝ)]
    have hlog_pos : 0 < Real.logb 10 (F / F0) := by
      unfold Real.logb
      exact div_pos (Real.log_pos ((one_lt_div hF0).mpr hgt)) hlog10_pos
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hlt
    dsimp only
    rw [hformula (-(3 / 2 : ℝ)), hformula (146 / 100 : ℝ)]
    have hlog_neg : Real.logb 10 (F / F0) < 0 := by
      unfold Real.logb
      exact div_neg_of_neg_of_pos (Real.log_neg hrat_pos ((div_lt_one hF0).mpr hlt)) hlog10_pos
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Exact `z → 0` Supernova Candle-Mimic `Ġ/G` Identity (via `HasDerivAt`)**:
Suppose the true expansion background is flat `ΛCDM` (`D_M(0) = 0`, `D_M'(0) = 1 / H_0`,
`D_M''(0) = -(3/2) Ω_m / H_0`) and Type Ia supernovae have unscreened gravitational-constant
scaling `L ∝ G^{n_L}`, so the inferred comoving distance is `D_M^app(z) = D_M(z) g(z)` with
`g(0) = 1` and `g'(0) = (n_L / (2 H_0)) (Ġ/G)_0`.
Then deriving `H_app(z) = 1 / (D_M^app)'(z)` via `HasDerivAt` at `z = 0` yields:
1. `H_app(0) = H_0`,
2. `ε_app(0) = H_app'(0) / H_app(0) = (3/2) Ω_m - (n_L / H_0) (Ġ/G)_0`,
3. `(1 - Ω_m) (1 + w_app(0)) = -(2 n_L / (3 H_0)) (Ġ/G)_0`.
4. **Naive Chandrasekhar (`n_L = -3/2`)**: mimicking an apparent present-day `w_app(0)` on true
   flat `ΛCDM` rigidly forces
   $$\left(\frac{\dot G}{G}\right)_0 = H_0 (1 - \Omega_m)(1 + w_{\rm app}(0)).$$ -/
theorem sn_candle_mimic_Gdot_zero
    {DM DM' g g' : ℝ → ℝ} {H0 Ωm nL Gdot_over_G w0_app : ℝ}
    (hH0 : 0 < H0)
    (hDM : HasDerivAt DM (DM' 0) 0)
    (hDM' : HasDerivAt DM' (-(3 / 2 : ℝ) * Ωm / H0) 0)
    (hg : HasDerivAt g (g' 0) 0)
    (hg' : HasDerivAt g' g'' 0)
    (hDM0 : DM 0 = 0)
    (hDM'0 : DM' 0 = 1 / H0)
    (hg0 : g 0 = 1)
    (hg'0 : g' 0 = (nL / (2 * H0)) * Gdot_over_G)
    -- Definition of apparent w_app(0) from H_app'(0) / H_app(0):
    -- 2 ε_app(0) - 3 Ω_m = 3 (1 - Ω_m) (1 + w_app(0))
    (hw_def :
      let DMapp'0 := DM' 0 * g 0 + DM 0 * g' 0
      let DMapp''0 := (-(3 / 2 : ℝ) * Ωm / H0) * g 0 + 2 * DM' 0 * g' 0 + DM 0 * g''
      let Happ0 := 1 / DMapp'0
      let Happ'0 := -DMapp''0 / DMapp'0 ^ 2
      2 * (Happ'0 / Happ0) - 3 * Ωm = 3 * (1 - Ωm) * (1 + w0_app)) :
    let DMapp : ℝ → ℝ := fun z => DM z * g z
    let DMapp' : ℝ → ℝ := fun z => DM' z * g z + DM z * g' z
    let DMapp''0 := (-(3 / 2 : ℝ) * Ωm / H0) * g 0 + 2 * DM' 0 * g' 0 + DM 0 * g''
    let Happ : ℝ → ℝ := fun z => 1 / DMapp' z
    HasDerivAt DMapp (1 / H0) 0 ∧
    HasDerivAt DMapp' DMapp''0 0 ∧
    HasDerivAt Happ ((3 / 2 : ℝ) * Ωm * H0 - nL * Gdot_over_G) 0 ∧
    Happ 0 = H0 ∧
    (1 - Ωm) * (1 + w0_app) = -(2 * nL / (3 * H0)) * Gdot_over_G ∧
    (nL = -(3 / 2 : ℝ) → Gdot_over_G = H0 * (1 - Ωm) * (1 + w0_app)) := by
  have hH0ne : H0 ≠ 0 := ne_of_gt hH0
  have hDMapp : HasDerivAt (fun z => DM z * g z) (1 / H0) 0 := by
    have := hDM.mul hg
    convert this using 1
    rw [hDM0, hDM'0, hg0]; ring
  have hDMapp' : HasDerivAt (fun z => DM' z * g z + DM z * g' z)
      ((-(3 / 2 : ℝ) * Ωm / H0) * g 0 + 2 * DM' 0 * g' 0 + DM 0 * g'') 0 := by
    have := (hDM'.mul hg).add (hDM.mul hg')
    convert this using 1; ring
  have hDMapp'0 : DM' 0 * g 0 + DM 0 * g' 0 = 1 / H0 := by
    rw [hDM'0, hg0, hDM0]; ring
  have hDMapp'0_ne : DM' 0 * g 0 + DM 0 * g' 0 ≠ 0 := by
    rw [hDMapp'0]; exact one_div_ne_zero hH0ne
  have hHapp : HasDerivAt (fun z => 1 / (DM' z * g z + DM z * g' z))
      ((3 / 2 : ℝ) * Ωm * H0 - nL * Gdot_over_G) 0 := by
    have := (hasDerivAt_const 0 (1 : ℝ)).div hDMapp' hDMapp'0_ne
    convert this using 1
    rw [hDMapp'0, hDM0, hDM'0, hg0, hg'0]
    field_simp [hH0ne]; ring
  have hHapp0 : 1 / (DM' 0 * g 0 + DM 0 * g' 0) = H0 := by
    rw [hDMapp'0]; field_simp [hH0ne]
  have hgen : (1 - Ωm) * (1 + w0_app) = -(2 * nL / (3 * H0)) * Gdot_over_G := by
    dsimp only at hw_def
    rw [hDMapp'0, hDM0, hDM'0, hg0, hg'0] at hw_def
    field_simp [hH0ne] at hw_def ⊢
    linarith
  refine ⟨hDMapp, hDMapp', hHapp, hHapp0, hgen, ?_⟩
  intro hnL
  rw [hnL] at hgen
  field_simp [hH0ne] at hgen ⊢
  linarith

end Theorem7Supernovae

/-! ### Part VI: Cubic Braiding Escape (T8) -/

section Theorem8CubicBraiding

/-- **THEOREM 8 (Cubic Braiding `G_3(X) □φ` Destroys the Linear Cage)**:
Adding cubic Galileon braiding `G_3(X) □φ` contributes `ρ_G = -3 H φ̇³ G_{3X}` and
`p_G = φ̇² φ̈ G_{3X}` to the background energy density and pressure (check E5 in
`verify_cosmic_cage.py`), giving:
1. Exact NEC shift `ρ_G + p_G = G_{3X} φ̇² (φ̈ - 3 H φ̇)` (linear in `φ̈`!).
2. For ANY `G_{3X} > 0`, `φ̇ ≠ 0`, `H > 0`, choosing `φ̈` achieves **strictly positive** AND
   **strictly negative** values of `ρ_G + p_G` (indeed any desired real value `target`).
3. **Explicit Phantom Witness at Constant `F ≡ F_*` (`D = D' = D'' = 0`)**:
   There exists a configuration with `F = F_* = 1`, `D = D' = D'' = 0`, `H > 0`, `X K_X > 0`,
   `G_{3X} > 0` satisfying the exact braided Friedmann equation
   `-2 F Ḣ = ρ_m + 2 X K_X + (ρ_G + p_G)` with strictly phantom effective dark energy
   `r = 2 ε - 3 Ω_m < 0` — proving that `α_B + α_M = 0` is strictly necessary for Theorems 1–4! -/
theorem cubic_braiding_removes_cage :
    -- (1) Exact braiding sum identity
    (∀ (GX H φdot φddot : ℝ),
      let ρG := -3 * H * φdot ^ 3 * GX
      let pG := φdot ^ 2 * φddot * GX
      ρG + pG = GX * φdot ^ 2 * (φddot - 3 * H * φdot)) ∧
    -- (2) Arbitrary sign (and arbitrary real value) achievable with G_X > 0, φ̇ ≠ 0
    (∀ (GX H φdot : ℝ), 0 < GX → 0 < H → φdot ≠ 0 →
      (∃ φddot : ℝ, 0 < GX * φdot ^ 2 * (φddot - 3 * H * φdot)) ∧
      (∃ φddot : ℝ, GX * φdot ^ 2 * (φddot - 3 * H * φdot) < 0) ∧
      (∀ target : ℝ, ∃ φddot : ℝ, GX * φdot ^ 2 * (φddot - 3 * H * φdot) = target)) ∧
    -- (3) Explicit phantom crossing witness at constant F = F_* = 1 (D = D' = D'' = 0),
    --     with strictly positive X K_X > 0 and G_X > 0:
    (∃ (H ε ρm X KX GX φdot φddot : ℝ),
      0 < H ∧ 0 < ε ∧ 0 < ρm ∧ 0 < X ∧ 0 < KX ∧ 0 < GX ∧
      let ρG := -3 * H * φdot ^ 3 * GX
      let pG := φdot ^ 2 * φddot * GX
      let Ωm := ρm / (3 * H ^ 2)
      let r := 2 * ε - 3 * Ωm
      -- Exact braided second Friedmann equation at F = F_* = 1, Ḟ = F̈ = 0:
      -- -2 F Ḣ = 2 ε H² = ρ_m + 2 X K_X + (ρ_G + p_G)
      2 * ε * H ^ 2 = ρm + 2 * X * KX + (ρG + pG) ∧
      -- Linear cage is STRICTLY violated (D = D' = D'' = 0 gives L[D] = 0 > r):
      r < cageOp ε 0 0 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro GX H φdot φddot; dsimp only; ring
  · intro GX H φdot hGX hH hφdot
    have hcoeff : 0 < GX * φdot ^ 2 := mul_pos hGX (sq_pos_of_ne_zero hφdot)
    have hcoeff_ne : GX * φdot ^ 2 ≠ 0 := ne_of_gt hcoeff
    refine ⟨⟨3 * H * φdot + 1, ?_⟩, ⟨3 * H * φdot - 1, ?_⟩, fun target => ⟨3 * H * φdot + target / (GX * φdot ^ 2), ?_⟩⟩
    · have : GX * φdot ^ 2 * (3 * H * φdot + 1 - 3 * H * φdot) = GX * φdot ^ 2 := by ring
      linarith
    · have : GX * φdot ^ 2 * (3 * H * φdot - 1 - 3 * H * φdot) = -(GX * φdot ^ 2) := by ring
      linarith
    · field_simp [hcoeff_ne]; ring
  · -- Witness: H = 1, ε = 1, ρ_m = 3 (Ω_m = 1), so r = 2 - 3 = -1 < 0 = cageOp 1 0 0 0!
    -- Choose X = 1/2, KX = 1 (so 2 X KX = 1), GX = 1, φdot = 1, φddot = 1:
    -- ρ_G + p_G = 1 * 1 * (1 - 3) = -2.
    -- Check Friedmann: 2 * ε * H² = 2 = 3 + 1 + (-2) = ρ_m + 2 X K_X + (ρ_G + p_G)!
    refine ⟨1, 1, 3, 1 / 2, 1, 1, 1, 1,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num
    · unfold cageOp; norm_num

end Theorem8CubicBraiding

end CosmicCausalityCage
end GravBootstrap

end
