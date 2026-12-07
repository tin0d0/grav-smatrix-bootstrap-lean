import GravBootstrap.RealWorld4D

/-!
# Phase 8: Spinning Kerr Black-Hole ($a/M \in [0, 0.99]$) Causality Cones,
# Continuous-Spin Bernstein Ringdown Sign Theorems, and Schwarzschild Limit Consistency

This module eliminates the non-rotating Schwarzschild ($a = 0$) objection by formalizing the exact
spinning Kerr black-hole pure-quartic ($R^4$) quasinormal-mode (QNM) causality cones and
continuous-spin Bernstein ringdown sign theorems directly from `GravBootstrap.RealWorld4D`'s
unconditional 4D non-supersymmetric quantum-gravity spectrum `S : Gravity4DSpectrum M`
($\xi_1 = \kappa\, S.c_1^{R^4} \ge 0$, $\xi_2 = \kappa\, S.c_2^{R^4} \ge 0$).

## Scope & Provenance
All response polynomials, determinant polynomials, and Bernstein certificates are exact rational
expressions transcribed verbatim from `results/phase8_kerr_lean_certs.json` (derived from the
published gravitational-perturbation fits of Cano et al., `arXiv:2409.04517`, `BeyondKerrQNM`
commit `0afe6281bec6a6224bfd55fe4600d5966c6a7135`). Every theorem below is an exact mathematical
consequence of those published rational response polynomials conditional on leading-order linear
pure-quartic response ($u_i = \xi_i / (G M_{\text{BH}})^6 \ge 0$); no uncertified remainder
bound beyond the published numerical fit is asserted.

## Contents
- **Part I — General 2D Causal Cone Geometry & Homogeneous Fractional-Shift Lemmas**:
  Exact forward causal wedge, exact non-degenerate iff characterization ($D \ne 0$), exact
  degenerate ray theorem ($D = 0$, $B = 0$), contrapositive falsification, and homogeneous
  fractional $(\delta f^+, \delta f^-)$ and $(\delta f, \delta\tau)$ translations.
- **Part II — Exact Cano et al. Quartic Response Polynomials & All 8 Exact Polynomial Maps**:
  Exact rational polynomials and kernel-verified determinant identities for all 8 maps
  (`220_split`, `220_frequency_pair`, `220_plus`, `220_minus`, `221_split`,
  `221_frequency_pair`, `221_plus`, `221_minus`).
- **Part III — All 8 Spinning-Kerr Causal Wedge Theorems & Physical Spin-Point Certificates**:
  Universal continuous-spin causal wedge + contrapositive falsification theorems for all 8 maps
  tied directly to `S : Gravity4DSpectrum M`, plus explicit non-degenerate spin-point certificates
  at $\chi \in \{0, 0.3, 0.5, 0.6784\;[\text{GW250114}], 0.68, 0.8, 0.9, 0.99\}$.
- **Part IV — All 4 Exact Continuous-Spin Bernstein Interval Theorems on $\chi \in [1/2, 4/5]$**:
  Exact Bernstein polynomial identities proving strict uniform negativity of all 4 $\ell=m=2, n=0$
  frequency-response coefficients simultaneously for ALL real spins $\chi \in [1/2, 4/5]$
  (covering GW250114 and the entire LVK BBH merger band), yielding the flagship theorems
  `kerr_both_parities_shift_downward_on_05_08`, `gw250114_both_parities_shift_downward`, and
  `kerr_upward_shift_falsifies_pure_r4`, PLUS continuous-spin Bernstein non-degeneracy of all 4
  `220` causal-cone determinants throughout $\chi \in [1/2, 4/5]$.
- **Part V — Exact Schwarzschild ($\chi = 0$) Limit Consistency (`kerr_chi_zero_matches_schwarzschild`)**:
  Exact algebraic $\chi = 0$ evaluation, axial/polar decoupling of $(C\tilde{C})^2$ from the
  $+$-branch, third-quadrant exclusion agreement with `RealWorld4D.bh_ringdown_isospectrality_causal_bound`,
  and quantitative agreement with Phase 6.
-/

noncomputable section

namespace GravBootstrap

/-! ### Part I: General 2D Causal Cone Geometry & Homogeneous Fractional-Shift Lemmas -/

/-- Exact $2 \times 2$ determinant $\det(a, b) = a_0 b_1 - a_1 b_0$ of two 2D vectors. -/
def det2 (a0 a1 b0 b1 : ℝ) : ℝ := a0 * b1 - a1 * b0

/-- Dimensionless pure-quartic black-hole EFT coupling $u_i = \xi_i / R^6 = \kappa\, c_i / R^6$
where $R = G M_{\text{BH}} > 0$ and $\kappa > 0$ is the action-normalization factor. -/
def kerrCouplingU (R κ c : ℝ) : ℝ := κ * c / R ^ 6

lemma kerrCouplingU_nonneg {R κ c : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hc : 0 ≤ c) :
    0 ≤ kerrCouplingU R κ c := by
  unfold kerrCouplingU
  have hR6 : 0 < R ^ 6 := pow_pos hR 6
  positivity

lemma kerrCouplingU_pos {R κ c : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hc : 0 < c) :
    0 < kerrCouplingU R κ c := by
  unfold kerrCouplingU
  have hR6 : 0 < R ^ 6 := pow_pos hR 6
  positivity

/-- **Exact Forward 2D Causal Cone Theorem**:
For any response columns $A = (a_0, a_1)$, $B = (b_0, b_1)$ with $D = \det(A, B)$ and any
nonnegative couplings $u_1, u_2 \ge 0$, the linear response $v = u_1 A + u_2 B$ satisfies:
1. $D\,\det(A, v) = D^2 u_2 \ge 0$,
2. $D\,\det(v, B) = D^2 u_1 \ge 0$. -/
theorem causal_cone_2d_forward {a0 a1 b0 b1 u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    let D := det2 a0 a1 b0 b1
    let v0 := u1 * a0 + u2 * b0
    let v1 := u1 * a1 + u2 * b1
    D * det2 a0 a1 v0 v1 = D ^ 2 * u2 ∧
    D * det2 v0 v1 b0 b1 = D ^ 2 * u1 ∧
    0 ≤ D * det2 a0 a1 v0 v1 ∧
    0 ≤ D * det2 v0 v1 b0 b1 := by
  intro D v0 v1
  have h1 : D * det2 a0 a1 v0 v1 = D ^ 2 * u2 := by
    dsimp [D, v0, v1, det2]; ring
  have h2 : D * det2 v0 v1 b0 b1 = D ^ 2 * u1 := by
    dsimp [D, v0, v1, det2]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]; exact mul_nonneg (sq_nonneg D) hu2
  · rw [h2]; exact mul_nonneg (sq_nonneg D) hu1

/-- **Exact Non-Degenerate Reverse (IFF) 2D Causal Cone Characterization**:
Whenever $D = \det(A, B) \ne 0$, a response vector $v = (v_0, v_1)$ lies in the nonnegative
causal cone $\{u_1 A + u_2 B : u_1 \ge 0, u_2 \ge 0\}$ **if and only if**
$D\,\det(A, v) \ge 0 \land D\,\det(v, B) \ge 0$. -/
theorem causal_cone_2d_iff_of_det_ne_zero {a0 a1 b0 b1 v0 v1 : ℝ}
    (hD : det2 a0 a1 b0 b1 ≠ 0) :
    (∃ u1 u2 : ℝ, 0 ≤ u1 ∧ 0 ≤ u2 ∧ v0 = u1 * a0 + u2 * b0 ∧ v1 = u1 * a1 + u2 * b1) ↔
    (0 ≤ det2 a0 a1 b0 b1 * det2 a0 a1 v0 v1 ∧ 0 ≤ det2 a0 a1 b0 b1 * det2 v0 v1 b0 b1) := by
  constructor
  · rintro ⟨u1, u2, hu1, hu2, hv0, hv1⟩
    rw [hv0, hv1]
    have h := causal_cone_2d_forward (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) hu1 hu2
    exact ⟨h.2.2.1, h.2.2.2⟩
  · rintro ⟨h1, h2⟩
    set D : ℝ := det2 a0 a1 b0 b1
    have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
    refine ⟨det2 v0 v1 b0 b1 / D, det2 a0 a1 v0 v1 / D, ?_, ?_, ?_, ?_⟩
    · have heq : det2 v0 v1 b0 b1 / D = (D * det2 v0 v1 b0 b1) / D ^ 2 := by
        field_simp [hD]
      rw [heq]; exact div_nonneg h2 (le_of_lt hD2)
    · have heq : det2 a0 a1 v0 v1 / D = (D * det2 a0 a1 v0 v1) / D ^ 2 := by
        field_simp [hD]
      rw [heq]; exact div_nonneg h1 (le_of_lt hD2)
    · have hmul : det2 v0 v1 b0 b1 * a0 + det2 a0 a1 v0 v1 * b0 = D * v0 := by
        dsimp only [D, det2]; ring
      calc
        v0 = (D * v0) / D := (mul_div_cancel_left₀ v0 hD).symm
        _ = (det2 v0 v1 b0 b1 * a0 + det2 a0 a1 v0 v1 * b0) / D := by rw [hmul]
        _ = det2 v0 v1 b0 b1 / D * a0 + det2 a0 a1 v0 v1 / D * b0 := by ring
    · have hmul : det2 v0 v1 b0 b1 * a1 + det2 a0 a1 v0 v1 * b1 = D * v1 := by
        dsimp only [D, det2]; ring
      calc
        v1 = (D * v1) / D := (mul_div_cancel_left₀ v1 hD).symm
        _ = (det2 v0 v1 b0 b1 * a1 + det2 a0 a1 v0 v1 * b1) / D := by rw [hmul]
        _ = det2 v0 v1 b0 b1 / D * a1 + det2 a0 a1 v0 v1 / D * b1 := by ring

/-- Simplified causal wedge inequalities when $D = \det(A, B) > 0$. -/
theorem causal_cone_2d_of_det_pos {a0 a1 b0 b1 u1 u2 : ℝ}
    (hD : 0 < det2 a0 a1 b0 b1) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    0 ≤ det2 a0 a1 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) ∧
    0 ≤ det2 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) b0 b1 := by
  have h1 : det2 a0 a1 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) = det2 a0 a1 b0 b1 * u2 := by
    unfold det2; ring
  have h2 : det2 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) b0 b1 = det2 a0 a1 b0 b1 * u1 := by
    unfold det2; ring
  rw [h1, h2]
  exact ⟨mul_nonneg (le_of_lt hD) hu2, mul_nonneg (le_of_lt hD) hu1⟩

/-- Simplified causal wedge inequalities when $D = \det(A, B) < 0$. -/
theorem causal_cone_2d_of_det_neg {a0 a1 b0 b1 u1 u2 : ℝ}
    (hD : det2 a0 a1 b0 b1 < 0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    det2 a0 a1 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) ≤ 0 ∧
    det2 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) b0 b1 ≤ 0 := by
  have h1 : det2 a0 a1 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) = det2 a0 a1 b0 b1 * u2 := by
    unfold det2; ring
  have h2 : det2 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) b0 b1 = det2 a0 a1 b0 b1 * u1 := by
    unfold det2; ring
  rw [h1, h2]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (le_of_lt hD) hu2,
         mul_nonpos_of_nonpos_of_nonneg (le_of_lt hD) hu1⟩

/-- **Exact Contrapositive Falsification Lemma**: violating either causal half-plane inequality
rules out EVERY nonnegative coupling pair $(u_1, u_2) \in \mathbb{R}_{\ge 0}^2$. -/
theorem causal_cone_2d_falsification {a0 a1 b0 b1 u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    let D := det2 a0 a1 b0 b1
    let v0 := u1 * a0 + u2 * b0
    let v1 := u1 * a1 + u2 * b1
    ¬ (D * det2 a0 a1 v0 v1 < 0 ∨ D * det2 v0 v1 b0 b1 < 0) := by
  intro D v0 v1
  have h := causal_cone_2d_forward (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) hu1 hu2
  rintro (h1 | h2) <;> linarith [h.2.2.1, h.2.2.2]

/-- **Exact Degenerate ($D = 0, B = 0$) Causal Ray Theorem** (instantiated at Schwarzschild
$\chi = 0$ for both `220_plus` and `221_plus`, where the $(C\tilde{C})^2$ operator decouples
from polar perturbations). -/
theorem causal_cone_2d_degenerate_b_zero {a0 a1 u1 : ℝ} (hu1 : 0 ≤ u1) :
    let v0 := u1 * a0
    let v1 := u1 * a1
    det2 a0 a1 v0 v1 = 0 ∧ 0 ≤ a0 * v0 + a1 * v1 := by
  intro v0 v1
  refine ⟨by dsimp [v0, v1, det2]; ring, ?_⟩
  have heq : a0 * v0 + a1 * v1 = u1 * (a0 ^ 2 + a1 ^ 2) := by dsimp [v0, v1]; ring
  rw [heq]
  positivity

/-- **Homogeneous Fractional-Pair Scaling Theorem**: Dividing BOTH components of a frequency pair
by the SAME positive GR frequency $\omega_R > 0$ preserves the exact causal wedge inequalities
unchanged. -/
theorem causal_cone_fractional_pair {a0 a1 b0 b1 u1 u2 ωR : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hω : 0 < ωR) :
    let D := det2 a0 a1 b0 b1
    let df0 := (u1 * a0 + u2 * b0) / ωR
    let df1 := (u1 * a1 + u2 * b1) / ωR
    0 ≤ D * det2 a0 a1 df0 df1 ∧ 0 ≤ D * det2 df0 df1 b0 b1 := by
  intro D df0 df1
  have h := causal_cone_2d_forward (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) hu1 hu2
  have h1 : D * det2 a0 a1 df0 df1 = (D * det2 a0 a1 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1)) / ωR := by
    dsimp [D, df0, df1, det2]; ring
  have h2 : D * det2 df0 df1 b0 b1 = (D * det2 (u1 * a0 + u2 * b0) (u1 * a1 + u2 * b1) b0 b1) / ωR := by
    dsimp [D, df0, df1, det2]; ring
  rw [h1, h2]
  exact ⟨div_nonneg h.2.2.1 (le_of_lt hω), div_nonneg h.2.2.2 (le_of_lt hω)⟩

/-- **Exact Fractional Frequency–Damping-Time $(\delta f, \delta\tau)$ Causal Wedge Translation**:
Given $\omega_R = \text{Re}(M\omega_{\text{GR}}) > 0$ and $\omega_I = \text{Im}(M\omega_{\text{GR}}) < 0$
(so $\tau_{\text{GR}} = -1/\omega_I > 0$), the fractional ringdown frequency and damping-time shifts
$$\delta f = \frac{M\Delta\text{Re}\,\omega}{\omega_R}, \qquad
  \delta\tau = \frac{-M\Delta\text{Im}\,\omega}{\omega_I} = \frac{M\Delta\text{Im}\,\omega}{-\omega_I}$$
satisfy $M\Delta\text{Re}\,\omega = \omega_R\,\delta f$ and
$M\Delta\text{Im}\,\omega = (-\omega_I)\,\delta\tau$, yielding exact linear wedge
inequalities in $(\delta f, \delta\tau)$. -/
theorem causal_cone_freq_damping_general {a0 a1 b0 b1 u1 u2 ωR ωI : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hωR : 0 < ωR) (hωI : ωI < 0) :
    let D := det2 a0 a1 b0 b1
    let df := (u1 * a0 + u2 * b0) / ωR
    let dtau := -(u1 * a1 + u2 * b1) / ωI
    0 ≤ D * (a0 * ((-ωI) * dtau) - a1 * (ωR * df)) ∧
    0 ≤ D * ((ωR * df) * b1 - ((-ωI) * dtau) * b0) := by
  intro D df dtau
  have h := causal_cone_2d_forward (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) hu1 hu2
  have hωR_ne : ωR ≠ 0 := ne_of_gt hωR
  have hωI_ne : ωI ≠ 0 := ne_of_lt hωI
  have hre : ωR * df = u1 * a0 + u2 * b0 := by
    dsimp [df]; field_simp [hωR_ne]
  have him : (-ωI) * dtau = u1 * a1 + u2 * b1 := by
    dsimp [dtau]; field_simp [hωI_ne]
  rw [hre, him]
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### Part II: Exact Cano et al. (`arXiv:2409.04517`) Quartic Response Polynomials & All 8 Maps -/

/-! #### Fundamental $\ell = m = 2, n = 0$ (`220`) Quartic Response Polynomials -/

/-- Cano et al. `quartic_1_plus_220` real part $M\Delta\text{Re}\,\omega_{220}^+$ coefficient of $u_1$. -/
def q1Plus220Re (χ : ℝ) : ℝ :=
    (-8307 / 50000 : ℝ) + (-17323 / 25000 : ℝ) * χ + (-1281 / 625 : ℝ) * χ ^ 2 +
    (-918 / 625 : ℝ) * χ ^ 3 + (691 / 200 : ℝ) * χ ^ 4 + (26507 / 10000 : ℝ) * χ ^ 5 +
    (-9211 / 2500 : ℝ) * χ ^ 6 + (-8109 / 2500 : ℝ) * χ ^ 7 + (-1497 / 1250 : ℝ) * χ ^ 8 +
    (-13027 / 10000 : ℝ) * χ ^ 9 + (-699 / 200 : ℝ) * χ ^ 10 + (-21161 / 2500 : ℝ) * χ ^ 11 +
    (40527 / 10000 : ℝ) * χ ^ 12 + (3419 / 200 : ℝ) * χ ^ 13 + (-543 / 50 : ℝ) * χ ^ 14 +
    (-183 / 8 : ℝ) * χ ^ 15

/-- Cano et al. `quartic_1_plus_220` imaginary part $M\Delta\text{Im}\,\omega_{220}^+$ coefficient of $u_1$. -/
def q1Plus220Im (χ : ℝ) : ℝ :=
    (-24437 / 100000 : ℝ) + (-41977 / 100000 : ℝ) * χ + (5859 / 25000 : ℝ) * χ ^ 2 +
    (15971 / 5000 : ℝ) * χ ^ 3 + (12231 / 5000 : ℝ) * χ ^ 4 + (-1581 / 400 : ℝ) * χ ^ 5 +
    (-16813 / 5000 : ℝ) * χ ^ 6 + (23343 / 25000 : ℝ) * χ ^ 7 + (29363 / 1000000 : ℝ) * χ ^ 8 +
    (16559 / 100000 : ℝ) * χ ^ 9 + (11423 / 12500 : ℝ) * χ ^ 10 + (61029 / 1000000 : ℝ) * χ ^ 11

/-- Cano et al. `quartic_2_plus_220` real part $M\Delta\text{Re}\,\omega_{220}^+$ coefficient of $u_2$. -/
def q2Plus220Re (χ : ℝ) : ℝ :=
    (-1251 / 12500 : ℝ) * χ + (5579 / 5000 : ℝ) * χ ^ 2 + (23003 / 1000000 : ℝ) * χ ^ 3 +
    (-6547 / 1250 : ℝ) * χ ^ 4 + (-11669 / 2500 : ℝ) * χ ^ 5 + (1557 / 1250 : ℝ) * χ ^ 6 +
    (3793 / 6250 : ℝ) * χ ^ 7 + (-3571 / 2500 : ℝ) * χ ^ 8 + (-27171 / 50000 : ℝ) * χ ^ 9 +
    (-1551 / 1250 : ℝ) * χ ^ 10 + (-19679 / 20000 : ℝ) * χ ^ 11 + (-7731 / 5000 : ℝ) * χ ^ 12 +
    (-16759 / 5000 : ℝ) * χ ^ 13 + (-10843 / 5000 : ℝ) * χ ^ 14

/-- Cano et al. `quartic_2_plus_220` imaginary part $M\Delta\text{Im}\,\omega_{220}^+$ coefficient of $u_2$. -/
def q2Plus220Im (χ : ℝ) : ℝ :=
    (4149 / 10000 : ℝ) * χ + (-17593 / 500000 : ℝ) * χ ^ 2 + (-30443 / 10000 : ℝ) * χ ^ 3 +
    (-2519 / 1250 : ℝ) * χ ^ 4 + (10733 / 2500 : ℝ) * χ ^ 5 + (38153 / 10000 : ℝ) * χ ^ 6 +
    (-51617 / 100000 : ℝ) * χ ^ 7 + (273 / 800 : ℝ) * χ ^ 8 + (988 / 3125 : ℝ) * χ ^ 9 +
    (-26559 / 50000 : ℝ) * χ ^ 10 + (22231 / 250000 : ℝ) * χ ^ 11

/-- Cano et al. `quartic_1_minus_220` real part $M\Delta\text{Re}\,\omega_{220}^-$ coefficient of $u_1$. -/
def q1Minus220Re (χ : ℝ) : ℝ :=
    (-79381 / 1000000 : ℝ) + (-9933 / 50000 : ℝ) * χ + (11089 / 10000 : ℝ) * χ ^ 2 +
    (12951 / 10000 : ℝ) * χ ^ 3 + (-16873 / 5000 : ℝ) * χ ^ 4 + (-45987 / 10000 : ℝ) * χ ^ 5 +
    (33427 / 100000 : ℝ) * χ ^ 6 + (48303 / 100000 : ℝ) * χ ^ 7 + (-12987 / 10000 : ℝ) * χ ^ 8 +
    (-17057 / 100000 : ℝ) * χ ^ 9 + (-19469 / 20000 : ℝ) * χ ^ 10 + (-4373 / 2500 : ℝ) * χ ^ 11 +
    (-2727 / 2500 : ℝ) * χ ^ 12 + (-15919 / 50000 : ℝ) * χ ^ 13

/-- Cano et al. `quartic_1_minus_220` imaginary part $M\Delta\text{Im}\,\omega_{220}^-$ coefficient of $u_1$. -/
def q1Minus220Im (χ : ℝ) : ℝ :=
    (-7201 / 125000 : ℝ) + (41 / 125 : ℝ) * χ + (13061 / 50000 : ℝ) * χ ^ 2 +
    (-7079 / 2500 : ℝ) * χ ^ 3 + (-36841 / 10000 : ℝ) * χ ^ 4 + (8373 / 5000 : ℝ) * χ ^ 5 +
    (26563 / 10000 : ℝ) * χ ^ 6 + (-207 / 200 : ℝ) * χ ^ 7 + (-60649 / 100000 : ℝ) * χ ^ 8 +
    (14671 / 100000 : ℝ) * χ ^ 9

/-- Cano et al. `quartic_2_minus_220` real part $M\Delta\text{Re}\,\omega_{220}^-$ coefficient of $u_2$. -/
def q2Minus220Re (χ : ℝ) : ℝ :=
    (-19901 / 100000 : ℝ) + (-52901 / 100000 : ℝ) * χ + (-4763 / 2500 : ℝ) * χ ^ 2 +
    (-23237 / 10000 : ℝ) * χ ^ 3 + (21579 / 10000 : ℝ) * χ ^ 4 + (6711 / 2000 : ℝ) * χ ^ 5 +
    (-18447 / 10000 : ℝ) * χ ^ 6 + (-20263 / 10000 : ℝ) * χ ^ 7 + (-57567 / 1000000 : ℝ) * χ ^ 8 +
    (-5447 / 5000 : ℝ) * χ ^ 9 + (-1306 / 625 : ℝ) * χ ^ 10 + (-21003 / 10000 : ℝ) * χ ^ 11

/-- Cano et al. `quartic_2_minus_220` imaginary part $M\Delta\text{Im}\,\omega_{220}^-$ coefficient of $u_2$. -/
def q2Minus220Im (χ : ℝ) : ℝ :=
    (-1101 / 3125 : ℝ) + (-10509 / 12500 : ℝ) * χ + (-20973 / 25000 : ℝ) * χ ^ 2 +
    (4009 / 2000 : ℝ) * χ ^ 3 + (29233 / 10000 : ℝ) * χ ^ 4 + (-25489 / 10000 : ℝ) * χ ^ 5 +
    (-17453 / 5000 : ℝ) * χ ^ 6 + (16681 / 100000 : ℝ) * χ ^ 7 + (-32311 / 50000 : ℝ) * χ ^ 8 +
    (-209 / 200 : ℝ) * χ ^ 9 + (-10349 / 1000000 : ℝ) * χ ^ 10

/-- Map `220_split` column $A_0(\chi)$: isospectrality splitting $\text{Re}(M\Delta\omega_{220}^+ - M\Delta\omega_{220}^-)$ coefficient of $u_1$. -/
def split220A0 (χ : ℝ) : ℝ :=
    (-86759 / 1000000 : ℝ) + (-24713 / 50000 : ℝ) * χ + (-6317 / 2000 : ℝ) * χ ^ 2 +
    (-27639 / 10000 : ℝ) * χ ^ 3 + (8537 / 1250 : ℝ) * χ ^ 4 + (36247 / 5000 : ℝ) * χ ^ 5 +
    (-401867 / 100000 : ℝ) * χ ^ 6 + (-372663 / 100000 : ℝ) * χ ^ 7 + (1011 / 10000 : ℝ) * χ ^ 8 +
    (-113213 / 100000 : ℝ) * χ ^ 9 + (-50431 / 20000 : ℝ) * χ ^ 10 + (-4197 / 625 : ℝ) * χ ^ 11 +
    (10287 / 2000 : ℝ) * χ ^ 12 + (870669 / 50000 : ℝ) * χ ^ 13 + (-543 / 50 : ℝ) * χ ^ 14 +
    (-183 / 8 : ℝ) * χ ^ 15

/-- Map `220_split` column $A_1(\chi)$: isospectrality splitting $\text{Im}(M\Delta\omega_{220}^+ - M\Delta\omega_{220}^-)$ coefficient of $u_1$. -/
def split220A1 (χ : ℝ) : ℝ :=
    (-93381 / 500000 : ℝ) + (-74777 / 100000 : ℝ) * χ + (-1343 / 50000 : ℝ) * χ ^ 2 +
    (30129 / 5000 : ℝ) * χ ^ 3 + (61303 / 10000 : ℝ) * χ ^ 4 + (-56271 / 10000 : ℝ) * χ ^ 5 +
    (-60189 / 10000 : ℝ) * χ ^ 6 + (24609 / 12500 : ℝ) * χ ^ 7 + (635853 / 1000000 : ℝ) * χ ^ 8 +
    (59 / 3125 : ℝ) * χ ^ 9 + (11423 / 12500 : ℝ) * χ ^ 10 + (61029 / 1000000 : ℝ) * χ ^ 11

/-- Map `220_split` column $B_0(\chi)$: isospectrality splitting $\text{Re}(M\Delta\omega_{220}^+ - M\Delta\omega_{220}^-)$ coefficient of $u_2$. -/
def split220B0 (χ : ℝ) : ℝ :=
    (19901 / 100000 : ℝ) + (42893 / 100000 : ℝ) * χ + (3021 / 1000 : ℝ) * χ ^ 2 +
    (2346703 / 1000000 : ℝ) * χ ^ 3 + (-14791 / 2000 : ℝ) * χ ^ 4 + (-80231 / 10000 : ℝ) * χ ^ 5 +
    (30903 / 10000 : ℝ) * χ ^ 6 + (131659 / 50000 : ℝ) * χ ^ 7 + (-1370833 / 1000000 : ℝ) * χ ^ 8 +
    (27299 / 50000 : ℝ) * χ ^ 9 + (1061 / 1250 : ℝ) * χ ^ 10 + (22327 / 20000 : ℝ) * χ ^ 11 +
    (-7731 / 5000 : ℝ) * χ ^ 12 + (-16759 / 5000 : ℝ) * χ ^ 13 + (-10843 / 5000 : ℝ) * χ ^ 14

/-- Map `220_split` column $B_1(\chi)$: isospectrality splitting $\text{Im}(M\Delta\omega_{220}^+ - M\Delta\omega_{220}^-)$ coefficient of $u_2$. -/
def split220B1 (χ : ℝ) : ℝ :=
    (1101 / 3125 : ℝ) + (62781 / 50000 : ℝ) * χ + (401867 / 500000 : ℝ) * χ ^ 2 +
    (-6311 / 1250 : ℝ) * χ ^ 3 + (-9877 / 2000 : ℝ) * χ ^ 4 + (68421 / 10000 : ℝ) * χ ^ 5 +
    (73059 / 10000 : ℝ) * χ ^ 6 + (-34149 / 50000 : ℝ) * χ ^ 7 + (98747 / 100000 : ℝ) * χ ^ 8 +
    (34029 / 25000 : ℝ) * χ ^ 9 + (-520831 / 1000000 : ℝ) * χ ^ 10 + (22231 / 250000 : ℝ) * χ ^ 11

/-- Exact polynomial equality: `220_split` equals `220_plus - 220_minus` for ALL spins $\chi \in \mathbb{R}$. -/
theorem split220_eq_plus_sub_minus (χ : ℝ) :
    split220A0 χ = q1Plus220Re χ - q1Minus220Re χ ∧
    split220A1 χ = q1Plus220Im χ - q1Minus220Im χ ∧
    split220B0 χ = q2Plus220Re χ - q2Minus220Re χ ∧
    split220B1 χ = q2Plus220Im χ - q2Minus220Im χ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold split220A0 q1Plus220Re q1Minus220Re; ring
  · unfold split220A1 q1Plus220Im q1Minus220Im; ring
  · unfold split220B0 q2Plus220Re q2Minus220Re; ring
  · unfold split220B1 q2Plus220Im q2Minus220Im; ring

/-! #### First Overtone $\ell = m = 2, n = 1$ (`221`) Quartic Response Polynomials -/

/-- Cano et al. `quartic_1_plus_221` real part $M\Delta\text{Re}\,\omega_{221}^+$ coefficient of $u_1$. -/
def q1Plus221Re (χ : ℝ) : ℝ :=
    (-21421 / 50000 : ℝ) + (-6823 / 2500 : ℝ) * χ + (-4467 / 1000 : ℝ) * χ ^ 2 +
    (10813 / 1000 : ℝ) * χ ^ 3 + (10631 / 500 : ℝ) * χ ^ 4 + (-17081 / 1000 : ℝ) * χ ^ 5 +
    (-27449 / 1000 : ℝ) * χ ^ 6 + (39541 / 5000 : ℝ) * χ ^ 7 + (16393 / 10000 : ℝ) * χ ^ 8 +
    (-40787 / 10000 : ℝ) * χ ^ 9 + (11031 / 2000 : ℝ) * χ ^ 10 + (-1369 / 1000 : ℝ) * χ ^ 11

/-- Cano et al. `quartic_1_plus_221` imaginary part $M\Delta\text{Im}\,\omega_{221}^+$ coefficient of $u_1$. -/
def q1Plus221Im (χ : ℝ) : ℝ :=
    (-12311 / 10000 : ℝ) + (-77929 / 100000 : ℝ) * χ + (63963 / 10000 : ℝ) * χ ^ 2 +
    (1522 / 125 : ℝ) * χ ^ 3 + (-1933 / 125 : ℝ) * χ ^ 4 + (-28589 / 1000 : ℝ) * χ ^ 5 +
    (13267 / 1000 : ℝ) * χ ^ 6 + (8043 / 500 : ℝ) * χ ^ 7 + (-44599 / 10000 : ℝ) * χ ^ 8 +
    (66689 / 10000 : ℝ) * χ ^ 9 + (28289 / 100000 : ℝ) * χ ^ 10 + (-11869 / 5000 : ℝ) * χ ^ 11 +
    (25233 / 5000 : ℝ) * χ ^ 12

/-- Cano et al. `quartic_2_plus_221` real part $M\Delta\text{Re}\,\omega_{221}^+$ coefficient of $u_2$. -/
def q2Plus221Re (χ : ℝ) : ℝ :=
    (2007 / 1250 : ℝ) * χ + (22217 / 5000 : ℝ) * χ ^ 2 + (-12231 / 1000 : ℝ) * χ ^ 3 +
    (-437 / 20 : ℝ) * χ ^ 4 + (7911 / 500 : ℝ) * χ ^ 5 + (3251 / 125 : ℝ) * χ ^ 6 +
    (-18319 / 2000 : ℝ) * χ ^ 7 + (-2011 / 500 : ℝ) * χ ^ 8 + (18943 / 10000 : ℝ) * χ ^ 9 +
    (-31797 / 5000 : ℝ) * χ ^ 10 + (16267 / 10000 : ℝ) * χ ^ 11 + (-73473 / 10000 : ℝ) * χ ^ 12 +
    (-17037 / 2000 : ℝ) * χ ^ 13

/-- Cano et al. `quartic_2_plus_221` imaginary part $M\Delta\text{Im}\,\omega_{221}^+$ coefficient of $u_2$. -/
def q2Plus221Im (χ : ℝ) : ℝ :=
    (19767 / 20000 : ℝ) * χ + (-65623 / 10000 : ℝ) * χ ^ 2 + (-3017 / 250 : ℝ) * χ ^ 3 +
    (3291 / 200 : ℝ) * χ ^ 4 + (28849 / 1000 : ℝ) * χ ^ 5 + (-11977 / 1000 : ℝ) * χ ^ 6 +
    (-15471 / 1000 : ℝ) * χ ^ 7 + (717 / 125 : ℝ) * χ ^ 8 + (-57927 / 10000 : ℝ) * χ ^ 9 +
    (-10009 / 20000 : ℝ) * χ ^ 10 + (14507 / 5000 : ℝ) * χ ^ 11 + (-8353 / 2000 : ℝ) * χ ^ 12

/-- Cano et al. `quartic_1_minus_221` real part $M\Delta\text{Re}\,\omega_{221}^-$ coefficient of $u_1$. -/
def q1Minus221Re (χ : ℝ) : ℝ :=
    (-60049 / 100000 : ℝ) + (86063 / 100000 : ℝ) * χ + (68339 / 10000 : ℝ) * χ ^ 2 +
    (-80807 / 10000 : ℝ) * χ ^ 3 + (-3926 / 125 : ℝ) * χ ^ 4 + (10579 / 12500 : ℝ) * χ ^ 5 +
    (3442 / 125 : ℝ) * χ ^ 6 + (-19547 / 5000 : ℝ) * χ ^ 7 + (-2287 / 500 : ℝ) * χ ^ 8 +
    (53681 / 10000 : ℝ) * χ ^ 9 + (-4687 / 625 : ℝ) * χ ^ 10 + (-2421 / 1250 : ℝ) * χ ^ 11

/-- Cano et al. `quartic_1_minus_221` imaginary part $M\Delta\text{Im}\,\omega_{221}^-$ coefficient of $u_1$. -/
def q1Minus221Im (χ : ℝ) : ℝ :=
    (11833 / 25000 : ℝ) + (4551 / 2000 : ℝ) * χ + (-50869 / 10000 : ℝ) * χ ^ 2 +
    (-9859 / 500 : ℝ) * χ ^ 3 + (22563 / 5000 : ℝ) * χ ^ 4 + (16699 / 500 : ℝ) * χ ^ 5 +
    (-18833 / 10000 : ℝ) * χ ^ 6 + (-8791 / 500 : ℝ) * χ ^ 7 + (44167 / 10000 : ℝ) * χ ^ 8 +
    (-68861 / 10000 : ℝ) * χ ^ 9 + (-13251 / 2000 : ℝ) * χ ^ 10 + (4069 / 1000 : ℝ) * χ ^ 11

/-- Cano et al. `quartic_2_minus_221` real part $M\Delta\text{Re}\,\omega_{221}^-$ coefficient of $u_2$. -/
def q2Minus221Re (χ : ℝ) : ℝ :=
    (-38883 / 50000 : ℝ) + (-1807 / 500 : ℝ) * χ + (-18929 / 2000 : ℝ) * χ ^ 2 +
    (44029 / 10000 : ℝ) * χ ^ 3 + (27769 / 1000 : ℝ) * χ ^ 4 + (-42177 / 10000 : ℝ) * χ ^ 5 +
    (-3143 / 100 : ℝ) * χ ^ 6 + (5669 / 5000 : ℝ) * χ ^ 7 + (6979 / 5000 : ℝ) * χ ^ 8 +
    (-4139 / 500 : ℝ) * χ ^ 9 + (35793 / 10000 : ℝ) * χ ^ 10

/-- Cano et al. `quartic_2_minus_221` imaginary part $M\Delta\text{Im}\,\omega_{221}^-$ coefficient of $u_2$. -/
def q2Minus221Im (χ : ℝ) : ℝ :=
    (-6293 / 5000 : ℝ) + (-28121 / 10000 : ℝ) * χ + (21019 / 5000 : ℝ) * χ ^ 2 +
    (8943 / 500 : ℝ) * χ ^ 3 + (-58293 / 10000 : ℝ) * χ ^ 4 + (-1797 / 50 : ℝ) * χ ^ 5 +
    (-14167 / 50000 : ℝ) * χ ^ 6 + (15811 / 1000 : ℝ) * χ ^ 7 + (-32013 / 5000 : ℝ) * χ ^ 8 +
    (31713 / 100000 : ℝ) * χ ^ 9

/-- Map `221_split` column $A_0(\chi)$: overtone splitting $\text{Re}(M\Delta\omega_{221}^+ - M\Delta\omega_{221}^-)$ coefficient of $u_1$. -/
def split221A0 (χ : ℝ) : ℝ :=
    (17207 / 100000 : ℝ) + (-358983 / 100000 : ℝ) * χ + (-113009 / 10000 : ℝ) * χ ^ 2 +
    (188937 / 10000 : ℝ) * χ ^ 3 + (5267 / 100 : ℝ) * χ ^ 4 + (-448183 / 25000 : ℝ) * χ ^ 5 +
    (-10997 / 200 : ℝ) * χ ^ 6 + (7386 / 625 : ℝ) * χ ^ 7 + (62133 / 10000 : ℝ) * χ ^ 8 +
    (-23617 / 2500 : ℝ) * χ ^ 9 + (130147 / 10000 : ℝ) * χ ^ 10 + (2839 / 5000 : ℝ) * χ ^ 11

/-- Map `221_split` column $A_1(\chi)$: overtone splitting $\text{Im}(M\Delta\omega_{221}^+ - M\Delta\omega_{221}^-)$ coefficient of $u_1$. -/
def split221A1 (χ : ℝ) : ℝ :=
    (-85221 / 50000 : ℝ) + (-305479 / 100000 : ℝ) * χ + (7177 / 625 : ℝ) * χ ^ 2 +
    (15947 / 500 : ℝ) * χ ^ 3 + (-99883 / 5000 : ℝ) * χ ^ 4 + (-61987 / 1000 : ℝ) * χ ^ 5 +
    (151503 / 10000 : ℝ) * χ ^ 6 + (8417 / 250 : ℝ) * χ ^ 7 + (-44383 / 5000 : ℝ) * χ ^ 8 +
    (2711 / 200 : ℝ) * χ ^ 9 + (690839 / 100000 : ℝ) * χ ^ 10 + (-16107 / 2500 : ℝ) * χ ^ 11 +
    (25233 / 5000 : ℝ) * χ ^ 12

/-- Map `221_split` column $B_0(\chi)$: overtone splitting $\text{Re}(M\Delta\omega_{221}^+ - M\Delta\omega_{221}^-)$ coefficient of $u_2$. -/
def split221B0 (χ : ℝ) : ℝ :=
    (38883 / 50000 : ℝ) + (13049 / 2500 : ℝ) * χ + (139079 / 10000 : ℝ) * χ ^ 2 +
    (-166339 / 10000 : ℝ) * χ ^ 3 + (-49619 / 1000 : ℝ) * χ ^ 4 + (200397 / 10000 : ℝ) * χ ^ 5 +
    (28719 / 500 : ℝ) * χ ^ 6 + (-102933 / 10000 : ℝ) * χ ^ 7 + (-27089 / 5000 : ℝ) * χ ^ 8 +
    (101723 / 10000 : ℝ) * χ ^ 9 + (-99387 / 10000 : ℝ) * χ ^ 10 + (16267 / 10000 : ℝ) * χ ^ 11 +
    (-73473 / 10000 : ℝ) * χ ^ 12 + (-17037 / 2000 : ℝ) * χ ^ 13

/-- Map `221_split` column $B_1(\chi)$: overtone splitting $\text{Im}(M\Delta\omega_{221}^+ - M\Delta\omega_{221}^-)$ coefficient of $u_2$. -/
def split221B1 (χ : ℝ) : ℝ :=
    (6293 / 5000 : ℝ) + (76009 / 20000 : ℝ) * χ + (-107661 / 10000 : ℝ) * χ ^ 2 +
    (-14977 / 500 : ℝ) * χ ^ 3 + (222843 / 10000 : ℝ) * χ ^ 4 + (64789 / 1000 : ℝ) * χ ^ 5 +
    (-584683 / 50000 : ℝ) * χ ^ 6 + (-15641 / 500 : ℝ) * χ ^ 7 + (60693 / 5000 : ℝ) * χ ^ 8 +
    (-610983 / 100000 : ℝ) * χ ^ 9 + (-10009 / 20000 : ℝ) * χ ^ 10 + (14507 / 5000 : ℝ) * χ ^ 11 +
    (-8353 / 2000 : ℝ) * χ ^ 12

/-- Exact polynomial equality: `221_split` equals `221_plus - 221_minus` for ALL spins $\chi \in \mathbb{R}$. -/
theorem split221_eq_plus_sub_minus (χ : ℝ) :
    split221A0 χ = q1Plus221Re χ - q1Minus221Re χ ∧
    split221A1 χ = q1Plus221Im χ - q1Minus221Im χ ∧
    split221B0 χ = q2Plus221Re χ - q2Minus221Re χ ∧
    split221B1 χ = q2Plus221Im χ - q2Minus221Im χ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold split221A0 q1Plus221Re q1Minus221Re; ring
  · unfold split221A1 q1Plus221Im q1Minus221Im; ring
  · unfold split221B0 q2Plus221Re q2Minus221Re; ring
  · unfold split221B1 q2Plus221Im q2Minus221Im; ring

/-! #### Exact Determinant Polynomials & All 8 Exact Polynomial Determinant Identities -/

/-- Exact determinant polynomial $D(\chi)$ for map `220_split` from `phase8_kerr_lean_certs.json`. -/
def det220Split (χ : ℝ) : ℝ :=
    (330028737 / 50000000000 : ℝ) + (-2707624321 / 50000000000 : ℝ) * χ + (-456421111303 / 500000000000 : ℝ) * χ ^ 2 +
    (-1694631514077 / 500000000000 : ℝ) * χ ^ 3 + (-402881568119 / 100000000000 : ℝ) * χ ^ 4 + (35783767 / 1562500000 : ℝ) * χ ^ 5 +
    (40429452321 / 10000000000 : ℝ) * χ ^ 6 + (135692160937 / 25000000000 : ℝ) * χ ^ 7 + (2979251281357 / 500000000000 : ℝ) * χ ^ 8 +
    (53036764871 / 10000000000 : ℝ) * χ ^ 9 + (3399282763789 / 1000000000000 : ℝ) * χ ^ 10 + (6286774043 / 40000000000 : ℝ) * χ ^ 11 +
    (-37789290031 / 20000000000 : ℝ) * χ ^ 12 + (704540434459 / 50000000000 : ℝ) * χ ^ 13 + (45718652240113 / 1000000000000 : ℝ) * χ ^ 14 +
    (-1042140499283 / 50000000000 : ℝ) * χ ^ 15 + (-178177752046581 / 1000000000000 : ℝ) * χ ^ 16 + (-680956107049 / 20000000000 : ℝ) * χ ^ 17 +
    (15474389297009 / 50000000000 : ℝ) * χ ^ 18 + (122431653033837 / 1000000000000 : ℝ) * χ ^ 19 + (-25689762320829 / 100000000000 : ℝ) * χ ^ 20 +
    (-634389405191 / 5000000000 : ℝ) * χ ^ 21 + (562252908223 / 20000000000 : ℝ) * χ ^ 22 + (-2139215312749 / 50000000000 : ℝ) * χ ^ 23 +
    (-543638312767 / 25000000000 : ℝ) * χ ^ 24 + (3462700617 / 312500000 : ℝ) * χ ^ 25 + (-4068273 / 2000000 : ℝ) * χ ^ 26

/-- **Exact Determinant Polynomial Identity (`220_split`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det220Split}(\chi)$. -/
theorem det220Split_eq (χ : ℝ) :
    det2 (split220A0 χ) (split220A1 χ) (split220B0 χ) (split220B1 χ) = det220Split χ := by
  unfold det2 split220A0 split220A1 split220B0 split220B1 det220Split
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `220_frequency_pair` from `phase8_kerr_lean_certs.json`. -/
def det220FreqPair (χ : ℝ) : ℝ :=
    (165317607 / 5000000000 : ℝ) + (5446082003 / 25000000000 : ℝ) * χ + (5798369301 / 5000000000 : ℝ) * χ ^ 2 +
    (3417245027143 / 1000000000000 : ℝ) * χ ^ 3 + (186352989719 / 50000000000 : ℝ) * χ ^ 4 + (-662978613 / 10000000000 : ℝ) * χ ^ 5 +
    (-20249404487 / 10000000000 : ℝ) * χ ^ 6 + (-35473225283 / 25000000000 : ℝ) * χ ^ 7 + (-67172257693 / 25000000000 : ℝ) * χ ^ 8 +
    (-309649120719 / 100000000000 : ℝ) * χ ^ 9 + (-352810676049 / 100000000000 : ℝ) * χ ^ 10 + (-16894413053 / 4000000000 : ℝ) * χ ^ 11 +
    (413695016851 / 100000000000 : ℝ) * χ ^ 12 + (332124643801 / 20000000000 : ℝ) * χ ^ 13 + (-95928049 / 7812500 : ℝ) * χ ^ 14 +
    (-16127587379 / 200000000 : ℝ) * χ ^ 15 + (-1424859441523 / 50000000000 : ℝ) * χ ^ 16 + (691367632787 / 5000000000 : ℝ) * χ ^ 17 +
    (837925459361 / 10000000000 : ℝ) * χ ^ 18 + (-159477030139 / 1250000000 : ℝ) * χ ^ 19 + (-18922860579 / 250000000 : ℝ) * χ ^ 20 +
    (152173561687 / 2000000000 : ℝ) * χ ^ 21 + (73804811861 / 2500000000 : ℝ) * χ ^ 22 + (-38891528101 / 1000000000 : ℝ) * χ ^ 23 +
    (1734595309 / 1000000000 : ℝ) * χ ^ 24 + (15666780071 / 250000000 : ℝ) * χ ^ 25 + (2788231721 / 62500000 : ℝ) * χ ^ 26 +
    (-172609717 / 250000000 : ℝ) * χ ^ 27

/-- **Exact Determinant Polynomial Identity (`220_frequency_pair`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det220FreqPair}(\chi)$. -/
theorem det220FreqPair_eq (χ : ℝ) :
    det2 (q1Plus220Re χ) (q1Minus220Re χ) (q2Plus220Re χ) (q2Minus220Re χ) = det220FreqPair χ := by
  unfold det2 q1Plus220Re q1Minus220Re q2Plus220Re q2Minus220Re det220FreqPair
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `220_plus` from `phase8_kerr_lean_certs.json`. -/
def det220Plus (χ : ℝ) : ℝ :=
    (-233470089 / 2500000000 : ℝ) * χ + (-1274731039 / 25000000000 : ℝ) * χ ^ 2 + (17723740303 / 100000000000 : ℝ) * χ ^ 3 +
    (69489409491 / 100000000000 : ℝ) * χ ^ 4 + (43599642543 / 25000000000 : ℝ) * χ ^ 5 + (11726759437 / 5000000000 : ℝ) * χ ^ 6 +
    (9875351223 / 5000000000 : ℝ) * χ ^ 7 + (2397398237 / 2000000000 : ℝ) * χ ^ 8 + (2446355749 / 6250000000 : ℝ) * χ ^ 9 +
    (258249171 / 25000000000 : ℝ) * χ ^ 10 + (-3037304823749 / 1000000000000 : ℝ) * χ ^ 11 + (-980701829623 / 100000000000 : ℝ) * χ ^ 12 +
    (15164757063 / 6250000000 : ℝ) * χ ^ 13 + (31495829646113 / 1000000000000 : ℝ) * χ ^ 14 + (-26457137911 / 1562500000 : ℝ) * χ ^ 15 +
    (-277574784171 / 2500000000 : ℝ) * χ ^ 16 + (-330816798337 / 50000000000 : ℝ) * χ ^ 17 + (4316530821407 / 25000000000 : ℝ) * χ ^ 18 +
    (832318573617 / 20000000000 : ℝ) * χ ^ 19 + (-117816112059 / 781250000 : ℝ) * χ ^ 20 + (-335074316507 / 5000000000 : ℝ) * χ ^ 21 +
    (50769990059 / 4000000000 : ℝ) * χ ^ 22 + (-82216303647 / 5000000000 : ℝ) * χ ^ 23 + (11214605031 / 5000000000 : ℝ) * χ ^ 24 +
    (56586876747 / 5000000000 : ℝ) * χ ^ 25 + (-4068273 / 2000000 : ℝ) * χ ^ 26

/-- **Exact Determinant Polynomial Identity (`220_plus`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det220Plus}(\chi)$. -/
theorem det220Plus_eq (χ : ℝ) :
    det2 (q1Plus220Re χ) (q1Plus220Im χ) (q2Plus220Re χ) (q2Plus220Im χ) = det220Plus χ := by
  unfold det2 q1Plus220Re q1Plus220Im q2Plus220Re q2Plus220Im det220Plus
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `220_minus` from `phase8_kerr_lean_certs.json`. -/
def det220Minus (χ : ℝ) : ℝ :=
    (206286823 / 12500000000 : ℝ) + (536028617 / 3125000000 : ℝ) * χ + (-516624921 / 12500000000 : ℝ) * χ ^ 2 +
    (-13153102407 / 10000000000 : ℝ) * χ ^ 3 + (-23073794451 / 10000000000 : ℝ) * χ ^ 4 + (-17027146501 / 10000000000 : ℝ) * χ ^ 5 +
    (-1885475861 / 2500000000 : ℝ) * χ ^ 6 + (-16690612601 / 100000000000 : ℝ) * χ ^ 7 + (51586616073 / 125000000000 : ℝ) * χ ^ 8 +
    (46225919 / 125000000 : ℝ) * χ ^ 9 + (-385653714591 / 1000000000000 : ℝ) * χ ^ 10 + (76530807507 / 50000000000 : ℝ) * χ ^ 11 +
    (37688753921 / 5000000000 : ℝ) * χ ^ 12 + (20589487653 / 5000000000 : ℝ) * χ ^ 13 + (-5436319099 / 500000000 : ℝ) * χ ^ 14 +
    (-71493057057 / 10000000000 : ℝ) * χ ^ 15 + (313367551131 / 25000000000 : ℝ) * χ ^ 16 + (6009695449 / 500000000 : ℝ) * χ ^ 17 +
    (18667238353 / 10000000000 : ℝ) * χ ^ 18 + (211152365193 / 100000000000 : ℝ) * χ ^ 19 + (11191644221 / 4000000000 : ℝ) * χ ^ 20 +
    (1704664993 / 1250000000 : ℝ) * χ ^ 21 + (859989473 / 2500000000 : ℝ) * χ ^ 22 + (164745731 / 50000000000 : ℝ) * χ ^ 23

/-- **Exact Determinant Polynomial Identity (`220_minus`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det220Minus}(\chi)$. -/
theorem det220Minus_eq (χ : ℝ) :
    det2 (q1Minus220Re χ) (q1Minus220Im χ) (q2Minus220Re χ) (q2Minus220Im χ) = det220Minus χ := by
  unfold det2 q1Minus220Re q1Minus220Im q2Minus220Re q2Minus220Im det220Minus
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `221_split` from `phase8_kerr_lean_certs.json`. -/
def det221Split (χ : ℝ) : ℝ :=
    (1927533199 / 1250000000 : ℝ) + (74077620169 / 10000000000 : ℝ) * χ + (2001708999 / 2000000000 : ℝ) * χ ^ 2 +
    (-56280447359 / 1000000000 : ℝ) * χ ^ 3 + (-74904933309 / 1000000000 : ℝ) * χ ^ 4 + (26340416263 / 1000000000 : ℝ) * χ ^ 5 +
    (230663814137 / 2500000000 : ℝ) * χ ^ 6 + (407976734519 / 5000000000 : ℝ) * χ ^ 7 + (84813694539 / 1000000000 : ℝ) * χ ^ 8 +
    (636058109549 / 10000000000 : ℝ) * χ ^ 9 + (3900914703 / 1000000000 : ℝ) * χ ^ 10 + (-876862976103 / 10000000000 : ℝ) * χ ^ 11 +
    (-19071127183 / 1000000000 : ℝ) * χ ^ 12 + (372564198 / 1953125 : ℝ) * χ ^ 13 + (35702105163 / 5000000000 : ℝ) * χ ^ 14 +
    (-133008366211 / 1000000000 : ℝ) * χ ^ 15 + (23423940031 / 500000000 : ℝ) * χ ^ 16 + (-46883633297 / 100000000 : ℝ) * χ ^ 17 +
    (-557593944509 / 1000000000 : ℝ) * χ ^ 18 + (46640615859 / 125000000 : ℝ) * χ ^ 19 + (148865357437 / 500000000 : ℝ) * χ ^ 20 +
    (-25697873883 / 1000000000 : ℝ) * χ ^ 21 + (174154947897 / 1000000000 : ℝ) * χ ^ 22 + (186242971 / 200000000 : ℝ) * χ ^ 23 +
    (-890205381 / 50000000 : ℝ) * χ ^ 24 + (429894621 / 10000000 : ℝ) * χ ^ 25

/-- **Exact Determinant Polynomial Identity (`221_split`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det221Split}(\chi)$. -/
theorem det221Split_eq (χ : ℝ) :
    det2 (split221A0 χ) (split221A1 χ) (split221B0 χ) (split221B1 χ) = det221Split χ := by
  unfold det2 split221A0 split221A1 split221B0 split221B1 det221Split
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `221_frequency_pair` from `phase8_kerr_lean_certs.json`. -/
def det221FreqPair (χ : ℝ) : ℝ :=
    (832912743 / 2500000000 : ℝ) + (579355787 / 125000000 : ℝ) * χ + (583697089 / 31250000 : ℝ) * χ ^ 2 +
    (953789703 / 100000000 : ℝ) * χ ^ 3 + (-5723377739 / 100000000 : ℝ) * χ ^ 4 + (-30659820873 / 500000000 : ℝ) * χ ^ 5 +
    (329202057 / 15625000 : ℝ) * χ ^ 6 + (8031753909 / 1000000000 : ℝ) * χ ^ 7 + (-151440869 / 1000000000 : ℝ) * χ ^ 8 +
    (46660034119 / 1000000000 : ℝ) * χ ^ 9 + (15426638829 / 1000000000 : ℝ) * χ ^ 10 + (5610197391 / 200000000 : ℝ) * χ ^ 11 +
    (-820340187 / 250000000 : ℝ) * χ ^ 12 + (-7714448497 / 125000000 : ℝ) * χ ^ 13 + (91733762289 / 1000000000 : ℝ) * χ ^ 14 +
    (64076301149 / 500000000 : ℝ) * χ ^ 15 + (-48907280561 / 250000000 : ℝ) * χ ^ 16 + (-65180735731 / 250000000 : ℝ) * χ ^ 17 +
    (8725142453 / 50000000 : ℝ) * χ ^ 18 + (19166917717 / 100000000 : ℝ) * χ ^ 19 + (-4429419173 / 50000000 : ℝ) * χ ^ 20 +
    (-90811537 / 20000000 : ℝ) * χ ^ 21 + (-24880479 / 4000000 : ℝ) * χ ^ 22 + (-976402323 / 12500000 : ℝ) * χ ^ 23 +
    (-41246577 / 2500000 : ℝ) * χ ^ 24

/-- **Exact Determinant Polynomial Identity (`221_frequency_pair`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det221FreqPair}(\chi)$. -/
theorem det221FreqPair_eq (χ : ℝ) :
    det2 (q1Plus221Re χ) (q1Minus221Re χ) (q2Plus221Re χ) (q2Minus221Re χ) = det221FreqPair χ := by
  unfold det2 q1Plus221Re q1Minus221Re q2Plus221Re q2Minus221Re det221FreqPair
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `221_plus` from `phase8_kerr_lean_certs.json`. -/
def det221Plus (χ : ℝ) : ℝ :=
    (1553225253 / 1000000000 : ℝ) * χ + (683551351 / 100000000 : ℝ) * χ ^ 2 + (-799935981 / 250000000 : ℝ) * χ ^ 3 +
    (-925748943 / 50000000 : ℝ) * χ ^ 4 + (-94714389 / 50000000 : ℝ) * χ ^ 5 + (1363851977 / 100000000 : ℝ) * χ ^ 6 +
    (179307401 / 25000000 : ℝ) * χ ^ 7 + (1144826099 / 200000000 : ℝ) * χ ^ 8 + (-1207002131 / 1000000000 : ℝ) * χ ^ 9 +
    (-5046390379 / 1000000000 : ℝ) * χ ^ 10 + (7079128397 / 1000000000 : ℝ) * χ ^ 11 + (-11872882913 / 1000000000 : ℝ) * χ ^ 12 +
    (-85105321277 / 1000000000 : ℝ) * χ ^ 13 + (-5843556783 / 200000000 : ℝ) * χ ^ 14 + (20746782657 / 100000000 : ℝ) * χ ^ 15 +
    (1766014021 / 25000000 : ℝ) * χ ^ 16 + (-14215936731 / 40000000 : ℝ) * χ ^ 17 + (-30373890893 / 200000000 : ℝ) * χ ^ 18 +
    (62744098037 / 250000000 : ℝ) * χ ^ 19 + (106494691001 / 1000000000 : ℝ) * χ ^ 20 + (19613333857 / 1000000000 : ℝ) * χ ^ 21 +
    (67834808497 / 1000000000 : ℝ) * χ ^ 22 + (-3504579599 / 200000000 : ℝ) * χ ^ 23 + (210720861 / 12500000 : ℝ) * χ ^ 24 +
    (429894621 / 10000000 : ℝ) * χ ^ 25

/-- **Exact Determinant Polynomial Identity (`221_plus`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det221Plus}(\chi)$. -/
theorem det221Plus_eq (χ : ℝ) :
    det2 (q1Plus221Re χ) (q1Plus221Im χ) (q2Plus221Re χ) (q2Plus221Im χ) = det221Plus χ := by
  unfold det2 q1Plus221Re q1Plus221Im q2Plus221Re q2Plus221Im det221Plus
  ring

/-- Exact determinant polynomial $D(\chi)$ for map `221_minus` from `phase8_kerr_lean_certs.json`. -/
def det221Minus (χ : ℝ) : ℝ :=
    (2809646863 / 2500000000 : ℝ) + (4085592821 / 1000000000 : ℝ) * χ + (-4798148539 / 1000000000 : ℝ) * χ ^ 2 +
    (-15217578137 / 500000000 : ℝ) * χ ^ 3 + (-29183111937 / 1000000000 : ℝ) * χ ^ 4 + (8948375683 / 1000000000 : ℝ) * χ ^ 5 +
    (151473952833 / 5000000000 : ℝ) * χ ^ 6 + (169305681329 / 5000000000 : ℝ) * χ ^ 7 + (20045149377 / 500000000 : ℝ) * χ ^ 8 +
    (415611273943 / 10000000000 : ℝ) * χ ^ 9 + (226772140459 / 10000000000 : ℝ) * χ ^ 10 + (-243786581809 / 5000000000 : ℝ) * χ ^ 11 +
    (-21649761261 / 1000000000 : ℝ) * χ ^ 12 + (100151964917 / 500000000 : ℝ) * χ ^ 13 + (345790510929 / 2500000000 : ℝ) * χ ^ 14 +
    (-29028866513 / 125000000 : ℝ) * χ ^ 15 + (-35895941221 / 250000000 : ℝ) * χ ^ 16 + (11332943439 / 125000000 : ℝ) * χ ^ 17 +
    (-49083370737 / 1000000000 : ℝ) * χ ^ 18 + (-12927823543 / 500000000 : ℝ) * χ ^ 19 + (28391808383 / 500000000 : ℝ) * χ ^ 20 +
    (-145641717 / 10000000 : ℝ) * χ ^ 21

/-- **Exact Determinant Polynomial Identity (`221_minus`)**:
For ALL real spins $\chi \in \mathbb{R}$, $\det(A(\chi), B(\chi)) = \text{det221Minus}(\chi)$. -/
theorem det221Minus_eq (χ : ℝ) :
    det2 (q1Minus221Re χ) (q1Minus221Im χ) (q2Minus221Re χ) (q2Minus221Im χ) = det221Minus χ := by
  unfold det2 q1Minus221Re q1Minus221Im q2Minus221Re q2Minus221Im det221Minus
  ring

/-! ### Part III: All 8 Spinning-Kerr Causal Wedge Theorems Tied to `Gravity4DSpectrum M` -/

/-! #### Spinning-Kerr Pure-$R^4$ Physical QNM Shift Observables -/

/-- Fundamental (`220`) $+$-parity real frequency shift $M\Delta\text{Re}\,\omega_{220}^+(\chi)$
for a 4D causal UV completion `S : Gravity4DSpectrum M`, mass radius $R = G M_{\text{BH}} > 0$,
and action normalization $\kappa > 0$. -/
def kerr220PlusRe {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Plus220Re χ + kerrCouplingU R κ S.c2_R4 * q2Plus220Re χ

/-- Fundamental (`220`) $+$-parity imaginary frequency shift $M\Delta\text{Im}\,\omega_{220}^+(\chi)$. -/
def kerr220PlusIm {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Plus220Im χ + kerrCouplingU R κ S.c2_R4 * q2Plus220Im χ

/-- Fundamental (`220`) $-$-parity real frequency shift $M\Delta\text{Re}\,\omega_{220}^-(\chi)$. -/
def kerr220MinusRe {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Minus220Re χ + kerrCouplingU R κ S.c2_R4 * q2Minus220Re χ

/-- Fundamental (`220`) $-$-parity imaginary frequency shift $M\Delta\text{Im}\,\omega_{220}^-(\chi)$. -/
def kerr220MinusIm {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Minus220Im χ + kerrCouplingU R κ S.c2_R4 * q2Minus220Im χ

/-- Fundamental (`220`) isospectrality real-frequency splitting $M\Delta\text{Re}(\omega_{220}^+ - \omega_{220}^-)$. -/
def kerr220SplitRe {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * split220A0 χ + kerrCouplingU R κ S.c2_R4 * split220B0 χ

/-- Fundamental (`220`) isospectrality imaginary-frequency splitting $M\Delta\text{Im}(\omega_{220}^+ - \omega_{220}^-)$. -/
def kerr220SplitIm {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * split220A1 χ + kerrCouplingU R κ S.c2_R4 * split220B1 χ

/-- Fractional `220` $+$-parity ringdown frequency shift $\delta f_{220}^+(\chi) = M\Delta\text{Re}\,\omega_{220}^+ / \omega_R$. -/
def kerr220FracFreqPlus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωR : ℝ) : ℝ :=
  kerr220PlusRe S R κ χ / ωR

/-- Fractional `220` $-$-parity ringdown frequency shift $\delta f_{220}^-(\chi) = M\Delta\text{Re}\,\omega_{220}^- / \omega_R$. -/
def kerr220FracFreqMinus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωR : ℝ) : ℝ :=
  kerr220MinusRe S R κ χ / ωR

/-- Fractional `220` $+$-parity damping-time shift $\delta\tau_{220}^+(\chi) = -M\Delta\text{Im}\,\omega_{220}^+ / \omega_I$. -/
def kerr220FracTauPlus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωI : ℝ) : ℝ :=
  -(kerr220PlusIm S R κ χ) / ωI

/-- Fractional `220` $-$-parity damping-time shift $\delta\tau_{220}^-(\chi) = -M\Delta\text{Im}\,\omega_{220}^- / \omega_I$. -/
def kerr220FracTauMinus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωI : ℝ) : ℝ :=
  -(kerr220MinusIm S R κ χ) / ωI

/-- First-overtone (`221`) $+$-parity real frequency shift $M\Delta\text{Re}\,\omega_{221}^+(\chi)$. -/
def kerr221PlusRe {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Plus221Re χ + kerrCouplingU R κ S.c2_R4 * q2Plus221Re χ

/-- First-overtone (`221`) $+$-parity imaginary frequency shift $M\Delta\text{Im}\,\omega_{221}^+(\chi)$. -/
def kerr221PlusIm {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Plus221Im χ + kerrCouplingU R κ S.c2_R4 * q2Plus221Im χ

/-- First-overtone (`221`) $-$-parity real frequency shift $M\Delta\text{Re}\,\omega_{221}^-(\chi)$. -/
def kerr221MinusRe {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Minus221Re χ + kerrCouplingU R κ S.c2_R4 * q2Minus221Re χ

/-- First-overtone (`221`) $-$-parity imaginary frequency shift $M\Delta\text{Im}\,\omega_{221}^-(\chi)$. -/
def kerr221MinusIm {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * q1Minus221Im χ + kerrCouplingU R κ S.c2_R4 * q2Minus221Im χ

/-- First-overtone (`221`) isospectrality real-frequency splitting. -/
def kerr221SplitRe {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * split221A0 χ + kerrCouplingU R κ S.c2_R4 * split221B0 χ

/-- First-overtone (`221`) isospectrality imaginary-frequency splitting. -/
def kerr221SplitIm {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) : ℝ :=
  kerrCouplingU R κ S.c1_R4 * split221A1 χ + kerrCouplingU R κ S.c2_R4 * split221B1 χ

/-- Fractional `221` $+$-parity ringdown frequency shift $\delta f_{221}^+(\chi)$. -/
def kerr221FracFreqPlus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωR : ℝ) : ℝ :=
  kerr221PlusRe S R κ χ / ωR

/-- Fractional `221` $-$-parity ringdown frequency shift $\delta f_{221}^-(\chi)$. -/
def kerr221FracFreqMinus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωR : ℝ) : ℝ :=
  kerr221MinusRe S R κ χ / ωR

/-- Fractional `221` $+$-parity damping-time shift $\delta\tau_{221}^+(\chi)$. -/
def kerr221FracTauPlus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωI : ℝ) : ℝ :=
  -(kerr221PlusIm S R κ χ) / ωI

/-- Fractional `221` $-$-parity damping-time shift $\delta\tau_{221}^-(\chi)$. -/
def kerr221FracTauMinus {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ ωI : ℝ) : ℝ :=
  -(kerr221MinusIm S R κ χ) / ωI

lemma kerr220Split_eq_sub {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) :
    kerr220SplitRe S R κ χ = kerr220PlusRe S R κ χ - kerr220MinusRe S R κ χ ∧
    kerr220SplitIm S R κ χ = kerr220PlusIm S R κ χ - kerr220MinusIm S R κ χ := by
  have h := split220_eq_plus_sub_minus χ
  unfold kerr220SplitRe kerr220SplitIm kerr220PlusRe kerr220PlusIm kerr220MinusRe kerr220MinusIm
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact ⟨by ring, by ring⟩

lemma kerr221Split_eq_sub {M : ℝ} (S : Gravity4DSpectrum M) (R κ χ : ℝ) :
    kerr221SplitRe S R κ χ = kerr221PlusRe S R κ χ - kerr221MinusRe S R κ χ ∧
    kerr221SplitIm S R κ χ = kerr221PlusIm S R κ χ - kerr221MinusIm S R κ χ := by
  have h := split221_eq_plus_sub_minus χ
  unfold kerr221SplitRe kerr221SplitIm kerr221PlusRe kerr221PlusIm kerr221MinusRe kerr221MinusIm
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact ⟨by ring, by ring⟩

/-! #### Master Continuous-Spin Causal Wedge & Contrapositive Falsification Theorems (All 8 Maps) -/

/-- **Spinning-Kerr Causal Wedge Certificate (`220_split`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `220_split` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_220_split {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det220Split χ * det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ∧
    0 ≤ det220Split χ * det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220Split_eq χ]
  unfold kerr220SplitRe kerr220SplitIm
  have h := causal_cone_2d_forward
    (a0 := split220A0 χ) (a1 := split220A1 χ) (b0 := split220B0 χ) (b1 := split220B1 χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`220_split`)**: violating either causal wedge
inequality for `220_split` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_220_split {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det220Split χ * det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) < 0 ∨
       det220Split χ * det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) < 0) := by
  have h := kerr_causal_wedge_220_split S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`220_frequency_pair`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `220_frequency_pair` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_220_frequency_pair {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det220FreqPair χ * det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
    0 ≤ det220FreqPair χ * det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220FreqPair_eq χ]
  unfold kerr220PlusRe kerr220MinusRe
  have h := causal_cone_2d_forward
    (a0 := q1Plus220Re χ) (a1 := q1Minus220Re χ) (b0 := q2Plus220Re χ) (b1 := q2Minus220Re χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`220_frequency_pair`)**: violating either causal wedge
inequality for `220_frequency_pair` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_220_frequency_pair {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det220FreqPair χ * det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) < 0 ∨
       det220FreqPair χ * det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ) < 0) := by
  have h := kerr_causal_wedge_220_frequency_pair S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`220_plus`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `220_plus` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_220_plus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det220Plus χ * det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ∧
    0 ≤ det220Plus χ * det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220Plus_eq χ]
  unfold kerr220PlusRe kerr220PlusIm
  have h := causal_cone_2d_forward
    (a0 := q1Plus220Re χ) (a1 := q1Plus220Im χ) (b0 := q2Plus220Re χ) (b1 := q2Plus220Im χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`220_plus`)**: violating either causal wedge
inequality for `220_plus` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_220_plus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det220Plus χ * det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) < 0 ∨
       det220Plus χ * det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ) < 0) := by
  have h := kerr_causal_wedge_220_plus S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`220_minus`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `220_minus` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_220_minus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det220Minus χ * det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ∧
    0 ≤ det220Minus χ * det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220Minus_eq χ]
  unfold kerr220MinusRe kerr220MinusIm
  have h := causal_cone_2d_forward
    (a0 := q1Minus220Re χ) (a1 := q1Minus220Im χ) (b0 := q2Minus220Re χ) (b1 := q2Minus220Im χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`220_minus`)**: violating either causal wedge
inequality for `220_minus` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_220_minus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det220Minus χ * det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) < 0 ∨
       det220Minus χ * det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) < 0) := by
  have h := kerr_causal_wedge_220_minus S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`221_split`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `221_split` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_221_split {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det221Split χ * det2 (split221A0 χ) (split221A1 χ) (kerr221SplitRe S R κ χ) (kerr221SplitIm S R κ χ) ∧
    0 ≤ det221Split χ * det2 (kerr221SplitRe S R κ χ) (kerr221SplitIm S R κ χ) (split221B0 χ) (split221B1 χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det221Split_eq χ]
  unfold kerr221SplitRe kerr221SplitIm
  have h := causal_cone_2d_forward
    (a0 := split221A0 χ) (a1 := split221A1 χ) (b0 := split221B0 χ) (b1 := split221B1 χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`221_split`)**: violating either causal wedge
inequality for `221_split` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_221_split {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det221Split χ * det2 (split221A0 χ) (split221A1 χ) (kerr221SplitRe S R κ χ) (kerr221SplitIm S R κ χ) < 0 ∨
       det221Split χ * det2 (kerr221SplitRe S R κ χ) (kerr221SplitIm S R κ χ) (split221B0 χ) (split221B1 χ) < 0) := by
  have h := kerr_causal_wedge_221_split S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`221_frequency_pair`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `221_frequency_pair` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_221_frequency_pair {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det221FreqPair χ * det2 (q1Plus221Re χ) (q1Minus221Re χ) (kerr221PlusRe S R κ χ) (kerr221MinusRe S R κ χ) ∧
    0 ≤ det221FreqPair χ * det2 (kerr221PlusRe S R κ χ) (kerr221MinusRe S R κ χ) (q2Plus221Re χ) (q2Minus221Re χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det221FreqPair_eq χ]
  unfold kerr221PlusRe kerr221MinusRe
  have h := causal_cone_2d_forward
    (a0 := q1Plus221Re χ) (a1 := q1Minus221Re χ) (b0 := q2Plus221Re χ) (b1 := q2Minus221Re χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`221_frequency_pair`)**: violating either causal wedge
inequality for `221_frequency_pair` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_221_frequency_pair {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det221FreqPair χ * det2 (q1Plus221Re χ) (q1Minus221Re χ) (kerr221PlusRe S R κ χ) (kerr221MinusRe S R κ χ) < 0 ∨
       det221FreqPair χ * det2 (kerr221PlusRe S R κ χ) (kerr221MinusRe S R κ χ) (q2Plus221Re χ) (q2Minus221Re χ) < 0) := by
  have h := kerr_causal_wedge_221_frequency_pair S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`221_plus`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `221_plus` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_221_plus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det221Plus χ * det2 (q1Plus221Re χ) (q1Plus221Im χ) (kerr221PlusRe S R κ χ) (kerr221PlusIm S R κ χ) ∧
    0 ≤ det221Plus χ * det2 (kerr221PlusRe S R κ χ) (kerr221PlusIm S R κ χ) (q2Plus221Re χ) (q2Plus221Im χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det221Plus_eq χ]
  unfold kerr221PlusRe kerr221PlusIm
  have h := causal_cone_2d_forward
    (a0 := q1Plus221Re χ) (a1 := q1Plus221Im χ) (b0 := q2Plus221Re χ) (b1 := q2Plus221Im χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`221_plus`)**: violating either causal wedge
inequality for `221_plus` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_221_plus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det221Plus χ * det2 (q1Plus221Re χ) (q1Plus221Im χ) (kerr221PlusRe S R κ χ) (kerr221PlusIm S R κ χ) < 0 ∨
       det221Plus χ * det2 (kerr221PlusRe S R κ χ) (kerr221PlusIm S R κ χ) (q2Plus221Re χ) (q2Plus221Im χ) < 0) := by
  have h := kerr_causal_wedge_221_plus S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Spinning-Kerr Causal Wedge Certificate (`221_minus`)**:
For ANY causal 4D non-supersymmetric UV completion `S : Gravity4DSpectrum M`, ANY Kerr black-hole
mass radius $R > 0$, ANY normalization $\kappa > 0$, and ANY spin $\chi \in \mathbb{R}$,
the `221_minus` response vector lies in the exact polynomial causal wedge. -/
theorem kerr_causal_wedge_221_minus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    0 ≤ det221Minus χ * det2 (q1Minus221Re χ) (q1Minus221Im χ) (kerr221MinusRe S R κ χ) (kerr221MinusIm S R κ χ) ∧
    0 ≤ det221Minus χ * det2 (kerr221MinusRe S R κ χ) (kerr221MinusIm S R κ χ) (q2Minus221Re χ) (q2Minus221Im χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det221Minus_eq χ]
  unfold kerr221MinusRe kerr221MinusIm
  have h := causal_cone_2d_forward
    (a0 := q1Minus221Re χ) (a1 := q1Minus221Im χ) (b0 := q2Minus221Re χ) (b1 := q2Minus221Im χ) hu1 hu2
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Contrapositive Falsification Certificate (`221_minus`)**: violating either causal wedge
inequality for `221_minus` mathematically falsifies every causal 4D pure-$R^4$ UV completion `S`. -/
theorem kerr_falsify_221_minus {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) :
    ¬ (det221Minus χ * det2 (q1Minus221Re χ) (q1Minus221Im χ) (kerr221MinusRe S R κ χ) (kerr221MinusIm S R κ χ) < 0 ∨
       det221Minus χ * det2 (kerr221MinusRe S R κ χ) (kerr221MinusIm S R κ χ) (q2Minus221Re χ) (q2Minus221Im χ) < 0) := by
  have h := kerr_causal_wedge_221_minus S hR hκ χ
  rintro (h1 | h2) <;> linarith [h.1, h.2]

/-- **Fractional Frequency-Pair Causal Wedge (`220_frequency_pair`)**:
For ANY positive GR Kerr frequency $\omega_R = \text{Re}(M\omega_{220}^{\text{GR}}(\chi)) > 0$,
the fractional frequency pair $(\delta f_{220}^+(\chi), \delta f_{220}^-(\chi))$ obeys the exact
homogeneous causal wedge inequalities. -/
theorem kerr_causal_wedge_220_frac_frequency_pair {M R κ ωR : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) (hω : 0 < ωR) :
    0 ≤ det220FreqPair χ * det2 (q1Plus220Re χ) (q1Minus220Re χ)
          (kerr220FracFreqPlus S R κ χ ωR) (kerr220FracFreqMinus S R κ χ ωR) ∧
    0 ≤ det220FreqPair χ * det2 (kerr220FracFreqPlus S R κ χ ωR)
          (kerr220FracFreqMinus S R κ χ ωR) (q2Plus220Re χ) (q2Minus220Re χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220FreqPair_eq χ]
  unfold kerr220FracFreqPlus kerr220FracFreqMinus kerr220PlusRe kerr220MinusRe
  exact causal_cone_fractional_pair
    (a0 := q1Plus220Re χ) (a1 := q1Minus220Re χ)
    (b0 := q2Plus220Re χ) (b1 := q2Minus220Re χ) hu1 hu2 hω

/-- **Fractional Frequency-Pair Causal Wedge (`221_frequency_pair`)**:
Same homogeneous causal wedge theorem for the first overtone $(\delta f_{221}^+, \delta f_{221}^-)$. -/
theorem kerr_causal_wedge_221_frac_frequency_pair {M R κ ωR : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) (hω : 0 < ωR) :
    0 ≤ det221FreqPair χ * det2 (q1Plus221Re χ) (q1Minus221Re χ)
          (kerr221FracFreqPlus S R κ χ ωR) (kerr221FracFreqMinus S R κ χ ωR) ∧
    0 ≤ det221FreqPair χ * det2 (kerr221FracFreqPlus S R κ χ ωR)
          (kerr221FracFreqMinus S R κ χ ωR) (q2Plus221Re χ) (q2Minus221Re χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det221FreqPair_eq χ]
  unfold kerr221FracFreqPlus kerr221FracFreqMinus kerr221PlusRe kerr221MinusRe
  exact causal_cone_fractional_pair
    (a0 := q1Plus221Re χ) (a1 := q1Minus221Re χ)
    (b0 := q2Plus221Re χ) (b1 := q2Minus221Re χ) hu1 hu2 hω

/-- **Fractional $(\delta f_{220}^+, \delta\tau_{220}^+)$ Causal Wedge (`220_plus`)**:
Translates the $+$-parity causal wedge directly into LIGO/LVK fractional frequency and damping-time
deviations $(\delta f_{220}^+, \delta\tau_{220}^+)$ for any GR QNM $(\omega_R > 0, \omega_I < 0)$. -/
theorem kerr_causal_wedge_220_plus_frac_freq_tau {M R κ ωR ωI : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) (hωR : 0 < ωR) (hωI : ωI < 0) :
    let df := kerr220FracFreqPlus S R κ χ ωR
    let dtau := kerr220FracTauPlus S R κ χ ωI
    0 ≤ det220Plus χ * (q1Plus220Re χ * ((-ωI) * dtau) - q1Plus220Im χ * (ωR * df)) ∧
    0 ≤ det220Plus χ * ((ωR * df) * q2Plus220Im χ - ((-ωI) * dtau) * q2Plus220Re χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220Plus_eq χ]
  unfold kerr220FracFreqPlus kerr220FracTauPlus kerr220PlusRe kerr220PlusIm
  exact causal_cone_freq_damping_general
    (a0 := q1Plus220Re χ) (a1 := q1Plus220Im χ)
    (b0 := q2Plus220Re χ) (b1 := q2Plus220Im χ) hu1 hu2 hωR hωI

/-- **Fractional $(\delta f_{220}^-, \delta\tau_{220}^-)$ Causal Wedge (`220_minus`)**:
Translates the $-$-parity causal wedge directly into fractional frequency and damping-time
deviations $(\delta f_{220}^-, \delta\tau_{220}^-)$ for any GR QNM $(\omega_R > 0, \omega_I < 0)$. -/
theorem kerr_causal_wedge_220_minus_frac_freq_tau {M R κ ωR ωI : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (χ : ℝ) (hωR : 0 < ωR) (hωI : ωI < 0) :
    let df := kerr220FracFreqMinus S R κ χ ωR
    let dtau := kerr220FracTauMinus S R κ χ ωI
    0 ≤ det220Minus χ * (q1Minus220Re χ * ((-ωI) * dtau) - q1Minus220Im χ * (ωR * df)) ∧
    0 ≤ det220Minus χ * ((ωR * df) * q2Minus220Im χ - ((-ωI) * dtau) * q2Minus220Re χ) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  rw [← det220Minus_eq χ]
  unfold kerr220FracFreqMinus kerr220FracTauMinus kerr220MinusRe kerr220MinusIm
  exact causal_cone_freq_damping_general
    (a0 := q1Minus220Re χ) (a1 := q1Minus220Im χ)
    (b0 := q2Minus220Re χ) (b1 := q2Minus220Im χ) hu1 hu2 hωR hωI

/-! #### Explicit Physical Kerr Spin-Point Determinant Sign Certificates & Non-Degenerate Wedges
Covering $\chi \in \{0, 0.3, 0.5, 0.6784\;[\text{GW250114}], 0.68, 0.8, 0.9, 0.99\}$ -/

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.3$. -/
theorem kerr_det_signs_220_spin_03 :
    det220Split (3 / 10 : ℝ) < 0 ∧
    0 < det220FreqPair (3 / 10 : ℝ) ∧
    det220Plus (3 / 10 : ℝ) < 0 ∧
    0 < det220Minus (3 / 10 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.3$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 3 / 10$. -/
theorem kerr_spin_03_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (3 / 10 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ) ≤ 0) ∧
    (0 ≤ det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ∧
     0 ≤ det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ)) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_03
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.5$. -/
theorem kerr_det_signs_220_spin_05 :
    det220Split (1 / 2 : ℝ) < 0 ∧
    0 < det220FreqPair (1 / 2 : ℝ) ∧
    0 < det220Plus (1 / 2 : ℝ) ∧
    det220Minus (1 / 2 : ℝ) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.5$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 1 / 2$. -/
theorem kerr_spin_05_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (1 / 2 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ)) ∧
    (det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) ≤ 0) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_05
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.6784 (GW250114 median)$. -/
theorem kerr_det_signs_220_spin_gw250114_median :
    det220Split (424 / 625 : ℝ) < 0 ∧
    0 < det220FreqPair (424 / 625 : ℝ) ∧
    0 < det220Plus (424 / 625 : ℝ) ∧
    det220Minus (424 / 625 : ℝ) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.6784 (GW250114 median)$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 424 / 625$. -/
theorem kerr_spin_gw250114_median_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (424 / 625 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ)) ∧
    (det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) ≤ 0) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_gw250114_median
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.68 (GW250114 benchmark)$. -/
theorem kerr_det_signs_220_spin_068 :
    det220Split (17 / 25 : ℝ) < 0 ∧
    0 < det220FreqPair (17 / 25 : ℝ) ∧
    0 < det220Plus (17 / 25 : ℝ) ∧
    det220Minus (17 / 25 : ℝ) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.68 (GW250114 benchmark)$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 17 / 25$. -/
theorem kerr_spin_068_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (17 / 25 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ)) ∧
    (det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) ≤ 0) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_068
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.8$. -/
theorem kerr_det_signs_220_spin_08 :
    det220Split (4 / 5 : ℝ) < 0 ∧
    0 < det220FreqPair (4 / 5 : ℝ) ∧
    0 < det220Plus (4 / 5 : ℝ) ∧
    det220Minus (4 / 5 : ℝ) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.8$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 4 / 5$. -/
theorem kerr_spin_08_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (4 / 5 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ)) ∧
    (det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) ≤ 0) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_08
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.9$. -/
theorem kerr_det_signs_220_spin_09 :
    det220Split (9 / 10 : ℝ) < 0 ∧
    0 < det220FreqPair (9 / 10 : ℝ) ∧
    det220Plus (9 / 10 : ℝ) < 0 ∧
    0 < det220Minus (9 / 10 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.9$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 9 / 10$. -/
theorem kerr_spin_09_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (9 / 10 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ) ≤ 0) ∧
    (0 ≤ det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ∧
     0 ≤ det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ)) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_09
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2

/-- Exact non-vanishing determinant signs of all four `220` causal maps at Kerr spin $\chi = 0.99 (formal extrapolation)$. -/
theorem kerr_det_signs_220_spin_099 :
    det220Split (99 / 100 : ℝ) < 0 ∧
    0 < det220FreqPair (99 / 100 : ℝ) ∧
    det220Plus (99 / 100 : ℝ) < 0 ∧
    0 < det220Minus (99 / 100 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold det220Split; norm_num
  · unfold det220FreqPair; norm_num
  · unfold det220Plus; norm_num
  · unfold det220Minus; norm_num

/-- **Exact Non-Degenerate Spinning-Kerr Causal Wedges at $\chi = 0.99 (formal extrapolation)$**:
For ANY `S : Gravity4DSpectrum M`, $R > 0$, $\kappa > 0$, gives the simplified un-multiplied
causal half-plane inequalities for ALL FOUR `220` observable maps (`220_split`, `220_frequency_pair`,
`220_plus`, `220_minus`) at $\chi = 99 / 100$. -/
theorem kerr_spin_099_causal_wedges {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    let χ : ℝ := (99 / 100 : ℝ)
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ) ≤ 0) ∧
    (0 ≤ det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ∧
     0 ≤ det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ)) := by
  intro χ
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hs := kerr_det_signs_220_spin_099
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := hs.1; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.1; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := hs.2.2.1; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := hs.2.2.2; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2

/-! ### Part IV: All 4 Exact Continuous-Spin Bernstein Interval Theorems on $\chi \in [1/2, 4/5]$
### (Covering GW250114 $\chi = 0.6784$ and the Entire LVK BBH Merger Band!) -/

/-! #### Exact Bernstein Polynomial Representations on $t = (\chi - 1/2) / (3/10) \in [0, 1]$ -/

/-- Exact Bernstein polynomial for `quartic_1_plus_220` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$) from `phase8_kerr_lean_certs.json`. -/
def bernQ1Plus220Re (t : ℝ) : ℝ :=
    (-164788759 / 163840000 : ℝ) * (1 - t) ^ 15 +
    (-5413349743 / 5120000000 : ℝ) * (15 : ℝ) * t * (1 - t) ^ 14 +
    (-996076497 / 896000000 : ℝ) * (105 : ℝ) * t ^ 2 * (1 - t) ^ 13 +
    (-2725300915717 / 2329600000000 : ℝ) * (455 : ℝ) * t ^ 3 * (1 - t) ^ 12 +
    (-1795241996459 / 1456000000000 : ℝ) * (1365 : ℝ) * t ^ 4 * (1 - t) ^ 11 +
    (-20864817981027 / 16016000000000 : ℝ) * (3003 : ℝ) * t ^ 5 * (1 - t) ^ 10 +
    (-15802523604409 / 11440000000000 : ℝ) * (5005 : ℝ) * t ^ 6 * (1 - t) ^ 9 +
    (-4047391574113 / 2750000000000 : ℝ) * (6435 : ℝ) * t ^ 7 * (1 - t) ^ 8 +
    (-141047350179 / 89375000000 : ℝ) * (6435 : ℝ) * t ^ 8 * (1 - t) ^ 7 +
    (-1334182885196569 / 782031250000000 : ℝ) * (5005 : ℝ) * t ^ 9 * (1 - t) ^ 6 +
    (-448331133273887 / 240625000000000 : ℝ) * (3003 : ℝ) * t ^ 10 * (1 - t) ^ 5 +
    (-3662092826306553 / 1777343750000000 : ℝ) * (1365 : ℝ) * t ^ 11 * (1 - t) ^ 4 +
    (-1284804174298759 / 555419921875000 : ℝ) * (455 : ℝ) * t ^ 12 * (1 - t) ^ 3 +
    (-225925886988463 / 85449218750000 : ℝ) * (105 : ℝ) * t ^ 13 * (1 - t) ^ 2 +
    (-4708706934537 / 1525878906250 : ℝ) * (15 : ℝ) * t ^ 14 * (1 - t) +
    (-9006014990047 / 2441406250000 : ℝ) * t ^ 15

/-- **Exact Bernstein Polynomial Identity (`quartic_1_plus_220`)**:
For ALL $t \in \mathbb{R}$, $\text{q1Plus220Re}(1/2 + (3/10)\,t) = \text{bernQ1Plus220Re}(t)$. -/
theorem q1Plus220Re_eq_bernstein (t : ℝ) :
    q1Plus220Re ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernQ1Plus220Re t := by
  unfold q1Plus220Re bernQ1Plus220Re
  ring

/-- **Continuous-Spin Strict Negativity Theorem (`quartic_1_plus_220` on $\chi \in [1/2, 4/5]$)**:
For EVERY real Kerr spin $\chi \in [1/2, 4/5]$, the response coefficient `q1Plus220Re` obeys the
sharp uniform upper bound $\text{q1Plus220Re}(\chi) \le -164788759/163840000 < 0$. -/
theorem q1Plus220Re_neg_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    q1Plus220Re χ ≤ (-164788759 / 163840000 : ℝ) ∧ q1Plus220Re χ < 0 := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, q1Plus220Re_eq_bernstein t]
  have hdiff : (-164788759 / 163840000 : ℝ) - bernQ1Plus220Re t =
      (1054804097 / 20480000000 : ℝ) * (15 : ℝ) * t * (1 - t) ^ 14 +
      (3036415079 / 28672000000 : ℝ) * (105 : ℝ) * t ^ 2 * (1 - t) ^ 13 +
      (1528842994743 / 9318400000000 : ℝ) * (455 : ℝ) * t ^ 3 * (1 - t) ^ 12 +
      (10585940546063 / 46592000000000 : ℝ) * (1365 : ℝ) * t ^ 4 * (1 - t) ^ 11 +
      (152194338645989 / 512512000000000 : ℝ) * (3003 : ℝ) * t ^ 5 * (1 - t) ^ 10 +
      (137480871950463 / 366080000000000 : ℝ) * (5005 : ℝ) * t ^ 6 * (1 - t) ^ 9 +
      (328055544144803 / 704000000000000 : ℝ) * (6435 : ℝ) * t ^ 7 * (1 - t) ^ 8 +
      (209530062942559 / 366080000000000 : ℝ) * (6435 : ℝ) * t ^ 8 * (1 - t) ^ 7 +
      (1121532059048588937 / 1601600000000000000 : ℝ) * (5005 : ℝ) * t ^ 9 * (1 - t) ^ 6 +
      (105632117941308269 / 123200000000000000 : ℝ) * (3003 : ℝ) * t ^ 10 * (1 - t) ^ 5 +
      (3838887722289492419 / 3640000000000000000 : ℝ) * (1365 : ℝ) * t ^ 11 * (1 - t) ^ 4 +
      (23795071253490094287 / 18200000000000000000 : ℝ) * (455 : ℝ) * t ^ 12 * (1 - t) ^ 3 +
      (2293462660885774667 / 1400000000000000000 : ℝ) * (105 : ℝ) * t ^ 13 * (1 - t) ^ 2 +
      (416021482247461789 / 200000000000000000 : ℝ) * (15 : ℝ) * t ^ 14 * (1 - t) +
      (107322918981695673 / 40000000000000000 : ℝ) * t ^ 15 := by
    unfold bernQ1Plus220Re
    ring
  have hnn : 0 ≤ (-164788759 / 163840000 : ℝ) - bernQ1Plus220Re t := by
    rw [hdiff]
    positivity
  have hle : bernQ1Plus220Re t ≤ (-164788759 / 163840000 : ℝ) := by linarith
  exact ⟨hle, by linarith⟩

/-- Exact Bernstein polynomial for `quartic_1_minus_220` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$) from `phase8_kerr_lean_certs.json`. -/
def bernQ1Minus220Re (t : ℝ) : ℝ :=
    (-189931183 / 2048000000 : ℝ) * (1 - t) ^ 13 +
    (-810765019 / 6656000000 : ℝ) * (13 : ℝ) * t * (1 - t) ^ 12 +
    (-10671218689 / 66560000000 : ℝ) * (78 : ℝ) * t ^ 2 * (1 - t) ^ 11 +
    (-769455597589 / 3660800000000 : ℝ) * (286 : ℝ) * t ^ 3 * (1 - t) ^ 10 +
    (-6260420527897 / 22880000000000 : ℝ) * (715 : ℝ) * t ^ 4 * (1 - t) ^ 9 +
    (-404101981169 / 1144000000000 : ℝ) * (1287 : ℝ) * t ^ 5 * (1 - t) ^ 8 +
    (-51725997735557 / 114400000000000 : ℝ) * (1716 : ℝ) * t ^ 6 * (1 - t) ^ 7 +
    (-164198186648519 / 286000000000000 : ℝ) * (1716 : ℝ) * t ^ 7 * (1 - t) ^ 6 +
    (-64684669985203 / 89375000000000 : ℝ) * (1287 : ℝ) * t ^ 8 * (1 - t) ^ 5 +
    (-506506137788197 / 558593750000000 : ℝ) * (715 : ℝ) * t ^ 9 * (1 - t) ^ 4 +
    (-1262858400740699 / 1117187500000000 : ℝ) * (286 : ℝ) * t ^ 10 * (1 - t) ^ 3 +
    (-356480723420851 / 253906250000000 : ℝ) * (78 : ℝ) * t ^ 11 * (1 - t) ^ 2 +
    (-1104316482422839 / 634765625000000 : ℝ) * (13 : ℝ) * t ^ 12 * (1 - t) +
    (-525818958663989 / 244140625000000 : ℝ) * t ^ 13

/-- **Exact Bernstein Polynomial Identity (`quartic_1_minus_220`)**:
For ALL $t \in \mathbb{R}$, $\text{q1Minus220Re}(1/2 + (3/10)\,t) = \text{bernQ1Minus220Re}(t)$. -/
theorem q1Minus220Re_eq_bernstein (t : ℝ) :
    q1Minus220Re ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernQ1Minus220Re t := by
  unfold q1Minus220Re bernQ1Minus220Re
  ring

/-- **Continuous-Spin Strict Negativity Theorem (`quartic_1_minus_220` on $\chi \in [1/2, 4/5]$)**:
For EVERY real Kerr spin $\chi \in [1/2, 4/5]$, the response coefficient `q1Minus220Re` obeys the
sharp uniform upper bound $\text{q1Minus220Re}(\chi) \le -189931183/2048000000 < 0$. -/
theorem q1Minus220Re_neg_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    q1Minus220Re χ ≤ (-189931183 / 2048000000 : ℝ) ∧ q1Minus220Re χ < 0 := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, q1Minus220Re_eq_bernstein t]
  have hdiff : (-189931183 / 2048000000 : ℝ) - bernQ1Minus220Re t =
      (773954697 / 26624000000 : ℝ) * (13 : ℝ) * t * (1 - t) ^ 12 +
      (8996910483 / 133120000000 : ℝ) * (78 : ℝ) * t ^ 2 * (1 - t) ^ 11 +
      (859907215953 / 7321600000000 : ℝ) * (286 : ℝ) * t ^ 3 * (1 - t) ^ 10 +
      (33108264742551 / 183040000000000 : ℝ) * (715 : ℝ) * t ^ 4 * (1 - t) ^ 9 +
      (9536243501283 / 36608000000000 : ℝ) * (1287 : ℝ) * t ^ 5 * (1 - t) ^ 8 +
      (328932484481331 / 915200000000000 : ℝ) * (1716 : ℝ) * t ^ 6 * (1 - t) ^ 7 +
      (2202793499360679 / 4576000000000000 : ℝ) * (1716 : ℝ) * t ^ 7 * (1 - t) ^ 6 +
      (14437388081133843 / 22880000000000000 : ℝ) * (1287 : ℝ) * t ^ 8 * (1 - t) ^ 5 +
      (465615099218160603 / 572000000000000000 : ℝ) * (715 : ℝ) * t ^ 9 * (1 - t) ^ 4 +
      (593536315302284763 / 572000000000000000 : ℝ) * (286 : ℝ) * t ^ 10 * (1 - t) ^ 3 +
      (340923903566154549 / 260000000000000000 : ℝ) * (78 : ℝ) * t ^ 11 * (1 - t) ^ 2 +
      (2141078369917989897 / 1300000000000000000 : ℝ) * (13 : ℝ) * t ^ 12 * (1 - t) +
      (1030507309619240097 / 500000000000000000 : ℝ) * t ^ 13 := by
    unfold bernQ1Minus220Re
    ring
  have hnn : 0 ≤ (-189931183 / 2048000000 : ℝ) - bernQ1Minus220Re t := by
    rw [hdiff]
    positivity
  have hle : bernQ1Minus220Re t ≤ (-189931183 / 2048000000 : ℝ) := by linarith
  exact ⟨hle, by linarith⟩

/-- Exact Bernstein polynomial for `quartic_2_plus_220` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$) from `phase8_kerr_lean_certs.json`. -/
def bernQ2Plus220Re (t : ℝ) : ℝ :=
    (-463822027 / 2048000000 : ℝ) * (1 - t) ^ 14 +
    (-323519381 / 1120000000 : ℝ) * (14 : ℝ) * t * (1 - t) ^ 13 +
    (-846701254067 / 2329600000000 : ℝ) * (91 : ℝ) * t ^ 2 * (1 - t) ^ 12 +
    (-21064087820947 / 46592000000000 : ℝ) * (364 : ℝ) * t ^ 3 * (1 - t) ^ 11 +
    (-19143251 / 34375000 : ℝ) * (1001 : ℝ) * t ^ 4 * (1 - t) ^ 10 +
    (-24904833097 / 36608000000 : ℝ) * (2002 : ℝ) * t ^ 5 * (1 - t) ^ 9 +
    (-20652543504961 / 25025000000000 : ℝ) * (3003 : ℝ) * t ^ 6 * (1 - t) ^ 8 +
    (-323486884757 / 325000000000 : ℝ) * (3432 : ℝ) * t ^ 7 * (1 - t) ^ 7 +
    (-747572316133303 / 625625000000000 : ℝ) * (3003 : ℝ) * t ^ 8 * (1 - t) ^ 6 +
    (-8943903702310783 / 6256250000000000 : ℝ) * (2002 : ℝ) * t ^ 9 * (1 - t) ^ 5 +
    (-5338519829988623 / 3128125000000000 : ℝ) * (1001 : ℝ) * t ^ 10 * (1 - t) ^ 4 +
    (-11577558143795009 / 5687500000000000 : ℝ) * (364 : ℝ) * t ^ 11 * (1 - t) ^ 3 +
    (-2159114577001877 / 888671875000000 : ℝ) * (91 : ℝ) * t ^ 12 * (1 - t) ^ 2 +
    (-24835807827853 / 8544921875000 : ℝ) * (14 : ℝ) * t ^ 13 * (1 - t) +
    (-13318657716086 / 3814697265625 : ℝ) * t ^ 14

/-- **Exact Bernstein Polynomial Identity (`quartic_2_plus_220`)**:
For ALL $t \in \mathbb{R}$, $\text{q2Plus220Re}(1/2 + (3/10)\,t) = \text{bernQ2Plus220Re}(t)$. -/
theorem q2Plus220Re_eq_bernstein (t : ℝ) :
    q2Plus220Re ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernQ2Plus220Re t := by
  unfold q2Plus220Re bernQ2Plus220Re
  ring

/-- **Continuous-Spin Strict Negativity Theorem (`quartic_2_plus_220` on $\chi \in [1/2, 4/5]$)**:
For EVERY real Kerr spin $\chi \in [1/2, 4/5]$, the response coefficient `q2Plus220Re` obeys the
sharp uniform upper bound $\text{q2Plus220Re}(\chi) \le -463822027/2048000000 < 0$. -/
theorem q2Plus220Re_neg_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    q2Plus220Re χ ≤ (-463822027 / 2048000000 : ℝ) ∧ q2Plus220Re χ < 0 := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, q2Plus220Re_eq_bernstein t]
  have hdiff : (-463822027 / 2048000000 : ℝ) - bernQ2Plus220Re t =
      (4471469439 / 71680000000 : ℝ) * (14 : ℝ) * t * (1 - t) ^ 13 +
      (638207396709 / 4659200000000 : ℝ) * (91 : ℝ) * t ^ 2 * (1 - t) ^ 12 +
      (10512136706697 / 46592000000000 : ℝ) * (364 : ℝ) * t ^ 3 * (1 - t) ^ 11 +
      (186091966959 / 563200000000 : ℝ) * (1001 : ℝ) * t ^ 4 * (1 - t) ^ 10 +
      (26582422983 / 58572800000 : ℝ) * (2002 : ℝ) * t ^ 5 * (1 - t) ^ 9 +
      (3836157859060641 / 6406400000000000 : ℝ) * (3003 : ℝ) * t ^ 6 * (1 - t) ^ 8 +
      (63969872650917 / 83200000000000 : ℝ) * (3432 : ℝ) * t ^ 7 * (1 - t) ^ 7 +
      (155106180974891193 / 160160000000000000 : ℝ) * (3003 : ℝ) * t ^ 8 * (1 - t) ^ 6 +
      (963458014119608349 / 800800000000000000 : ℝ) * (2002 : ℝ) * t ^ 9 * (1 - t) ^ 5 +
      (1185299416700915613 / 800800000000000000 : ℝ) * (1001 : ℝ) * t ^ 10 * (1 - t) ^ 4 +
      (658526603122802451 / 364000000000000000 : ℝ) * (364 : ℝ) * t ^ 11 * (1 - t) ^ 3 +
      (4009681063299453471 / 1820000000000000000 : ℝ) * (91 : ℝ) * t ^ 12 * (1 - t) ^ 2 +
      (375203291574590427 / 140000000000000000 : ℝ) * (14 : ℝ) * t ^ 13 * (1 - t) +
      (1632465304602277317 / 500000000000000000 : ℝ) * t ^ 14 := by
    unfold bernQ2Plus220Re
    ring
  have hnn : 0 ≤ (-463822027 / 2048000000 : ℝ) - bernQ2Plus220Re t := by
    rw [hdiff]
    positivity
  have hle : bernQ2Plus220Re t ≤ (-463822027 / 2048000000 : ℝ) := by linarith
  exact ⟨hle, by linarith⟩

/-- Exact Bernstein polynomial for `quartic_2_minus_220` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$) from `phase8_kerr_lean_certs.json`. -/
def bernQ2Minus220Re (t : ℝ) : ℝ :=
    (-532798489 / 512000000 : ℝ) * (1 - t) ^ 11 +
    (-15697291133 / 14080000000 : ℝ) * (11 : ℝ) * t * (1 - t) ^ 10 +
    (-38153170819 / 32000000000 : ℝ) * (55 : ℝ) * t ^ 2 * (1 - t) ^ 9 +
    (-2241293751553 / 1760000000000 : ℝ) * (165 : ℝ) * t ^ 3 * (1 - t) ^ 8 +
    (-119636595107 / 88000000000 : ℝ) * (330 : ℝ) * t ^ 4 * (1 - t) ^ 7 +
    (-11183148686557 / 7700000000000 : ℝ) * (462 : ℝ) * t ^ 5 * (1 - t) ^ 6 +
    (-4276737228847 / 2750000000000 : ℝ) * (462 : ℝ) * t ^ 6 * (1 - t) ^ 5 +
    (-5227952548861 / 3125000000000 : ℝ) * (330 : ℝ) * t ^ 7 * (1 - t) ^ 4 +
    (-77915417314753 / 42968750000000 : ℝ) * (165 : ℝ) * t ^ 8 * (1 - t) ^ 3 +
    (-5338375349317 / 2685546875000 : ℝ) * (55 : ℝ) * t ^ 9 * (1 - t) ^ 2 +
    (-9512427499711 / 4296875000000 : ℝ) * (11 : ℝ) * t ^ 10 * (1 - t) +
    (-2458062194489 / 976562500000 : ℝ) * t ^ 11

/-- **Exact Bernstein Polynomial Identity (`quartic_2_minus_220`)**:
For ALL $t \in \mathbb{R}$, $\text{q2Minus220Re}(1/2 + (3/10)\,t) = \text{bernQ2Minus220Re}(t)$. -/
theorem q2Minus220Re_eq_bernstein (t : ℝ) :
    q2Minus220Re ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernQ2Minus220Re t := by
  unfold q2Minus220Re bernQ2Minus220Re
  ring

/-- **Continuous-Spin Strict Negativity Theorem (`quartic_2_minus_220` on $\chi \in [1/2, 4/5]$)**:
For EVERY real Kerr spin $\chi \in [1/2, 4/5]$, the response coefficient `q2Minus220Re` obeys the
sharp uniform upper bound $\text{q2Minus220Re}(\chi) \le -532798489/512000000 < 0$. -/
theorem q2Minus220Re_neg_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    q2Minus220Re χ ≤ (-532798489 / 512000000 : ℝ) ∧ q2Minus220Re χ < 0 := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, q2Minus220Re_eq_bernstein t]
  have hdiff : (-532798489 / 512000000 : ℝ) - bernQ2Minus220Re t =
      (2090665371 / 28160000000 : ℝ) * (11 : ℝ) * t * (1 - t) ^ 10 +
      (9706530513 / 64000000000 : ℝ) * (55 : ℝ) * t ^ 2 * (1 - t) ^ 9 +
      (819597891231 / 3520000000000 : ℝ) * (165 : ℝ) * t ^ 3 * (1 - t) ^ 8 +
      (224494838481 / 704000000000 : ℝ) * (330 : ℝ) * t ^ 4 * (1 - t) ^ 7 +
      (50725742569287 / 123200000000000 : ℝ) * (462 : ℝ) * t ^ 5 * (1 - t) ^ 6 +
      (45280851026229 / 88000000000000 : ℝ) * (462 : ℝ) * t ^ 6 * (1 - t) ^ 5 +
      (126464553361479 / 200000000000000 : ℝ) * (330 : ℝ) * t ^ 7 * (1 - t) ^ 4 +
      (8499504295467393 / 11000000000000000 : ℝ) * (165 : ℝ) * t ^ 8 * (1 - t) ^ 3 +
      (10419142893693057 / 11000000000000000 : ℝ) * (55 : ℝ) * t ^ 9 * (1 - t) ^ 2 +
      (2580994372430157 / 2200000000000000 : ℝ) * (11 : ℝ) * t ^ 10 * (1 - t) +
      (1476433638328611 / 1000000000000000 : ℝ) * t ^ 11 := by
    unfold bernQ2Minus220Re
    ring
  have hnn : 0 ≤ (-532798489 / 512000000 : ℝ) - bernQ2Minus220Re t := by
    rw [hdiff]
    positivity
  have hle : bernQ2Minus220Re t ≤ (-532798489 / 512000000 : ℝ) := by linarith
  exact ⟨hle, by linarith⟩

/-- **Flagship Continuous-Spin Ringdown Sign Theorem (`kerr_both_parities_shift_downward_on_05_08`)**:
For ANY unitary, causal 4D non-supersymmetric pure-quartic quantum gravity UV completion
`S : Gravity4DSpectrum M` with nonzero quartic couplings $(c_1^{R^4}, c_2^{R^4}) \ne (0, 0)$,
ANY Kerr black hole of mass radius $R = G M_{\text{BH}} > 0$, ANY positive normalization $\kappa > 0$,
ANY real dimensionless spin $\chi \in [1/2, 4/5]$ (covering GW250114 and the entire LVK BBH
merger band!), and ANY positive GR frequency $\omega_R > 0$:
**BOTH $+$-parity AND $-$-parity $\ell = m = 2, n = 0$ ringdown frequencies MUST shift strictly downward**:
$$M\Delta\text{Re}\,\omega_{220}^+(\chi) < 0, \quad
  M\Delta\text{Re}\,\omega_{220}^-(\chi) < 0, \quad
  \delta f_{220}^+(\chi) < 0, \quad
  \delta f_{220}^-(\chi) < 0!$$ -/
theorem kerr_both_parities_shift_downward_on_05_08 {M R κ χ ωR : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ)
    (hnonzero : S.c1_R4 ≠ 0 ∨ S.c2_R4 ≠ 0)
    (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) (hω : 0 < ωR) :
    kerr220PlusRe S R κ χ < 0 ∧
    kerr220MinusRe S R κ χ < 0 ∧
    kerr220FracFreqPlus S R κ χ ωR < 0 ∧
    kerr220FracFreqMinus S R κ χ ωR < 0 := by
  have hc1_nn : 0 ≤ S.c1_R4 := r4_c1_nonneg S
  have hc2_nn : 0 ≤ S.c2_R4 := r4_c2_nonneg S
  have hu1_nn : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ hc1_nn
  have hu2_nn : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ hc2_nn
  have h1p : q1Plus220Re χ < 0 := (q1Plus220Re_neg_on_05_08 hlo hhi).2
  have h1m : q1Minus220Re χ < 0 := (q1Minus220Re_neg_on_05_08 hlo hhi).2
  have h2p : q2Plus220Re χ < 0 := (q2Plus220Re_neg_on_05_08 hlo hhi).2
  have h2m : q2Minus220Re χ < 0 := (q2Minus220Re_neg_on_05_08 hlo hhi).2
  have hplus_lt : kerr220PlusRe S R κ χ < 0 := by
    unfold kerr220PlusRe
    rcases hnonzero with h1 | h2
    · have hu1_pos : 0 < kerrCouplingU R κ S.c1_R4 :=
        kerrCouplingU_pos hR hκ (lt_of_le_of_ne hc1_nn (Ne.symm h1))
      have ht1 : kerrCouplingU R κ S.c1_R4 * q1Plus220Re χ < 0 :=
        mul_neg_of_pos_of_neg hu1_pos h1p
      have ht2 : kerrCouplingU R κ S.c2_R4 * q2Plus220Re χ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu2_nn (le_of_lt h2p)
      linarith
    · have hu2_pos : 0 < kerrCouplingU R κ S.c2_R4 :=
        kerrCouplingU_pos hR hκ (lt_of_le_of_ne hc2_nn (Ne.symm h2))
      have ht1 : kerrCouplingU R κ S.c1_R4 * q1Plus220Re χ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu1_nn (le_of_lt h1p)
      have ht2 : kerrCouplingU R κ S.c2_R4 * q2Plus220Re χ < 0 :=
        mul_neg_of_pos_of_neg hu2_pos h2p
      linarith
  have hminus_lt : kerr220MinusRe S R κ χ < 0 := by
    unfold kerr220MinusRe
    rcases hnonzero with h1 | h2
    · have hu1_pos : 0 < kerrCouplingU R κ S.c1_R4 :=
        kerrCouplingU_pos hR hκ (lt_of_le_of_ne hc1_nn (Ne.symm h1))
      have ht1 : kerrCouplingU R κ S.c1_R4 * q1Minus220Re χ < 0 :=
        mul_neg_of_pos_of_neg hu1_pos h1m
      have ht2 : kerrCouplingU R κ S.c2_R4 * q2Minus220Re χ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu2_nn (le_of_lt h2m)
      linarith
    · have hu2_pos : 0 < kerrCouplingU R κ S.c2_R4 :=
        kerrCouplingU_pos hR hκ (lt_of_le_of_ne hc2_nn (Ne.symm h2))
      have ht1 : kerrCouplingU R κ S.c1_R4 * q1Minus220Re χ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu1_nn (le_of_lt h1m)
      have ht2 : kerrCouplingU R κ S.c2_R4 * q2Minus220Re χ < 0 :=
        mul_neg_of_pos_of_neg hu2_pos h2m
      linarith
  refine ⟨hplus_lt, hminus_lt, ?_, ?_⟩
  · unfold kerr220FracFreqPlus; exact div_neg_of_neg_of_pos hplus_lt hω
  · unfold kerr220FracFreqMinus; exact div_neg_of_neg_of_pos hminus_lt hω

/-- **Nonpositive Continuous-Spin Ringdown Shift Theorem (including GR limit $(c_1, c_2) = (0, 0)$)**:
For ANY causal 4D UV completion `S : Gravity4DSpectrum M` and ANY $\chi \in [1/2, 4/5]$,
neither parity branch can EVER shift upward. -/
theorem kerr_both_parities_nonpos_on_05_08 {M R κ χ ωR : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ)
    (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) (hω : 0 < ωR) :
    kerr220PlusRe S R κ χ ≤ 0 ∧
    kerr220MinusRe S R κ χ ≤ 0 ∧
    kerr220FracFreqPlus S R κ χ ωR ≤ 0 ∧
    kerr220FracFreqMinus S R κ χ ωR ≤ 0 := by
  have hu1_nn : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2_nn : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have h1p : q1Plus220Re χ ≤ 0 := le_of_lt (q1Plus220Re_neg_on_05_08 hlo hhi).2
  have h1m : q1Minus220Re χ ≤ 0 := le_of_lt (q1Minus220Re_neg_on_05_08 hlo hhi).2
  have h2p : q2Plus220Re χ ≤ 0 := le_of_lt (q2Plus220Re_neg_on_05_08 hlo hhi).2
  have h2m : q2Minus220Re χ ≤ 0 := le_of_lt (q2Minus220Re_neg_on_05_08 hlo hhi).2
  have hp : kerr220PlusRe S R κ χ ≤ 0 := by
    unfold kerr220PlusRe
    linarith [mul_nonpos_of_nonneg_of_nonpos hu1_nn h1p, mul_nonpos_of_nonneg_of_nonpos hu2_nn h2p]
  have hm : kerr220MinusRe S R κ χ ≤ 0 := by
    unfold kerr220MinusRe
    linarith [mul_nonpos_of_nonneg_of_nonpos hu1_nn h1m, mul_nonpos_of_nonneg_of_nonpos hu2_nn h2m]
  refine ⟨hp, hm, ?_, ?_⟩
  · unfold kerr220FracFreqPlus; exact div_nonpos_of_nonpos_of_nonneg hp (le_of_lt hω)
  · unfold kerr220FracFreqMinus; exact div_nonpos_of_nonpos_of_nonneg hm (le_of_lt hω)

/-- **GW250114 Remnant Spin Corollary (`gw250114_both_parities_shift_downward`)**:
Across the ENTIRE GW250114 posterior remnant spin range $\chi \in [0.6406, 0.7094] \subset [1/2, 4/5]$
(including the median spin $\chi = 0.6784 = 424/625$), ANY nonzero causal 4D pure-$R^4$ UV
completion MUST shift BOTH $+$-parity and $-$-parity $\ell=m=2, n=0$ ringdown frequencies strictly
downward. -/
theorem gw250114_both_parities_shift_downward {M R κ χ ωR : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ)
    (hnonzero : S.c1_R4 ≠ 0 ∨ S.c2_R4 ≠ 0)
    (hlo : (6406 / 10000 : ℝ) ≤ χ) (hhi : χ ≤ (7094 / 10000 : ℝ)) (hω : 0 < ωR) :
    kerr220PlusRe S R κ χ < 0 ∧
    kerr220MinusRe S R κ χ < 0 ∧
    kerr220FracFreqPlus S R κ χ ωR < 0 ∧
    kerr220FracFreqMinus S R κ χ ωR < 0 :=
  kerr_both_parities_shift_downward_on_05_08 S hR hκ hnonzero (by linarith) (by linarith) hω

/-- **Contrapositive Falsification Theorem (`kerr_upward_shift_falsifies_pure_r4`)**:
Measuring a strictly positive pure-quartic $\ell = m = 2, n = 0$ ringdown frequency shift on
EITHER parity branch anywhere in the continuous Kerr spin band $\chi \in [1/2, 4/5]$
**mathematically falsifies** every local, unitary, causal 4D pure-$R^4$ UV completion
`S : Gravity4DSpectrum M` (under the published response fit of `arXiv:2409.04517`). -/
theorem kerr_upward_shift_falsifies_pure_r4 {M R κ χ ωR : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ)
    (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) (hω : 0 < ωR) :
    ¬ (0 < kerr220FracFreqPlus S R κ χ ωR ∨ 0 < kerr220FracFreqMinus S R κ χ ωR) ∧
    ¬ (0 < kerr220PlusRe S R κ χ ∨ 0 < kerr220MinusRe S R κ χ) := by
  have h := kerr_both_parities_nonpos_on_05_08 S hR hκ hlo hhi hω
  constructor
  · rintro (h1 | h2) <;> linarith [h.2.2.1, h.2.2.2]
  · rintro (h1 | h2) <;> linarith [h.1, h.2.1]

/-! #### Continuous-Spin Bernstein Non-Degeneracy of All 4 `220` Causal-Cone Determinants on $[1/2, 4/5]$ -/

/-- Exact Bernstein polynomial for `det220Split` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$). -/
def bernDet220Split (t : ℝ) : ℝ :=
    (-817134568740740487 / 1048576000000000000 : ℝ) * (1 - t) ^ 26 +
    (-223470155512000127637 / 272629760000000000000 : ℝ) * (26 : ℝ) * t * (1 - t) ^ 25 +
    (-732668467423545190221 / 851968000000000000000 : ℝ) * (325 : ℝ) * t ^ 2 * (1 - t) ^ 24 +
    (-122656068193555212570057 / 136314880000000000000000 : ℝ) * (2600 : ℝ) * t ^ 3 * (1 - t) ^ 23 +
    (-18395411263030079656322553 / 19595264000000000000000000 : ℝ) * (14950 : ℝ) * t ^ 4 * (1 - t) ^ 22 +
    (-105232684168809412001398659 / 107773952000000000000000000 : ℝ) * (65780 : ℝ) * t ^ 5 * (1 - t) ^ 21 +
    (-954559243213199827007455407 / 943022080000000000000000000 : ℝ) * (230230 : ℝ) * t ^ 6 * (1 - t) ^ 20 +
    (-2167123122479743072402231179 / 2072576000000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 7 * (1 - t) ^ 19 +
    (-1132369053416344776221600709 / 1052480000000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 8 * (1 - t) ^ 18 +
    (-440876616590253515554904568087 / 399942400000000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 9 * (1 - t) ^ 17 +
    (-3821471044376103985095006806997 / 3399510400000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 10 * (1 - t) ^ 16 +
    (-3524102671160075199573534073833 / 3090464000000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 11 * (1 - t) ^ 15 +
    (-44422815479504852751062477907639 / 38630800000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 12 * (1 - t) ^ 14 +
    (-14975764064334956232896044147353 / 13000750000000000000000000000000 : ℝ) * (10400600 : ℝ) * t ^ 13 * (1 - t) ^ 13 +
    (-69122071165092279954253311432921 / 60360625000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 14 * (1 - t) ^ 12 +
    (-1687126717330449546370946314539 / 1495000000000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 15 * (1 - t) ^ 11 +
    (-36548386832621399273333510757399 / 33198343750000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 16 * (1 - t) ^ 10 +
    (-323861931396163029670414759714989 / 305131835937500000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 17 * (1 - t) ^ 9 +
    (-769881606177921421899776905660803 / 762829589843750000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 18 * (1 - t) ^ 8 +
    (-189560932146760134753855871562727 / 200744628906250000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 19 * (1 - t) ^ 7 +
    (-12184953009675008437949564207229 / 14052124023437500000000000000000 : ℝ) * (230230 : ℝ) * t ^ 20 * (1 - t) ^ 6 +
    (-391284567322270608876035403027 / 501861572265625000000000000000 : ℝ) * (65780 : ℝ) * t ^ 21 * (1 - t) ^ 5 +
    (-39114538067206139987664785155869 / 57029724121093750000000000000000 : ℝ) * (14950 : ℝ) * t ^ 22 * (1 - t) ^ 4 +
    (-14698573297372207863104096170893 / 24795532226562500000000000000000 : ℝ) * (2600 : ℝ) * t ^ 23 * (1 - t) ^ 3 +
    (-3969355674396779875828444350387 / 7748603820800781250000000000000 : ℝ) * (325 : ℝ) * t ^ 24 * (1 - t) ^ 2 +
    (-71783896176268193145050068329 / 154972076416015625000000000000 : ℝ) * (26 : ℝ) * t ^ 25 * (1 - t) +
    (-1415852064158859230112750603 / 2980232238769531250000000000 : ℝ) * t ^ 26

theorem det220Split_eq_bernstein (t : ℝ) :
    det220Split ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernDet220Split t := by
  unfold det220Split bernDet220Split
  ring

/-- **Continuous-Spin Non-Degeneracy (`220_split`)**: For EVERY real spin $\chi \in [1/2, 4/5]$,
$\text{det220Split}(\chi) < 0$ strictly (zero sign flips across the entire LVK BBH merger band). -/
theorem kerr_det_220_split_neg_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    det220Split χ < 0 := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, det220Split_eq_bernstein t]
  have hdiff : (-71783896176268193145050068329 / 154972076416015625000000000000 : ℝ) - bernDet220Split t =
      (51362170112131410476161608213959871 / 162500000000000000000000000000000000 : ℝ) * (1 - t) ^ 26 +
      (231710886620056367901140726068730109 / 650000000000000000000000000000000000 : ℝ) * (26 : ℝ) * t * (1 - t) ^ 25 +
      (32237274623793132199359719512253373 / 81250000000000000000000000000000000 : ℝ) * (325 : ℝ) * t ^ 2 * (1 - t) ^ 24 +
      (1135144908280517462868086006081561061 / 2600000000000000000000000000000000000 : ℝ) * (2600 : ℝ) * t ^ 3 * (1 - t) ^ 23 +
      (7109664903068387589055626653194073757 / 14950000000000000000000000000000000000 : ℝ) * (14950 : ℝ) * t ^ 4 * (1 - t) ^ 22 +
      (42199105927862439945696310285804710351 / 82225000000000000000000000000000000000 : ℝ) * (65780 : ℝ) * t ^ 5 * (1 - t) ^ 21 +
      (79001825378660007208926236596044473583 / 143893750000000000000000000000000000000 : ℝ) * (230230 : ℝ) * t ^ 6 * (1 - t) ^ 20 +
      (95777786746070991591095627023025436327 / 164450000000000000000000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 7 * (1 - t) ^ 19 +
      (787176120552923087707952516310333609 / 1284765625000000000000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 8 * (1 - t) ^ 18 +
      (62407508280196593286579854781333401159 / 97642187500000000000000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 9 * (1 - t) ^ 17 +
      (548535061436101976255830615801856370789 / 829958593750000000000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 10 * (1 - t) ^ 16 +
      (102176913420732085812311917460214119973 / 150901562500000000000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 11 * (1 - t) ^ 15 +
      (51814105323654935008486626669026005299 / 75450781250000000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 12 * (1 - t) ^ 14 +
      (45468246499417091664359483128236963621 / 66019433593750000000000000000000000000 : ℝ) * (10400600 : ℝ) * t ^ 13 * (1 - t) ^ 13 +
      (3215836424788273088867772737301239589 / 4715673828125000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 14 * (1 - t) ^ 12 +
      (77705836463650379291759166126251919 / 116796875000000000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 15 * (1 - t) ^ 11 +
      (8269818797785190564110667789020772151 / 12968103027343750000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 16 * (1 - t) ^ 10 +
      (114077018759255665205255771136747357 / 190707397460937500000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 17 * (1 - t) ^ 9 +
      (52066856590567063568095386365039991 / 95353698730468750000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 18 * (1 - t) ^ 8 +
      (2414373609896734202037095376301839 / 5018615722656250000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 19 * (1 - t) ^ 7 +
      (3547458666945409231802200157177037 / 8782577514648437500000000000000000 : ℝ) * (230230 : ℝ) * t ^ 20 * (1 - t) ^ 6 +
      (99262248715652307621940788593979 / 313663482666015625000000000000000 : ℝ) * (65780 : ℝ) * t ^ 21 * (1 - t) ^ 5 +
      (12698064274339444910286360010797 / 57029724121093750000000000000000 : ℝ) * (14950 : ℝ) * t ^ 22 * (1 - t) ^ 4 +
      (3213149909169296959896085238253 / 24795532226562500000000000000000 : ℝ) * (2600 : ℝ) * t ^ 23 * (1 - t) ^ 3 +
      (380160865583370218575940933937 / 7748603820800781250000000000000 : ℝ) * (325 : ℝ) * t ^ 24 * (1 - t) ^ 2 +
      (1840411159992486820812963027 / 154972076416015625000000000000 : ℝ) * t ^ 26 := by
    unfold bernDet220Split
    ring
  have hnn : 0 ≤ (-71783896176268193145050068329 / 154972076416015625000000000000 : ℝ) - bernDet220Split t := by
    rw [hdiff]
    positivity
  linarith

/-- Exact Bernstein polynomial for `det220FreqPair` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$). -/
def bernDet220FreqPair (t : ℝ) : ℝ :=
    (4301865823679689609 / 4194304000000000000 : ℝ) * (1 - t) ^ 27 +
    (101890717587510970481 / 94371840000000000000 : ℝ) * (27 : ℝ) * t * (1 - t) ^ 26 +
    (6963454659604529511803 / 6134169600000000000000 : ℝ) * (351 : ℝ) * t ^ 2 * (1 - t) ^ 25 +
    (304683578241306437808863 / 255590400000000000000000 : ℝ) * (2925 : ℝ) * t ^ 3 * (1 - t) ^ 24 +
    (191720515551210923938567 / 153354240000000000000000 : ℝ) * (17550 : ℝ) * t ^ 4 * (1 - t) ^ 23 +
    (1443170659025579408136233 / 1102233600000000000000000 : ℝ) * (80730 : ℝ) * t ^ 5 * (1 - t) ^ 22 +
    (221354869301721047591934877 / 161660928000000000000000000 : ℝ) * (296010 : ℝ) * t ^ 6 * (1 - t) ^ 21 +
    (86674156701385852468403119 / 60622848000000000000000000 : ℝ) * (888030 : ℝ) * t ^ 7 * (1 - t) ^ 20 +
    (1129412936388288766270574239 / 757785600000000000000000000 : ℝ) * (2220075 : ℝ) * t ^ 8 * (1 - t) ^ 19 +
    (62028071913066580734831753471 / 39994240000000000000000000000 : ℝ) * (4686825 : ℝ) * t ^ 9 * (1 - t) ^ 18 +
    (72476253514994761925526688129 / 44993520000000000000000000000 : ℝ) * (8436285 : ℝ) * t ^ 10 * (1 - t) ^ 17 +
    (1160932537337443004099432529203 / 695354400000000000000000000000 : ℝ) * (13037895 : ℝ) * t ^ 11 * (1 - t) ^ 16 +
    (1000458750168811229412461013547 / 579462000000000000000000000000 : ℝ) * (17383860 : ℝ) * t ^ 12 * (1 - t) ^ 15 +
    (595407530430574266812350137757 / 334305000000000000000000000000 : ℝ) * (20058300 : ℝ) * t ^ 13 * (1 - t) ^ 14 +
    (12250550763200864297088814594417 / 6686100000000000000000000000000 : ℝ) * (20058300 : ℝ) * t ^ 14 * (1 - t) ^ 13 +
    (136118183902021425856346788997641 / 72432750000000000000000000000000 : ℝ) * (17383860 : ℝ) * t ^ 15 * (1 - t) ^ 12 +
    (260889469410903240282128600408639 / 135811406250000000000000000000000 : ℝ) * (13037895 : ℝ) * t ^ 16 * (1 - t) ^ 11 +
    (85957188251312597154220751317949 / 43938984375000000000000000000000 : ℝ) * (8436285 : ℝ) * t ^ 17 * (1 - t) ^ 10 +
    (121071947980815865329662481673031 / 61026367187500000000000000000000 : ℝ) * (4686825 : ℝ) * t ^ 18 * (1 - t) ^ 9 +
    (4522566566480086390076575380529 / 2258377075195312500000000000000 : ℝ) * (2220075 : ℝ) * t ^ 19 * (1 - t) ^ 8 +
    (206424738602455907860420424243 / 102653503417968750000000000000 : ℝ) * (888030 : ℝ) * t ^ 20 * (1 - t) ^ 7 +
    (60453380467060614227571482866663 / 30111694335937500000000000000000 : ℝ) * (296010 : ℝ) * t ^ 21 * (1 - t) ^ 6 +
    (40894346627983819160503927813931 / 20530700683593750000000000000000 : ℝ) * (80730 : ℝ) * t ^ 22 * (1 - t) ^ 5 +
    (4381002783115509877797797557217 / 2231597900390625000000000000000 : ℝ) * (17550 : ℝ) * t ^ 23 * (1 - t) ^ 4 +
    (7149231001048186437478396174177 / 3719329833984375000000000000000 : ℝ) * (2925 : ℝ) * t ^ 24 * (1 - t) ^ 3 +
    (20879762925515408777802680681 / 11157989501953125000000000000 : ℝ) * (351 : ℝ) * t ^ 25 * (1 - t) ^ 2 +
    (48701786417251387140555566357 / 26822090148925781250000000000 : ℝ) * (27 : ℝ) * t ^ 26 * (1 - t) +
    (13153581182766204115835505443 / 7450580596923828125000000000 : ℝ) * t ^ 27

theorem det220FreqPair_eq_bernstein (t : ℝ) :
    det220FreqPair ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernDet220FreqPair t := by
  unfold det220FreqPair bernDet220FreqPair
  ring

/-- **Continuous-Spin Non-Degeneracy (`220_frequency_pair`)**: For EVERY real spin $\chi \in [1/2, 4/5]$,
$0 < \text{det220FreqPair}(\chi)$ strictly (zero sign flips across the entire LVK BBH merger band). -/
theorem kerr_det_220_frequency_pair_pos_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    0 < det220FreqPair χ := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, det220FreqPair_eq_bernstein t]
  have hdiff : bernDet220FreqPair t - (4301865823679689609 / 4194304000000000000 : ℝ) =
      (10197473109435908557 / 188743680000000000000 : ℝ) * (27 : ℝ) * t * (1 - t) ^ 26 +
      (1343951784945966917281 / 12268339200000000000000 : ℝ) * (351 : ℝ) * t ^ 2 * (1 - t) ^ 25 +
      (85077259221650704520851 / 511180800000000000000000 : ℝ) * (2925 : ℝ) * t ^ 3 * (1 - t) ^ 24 +
      (68867092745844545219009 / 306708480000000000000000 : ℝ) * (17550 : ℝ) * t ^ 4 * (1 - t) ^ 23 +
      (10005458177812151254675081 / 35271475200000000000000000 : ℝ) * (80730 : ℝ) * t ^ 5 * (1 - t) ^ 22 +
      (222192757171767043930192633 / 646643712000000000000000000 : ℝ) * (296010 : ℝ) * t ^ 6 * (1 - t) ^ 21 +
      (783892854338995839676259183 / 1939931136000000000000000000 : ℝ) * (888030 : ℝ) * t ^ 7 * (1 - t) ^ 20 +
      (22540423926216695058500735671 / 48498278400000000000000000000 : ℝ) * (2220075 : ℝ) * t ^ 8 * (1 - t) ^ 19 +
      (1344524168963922462380609175269 / 2559631360000000000000000000000 : ℝ) * (4686825 : ℝ) * t ^ 9 * (1 - t) ^ 18 +
      (13480389898426269764032056900173 / 23036682240000000000000000000000 : ℝ) * (8436285 : ℝ) * t ^ 10 * (1 - t) ^ 17 +
      (114622964866900035498891397397843 / 178010726400000000000000000000000 : ℝ) * (13037895 : ℝ) * t ^ 11 * (1 - t) ^ 16 +
      (207941938933955726874907822139189 / 296684544000000000000000000000000 : ℝ) * (17383860 : ℝ) * t ^ 12 * (1 - t) ^ 15 +
      (258590071369590023157070906297543 / 342328320000000000000000000000000 : ℝ) * (20058300 : ℝ) * t ^ 13 * (1 - t) ^ 14 +
      (1380604796422831129760858362342627 / 1711641600000000000000000000000000 : ℝ) * (20058300 : ℝ) * t ^ 14 * (1 - t) ^ 13 +
      (31655892513775517215415528867182817 / 37085568000000000000000000000000000 : ℝ) * (17383860 : ℝ) * t ^ 15 * (1 - t) ^ 12 +
      (498054002046167879850088340779644719 / 556283520000000000000000000000000000 : ℝ) * (13037895 : ℝ) * t ^ 16 * (1 - t) ^ 11 +
      (334982350197705165546163778829841333 / 359948160000000000000000000000000000 : ℝ) * (8436285 : ℝ) * t ^ 17 * (1 - t) ^ 10 +
      (958145751392554831057821722045393029 / 999856000000000000000000000000000000 : ℝ) * (4686825 : ℝ) * t ^ 18 * (1 - t) ^ 9 +
      (2313445970822320235368746843274123579 / 2368080000000000000000000000000000000 : ℝ) * (2220075 : ℝ) * t ^ 19 * (1 - t) ^ 8 +
      (212103254392244627427461116911196561 / 215280000000000000000000000000000000 : ℝ) * (888030 : ℝ) * t ^ 20 * (1 - t) ^ 7 +
      (3875730835926730776049268964066830861 / 3946800000000000000000000000000000000 : ℝ) * (296010 : ℝ) * t ^ 21 * (1 - t) ^ 6 +
      (5200187627011865673665259237083643689 / 5382000000000000000000000000000000000 : ℝ) * (80730 : ℝ) * t ^ 22 * (1 - t) ^ 5 +
      (1096902844668341700126964203988733371 / 1170000000000000000000000000000000000 : ℝ) * (17550 : ℝ) * t ^ 23 * (1 - t) ^ 4 +
      (1748248785601346999792860903884489101 / 1950000000000000000000000000000000000 : ℝ) * (2925 : ℝ) * t ^ 24 * (1 - t) ^ 3 +
      (39575899458112071391017395523462899 / 46800000000000000000000000000000000 : ℝ) * (351 : ℝ) * t ^ 25 * (1 - t) ^ 2 +
      (355540258582814670401381757662393987 / 450000000000000000000000000000000000 : ℝ) * (27 : ℝ) * t ^ 26 * (1 - t) +
      (184949761061787069038844068844257751 / 250000000000000000000000000000000000 : ℝ) * t ^ 27 := by
    unfold bernDet220FreqPair
    ring
  have hnn : 0 ≤ bernDet220FreqPair t - (4301865823679689609 / 4194304000000000000 : ℝ) := by
    rw [hdiff]
    positivity
  linarith

/-- Exact Bernstein polynomial for `det220Plus` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$). -/
def bernDet220Plus (t : ℝ) : ℝ :=
    (481592837236640321 / 4194304000000000000 : ℝ) * (1 - t) ^ 26 +
    (14465917832005630603 / 109051904000000000000 : ℝ) * (26 : ℝ) * t * (1 - t) ^ 25 +
    (2595587651720822286571 / 17039360000000000000000 : ℝ) * (325 : ℝ) * t ^ 2 * (1 - t) ^ 24 +
    (59290478057612716270871 / 340787200000000000000000 : ℝ) * (2600 : ℝ) * t ^ 3 * (1 - t) ^ 23 +
    (3874663106909355787154719 / 19595264000000000000000000 : ℝ) * (14950 : ℝ) * t ^ 4 * (1 - t) ^ 22 +
    (3013793162969381351111879 / 13471744000000000000000000 : ℝ) * (65780 : ℝ) * t ^ 5 * (1 - t) ^ 21 +
    (4321199591649272005073081 / 17145856000000000000000000 : ℝ) * (230230 : ℝ) * t ^ 6 * (1 - t) ^ 20 +
    (3809437653865860229981871837 / 13471744000000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 7 * (1 - t) ^ 19 +
    (6319575808413839745902905963 / 19997120000000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 8 * (1 - t) ^ 18 +
    (70353672859279246428236870431 / 199971200000000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 9 * (1 - t) ^ 17 +
    (165787577742870572215409566057 / 424938800000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 10 * (1 - t) ^ 16 +
    (133174365825525621544166069113 / 309046400000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 11 * (1 - t) ^ 15 +
    (18309885106726245763293166642193 / 38630800000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 12 * (1 - t) ^ 14 +
    (13494622404511089343787872809787 / 26001500000000000000000000000000 : ℝ) * (10400600 : ℝ) * t ^ 13 * (1 - t) ^ 13 +
    (34134647540374742887408167548057 / 60360625000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 14 * (1 - t) ^ 12 +
    (59183611175154894660397366863851 / 96577000000000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 15 * (1 - t) ^ 11 +
    (1441216223967262948631489637121 / 2184101562500000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 16 * (1 - t) ^ 10 +
    (5379584304882604163464636473919 / 7628295898437500000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 17 * (1 - t) ^ 9 +
    (56969017556288751910456211436649 / 76282958984375000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 18 * (1 - t) ^ 8 +
    (6277857356301951380722033278431 / 8029785156250000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 19 * (1 - t) ^ 7 +
    (2023307175306572194010434095067 / 2509307861328125000000000000000 : ℝ) * (230230 : ℝ) * t ^ 20 * (1 - t) ^ 6 +
    (817936978233048708893207875663 / 1003723144531250000000000000000 : ℝ) * (65780 : ℝ) * t ^ 21 * (1 - t) ^ 5 +
    (9126116971251735343349664464329 / 11405944824218750000000000000000 : ℝ) * (14950 : ℝ) * t ^ 22 * (1 - t) ^ 4 +
    (745560100014224470232029610083 / 991821289062500000000000000000 : ℝ) * (2600 : ℝ) * t ^ 23 * (1 - t) ^ 3 +
    (126984167873484198331487712767 / 193715095520019531250000000000 : ℝ) * (325 : ℝ) * t ^ 24 * (1 - t) ^ 2 +
    (19062546214234837133351078713 / 38743019104003906250000000000 : ℝ) * (26 : ℝ) * t ^ 25 * (1 - t) +
    (43629364341294242130808951 / 186264514923095703125000000 : ℝ) * t ^ 26

theorem det220Plus_eq_bernstein (t : ℝ) :
    det220Plus ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernDet220Plus t := by
  unfold det220Plus bernDet220Plus
  ring

/-- **Continuous-Spin Non-Degeneracy (`220_plus`)**: For EVERY real spin $\chi \in [1/2, 4/5]$,
$0 < \text{det220Plus}(\chi)$ strictly (zero sign flips across the entire LVK BBH merger band). -/
theorem kerr_det_220_plus_pos_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    0 < det220Plus χ := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, det220Plus_eq_bernstein t]
  have hdiff : bernDet220Plus t - (481592837236640321 / 4194304000000000000 : ℝ) =
      (1944504063852982257 / 109051904000000000000 : ℝ) * (26 : ℝ) * t * (1 - t) ^ 25 +
      (1278233500893941965017 / 34078720000000000000000 : ℝ) * (325 : ℝ) * t ^ 2 * (1 - t) ^ 24 +
      (20161060032135690189621 / 340787200000000000000000 : ℝ) * (2600 : ℝ) * t ^ 3 * (1 - t) ^ 23 +
      (406180392611106696870711 / 4898816000000000000000000 : ℝ) * (14950 : ℝ) * t ^ 4 * (1 - t) ^ 22 +
      (23471333706395882621399439 / 215547904000000000000000000 : ℝ) * (65780 : ℝ) * t ^ 5 * (1 - t) ^ 21 +
      (18820005977939673042881523 / 137166848000000000000000000 : ℝ) * (230230 : ℝ) * t ^ 6 * (1 - t) ^ 20 +
      (4525205695092443085414915549 / 26943488000000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 7 * (1 - t) ^ 19 +
      (515007090276240136893433291389 / 2559631360000000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 8 * (1 - t) ^ 18 +
      (3033141996990215018496466348209 / 12798156800000000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 9 * (1 - t) ^ 17 +
      (59901857682287568174807910711809 / 217568665600000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 10 * (1 - t) ^ 16 +
      (6252124674464352069782829595107 / 19778969600000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 11 * (1 - t) ^ 15 +
      (887953304534318765220287811584727 / 2472371200000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 12 * (1 - t) ^ 14 +
      (2690332798603636277619955449071097 / 6656384000000000000000000000000000 : ℝ) * (10400600 : ℝ) * t ^ 13 * (1 - t) ^ 13 +
      (27856895523939712625944092231319743 / 61809280000000000000000000000000000 : ℝ) * (9657700 : ℝ) * t ^ 14 * (1 - t) ^ 12 +
      (6156105518939021698378488690994803 / 12361856000000000000000000000000000 : ℝ) * (7726160 : ℝ) * t ^ 15 * (1 - t) ^ 11 +
      (19504106659193095887305663861074839 / 35784320000000000000000000000000000 : ℝ) * (5311735 : ℝ) * t ^ 16 * (1 - t) ^ 10 +
      (590308728228037009092488913208339293 / 999856000000000000000000000000000000 : ℝ) * (3124550 : ℝ) * t ^ 17 * (1 - t) ^ 9 +
      (3159500805661261226097918679206369489 / 4999280000000000000000000000000000000 : ℝ) * (1562275 : ℝ) * t ^ 18 * (1 - t) ^ 8 +
      (175501212540371899732671186809423883 / 263120000000000000000000000000000000 : ℝ) * (657800 : ℝ) * t ^ 19 * (1 - t) ^ 7 +
      (909737585772479906899200472543471671 / 1315600000000000000000000000000000000 : ℝ) * (230230 : ℝ) * t ^ 20 * (1 - t) ^ 6 +
      (184205653910993877633272685699598347 / 263120000000000000000000000000000000 : ℝ) * (65780 : ℝ) * t ^ 21 * (1 - t) ^ 5 +
      (2049042974233059874496731717948389501 / 2990000000000000000000000000000000000 : ℝ) * (14950 : ℝ) * t ^ 22 * (1 - t) ^ 4 +
      (82795365034335949964412466644595851 / 130000000000000000000000000000000000 : ℝ) * (2600 : ℝ) * t ^ 23 * (1 - t) ^ 3 +
      (1757273603125493073048205998232838547 / 3250000000000000000000000000000000000 : ℝ) * (325 : ℝ) * t ^ 24 * (1 - t) ^ 2 +
      (245183013372557738321851259359987383 / 650000000000000000000000000000000000 : ℝ) * (26 : ℝ) * t ^ 25 * (1 - t) +
      (5970634313972967286619605330488531 / 50000000000000000000000000000000000 : ℝ) * t ^ 26 := by
    unfold bernDet220Plus
    ring
  have hnn : 0 ≤ bernDet220Plus t - (481592837236640321 / 4194304000000000000 : ℝ) := by
    rw [hdiff]
    positivity
  linarith

/-- Exact Bernstein polynomial for `det220Minus` on $\chi \in [1/2, 4/5]$ ($t = (\chi - 1/2)/(3/10)$). -/
def bernDet220Minus (t : ℝ) : ℝ :=
    (-116821515099754617 / 419430400000000000 : ℝ) * (1 - t) ^ 23 +
    (-18847362175984035837 / 60293120000000000000 : ℝ) * (23 : ℝ) * t * (1 - t) ^ 22 +
    (-1158529368625375132761 / 3316121600000000000000 : ℝ) * (253 : ℝ) * t ^ 2 * (1 - t) ^ 21 +
    (-45142000766112708807171 / 116064256000000000000000 : ℝ) * (1771 : ℝ) * t ^ 3 * (1 - t) ^ 20 +
    (-2276076626242044578469 / 5275648000000000000000 : ℝ) * (8855 : ℝ) * t ^ 4 * (1 - t) ^ 19 +
    (-3286644636827988082362957 / 6891315200000000000000000 : ℝ) * (33649 : ℝ) * t ^ 5 * (1 - t) ^ 18 +
    (-1131670330326855458948409 / 2153536000000000000000000 : ℝ) * (100947 : ℝ) * t ^ 6 * (1 - t) ^ 17 +
    (-30186495425895511824066159 / 52300160000000000000000000 : ℝ) * (245157 : ℝ) * t ^ 7 * (1 - t) ^ 16 +
    (-14370747378766599895668093 / 22739200000000000000000000 : ℝ) * (490314 : ℝ) * t ^ 8 * (1 - t) ^ 15 +
    (-225497855599827948557052879 / 326876000000000000000000000 : ℝ) * (817190 : ℝ) * t ^ 9 * (1 - t) ^ 14 +
    (-8588417095489284969696087939 / 11440660000000000000000000000 : ℝ) * (1144066 : ℝ) * t ^ 10 * (1 - t) ^ 13 +
    (-688107890048947756031452353 / 845048750000000000000000000 : ℝ) * (1352078 : ℝ) * t ^ 11 * (1 - t) ^ 12 +
    (-626440467319345417973556927 / 711620000000000000000000000 : ℝ) * (1352078 : ℝ) * t ^ 12 * (1 - t) ^ 11 +
    (-38745826986612906728631347193 / 40859500000000000000000000000 : ℝ) * (1144066 : ℝ) * t ^ 13 * (1 - t) ^ 10 +
    (-64959622243911619663675687689 / 63842968750000000000000000000 : ℝ) * (817190 : ℝ) * t ^ 14 * (1 - t) ^ 9 +
    (-34698254773205803250749495359 / 31921484375000000000000000000 : ℝ) * (490314 : ℝ) * t ^ 15 * (1 - t) ^ 8 +
    (-184411272609735848275656496779 / 159607421875000000000000000000 : ℝ) * (245157 : ℝ) * t ^ 16 * (1 - t) ^ 7 +
    (-50148278992223734861904126271 / 41075439453125000000000000000 : ℝ) * (100947 : ℝ) * t ^ 17 * (1 - t) ^ 6 +
    (-7516070820969870356161630473 / 5867919921875000000000000000 : ℝ) * (33649 : ℝ) * t ^ 18 * (1 - t) ^ 5 +
    (-16360402498050353093887283469 / 12283325195312500000000000000 : ℝ) * (8855 : ℝ) * t ^ 19 * (1 - t) ^ 4 +
    (-13215470625798936849740921277 / 9651184082031250000000000000 : ℝ) * (1771 : ℝ) * t ^ 20 * (1 - t) ^ 3 +
    (-4182153301783008544150911081 / 3015995025634765625000000000 : ℝ) * (253 : ℝ) * t ^ 21 * (1 - t) ^ 2 +
    (-942693527255234170005929259 / 685453414916992187500000000 : ℝ) * (23 : ℝ) * t ^ 22 * (1 - t) +
    (-197202995592724910816687829 / 149011611938476562500000000 : ℝ) * t ^ 23

theorem det220Minus_eq_bernstein (t : ℝ) :
    det220Minus ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) = bernDet220Minus t := by
  unfold det220Minus bernDet220Minus
  ring

/-- **Continuous-Spin Non-Degeneracy (`220_minus`)**: For EVERY real spin $\chi \in [1/2, 4/5]$,
$\text{det220Minus}(\chi) < 0$ strictly (zero sign flips across the entire LVK BBH merger band). -/
theorem kerr_det_220_minus_neg_on_05_08 {χ : ℝ} (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    det220Minus χ < 0 := by
  set t : ℝ := (χ - 1 / 2) / (3 / 10)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hχ_eq : χ = (1 / 2 : ℝ) + (3 / 10 : ℝ) * t := by dsimp [t]; ring
  rw [hχ_eq, det220Minus_eq_bernstein t]
  have hdiff : (-116821515099754617 / 419430400000000000 : ℝ) - bernDet220Minus t =
      (8217077521577238573 / 241172480000000000000 : ℝ) * (23 : ℝ) * t * (1 - t) ^ 22 +
      (939637059471760768419 / 13264486400000000000000 : ℝ) * (253 : ℝ) * t ^ 2 * (1 - t) ^ 21 +
      (51261188538409943536809 / 464257024000000000000000 : ℝ) * (1771 : ℝ) * t ^ 3 * (1 - t) ^ 20 +
      (6453448053023548292127 / 42205184000000000000000 : ℝ) * (8855 : ℝ) * t ^ 4 * (1 - t) ^ 19 +
      (43751891478626195081973999 / 220522086400000000000000000 : ℝ) * (33649 : ℝ) * t ^ 5 * (1 - t) ^ 18 +
      (272311524628002877213382283 / 1102610432000000000000000000 : ℝ) * (100947 : ℝ) * t ^ 6 * (1 - t) ^ 17 +
      (3998626660108607454061327329 / 13388840960000000000000000000 : ℝ) * (245157 : ℝ) * t ^ 7 * (1 - t) ^ 16 +
      (1028778236455897922971687779 / 2910617600000000000000000000 : ℝ) * (490314 : ℝ) * t ^ 8 * (1 - t) ^ 15 +
      (137681899911207729999931913721 / 334721024000000000000000000000 : ℝ) * (817190 : ℝ) * t ^ 9 * (1 - t) ^ 14 +
      (5531562457975464682681635846411 / 11715235840000000000000000000000 : ℝ) * (1144066 : ℝ) * t ^ 10 * (1 - t) ^ 13 +
      (7417714541337203612843582929677 / 13845278720000000000000000000000 : ℝ) * (1352078 : ℝ) * t ^ 11 * (1 - t) ^ 12 +
      (438514768575812001585146902623 / 728698880000000000000000000000 : ℝ) * (1352078 : ℝ) * t ^ 12 * (1 - t) ^ 11 +
      (28022238806414605324807220228757 / 41840128000000000000000000000000 : ℝ) * (1144066 : ℝ) * t ^ 13 * (1 - t) ^ 10 +
      (772961250147322697436880484674701 / 1046003200000000000000000000000000 : ℝ) * (817190 : ℝ) * t ^ 14 * (1 - t) ^ 9 +
      (845655211711482481787777481501837 / 1046003200000000000000000000000000 : ℝ) * (490314 : ℝ) * t ^ 15 * (1 - t) ^ 8 +
      (4586102577391197880632802174344897 / 5230016000000000000000000000000000 : ℝ) * (245157 : ℝ) * t ^ 16 * (1 - t) ^ 7 +
      (10147011029198562054683886634606899 / 10767680000000000000000000000000000 : ℝ) * (100947 : ℝ) * t ^ 17 * (1 - t) ^ 6 +
      (1541855809443906166509190366917237 / 1538240000000000000000000000000000 : ℝ) * (33649 : ℝ) * t ^ 18 * (1 - t) ^ 5 +
      (6783866880173579086910040284379447 / 6440000000000000000000000000000000 : ℝ) * (8855 : ℝ) * t ^ 19 * (1 - t) ^ 4 +
      (11038760459493933321045751454498427 / 10120000000000000000000000000000000 : ℝ) * (1771 : ℝ) * t ^ 20 * (1 - t) ^ 3 +
      (56071564952007656049524447730464871 / 50600000000000000000000000000000000 : ℝ) * (253 : ℝ) * t ^ 21 * (1 - t) ^ 2 +
      (25225489340253600044476336521441513 / 23000000000000000000000000000000000 : ℝ) * (23 : ℝ) * t ^ 22 * (1 - t) +
      (5224413523883626506647212658955003 / 5000000000000000000000000000000000 : ℝ) * t ^ 23 := by
    unfold bernDet220Minus
    ring
  have hnn : 0 ≤ (-116821515099754617 / 419430400000000000 : ℝ) - bernDet220Minus t := by
    rw [hdiff]
    positivity
  linarith

/-- **Uniform Continuous-Spin Non-Degenerate Causal Wedges on $\chi \in [1/2, 4/5]$**:
Across the ENTIRE continuous LVK BBH merger band $\chi \in [1/2, 4/5]$, ALL FOUR `220` observable
maps (`220_split`, `220_frequency_pair`, `220_plus`, `220_minus`) have strictly non-vanishing
fixed-sign determinants, yielding exact un-multiplied half-plane inequalities for EVERY real spin
$\chi \in [1/2, 4/5]$ simultaneously! -/
theorem kerr_nondegenerate_causal_wedges_on_05_08 {M R κ χ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ)
    (hlo : (1 / 2 : ℝ) ≤ χ) (hhi : χ ≤ (4 / 5 : ℝ)) :
    (det2 (split220A0 χ) (split220A1 χ) (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) ≤ 0 ∧
     det2 (kerr220SplitRe S R κ χ) (kerr220SplitIm S R κ χ) (split220B0 χ) (split220B1 χ) ≤ 0) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Minus220Re χ) (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220MinusRe S R κ χ) (q2Plus220Re χ) (q2Minus220Re χ)) ∧
    (0 ≤ det2 (q1Plus220Re χ) (q1Plus220Im χ) (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) ∧
     0 ≤ det2 (kerr220PlusRe S R κ χ) (kerr220PlusIm S R κ χ) (q2Plus220Re χ) (q2Plus220Im χ)) ∧
    (det2 (q1Minus220Re χ) (q1Minus220Im χ) (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) ≤ 0 ∧
     det2 (kerr220MinusRe S R κ χ) (kerr220MinusIm S R κ χ) (q2Minus220Re χ) (q2Minus220Im χ) ≤ 0) := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD := kerr_det_220_split_neg_on_05_08 hlo hhi; rw [← det220Split_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2
  · have hD := kerr_det_220_frequency_pair_pos_on_05_08 hlo hhi; rw [← det220FreqPair_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := kerr_det_220_plus_pos_on_05_08 hlo hhi; rw [← det220Plus_eq] at hD
    exact causal_cone_2d_of_det_pos hD hu1 hu2
  · have hD := kerr_det_220_minus_neg_on_05_08 hlo hhi; rw [← det220Minus_eq] at hD
    exact causal_cone_2d_of_det_neg hD hu1 hu2

/-! ### Part V: Exact Schwarzschild ($\chi = 0$) Limit Consistency Theorems -/

/-- **Exact Schwarzschild ($\chi = 0$) Limit Consistency Theorem (`kerr_chi_zero_matches_schwarzschild`)**:
Formally verifies the exact algebraic $\chi = 0$ limit of the spinning Kerr response polynomials:
1. Exact constant-term agreement for all `220` and `221` response channels;
2. Exact Schwarzschild axial/polar decoupling: the $(C\tilde{C})^2$ operator (`quartic_2`)
   vanishes identically on the $+$-parity branch for BOTH $n = 0$ and $n = 1$
   (`q2Plus220Re 0 = 0`, `q2Plus220Im 0 = 0`, `q2Plus221Re 0 = 0`, `q2Plus221Im 0 = 0`),
   forcing `det220Plus 0 = 0` and `det221Plus 0 = 0`;
3. Exact strictly positive Schwarzschild determinants for `220_split`, `220_frequency_pair`,
   `220_minus`, `221_split`, `221_frequency_pair`, and `221_minus`;
4. Quantitative consistency with Phase 6 (`RealWorld4D.bhRingdownDeltaRe` / `bhRingdownDeltaIm`,
   Cardoso et al. 1808.08962) at the Schwarzschild GR fundamental QNM
   $\omega_R = 0.3736716844$, $\omega_I = -0.0889623157$: all four fractional splitting
   coefficients have identical signs and agree with Phase 6's `(-23/100, 109/200; 211/100, -317/80)`
   to within `13/1000` (`0.013`). -/
theorem kerr_chi_zero_matches_schwarzschild :
    -- 1. Exact 220 Schwarzschild response values
    (q1Plus220Re 0 = -(8307 / 50000 : ℝ) ∧ q1Plus220Im 0 = -(24437 / 100000 : ℝ) ∧
     q1Minus220Re 0 = -(79381 / 1000000 : ℝ) ∧ q1Minus220Im 0 = -(7201 / 125000 : ℝ) ∧
     q2Minus220Re 0 = -(19901 / 100000 : ℝ) ∧ q2Minus220Im 0 = -(1101 / 3125 : ℝ) ∧
     split220A0 0 = -(86759 / 1000000 : ℝ) ∧ split220A1 0 = -(93381 / 500000 : ℝ) ∧
     split220B0 0 = (19901 / 100000 : ℝ) ∧ split220B1 0 = (1101 / 3125 : ℝ)) ∧
    -- 2. Exact Schwarzschild axial/polar decoupling of quartic_2 on +-branch (both 220 & 221)
    (q2Plus220Re 0 = 0 ∧ q2Plus220Im 0 = 0 ∧ det220Plus 0 = 0 ∧
     q2Plus221Re 0 = 0 ∧ q2Plus221Im 0 = 0 ∧ det221Plus 0 = 0) ∧
    -- 3. Exact strictly positive Schwarzschild determinants
    (det220Split 0 = (330028737 / 50000000000 : ℝ) ∧ 0 < det220Split 0 ∧
     det220FreqPair 0 = (165317607 / 5000000000 : ℝ) ∧ 0 < det220FreqPair 0 ∧
     det220Minus 0 = (206286823 / 12500000000 : ℝ) ∧ 0 < det220Minus 0 ∧
     0 < det221Split 0 ∧ 0 < det221FreqPair 0 ∧ 0 < det221Minus 0) ∧
    -- 4. Quantitative consistency with Phase 6 Schwarzschild fractional split (within 13/1000)
    (let ωR : ℝ := 3736716844 / 10000000000
     let ωI : ℝ := -(889623157 / 10000000000)
     |split220A0 0 / ωR - (-(23 / 100 : ℝ))| < (3 / 1000 : ℝ) ∧
     |split220B0 0 / ωR - (109 / 200 : ℝ)| < (13 / 1000 : ℝ) ∧
     |split220A1 0 / ωI - (211 / 100 : ℝ)| < (11 / 1000 : ℝ) ∧
     |split220B1 0 / ωI - (-(317 / 80 : ℝ))| < (3 / 1000 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold q1Plus220Re q1Plus220Im q1Minus220Re q1Minus220Im q2Minus220Re q2Minus220Im
      split220A0 split220A1 split220B0 split220B1
    norm_num
  · unfold q2Plus220Re q2Plus220Im det220Plus q2Plus221Re q2Plus221Im det221Plus
    norm_num
  · unfold det220Split det220FreqPair det220Minus det221Split det221FreqPair det221Minus
    norm_num
  · dsimp only
    unfold split220A0 split220A1 split220B0 split220B1
    norm_num

/-- **Schwarzschild ($\chi = 0$) $+$-Parity Degenerate Ray Theorem (`kerr_chi_zero_plus_ray`)**:
At $\chi = 0$, because $(C\tilde{C})^2$ decouples from the $+$-parity branch (`q2Plus220 = (0, 0)`),
ANY causal 4D pure-$R^4$ UV completion forces the $+$-parity shift onto the exact third-quadrant ray:
$24437\,(M\Delta\text{Re}\,\omega_{220}^+) = 16614\,(M\Delta\text{Im}\,\omega_{220}^+)$,
with $M\Delta\text{Re}\,\omega_{220}^+(0) \le 0$ and $M\Delta\text{Im}\,\omega_{220}^+(0) \le 0$. -/
theorem kerr_chi_zero_plus_ray {M R κ : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) :
    kerr220PlusRe S R κ 0 ≤ 0 ∧
    kerr220PlusIm S R κ 0 ≤ 0 ∧
    (24437 : ℝ) * kerr220PlusRe S R κ 0 = (16614 : ℝ) * kerr220PlusIm S R κ 0 := by
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  unfold kerr220PlusRe kerr220PlusIm
  have h0 := kerr_chi_zero_matches_schwarzschild
  rw [h0.1.1, h0.1.2.1, h0.2.1.1, h0.2.1.2.1]
  refine ⟨by linarith, by linarith, by ring⟩

/-- **Schwarzschild ($\chi = 0$) Isospectrality Wedge & Third-Quadrant Exclusion Theorem**:
Matches `RealWorld4D.bh_ringdown_isospectrality_causal_bound` in the $\chi \to 0$ limit of the
exact Cano et al. Kerr response polynomials: for ANY `S : Gravity4DSpectrum M`, $R > 0$,
$\kappa > 0$, and Schwarzschild GR frequency $(\omega_R > 0, \omega_I < 0)$, the fractional
isospectrality splitting $(\Delta_{\text{Re}}, \Delta_{\text{Im}}) = (M\Delta\text{Re}\,\omega_{\text{split}}/\omega_R,
M\Delta\text{Im}\,\omega_{\text{split}}/\omega_I)$ satisfies the exact causal wedge inequalities
AND **strictly excludes the entire third quadrant** ($\Delta_{\text{Re}} < 0 \land \Delta_{\text{Im}} < 0$)! -/
theorem kerr_chi_zero_split_excludes_third_quadrant {M R κ ωR ωI : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (hωR : 0 < ωR) (hωI : ωI < 0) :
    let dRe := kerr220SplitRe S R κ 0 / ωR
    let dIm := kerr220SplitIm S R κ 0 / ωI
    0 ≤ (1101 / 3125 : ℝ) * (ωR * dRe) - (19901 / 100000 : ℝ) * (ωI * dIm) ∧
    0 ≤ -(86759 / 1000000 : ℝ) * (ωI * dIm) + (93381 / 500000 : ℝ) * (ωR * dRe) ∧
    ¬ (dRe < 0 ∧ dIm < 0) := by
  intro dRe dIm
  have hu1 : 0 ≤ kerrCouplingU R κ S.c1_R4 := kerrCouplingU_nonneg hR hκ (r4_c1_nonneg S)
  have hu2 : 0 ≤ kerrCouplingU R κ S.c2_R4 := kerrCouplingU_nonneg hR hκ (r4_c2_nonneg S)
  have hωR_ne : ωR ≠ 0 := ne_of_gt hωR
  have hωI_ne : ωI ≠ 0 := ne_of_lt hωI
  have h0 := kerr_chi_zero_matches_schwarzschild
  have hre_eq : ωR * dRe =
      kerrCouplingU R κ S.c1_R4 * (-(86759 / 1000000 : ℝ)) +
      kerrCouplingU R κ S.c2_R4 * (19901 / 100000 : ℝ) := by
    dsimp [dRe]; unfold kerr220SplitRe
    rw [h0.1.2.2.2.2.2.2.1, h0.1.2.2.2.2.2.2.2.2.1]
    field_simp [hωR_ne]
  have him_eq : ωI * dIm =
      kerrCouplingU R κ S.c1_R4 * (-(93381 / 500000 : ℝ)) +
      kerrCouplingU R κ S.c2_R4 * (1101 / 3125 : ℝ) := by
    dsimp [dIm]; unfold kerr220SplitIm
    rw [h0.1.2.2.2.2.2.2.2.1, h0.1.2.2.2.2.2.2.2.2.2]
    field_simp [hωI_ne]
  have h1 : 0 ≤ (1101 / 3125 : ℝ) * (ωR * dRe) - (19901 / 100000 : ℝ) * (ωI * dIm) := by
    rw [hre_eq, him_eq]
    have hs : (1101 / 3125 : ℝ) *
        (kerrCouplingU R κ S.c1_R4 * (-(86759 / 1000000 : ℝ)) +
          kerrCouplingU R κ S.c2_R4 * (19901 / 100000 : ℝ)) -
        (19901 / 100000 : ℝ) *
        (kerrCouplingU R κ S.c1_R4 * (-(93381 / 500000 : ℝ)) +
          kerrCouplingU R κ S.c2_R4 * (1101 / 3125 : ℝ)) =
        (330028737 / 50000000000 : ℝ) * kerrCouplingU R κ S.c1_R4 := by ring
    rw [hs]; positivity
  have h2 : 0 ≤ -(86759 / 1000000 : ℝ) * (ωI * dIm) + (93381 / 500000 : ℝ) * (ωR * dRe) := by
    rw [hre_eq, him_eq]
    have hs : -(86759 / 1000000 : ℝ) *
        (kerrCouplingU R κ S.c1_R4 * (-(93381 / 500000 : ℝ)) +
          kerrCouplingU R κ S.c2_R4 * (1101 / 3125 : ℝ)) +
        (93381 / 500000 : ℝ) *
        (kerrCouplingU R κ S.c1_R4 * (-(86759 / 1000000 : ℝ)) +
          kerrCouplingU R κ S.c2_R4 * (19901 / 100000 : ℝ)) =
        (330028737 / 50000000000 : ℝ) * kerrCouplingU R κ S.c2_R4 := by ring
    rw [hs]; positivity
  refine ⟨h1, h2, ?_⟩
  rintro ⟨hRe_neg, hIm_neg⟩
  have hre_neg : ωR * dRe < 0 := mul_neg_of_pos_of_neg hωR hRe_neg
  have him_pos : 0 < ωI * dIm := mul_pos_of_neg_of_neg hωI hIm_neg
  linarith

end GravBootstrap

