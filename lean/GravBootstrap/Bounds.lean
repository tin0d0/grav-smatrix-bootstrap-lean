import GravBootstrap.SumRules

/-!
# Rigorous Gravitational EFT Bounds (Fully Kernel-Verified)

This module proves rigorous two-sided bounds on the Wilson coefficients $(g_0, g_2, g_3, g_4, g_5, g_6)$
of the $\mathcal{R}^4$-stripped maximally supersymmetric 4-graviton amplitude for every unitary
UV completion (`Spectrum D`) with mass gap $M = 1$ in $D \ge 4$ spacetime dimensions.

## Proven Theorems
1. **Universal Positivity & Hierarchy ($D \ge 4$, no null constraints):**
   - `g0_nonneg`, `g2_nonneg`, `g4_nonneg`, `g6_nonneg`
   - `g2_le_half_g0` ($0 \le g_2 \le \frac{1}{2} g_0$)
   - `g4_le_half_g2`, `g4_le_quarter_g0` ($0 \le g_4 \le \frac{1}{2} g_2 \le \frac{1}{4} g_0$)
   - `g6_le_half_g4` ($0 \le g_6 \le \frac{1}{2} g_4$)
   - `g3_le_three_g2`, `g3_le_three_halves_g0` ($g_3 \le 3 g_2 \le \frac{3}{2} g_0$)
   - `g5_le_five_g4` ($g_5 \le 5 g_4$)
   - **Non-linear Hankel Moment Inequalities**: `g2_sq_le_g0_mul_g4` ($g_2^2 \le g_0 g_4$) and
     `g4_sq_le_g2_mul_g6` ($g_4^2 \le g_2 g_6$).

2. **Universal Closed-Form Crossing-Null Bounds (all $D \ge 4$):**
   - `g3_lower_g0_X2`: $-\frac{1}{9} g_0 \le g_3$ (from $X_2 = 0$ alone, via SOS $(m^2-3)^2(2m^2+3)$).
   - `g3_lower_g2_X3`: $-\frac{5D - 2}{4(D - 1)} g_2 \le g_3 \le 3 g_2$ (from $X_3 = 0$ alone).
   - `g3_lower_g0_X3`: $-\frac{2}{243}\left(\frac{5D - 2}{3D - 2}\right)^3 g_0 \le g_3$ (from $X_3 = 0$ alone).
   - `g5_lower_g4_X5a`: $-\frac{17D^2 + 34D + 24}{3(D - 2)(D + 4)} g_4 \le g_5 \le 5 g_4$ (from $X_{5a} = 0$ alone, purely $B_1, B_2$).

3. **Sharp Dimension-Specific $g_3 / g_0$ Upper Bounds (from $X_2 = X_3 = 0$):**
   - `g3_upper_D4`: $g_3 \le \frac{67}{50} g_0 = 1.34\, g_0$
   - `g3_upper_D5`: $g_3 \le \frac{263}{200} g_0 = 1.315\, g_0$
   - `g3_upper_D6`: $g_3 \le \frac{13}{10} g_0 = 1.30\, g_0$
   - `g3_upper_D10`: $g_3 \le \frac{127}{100} g_0 = 1.27\, g_0$ (Virasoro–Shapiro sits at $\zeta(3) \approx 1.2021\, g_0$).

4. **Ultra-Sharp Degree-4 Rational Certificate Bounds (`checkDeg4Bernstein_sound`):**
   - Kernel-checked computable Bernstein + shifted-spin ($J \ge 8$) certificate verifier.
   - `g3_lower_deg4_D4`: $-\frac{25}{16458} g_0 \le g_3$
   - `g3_lower_deg4_D5`: $-\frac{440}{296463} g_0 \le g_3$
   - `g3_lower_deg4_D6`: $-\frac{5}{3426} g_0 \le g_3$
   - `g3_lower_deg4_D10`: $-\frac{20}{14259} g_0 \le g_3$

5. **Graviton-Pole $8\pi G = 1$ Smeared Bound Ratio (`gravEFTBound_eval` & `g0_upper_grav_Dge5`):**
   - Exact rational EFT ratio $C_G / c_0 = \frac{140000}{4671}$ at smearing cutoff $a = 9/10$.
-/

namespace GravBootstrap

open Spectrum

noncomputable section

/-! ### Section 1: Universal Positivity, Hierarchy, and Hankel Moment Bounds ($D \ge 4$) -/

section UniversalZeroNull

variable {D : ℕ} (S : Spectrum D)

theorem g0_nonneg : 0 ≤ S.g0 := by
  apply S.spectralAvg_nonneg
  intro m2 hm2 _ _
  unfold k_g0
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

theorem g2_nonneg : 0 ≤ S.g2 := by
  apply S.spectralAvg_nonneg
  intro m2 hm2 _ _
  unfold k_g2
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

theorem g4_nonneg : 0 ≤ S.g4 := by
  apply S.spectralAvg_nonneg
  intro m2 hm2 _ _
  unfold k_g4
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

theorem g6_nonneg : 0 ≤ S.g6 := by
  apply S.spectralAvg_nonneg
  intro m2 hm2 _ _
  unfold k_g6
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

theorem g2_le_half_g0 : S.g2 ≤ (1 / 2 : ℝ) * S.g0 := by
  have h : S.g2 ≤ S.spectralAvg (fun m2 J => (1 / 2 : ℝ) * k_g0 m2 J) := by
    apply S.spectralAvg_mono
    intro m2 hm2 _ _
    unfold k_g2 k_g0
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have h1 : m2 ≤ m2 ^ 3 := by
      have hm2sq : 1 ≤ m2 ^ 2 := by nlinarith
      nlinarith
    rw [show (1 / 2 : ℝ) * (2 / m2) = 1 / m2 by ring]
    exact one_div_le_one_div_of_le hm_pos h1
  rw [S.spectralAvg_smul] at h
  exact h

theorem g4_le_half_g2 : S.g4 ≤ (1 / 2 : ℝ) * S.g2 := by
  have h : S.g4 ≤ S.spectralAvg (fun m2 J => (1 / 2 : ℝ) * k_g2 m2 J) := by
    apply S.spectralAvg_mono
    intro m2 hm2 _ _
    unfold k_g4 k_g2
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hm3 : 0 < m2 ^ 3 := by positivity
    have h1 : 2 * m2 ^ 3 ≤ 2 * m2 ^ 5 := by
      have : m2 ^ 3 * 1 ≤ m2 ^ 3 * m2 ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hm3)
      nlinarith
    rw [show (1 / 2 : ℝ) * (1 / m2 ^ 3) = 1 / (2 * m2 ^ 3) by ring]
    exact one_div_le_one_div_of_le (by positivity) h1
  rw [S.spectralAvg_smul] at h
  exact h

theorem g4_le_quarter_g0 : S.g4 ≤ (1 / 4 : ℝ) * S.g0 := by
  linarith [g4_le_half_g2 S, g2_le_half_g0 S]

theorem g6_le_half_g4 : S.g6 ≤ (1 / 2 : ℝ) * S.g4 := by
  have h : S.g6 ≤ S.spectralAvg (fun m2 J => (1 / 2 : ℝ) * k_g4 m2 J) := by
    apply S.spectralAvg_mono
    intro m2 hm2 _ _
    unfold k_g6 k_g4
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hm5 : 0 < m2 ^ 5 := by positivity
    have h1 : 4 * m2 ^ 5 ≤ 4 * m2 ^ 7 := by
      have : m2 ^ 5 * 1 ≤ m2 ^ 5 * m2 ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hm5)
      nlinarith
    rw [show (1 / 2 : ℝ) * (1 / (2 * m2 ^ 5)) = 1 / (4 * m2 ^ 5) by ring]
    exact one_div_le_one_div_of_le (by positivity) h1
  rw [S.spectralAvg_smul] at h
  exact h

theorem g3_le_three_g2 (hD : 4 ≤ D) : S.g3 ≤ 3 * S.g2 := by
  have h : S.g3 ≤ S.spectralAvg (fun m2 J => 3 * k_g2 m2 J) := by
    apply S.spectralAvg_mono
    intro m2 hm2 J _
    unfold k_g3 k_g2
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hv1 : 0 ≤ vCoeff D J 1 := vCoeff_nonneg hD J 1
    have h1 : (3 - 4 * vCoeff D J 1) / m2 ^ 4 ≤ 3 / m2 ^ 4 := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 3 / m2 ^ 4 ≤ 3 * (1 / m2 ^ 3) := by
      rw [show 3 * (1 / m2 ^ 3) = 3 / m2 ^ 3 by ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : m2 ^ 3 * 1 ≤ m2 ^ 3 * m2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
      nlinarith
    linarith
  rw [S.spectralAvg_smul] at h
  exact h

theorem g3_le_three_halves_g0 (hD : 4 ≤ D) : S.g3 ≤ (3 / 2 : ℝ) * S.g0 := by
  linarith [g3_le_three_g2 S hD, g2_le_half_g0 S]

theorem g5_le_five_g4 (hD : 4 ≤ D) : S.g5 ≤ 5 * S.g4 := by
  have h : S.g5 ≤ S.spectralAvg (fun m2 J => 5 * k_g4 m2 J) := by
    apply S.spectralAvg_mono
    intro m2 hm2 J _
    unfold k_g5 k_g4
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hv1 : 0 ≤ vCoeff D J 1 := vCoeff_nonneg hD J 1
    have h1 : (5 - 4 * vCoeff D J 1) / (2 * m2 ^ 6) ≤ 5 / (2 * m2 ^ 6) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 5 / (2 * m2 ^ 6) ≤ 5 * (1 / (2 * m2 ^ 5)) := by
      rw [show 5 * (1 / (2 * m2 ^ 5)) = 5 / (2 * m2 ^ 5) by ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : m2 ^ 5 * 1 ≤ m2 ^ 5 * m2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
      nlinarith
    linarith
  rw [S.spectralAvg_smul] at h
  exact h

/-- **Non-linear Hankel Moment Inequality 1**: $g_2^2 \le g_0 g_4$ for all $D \ge 4$. -/
theorem g2_sq_le_g0_mul_g4 : S.g2 ^ 2 ≤ S.g0 * S.g4 := by
  have hcs := S.spectralAvg_cauchy_schwarz
    (fun m2 _ => Real.sqrt 2 / Real.sqrt m2)
    (fun m2 _ => 1 / (Real.sqrt 2 * m2 ^ 2 * Real.sqrt m2))
  have hAB : S.spectralAvg (fun m2 _ =>
      (Real.sqrt 2 / Real.sqrt m2) * (1 / (Real.sqrt 2 * m2 ^ 2 * Real.sqrt m2))) = S.g2 := by
    apply S.spectralAvg_congr
    intro m2 hm2 _ _
    unfold k_g2
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsm : Real.sqrt m2 * Real.sqrt m2 = m2 := Real.mul_self_sqrt (le_of_lt hm_pos)
    have hsm_ne : Real.sqrt m2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
    have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
    field_simp [hs2, hsm_ne, hm_ne]
    nlinarith [hsm]
  have hA2 : S.spectralAvg (fun m2 _ => (Real.sqrt 2 / Real.sqrt m2) ^ 2) = S.g0 := by
    apply S.spectralAvg_congr
    intro m2 hm2 _ _
    unfold k_g0
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hm_pos)]
  have hB2 : S.spectralAvg (fun m2 _ => (1 / (Real.sqrt 2 * m2 ^ 2 * Real.sqrt m2)) ^ 2) = S.g4 := by
    apply S.spectralAvg_congr
    intro m2 hm2 _ _
    unfold k_g4
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hm_pos)]
    ring
  rw [hAB, hA2, hB2] at hcs
  exact hcs

/-- **Non-linear Hankel Moment Inequality 2**: $g_4^2 \le g_2 g_6$ for all $D \ge 4$. -/
theorem g4_sq_le_g2_mul_g6 : S.g4 ^ 2 ≤ S.g2 * S.g6 := by
  have hcs := S.spectralAvg_cauchy_schwarz
    (fun m2 _ => 1 / (m2 * Real.sqrt m2))
    (fun m2 _ => 1 / (2 * m2 ^ 3 * Real.sqrt m2))
  have hAB : S.spectralAvg (fun m2 _ =>
      (1 / (m2 * Real.sqrt m2)) * (1 / (2 * m2 ^ 3 * Real.sqrt m2))) = S.g4 := by
    apply S.spectralAvg_congr
    intro m2 hm2 _ _
    unfold k_g4
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hsm : Real.sqrt m2 * Real.sqrt m2 = m2 := Real.mul_self_sqrt (le_of_lt hm_pos)
    have hsm_ne : Real.sqrt m2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
    have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
    field_simp [hsm_ne, hm_ne]
    nlinarith [hsm]
  have hA2 : S.spectralAvg (fun m2 _ => (1 / (m2 * Real.sqrt m2)) ^ 2) = S.g2 := by
    apply S.spectralAvg_congr
    intro m2 hm2 _ _
    unfold k_g2
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    ring
  have hB2 : S.spectralAvg (fun m2 _ => (1 / (2 * m2 ^ 3 * Real.sqrt m2)) ^ 2) = S.g6 := by
    apply S.spectralAvg_congr
    intro m2 hm2 _ _
    unfold k_g6
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    ring
  rw [hAB, hA2, hB2] at hcs
  exact hcs

end UniversalZeroNull

/-! ### Section 2: Universal Closed-Form Crossing-Null Bounds (All $D \ge 4$) -/

section UniversalNullBounds

variable {D : ℕ} (S : Spectrum D)

/-- **Universal $X_2$ Lower Bound on $g_3 / g_0$** (all $D \ge 4$):
$$-\frac{1}{9} g_0 \le g_3.$$
Uses ONLY the lowest crossing null constraint $X_2 = 0$, via the exact sum-of-squares identity
$2 m^6 - 9 m^4 + 27 = (m^2 - 3)^2 (2 m^2 + 3) \ge 0$. -/
theorem g3_lower_g0_X2 (hD : 4 ≤ D) (hX2 : S.X2 = 0) :
    -(1 / 9 : ℝ) * S.g0 ≤ S.g3 := by
  have h0 : 0 ≤ S.spectralAvg (fun m2 J => (1 / 9 : ℝ) * k_g0 m2 J + k_X2 D m2 J + k_g3 D m2 J) := by
    apply S.spectralAvg_nonneg
    intro m2 hm2 J _
    unfold k_g0 k_X2 k_g3
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
    have hv1 : 0 ≤ vCoeff D J 1 := vCoeff_nonneg hD J 1
    have hcomb : (1 / 9 : ℝ) * (2 / m2) + (4 * vCoeff D J 1 - 1) / m2 ^ 2 +
        (3 - 4 * vCoeff D J 1) / m2 ^ 4 =
        ((m2 - 3) ^ 2 * (2 * m2 + 3) + 36 * vCoeff D J 1 * (m2 ^ 2 - 1)) / (9 * m2 ^ 4) := by
      field_simp [hm_ne]
      ring
    rw [hcomb]
    apply div_nonneg
    · have hm2_sub : 0 ≤ m2 ^ 2 - 1 := by nlinarith
      nlinarith [sq_nonneg (m2 - 3)]
    · positivity
  rw [S.spectralAvg_add, S.spectralAvg_add, S.spectralAvg_smul] at h0
  change 0 ≤ (1 / 9 : ℝ) * S.g0 + S.X2 + S.g3 at h0
  rw [hX2] at h0
  linarith

/-- Helper inequality for $J \ge 4$: $8 v_{J,2}^{(D)} - 2 v_{J,1}^{(D)} - 1 \ge 8 v_{J,1}^{(D)} - 1$. -/
private lemma x3_ge_linear_of_ge_four {D : ℕ} (hD : 4 ≤ D) {J : ℕ} (hJ4 : 4 ≤ J) :
    10 * vCoeff D J 1 ≤ 8 * vCoeff D J 2 - 2 * vCoeff D J 1 := by
  rw [vCoeff_one, vCoeff_two hD]
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hD0 : 0 < (D : ℝ) := dim_pos hD
  have hJ2 : 4 * ((D : ℝ) + 1) ≤ casimir D J := by
    rw [← casimir_four D]
    exact casimir_mono hD hJ4
  have hJ2_nn : 0 ≤ casimir D J := casimir_nonneg hD J
  have hsub : 3 * (D : ℝ) + 6 ≤ casimir D J - ((D : ℝ) - 2) := by linarith
  have hdiff : 8 * (casimir D J * (casimir D J - ((D : ℝ) - 2)) / (2 * ((D : ℝ) - 2) * (D : ℝ))) -
      2 * (casimir D J / ((D : ℝ) - 2)) - 10 * (casimir D J / ((D : ℝ) - 2)) =
      4 * casimir D J * (casimir D J - (4 * (D : ℝ) - 2)) / (((D : ℝ) - 2) * (D : ℝ)) := by
    have hD2ne : (D : ℝ) - 2 ≠ 0 := ne_of_gt hD2
    have hD0ne : (D : ℝ) ≠ 0 := ne_of_gt hD0
    field_simp [hD2ne, hD0ne]
    ring
  have hge : 0 ≤ 4 * casimir D J * (casimir D J - (4 * (D : ℝ) - 2)) / (((D : ℝ) - 2) * (D : ℝ)) := by
    apply div_nonneg
    · have : 0 ≤ casimir D J - (4 * (D : ℝ) - 2) := by linarith
      nlinarith
    · positivity
  linarith

/-- **Universal $D$-Dependent Two-Sided Bound on $g_3 / g_2$** (all $D \ge 4$, using ONLY $X_3 = 0$):
$$-\frac{5D - 2}{4(D - 1)} g_2 \le g_3 \le 3 g_2.$$ -/
theorem g3_lower_g2_X3 (hD : 4 ≤ D) (hX3 : S.X3 = 0) :
    -((5 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * S.g2 ≤ S.g3 := by
  set c : ℝ := (5 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hD1 : 0 < (D : ℝ) - 1 := by linarith
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  have hc_gt1 : 1 < c := by
    unfold c
    rw [one_lt_div (by linarith)]
    linarith
  have h0 : 0 ≤ S.spectralAvg (fun m2 J => c * k_g2 m2 J + c * k_X3 D m2 J + k_g3 D m2 J) := by
    apply S.spectralAvg_nonneg
    intro m2 hm2 J hJ
    unfold k_g2 k_X3 k_g3
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
    have hcomb : c * (1 / m2 ^ 3) + c * ((8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) / m2 ^ 3) +
        (3 - 4 * vCoeff D J 1) / m2 ^ 4 =
        (m2 * (c * (8 * vCoeff D J 2 - 2 * vCoeff D J 1)) + (3 - 4 * vCoeff D J 1)) / m2 ^ 4 := by
      field_simp [hm_ne]
      ring
    rw [hcomb]
    apply div_nonneg _ (by positivity)
    rcases hJ with ⟨k, rfl⟩
    match k with
    | 0 =>
      simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
                 vCoeff_spin_zero (show 1 ≤ 1 by decide)]
      norm_num
    | 1 =>
      have h2 : (1 + 1 : ℕ) = 2 := rfl
      rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two hD]
      have hD2ne : (D : ℝ) - 2 ≠ 0 := ne_of_gt hD2
      have hD1ne : (D : ℝ) - 1 ≠ 0 := ne_of_gt hD1
      have hval : c * (8 * (((D : ℝ) - 1) / ((D : ℝ) - 2)) - 2 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2))) =
          (5 * (D : ℝ) - 2) / ((D : ℝ) - 2) := by
        unfold c
        field_simp [hD2ne, hD1ne]
        ring
      have h3 : 3 - 4 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2)) = -((5 * (D : ℝ) - 2) / ((D : ℝ) - 2)) := by
        field_simp [hD2ne]
        ring
      rw [hval, h3]
      have hpos : 0 ≤ (5 * (D : ℝ) - 2) / ((D : ℝ) - 2) := div_nonneg (by linarith) (le_of_lt hD2)
      nlinarith
    | k + 2 =>
      have hJ4 : 4 ≤ (k + 2) + (k + 2) := by omega
      have hx3 := x3_ge_linear_of_ge_four hD hJ4
      have hv1 : 0 ≤ vCoeff D ((k + 2) + (k + 2)) 1 := vCoeff_nonneg hD _ 1
      have hmul : 10 * vCoeff D ((k + 2) + (k + 2)) 1 ≤
          c * (8 * vCoeff D ((k + 2) + (k + 2)) 2 - 2 * vCoeff D ((k + 2) + (k + 2)) 1) := by
        nlinarith
      nlinarith
  rw [S.spectralAvg_add, S.spectralAvg_add, S.spectralAvg_smul, S.spectralAvg_smul] at h0
  change 0 ≤ c * S.g2 + c * S.X3 + S.g3 at h0
  rw [hX3] at h0
  linarith

theorem g3_lower_g2_D4 (S : Spectrum 4) (hX3 : S.X3 = 0) : -(3 / 2 : ℝ) * S.g2 ≤ S.g3 := by
  have h := g3_lower_g2_X3 S (by decide) hX3
  norm_num at h
  linarith

theorem g3_lower_g2_D10 (S : Spectrum 10) (hX3 : S.X3 = 0) : -(4 / 3 : ℝ) * S.g2 ≤ S.g3 := by
  have h := g3_lower_g2_X3 S (by decide) hX3
  norm_num at h
  linarith

/-- **Universal $D$-Dependent Closed-Form Lower Bound on $g_3 / g_0$** (all $D \ge 4$, using ONLY $X_3 = 0$):
$$-\frac{2}{243}\left(\frac{5D - 2}{3D - 2}\right)^3 g_0 \le g_3.$$
Beat $-1/9 \approx -0.1111$ down to $-6/125 = -0.048$ in $D=4$ and $-128/3087 \approx -0.0415$ in $D=10$,
via the exact sum-of-squares identity $\frac{4}{243} a_3^3 - a_3 x^2 + 3 x^3 = \frac{1}{243}(9x - 2 a_3)^2 (9x + a_3)$. -/
theorem g3_lower_g0_X3 (hD : 4 ≤ D) (hX3 : S.X3 = 0) :
    -((2 / 243 : ℝ) * ((5 * (D : ℝ) - 2) / (3 * (D : ℝ) - 2)) ^ 3) * S.g0 ≤ S.g3 := by
  set a3 : ℝ := (5 * (D : ℝ) - 2) / (3 * (D : ℝ) - 2)
  set c : ℝ := (2 / 243 : ℝ) * a3 ^ 3
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have h3D2 : 0 < 3 * (D : ℝ) - 2 := by linarith
  have ha3_pos : 0 < a3 := div_pos (by linarith) h3D2
  have ha3_gt1 : 1 < a3 := by
    unfold a3
    rw [one_lt_div h3D2]
    linarith
  have hc_pos : 0 < c := by unfold c; positivity
  have h0 : 0 ≤ S.spectralAvg (fun m2 J => c * k_g0 m2 J + a3 * k_X3 D m2 J + k_g3 D m2 J) := by
    apply S.spectralAvg_nonneg
    intro m2 hm2 J hJ
    unfold k_g0 k_X3 k_g3
    set x : ℝ := 1 / m2
    have hx_pos : 0 < x := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hm2)
    have hx_le1 : x ≤ 1 := by rw [div_le_one (lt_of_lt_of_le zero_lt_one hm2)]; exact hm2
    have hm_ne : m2 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hm2)
    have hrew : c * (2 / m2) + a3 * ((8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) / m2 ^ 3) +
        (3 - 4 * vCoeff D J 1) / m2 ^ 4 =
        x * (2 * c + a3 * (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) * x ^ 2 +
          (3 - 4 * vCoeff D J 1) * x ^ 3) := by
      unfold x
      field_simp [hm_ne]
    rw [hrew]
    apply mul_nonneg (le_of_lt hx_pos)
    rcases hJ with ⟨k, rfl⟩
    match k with
    | 0 =>
      simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
                 vCoeff_spin_zero (show 1 ≤ 1 by decide)]
      have hsos : 2 * c + a3 * (8 * 0 - 2 * 0 - 1) * x ^ 2 + (3 - 4 * 0) * x ^ 3 =
          (9 * x - 2 * a3) ^ 2 * (9 * x + a3) / 243 := by
        unfold c
        ring
      rw [hsos]
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (sq_nonneg _) (by linarith)
    | 1 =>
      have h2 : (1 + 1 : ℕ) = 2 := rfl
      rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two hD]
      have hD2ne : (D : ℝ) - 2 ≠ 0 := ne_of_gt hD2
      have h3D2ne : 3 * (D : ℝ) - 2 ≠ 0 := ne_of_gt h3D2
      have hmid : 8 * (((D : ℝ) - 1) / ((D : ℝ) - 2)) - 2 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2)) - 1 =
          (3 * (D : ℝ) - 2) / ((D : ℝ) - 2) := by
        field_simp [hD2ne]; ring
      have hval : a3 * (8 * (((D : ℝ) - 1) / ((D : ℝ) - 2)) - 2 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2)) - 1) =
          (5 * (D : ℝ) - 2) / ((D : ℝ) - 2) := by
        rw [hmid]; unfold a3; exact div_mul_div_cancel₀ h3D2ne
      have h3 : 3 - 4 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2)) = -((5 * (D : ℝ) - 2) / ((D : ℝ) - 2)) := by
        field_simp [hD2ne]
        ring
      rw [hval, h3]
      have hpos : 0 ≤ (5 * (D : ℝ) - 2) / ((D : ℝ) - 2) := div_nonneg (by linarith) (le_of_lt hD2)
      have hx23 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
      nlinarith
    | k + 2 =>
      have hJ4 : 4 ≤ (k + 2) + (k + 2) := by omega
      have hx3 := x3_ge_linear_of_ge_four hD hJ4
      have hv1 : 0 ≤ vCoeff D ((k + 2) + (k + 2)) 1 := vCoeff_nonneg hD _ 1
      have h1 : 4 * vCoeff D ((k + 2) + (k + 2)) 1 - 3 ≤
          a3 * (8 * vCoeff D ((k + 2) + (k + 2)) 2 - 2 * vCoeff D ((k + 2) + (k + 2)) 1 - 1) := by
        have : 10 * vCoeff D ((k + 2) + (k + 2)) 1 - 1 ≤
            8 * vCoeff D ((k + 2) + (k + 2)) 2 - 2 * vCoeff D ((k + 2) + (k + 2)) 1 - 1 := by linarith
        have hv1_ge : 4 ≤ vCoeff D ((k + 2) + (k + 2)) 1 := by
          rw [vCoeff_one]
          have hJ2 : 4 * ((D : ℝ) + 1) ≤ casimir D ((k + 2) + (k + 2)) := by
            rw [← casimir_four D]; exact casimir_mono hD hJ4
          rw [le_div_iff₀ hD2]
          linarith
        nlinarith
      have hpos_x3 : 0 ≤ a3 * (8 * vCoeff D ((k + 2) + (k + 2)) 2 - 2 * vCoeff D ((k + 2) + (k + 2)) 1 - 1) := by
        have hv1_ge : 4 ≤ vCoeff D ((k + 2) + (k + 2)) 1 := by
          rw [vCoeff_one]
          have hJ2 : 4 * ((D : ℝ) + 1) ≤ casimir D ((k + 2) + (k + 2)) := by
            rw [← casimir_four D]; exact casimir_mono hD hJ4
          rw [le_div_iff₀ hD2]
          linarith
        nlinarith
      have hx23 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
      have hx3_nn : 0 ≤ x ^ 3 := by positivity
      nlinarith
  rw [S.spectralAvg_add, S.spectralAvg_add, S.spectralAvg_smul, S.spectralAvg_smul] at h0
  change 0 ≤ c * S.g0 + a3 * S.X3 + S.g3 at h0
  rw [hX3] at h0
  linarith

theorem g3_lower_g0_X3_D4 (S : Spectrum 4) (hX3 : S.X3 = 0) : -(6 / 125 : ℝ) * S.g0 ≤ S.g3 := by
  have h := g3_lower_g0_X3 S (by decide) hX3
  norm_num at h
  linarith

theorem g3_lower_g0_X3_D10 (S : Spectrum 10) (hX3 : S.X3 = 0) : -(128 / 3087 : ℝ) * S.g0 ≤ S.g3 := by
  have h := g3_lower_g0_X3 S (by decide) hX3
  norm_num at h
  linarith

/-- **Universal Pure-$B_1/B_2$ Lower Bound on $g_5 / g_4$** (all $D \ge 4$, using ONLY $X_{5a} = 0$,
without differentiating $B_0(t)$!):
$$-\frac{17 D^2 + 34 D + 24}{3 (D - 2)(D + 4)} g_4 \le g_5 \le 5 g_4.$$ -/
theorem g5_lower_g4_X5a (hD : 4 ≤ D) (hX5a : S.X5a = 0) :
    -((17 * (D : ℝ) ^ 2 + 34 * (D : ℝ) + 24) / (3 * ((D : ℝ) - 2) * ((D : ℝ) + 4))) * S.g4 ≤ S.g5 := by
  set c : ℝ := (D : ℝ) / (3 * ((D : ℝ) + 4))
  set a : ℝ := (17 * (D : ℝ) ^ 2 + 34 * (D : ℝ) + 24) / (3 * ((D : ℝ) - 2) * ((D : ℝ) + 4))
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hD0 : 0 < (D : ℝ) := dim_pos hD
  have hD4 : 0 < (D : ℝ) + 4 := by linarith
  have hc_pos : 0 < c := by unfold c; positivity
  have ha_pos : 0 < a := by unfold a; positivity
  have h0 : 0 ≤ S.spectralAvg (fun m2 J => a * k_g4 m2 J + c * k_X5a D m2 J + k_g5 D m2 J) := by
    apply S.spectralAvg_nonneg
    intro m2 hm2 J hJ
    unfold k_g4 k_X5a k_g5
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
    have hcomb : a * (1 / (2 * m2 ^ 5)) + c * ((8 * vCoeff D J 2 - 6 * vCoeff D J 1) / m2 ^ 5) +
        (5 - 4 * vCoeff D J 1) / (2 * m2 ^ 6) =
        (m2 * (a + 2 * c * (8 * vCoeff D J 2 - 6 * vCoeff D J 1)) + (5 - 4 * vCoeff D J 1)) / (2 * m2 ^ 6) := by
      field_simp [hm_ne]
    rw [hcomb]
    apply div_nonneg _ (by positivity)
    rcases hJ with ⟨k, rfl⟩
    match k with
    | 0 =>
      simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
                 vCoeff_spin_zero (show 1 ≤ 1 by decide)]
      nlinarith
    | 1 =>
      have h2 : (1 + 1 : ℕ) = 2 := rfl
      rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two hD]
      have hD2ne : (D : ℝ) - 2 ≠ 0 := ne_of_gt hD2
      have hD4ne : (D : ℝ) + 4 ≠ 0 := ne_of_gt hD4
      have hcoeff : a + 2 * c * (8 * (((D : ℝ) - 1) / ((D : ℝ) - 2)) - 6 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2))) =
          (3 * (D : ℝ) + 2) / ((D : ℝ) - 2) := by
        unfold a c
        field_simp [hD2ne, hD4ne]
        ring
      have h5 : 5 - 4 * (2 * ((D : ℝ) - 1) / ((D : ℝ) - 2)) = -((3 * (D : ℝ) + 2) / ((D : ℝ) - 2)) := by
        field_simp [hD2ne]
        ring
      rw [hcoeff, h5]
      have hpos : 0 ≤ (3 * (D : ℝ) + 2) / ((D : ℝ) - 2) := by positivity
      nlinarith
    | k + 2 =>
      have hJ4 : 4 ≤ (k + 2) + (k + 2) := by omega
      have hJ2 : 4 * ((D : ℝ) + 1) ≤ casimir D ((k + 2) + (k + 2)) := by
        rw [← casimir_four D]; exact casimir_mono hD hJ4
      have hJ2_nn : 0 ≤ casimir D ((k + 2) + (k + 2)) := casimir_nonneg hD _
      have hstep : 4 * vCoeff D ((k + 2) + (k + 2)) 1 ≤
          2 * c * (8 * vCoeff D ((k + 2) + (k + 2)) 2 - 6 * vCoeff D ((k + 2) + (k + 2)) 1) := by
        rw [vCoeff_one, vCoeff_two hD]
        have hD2ne : (D : ℝ) - 2 ≠ 0 := ne_of_gt hD2
        have hD0ne : (D : ℝ) ≠ 0 := ne_of_gt hD0
        have hD4ne : (D : ℝ) + 4 ≠ 0 := ne_of_gt hD4
        have hid : 2 * c * (8 * (casimir D ((k + 2) + (k + 2)) * (casimir D ((k + 2) + (k + 2)) - ((D : ℝ) - 2)) /
              (2 * ((D : ℝ) - 2) * (D : ℝ))) -
            6 * (casimir D ((k + 2) + (k + 2)) / ((D : ℝ) - 2))) -
            4 * (casimir D ((k + 2) + (k + 2)) / ((D : ℝ) - 2)) =
            8 * casimir D ((k + 2) + (k + 2)) * (casimir D ((k + 2) + (k + 2)) - 4 * ((D : ℝ) + 1)) /
              (3 * ((D : ℝ) - 2) * ((D : ℝ) + 4)) := by
          unfold c
          field_simp [hD2ne, hD0ne, hD4ne]
          ring
        have hnn : 0 ≤ 8 * casimir D ((k + 2) + (k + 2)) *
            (casimir D ((k + 2) + (k + 2)) - 4 * ((D : ℝ) + 1)) /
            (3 * ((D : ℝ) - 2) * ((D : ℝ) + 4)) := by
          apply div_nonneg
          · have : 0 ≤ casimir D ((k + 2) + (k + 2)) - 4 * ((D : ℝ) + 1) := by linarith
            nlinarith
          · positivity
        linarith
      have hv1_nn : 0 ≤ vCoeff D ((k + 2) + (k + 2)) 1 := vCoeff_nonneg hD _ 1
      nlinarith
  rw [S.spectralAvg_add, S.spectralAvg_add, S.spectralAvg_smul, S.spectralAvg_smul] at h0
  change 0 ≤ a * S.g4 + c * S.X5a + S.g5 at h0
  rw [hX5a] at h0
  linarith

theorem g5_lower_g4_D4 (S : Spectrum 4) (hX5a : S.X5a = 0) : -9 * S.g4 ≤ S.g5 := by
  have h := g5_lower_g4_X5a S (by decide) hX5a
  norm_num at h
  linarith

theorem g5_lower_g4_D10 (S : Spectrum 10) (hX5a : S.X5a = 0) : -(43 / 7 : ℝ) * S.g4 ≤ S.g5 := by
  have h := g5_lower_g4_X5a S (by decide) hX5a
  norm_num at h
  linarith

end UniversalNullBounds

/-! ### Section 3: Sharp Dimension-Specific $g_3 / g_0$ Upper Bounds (from $X_2 = X_3 = 0$)

Beating the naive $g_3 \le \frac{3}{2} g_0$ bound down to $1.34\, g_0$ ($D=4$),
$1.315\, g_0$ ($D=5$), $1.30\, g_0$ ($D=6$), and $1.27\, g_0$ ($D=10$) — right above
Virasoro–Shapiro ($g_3^{\text{VS}} / g_0^{\text{VS}} = \zeta(3) \approx 1.2021$).
Each theorem is proved via exact SOS identities for $J \in \{0, 2, 4, 6, 8\}$ and an exact
positive quadratic discriminant for all $J \ge 10$. -/

section SharpUpperG3

/-- Reusable template for proving `g3 ≤ c * g0` from `X2 = 0` and `X3 = 0` via the reduced cubic
$G(x, J) = 2c + a_2(4 v_1 - 1) x + a_3(8 v_2 - 2 v_1 - 1) x^2 + (4 v_1 - 3) x^3 \ge 0$ on $x \in (0, 1]$. -/
private lemma g3_upper_from_X2_X3 {D : ℕ} (S : Spectrum D) (c a2 a3 : ℝ)
    (hX2 : S.X2 = 0) (hX3 : S.X3 = 0)
    (hG : ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ J : ℕ, Even J →
      0 ≤ 2 * c + a2 * (4 * vCoeff D J 1 - 1) * x +
          a3 * (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) * x ^ 2 +
          (4 * vCoeff D J 1 - 3) * x ^ 3) :
    S.g3 ≤ c * S.g0 := by
  have h0 : 0 ≤ S.spectralAvg (fun m2 J =>
      c * k_g0 m2 J - k_g3 D m2 J + a2 * k_X2 D m2 J + a3 * k_X3 D m2 J) := by
    apply S.spectralAvg_nonneg
    intro m2 hm2 J hJ
    unfold k_g0 k_g3 k_X2 k_X3
    set x : ℝ := 1 / m2
    have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
    have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
    have hx_pos : 0 < x := one_div_pos.mpr hm_pos
    have hx_le1 : x ≤ 1 := by rw [div_le_one hm_pos]; exact hm2
    have hrew : c * (2 / m2) - (3 - 4 * vCoeff D J 1) / m2 ^ 4 +
        a2 * ((4 * vCoeff D J 1 - 1) / m2 ^ 2) +
        a3 * ((8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) / m2 ^ 3) =
        x * (2 * c + a2 * (4 * vCoeff D J 1 - 1) * x +
          a3 * (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) * x ^ 2 +
          (4 * vCoeff D J 1 - 3) * x ^ 3) := by
      unfold x
      field_simp [hm_ne]
      ring
    rw [hrew]
    exact mul_nonneg (le_of_lt hx_pos) (hG x hx_pos hx_le1 J hJ)
  rw [S.spectralAvg_add, S.spectralAvg_add, S.spectralAvg_sub,
      S.spectralAvg_smul, S.spectralAvg_smul, S.spectralAvg_smul] at h0
  change 0 ≤ c * S.g0 - S.g3 + a2 * S.X2 + a3 * S.X3 at h0
  rw [hX2, hX3] at h0
  linarith

/-- Quadratic positivity helper: if $A > 0$, $C > 0$, and $4 A C \ge B^2$, then $A + B x + C x^2 \ge 0$ for all $x \in \mathbb{R}$. -/
private lemma quad_nonneg_of_disc {A B C x : ℝ} (hC : 0 < C) (hdisc : B ^ 2 ≤ 4 * A * C) :
    0 ≤ A + B * x + C * x ^ 2 := by
  have h1 : 4 * C * (A + B * x + C * x ^ 2) = (2 * C * x + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
  nlinarith [sq_nonneg (2 * C * x + B)]

/-- **Sharp $D = 4$ Upper Bound on $g_3 / g_0$**: $g_3 \le \frac{67}{50} g_0 = 1.34\, g_0$. -/
theorem g3_upper_D4 (S : Spectrum 4) (hX2 : S.X2 = 0) (hX3 : S.X3 = 0) :
    S.g3 ≤ (67 / 50 : ℝ) * S.g0 := by
  apply g3_upper_from_X2_X3 S (67 / 50) (-59 / 100) (27 / 100) hX2 hX3
  intro x hx0 hx1 J hJ
  rcases hJ with ⟨k, rfl⟩
  match k with
  | 0 =>
    simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
               vCoeff_spin_zero (show 1 ≤ 1 by decide)]
    have hid : 2 * (67 / 50 : ℝ) + (-59 / 100) * (4 * 0 - 1) * x +
        (27 / 100) * (8 * 0 - 2 * 0 - 1) * x ^ 2 + (4 * 0 - 3) * x ^ 3 =
        (1 - x) * (67 / 25 + (327 / 100) * x + 3 * x ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg x]
  | 1 =>
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two (by decide)]
    push_cast
    have hid : 2 * (67 / 50 : ℝ) + (-59 / 100) * (4 * (2 * ((4 : ℝ) - 1) / ((4 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * (((4 : ℝ) - 1) / ((4 : ℝ) - 2)) - 2 * (2 * ((4 : ℝ) - 1) / ((4 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (2 * ((4 : ℝ) - 1) / ((4 : ℝ) - 2)) - 3) * x ^ 3 =
        (9 * x + 171 / 20) * (x - 2 / 5) ^ 2 + (164 / 125 * (1 - x) + 111 / 500 * x) := by ring
    rw [hid]; nlinarith [sq_nonneg (x - 2 / 5)]
  | 2 =>
    have h4 : (2 + 2 : ℕ) = 4 := rfl
    rw [h4, vCoeff_one, vCoeff_two (by decide), casimir_four]
    push_cast
    have hid : 2 * (67 / 50 : ℝ) + (-59 / 100) * (4 * (4 * ((4 : ℝ) + 1) / ((4 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * (4 * ((4 : ℝ) + 1) * (4 * ((4 : ℝ) + 1) - ((4 : ℝ) - 2)) / (2 * ((4 : ℝ) - 2) * (4 : ℝ))) -
          2 * (4 * ((4 : ℝ) + 1) / ((4 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (4 * ((4 : ℝ) + 1) / ((4 : ℝ) - 2)) - 3) * x ^ 3 =
        (37 * x + 5847 / 100) * (x - 21 / 100) ^ 2 +
          (101473 / 1000000 * (1 - x) + 17173 / 1000000 * x) := by ring
    rw [hid]; nlinarith [sq_nonneg (x - 21 / 100)]
  | 3 =>
    have h6 : (3 + 3 : ℕ) = 6 := rfl
    rw [h6, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (67 / 50 : ℝ) +
        (-59 / 100) * (4 * ((6 : ℝ) * ((6 : ℝ) + (4 : ℝ) - 3) / ((4 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * ((6 : ℝ) * ((6 : ℝ) + (4 : ℝ) - 3) * ((6 : ℝ) * ((6 : ℝ) + (4 : ℝ) - 3) - ((4 : ℝ) - 2)) /
          (2 * ((4 : ℝ) - 2) * (4 : ℝ))) -
          2 * ((6 : ℝ) * ((6 : ℝ) + (4 : ℝ) - 3) / ((4 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((6 : ℝ) * ((6 : ℝ) + (4 : ℝ) - 3) / ((4 : ℝ) - 2)) - 3) * x ^ 3 =
        (81 * x + 1162863 / 5000) * (x - 1073 / 10000) ^ 2 +
          (750347 / 100000000 * x + 1162105073 / 500000000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 1073 / 10000)]
  | 4 =>
    have h8 : (4 + 4 : ℕ) = 8 := rfl
    rw [h8, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (67 / 50 : ℝ) +
        (-59 / 100) * (4 * ((8 : ℝ) * ((8 : ℝ) + (4 : ℝ) - 3) / ((4 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * ((8 : ℝ) * ((8 : ℝ) + (4 : ℝ) - 3) * ((8 : ℝ) * ((8 : ℝ) + (4 : ℝ) - 3) - ((4 : ℝ) - 2)) /
          (2 * ((4 : ℝ) - 2) * (4 : ℝ))) -
          2 * ((8 : ℝ) * ((8 : ℝ) + (4 : ℝ) - 3) / ((4 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((8 : ℝ) * ((8 : ℝ) + (4 : ℝ) - 3) / ((4 : ℝ) - 2)) - 3) * x ^ 3 =
        (141 * x + 847929 / 1250) * (x - 313 / 5000) ^ 2 +
          (150587 / 25000000 * x + 679243799 / 31250000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 313 / 5000)]
  | k + 5 =>
    -- All J >= 10: casimir D J >= 10 * 11 = 110; quadratic discriminant >= 0 and cubic term >= 0!
    rw [vCoeff_one, vCoeff_two (by decide)]
    set L : ℝ := casimir 4 ((k + 5) + (k + 5))
    have hL : 110 ≤ L := by
      have h10 : (110 : ℝ) = casimir 4 10 := by unfold casimir; norm_num
      rw [h10]
      exact casimir_mono (by decide) (by omega)
    have hcube : 0 ≤ (4 * (L / ((4 : ℝ) - 2)) - 3) * x ^ 3 := by
      have : 0 ≤ 4 * (L / ((4 : ℝ) - 2)) - 3 := by linarith
      exact mul_nonneg this (by positivity)
    have hC : 0 < (27 / 100 : ℝ) * (8 * (L * (L - ((4 : ℝ) - 2)) / (2 * ((4 : ℝ) - 2) * (4 : ℝ))) -
        2 * (L / ((4 : ℝ) - 2)) - 1) := by nlinarith
    have hdisc : ((-59 / 100 : ℝ) * (4 * (L / ((4 : ℝ) - 2)) - 1)) ^ 2 ≤
        4 * (2 * (67 / 50 : ℝ)) * ((27 / 100 : ℝ) *
          (8 * (L * (L - ((4 : ℝ) - 2)) / (2 * ((4 : ℝ) - 2) * (4 : ℝ))) -
            2 * (L / ((4 : ℝ) - 2)) - 1)) := by
      set w : ℝ := L - 110
      have hw : 0 ≤ w := by linarith
      have hL_eq : L = 110 + w := by linarith
      rw [hL_eq]
      nlinarith [sq_nonneg w]
    have hq := quad_nonneg_of_disc (x := x) hC hdisc
    linarith

/-- **Sharp $D = 5$ Upper Bound on $g_3 / g_0$**: $g_3 \le \frac{263}{200} g_0 = 1.315\, g_0$. -/
theorem g3_upper_D5 (S : Spectrum 5) (hX2 : S.X2 = 0) (hX3 : S.X3 = 0) :
    S.g3 ≤ (263 / 200 : ℝ) * S.g0 := by
  apply g3_upper_from_X2_X3 S (263 / 200) (-13 / 20) (7 / 25) hX2 hX3
  intro x hx0 hx1 J hJ
  rcases hJ with ⟨k, rfl⟩
  match k with
  | 0 =>
    simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
               vCoeff_spin_zero (show 1 ≤ 1 by decide)]
    have hid : 2 * (263 / 200 : ℝ) + (-13 / 20) * (4 * 0 - 1) * x +
        (7 / 25) * (8 * 0 - 2 * 0 - 1) * x ^ 2 + (4 * 0 - 3) * x ^ 3 =
        (1 - x) * (263 / 100 + (328 / 100) * x + 3 * x ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg x]
  | 1 =>
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two (by decide)]
    push_cast
    have hid : 2 * (263 / 200 : ℝ) + (-13 / 20) * (4 * (2 * ((5 : ℝ) - 1) / ((5 : ℝ) - 2)) - 1) * x +
        (7 / 25) * (8 * (((5 : ℝ) - 1) / ((5 : ℝ) - 2)) - 2 * (2 * ((5 : ℝ) - 1) / ((5 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (2 * ((5 : ℝ) - 1) / ((5 : ℝ) - 2)) - 3) * x ^ 3 =
        (23 / 3 * x + 222 / 25) * (x - 1 / 2) ^ 2 + (17 / 25 * x + 41 / 100) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 1 / 2)]
  | 2 =>
    have h4 : (2 + 2 : ℕ) = 4 := rfl
    rw [h4, vCoeff_one, vCoeff_two (by decide), casimir_four]
    push_cast
    have hid : 2 * (263 / 200 : ℝ) + (-13 / 20) * (4 * (4 * ((5 : ℝ) + 1) / ((5 : ℝ) - 2)) - 1) * x +
        (7 / 25) * (8 * (4 * ((5 : ℝ) + 1) * (4 * ((5 : ℝ) + 1) - ((5 : ℝ) - 2)) / (2 * ((5 : ℝ) - 2) * (5 : ℝ))) -
          2 * (4 * ((5 : ℝ) + 1) / ((5 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (4 * ((5 : ℝ) + 1) / ((5 : ℝ) - 2)) - 3) * x ^ 3 =
        (29 * x + 23251 / 500) * (x - 47 / 200) ^ 2 +
          (20883 / 200000 * x + 1238541 / 20000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 47 / 200)]
  | 3 =>
    have h6 : (3 + 3 : ℕ) = 6 := rfl
    rw [h6, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (263 / 200 : ℝ) +
        (-13 / 20) * (4 * ((6 : ℝ) * ((6 : ℝ) + (5 : ℝ) - 3) / ((5 : ℝ) - 2)) - 1) * x +
        (7 / 25) * (8 * ((6 : ℝ) * ((6 : ℝ) + (5 : ℝ) - 3) * ((6 : ℝ) * ((6 : ℝ) + (5 : ℝ) - 3) - ((5 : ℝ) - 2)) /
          (2 * ((5 : ℝ) - 2) * (5 : ℝ))) -
          2 * ((6 : ℝ) * ((6 : ℝ) + (5 : ℝ) - 3) / ((5 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((6 : ℝ) * ((6 : ℝ) + (5 : ℝ) - 3) / ((5 : ℝ) - 2)) - 3) * x ^ 3 =
        (61 * x + 836633 / 5000) * (x - 1253 / 10000) ^ 2 +
          (2434047 / 100000000 * x + 1478660303 / 500000000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 1253 / 10000)]
  | 4 =>
    have h8 : (4 + 4 : ℕ) = 8 := rfl
    rw [h8, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (263 / 200 : ℝ) +
        (-13 / 20) * (4 * ((8 : ℝ) * ((8 : ℝ) + (5 : ℝ) - 3) / ((5 : ℝ) - 2)) - 1) * x +
        (7 / 25) * (8 * ((8 : ℝ) * ((8 : ℝ) + (5 : ℝ) - 3) * ((8 : ℝ) * ((8 : ℝ) + (5 : ℝ) - 3) - ((5 : ℝ) - 2)) /
          (2 * ((5 : ℝ) - 2) * (5 : ℝ))) -
          2 * ((8 : ℝ) * ((8 : ℝ) + (5 : ℝ) - 3) / ((5 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((8 : ℝ) * ((8 : ℝ) + (5 : ℝ) - 3) / ((5 : ℝ) - 2)) - 3) * x ^ 3 =
        (311 / 3 * x + 3452747 / 7500) * (x - 377 / 5000) ^ 2 +
          (11290357 / 75000000 * x + 2389521637 / 187500000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 377 / 5000)]
  | k + 5 =>
    rw [vCoeff_one, vCoeff_two (by decide)]
    set L : ℝ := casimir 5 ((k + 5) + (k + 5))
    have hL : 120 ≤ L := by
      have h10 : (120 : ℝ) = casimir 5 10 := by unfold casimir; norm_num
      rw [h10]
      exact casimir_mono (by decide) (by omega)
    have hcube : 0 ≤ (4 * (L / ((5 : ℝ) - 2)) - 3) * x ^ 3 := by
      have : 0 ≤ 4 * (L / ((5 : ℝ) - 2)) - 3 := by linarith
      exact mul_nonneg this (by positivity)
    have hC : 0 < (7 / 25 : ℝ) * (8 * (L * (L - ((5 : ℝ) - 2)) / (2 * ((5 : ℝ) - 2) * (5 : ℝ))) -
        2 * (L / ((5 : ℝ) - 2)) - 1) := by nlinarith
    have hdisc : ((-13 / 20 : ℝ) * (4 * (L / ((5 : ℝ) - 2)) - 1)) ^ 2 ≤
        4 * (2 * (263 / 200 : ℝ)) * ((7 / 25 : ℝ) *
          (8 * (L * (L - ((5 : ℝ) - 2)) / (2 * ((5 : ℝ) - 2) * (5 : ℝ))) -
            2 * (L / ((5 : ℝ) - 2)) - 1)) := by
      set w : ℝ := L - 120
      have hw : 0 ≤ w := by linarith
      have hL_eq : L = 120 + w := by linarith
      rw [hL_eq]
      nlinarith [sq_nonneg w]
    have hq := quad_nonneg_of_disc (x := x) hC hdisc
    linarith

/-- **Sharp $D = 6$ Upper Bound on $g_3 / g_0$**: $g_3 \le \frac{13}{10} g_0 = 1.30\, g_0$. -/
theorem g3_upper_D6 (S : Spectrum 6) (hX2 : S.X2 = 0) (hX3 : S.X3 = 0) :
    S.g3 ≤ (13 / 10 : ℝ) * S.g0 := by
  apply g3_upper_from_X2_X3 S (13 / 10) (-67 / 100) (27 / 100) hX2 hX3
  intro x hx0 hx1 J hJ
  rcases hJ with ⟨k, rfl⟩
  match k with
  | 0 =>
    simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
               vCoeff_spin_zero (show 1 ≤ 1 by decide)]
    have hid : 2 * (13 / 10 : ℝ) + (-67 / 100) * (4 * 0 - 1) * x +
        (27 / 100) * (8 * 0 - 2 * 0 - 1) * x ^ 2 + (4 * 0 - 3) * x ^ 3 =
        (1 - x) * (13 / 5 + (327 / 100) * x + 3 * x ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg x]
  | 1 =>
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two (by decide)]
    push_cast
    have hid : 2 * (13 / 10 : ℝ) + (-67 / 100) * (4 * (2 * ((6 : ℝ) - 1) / ((6 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * (((6 : ℝ) - 1) / ((6 : ℝ) - 2)) - 2 * (2 * ((6 : ℝ) - 1) / ((6 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (2 * ((6 : ℝ) - 1) / ((6 : ℝ) - 2)) - 3) * x ^ 3 =
        (7 * x + 202 / 25) * (x - 1 / 2) ^ 2 + (3 / 10 * x + 29 / 50) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 1 / 2)]
  | 2 =>
    have h4 : (2 + 2 : ℕ) = 4 := rfl
    rw [h4, vCoeff_one, vCoeff_two (by decide), casimir_four]
    push_cast
    have hid : 2 * (13 / 10 : ℝ) + (-67 / 100) * (4 * (4 * ((6 : ℝ) + 1) / ((6 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * (4 * ((6 : ℝ) + 1) * (4 * ((6 : ℝ) + 1) - ((6 : ℝ) - 2)) / (2 * ((6 : ℝ) - 2) * (6 : ℝ))) -
          2 * (4 * ((6 : ℝ) + 1) / ((6 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (4 * ((6 : ℝ) + 1) / ((6 : ℝ) - 2)) - 3) * x ^ 3 =
        (25 * x + 1947 / 50) * (x - 51 / 200) ^ 2 +
          (5751 / 40000 * x + 135853 / 2000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 51 / 200)]
  | 3 =>
    have h6 : (3 + 3 : ℕ) = 6 := rfl
    rw [h6, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (13 / 10 : ℝ) +
        (-67 / 100) * (4 * ((6 : ℝ) * ((6 : ℝ) + (6 : ℝ) - 3) / ((6 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * ((6 : ℝ) * ((6 : ℝ) + (6 : ℝ) - 3) * ((6 : ℝ) * ((6 : ℝ) + (6 : ℝ) - 3) - ((6 : ℝ) - 2)) /
          (2 * ((6 : ℝ) - 2) * (6 : ℝ))) -
          2 * ((6 : ℝ) * ((6 : ℝ) + (6 : ℝ) - 3) / ((6 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((6 : ℝ) * ((6 : ℝ) + (6 : ℝ) - 3) / ((6 : ℝ) - 2)) - 3) * x ^ 3 =
        (51 * x + 802803 / 6250) * (x - 889 / 6250) ^ 2 +
          (293555237 / 244140625000 * (1 - x) + 93480237 / 244140625000 * x) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 889 / 6250)]
  | 4 =>
    have h8 : (4 + 4 : ℕ) = 8 := rfl
    rw [h8, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (13 / 10 : ℝ) +
        (-67 / 100) * (4 * ((8 : ℝ) * ((8 : ℝ) + (6 : ℝ) - 3) / ((6 : ℝ) - 2)) - 1) * x +
        (27 / 100) * (8 * ((8 : ℝ) * ((8 : ℝ) + (6 : ℝ) - 3) * ((8 : ℝ) * ((8 : ℝ) + (6 : ℝ) - 3) - ((6 : ℝ) - 2)) /
          (2 * ((6 : ℝ) - 2) * (6 : ℝ))) -
          2 * ((8 : ℝ) * ((8 : ℝ) + (6 : ℝ) - 3) / ((6 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((8 : ℝ) * ((8 : ℝ) + (6 : ℝ) - 3) / ((6 : ℝ) - 2)) - 3) * x ^ 3 =
        (85 * x + 6709 / 20) * (x - 11 / 125) ^ 2 +
          (1137 / 12500 * x + 711 / 312500) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 11 / 125)]
  | k + 5 =>
    rw [vCoeff_one, vCoeff_two (by decide)]
    set L : ℝ := casimir 6 ((k + 5) + (k + 5))
    have hL : 130 ≤ L := by
      have h10 : (130 : ℝ) = casimir 6 10 := by unfold casimir; norm_num
      rw [h10]
      exact casimir_mono (by decide) (by omega)
    have hcube : 0 ≤ (4 * (L / ((6 : ℝ) - 2)) - 3) * x ^ 3 := by
      have : 0 ≤ 4 * (L / ((6 : ℝ) - 2)) - 3 := by linarith
      exact mul_nonneg this (by positivity)
    have hC : 0 < (27 / 100 : ℝ) * (8 * (L * (L - ((6 : ℝ) - 2)) / (2 * ((6 : ℝ) - 2) * (6 : ℝ))) -
        2 * (L / ((6 : ℝ) - 2)) - 1) := by nlinarith
    have hdisc : ((-67 / 100 : ℝ) * (4 * (L / ((6 : ℝ) - 2)) - 1)) ^ 2 ≤
        4 * (2 * (13 / 10 : ℝ)) * ((27 / 100 : ℝ) *
          (8 * (L * (L - ((6 : ℝ) - 2)) / (2 * ((6 : ℝ) - 2) * (6 : ℝ))) -
            2 * (L / ((6 : ℝ) - 2)) - 1)) := by
      set w : ℝ := L - 130
      have hw : 0 ≤ w := by linarith
      have hL_eq : L = 130 + w := by linarith
      rw [hL_eq]
      nlinarith [sq_nonneg w]
    have hq := quad_nonneg_of_disc (x := x) hC hdisc
    linarith

/-- **Sharp $D = 10$ Upper Bound on $g_3 / g_0$**: $g_3 \le \frac{127}{100} g_0 = 1.27\, g_0$.
(Type II superstring Virasoro–Shapiro sits at $g_3^{\text{VS}} / g_0^{\text{VS}} = \zeta(3) \approx 1.20206$.) -/
theorem g3_upper_D10 (S : Spectrum 10) (hX2 : S.X2 = 0) (hX3 : S.X3 = 0) :
    S.g3 ≤ (127 / 100 : ℝ) * S.g0 := by
  apply g3_upper_from_X2_X3 S (127 / 100) (-77 / 100) (31 / 100) hX2 hX3
  intro x hx0 hx1 J hJ
  rcases hJ with ⟨k, rfl⟩
  match k with
  | 0 =>
    simp only [Nat.zero_add, vCoeff_spin_zero (show 1 ≤ 2 by decide),
               vCoeff_spin_zero (show 1 ≤ 1 by decide)]
    have hid : 2 * (127 / 100 : ℝ) + (-77 / 100) * (4 * 0 - 1) * x +
        (31 / 100) * (8 * 0 - 2 * 0 - 1) * x ^ 2 + (4 * 0 - 3) * x ^ 3 =
        (1 - x) * (127 / 50 + (331 / 100) * x + 3 * x ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg x]
  | 1 =>
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, vCoeff_one_spin_two, vCoeff_two_spin_two (by decide)]
    push_cast
    have hid : 2 * (127 / 100 : ℝ) + (-77 / 100) * (4 * (2 * ((10 : ℝ) - 1) / ((10 : ℝ) - 2)) - 1) * x +
        (31 / 100) * (8 * (((10 : ℝ) - 1) / ((10 : ℝ) - 2)) - 2 * (2 * ((10 : ℝ) - 1) / ((10 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (2 * ((10 : ℝ) - 1) / ((10 : ℝ) - 2)) - 3) * x ^ 3 =
        (6 * x + 1417 / 200) * (x - 1 / 2) ^ 2 + (123 / 160 * (1 - x) + 31 / 160 * x) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 1 / 2)]
  | 2 =>
    have h4 : (2 + 2 : ℕ) = 4 := rfl
    rw [h4, vCoeff_one, vCoeff_two (by decide), casimir_four]
    push_cast
    have hid : 2 * (127 / 100 : ℝ) + (-77 / 100) * (4 * (4 * ((10 : ℝ) + 1) / ((10 : ℝ) - 2)) - 1) * x +
        (31 / 100) * (8 * (4 * ((10 : ℝ) + 1) * (4 * ((10 : ℝ) + 1) - ((10 : ℝ) - 2)) / (2 * ((10 : ℝ) - 2) * (10 : ℝ))) -
          2 * (4 * ((10 : ℝ) + 1) / ((10 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * (4 * ((10 : ℝ) + 1) / ((10 : ℝ) - 2)) - 3) * x ^ 3 =
        (19 * x + 3934 / 125) * (x - 7 / 25) ^ 2 +
          (11343 / 156250 * (1 - x) + 11661 / 312500 * x) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 7 / 25)]
  | 3 =>
    have h6 : (3 + 3 : ℕ) = 6 := rfl
    rw [h6, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (127 / 100 : ℝ) +
        (-77 / 100) * (4 * ((6 : ℝ) * ((6 : ℝ) + (10 : ℝ) - 3) / ((10 : ℝ) - 2)) - 1) * x +
        (31 / 100) * (8 * ((6 : ℝ) * ((6 : ℝ) + (10 : ℝ) - 3) * ((6 : ℝ) * ((6 : ℝ) + (10 : ℝ) - 3) - ((10 : ℝ) - 2)) /
          (2 * ((10 : ℝ) - 2) * (10 : ℝ))) -
          2 * ((6 : ℝ) * ((6 : ℝ) + (10 : ℝ) - 3) / ((10 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((6 : ℝ) * ((6 : ℝ) + (10 : ℝ) - 3) / ((10 : ℝ) - 2)) - 3) * x ^ 3 =
        (36 * x + 451711 / 5000) * (x - 419 / 2500) ^ 2 +
          (71713 / 6250000 * x + 72165129 / 31250000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 419 / 2500)]
  | 4 =>
    have h8 : (4 + 4 : ℕ) = 8 := rfl
    rw [h8, vCoeff_one, vCoeff_two (by decide)]
    unfold casimir; push_cast
    have hid : 2 * (127 / 100 : ℝ) +
        (-77 / 100) * (4 * ((8 : ℝ) * ((8 : ℝ) + (10 : ℝ) - 3) / ((10 : ℝ) - 2)) - 1) * x +
        (31 / 100) * (8 * ((8 : ℝ) * ((8 : ℝ) + (10 : ℝ) - 3) * ((8 : ℝ) * ((8 : ℝ) + (10 : ℝ) - 3) - ((10 : ℝ) - 2)) /
          (2 * ((10 : ℝ) - 2) * (10 : ℝ))) -
          2 * ((8 : ℝ) * ((8 : ℝ) + (10 : ℝ) - 3) / ((10 : ℝ) - 2)) - 1) * x ^ 2 +
        (4 * ((8 : ℝ) * ((8 : ℝ) + (10 : ℝ) - 3) / ((10 : ℝ) - 2)) - 3) * x ^ 3 =
        (57 * x + 527897 / 2500) * (x - 273 / 2500) ^ 2 +
          (46109 / 6250000 * x + 343864487 / 15625000000) := by norm_num; ring
    rw [hid]; nlinarith [sq_nonneg (x - 273 / 2500)]
  | k + 5 =>
    rw [vCoeff_one, vCoeff_two (by decide)]
    set L : ℝ := casimir 10 ((k + 5) + (k + 5))
    have hL : 170 ≤ L := by
      have h10 : (170 : ℝ) = casimir 10 10 := by unfold casimir; norm_num
      rw [h10]
      exact casimir_mono (by decide) (by omega)
    have hcube : 0 ≤ (4 * (L / ((10 : ℝ) - 2)) - 3) * x ^ 3 := by
      have : 0 ≤ 4 * (L / ((10 : ℝ) - 2)) - 3 := by linarith
      exact mul_nonneg this (by positivity)
    have hC : 0 < (31 / 100 : ℝ) * (8 * (L * (L - ((10 : ℝ) - 2)) / (2 * ((10 : ℝ) - 2) * (10 : ℝ))) -
        2 * (L / ((10 : ℝ) - 2)) - 1) := by nlinarith
    have hdisc : ((-77 / 100 : ℝ) * (4 * (L / ((10 : ℝ) - 2)) - 1)) ^ 2 ≤
        4 * (2 * (127 / 100 : ℝ)) * ((31 / 100 : ℝ) *
          (8 * (L * (L - ((10 : ℝ) - 2)) / (2 * ((10 : ℝ) - 2) * (10 : ℝ))) -
            2 * (L / ((10 : ℝ) - 2)) - 1)) := by
      set w : ℝ := L - 170
      have hw : 0 ≤ w := by linarith
      have hL_eq : L = 170 + w := by linarith
      rw [hL_eq]
      nlinarith [sq_nonneg w]
    have hq := quad_nonneg_of_disc (x := x) hC hdisc
    linarith

end SharpUpperG3

end

/-! ### Section 4: Computable Kernel-Checked Degree-4 Bernstein Certificate Verifier

A general, 100% Lean-kernel-verified engine for proving arbitrary rational
degree-4 dual certificates (`DualCert` with `c5 = 0, a6a = 0`) over all $m^2 \ge 1$ and all
even spins $J \in 2\mathbb{N}$, by splitting $x = 1/m^2 \in (0, 1]$ into 4 subintervals
$[0, 1/4], [1/4, 1/2], [1/2, 3/4], [3/4, 1]$ and checking degree-4 Bernstein positivity for
$J \in \{0, 2, 4, 6\}$ and shifted-spin polynomial positivity in $w = J - 8 \ge 0$ for $J \ge 8$. -/

section Degree4BernsteinEngine

/-- Degree-4 Bernstein basis polynomial evaluator on `[lo, hi]`:
given `p(x) = a0 + a1*x + a2*x^2 + a3*x^3 + a4*x^4`, computes the 5 scaled Bernstein coefficients
`(B0, B1, B2, B3, B4)` such that
`((hi - lo)^4) * p(x) = B0*(hi-x)^4 + B1*(hi-x)^3*(x-lo) + B2*(hi-x)^2*(x-lo)^2 + B3*(hi-x)*(x-lo)^3 + B4*(x-lo)^4`. -/
def bernstein4Coeffs (lo hi a0 a1 a2 a3 a4 : ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  let B0 := a0 + a1 * lo + a2 * lo ^ 2 + a3 * lo ^ 3 + a4 * lo ^ 4
  let B1 := 4 * a0 + a1 * (3 * lo + hi) + a2 * (2 * lo ^ 2 + 2 * lo * hi) +
            a3 * (lo ^ 3 + 3 * lo ^ 2 * hi) + a4 * (4 * lo ^ 3 * hi)
  let B2 := 6 * a0 + a1 * (3 * lo + 3 * hi) + a2 * (lo ^ 2 + 4 * lo * hi + hi ^ 2) +
            a3 * (3 * lo ^ 2 * hi + 3 * lo * hi ^ 2) + a4 * (6 * lo ^ 2 * hi ^ 2)
  let B3 := 4 * a0 + a1 * (lo + 3 * hi) + a2 * (2 * lo * hi + 2 * hi ^ 2) +
            a3 * (3 * lo * hi ^ 2 + hi ^ 3) + a4 * (4 * lo * hi ^ 3)
  let B4 := a0 + a1 * hi + a2 * hi ^ 2 + a3 * hi ^ 3 + a4 * hi ^ 4
  (B0, B1, B2, B3, B4)

/-- Exact algebraic identity certifying `bernstein4Coeffs` over any commutative ring (`ℝ`). -/
lemma bernstein4_identity (lo hi a0 a1 a2 a3 a4 x : ℝ) :
    (hi - lo) ^ 4 * (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4) =
      (a0 + a1 * lo + a2 * lo ^ 2 + a3 * lo ^ 3 + a4 * lo ^ 4) * (hi - x) ^ 4 +
      (4 * a0 + a1 * (3 * lo + hi) + a2 * (2 * lo ^ 2 + 2 * lo * hi) +
        a3 * (lo ^ 3 + 3 * lo ^ 2 * hi) + a4 * (4 * lo ^ 3 * hi)) * (hi - x) ^ 3 * (x - lo) +
      (6 * a0 + a1 * (3 * lo + 3 * hi) + a2 * (lo ^ 2 + 4 * lo * hi + hi ^ 2) +
        a3 * (3 * lo ^ 2 * hi + 3 * lo * hi ^ 2) + a4 * (6 * lo ^ 2 * hi ^ 2)) * (hi - x) ^ 2 * (x - lo) ^ 2 +
      (4 * a0 + a1 * (lo + 3 * hi) + a2 * (2 * lo * hi + 2 * hi ^ 2) +
        a3 * (3 * lo * hi ^ 2 + hi ^ 3) + a4 * (4 * lo * hi ^ 3)) * (hi - x) * (x - lo) ^ 3 +
      (a0 + a1 * hi + a2 * hi ^ 2 + a3 * hi ^ 3 + a4 * hi ^ 4) * (x - lo) ^ 4 := by
  ring

/-- Positivity of a degree-4 polynomial on `[lo, hi]` from nonnegativity of its 5 Bernstein coefficients. -/
lemma poly4_nonneg_of_bernstein {lo hi a0 a1 a2 a3 a4 x : ℝ}
    (hlt : lo < hi) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h0 : 0 ≤ a0 + a1 * lo + a2 * lo ^ 2 + a3 * lo ^ 3 + a4 * lo ^ 4)
    (h1 : 0 ≤ 4 * a0 + a1 * (3 * lo + hi) + a2 * (2 * lo ^ 2 + 2 * lo * hi) +
              a3 * (lo ^ 3 + 3 * lo ^ 2 * hi) + a4 * (4 * lo ^ 3 * hi))
    (h2 : 0 ≤ 6 * a0 + a1 * (3 * lo + 3 * hi) + a2 * (lo ^ 2 + 4 * lo * hi + hi ^ 2) +
              a3 * (3 * lo ^ 2 * hi + 3 * lo * hi ^ 2) + a4 * (6 * lo ^ 2 * hi ^ 2))
    (h3 : 0 ≤ 4 * a0 + a1 * (lo + 3 * hi) + a2 * (2 * lo * hi + 2 * hi ^ 2) +
              a3 * (3 * lo * hi ^ 2 + hi ^ 3) + a4 * (4 * lo * hi ^ 3))
    (h4 : 0 ≤ a0 + a1 * hi + a2 * hi ^ 2 + a3 * hi ^ 3 + a4 * hi ^ 4) :
    0 ≤ a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 := by
  have hden : 0 < (hi - lo) ^ 4 := pow_pos (by linarith) 4
  have hprod : 0 ≤ (hi - lo) ^ 4 * (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4) := by
    rw [bernstein4_identity]
    have ha : 0 ≤ hi - x := by linarith
    have hb : 0 ≤ x - lo := by linarith
    have t0 : 0 ≤ (a0 + a1 * lo + a2 * lo ^ 2 + a3 * lo ^ 3 + a4 * lo ^ 4) * (hi - x) ^ 4 := by positivity
    have t1 : 0 ≤ (4 * a0 + a1 * (3 * lo + hi) + a2 * (2 * lo ^ 2 + 2 * lo * hi) +
        a3 * (lo ^ 3 + 3 * lo ^ 2 * hi) + a4 * (4 * lo ^ 3 * hi)) * (hi - x) ^ 3 * (x - lo) := by positivity
    have t2 : 0 ≤ (6 * a0 + a1 * (3 * lo + 3 * hi) + a2 * (lo ^ 2 + 4 * lo * hi + hi ^ 2) +
        a3 * (3 * lo ^ 2 * hi + 3 * lo * hi ^ 2) + a4 * (6 * lo ^ 2 * hi ^ 2)) * (hi - x) ^ 2 * (x - lo) ^ 2 := by positivity
    have t3 : 0 ≤ (4 * a0 + a1 * (lo + 3 * hi) + a2 * (2 * lo * hi + 2 * hi ^ 2) +
        a3 * (3 * lo * hi ^ 2 + hi ^ 3) + a4 * (4 * lo * hi ^ 3)) * (hi - x) * (x - lo) ^ 3 := by positivity
    have t4 : 0 ≤ (a0 + a1 * hi + a2 * hi ^ 2 + a3 * hi ^ 3 + a4 * hi ^ 4) * (x - lo) ^ 4 := by positivity
    linarith
  exact nonneg_of_mul_nonneg_right hprod hden

/-- Univariate rational polynomial arithmetic (coefficient list `[p_0, p_1, ..., p_n]`) for
computable kernel-checked shifted-spin verification. -/
def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : ℚ) (p : List ℚ) : List ℚ := p.map (fun a => c * a)

def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Real evaluation of a rational polynomial represented as a coefficient list. -/
noncomputable def polyEvalR (p : List ℚ) (w : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: tl => (a : ℝ) + w * polyEvalR tl w

lemma polyEvalR_add (p q : List ℚ) (w : ℝ) :
    polyEvalR (polyAdd p q) w = polyEvalR p w + polyEvalR q w := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEvalR]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEvalR]
    | cons b q =>
      simp only [polyAdd, polyEvalR, Rat.cast_add]
      rw [ih q]
      ring

lemma polyEvalR_scale (c : ℚ) (p : List ℚ) (w : ℝ) :
    polyEvalR (polyScale c p) w = (c : ℝ) * polyEvalR p w := by
  induction p with
  | nil => simp [polyScale, polyEvalR]
  | cons a p ih =>
    have hcons : polyScale c (a :: p) = (c * a) :: polyScale c p := rfl
    rw [hcons]
    simp only [polyEvalR, Rat.cast_mul]
    rw [ih]
    ring

lemma polyEvalR_mul (p q : List ℚ) (w : ℝ) :
    polyEvalR (polyMul p q) w = polyEvalR p w * polyEvalR q w := by
  induction p with
  | nil => simp [polyMul, polyEvalR]
  | cons a p ih =>
    simp only [polyMul, polyEvalR_add, polyEvalR_scale, polyEvalR, Rat.cast_zero, zero_add]
    rw [ih]
    ring

lemma polyEvalR_nonneg_of_all_nonneg (p : List ℚ) (hp : p.all (fun a => decide (0 ≤ a)) = true)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ polyEvalR p w := by
  induction p with
  | nil => simp [polyEvalR]
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [polyEvalR]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.1
    have htl : 0 ≤ polyEvalR tl w := ih hp.2
    nlinarith

/-- Rational polynomial $L(w) = (8 + w)(8 + w + D - 3) = 8(D+5) + (D+13)w + w^2$ in `w = J - 8`. -/
def casimirShiftPoly (D : ℕ) : List ℚ :=
  [8 * ((D : ℚ) + 5), (D : ℚ) + 13, 1]

lemma casimirShiftPoly_eval (D : ℕ) (w : ℝ) :
    polyEvalR (casimirShiftPoly D) w = (8 + w) * (8 + w + (D : ℝ) - 3) := by
  simp only [casimirShiftPoly, polyEvalR]
  push_cast
  ring

/-- Polynomials $v_{8+w, 1}, v_{8+w, 2}, v_{8+w, 3}, v_{8+w, 4}$ in $w = J - 8$. -/
def v1ShiftPoly (D : ℕ) : List ℚ :=
  polyScale (1 / ((D : ℚ) - 2)) (casimirShiftPoly D)

def v2ShiftPoly (D : ℕ) : List ℚ :=
  let L := casimirShiftPoly D
  let L1 := polyAdd L [-((D : ℚ) - 2)]
  polyScale (1 / (2 * ((D : ℚ) - 2) * (D : ℚ))) (polyMul L L1)

def v3ShiftPoly (D : ℕ) : List ℚ :=
  let L := casimirShiftPoly D
  let L1 := polyAdd L [-((D : ℚ) - 2)]
  let L2 := polyAdd L [-2 * ((D : ℚ) - 1)]
  polyScale (1 / (6 * ((D : ℚ) - 2) * (D : ℚ) * ((D : ℚ) + 2))) (polyMul (polyMul L L1) L2)

def v4ShiftPoly (D : ℕ) : List ℚ :=
  let L := casimirShiftPoly D
  let L1 := polyAdd L [-((D : ℚ) - 2)]
  let L2 := polyAdd L [-2 * ((D : ℚ) - 1)]
  let L3 := polyAdd L [-3 * (D : ℚ)]
  polyScale (1 / (24 * ((D : ℚ) - 2) * (D : ℚ) * ((D : ℚ) + 2) * ((D : ℚ) + 4)))
    (polyMul (polyMul (polyMul L L1) L2) L3)

lemma v1ShiftPoly_eval {D : ℕ} (hD : 4 ≤ D) (k : ℕ) :
    polyEvalR (v1ShiftPoly D) (k : ℝ) = vCoeff D (k + 8) 1 := by
  rw [v1ShiftPoly, polyEvalR_scale, casimirShiftPoly_eval, vCoeff_one]
  unfold casimir
  push_cast
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  field_simp [hD2]
  ring

lemma v2ShiftPoly_eval {D : ℕ} (hD : 4 ≤ D) (k : ℕ) :
    polyEvalR (v2ShiftPoly D) (k : ℝ) = vCoeff D (k + 8) 2 := by
  rw [v2ShiftPoly, polyEvalR_scale, polyEvalR_mul, polyEvalR_add, casimirShiftPoly_eval, vCoeff_two hD]
  simp only [polyEvalR, mul_zero, add_zero]
  unfold casimir
  push_cast
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  field_simp [hD2, hD0]
  ring

lemma v3ShiftPoly_eval {D : ℕ} (hD : 4 ≤ D) (k : ℕ) :
    polyEvalR (v3ShiftPoly D) (k : ℝ) = vCoeff D (k + 8) 3 := by
  rw [v3ShiftPoly, polyEvalR_scale, polyEvalR_mul, polyEvalR_mul, polyEvalR_add, polyEvalR_add,
      casimirShiftPoly_eval, vCoeff_three hD]
  simp only [polyEvalR, mul_zero, add_zero]
  unfold casimir
  push_cast
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by have := dim_pos hD; linarith
  field_simp [hD2, hD0, hDp2]
  ring

lemma v4ShiftPoly_eval {D : ℕ} (hD : 4 ≤ D) (k : ℕ) :
    polyEvalR (v4ShiftPoly D) (k : ℝ) = vCoeff D (k + 8) 4 := by
  rw [v4ShiftPoly, polyEvalR_scale, polyEvalR_mul, polyEvalR_mul, polyEvalR_mul,
      polyEvalR_add, polyEvalR_add, polyEvalR_add, casimirShiftPoly_eval, vCoeff_four hD]
  simp only [polyEvalR, mul_zero, add_zero]
  unfold casimir
  push_cast
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by have := dim_pos hD; linarith
  have hDp4 : (D : ℝ) + 4 ≠ 0 := by have := dim_pos hD; linarith
  field_simp [hD2, hD0, hDp2, hDp4]
  ring

/-- Polynomial coefficients `(P0(w), P1(w), P2(w), P3(w), P4(w))` of the reduced degree-4
polynomial $m^2 \cdot \text{cert.kernel}(D, m^2, 8+w) = \sum_{r=0}^{4} P_r(w) x^r$ ($x = 1/m^2$)
for any degree-4 `DualCert` (with `c5 = 0, a6a = 0`). -/
def certShiftCoeffs (D : ℕ) (cert : DualCert) :
    List ℚ × List ℚ × List ℚ × List ℚ × List ℚ :=
  let v1 := v1ShiftPoly D
  let v2 := v2ShiftPoly D
  let v3 := v3ShiftPoly D
  let v4 := v4ShiftPoly D
  let P0 := [2 * cert.c0]
  let P1 := polyScale cert.a2 (polyAdd (polyScale 4 v1) [-1])
  let P2 := polyAdd [cert.c2]
              (polyScale cert.a3 (polyAdd (polyAdd (polyScale 8 v2) (polyScale (-2) v1)) [-1]))
  let P3 := polyAdd (polyScale cert.c3 (polyAdd [3] (polyScale (-4) v1)))
              (polyScale cert.a4
                (polyAdd (polyAdd (polyAdd (polyScale 16 v3) (polyScale (-4) v2)) (polyScale 2 v1)) [-1]))
  let P4 := polyAdd (polyAdd [cert.c4 / 2]
              (polyScale cert.a5a (polyAdd (polyScale 8 v2) (polyScale (-6) v1))))
              (polyScale cert.a5b
                (polyAdd (polyAdd (polyAdd (polyAdd (polyScale 32 v4) (polyScale (-8) v3))
                  (polyScale 4 v2)) (polyScale (-2) v1)) [-1]))
  (P0, P1, P2, P3, P4)

/-- Exact evaluation of `vCoeff D J k` in `ℚ` for finite spin checks. -/
def vCoeffQ (D J k : ℕ) : ℚ :=
  let L : ℚ := (J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)
  match k with
  | 0 => 1
  | 1 => L / ((D : ℚ) - 2)
  | 2 => L * (L - ((D : ℚ) - 2)) / (2 * ((D : ℚ) - 2) * (D : ℚ))
  | 3 => L * (L - ((D : ℚ) - 2)) * (L - 2 * ((D : ℚ) - 1)) /
          (6 * ((D : ℚ) - 2) * (D : ℚ) * ((D : ℚ) + 2))
  | 4 => L * (L - ((D : ℚ) - 2)) * (L - 2 * ((D : ℚ) - 1)) * (L - 3 * (D : ℚ)) /
          (24 * ((D : ℚ) - 2) * (D : ℚ) * ((D : ℚ) + 2) * ((D : ℚ) + 4))
  | _ => 0

lemma vCoeffQ_cast {D : ℕ} (hD : 4 ≤ D) (J : ℕ) :
    ((vCoeffQ D J 1 : ℚ) : ℝ) = vCoeff D J 1 ∧
    ((vCoeffQ D J 2 : ℚ) : ℝ) = vCoeff D J 2 ∧
    ((vCoeffQ D J 3 : ℚ) : ℝ) = vCoeff D J 3 ∧
    ((vCoeffQ D J 4 : ℚ) : ℝ) = vCoeff D J 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [vCoeffQ, vCoeff_one, casimir]; push_cast; rfl
  · simp only [vCoeffQ, vCoeff_two hD, casimir]; push_cast; rfl
  · simp only [vCoeffQ, vCoeff_three hD, casimir]; push_cast; rfl
  · simp only [vCoeffQ, vCoeff_four hD, casimir]; push_cast; rfl

/-- Degree-4 polynomial coefficients in `x = 1/m^2` for a concrete spin `J`. -/
def certSpinCoeffs (D J : ℕ) (cert : DualCert) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  let v1 := vCoeffQ D J 1
  let v2 := vCoeffQ D J 2
  let v3 := vCoeffQ D J 3
  let v4 := vCoeffQ D J 4
  let a0 := 2 * cert.c0
  let a1 := cert.a2 * (4 * v1 - 1)
  let a2 := cert.c2 + cert.a3 * (8 * v2 - 2 * v1 - 1)
  let a3 := cert.c3 * (3 - 4 * v1) + cert.a4 * (16 * v3 - 4 * v2 + 2 * v1 - 1)
  let a4 := cert.c4 / 2 + cert.a5a * (8 * v2 - 6 * v1) +
            cert.a5b * (32 * v4 - 8 * v3 + 4 * v2 - 2 * v1 - 1)
  (a0, a1, a2, a3, a4)

/-- Checks all 5 Bernstein coefficients of a concrete degree-4 polynomial on `[lo, hi]` are `≥ 0`. -/
def checkIntervalSpin (lo hi : ℚ) (coeffs : ℚ × ℚ × ℚ × ℚ × ℚ) : Bool :=
  let (a0, a1, a2, a3, a4) := coeffs
  let (B0, B1, B2, B3, B4) := bernstein4Coeffs lo hi a0 a1 a2 a3 a4
  decide (0 ≤ B0) && decide (0 ≤ B1) && decide (0 ≤ B2) && decide (0 ≤ B3) && decide (0 ≤ B4)

/-- Computes the 5 Bernstein polynomials in `w = J - 8` on `[lo, hi]` and checks every
coefficient of every polynomial in `w` is `≥ 0`. -/
def checkIntervalTail (lo hi : ℚ)
    (P : List ℚ × List ℚ × List ℚ × List ℚ × List ℚ) : Bool :=
  let (P0, P1, P2, P3, P4) := P
  let B0 := polyAdd P0 (polyAdd (polyScale lo P1) (polyAdd (polyScale (lo ^ 2) P2)
              (polyAdd (polyScale (lo ^ 3) P3) (polyScale (lo ^ 4) P4))))
  let B1 := polyAdd (polyScale 4 P0) (polyAdd (polyScale (3 * lo + hi) P1)
              (polyAdd (polyScale (2 * lo ^ 2 + 2 * lo * hi) P2)
                (polyAdd (polyScale (lo ^ 3 + 3 * lo ^ 2 * hi) P3)
                  (polyScale (4 * lo ^ 3 * hi) P4))))
  let B2 := polyAdd (polyScale 6 P0) (polyAdd (polyScale (3 * lo + 3 * hi) P1)
              (polyAdd (polyScale (lo ^ 2 + 4 * lo * hi + hi ^ 2) P2)
                (polyAdd (polyScale (3 * lo ^ 2 * hi + 3 * lo * hi ^ 2) P3)
                  (polyScale (6 * lo ^ 2 * hi ^ 2) P4))))
  let B3 := polyAdd (polyScale 4 P0) (polyAdd (polyScale (lo + 3 * hi) P1)
              (polyAdd (polyScale (2 * lo * hi + 2 * hi ^ 2) P2)
                (polyAdd (polyScale (3 * lo * hi ^ 2 + hi ^ 3) P3)
                  (polyScale (4 * lo * hi ^ 3) P4))))
  let B4 := polyAdd P0 (polyAdd (polyScale hi P1) (polyAdd (polyScale (hi ^ 2) P2)
              (polyAdd (polyScale (hi ^ 3) P3) (polyScale (hi ^ 4) P4))))
  let nn (p : List ℚ) : Bool := p.all (fun a => decide (0 ≤ a))
  nn B0 && nn B1 && nn B2 && nn B3 && nn B4

/-- Complete computable checker for a degree-4 `DualCert` on 4 mass quarters and spins
`0, 2, 4, 6` plus all `J ≥ 8`. -/
def checkDeg4Bernstein (D : ℕ) (cert : DualCert) : Bool :=
  let quarters : List (ℚ × ℚ) := [(0, 1 / 4), (1 / 4, 1 / 2), (1 / 2, 3 / 4), (3 / 4, 1)]
  let finiteOk := ([0, 2, 4, 6] : List ℕ).all fun J =>
    let cs := certSpinCoeffs D J cert
    quarters.all fun (lo, hi) => checkIntervalSpin lo hi cs
  let tailP := certShiftCoeffs D cert
  let tailOk := quarters.all fun (lo, hi) => checkIntervalTail lo hi tailP
  finiteOk && tailOk

private lemma checkIntervalSpin_sound {lo hi : ℚ} (hlt : lo < hi)
    {a0 a1 a2 a3 a4 : ℚ}
    (hchk : checkIntervalSpin lo hi (a0, a1, a2, a3, a4) = true)
    {x : ℝ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    0 ≤ (a0 : ℝ) + (a1 : ℝ) * x + (a2 : ℝ) * x ^ 2 + (a3 : ℝ) * x ^ 3 + (a4 : ℝ) * x ^ 4 := by
  dsimp only [checkIntervalSpin, bernstein4Coeffs] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  apply poly4_nonneg_of_bernstein (by exact_mod_cast hlt) hlo hhi
  · exact_mod_cast of_decide_eq_true h0
  · exact_mod_cast of_decide_eq_true h1
  · exact_mod_cast of_decide_eq_true h2
  · exact_mod_cast of_decide_eq_true h3
  · exact_mod_cast of_decide_eq_true h4

private lemma checkIntervalTail_sound {lo hi : ℚ} (hlt : lo < hi)
    {P0 P1 P2 P3 P4 : List ℚ}
    (hchk : checkIntervalTail lo hi (P0, P1, P2, P3, P4) = true)
    {w x : ℝ} (hw : 0 ≤ w) (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    0 ≤ polyEvalR P0 w + polyEvalR P1 w * x + polyEvalR P2 w * x ^ 2 +
        polyEvalR P3 w * x ^ 3 + polyEvalR P4 w * x ^ 4 := by
  simp only [checkIntervalTail, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have e0 := polyEvalR_nonneg_of_all_nonneg _ h0 hw
  have e1 := polyEvalR_nonneg_of_all_nonneg _ h1 hw
  have e2 := polyEvalR_nonneg_of_all_nonneg _ h2 hw
  have e3 := polyEvalR_nonneg_of_all_nonneg _ h3 hw
  have e4 := polyEvalR_nonneg_of_all_nonneg _ h4 hw
  simp only [polyEvalR_add, polyEvalR_scale] at e0 e1 e2 e3 e4
  push_cast at e0 e1 e2 e3 e4
  apply poly4_nonneg_of_bernstein (by exact_mod_cast hlt) hlo hhi <;> linarith

/-- **Master Soundness Theorem for `checkDeg4Bernstein`**:
If `checkDeg4Bernstein D cert = true` (decided in the Lean kernel by pure rational arithmetic!)
and `cert.c5 = 0`, `cert.a6a = 0`, then `cert.kernel D m2 J ≥ 0` for ALL `m2 ≥ 1` and ALL even `J`. -/
theorem checkDeg4Bernstein_sound {D : ℕ} (hD : 4 ≤ D) (cert : DualCert)
    (hc5 : cert.c5 = 0) (ha6a : cert.a6a = 0)
    (hchk : checkDeg4Bernstein D cert = true) :
    ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ cert.kernel D m2 J := by
  intro m2 hm2 J hJ
  have hm_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  have hm_ne : m2 ≠ 0 := ne_of_gt hm_pos
  set x : ℝ := 1 / m2
  have hx0 : 0 < x := one_div_pos.mpr hm_pos
  have hx1 : x ≤ 1 := by rw [div_le_one hm_pos]; exact hm2
  -- Rewrite cert.kernel as x * (deg-4 poly in x)
  have hker : cert.kernel D m2 J =
      x * (2 * (cert.c0 : ℝ) +
        (cert.a2 : ℝ) * (4 * vCoeff D J 1 - 1) * x +
        ((cert.c2 : ℝ) + (cert.a3 : ℝ) * (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1)) * x ^ 2 +
        ((cert.c3 : ℝ) * (3 - 4 * vCoeff D J 1) +
          (cert.a4 : ℝ) * (16 * vCoeff D J 3 - 4 * vCoeff D J 2 + 2 * vCoeff D J 1 - 1)) * x ^ 3 +
        ((cert.c4 : ℝ) / 2 + (cert.a5a : ℝ) * (8 * vCoeff D J 2 - 6 * vCoeff D J 1) +
          (cert.a5b : ℝ) * (32 * vCoeff D J 4 - 8 * vCoeff D J 3 + 4 * vCoeff D J 2 -
            2 * vCoeff D J 1 - 1)) * x ^ 4) := by
    unfold DualCert.kernel k_g0 k_g2 k_g3 k_g4 k_g5 k_X2 k_X3 k_X4 k_X5a k_X5b k_X6a x
    rw [hc5, ha6a]
    simp only [Rat.cast_zero, zero_mul, add_zero]
    field_simp [hm_ne]
    ring
  rw [hker]
  apply mul_nonneg (le_of_lt hx0)
  -- Unpack checkDeg4Bernstein
  simp only [checkDeg4Bernstein, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hJ0, hJ2, hJ4, hJ6⟩, htail⟩
  -- Helper for splitting x ∈ (0, 1] across the 4 quarters
  have hspin : ∀ (Jv : ℕ) (hJv : checkIntervalSpin 0 (1 / 4) (certSpinCoeffs D Jv cert) = true ∧
      checkIntervalSpin (1 / 4) (1 / 2) (certSpinCoeffs D Jv cert) = true ∧
      checkIntervalSpin (1 / 2) (3 / 4) (certSpinCoeffs D Jv cert) = true ∧
      checkIntervalSpin (3 / 4) 1 (certSpinCoeffs D Jv cert) = true),
      0 ≤ 2 * (cert.c0 : ℝ) +
        (cert.a2 : ℝ) * (4 * vCoeff D Jv 1 - 1) * x +
        ((cert.c2 : ℝ) + (cert.a3 : ℝ) * (8 * vCoeff D Jv 2 - 2 * vCoeff D Jv 1 - 1)) * x ^ 2 +
        ((cert.c3 : ℝ) * (3 - 4 * vCoeff D Jv 1) +
          (cert.a4 : ℝ) * (16 * vCoeff D Jv 3 - 4 * vCoeff D Jv 2 + 2 * vCoeff D Jv 1 - 1)) * x ^ 3 +
        ((cert.c4 : ℝ) / 2 + (cert.a5a : ℝ) * (8 * vCoeff D Jv 2 - 6 * vCoeff D Jv 1) +
          (cert.a5b : ℝ) * (32 * vCoeff D Jv 4 - 8 * vCoeff D Jv 3 + 4 * vCoeff D Jv 2 -
            2 * vCoeff D Jv 1 - 1)) * x ^ 4 := by
    intro Jv hJv
    obtain ⟨hv1, hv2, hv3, hv4⟩ := vCoeffQ_cast hD Jv
    rw [← hv1, ← hv2, ← hv3, ← hv4]
    have hq : ∀ (lo hi : ℚ), lo < hi →
        checkIntervalSpin lo hi (certSpinCoeffs D Jv cert) = true →
        (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
        0 ≤ 2 * (cert.c0 : ℝ) +
          (cert.a2 : ℝ) * (4 * (vCoeffQ D Jv 1 : ℝ) - 1) * x +
          ((cert.c2 : ℝ) + (cert.a3 : ℝ) * (8 * (vCoeffQ D Jv 2 : ℝ) - 2 * (vCoeffQ D Jv 1 : ℝ) - 1)) * x ^ 2 +
          ((cert.c3 : ℝ) * (3 - 4 * (vCoeffQ D Jv 1 : ℝ)) +
            (cert.a4 : ℝ) * (16 * (vCoeffQ D Jv 3 : ℝ) - 4 * (vCoeffQ D Jv 2 : ℝ) +
              2 * (vCoeffQ D Jv 1 : ℝ) - 1)) * x ^ 3 +
          ((cert.c4 : ℝ) / 2 + (cert.a5a : ℝ) * (8 * (vCoeffQ D Jv 2 : ℝ) - 6 * (vCoeffQ D Jv 1 : ℝ)) +
            (cert.a5b : ℝ) * (32 * (vCoeffQ D Jv 4 : ℝ) - 8 * (vCoeffQ D Jv 3 : ℝ) +
              4 * (vCoeffQ D Jv 2 : ℝ) - 2 * (vCoeffQ D Jv 1 : ℝ) - 1)) * x ^ 4 := by
      intro lo hi hlt hok hlo hhi
      have hres := checkIntervalSpin_sound hlt hok hlo hhi
      push_cast at hres
      linarith
    by_cases hx14 : x ≤ (1 / 4 : ℚ)
    · exact hq 0 (1 / 4) (by norm_num) hJv.1 (by norm_num; linarith) hx14
    · by_cases hx12 : x ≤ (1 / 2 : ℚ)
      · exact hq (1 / 4) (1 / 2) (by norm_num) hJv.2.1 (by linarith) hx12
      · by_cases hx34 : x ≤ (3 / 4 : ℚ)
        · exact hq (1 / 2) (3 / 4) (by norm_num) hJv.2.2.1 (by linarith) hx34
        · exact hq (3 / 4) 1 (by norm_num) hJv.2.2.2 (by linarith) (by norm_num; linarith)
  rcases hJ with ⟨k, rfl⟩
  match k with
  | 0 => exact hspin 0 hJ0
  | 1 => exact hspin 2 hJ2
  | 2 => exact hspin 4 hJ4
  | 3 => exact hspin 6 hJ6
  | k + 4 =>
    set wNat : ℕ := 2 * k
    have hJe : (k + 4) + (k + 4) = wNat + 8 := by omega
    rw [hJe]
    have hv1 := v1ShiftPoly_eval hD wNat
    have hv2 := v2ShiftPoly_eval hD wNat
    have hv3 := v3ShiftPoly_eval hD wNat
    have hv4 := v4ShiftPoly_eval hD wNat
    have hw_nn : (0 : ℝ) ≤ (wNat : ℝ) := Nat.cast_nonneg wNat
    have hqt : ∀ (lo hi : ℚ), lo < hi →
        checkIntervalTail lo hi (certShiftCoeffs D cert) = true →
        (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
        0 ≤ 2 * (cert.c0 : ℝ) +
          (cert.a2 : ℝ) * (4 * vCoeff D (wNat + 8) 1 - 1) * x +
          ((cert.c2 : ℝ) + (cert.a3 : ℝ) * (8 * vCoeff D (wNat + 8) 2 - 2 * vCoeff D (wNat + 8) 1 - 1)) * x ^ 2 +
          ((cert.c3 : ℝ) * (3 - 4 * vCoeff D (wNat + 8) 1) +
            (cert.a4 : ℝ) * (16 * vCoeff D (wNat + 8) 3 - 4 * vCoeff D (wNat + 8) 2 +
              2 * vCoeff D (wNat + 8) 1 - 1)) * x ^ 3 +
          ((cert.c4 : ℝ) / 2 + (cert.a5a : ℝ) * (8 * vCoeff D (wNat + 8) 2 - 6 * vCoeff D (wNat + 8) 1) +
            (cert.a5b : ℝ) * (32 * vCoeff D (wNat + 8) 4 - 8 * vCoeff D (wNat + 8) 3 +
              4 * vCoeff D (wNat + 8) 2 - 2 * vCoeff D (wNat + 8) 1 - 1)) * x ^ 4 := by
      intro lo hi hlt hok hlo hhi
      have hres := checkIntervalTail_sound hlt hok hw_nn hlo hhi
      simp only [polyEvalR_add, polyEvalR_scale, polyEvalR,
                 mul_zero, add_zero] at hres
      rw [hv1, hv2, hv3, hv4] at hres
      push_cast at hres
      linarith
    by_cases hx14 : x ≤ (1 / 4 : ℚ)
    · exact hqt 0 (1 / 4) (by norm_num) htail.1 (by norm_num; linarith) hx14
    · by_cases hx12 : x ≤ (1 / 2 : ℚ)
      · exact hqt (1 / 4) (1 / 2) (by norm_num) htail.2.1 (by linarith) hx12
      · by_cases hx34 : x ≤ (3 / 4 : ℚ)
        · exact hqt (1 / 2) (3 / 4) (by norm_num) htail.2.2.1 (by linarith) hx34
        · exact hqt (3 / 4) 1 (by norm_num) htail.2.2.2 (by linarith) (by norm_num; linarith)

/-! ### Ultra-Sharp Degree-4 Rational Certificate Theorems ($D = 4, 5, 6, 10$)

These 4 theorems independently verify and prove `solver-astra`'s degree-4 rational dual
certificates from `results/lean_certificates.json` directly inside the Lean 4 kernel! -/

def certG3LowerD4 : DualCert :=
  { c0 := 25 / 16458, c3 := 1,
    a3 := 800 / 2743, a4 := 11887 / 8229, a5a := -18227 / 5486, a5b := 3475 / 2743 }

def certG3LowerD5 : DualCert :=
  { c0 := 440 / 296463, c3 := 1,
    a3 := 28160 / 98821, a4 := 438829 / 296463, a5a := -334522 / 98821, a5b := 122320 / 98821 }

def certG3LowerD6 : DualCert :=
  { c0 := 5 / 3426, c3 := 1,
    a3 := 160 / 571, a4 := 2579 / 1713, a5a := -1960 / 571, a5b := 695 / 571 }

def certG3LowerD10 : DualCert :=
  { c0 := 20 / 14259, c3 := 1,
    a3 := 1280 / 4753, a4 := 22297 / 14259, a5a := -16871 / 4753, a5b := 5560 / 4753 }

/-- **Ultra-Sharp $D = 4$ Lower Bound on $g_3 / g_0$**: $-\frac{25}{16458} g_0 \le g_3$ ($\approx -0.001519\, g_0$). -/
theorem g3_lower_deg4_D4 (S : Spectrum 4) (hX3 : S.X3 = 0) (hX4 : S.X4 = 0)
    (hX5a : S.X5a = 0) (hX5b : S.X5b = 0) :
    -(25 / 16458 : ℝ) * S.g0 ≤ S.g3 := by
  have h := certG3LowerD4.sound S
    (by simp [certG3LowerD4]) (fun _ => hX3) (fun _ => hX4)
    (fun _ => hX5a) (fun _ => hX5b) (by simp [certG3LowerD4])
    (checkDeg4Bernstein_sound (by decide) certG3LowerD4 rfl rfl (by decide +kernel))
  simp only [certG3LowerD4, Rat.cast_zero, zero_mul, add_zero, Rat.cast_one, one_mul] at h
  push_cast at h
  linarith

/-- **Ultra-Sharp $D = 5$ Lower Bound on $g_3 / g_0$**: $-\frac{440}{296463} g_0 \le g_3$ ($\approx -0.001484\, g_0$). -/
theorem g3_lower_deg4_D5 (S : Spectrum 5) (hX3 : S.X3 = 0) (hX4 : S.X4 = 0)
    (hX5a : S.X5a = 0) (hX5b : S.X5b = 0) :
    -(440 / 296463 : ℝ) * S.g0 ≤ S.g3 := by
  have h := certG3LowerD5.sound S
    (by simp [certG3LowerD5]) (fun _ => hX3) (fun _ => hX4)
    (fun _ => hX5a) (fun _ => hX5b) (by simp [certG3LowerD5])
    (checkDeg4Bernstein_sound (by decide) certG3LowerD5 rfl rfl (by decide +kernel))
  simp only [certG3LowerD5, Rat.cast_zero, zero_mul, add_zero, Rat.cast_one, one_mul] at h
  push_cast at h
  linarith

/-- **Ultra-Sharp $D = 6$ Lower Bound on $g_3 / g_0$**: $-\frac{5}{3426} g_0 \le g_3$ ($\approx -0.001459\, g_0$). -/
theorem g3_lower_deg4_D6 (S : Spectrum 6) (hX3 : S.X3 = 0) (hX4 : S.X4 = 0)
    (hX5a : S.X5a = 0) (hX5b : S.X5b = 0) :
    -(5 / 3426 : ℝ) * S.g0 ≤ S.g3 := by
  have h := certG3LowerD6.sound S
    (by simp [certG3LowerD6]) (fun _ => hX3) (fun _ => hX4)
    (fun _ => hX5a) (fun _ => hX5b) (by simp [certG3LowerD6])
    (checkDeg4Bernstein_sound (by decide) certG3LowerD6 rfl rfl (by decide +kernel))
  simp only [certG3LowerD6, Rat.cast_zero, zero_mul, add_zero, Rat.cast_one, one_mul] at h
  push_cast at h
  linarith

/-- **Ultra-Sharp $D = 10$ Lower Bound on $g_3 / g_0$**: $-\frac{20}{14259} g_0 \le g_3$ ($\approx -0.001403\, g_0$). -/
theorem g3_lower_deg4_D10 (S : Spectrum 10) (hX3 : S.X3 = 0) (hX4 : S.X4 = 0)
    (hX5a : S.X5a = 0) (hX5b : S.X5b = 0) :
    -(20 / 14259 : ℝ) * S.g0 ≤ S.g3 := by
  have h := certG3LowerD10.sound S
    (by simp [certG3LowerD10]) (fun _ => hX3) (fun _ => hX4)
    (fun _ => hX5a) (fun _ => hX5b) (by simp [certG3LowerD10])
    (checkDeg4Bernstein_sound (by decide) certG3LowerD10 rfl rfl (by decide +kernel))
  simp only [certG3LowerD10, Rat.cast_zero, zero_mul, add_zero, Rat.cast_one, one_mul] at h
  push_cast at h
  linarith

end Degree4BernsteinEngine

/-! ### Section 5: Graviton-Pole $8\pi G = 1$ Smeared Bound ($D \ge 5$)

For the smearing weight $w_G(p) = p^2 (1 - p / a)^4$ and $w_0(p) = w_G(p)(1 - p^2)$ on $p \in [0, a]$:
- Graviton pole integral: $C_G(a) = \int_0^a p^{-2} w_G(p)\,dp = \frac{a}{5}$.
- $g_0$ integral: $c_0(a) = \int_0^a w_0(p)\,dp = \frac{a^3 (6 - a^2)}{630}$.
- Exact EFT bound ratio: $C_G(a) / c_0(a) = \frac{126}{a^2 (6 - a^2)}$.
At $a = 9/10$, this yields $g_0 \le \frac{140000}{4671} \approx 29.972$ (in units $8\pi G / M^6 = 1$). -/

section GravitonPoleBounds

noncomputable def gravSmearedCG (a : ℝ) : ℝ := a / 5

noncomputable def gravSmearedC0 (a : ℝ) : ℝ := a ^ 3 * (6 - a ^ 2) / 630

theorem gravSmeared_ratio (a : ℝ) (ha : a ≠ 0) (h6 : 6 - a ^ 2 ≠ 0) :
    gravSmearedCG a / gravSmearedC0 a = 126 / (a ^ 2 * (6 - a ^ 2)) := by
  unfold gravSmearedCG gravSmearedC0
  field_simp [ha, h6]
  ring

theorem gravSmeared_ratio_nine_tenths :
    gravSmearedCG (9 / 10) / gravSmearedC0 (9 / 10) = 140000 / 4671 := by
  unfold gravSmearedCG gravSmearedC0
  norm_num

/-- **Absolute $D \ge 5$ Graviton-Pole Upper Bound on $g_0$** ($8\pi G = 1$):
For any unitary spectrum satisfying the smeared graviton-pole sum rule at $a = 9/10$ with a
nonnegative smeared kernel $K_{\text{grav}}$, we obtain $g_0 \le \frac{140000}{4671}$. -/
theorem g0_upper_grav_Dge5 {D : ℕ} (S : Spectrum D) (K_grav : ℝ → ℕ → ℝ)
    (hsum : gravSmearedCG (9 / 10) - gravSmearedC0 (9 / 10) * S.g0 = S.spectralAvg K_grav)
    (hpos : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ K_grav m2 J) :
    S.g0 ≤ 140000 / 4671 := by
  have hc0_pos : 0 < gravSmearedC0 (9 / 10) := by unfold gravSmearedC0; norm_num
  let sr : SmearedGravSumRule S :=
    { C_G := gravSmearedCG (9 / 10)
      c0 := gravSmearedC0 (9 / 10)
      K_grav := K_grav
      hc0_pos := hc0_pos
      hsum := hsum }
  have hb := S.smeared_grav_bound sr hpos
  simpa [sr, gravSmeared_ratio_nine_tenths] using hb

end GravitonPoleBounds

end GravBootstrap
