import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# D-Dimensional Normalized Gegenbauer Polynomials and Taylor Coefficients

This module formalizes the $D$-dimensional normalized Gegenbauer polynomials
$P_J^{(D)}(x) := C_J^{(\alpha)}(x) / C_J^{(\alpha)}(1)$ ($\alpha = (D-3)/2$, $D \ge 4$)
together with their Casimir eigenvalues $\mathcal{J}^2 = J(J + D - 3)$ and exact Taylor
expansion coefficients around the forward limit $x = 1$:
$$P_J^{(D)}(1 + 2y) = \sum_{k=0}^{J} c_{J,k}^{(D)}\, y^k, \qquad
  c_{J,k}^{(D)} = 2^k\, v_{J,k}^{(D)}, \qquad
  v_{J,k}^{(D)} = \frac{1}{k!} \prod_{i=0}^{k-1} \frac{\mathcal{J}^2 - i(i+D-3)}{D - 2 + 2i}.$$

Main results (fully kernel-verified, no placeholders or custom axioms):
- `gegenbauerP_eval_one`: $P_J^{(D)}(1) = 1$ for all $D \ge 4$, $J \in \mathbb{N}$.
- `vCoeff_nonneg`, `cCoeff_nonneg`: $v_{J,k}^{(D)} \ge 0$ and $c_{J,k}^{(D)} \ge 0$ for all $D \ge 4, J, k \in \mathbb{N}$.
- `gegenbauerP_taylor`: $P_J^{(D)}(1 + 2y) = \sum_{k=0}^{J} c_{J,k}^{(D)}\, y^k$ for all $D \ge 4$, $J \in \mathbb{N}$, $y \in \mathbb{R}$.
- Explicit closed forms for $v_{J,0}, v_{J,1}, v_{J,2}, v_{J,3}, v_{J,4}$, $D=4$ Legendre polynomials,
  and $D=10$ Gegenbauer polynomials.
-/

namespace GravBootstrap

open scoped BigOperators

/-- Normalized $D$-dimensional Gegenbauer polynomial $P_J^{(D)}(x)$ defined via the exact
three-term recurrence (with $P_0^{(D)}(x) = 1$, $P_1^{(D)}(x) = x$, and $P_J^{(D)}(1) = 1$). -/
noncomputable def gegenbauerP (D : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | J + 2, x =>
      ((2 * ((J : ℝ) + 1) + (D : ℝ) - 3) * x * gegenbauerP D (J + 1) x
        - ((J : ℝ) + 1) * gegenbauerP D J x) / (((J : ℝ) + 1) + (D : ℝ) - 3)

/-- The $SO(D-1)$ Casimir eigenvalue $\mathcal{J}^2 = J(J + D - 3)$. -/
def casimir (D J : ℕ) : ℝ := (J : ℝ) * ((J : ℝ) + (D : ℝ) - 3)

/-- Forward-limit Taylor coefficient $v_{J,k}^{(D)} = \frac{1}{k!} \left.\frac{d^k}{dx^k} P_J^{(D)}(x)\right|_{x=1}$. -/
noncomputable def vCoeff (D J k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k,
    (casimir D J - (i : ℝ) * ((i : ℝ) + (D : ℝ) - 3)) / ((D : ℝ) - 2 + 2 * (i : ℝ)))
    / (Nat.factorial k : ℝ)

/-- Scaled Taylor coefficient $c_{J,k}^{(D)} = 2^k v_{J,k}^{(D)}$ in $P_J^{(D)}(1 + 2y) = \sum_k c_{J,k}^{(D)} y^k$. -/
noncomputable def cCoeff (D J k : ℕ) : ℝ := (2 : ℝ) ^ k * vCoeff D J k

/-! ### Basic Casimir properties -/

lemma dim_sub_two_pos {D : ℕ} (hD : 4 ≤ D) : (0 : ℝ) < (D : ℝ) - 2 := by
  have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  linarith

lemma dim_sub_three_pos {D : ℕ} (hD : 4 ≤ D) : (0 : ℝ) < (D : ℝ) - 3 := by
  have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  linarith

lemma dim_pos {D : ℕ} (hD : 4 ≤ D) : (0 : ℝ) < (D : ℝ) := by
  have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  linarith

lemma casimir_factor (D J i : ℕ) :
    casimir D J - (i : ℝ) * ((i : ℝ) + (D : ℝ) - 3) =
      ((J : ℝ) - (i : ℝ)) * ((J : ℝ) + (D : ℝ) - 3 + (i : ℝ)) := by
  unfold casimir
  ring

lemma casimir_nonneg {D : ℕ} (hD : 4 ≤ D) (J : ℕ) : 0 ≤ casimir D J := by
  unfold casimir
  have hD3 : (0 : ℝ) < (D : ℝ) - 3 := dim_sub_three_pos hD
  have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  nlinarith

lemma casimir_zero (D : ℕ) : casimir D 0 = 0 := by
  unfold casimir; ring

lemma casimir_one (D : ℕ) : casimir D 1 = (D : ℝ) - 2 := by
  unfold casimir; push_cast; ring

lemma casimir_two (D : ℕ) : casimir D 2 = 2 * ((D : ℝ) - 1) := by
  unfold casimir; push_cast; ring

lemma casimir_four (D : ℕ) : casimir D 4 = 4 * ((D : ℝ) + 1) := by
  unfold casimir; push_cast; ring

lemma casimir_mono {D : ℕ} (hD : 4 ≤ D) {J₁ J₂ : ℕ} (h : J₁ ≤ J₂) :
    casimir D J₁ ≤ casimir D J₂ := by
  unfold casimir
  have hD3 : (0 : ℝ) < (D : ℝ) - 3 := dim_sub_three_pos hD
  have h1 : (0 : ℝ) ≤ (J₁ : ℝ) := Nat.cast_nonneg J₁
  have h12 : (J₁ : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast h
  nlinarith

/-! ### Normalization and low-spin explicit evaluations of $P_J^{(D)}(x)$ -/

lemma gegenbauerP_zero (D : ℕ) (x : ℝ) : gegenbauerP D 0 x = 1 := rfl

lemma gegenbauerP_one (D : ℕ) (x : ℝ) : gegenbauerP D 1 x = x := rfl

lemma gegenbauerP_eval_one {D : ℕ} (hD : 4 ≤ D) (J : ℕ) : gegenbauerP D J 1 = 1 := by
  induction J using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [gegenbauerP]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hden : ((k : ℝ) + 1) + (D : ℝ) - 3 ≠ 0 := by
        have hD3 := dim_sub_three_pos hD
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      field_simp [hden]
      ring

lemma gegenbauerP_two (D : ℕ) (x : ℝ) :
    gegenbauerP D 2 x = (((D : ℝ) - 1) * x ^ 2 - 1) / ((D : ℝ) - 2) := by
  rw [gegenbauerP, gegenbauerP_one, gegenbauerP_zero]
  simp only [Nat.cast_zero]
  have hden : (0 : ℝ) + 1 + (D : ℝ) - 3 = (D : ℝ) - 2 := by ring
  rw [hden]
  congr 1
  ring

lemma gegenbauerP_three {D : ℕ} (hD : 4 ≤ D) (x : ℝ) :
    gegenbauerP D 3 x = (((D : ℝ) + 1) * x ^ 3 - 3 * x) / ((D : ℝ) - 2) := by
  rw [gegenbauerP, gegenbauerP_two D x, gegenbauerP_one]
  push_cast
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hden : (1 : ℝ) + 1 + (D : ℝ) - 3 ≠ 0 := by
    have := dim_sub_two_pos hD; linarith
  field_simp [hD2, hden]
  ring

lemma gegenbauerP_four {D : ℕ} (hD : 4 ≤ D) (x : ℝ) :
    gegenbauerP D 4 x =
      (((D : ℝ) + 1) * ((D : ℝ) + 3) * x ^ 4 - 6 * ((D : ℝ) + 1) * x ^ 2 + 3) /
        (((D : ℝ) - 2) * (D : ℝ)) := by
  rw [gegenbauerP, gegenbauerP_three hD x, gegenbauerP_two D x]
  push_cast
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hden : (2 : ℝ) + 1 + (D : ℝ) - 3 ≠ 0 := by
    have := dim_pos hD; linarith
  field_simp [hD2, hD0, hden]
  ring

/-! ### Exact $D = 4$ Legendre and $D = 10$ Gegenbauer specializations -/

theorem legendre_P2 (x : ℝ) : gegenbauerP 4 2 x = (3 * x ^ 2 - 1) / 2 := by
  rw [gegenbauerP_two]
  norm_num

theorem legendre_P3 (x : ℝ) : gegenbauerP 4 3 x = (5 * x ^ 3 - 3 * x) / 2 := by
  rw [gegenbauerP_three (by decide)]
  norm_num

theorem legendre_P4 (x : ℝ) : gegenbauerP 4 4 x = (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8 := by
  rw [gegenbauerP_four (by decide)]
  norm_num

theorem gegenbauer10_P2 (x : ℝ) : gegenbauerP 10 2 x = (9 * x ^ 2 - 1) / 8 := by
  rw [gegenbauerP_two]
  norm_num

theorem gegenbauer10_P4 (x : ℝ) :
    gegenbauerP 10 4 x = (143 * x ^ 4 - 66 * x ^ 2 + 3) / 80 := by
  rw [gegenbauerP_four (by decide)]
  norm_num

/-! ### Closed forms and positivity of Taylor coefficients $v_{J,k}^{(D)}$ and $c_{J,k}^{(D)}$ -/

lemma vCoeff_zero (D J : ℕ) : vCoeff D J 0 = 1 := by
  unfold vCoeff
  simp

lemma cCoeff_zero (D J : ℕ) : cCoeff D J 0 = 1 := by
  unfold cCoeff
  simp [vCoeff_zero]

lemma vCoeff_one (D J : ℕ) : vCoeff D J 1 = casimir D J / ((D : ℝ) - 2) := by
  unfold vCoeff
  simp

lemma cCoeff_one (D J : ℕ) : cCoeff D J 1 = 2 * casimir D J / ((D : ℝ) - 2) := by
  unfold cCoeff
  rw [vCoeff_one]
  ring

lemma vCoeff_two {D : ℕ} (hD : 4 ≤ D) (J : ℕ) :
    vCoeff D J 2 =
      casimir D J * (casimir D J - ((D : ℝ) - 2)) / (2 * ((D : ℝ) - 2) * (D : ℝ)) := by
  unfold vCoeff
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.factorial_two, Nat.cast_ofNat]
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have h1 : (D : ℝ) - 2 + 2 * 1 = (D : ℝ) := by ring
  have h0 : (D : ℝ) - 2 + 2 * 0 = (D : ℝ) - 2 := by ring
  rw [h1, h0]
  field_simp [hD2, hD0]
  ring

lemma vCoeff_three {D : ℕ} (hD : 4 ≤ D) (J : ℕ) :
    vCoeff D J 3 =
      casimir D J * (casimir D J - ((D : ℝ) - 2)) * (casimir D J - 2 * ((D : ℝ) - 1)) /
        (6 * ((D : ℝ) - 2) * (D : ℝ) * ((D : ℝ) + 2)) := by
  unfold vCoeff
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac]
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by have := dim_pos hD; linarith
  have h0 : (D : ℝ) - 2 + 2 * 0 = (D : ℝ) - 2 := by ring
  have h1 : (D : ℝ) - 2 + 2 * 1 = (D : ℝ) := by ring
  have h2 : (D : ℝ) - 2 + 2 * 2 = (D : ℝ) + 2 := by ring
  rw [h0, h1, h2]
  field_simp [hD2, hD0, hDp2]
  ring

lemma vCoeff_four {D : ℕ} (hD : 4 ≤ D) (J : ℕ) :
    vCoeff D J 4 =
      casimir D J * (casimir D J - ((D : ℝ) - 2)) * (casimir D J - 2 * ((D : ℝ) - 1)) *
        (casimir D J - 3 * (D : ℝ)) /
        (24 * ((D : ℝ) - 2) * (D : ℝ) * ((D : ℝ) + 2) * ((D : ℝ) + 4)) := by
  unfold vCoeff
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  rw [hfac]
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by have := dim_pos hD; linarith
  have hDp4 : (D : ℝ) + 4 ≠ 0 := by have := dim_pos hD; linarith
  have h0 : (D : ℝ) - 2 + 2 * 0 = (D : ℝ) - 2 := by ring
  have h1 : (D : ℝ) - 2 + 2 * 1 = (D : ℝ) := by ring
  have h2 : (D : ℝ) - 2 + 2 * 2 = (D : ℝ) + 2 := by ring
  have h3 : (D : ℝ) - 2 + 2 * 3 = (D : ℝ) + 4 := by ring
  rw [h0, h1, h2, h3]
  field_simp [hD2, hD0, hDp2, hDp4]
  ring

lemma vCoeff_succ {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) :
    vCoeff D J (k + 1) =
      vCoeff D J k * (casimir D J - (k : ℝ) * ((k : ℝ) + (D : ℝ) - 3)) /
        (((D : ℝ) - 2 + 2 * (k : ℝ)) * ((k : ℝ) + 1)) := by
  unfold vCoeff
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hdk : (D : ℝ) - 2 + 2 * (k : ℝ) ≠ 0 := by
    have := dim_sub_two_pos hD; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  field_simp [hdk, hk1, hfk]
  have hcong : (∏ x ∈ Finset.range k, (casimir D J - (x : ℝ) * ((x : ℝ) + (D : ℝ) - 3)) / ((D : ℝ) - 2 + (x : ℝ) * 2)) =
      ∏ x ∈ Finset.range k, (casimir D J - (x : ℝ) * ((x : ℝ) + (D : ℝ) - 3)) / ((D : ℝ) - 2 + 2 * (x : ℝ)) := by
    apply Finset.prod_congr rfl; intro i _; ring
  rw [hcong]
  ring

lemma cCoeff_succ {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) :
    cCoeff D J (k + 1) =
      cCoeff D J k * (2 * (casimir D J - (k : ℝ) * ((k : ℝ) + (D : ℝ) - 3))) /
        (((D : ℝ) - 2 + 2 * (k : ℝ)) * ((k : ℝ) + 1)) := by
  unfold cCoeff
  rw [pow_succ, vCoeff_succ hD]
  ring

lemma vCoeff_eq_zero_of_lt {D J k : ℕ} (h : J < k) : vCoeff D J k = 0 := by
  unfold vCoeff
  have hmem : J ∈ Finset.range k := Finset.mem_range.mpr h
  have hprod : (∏ i ∈ Finset.range k,
      (casimir D J - (i : ℝ) * ((i : ℝ) + (D : ℝ) - 3)) / ((D : ℝ) - 2 + 2 * (i : ℝ))) = 0 := by
    apply Finset.prod_eq_zero hmem
    rw [casimir_factor]
    simp
  rw [hprod, zero_div]

lemma cCoeff_eq_zero_of_lt {D J k : ℕ} (h : J < k) : cCoeff D J k = 0 := by
  unfold cCoeff
  rw [vCoeff_eq_zero_of_lt h, mul_zero]

lemma vCoeff_spin_zero {D k : ℕ} (hk : 1 ≤ k) : vCoeff D 0 k = 0 :=
  vCoeff_eq_zero_of_lt (by omega)

lemma cCoeff_spin_zero {D k : ℕ} (hk : 1 ≤ k) : cCoeff D 0 k = 0 :=
  cCoeff_eq_zero_of_lt (by omega)

/-- Exact nonnegativity of all forward-limit Gegenbauer Taylor coefficients $v_{J,k}^{(D)} \ge 0$
for all spacetime dimensions $D \ge 4$, spins $J \in \mathbb{N}$, and derivative orders $k \in \mathbb{N}$. -/
theorem vCoeff_nonneg {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) : 0 ≤ vCoeff D J k := by
  by_cases hJk : J < k
  · rw [vCoeff_eq_zero_of_lt hJk]
  · push Not at hJk
    unfold vCoeff
    apply div_nonneg
    · apply Finset.prod_nonneg
      intro i hi
      have hiJ : i < J := lt_of_lt_of_le (Finset.mem_range.mp hi) hJk
      rw [casimir_factor]
      apply div_nonneg
      · apply mul_nonneg
        · have : (i : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt hiJ
          linarith
        · have hD3 := dim_sub_three_pos hD
          have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          linarith
      · have hD2 := dim_sub_two_pos hD
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
    · positivity

theorem cCoeff_nonneg {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) : 0 ≤ cCoeff D J k := by
  unfold cCoeff
  exact mul_nonneg (by positivity) (vCoeff_nonneg hD J k)

lemma vCoeff_one_spin_two (D : ℕ) :
    vCoeff D 2 1 = 2 * ((D : ℝ) - 1) / ((D : ℝ) - 2) := by
  rw [vCoeff_one, casimir_two]

lemma vCoeff_two_spin_two {D : ℕ} (hD : 4 ≤ D) :
    vCoeff D 2 2 = ((D : ℝ) - 1) / ((D : ℝ) - 2) := by
  rw [vCoeff_two hD, casimir_two]
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  field_simp [hD0, hD2]
  ring

/-! ### Exact Taylor expansion theorem $P_J^{(D)}(1 + 2y) = \sum_{k=0}^{J} c_{J,k}^{(D)} y^k$ -/

private lemma cCoeff_recurrence_zero (D J : ℕ) :
    ((J : ℝ) + 1 + (D : ℝ) - 3) * cCoeff D (J + 2) 0 =
      (2 * ((J : ℝ) + 1) + (D : ℝ) - 3) * cCoeff D (J + 1) 0
        - ((J : ℝ) + 1) * cCoeff D J 0 := by
  simp only [cCoeff_zero]
  ring

/-- Core algebraic identity linking adjacent spins in the $c_{J,k}^{(D)}$ coefficient array:
$(J + 1 + D - 3)\, c_{J+2, k+1} = (2(J+1) + D - 3)(c_{J+1, k+1} + 2 c_{J+1, k}) - (J+1)\, c_{J, k+1}$. -/
private lemma cCoeff_recurrence_succ {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) :
    ((J : ℝ) + 1 + (D : ℝ) - 3) * cCoeff D (J + 2) (k + 1) =
      (2 * ((J : ℝ) + 1) + (D : ℝ) - 3) * (cCoeff D (J + 1) (k + 1) + 2 * cCoeff D (J + 1) k)
        - ((J : ℝ) + 1) * cCoeff D J (k + 1) := by
  set Q : ℝ := ∏ i ∈ Finset.range k, ((D : ℝ) - 2 + 2 * (i : ℝ))
  set F : ℝ := ∏ i ∈ Finset.range k, ((J : ℝ) + 1 - (i : ℝ))
  set G : ℝ := ∏ i ∈ Finset.range k, ((J : ℝ) + (D : ℝ) - 2 + (i : ℝ))
  have hQ_ne : Q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hD2 := dim_sub_two_pos hD
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hdk_ne : (D : ℝ) - 2 + 2 * (k : ℝ) ≠ 0 := by
    have hD2 := dim_sub_two_pos hD
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hfac_ne : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
  -- Express the three products for J+2, J+1, J at order k+1 and J+1 at order k in terms of F, G, Q!
  have hShiftF : (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 - (i : ℝ))) = ((J : ℝ) + 2) * F := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hShiftF_down : (∏ i ∈ Finset.range (k + 1), ((J : ℝ) - (i : ℝ))) =
      ((J : ℝ) - (k : ℝ)) * (∏ i ∈ Finset.range k, ((J : ℝ) - (i : ℝ))) := by
    rw [Finset.prod_range_succ]
    ring
  -- Better: relate (J + 1) * ∏_{i=0}^k (J - i) = (J + 1 - k) * ... Wait:
  -- ∏_{i=0}^k (J + 1 - i) = (J + 1) * ∏_{i=0}^{k-1} (J - i)  AND  = F * (J + 1 - k)!
  have hF_J1 : (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 1 - (i : ℝ))) =
      F * ((J : ℝ) + 1 - (k : ℝ)) := Finset.prod_range_succ _ k
  have hF_J0 : ((J : ℝ) + 1) * (∏ i ∈ Finset.range (k + 1), ((J : ℝ) - (i : ℝ))) =
      F * ((J : ℝ) + 1 - (k : ℝ)) * ((J : ℝ) - (k : ℝ)) := by
    -- Left: (J+1) * (∏_{i=0}^{k-1} (J-i)) * (J-k) = (∏_{i=0}^k (J+1-i)) * (J-k) = F*(J+1-k)*(J-k)
    have h1 : (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 1 - (i : ℝ))) =
        ((J : ℝ) + 1) * (∏ i ∈ Finset.range k, ((J : ℝ) - (i : ℝ))) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [Finset.prod_range_succ]
    calc ((J : ℝ) + 1) * ((∏ i ∈ Finset.range k, ((J : ℝ) - (i : ℝ))) * ((J : ℝ) - (k : ℝ)))
        = (((J : ℝ) + 1) * (∏ i ∈ Finset.range k, ((J : ℝ) - (i : ℝ)))) * ((J : ℝ) - (k : ℝ)) := by ring
      _ = (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 1 - (i : ℝ))) * ((J : ℝ) - (k : ℝ)) := by rw [← h1]
      _ = F * ((J : ℝ) + 1 - (k : ℝ)) * ((J : ℝ) - (k : ℝ)) := by rw [hF_J1]
  have hG_J1 : (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 1 + (D : ℝ) - 3 + (i : ℝ))) =
      G * ((J : ℝ) + (D : ℝ) - 2 + (k : ℝ)) := by
    rw [Finset.prod_range_succ]
    congr 1
    · apply Finset.prod_congr rfl; intro i _; ring
    · ring
  have hG_J2 : ((J : ℝ) + (D : ℝ) - 2) *
      (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ))) =
      G * ((J : ℝ) + (D : ℝ) - 2 + (k : ℝ)) * ((J : ℝ) + (D : ℝ) - 1 + (k : ℝ)) := by
    have h1 : (∏ i ∈ Finset.range (k + 2), ((J : ℝ) + (D : ℝ) - 2 + (i : ℝ))) =
        ((J : ℝ) + (D : ℝ) - 2) *
          (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ))) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [← h1, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hG_J0 : (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + (D : ℝ) - 3 + (i : ℝ))) =
      ((J : ℝ) + (D : ℝ) - 3) * G := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    ring
  -- Helper to unpack cCoeff D M m as product over range m
  have hc_unpack : ∀ (M m : ℕ),
      cCoeff D M m =
        (2 : ℝ) ^ m *
        ((∏ i ∈ Finset.range m, ((M : ℝ) - (i : ℝ))) *
         (∏ i ∈ Finset.range m, ((M : ℝ) + (D : ℝ) - 3 + (i : ℝ)))) /
        ((∏ i ∈ Finset.range m, ((D : ℝ) - 2 + 2 * (i : ℝ))) * (Nat.factorial m : ℝ)) := by
    intro M m
    unfold cCoeff vCoeff
    have h1 : (∏ i ∈ Finset.range m,
        (casimir D M - (i : ℝ) * ((i : ℝ) + (D : ℝ) - 3)) / ((D : ℝ) - 2 + 2 * (i : ℝ))) =
        ((∏ i ∈ Finset.range m, ((M : ℝ) - (i : ℝ))) *
         (∏ i ∈ Finset.range m, ((M : ℝ) + (D : ℝ) - 3 + (i : ℝ)))) /
        (∏ i ∈ Finset.range m, ((D : ℝ) - 2 + 2 * (i : ℝ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [casimir_factor]
    rw [h1]
    ring
  rw [hc_unpack (J + 2) (k + 1), hc_unpack (J + 1) (k + 1), hc_unpack (J + 1) k, hc_unpack J (k + 1)]
  -- Rewrite denominators using Q and (D - 2 + 2k)
  have hQ_succ : (∏ i ∈ Finset.range (k + 1), ((D : ℝ) - 2 + 2 * (i : ℝ))) =
      Q * ((D : ℝ) - 2 + 2 * (k : ℝ)) := Finset.prod_range_succ _ k
  rw [hQ_succ]
  -- Simplify Nat casts inside the products
  have hcast2 : ∀ i : ℕ, (((J + 2 : ℕ) : ℝ) - (i : ℝ)) = (J : ℝ) + 2 - (i : ℝ) := by
    intro i; push_cast; ring
  have hcast2g : ∀ i : ℕ, (((J + 2 : ℕ) : ℝ) + (D : ℝ) - 3 + (i : ℝ)) =
      (J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ) := by intro i; push_cast; ring
  have hcast1 : ∀ i : ℕ, (((J + 1 : ℕ) : ℝ) - (i : ℝ)) = (J : ℝ) + 1 - (i : ℝ) := by
    intro i; push_cast; ring
  have hcast1g : ∀ i : ℕ, (((J + 1 : ℕ) : ℝ) + (D : ℝ) - 3 + (i : ℝ)) =
      (J : ℝ) + 1 + (D : ℝ) - 3 + (i : ℝ) := by intro i; push_cast; ring
  simp_rw [hcast2, hcast2g, hcast1, hcast1g]
  -- Replace the products for J+2, J+1, J
  have hG_J1_k : (∏ i ∈ Finset.range k, ((J : ℝ) + 1 + (D : ℝ) - 3 + (i : ℝ))) = G := by
    apply Finset.prod_congr rfl; intro i _; ring
  rw [hShiftF, hF_J1, hG_J1, hG_J1_k, hG_J0]
  -- Clear denominators Q * (D - 2 + 2k) * (k+1)!
  have hfac_succ : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  -- Substitute hG_J2 and hF_J0 cleanly by matching factors
  have hLHS_id :
      ((J : ℝ) + 1 + (D : ℝ) - 3) *
        ((2 : ℝ) ^ (k + 1) * (((J : ℝ) + 2) * F *
          (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ))))) =
      (2 : ℝ) ^ (k + 1) * ((J : ℝ) + 2) * F *
        (G * ((J : ℝ) + (D : ℝ) - 2 + (k : ℝ)) * ((J : ℝ) + (D : ℝ) - 1 + (k : ℝ))) := by
    have hcoeff : ((J : ℝ) + 1 + (D : ℝ) - 3) = (J : ℝ) + (D : ℝ) - 2 := by ring
    calc ((J : ℝ) + 1 + (D : ℝ) - 3) *
            ((2 : ℝ) ^ (k + 1) * (((J : ℝ) + 2) * F *
              (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ)))))
        = (2 : ℝ) ^ (k + 1) * ((J : ℝ) + 2) * F *
            (((J : ℝ) + (D : ℝ) - 2) *
              (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ)))) := by
          rw [hcoeff]; ring
      _ = _ := by rw [hG_J2]
  have hJ0_id :
      ((J : ℝ) + 1) *
        ((2 : ℝ) ^ (k + 1) * ((∏ i ∈ Finset.range (k + 1), ((J : ℝ) - (i : ℝ))) *
          (((J : ℝ) + (D : ℝ) - 3) * G))) =
      (2 : ℝ) ^ (k + 1) * (((J : ℝ) + (D : ℝ) - 3) * G) *
        (F * ((J : ℝ) + 1 - (k : ℝ)) * ((J : ℝ) - (k : ℝ))) := by
    calc ((J : ℝ) + 1) *
            ((2 : ℝ) ^ (k + 1) * ((∏ i ∈ Finset.range (k + 1), ((J : ℝ) - (i : ℝ))) *
              (((J : ℝ) + (D : ℝ) - 3) * G)))
        = (2 : ℝ) ^ (k + 1) * (((J : ℝ) + (D : ℝ) - 3) * G) *
            (((J : ℝ) + 1) * (∏ i ∈ Finset.range (k + 1), ((J : ℝ) - (i : ℝ)))) := by ring
      _ = _ := by rw [hF_J0]
  -- Now finish purely by field_simp + ring!
  have hmain :
      ((J : ℝ) + 1 + (D : ℝ) - 3) *
        ((2 : ℝ) ^ (k + 1) * (((J : ℝ) + 2) * F *
          (∏ i ∈ Finset.range (k + 1), ((J : ℝ) + 2 + (D : ℝ) - 3 + (i : ℝ)))) /
          (Q * ((D : ℝ) - 2 + 2 * (k : ℝ)) * (Nat.factorial (k + 1) : ℝ))) =
      (2 * ((J : ℝ) + 1) + (D : ℝ) - 3) *
        ((2 : ℝ) ^ (k + 1) * (F * ((J : ℝ) + 1 - (k : ℝ)) *
          (G * ((J : ℝ) + (D : ℝ) - 2 + (k : ℝ)))) /
          (Q * ((D : ℝ) - 2 + 2 * (k : ℝ)) * (Nat.factorial (k + 1) : ℝ)) +
         2 * ((2 : ℝ) ^ k * (F * G) / (Q * (Nat.factorial k : ℝ)))) -
      ((J : ℝ) + 1) *
        ((2 : ℝ) ^ (k + 1) * ((∏ i ∈ Finset.range (k + 1), ((J : ℝ) - (i : ℝ))) *
          (((J : ℝ) + (D : ℝ) - 3) * G)) /
          (Q * ((D : ℝ) - 2 + 2 * (k : ℝ)) * (Nat.factorial (k + 1) : ℝ))) := by
    rw [mul_div_assoc', mul_div_assoc' ((J : ℝ) + 1), hLHS_id, hJ0_id]
    rw [hfac_succ, hpow]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hQ_ne, hdk_ne, hfk_ne, hk1_ne]
    ring
  exact hmain

/-- **Exact Forward-Limit Taylor Expansion Theorem** for all $D \ge 4$ and all spins $J \in \mathbb{N}$:
$$P_J^{(D)}(1 + 2y) = \sum_{k=0}^{J} c_{J,k}^{(D)}\, y^k.$$ -/
theorem gegenbauerP_taylor {D : ℕ} (hD : 4 ≤ D) (J : ℕ) (y : ℝ) :
    gegenbauerP D J (1 + 2 * y) = ∑ k ∈ Finset.range (J + 1), cCoeff D J k * y ^ k := by
  induction J using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [gegenbauerP, cCoeff_zero]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [gegenbauerP, cCoeff_zero, cCoeff_one, casimir_one]
      have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
      field_simp [hD2]
      ring
    | m + 2 =>
      simp only [gegenbauerP]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hden : ((m : ℝ) + 1) + (D : ℝ) - 3 ≠ 0 := by
        have hD3 := dim_sub_three_pos hD
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      -- Multiply both sides by the nonzero denominator
      rw [div_eq_iff hden]
      -- Pad the sums for m+1 and m up to range (m + 3) using cCoeff_eq_zero_of_lt
      have hsum_m1 : (∑ k ∈ Finset.range (m + 2), cCoeff D (m + 1) k * y ^ k) =
          ∑ k ∈ Finset.range (m + 3), cCoeff D (m + 1) k * y ^ k := by
        symm
        rw [Finset.sum_range_succ, cCoeff_eq_zero_of_lt (show m + 1 < m + 2 by omega)]
        ring
      have hsum_m0 : (∑ k ∈ Finset.range (m + 1), cCoeff D m k * y ^ k) =
          ∑ k ∈ Finset.range (m + 3), cCoeff D m k * y ^ k := by
        symm
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
            cCoeff_eq_zero_of_lt (show m < m + 2 by omega),
            cCoeff_eq_zero_of_lt (show m < m + 1 by omega)]
        ring
      -- Also express 2*y * ∑_{k=0}^{m+1} c_{m+1,k} y^k as ∑_{k=0}^{m+1} (2*c_{m+1,k}) y^(k+1)
      have hsum_shift :
          2 * y * (∑ k ∈ Finset.range (m + 2), cCoeff D (m + 1) k * y ^ k) =
          ∑ k ∈ Finset.range (m + 2), (2 * cCoeff D (m + 1) k) * y ^ (k + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      -- Split (1 + 2*y) * S_{m+1} into S_{m+1} + 2*y * S_{m+1}
      have hsplit : (2 * ((m : ℝ) + 1) + (D : ℝ) - 3) * (1 + 2 * y) *
            (∑ k ∈ Finset.range (m + 2), cCoeff D (m + 1) k * y ^ k) =
          (2 * ((m : ℝ) + 1) + (D : ℝ) - 3) *
            (∑ k ∈ Finset.range (m + 3), cCoeff D (m + 1) k * y ^ k) +
          (2 * ((m : ℝ) + 1) + (D : ℝ) - 3) *
            (∑ k ∈ Finset.range (m + 2), (2 * cCoeff D (m + 1) k) * y ^ (k + 1)) := by
        rw [← hsum_m1, ← hsum_shift]
        ring
      rw [hsplit, hsum_m0]
      rw [mul_comm (∑ k ∈ Finset.range (m + 3), cCoeff D (m + 2) k * y ^ k)]
      rw [Finset.sum_range_succ' (fun k => cCoeff D (m + 2) k * y ^ k) (m + 2)]
      rw [Finset.sum_range_succ' (fun k => cCoeff D (m + 1) k * y ^ k) (m + 2)]
      rw [Finset.sum_range_succ' (fun k => cCoeff D m k * y ^ k) (m + 2)]
      simp only [pow_zero, mul_one]
      -- Match constant term (k = 0) and shifted terms (k + 1)
      have h0 := cCoeff_recurrence_zero D m
      have hrest :
          (2 * ((m : ℝ) + 1) + (D : ℝ) - 3) *
            (∑ k ∈ Finset.range (m + 2), cCoeff D (m + 1) (k + 1) * y ^ (k + 1)) +
          (2 * ((m : ℝ) + 1) + (D : ℝ) - 3) *
            (∑ k ∈ Finset.range (m + 2), 2 * cCoeff D (m + 1) k * y ^ (k + 1)) -
          ((m : ℝ) + 1) *
            (∑ k ∈ Finset.range (m + 2), cCoeff D m (k + 1) * y ^ (k + 1)) =
          (((m : ℝ) + 1) + (D : ℝ) - 3) *
            (∑ k ∈ Finset.range (m + 2), cCoeff D (m + 2) (k + 1) * y ^ (k + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hk := cCoeff_recurrence_succ hD m k
        have hk' : ((m : ℝ) + 1 + (D : ℝ) - 3) * cCoeff D (m + 2) (k + 1) * y ^ (k + 1) =
            ((2 * ((m : ℝ) + 1) + (D : ℝ) - 3) *
              (cCoeff D (m + 1) (k + 1) + 2 * cCoeff D (m + 1) k) -
             ((m : ℝ) + 1) * cCoeff D m (k + 1)) * y ^ (k + 1) := by
          rw [hk]
        linarith
      linarith

end GravBootstrap
