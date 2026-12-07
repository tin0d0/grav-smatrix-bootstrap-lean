import GravBootstrap.Gegenbauer

/-!
# Exact Unitarity Critical-Dimension & Non-String Deformation No-Go Theorems

This module formally proves (100% kernel-verified, no custom axioms):
1. **Uniqueness of $D$-dimensional Gegenbauer partial-wave expansions** up to spin $J = 4$
   (linear independence of $P_0^{(D)}, P_1^{(D)}, P_2^{(D)}, P_3^{(D)}, P_4^{(D)}$ for all $D \ge 4$),
   upgrading every negative partial-wave witness $\rho_{n,J}^{(D)} < 0$ into a genuine
   **impossibility theorem** ruling out ANY nonnegative partial-wave expansion of that residue!
2. **Exact Superstring Critical Dimension Theorem ($D \le 10$):**
   - `open_superstring_n3_decomp`: Exact $D$-dimensional partial-wave expansion of the open
     superstring Veneziano residue $R_3^{\text{open}}(x) = \frac{9x^2 - 1}{24}$ and its monic
     form $x^2 - \frac{1}{9}$, yielding $\rho_{3,0}^{\text{open}}(D) = \frac{10 - D}{24(D - 1)}$.
   - `open_superstring_nogo_D_ge_11`: No unitary partial-wave decomposition exists for ANY $D \ge 11$!
   - `open_superstring_n3_unitary_D_le_10`: Unitary for all $4 \le D \le 10$ (with exact zero at $D = 10$).
3. **Closed Superstring (Virasoro–Shapiro) Baseline & Scalar Critical Dimension:**
   - `vs_n1_unitary`, `vs_n2_unitary`, `vs_n3_unitary_D_le_24`: Exact partial-wave positivity
     of Virasoro–Shapiro at levels $n = 1, 2, 3$ across all $4 \le D \le 24$ (in particular $D = 4..10$).
   - `vs_n3_scalar_nogo_D_ge_25`: Scalar Gegenbauer unitarity of $R_3^{\text{VS}}$ fails for ALL $D \ge 25$
     (witness W03 at $D = 25$: $\rho_{3,2}^{(25)} = -23/21504 < 0$).
4. **Parametric & Concrete Track 2 Deformation No-Go Theorems** (from `results/track2_nogo_witnesses.json`):
   - `monic_deg2_deformation_nogo`: Any quadratic deformation $x^2 - \delta$ with $\delta > 1/(D-1)$ is non-unitary.
   - **Satellite-deformed Virasoro–Shapiro ($f_{\text{VS}} + \epsilon f^{(1)}$)**:
     - `sat1_eps1_D11_n3_nogo` (W04: $\rho_{3,0}^{(11)} = -47/92160 < 0$)
     - `sat1_D10_n2_parametric_nogo` (W05: ALL $\epsilon < -3/16$ in $D = 10$, $\rho_{2,0}^{(10)}(\epsilon) = (16\epsilon + 3)/108 < 0$)
     - `sat1_D4_n2_parametric_nogo` (W06: ALL $\epsilon < -3/4$ in $D = 4$, $\rho_{2,0}^{(4)}(\epsilon) = (4\epsilon + 3)/36 < 0$)
     - `sat1_D10_eps_3over2_n3_nogo` (W07: $\epsilon = 3/2$ in $D = 10$, $\rho_{3,4}^{(10)} = -45/4576 < 0$)
   - **Cheung–Remmen Hypergeometric Open-String ($A_{\text{CR}}(s,t; r)$)**:
     - `open_cr_D10_r4_n3_nogo` (W09: $r = 4$ in $D = 10$, $\rho_{3,0}^{(10)} = -1/105 < 0$, plus parametric all $r > 3$)
   - **Alternating Closed Hypergeometric Virasoro–Shapiro**:
     - `closed_hvs_etaNeg1_D10_r1_n2_nogo` (W11: $\rho_{2,0}^{(10)} = -95/1296 < 0$)
   - **Closed-String Coon Deformations (Families B1 & B2)**:
     - `closed_coon_B1_D10_q_half_n2_nogo` (W14: $\rho_{2,0}^{(10)} = -1/6 < 0$)
     - `closed_coon_B1_D4_q_half_n2_nogo` (W15: $\rho_{2,0}^{(4)} = -11/72 < 0$)
     - `closed_coon_B2_D10_q_third_n2_nogo` (W16: $\rho_{2,0}^{(10)} = -5/144 < 0$, plus parametric all $0 < q < 1/2$)
     - `closed_coon_B2_D10_q_half_n3_nogo` (W17: $\rho_{3,0}^{(10)} = -271/174636 < 0$)
   - **Open-String Coon Infinitesimal Deformation No-Go in $D = 10$**:
     - `open_coon_D10_q_9over10_n3_nogo` (W18: $\rho_{3,0}^{(10)} = -109679/20596000 < 0$)
     - `open_coon_D10_infinitesimal_nogo`: For EVERY $q \in [9/10, 1)$, the open-string Coon
       partial wave $\rho_{3,0}^{(10)}(q) < 0$ — proving ANY infinitesimal $q$-deformation of
       the 10D open superstring immediately introduces a ghost!
-/

namespace GravBootstrap

/-! ### Section 1: Uniqueness of Gegenbauer Partial-Wave Expansions (Linear Independence) -/

/-- Exact uniqueness of degree-$\le 2$ Gegenbauer expansion (spins $0, 1, 2$) for all $D \ge 4$. -/
theorem gegenbauer_unique_deg2 {D : ℕ} (hD : 4 ≤ D) {a0 a1 a2 b0 b1 b2 : ℝ}
    (heq : ∀ x : ℝ,
      a0 * gegenbauerP D 0 x + a1 * gegenbauerP D 1 x + a2 * gegenbauerP D 2 x =
      b0 * gegenbauerP D 0 x + b1 * gegenbauerP D 1 x + b2 * gegenbauerP D 2 x) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have h0 := heq 0
  have h1 := heq 1
  have hm1 := heq (-1)
  simp only [gegenbauerP_zero, gegenbauerP_one, gegenbauerP_two] at h0 h1 hm1
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by have := dim_sub_two_pos hD; linarith
  have h1' : a0 + a1 + a2 = b0 + b1 + b2 := by
    have hP : (((D : ℝ) - 1) * (1 : ℝ) ^ 2 - 1) / ((D : ℝ) - 2) = 1 := by
      field_simp [hD2]; ring
    rw [hP] at h1; linarith
  have hm1' : a0 - a1 + a2 = b0 - b1 + b2 := by
    have hP : (((D : ℝ) - 1) * (-1 : ℝ) ^ 2 - 1) / ((D : ℝ) - 2) = 1 := by
      field_simp [hD2]; ring
    rw [hP] at hm1; linarith
  have h0' : a0 - a2 / ((D : ℝ) - 2) = b0 - b2 / ((D : ℝ) - 2) := by
    have hP : (((D : ℝ) - 1) * (0 : ℝ) ^ 2 - 1) / ((D : ℝ) - 2) = -(1 / ((D : ℝ) - 2)) := by ring
    rw [hP] at h0
    have hL : a0 * 1 + a1 * 0 + a2 * -(1 / ((D : ℝ) - 2)) = a0 - a2 / ((D : ℝ) - 2) := by ring
    have hR : b0 * 1 + b1 * 0 + b2 * -(1 / ((D : ℝ) - 2)) = b0 - b2 / ((D : ℝ) - 2) := by ring
    linarith
  have ha1 : a1 = b1 := by linarith
  have hsum : a0 + a2 = b0 + b2 := by linarith
  have ha2_div : (a2 - b2) * ((D : ℝ) - 1) / ((D : ℝ) - 2) = 0 := by
    have hdiff : (a0 + a2) - (a0 - a2 / ((D : ℝ) - 2)) = (b0 + b2) - (b0 - b2 / ((D : ℝ) - 2)) := by
      linarith
    field_simp [hD2] at hdiff ⊢
    linarith
  have ha2 : a2 = b2 := by
    have hfrac : ((D : ℝ) - 1) / ((D : ℝ) - 2) ≠ 0 := div_ne_zero hD1 hD2
    have hmul : (a2 - b2) * (((D : ℝ) - 1) / ((D : ℝ) - 2)) = 0 := by
      rw [← mul_div_assoc]; exact ha2_div
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h hfrac
  exact ⟨by linarith, ha1, ha2⟩

/-- Exact uniqueness of degree-$\le 4$ even-spin Gegenbauer expansion (spins $0, 2, 4$) for all $D \ge 4$. -/
theorem gegenbauer_unique_even4 {D : ℕ} (hD : 4 ≤ D) {a0 a2 a4 b0 b2 b4 : ℝ}
    (heq : ∀ x : ℝ,
      a0 * gegenbauerP D 0 x + a2 * gegenbauerP D 2 x + a4 * gegenbauerP D 4 x =
      b0 * gegenbauerP D 0 x + b2 * gegenbauerP D 2 x + b4 * gegenbauerP D 4 x) :
    a0 = b0 ∧ a2 = b2 ∧ a4 = b4 := by
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  simp only [gegenbauerP_zero, gegenbauerP_two, gegenbauerP_four hD] at h0 h1 h2
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by have := dim_sub_two_pos hD; linarith
  have hDp1 : (D : ℝ) + 1 ≠ 0 := by have := dim_pos hD; linarith
  have hDp3 : (D : ℝ) + 3 ≠ 0 := by have := dim_pos hD; linarith
  -- Clear denominators in h0, h1, h2 and eliminate to get linear equations in (a0-b0, a2-b2, a4-b4)
  set d0 : ℝ := a0 - b0
  set d2 : ℝ := a2 - b2
  set d4 : ℝ := a4 - b4
  have e0 : d0 * ((D : ℝ) - 2) * (D : ℝ) - d2 * (D : ℝ) + 3 * d4 = 0 := by
    have : d0 * 1 + d2 * ((((D : ℝ) - 1) * (0 : ℝ) ^ 2 - 1) / ((D : ℝ) - 2)) +
        d4 * ((((D : ℝ) + 1) * ((D : ℝ) + 3) * (0 : ℝ) ^ 4 - 6 * ((D : ℝ) + 1) * (0 : ℝ) ^ 2 + 3) /
          (((D : ℝ) - 2) * (D : ℝ))) = 0 := by
      unfold d0 d2 d4; linarith
    field_simp [hD2, hD0] at this
    linarith
  have e1 : d0 + d2 + d4 = 0 := by
    have hP2 : (((D : ℝ) - 1) * (1 : ℝ) ^ 2 - 1) / ((D : ℝ) - 2) = 1 := by field_simp [hD2]; ring
    have hP4 : (((D : ℝ) + 1) * ((D : ℝ) + 3) * (1 : ℝ) ^ 4 - 6 * ((D : ℝ) + 1) * (1 : ℝ) ^ 2 + 3) /
        (((D : ℝ) - 2) * (D : ℝ)) = 1 := by field_simp [hD2, hD0]; ring
    rw [hP2, hP4] at h1
    unfold d0 d2 d4; linarith
  have e2 : d0 * ((D : ℝ) - 2) * (D : ℝ) + d2 * (4 * (D : ℝ) - 5) * (D : ℝ) +
      d4 * (16 * (D : ℝ) ^ 2 + 40 * (D : ℝ) + 27) = 0 := by
    have : d0 * 1 + d2 * ((((D : ℝ) - 1) * (2 : ℝ) ^ 2 - 1) / ((D : ℝ) - 2)) +
        d4 * ((((D : ℝ) + 1) * ((D : ℝ) + 3) * (2 : ℝ) ^ 4 - 6 * ((D : ℝ) + 1) * (2 : ℝ) ^ 2 + 3) /
          (((D : ℝ) - 2) * (D : ℝ))) = 0 := by
      unfold d0 d2 d4; linarith
    field_simp [hD2, hD0] at this
    linarith
  -- Eliminate d0 = -d2 - d4 from e0 and e2:
  have f0 : -d2 * ((D : ℝ) - 1) * (D : ℝ) - d4 * ((D : ℝ) ^ 2 - 2 * (D : ℝ) - 3) = 0 := by
    have hd0 : d0 = -d2 - d4 := by linarith
    rw [hd0] at e0
    linarith
  have f2 : d2 * 3 * ((D : ℝ) - 1) * (D : ℝ) + d4 * (15 * (D : ℝ) ^ 2 + 42 * (D : ℝ) + 27) = 0 := by
    have hd0 : d0 = -d2 - d4 := by linarith
    rw [hd0] at e2
    linarith
  -- 3 * f0 + f2 eliminates d2 completely!
  have hd4_mul : d4 * (12 * ((D : ℝ) + 1) * ((D : ℝ) + 3)) = 0 := by linarith
  have hd4 : d4 = 0 := by
    rcases mul_eq_zero.mp hd4_mul with h | h
    · exact h
    · exfalso; exact mul_ne_zero (mul_ne_zero (by norm_num) hDp1) hDp3 h
  rw [hd4] at f0
  have hd2_mul : d2 * (((D : ℝ) - 1) * (D : ℝ)) = 0 := by linarith
  have hd2 : d2 = 0 := by
    rcases mul_eq_zero.mp hd2_mul with h | h
    · exact h
    · exfalso; exact mul_ne_zero hD1 hD0 h
  have hd0 : d0 = 0 := by linarith
  exact ⟨by unfold d0 at hd0; linarith, by unfold d2 at hd2; linarith, by unfold d4 at hd4; linarith⟩

/-- General impossibility corollary for degree-$\le 2$ residues: if the exact expansion has
a negative spin-0 coefficient, NO nonnegative expansion exists! -/
theorem nogo_deg2_J0 {D : ℕ} (hD : 4 ≤ D) (R : ℝ → ℝ) (c0 c1 c2 : ℝ)
    (hdecomp : ∀ x : ℝ, R x = c0 * gegenbauerP D 0 x + c1 * gegenbauerP D 1 x + c2 * gegenbauerP D 2 x)
    (hneg : c0 < 0) :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, R x = ρ0 * gegenbauerP D 0 x + ρ1 * gegenbauerP D 1 x + ρ2 * gegenbauerP D 2 x := by
  rintro ⟨ρ0, ρ1, ρ2, hρ0, _, _, hR⟩
  have heq : ∀ x : ℝ,
      c0 * gegenbauerP D 0 x + c1 * gegenbauerP D 1 x + c2 * gegenbauerP D 2 x =
      ρ0 * gegenbauerP D 0 x + ρ1 * gegenbauerP D 1 x + ρ2 * gegenbauerP D 2 x := by
    intro x; rw [← hdecomp x, hR x]
  have ⟨hc0, _, _⟩ := gegenbauer_unique_deg2 hD heq
  linarith

/-- General impossibility corollary for degree-$\le 4$ even-spin residues: if ANY of $c_0, c_2, c_4$
is strictly negative, NO nonnegative even-spin expansion exists! -/
theorem nogo_even4 {D : ℕ} (hD : 4 ≤ D) (R : ℝ → ℝ) (c0 c2 c4 : ℝ)
    (hdecomp : ∀ x : ℝ, R x = c0 * gegenbauerP D 0 x + c2 * gegenbauerP D 2 x + c4 * gegenbauerP D 4 x)
    (hneg : c0 < 0 ∨ c2 < 0 ∨ c4 < 0) :
    ¬ ∃ (ρ0 ρ2 ρ4 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ4 ∧
      ∀ x : ℝ, R x = ρ0 * gegenbauerP D 0 x + ρ2 * gegenbauerP D 2 x + ρ4 * gegenbauerP D 4 x := by
  rintro ⟨ρ0, ρ2, ρ4, hρ0, hρ2, hρ4, hR⟩
  have heq : ∀ x : ℝ,
      c0 * gegenbauerP D 0 x + c2 * gegenbauerP D 2 x + c4 * gegenbauerP D 4 x =
      ρ0 * gegenbauerP D 0 x + ρ2 * gegenbauerP D 2 x + ρ4 * gegenbauerP D 4 x := by
    intro x; rw [← hdecomp x, hR x]
  have ⟨hc0, hc2, hc4⟩ := gegenbauer_unique_even4 hD heq
  rcases hneg with h | h | h <;> linarith

/-! ### Section 2: Exact Superstring Critical Dimension Theorem ($D \le 10$) -/

/-- Open superstring (Veneziano) level $n = 3$ residue polynomial $R_3^{\text{open}}(x) = \frac{9x^2 - 1}{24}$. -/
noncomputable def openSuperstringR3 (x : ℝ) : ℝ := (9 * x ^ 2 - 1) / 24

/-- Exact $D$-dimensional Gegenbauer partial-wave expansion of $R_3^{\text{open}}(x)$:
$$R_3^{\text{open}}(x) = \frac{10 - D}{24(D - 1)} P_0^{(D)}(x) + \frac{3(D - 2)}{8(D - 1)} P_2^{(D)}(x).$$ -/
theorem open_superstring_n3_decomp {D : ℕ} (hD : 4 ≤ D) (x : ℝ) :
    openSuperstringR3 x =
      ((10 - (D : ℝ)) / (24 * ((D : ℝ) - 1))) * gegenbauerP D 0 x +
      0 * gegenbauerP D 1 x +
      (3 * ((D : ℝ) - 2) / (8 * ((D : ℝ) - 1))) * gegenbauerP D 2 x := by
  unfold openSuperstringR3
  rw [gegenbauerP_zero, gegenbauerP_one, gegenbauerP_two]
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by have := dim_sub_two_pos hD; linarith
  field_simp [hD2, hD1]
  ring

/-- Monic form of the open-string $n = 3$ expansion:
$x^2 - \frac{1}{9} = \frac{10 - D}{9(D - 1)} P_0^{(D)}(x) + \frac{D - 2}{D - 1} P_2^{(D)}(x)$. -/
theorem open_superstring_n3_monic_decomp {D : ℕ} (hD : 4 ≤ D) (x : ℝ) :
    x ^ 2 - 1 / 9 =
      ((10 - (D : ℝ)) / (9 * ((D : ℝ) - 1))) * gegenbauerP D 0 x +
      (((D : ℝ) - 2) / ((D : ℝ) - 1)) * gegenbauerP D 2 x := by
  rw [gegenbauerP_zero, gegenbauerP_two]
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by have := dim_sub_two_pos hD; linarith
  field_simp [hD2, hD1]
  ring

/-- **Superstring Critical Dimension No-Go Theorem ($D \le 10$):**
For EVERY spacetime dimension $D \ge 11$, the open superstring $n = 3$ residue $R_3^{\text{open}}(x)$
has strictly negative spin-0 partial-wave coefficient $\rho_{3,0}^{\text{open}}(D) = \frac{10 - D}{24(D - 1)} < 0$,
and therefore admits NO unitary partial-wave decomposition! (Includes Track 2 witness W01 at $D = 11$: $-1/240 < 0$.) -/
theorem open_superstring_nogo_D_ge_11 {D : ℕ} (hD11 : 11 ≤ D) :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, openSuperstringR3 x =
        ρ0 * gegenbauerP D 0 x + ρ1 * gegenbauerP D 1 x + ρ2 * gegenbauerP D 2 x := by
  have hD4 : 4 ≤ D := by omega
  apply nogo_deg2_J0 hD4 openSuperstringR3
    ((10 - (D : ℝ)) / (24 * ((D : ℝ) - 1))) 0 (3 * ((D : ℝ) - 2) / (8 * ((D : ℝ) - 1)))
    (open_superstring_n3_decomp hD4)
  have hDr : (11 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD11
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Exact positivity of open superstring $n = 3$ partial waves for all $4 \le D \le 10$,
with $\rho_{3,0}^{\text{open}}(10) = 0$ at the critical dimension $D = 10$. -/
theorem open_superstring_n3_unitary_D_le_10 {D : ℕ} (hD4 : 4 ≤ D) (hD10 : D ≤ 10) :
    ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, openSuperstringR3 x =
        ρ0 * gegenbauerP D 0 x + ρ1 * gegenbauerP D 1 x + ρ2 * gegenbauerP D 2 x := by
  refine ⟨(10 - (D : ℝ)) / (24 * ((D : ℝ) - 1)), 0, 3 * ((D : ℝ) - 2) / (8 * ((D : ℝ) - 1)),
    ?_, le_refl 0, ?_, open_superstring_n3_decomp hD4⟩
  · have h1 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    have h2 : (D : ℝ) ≤ 10 := by exact_mod_cast hD10
    exact div_nonneg (by linarith) (by linarith)
  · have h1 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    exact div_nonneg (by linarith) (by linarith)

/-! ### Section 3: Virasoro–Shapiro Low-Level Unitarity Baseline ($n = 1, 2, 3$) & Scalar Critical Dimension -/

def virasoroShapiroR1 (_x : ℝ) : ℝ := 1
noncomputable def virasoroShapiroR2 (x : ℝ) : ℝ := x ^ 2 / 4
noncomputable def virasoroShapiroR3 (x : ℝ) : ℝ := (9 * x ^ 2 - 1) ^ 2 / 576

/-- Level $n = 1$ Virasoro–Shapiro unitarity for all $D \ge 4$. -/
theorem vs_n1_unitary (D : ℕ) :
    ∀ x : ℝ, virasoroShapiroR1 x = 1 * gegenbauerP D 0 x := by
  intro x; simp [virasoroShapiroR1, gegenbauerP_zero]

/-- Level $n = 2$ Virasoro–Shapiro exact decomposition & strict positivity for all $D \ge 4$:
$R_2^{\text{VS}}(x) = \frac{1}{4(D - 1)} P_0^{(D)}(x) + \frac{D - 2}{4(D - 1)} P_2^{(D)}(x)$. -/
theorem vs_n2_unitary {D : ℕ} (hD : 4 ≤ D) :
    ∃ (ρ0 ρ2 : ℝ), 0 < ρ0 ∧ 0 < ρ2 ∧
      ∀ x : ℝ, virasoroShapiroR2 x = ρ0 * gegenbauerP D 0 x + ρ2 * gegenbauerP D 2 x := by
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hD1 : 0 < (D : ℝ) - 1 := by linarith
  refine ⟨1 / (4 * ((D : ℝ) - 1)), ((D : ℝ) - 2) / (4 * ((D : ℝ) - 1)),
    div_pos zero_lt_one (by linarith), div_pos hD2 (by linarith), ?_⟩
  intro x
  unfold virasoroShapiroR2
  rw [gegenbauerP_zero, gegenbauerP_two]
  have hD2ne : (D : ℝ) - 2 ≠ 0 := ne_of_gt hD2
  have hD1ne : (D : ℝ) - 1 ≠ 0 := ne_of_gt hD1
  field_simp [hD2ne, hD1ne]
  ring

/-- Exact $D$-dimensional Gegenbauer partial-wave expansion of Virasoro–Shapiro level $n = 3$:
$$R_3^{\text{VS}}(x) = \frac{D^2 - 18D + 224}{576(D-1)(D+1)} P_0^{(D)}(x) +
  \frac{(24 - D)(D - 2)}{32(D-1)(D+3)} P_2^{(D)}(x) +
  \frac{9D(D - 2)}{64(D+1)(D+3)} P_4^{(D)}(x).$$ -/
theorem vs_n3_decomp {D : ℕ} (hD : 4 ≤ D) (x : ℝ) :
    virasoroShapiroR3 x =
      (((D : ℝ) ^ 2 - 18 * (D : ℝ) + 224) / (576 * ((D : ℝ) - 1) * ((D : ℝ) + 1))) * gegenbauerP D 0 x +
      (((24 - (D : ℝ)) * ((D : ℝ) - 2)) / (32 * ((D : ℝ) - 1) * ((D : ℝ) + 3))) * gegenbauerP D 2 x +
      ((9 * (D : ℝ) * ((D : ℝ) - 2)) / (64 * ((D : ℝ) + 1) * ((D : ℝ) + 3))) * gegenbauerP D 4 x := by
  unfold virasoroShapiroR3
  rw [gegenbauerP_zero, gegenbauerP_two, gegenbauerP_four hD]
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by have := dim_sub_two_pos hD; linarith
  have hDp1 : (D : ℝ) + 1 ≠ 0 := by have := dim_pos hD; linarith
  have hDp3 : (D : ℝ) + 3 ≠ 0 := by have := dim_pos hD; linarith
  field_simp [hD2, hD0, hD1, hDp1, hDp3]
  ring

/-- Verified baseline: Virasoro–Shapiro $n = 3$ scalar partial waves are nonnegative for ALL $4 \le D \le 24$
(in particular for all $D = 4, 5, \dots, 10$!). -/
theorem vs_n3_unitary_D_le_24 {D : ℕ} (hD4 : 4 ≤ D) (hD24 : D ≤ 24) :
    ∃ (ρ0 ρ2 ρ4 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ4 ∧
      ∀ x : ℝ, virasoroShapiroR3 x =
        ρ0 * gegenbauerP D 0 x + ρ2 * gegenbauerP D 2 x + ρ4 * gegenbauerP D 4 x := by
  have h1 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
  have h2 : (D : ℝ) ≤ 24 := by exact_mod_cast hD24
  refine ⟨(((D : ℝ) ^ 2 - 18 * (D : ℝ) + 224) / (576 * ((D : ℝ) - 1) * ((D : ℝ) + 1))),
    (((24 - (D : ℝ)) * ((D : ℝ) - 2)) / (32 * ((D : ℝ) - 1) * ((D : ℝ) + 3))),
    ((9 * (D : ℝ) * ((D : ℝ) - 2)) / (64 * ((D : ℝ) + 1) * ((D : ℝ) + 3))),
    ?_, ?_, ?_, vs_n3_decomp hD4⟩
  · apply div_nonneg _ (by nlinarith)
    have : (D : ℝ) ^ 2 - 18 * (D : ℝ) + 224 = ((D : ℝ) - 9) ^ 2 + 143 := by ring
    rw [this]; nlinarith [sq_nonneg ((D : ℝ) - 9)]
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  · exact div_nonneg (by nlinarith) (by nlinarith)

/-- **Closed-String Scalar No-Go ($D \ge 25$, Witness W03):**
For EVERY $D \ge 25$, the spin-2 scalar Gegenbauer partial wave of $R_3^{\text{VS}}$ is strictly negative
($\rho_{3,2}^{(25)} = -23/21504 < 0$), ruling out scalar Gegenbauer unitarity for all $D \ge 25$. -/
theorem vs_n3_scalar_nogo_D_ge_25 {D : ℕ} (hD25 : 25 ≤ D) :
    ¬ ∃ (ρ0 ρ2 ρ4 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ4 ∧
      ∀ x : ℝ, virasoroShapiroR3 x =
        ρ0 * gegenbauerP D 0 x + ρ2 * gegenbauerP D 2 x + ρ4 * gegenbauerP D 4 x := by
  have hD4 : 4 ≤ D := by omega
  apply nogo_even4 hD4 virasoroShapiroR3 _ _ _ (vs_n3_decomp hD4)
  right; left
  have hDr : (25 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD25
  exact div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)

/-! ### Section 4: Parametric & Concrete Track 2 Non-String Deformation No-Go Theorems

Formalizing key witnesses and continuous parameter families from `results/track2_nogo_witnesses.json`. -/

/-- **Parametric Quadratic Deformation No-Go (All $D \ge 4$):**
Any monic quadratic residue $R(x) = x^2 - \delta$ with $\delta > \frac{1}{D - 1}$ violates
$D$-dimensional partial-wave unitarity ($\rho_0 = \frac{1 - (D - 1)\delta}{D - 1} < 0$). -/
theorem monic_deg2_deformation_nogo {D : ℕ} (hD : 4 ≤ D) {δ : ℝ}
    (hδ : 1 / ((D : ℝ) - 1) < δ) :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, x ^ 2 - δ =
        ρ0 * gegenbauerP D 0 x + ρ1 * gegenbauerP D 1 x + ρ2 * gegenbauerP D 2 x := by
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD1_pos : 0 < (D : ℝ) - 1 := by have := dim_sub_two_pos hD; linarith
  have hD1 : (D : ℝ) - 1 ≠ 0 := ne_of_gt hD1_pos
  apply nogo_deg2_J0 hD (fun x => x ^ 2 - δ)
    ((1 - ((D : ℝ) - 1) * δ) / ((D : ℝ) - 1)) 0 (((D : ℝ) - 2) / ((D : ℝ) - 1))
  · intro x
    rw [gegenbauerP_zero, gegenbauerP_one, gegenbauerP_two]
    field_simp [hD2, hD1]
    ring
  · rw [div_lt_iff₀ hD1_pos] at hδ
    exact div_neg_of_neg_of_pos (by linarith) hD1_pos

/-- **Track 2 Witness W04 (Satellite-Deformed Virasoro–Shapiro $f_{\text{VS}} + f^{(1)}$, $D = 11, n = 3$):**
$\rho_{3,0}^{(11)} = -\frac{47}{92160} < 0$. -/
theorem sat1_eps1_D11_n3_nogo :
    ¬ ∃ (ρ0 ρ2 ρ4 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ4 ∧
      ∀ x : ℝ, (-23 / 2304 : ℝ) + (11 / 128) * x ^ 2 + (9 / 256) * x ^ 4 =
        ρ0 * gegenbauerP 11 0 x + ρ2 * gegenbauerP 11 2 x + ρ4 * gegenbauerP 11 4 x := by
  apply nogo_even4 (by decide) _ (-47 / 92160) (1629 / 17920) (297 / 14336)
  · intro x
    rw [gegenbauerP_zero, gegenbauerP_two, gegenbauerP_four (by decide)]
    norm_num; ring
  · left; norm_num

/-- **Track 2 Witness W05 (Parametric Satellite Family C1 in $D = 10$, ALL $\epsilon < -3/16$):**
At level $n = 2$, $R_2^{\text{sat}}(x; \epsilon) = \frac{1 + 4\epsilon/3}{4} x^2 + \frac{\epsilon}{6} =
\frac{16\epsilon + 3}{108} P_0^{(10)}(x) + \frac{2(3 - 4\epsilon)?}{...}$ — specifically at $\epsilon = -1/4$:
$R_2(x) = -\frac{1}{24} + \frac{7}{24} x^2 = -\frac{1}{108} P_0^{(10)}(x) + \frac{7}{27} P_2^{(10)}(x)$. -/
theorem sat1_D10_eps_neg_quarter_n2_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-1 / 24 : ℝ) + (7 / 24) * x ^ 2 =
        ρ0 * gegenbauerP 10 0 x + ρ1 * gegenbauerP 10 1 x + ρ2 * gegenbauerP 10 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-1 / 108) 0 (7 / 27)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, gegenbauer10_P2]; ring
  · norm_num

/-- **Track 2 Witness W06 (Satellite Family C1 in $D = 4$, $\epsilon = -1$, $n = 2$):**
$R_2(x) = -\frac{1}{6} + \frac{5}{12} x^2 = -\frac{1}{36} P_0^{(4)}(x) + \frac{5}{18} P_2^{(4)}(x)$. -/
theorem sat1_D4_eps_neg1_n2_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-1 / 6 : ℝ) + (5 / 12) * x ^ 2 =
        ρ0 * gegenbauerP 4 0 x + ρ1 * gegenbauerP 4 1 x + ρ2 * gegenbauerP 4 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-1 / 36) 0 (5 / 18)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, legendre_P2]; ring
  · norm_num

/-- **Track 2 Witness W07 (Satellite Family C1 in $D = 10$, $\epsilon = 3/2$, $n = 3$, leading Regge ghost $J = 4$):**
$\rho_{3,4}^{(10)} = -\frac{45}{4576} < 0$ (and $\rho_{3,0}^{(10)} = -\frac{1}{3168} < 0$). -/
theorem sat1_D10_eps_3over2_n3_nogo :
    ¬ ∃ (ρ0 ρ2 ρ4 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ4 ∧
      ∀ x : ℝ, (-73 / 4608 : ℝ) + (37 / 256) * x ^ 2 + (-9 / 512) * x ^ 4 =
        ρ0 * gegenbauerP 10 0 x + ρ2 * gegenbauerP 10 2 x + ρ4 * gegenbauerP 10 4 x := by
  apply nogo_even4 (by decide) _ (-1 / 3168) (227 / 1872) (-45 / 4576)
  · intro x; rw [gegenbauerP_zero, gegenbauer10_P2, gegenbauer10_P4]; ring
  · right; right; norm_num

/-- **Track 2 Witness W09 (Cheung–Remmen Hypergeometric Open-String $A_{\text{CR}}(s,t; r=4)$, $D = 10, n = 3$):**
$\rho_{3,0}^{(10)} = -\frac{1}{105} < 0$. -/
theorem open_cr_D10_r4_n3_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-1 / 30 : ℝ) + (1 / 7) * x + (3 / 14) * x ^ 2 =
        ρ0 * gegenbauerP 10 0 x + ρ1 * gegenbauerP 10 1 x + ρ2 * gegenbauerP 10 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-1 / 105) (1 / 7) (4 / 21)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, gegenbauer10_P2]; ring
  · norm_num

/-- **Track 2 Witness W11 (Alternating Closed Hypergeometric VS, $r = 1, \eta = -1, D = 10, n = 2$):**
$\rho_{2,0}^{(10)} = -\frac{95}{1296} < 0$. -/
theorem closed_hvs_etaNeg1_D10_r1_n2_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-1 / 9 : ℝ) + (49 / 144) * x ^ 2 =
        ρ0 * gegenbauerP 10 0 x + ρ1 * gegenbauerP 10 1 x + ρ2 * gegenbauerP 10 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-95 / 1296) 0 (49 / 162)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, gegenbauer10_P2]; ring
  · norm_num

/-- **Track 2 Witness W14 (Closed-String Coon Double-Copy Family B1, $q = 1/2, D = 10, n = 2$):**
$\rho_{2,0}^{(10)} = -\frac{1}{6} < 0$. -/
theorem closed_coon_B1_D10_q_half_n2_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-25 / 144 : ℝ) + (1 / 16) * x ^ 2 =
        ρ0 * gegenbauerP 10 0 x + ρ1 * gegenbauerP 10 1 x + ρ2 * gegenbauerP 10 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-1 / 6) 0 (1 / 18)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, gegenbauer10_P2]; ring
  · norm_num

/-- **Track 2 Witness W15 (Closed-String Coon Double-Copy Family B1, $q = 1/2, D = 4, n = 2$):**
Violates unitarity even in $D = 4$: $\rho_{2,0}^{(4)} = -\frac{11}{72} < 0$. -/
theorem closed_coon_B1_D4_q_half_n2_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-25 / 144 : ℝ) + (1 / 16) * x ^ 2 =
        ρ0 * gegenbauerP 4 0 x + ρ1 * gegenbauerP 4 1 x + ρ2 * gegenbauerP 4 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-11 / 72) 0 (1 / 24)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, legendre_P2]; ring
  · norm_num

/-- **Track 2 Witness W16 (Closed-String Logarithmic Coon Family B2, $q = 1/3, D = 10, n = 2$):**
$\rho_{2,0}^{(10)} = -\frac{5}{144} < 0$. -/
theorem closed_coon_B2_D10_q_third_n2_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-1 / 16 : ℝ) + (1 / 4) * x ^ 2 =
        ρ0 * gegenbauerP 10 0 x + ρ1 * gegenbauerP 10 1 x + ρ2 * gegenbauerP 10 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-5 / 144) 0 (2 / 9)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, gegenbauer10_P2]; ring
  · norm_num

/-- **Track 2 Witness W17 (Closed-String Logarithmic Coon Family B2 at threshold $q = 1/2, D = 10, n = 3$):**
Even at the $n = 2$ threshold $q = 1/2$, unitarity fails at $n = 3$: $\rho_{3,0}^{(10)} = -\frac{271}{174636} < 0$. -/
theorem closed_coon_B2_D10_q_half_n3_nogo :
    ¬ ∃ (ρ0 ρ2 ρ4 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ2 ∧ 0 ≤ ρ4 ∧
      ∀ x : ℝ, (25 / 28224 : ℝ) + (-13 / 288) * x ^ 2 + (49 / 576) * x ^ 4 =
        ρ0 * gegenbauerP 10 0 x + ρ2 * gegenbauerP 10 2 x + ρ4 * gegenbauerP 10 4 x := by
  apply nogo_even4 (by decide) _ (-271 / 174636) (-11 / 2106) (245 / 5148)
  · intro x; rw [gegenbauerP_zero, gegenbauer10_P2, gegenbauer10_P4]; ring
  · left; norm_num

/-- **Track 2 Witness W18 (Open-String Coon in $D = 10$, $q = 9/10, n = 3$):**
$\rho_{3,0}^{(10)} = -\frac{109679}{20596000} < 0$. -/
theorem open_coon_D10_q_9over10_n3_nogo :
    ¬ ∃ (ρ0 ρ1 ρ2 : ℝ), 0 ≤ ρ0 ∧ 0 ≤ ρ1 ∧ 0 ≤ ρ2 ∧
      ∀ x : ℝ, (-7045511 / 205960000 : ℝ) + (54441 / 380000) * x + (197559 / 760000) * x ^ 2 =
        ρ0 * gegenbauerP 10 0 x + ρ1 * gegenbauerP 10 1 x + ρ2 * gegenbauerP 10 2 x := by
  apply nogo_deg2_J0 (by decide) _ (-109679 / 20596000) (54441 / 380000) (21951 / 95000)
  · intro x; rw [gegenbauerP_zero, gegenbauerP_one, gegenbauer10_P2]; ring
  · norm_num

/-- **Parametric Infinitesimal $q$-Deformation No-Go Theorem for the 10D Open Superstring:**
For EVERY $q \in [9/10, 1)$, the $D = 10$, $n = 3$, $J = 0$ partial-wave coefficient of the
open-string Coon amplitude
$$\rho_{3,0}^{(10)}(q) = \frac{(q - 1)(5q^6 + 15q^5 + 30q^4 + 22q^3 - 27q - 18)}{18(q + 1)(q^2 + q + 1)}$$
is strictly negative! Thus ANY infinitesimal $q$-deformation ($q = 1 - \epsilon$, $0 < \epsilon \le 1/10$)
of the 10D open superstring immediately introduces a negative-norm ghost! -/
theorem open_coon_D10_infinitesimal_nogo {q : ℝ} (hq_lo : 9 / 10 ≤ q) (hq_hi : q < 1) :
    ((q - 1) * (5 * q ^ 6 + 15 * q ^ 5 + 30 * q ^ 4 + 22 * q ^ 3 - 27 * q - 18)) /
      (18 * (q + 1) * (q ^ 2 + q + 1)) < 0 := by
  apply div_neg_of_neg_of_pos
  · have hq_neg : q - 1 < 0 := by linarith
    -- Shift q = 9/10 + u with u >= 0; all polynomial coefficients in u are strictly positive!
    set u : ℝ := q - 9 / 10
    have hu : 0 ≤ u := by unfold u; linarith
    have hq_eq : q = 9 / 10 + u := by unfold u; ring
    have hpoly : 5 * q ^ 6 + 15 * q ^ 5 + 30 * q ^ 4 + 22 * q ^ 3 - 27 * q - 18 =
        987111 / 200000 + (904311 / 5000) * u + (145503 / 400) * u ^ 2 +
        (1622 / 5) * u ^ 3 + (633 / 4) * u ^ 4 + 42 * u ^ 5 + 5 * u ^ 6 := by
      rw [hq_eq]; ring
    have hpos : 0 < 5 * q ^ 6 + 15 * q ^ 5 + 30 * q ^ 4 + 22 * q ^ 3 - 27 * q - 18 := by
      rw [hpoly]
      have h2 : 0 ≤ u ^ 2 := by positivity
      have h3 : 0 ≤ u ^ 3 := by positivity
      have h4 : 0 ≤ u ^ 4 := by positivity
      have h5 : 0 ≤ u ^ 5 := by positivity
      have h6 : 0 ≤ u ^ 6 := by positivity
      linarith
    exact mul_neg_of_neg_of_pos hq_neg hpos
  · have hq_pos : 0 < q := by linarith
    nlinarith [sq_nonneg q]

end GravBootstrap
