import GravBootstrap.SumRules

/-!
# Phase 4: Mixed $(g, X_1)$ S-Matrix Bootstrap Formalization

This module formalizes the mixed-channel positivity system coupling $gg \to gg$ ($f$),
$gg \to gX_1$ ($\hat{h}$), and $gX_1 \to gX_1$ ($k$) from `theory/mixed_system.md`:

## Part I: General $2 \times 2$ Mixed-Channel Positivity & Schur-Complement Framework
- `IsPSD2x2`: the $2 \times 2$ positive semidefinite coupling matrix condition
  $\rho^f \ge 0$, $\rho^k \ge 0$, $c^2 \le \rho^f \rho^k$ at level $n \ge 2$, spin $J \ge 2$.
- `isPSD2x2_of_finite_sum` & `isPSD2x2_of_finite_sum_eq_iff_proportional`: exact Cauchy–Schwarz
  theorem over `Finset` via Lagrange's identity, with equality iff proportional (rank-1).
- `isPSD2x2_ratio_form` & `isPSD2x2_ratio_form_general`: ratio-form positivity (`mixed_system.md`
  eq. 1.2) relative to a rank-1 ($\sigma = 1$) or general reference theory.
- `isPSD2x2_zero_forces_c_zero`: vanishing $\rho^f = 0$ forces $c = 0$.
- `MixedChannel`, `MixedState`, `MixedSpectrum`, and **`mixed_functional_nonneg`**: reusable
  kernel-verified soundness engine for ANY $2 \times 2$ mixed SDP dual certificate.

## Part II: Exact $D = 8$ Gegenbauer Equivalence for $4D$ Spinning $gg \to gX_1$ Partial Waves
- `jacobiP22`: Jacobi polynomials $P_k^{(2,2)}(x)$ defined by their exact three-term recurrence.
- **`gegenbauerP8_eq_norm_jacobiP22`**: exact ALL-$k$ identity
  $P_k^{(8)}(x) = P_k^{(2,2)}(x) / P_k^{(2,2)}(1)$, plus closed forms for $k = 0, 1, 2, 3, 4$.
- Exact low-level string $gg \to gX_1$ partial-wave polynomials $q_2 = -1$,
  $q_3 = -\frac{1}{4}(t+1)^2$, $q_4 = -\frac{1}{36}(t+1)^2(t+2)^2$ and their exact
  **single-sign** $D = 8$ Gegenbauer expansions (strictly negative, even spins only).

## Part III: Exact Leading-Trajectory Rigidity & Restoration Theorems (`mixed_system.md` §4–5)
- Exact all-$n$ factorial derivations of the leading-trajectory ratios of $f_{\rm sat1}$,
  $f_{\rm VS} + c W$, and $\delta\hat{h}$.
- **`leading_traj_fails_with_string_hk_sat1`** & **`leading_traj_fails_with_string_hk_k3`**:
  keeping string $(\hat{h}_{\rm VS}, k_{\rm VS})$ violates the leading-trajectory $2 \times 2$
  bound at every level $n \ge 2$ for every $\epsilon > 0$ (resp. $c > 0$).
- **`k3_survivor_leading_traj_restored_all_n`**: for every $0 < c \le 1$ and every $n \ge 2$,
  $\hat{h}_{\rm VS} + c\,\delta\hat{h}$ with $k = k_{\rm VS}$ restores the leading-trajectory
  $2 \times 2$ inequality at all levels (while `k3_survivor_half_dh_fails_large_n` proves
  half that coefficient fails at large $n$).
- **`sat1_eps1_single_dh_nogo`**: no single constant multiple $\hat{h}_{\rm VS} + \alpha\,\delta\hat{h}$
  with $k = k_{\rm VS}$ satisfies the leading-trajectory bound for $f_{\rm sat1}$ at $\epsilon = 1$
  for all $n \ge 2$ (exact finite contradiction between $n = 2$ and $n = 20$).
- **`sat1_two_term_h_restored_all_eps_all_n`**: the two-term deformation
  $\hat{h}_{\rm VS} + \epsilon(3 H_2 + 2 H_3)$ strictly restores $f_{\rm sat1}$'s leading
  trajectory for every $\epsilon \in (0, 1]$ and every $n \ge 2$.

## Part IV: Exact $gg \to gX_1$ Superconvergence Sum-Rule Telescoping & Free-Diagonal Projection
- **`hVS_sum_rule_telescoping`**: exact finite-$N$ telescoping identity
  $\sum_{n=2}^N R^h_n(t)(2n - 1 + t) = t^2(1 + t) - \frac{N^2}{1 + t} a_{N+1}(t)$ for all
  $N \ge 2$ and $t \ne -1$, matching `mixed_system.md` §3 and `phase4_mixed_results.json`.
- **`hVS_sum_rule_neg_int`**: exact zero-tail sum rule at every negative integer $t = -m$ ($m \ge 2$):
  $\sum_{n=2}^m R^h_n(-m)(2n - 1 - m) = -m^2(m - 1)$.
- **`free_diagonal_convex_completion`**: exact Schur-complement completion proving that without
  physical $k$ dispersion sum rules, the free-diagonal relaxation admits every convex mixture
  $(1 - \delta) f + \delta f_{\rm VS}$ with $\hat{h} = \hat{h}_{\rm VS}$.
-/

noncomputable section

namespace GravBootstrap

open scoped BigOperators

/-! ### Part I: General $2 \times 2$ Mixed-Channel Positivity & Schur-Complement Framework -/

/-- The $2 \times 2$ positive semidefinite coupling matrix condition
$\begin{pmatrix} \rho^f & c \\ c & \rho^k \end{pmatrix} \succeq 0$ for any level $n \ge 2$,
spin $J \ge 2$ (`mixed_system.md` eq. 1.1). -/
def IsPSD2x2 (ρf c ρk : ℝ) : Prop :=
  0 ≤ ρf ∧ 0 ≤ ρk ∧ c ^ 2 ≤ ρf * ρk

lemma isPSD2x2_symm {ρf c ρk : ℝ} (h : IsPSD2x2 ρf c ρk) : IsPSD2x2 ρk c ρf :=
  ⟨h.2.1, h.1, by linarith [h.2.2]⟩

lemma isPSD2x2_neg_offdiag {ρf c ρk : ℝ} (h : IsPSD2x2 ρf c ρk) : IsPSD2x2 ρf (-c) ρk :=
  ⟨h.1, h.2.1, by simpa using h.2.2⟩

lemma isPSD2x2_rank1 (a b : ℝ) : IsPSD2x2 (a ^ 2) (a * b) (b ^ 2) :=
  ⟨sq_nonneg a, sq_nonneg b, by ring_nf; exact le_rfl⟩

/-- Raising $\rho^f$ preserves $2 \times 2$ positivity (`mixed_system.md` §5(b)). -/
lemma isPSD2x2_mono_rhoF {ρf ρf' c ρk : ℝ} (h : IsPSD2x2 ρf c ρk) (hle : ρf ≤ ρf') :
    IsPSD2x2 ρf' c ρk :=
  ⟨le_trans h.1 hle, h.2.1, le_trans h.2.2 (mul_le_mul_of_nonneg_right hle h.2.1)⟩

/-- Raising $\rho^k$ preserves $2 \times 2$ positivity. -/
lemma isPSD2x2_mono_rhoK {ρf c ρk ρk' : ℝ} (h : IsPSD2x2 ρf c ρk) (hle : ρk ≤ ρk') :
    IsPSD2x2 ρf c ρk' :=
  isPSD2x2_symm (isPSD2x2_mono_rhoF (isPSD2x2_symm h) hle)

/-- If $\rho^f = 0$ and the $2 \times 2$ matrix is positive semidefinite, then $c = 0$. -/
theorem isPSD2x2_zero_forces_c_zero {ρf c ρk : ℝ} (h0 : ρf = 0) (h : IsPSD2x2 ρf c ρk) :
    c = 0 := by
  have hc2 : c ^ 2 ≤ 0 := by
    have := h.2.2
    rw [h0, zero_mul] at this
    exact this
  have hc2_eq : c ^ 2 = 0 := le_antisymm hc2 (sq_nonneg c)
  exact sq_eq_zero_iff.mp hc2_eq

/-- Symmetric version: if $\rho^k = 0$ and the $2 \times 2$ matrix is PSD, then $c = 0$. -/
theorem isPSD2x2_zero_k_forces_c_zero {ρf c ρk : ℝ} (h0 : ρk = 0) (h : IsPSD2x2 ρf c ρk) :
    c = 0 :=
  isPSD2x2_zero_forces_c_zero h0 (isPSD2x2_symm h)

/-- Schur complement characterization for strictly positive $\rho^f > 0$:
`IsPSD2x2 ρf c ρk ↔ c ^ 2 / ρf ≤ ρk`. -/
theorem isPSD2x2_schur_iff {ρf c ρk : ℝ} (hpos : 0 < ρf) :
    IsPSD2x2 ρf c ρk ↔ c ^ 2 / ρf ≤ ρk := by
  constructor
  · intro h
    rw [div_le_iff₀ hpos]
    linarith [h.2.2]
  · intro h
    have hmul : c ^ 2 ≤ ρf * ρk := by
      rw [div_le_iff₀ hpos] at h
      linarith
    have hρk : 0 ≤ ρk := le_trans (div_nonneg (sq_nonneg c) (le_of_lt hpos)) h
    exact ⟨le_of_lt hpos, hρk, hmul⟩

/-- Quadratic-form characterization of `IsPSD2x2`. -/
theorem isPSD2x2_iff_quadForm (ρf c ρk : ℝ) :
    IsPSD2x2 ρf c ρk ↔ ∀ x y : ℝ, 0 ≤ ρf * x ^ 2 + 2 * c * x * y + ρk * y ^ 2 := by
  constructor
  · intro ⟨hρf, hρk, hdet⟩ x y
    by_cases h0 : ρf = 0
    · have hc0 : c = 0 := isPSD2x2_zero_forces_c_zero h0 ⟨hρf, hρk, hdet⟩
      rw [h0, hc0]
      nlinarith [sq_nonneg y]
    · have hpos : 0 < ρf := lt_of_le_of_ne hρf (Ne.symm h0)
      have hid : ρf * (ρf * x ^ 2 + 2 * c * x * y + ρk * y ^ 2) =
          (ρf * x + c * y) ^ 2 + (ρf * ρk - c ^ 2) * y ^ 2 := by ring
      have hrhs : 0 ≤ (ρf * x + c * y) ^ 2 + (ρf * ρk - c ^ 2) * y ^ 2 := by
        have h1 : 0 ≤ (ρf * x + c * y) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (ρf * ρk - c ^ 2) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)
        linarith
      nlinarith
  · intro hq
    have hρf : 0 ≤ ρf := by simpa using hq 1 0
    have hρk : 0 ≤ ρk := by simpa using hq 0 1
    refine ⟨hρf, hρk, ?_⟩
    by_cases h0 : ρf = 0
    · rw [h0, zero_mul]
      by_contra hgt
      push Not at hgt
      have hc0 : c ≠ 0 := by
        intro hc
        rw [hc] at hgt
        norm_num at hgt
      have hbad := hq (-(ρk + 1) / (2 * c)) 1
      have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc0
      have hcalc : ρf * (-(ρk + 1) / (2 * c)) ^ 2 + 2 * c * (-(ρk + 1) / (2 * c)) * 1 +
          ρk * 1 ^ 2 = -1 := by
        rw [h0]
        field_simp [h2c]
        ring
      linarith
    · have hpos : 0 < ρf := lt_of_le_of_ne hρf (Ne.symm h0)
      have hmin := hq (-c) ρf
      have hcalc : ρf * (-c) ^ 2 + 2 * c * (-c) * ρf + ρk * ρf ^ 2 =
          ρf * (ρf * ρk - c ^ 2) := by ring
      rw [hcalc] at hmin
      nlinarith

/-- The cone of $2 \times 2$ PSD matrices is closed under addition. -/
theorem isPSD2x2_add {ρf₁ c₁ ρk₁ ρf₂ c₂ ρk₂ : ℝ}
    (h₁ : IsPSD2x2 ρf₁ c₁ ρk₁) (h₂ : IsPSD2x2 ρf₂ c₂ ρk₂) :
    IsPSD2x2 (ρf₁ + ρf₂) (c₁ + c₂) (ρk₁ + ρk₂) := by
  rw [isPSD2x2_iff_quadForm] at h₁ h₂ ⊢
  intro x y
  have := add_nonneg (h₁ x y) (h₂ x y)
  linarith

/-- The cone of $2 \times 2$ PSD matrices is closed under nonnegative scaling. -/
theorem isPSD2x2_smul {t ρf c ρk : ℝ} (ht : 0 ≤ t) (h : IsPSD2x2 ρf c ρk) :
    IsPSD2x2 (t * ρf) (t * c) (t * ρk) := by
  refine ⟨mul_nonneg ht h.1, mul_nonneg ht h.2.1, ?_⟩
  have : (t * c) ^ 2 = t ^ 2 * c ^ 2 := by ring
  rw [this]
  have hmul : t * ρf * (t * ρk) = t ^ 2 * (ρf * ρk) := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg t)

/-- **Frobenius / Trace Positivity for $2 \times 2$ PSD Matrices**:
If $M = \begin{pmatrix} M_{11} & M_{12} \\ M_{12} & M_{22} \end{pmatrix} \succeq 0$ and
$P = \begin{pmatrix} \rho^f & c \\ c & \rho^k \end{pmatrix} \succeq 0$, then
$\operatorname{tr}(M \cdot P) = M_{11} \rho^f + 2 M_{12} c + M_{22} \rho^k \ge 0$. -/
theorem isPSD2x2_trace_mul_nonneg {M11 M12 M22 ρf c ρk : ℝ}
    (hM : IsPSD2x2 M11 M12 M22) (hP : IsPSD2x2 ρf c ρk) :
    0 ≤ M11 * ρf + 2 * M12 * c + M22 * ρk := by
  by_cases hM0 : M11 = 0
  · have hM12 : M12 = 0 := isPSD2x2_zero_forces_c_zero hM0 hM
    rw [hM0, hM12]
    nlinarith [hM.2.1, hP.2.1]
  · by_cases hP0 : ρf = 0
    · have hc0 : c = 0 := isPSD2x2_zero_forces_c_zero hP0 hP
      rw [hP0, hc0]
      nlinarith [hM.2.1, hP.2.1]
    · have hMpos : 0 < M11 := lt_of_le_of_ne hM.1 (Ne.symm hM0)
      have hPpos : 0 < ρf := lt_of_le_of_ne hP.1 (Ne.symm hP0)
      have hprod_pos : 0 < M11 * ρf := mul_pos hMpos hPpos
      have hid : (M11 * ρf) * (M11 * ρf + 2 * M12 * c + M22 * ρk) =
          (M11 * ρf + M12 * c) ^ 2 +
            (M11 * M22 - M12 ^ 2) * (ρf * ρk) +
            M12 ^ 2 * (ρf * ρk - c ^ 2) := by ring
      have h1 : 0 ≤ (M11 * ρf + M12 * c) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (M11 * M22 - M12 ^ 2) * (ρf * ρk) :=
        mul_nonneg (sub_nonneg.mpr hM.2.2) (mul_nonneg hP.1 hP.2.1)
      have h3 : 0 ≤ M12 ^ 2 * (ρf * ρk - c ^ 2) :=
        mul_nonneg (sq_nonneg M12) (sub_nonneg.mpr hP.2.2)
      nlinarith

/-- Exact algebraic Lagrange identity over any `Finset`. -/
theorem lagrange_identity_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2) +
      (∑ i ∈ s, ∑ j ∈ s, (a j) ^ 2 * (b i) ^ 2) -
      2 * (∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j)) := by
    have hpt : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 -
          2 * ((a i * b i) * (a j * b j)) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1]
  have hA : ∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
    rw [Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]
  have hB : ∑ i ∈ s, ∑ j ∈ s, (a j) ^ 2 * (b i) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
    rw [Finset.sum_comm]
    exact hA
  have hC : ∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j) =
      (∑ i ∈ s, a i * b i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]
  rw [hA, hB, hC]
  ring

/-- **Cauchy–Schwarz / Outer-Product Positivity over Degenerate Multiplets**:
Any sum over degenerate multiplets $Y \in s$ of rank-1 outer products
$\rho^f = \sum_Y (C^Y_{gg})^2$, $c = \sum_Y C^Y_{gg} C^Y_{gX}$, $\rho^k = \sum_Y (C^Y_{gX})^2$
satisfies `IsPSD2x2 ρf c ρk`. -/
theorem isPSD2x2_of_finite_sum {ι : Type*} (s : Finset ι) (C_gg C_gX : ι → ℝ) :
    IsPSD2x2 (∑ y ∈ s, (C_gg y) ^ 2) (∑ y ∈ s, C_gg y * C_gX y) (∑ y ∈ s, (C_gX y) ^ 2) := by
  refine ⟨Finset.sum_nonneg (fun y _ => sq_nonneg _),
    Finset.sum_nonneg (fun y _ => sq_nonneg _), ?_⟩
  have hlag := lagrange_identity_finset s C_gg C_gX
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (C_gg i * C_gX j - C_gg j * C_gX i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- **Rank-1 Equality Characterization (Cross-Product Form)**:
Equality holds in `isPSD2x2_of_finite_sum` if and only if all $2 \times 2$ minors vanish:
$C^{y_1}_{gg} C^{y_2}_{gX} = C^{y_2}_{gg} C^{y_1}_{gX}$ for all $y_1, y_2 \in s$. -/
theorem isPSD2x2_of_finite_sum_eq_iff {ι : Type*} (s : Finset ι) (C_gg C_gX : ι → ℝ) :
    (∑ y ∈ s, C_gg y * C_gX y) ^ 2 =
        (∑ y ∈ s, (C_gg y) ^ 2) * (∑ y ∈ s, (C_gX y) ^ 2) ↔
      ∀ y₁ ∈ s, ∀ y₂ ∈ s, C_gg y₁ * C_gX y₂ = C_gg y₂ * C_gX y₁ := by
  have hlag := lagrange_identity_finset s C_gg C_gX
  constructor
  · intro heq y₁ hy₁ y₂ hy₂
    have hsum0 : ∑ i ∈ s, ∑ j ∈ s, (C_gg i * C_gX j - C_gg j * C_gX i) ^ 2 = 0 := by
      linarith
    have hinner0 : ∑ j ∈ s, (C_gg y₁ * C_gX j - C_gg j * C_gX y₁) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => sq_nonneg _))).mp hsum0 y₁ hy₁
    have hterm0 : (C_gg y₁ * C_gX y₂ - C_gg y₂ * C_gX y₁) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hinner0 y₂ hy₂
    linarith [sq_eq_zero_iff.mp hterm0]
  · intro hprop
    have hsum0 : ∑ i ∈ s, ∑ j ∈ s, (C_gg i * C_gX j - C_gg j * C_gX i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [hprop i hi j hj, sub_self, zero_pow two_ne_zero]
    linarith

/-- **Rank-1 Equality Characterization (Proportionality Form)**:
Equality holds in `isPSD2x2_of_finite_sum` if and only if $C_{gg} \equiv 0$ on $s$ or
$C_{gX} = \lambda C_{gg}$ on $s$ for some $\lambda \in \mathbb{R}$. -/
theorem isPSD2x2_of_finite_sum_eq_iff_proportional {ι : Type*} (s : Finset ι) (C_gg C_gX : ι → ℝ) :
    (∑ y ∈ s, C_gg y * C_gX y) ^ 2 =
        (∑ y ∈ s, (C_gg y) ^ 2) * (∑ y ∈ s, (C_gX y) ^ 2) ↔
      (∀ y ∈ s, C_gg y = 0) ∨ ∃ lam : ℝ, ∀ y ∈ s, C_gX y = lam * C_gg y := by
  rw [isPSD2x2_of_finite_sum_eq_iff]
  constructor
  · intro hminor
    by_cases hall : ∀ y ∈ s, C_gg y = 0
    · exact Or.inl hall
    · push Not at hall
      rcases hall with ⟨y₀, hy₀, hne⟩
      refine Or.inr ⟨C_gX y₀ / C_gg y₀, fun y hy => ?_⟩
      have hm := hminor y₀ hy₀ y hy
      field_simp [hne]
      linarith
  · intro h y₁ hy₁ y₂ hy₂
    rcases h with hall | ⟨lam, hlam⟩
    · rw [hall y₁ hy₁, hall y₂ hy₂]; ring
    · rw [hlam y₁ hy₁, hlam y₂ hy₂]; ring

/-- The rank-1 slack parameter $\sigma := c^2 / (\rho^f \rho^k)$ from `mixed_system.md` eq. (1.2). -/
def mixedSlack (ρf c ρk : ℝ) : ℝ := c ^ 2 / (ρf * ρk)

lemma mixedSlack_pos {ρf c ρk : ℝ} (hρf : 0 < ρf) (hρk : 0 < ρk) (hc : c ≠ 0) :
    0 < mixedSlack ρf c ρk :=
  div_pos (sq_pos_of_ne_zero hc) (mul_pos hρf hρk)

lemma mixedSlack_le_one {ρf c ρk : ℝ} (hρf : 0 < ρf) (hρk : 0 < ρk) (h : IsPSD2x2 ρf c ρk) :
    mixedSlack ρf c ρk ≤ 1 := by
  unfold mixedSlack
  rw [div_le_one (mul_pos hρf hρk)]
  exact h.2.2

lemma mixedSlack_eq_one_iff {ρf c ρk : ℝ} (hρf : 0 < ρf) (hρk : 0 < ρk) :
    mixedSlack ρf c ρk = 1 ↔ c ^ 2 = ρf * ρk := by
  unfold mixedSlack
  exact div_eq_one_iff_eq (ne_of_gt (mul_pos hρf hρk))

/-- **Ratio-Form Positivity (General $\sigma$, `mixed_system.md` eq. 1.2)**:
For any reference theory with $\rho^f_{\rm VS} > 0$, $\rho^k_{\rm VS} > 0$, $c_{\rm VS} \ne 0$
and slack $\sigma = c_{\rm VS}^2 / (\rho^f_{\rm VS} \rho^k_{\rm VS})$, any PSD target satisfies
$(c^T / c_{\rm VS})^2 \le \sigma^{-1} (\rho^f_T / \rho^f_{\rm VS}) (\rho^k_T / \rho^k_{\rm VS})$. -/
theorem isPSD2x2_ratio_form_general {ρfVS cVS ρkVS ρfT cT ρkT : ℝ}
    (hρfVS : 0 < ρfVS) (hρkVS : 0 < ρkVS) (hcVS : cVS ≠ 0)
    (hT : IsPSD2x2 ρfT cT ρkT) :
    (cT / cVS) ^ 2 ≤
      (cVS ^ 2 / (ρfVS * ρkVS))⁻¹ * (ρfT / ρfVS) * (ρkT / ρkVS) := by
  have hc2pos : 0 < cVS ^ 2 := sq_pos_of_ne_zero hcVS
  have hρf_ne : ρfVS ≠ 0 := ne_of_gt hρfVS
  have hρk_ne : ρkVS ≠ 0 := ne_of_gt hρkVS
  have hEq : (cVS ^ 2 / (ρfVS * ρkVS))⁻¹ * (ρfT / ρfVS) * (ρkT / ρkVS) =
      (ρfT * ρkT) / cVS ^ 2 := by
    field_simp [hρf_ne, hρk_ne, hcVS]
  rw [hEq, div_pow]
  exact div_le_div_of_nonneg_right hT.2.2 (le_of_lt hc2pos)

/-- **Ratio-Form Positivity relative to a Rank-1 Reference Theory ($\sigma = 1$, `mixed_system.md` eq. 1.2 / 4.1)**:
When the reference theory has $\sigma = 1$ (i.e. $c_{\rm VS}^2 = \rho^f_{\rm VS} \rho^k_{\rm VS}$,
as on the string leading trajectory $J = 2n - 2$), any PSD target satisfies
$(c^T / c_{\rm VS})^2 \le (\rho^f_T / \rho^f_{\rm VS}) (\rho^k_T / \rho^k_{\rm VS})$. -/
theorem isPSD2x2_ratio_form {ρfVS cVS ρkVS ρfT cT ρkT : ℝ}
    (hρfVS : 0 < ρfVS) (hρkVS : 0 < ρkVS) (hcVS : cVS ≠ 0)
    (hσ : cVS ^ 2 = ρfVS * ρkVS)
    (hT : IsPSD2x2 ρfT cT ρkT) :
    (cT / cVS) ^ 2 ≤ (ρfT / ρfVS) * (ρkT / ρkVS) := by
  have hgen := isPSD2x2_ratio_form_general hρfVS hρkVS hcVS hT
  have hσ1 : cVS ^ 2 / (ρfVS * ρkVS) = 1 := by
    rw [hσ, div_self (ne_of_gt (mul_pos hρfVS hρkVS))]
  rw [hσ1, inv_one, one_mul] at hgen
  exact hgen

/-- A single heavy mixed-channel exchange state $(m^2, J, \rho^f, c, \rho^k)$ with $m^2 \ge 1$,
even spin $J \ge 2$, and positive semidefinite $2 \times 2$ coupling matrix. -/
structure MixedState where
  m2 : ℝ
  J : ℕ
  rhoF : ℝ
  c : ℝ
  rhoK : ℝ
  hm2 : 1 ≤ m2
  hJ : Even J
  hJ2 : 2 ≤ J
  hpsd : IsPSD2x2 rhoF c rhoK

/-- A degenerate multiplet channel at integer level $n \ge 2$ and even spin $J \ge 2$, specified
by `mult` degenerate multiplets with couplings $C^Y_{gg}$ and $C^Y_{gX}$. -/
structure MixedChannel where
  n : ℕ
  J : ℕ
  mult : ℕ
  C_gg : Fin mult → ℝ
  C_gX : Fin mult → ℝ
  hn : 2 ≤ n
  hJ : Even J
  hJ2 : 2 ≤ J

namespace MixedChannel

def rhoF (ch : MixedChannel) : ℝ := ∑ y : Fin ch.mult, (ch.C_gg y) ^ 2
def c (ch : MixedChannel) : ℝ := ∑ y : Fin ch.mult, ch.C_gg y * ch.C_gX y
def rhoK (ch : MixedChannel) : ℝ := ∑ y : Fin ch.mult, (ch.C_gX y) ^ 2

theorem isPSD2x2 (ch : MixedChannel) : IsPSD2x2 ch.rhoF ch.c ch.rhoK :=
  isPSD2x2_of_finite_sum Finset.univ ch.C_gg ch.C_gX

/-- A single-multiplet channel (`mult = 1`, e.g. the leading trajectory) is automatically rank-1:
$c^2 = \rho^f \rho^k$. -/
theorem rank1_of_mult_one (ch : MixedChannel) (h1 : ch.mult = 1) :
    ch.c ^ 2 = ch.rhoF * ch.rhoK := by
  unfold rhoF c rhoK
  rw [isPSD2x2_of_finite_sum_eq_iff]
  intro y₁ _ y₂ _
  have hy : y₁ = y₂ := by
    ext
    omega
  rw [hy]

/-- Convert a degenerate multiplet channel into a `MixedState` at $m^2 = n$. -/
def toMixedState (ch : MixedChannel) : MixedState where
  m2 := (ch.n : ℝ)
  J := ch.J
  rhoF := ch.rhoF
  c := ch.c
  rhoK := ch.rhoK
  hm2 := by
    have : (2 : ℝ) ≤ (ch.n : ℝ) := by exact_mod_cast ch.hn
    linarith
  hJ := ch.hJ
  hJ2 := ch.hJ2
  hpsd := ch.isPSD2x2

end MixedChannel

/-- A finite positive $2 \times 2$ mixed-channel spectral representation in $D$ spacetime
dimensions. -/
structure MixedSpectrum (D : ℕ) where
  states : List MixedState

namespace MixedSpectrum

variable {D : ℕ}

/-- Spectral evaluation of a symmetric $2 \times 2$ matrix functional
$\sum_{(m^2, J) \in S} \operatorname{tr}\!\left(
  \begin{pmatrix} M_{11} & M_{12} \\ M_{12} & M_{22} \end{pmatrix}
  \begin{pmatrix} \rho^f & c \\ c & \rho^k \end{pmatrix}
\right)$. -/
def evalMatrix (S : MixedSpectrum D) (M11 M12 M22 : ℝ → ℕ → ℝ) : ℝ :=
  (S.states.map (fun st =>
    M11 st.m2 st.J * st.rhoF + 2 * M12 st.m2 st.J * st.c + M22 st.m2 st.J * st.rhoK)).sum

lemma evalMatrix_zero (S : MixedSpectrum D) :
    S.evalMatrix (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) = 0 := by
  unfold evalMatrix
  induction S.states with
  | nil => simp
  | cons st tl _ => simp [List.map_cons, List.sum_cons]

lemma evalMatrix_add (S : MixedSpectrum D) (A11 A12 A22 B11 B12 B22 : ℝ → ℕ → ℝ) :
    S.evalMatrix (fun m2 J => A11 m2 J + B11 m2 J)
                 (fun m2 J => A12 m2 J + B12 m2 J)
                 (fun m2 J => A22 m2 J + B22 m2 J) =
      S.evalMatrix A11 A12 A22 + S.evalMatrix B11 B12 B22 := by
  unfold evalMatrix
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

lemma evalMatrix_smul (S : MixedSpectrum D) (t : ℝ) (M11 M12 M22 : ℝ → ℕ → ℝ) :
    S.evalMatrix (fun m2 J => t * M11 m2 J)
                 (fun m2 J => t * M12 m2 J)
                 (fun m2 J => t * M22 m2 J) =
      t * S.evalMatrix M11 M12 M22 := by
  unfold evalMatrix
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- **Master $2 \times 2$ Mixed Matrix-Functional Dual Soundness Lemma**:
If a symmetric $2 \times 2$ matrix functional $M(m^2, J)$ satisfies $M(m^2, J) \succeq 0$
(`IsPSD2x2 (M11 m2 J) (M12 m2 J) (M22 m2 J)`) for every $m^2 \ge 1$ and every even spin $J \ge 2$,
then its trace-weighted spectral sum over ANY unitary `MixedSpectrum D` is nonnegative. -/
theorem mixed_functional_nonneg (S : MixedSpectrum D) (M11 M12 M22 : ℝ → ℕ → ℝ)
    (hM : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 2 ≤ J →
      IsPSD2x2 (M11 m2 J) (M12 m2 J) (M22 m2 J)) :
    0 ≤ S.evalMatrix M11 M12 M22 := by
  unfold evalMatrix
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg
      (isPSD2x2_trace_mul_nonneg (hM st.m2 st.hm2 st.J st.hJ st.hJ2) st.hpsd) ih

lemma evalMatrix_finset_sum {ι : Type*} (S : MixedSpectrum D) (s : Finset ι)
    (F11 F12 F22 : ι → ℝ → ℕ → ℝ) :
    S.evalMatrix (fun m2 J => ∑ i ∈ s, F11 i m2 J)
                 (fun m2 J => ∑ i ∈ s, F12 i m2 J)
                 (fun m2 J => ∑ i ∈ s, F22 i m2 J) =
      ∑ i ∈ s, S.evalMatrix (F11 i) (F12 i) (F22 i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evalMatrix_zero]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [evalMatrix_add, ih]

/-- **Reusable $2 \times 2$ Mixed SDP Dual Certificate Soundness Theorem**:
Given any target mixed-spectrum observable $L(S)$ and finite collection of linear constraints
$N_i(S) = b_i$, if dual multipliers $y_i$ render the combined $2 \times 2$ matrix functional
$L + \sum_i y_i N_i$ positive semidefinite for all $m^2 \ge 1$ and even $J \ge 2$, then
$-\sum_i y_i b_i \le L(S)$ for EVERY unitary `MixedSpectrum D`. -/
theorem mixed_bound_of_psd_cert {ι : Type*} (S : MixedSpectrum D) (s : Finset ι)
    (L11 L12 L22 : ℝ → ℕ → ℝ)
    (N11 N12 N22 : ι → ℝ → ℕ → ℝ)
    (y b : ι → ℝ)
    (hcons : ∀ i ∈ s, S.evalMatrix (N11 i) (N12 i) (N22 i) = b i)
    (hpsd : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 2 ≤ J →
      IsPSD2x2
        (L11 m2 J + ∑ i ∈ s, y i * N11 i m2 J)
        (L12 m2 J + ∑ i ∈ s, y i * N12 i m2 J)
        (L22 m2 J + ∑ i ∈ s, y i * N22 i m2 J)) :
    -(∑ i ∈ s, y i * b i) ≤ S.evalMatrix L11 L12 L22 := by
  have hnn := S.mixed_functional_nonneg _ _ _ hpsd
  rw [evalMatrix_add, evalMatrix_finset_sum] at hnn
  have hsum : ∑ i ∈ s, S.evalMatrix (fun m2 J => y i * N11 i m2 J)
        (fun m2 J => y i * N12 i m2 J) (fun m2 J => y i * N22 i m2 J) =
      ∑ i ∈ s, y i * b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [evalMatrix_smul, hcons i hi]
  rw [hsum] at hnn
  linarith

end MixedSpectrum

/-! ### Part II: Exact $D = 8$ Gegenbauer Equivalence for $4D$ Spinning $gg \to gX_1$ Partial Waves -/

/-- Jacobi polynomials $P_k^{(2, 2)}(x)$ defined by the exact three-term recurrence
$(k+2)(k+6) P_{k+2}^{(2,2)}(x) = (k+4)(2k+7) x P_{k+1}^{(2,2)}(x) - (k+3)(k+4) P_k^{(2,2)}(x)$
with $P_0^{(2,2)}(x) = 1$, $P_1^{(2,2)}(x) = 3x$. -/
noncomputable def jacobiP22 : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 3 * x
  | k + 2, x =>
      (((k : ℝ) + 4) * (2 * (k : ℝ) + 7) * x * jacobiP22 (k + 1) x
        - ((k : ℝ) + 3) * ((k : ℝ) + 4) * jacobiP22 k x) /
        (((k : ℝ) + 2) * ((k : ℝ) + 6))

lemma jacobiP22_zero (x : ℝ) : jacobiP22 0 x = 1 := rfl

lemma jacobiP22_one (x : ℝ) : jacobiP22 1 x = 3 * x := rfl

lemma jacobiP22_two (x : ℝ) : jacobiP22 2 x = 7 * x ^ 2 - 1 := by
  rw [jacobiP22, jacobiP22_one, jacobiP22_zero]
  push_cast
  ring

lemma jacobiP22_three (x : ℝ) : jacobiP22 3 x = 15 * x ^ 3 - 5 * x := by
  rw [jacobiP22, jacobiP22_two, jacobiP22_one]
  push_cast
  ring

lemma jacobiP22_four (x : ℝ) :
    jacobiP22 4 x = (495 * x ^ 4 - 270 * x ^ 2 + 15) / 16 := by
  rw [jacobiP22, jacobiP22_three, jacobiP22_two]
  push_cast
  ring

/-- Normalization value $P_k^{(2,2)}(1) = \binom{k+2}{2} = \frac{(k+1)(k+2)}{2}$ for all $k$. -/
theorem jacobiP22_eval_one (k : ℕ) :
    jacobiP22 k 1 = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [jacobiP22]
    | 1 =>
      rw [jacobiP22_one]
      norm_num
    | m + 2 =>
      rw [jacobiP22, ih (m + 1) (by omega), ih m (by omega)]
      push_cast
      have hden1 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hden2 : (m : ℝ) + 6 ≠ 0 := by positivity
      field_simp [hden1, hden2]
      ring

lemma jacobiP22_eval_one_pos (k : ℕ) : 0 < jacobiP22 k 1 := by
  rw [jacobiP22_eval_one]
  positivity

/-- Exact $D = 8$ Gegenbauer three-term recurrence:
$P_{k+2}^{(8)}(x) = \frac{(2k+7) x P_{k+1}^{(8)}(x) - (k+1) P_k^{(8)}(x)}{k+6}$. -/
theorem gegenbauerP8_recurrence (k : ℕ) (x : ℝ) :
    gegenbauerP 8 (k + 2) x =
      ((2 * (k : ℝ) + 7) * x * gegenbauerP 8 (k + 1) x -
        ((k : ℝ) + 1) * gegenbauerP 8 k x) / ((k : ℝ) + 6) := by
  rw [gegenbauerP]
  have h1 : (2 * ((k : ℝ) + 1) + (8 : ℕ) - 3) = 2 * (k : ℝ) + 7 := by norm_num; ring
  have h2 : (((k : ℝ) + 1) + (8 : ℕ) - 3) = (k : ℝ) + 6 := by norm_num; ring
  rw [h1, h2]

/-- The normalized Jacobi polynomials $P_k^{(2,2)}(x) / P_k^{(2,2)}(1)$ satisfy the exact same
three-term recurrence as `gegenbauerP 8`. -/
theorem norm_jacobiP22_recurrence (k : ℕ) (x : ℝ) :
    jacobiP22 (k + 2) x / jacobiP22 (k + 2) 1 =
      ((2 * (k : ℝ) + 7) * x * (jacobiP22 (k + 1) x / jacobiP22 (k + 1) 1) -
        ((k : ℝ) + 1) * (jacobiP22 k x / jacobiP22 k 1)) / ((k : ℝ) + 6) := by
  rw [jacobiP22, jacobiP22_eval_one (k + 2), jacobiP22_eval_one (k + 1), jacobiP22_eval_one k]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
  have h6 : (k : ℝ) + 6 ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4, h6]
  ring

/-- **Exact $D = 8$ Gegenbauer / Jacobi $P_k^{(2,2)}$ Equivalence (`mixed_system.md` §2)**:
For EVERY $k \in \mathbb{N}$ and EVERY $x \in \mathbb{R}$,
$P_k^{(8)}(x) = P_k^{(2,2)}(x) / P_k^{(2,2)}(1)$. -/
theorem gegenbauerP8_eq_norm_jacobiP22 (k : ℕ) (x : ℝ) :
    gegenbauerP 8 k x = jacobiP22 k x / jacobiP22 k 1 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [gegenbauerP, jacobiP22]
    | 1 =>
      rw [gegenbauerP_one, jacobiP22_one, jacobiP22_one]
      ring
    | m + 2 =>
      rw [gegenbauerP8_recurrence, norm_jacobiP22_recurrence,
        ih (m + 1) (by omega), ih m (by omega)]

/-! #### Explicit $D = 8$ Gegenbauer closed forms for $k = 0, 1, 2, 3, 4$ -/

theorem gegenbauerP8_zero (x : ℝ) : gegenbauerP 8 0 x = 1 := rfl

theorem gegenbauerP8_one (x : ℝ) : gegenbauerP 8 1 x = x := rfl

theorem gegenbauerP8_two (x : ℝ) : gegenbauerP 8 2 x = (7 * x ^ 2 - 1) / 6 := by
  rw [gegenbauerP_two]
  norm_num

theorem gegenbauerP8_three (x : ℝ) : gegenbauerP 8 3 x = (3 * x ^ 3 - x) / 2 := by
  rw [gegenbauerP_three (by decide)]
  norm_num
  ring

theorem gegenbauerP8_four (x : ℝ) :
    gegenbauerP 8 4 x = (33 * x ^ 4 - 18 * x ^ 2 + 1) / 16 := by
  rw [gegenbauerP_four (by decide)]
  norm_num
  ring

/-! #### Exact Low-Level String $gg \to gX_1$ Partial Waves ($q_2, q_3, q_4$) -/

/-- Kinematic $t$-variable for $gg \to gX_1$ on $s + t + u = 1$ at $s = n$:
$t = -\frac{n-1}{2}(1 - x)$. -/
def tKin5pt (n : ℕ) (x : ℝ) : ℝ := -(((n : ℝ) - 1) / 2) * (1 - x)

/-- Kinematic $u$-variable for $gg \to gX_1$ on $s + t + u = 1$ at $s = n$:
$u = -\frac{n-1}{2}(1 + x)$. -/
def uKin5pt (n : ℕ) (x : ℝ) : ℝ := -(((n : ℝ) - 1) / 2) * (1 + x)

lemma tKin5pt_add_uKin5pt (n : ℕ) (x : ℝ) :
    tKin5pt n x + uKin5pt n x = 1 - (n : ℝ) := by
  unfold tKin5pt uKin5pt; ring

lemma tKin5pt_mul_uKin5pt (n : ℕ) (x : ℝ) :
    tKin5pt n x * uKin5pt n x = (((n : ℝ) - 1) ^ 2 / 4) * (1 - x ^ 2) := by
  unfold tKin5pt uKin5pt; ring

/-- The string $gg \to gX_1$ residue polynomial $q_n^{\rm VS}(t) = -\left[\frac{(t+1)_{n-2}}{(n-1)!}\right]^2$
where $-\operatorname{Res}_{s=n} \hat{h}_{\rm VS} = (tu)^2 q_n^{\rm VS}(t)$ (`mixed_system.md` §2). -/
def qVS (n : ℕ) (t : ℝ) : ℝ :=
  -(((∏ j ∈ Finset.range (n - 2), (t + 1 + (j : ℝ))) / (Nat.factorial (n - 1) : ℝ)) ^ 2)

theorem qVS_two (t : ℝ) : qVS 2 t = -1 := by
  unfold qVS
  simp

theorem qVS_three (t : ℝ) : qVS 3 t = -(1 / 4 : ℝ) * (t + 1) ^ 2 := by
  unfold qVS
  simp
  ring

theorem qVS_four (t : ℝ) : qVS 4 t = -(1 / 36 : ℝ) * (t + 1) ^ 2 * (t + 2) ^ 2 := by
  unfold qVS
  simp [Finset.prod_range_succ, Nat.factorial]
  ring

/-- Exact $D = 8$ Gegenbauer expansion of $q_2^{\rm VS}$:
$q_2^{\rm VS}(t(x)) = -1 \cdot P_0^{(8)}(x)$ (single strictly negative coefficient, $J = 2$). -/
theorem qVS_two_gegenbauer8 (x : ℝ) :
    qVS 2 (tKin5pt 2 x) = (-1 : ℝ) * gegenbauerP 8 0 x := by
  rw [qVS_two, gegenbauerP8_zero]
  ring

/-- Exact $D = 8$ Gegenbauer expansion of $q_3^{\rm VS}$:
$q_3^{\rm VS}(t(x)) = -\frac{1}{28} P_0^{(8)}(x) - \frac{3}{14} P_2^{(8)}(x)$
(strictly negative single-sign coefficients, even spins $J = 2, 4$ only). -/
theorem qVS_three_gegenbauer8 (x : ℝ) :
    qVS 3 (tKin5pt 3 x) =
      (-(1 / 28 : ℝ)) * gegenbauerP 8 0 x + (-(3 / 14 : ℝ)) * gegenbauerP 8 2 x := by
  rw [qVS_three, tKin5pt, gegenbauerP8_zero, gegenbauerP8_two]
  push_cast
  ring

/-- Exact $D = 8$ Gegenbauer expansion of $q_4^{\rm VS}$:
$q_4^{\rm VS}(t(x)) = -\frac{1}{252} P_0^{(8)}(x) - \frac{3}{77} P_2^{(8)}(x) - \frac{3}{44} P_4^{(8)}(x)$
(strictly negative single-sign coefficients, even spins $J = 2, 4, 6$ only). -/
theorem qVS_four_gegenbauer8 (x : ℝ) :
    qVS 4 (tKin5pt 4 x) =
      (-(1 / 252 : ℝ)) * gegenbauerP 8 0 x +
      (-(3 / 77 : ℝ)) * gegenbauerP 8 2 x +
      (-(3 / 44 : ℝ)) * gegenbauerP 8 4 x := by
  rw [qVS_four, tKin5pt, gegenbauerP8_zero, gegenbauerP8_two, gegenbauerP8_four]
  push_cast
  ring

/-- **Single-Sign Positivity of Low-Level String $gg \to gX_1$ Partial Waves ($n = 2, 3, 4$)**:
All nonzero $D = 8$ Gegenbauer coefficients of $q_2^{\rm VS}, q_3^{\rm VS}, q_4^{\rm VS}$ are
strictly negative and supported purely on even spins $J \in \{2, \dots, 2n - 2\}$. -/
theorem qVS_low_levels_single_sign :
    (∀ x : ℝ, qVS 2 (tKin5pt 2 x) = (-1 : ℝ) * gegenbauerP 8 0 x) ∧
    (∀ x : ℝ, qVS 3 (tKin5pt 3 x) =
      (-(1 / 28 : ℝ)) * gegenbauerP 8 0 x + (-(3 / 14 : ℝ)) * gegenbauerP 8 2 x) ∧
    (∀ x : ℝ, qVS 4 (tKin5pt 4 x) =
      (-(1 / 252 : ℝ)) * gegenbauerP 8 0 x +
      (-(3 / 77 : ℝ)) * gegenbauerP 8 2 x +
      (-(3 / 44 : ℝ)) * gegenbauerP 8 4 x) ∧
    ((-1 : ℝ) < 0 ∧ (-(1 / 28 : ℝ)) < 0 ∧ (-(3 / 14 : ℝ)) < 0 ∧
      (-(1 / 252 : ℝ)) < 0 ∧ (-(3 / 77 : ℝ)) < 0 ∧ (-(3 / 44 : ℝ)) < 0) :=
  ⟨qVS_two_gegenbauer8, qVS_three_gegenbauer8, qVS_four_gegenbauer8, by norm_num⟩

/-- The deformation residue polynomial $q_n^{\delta h}(t, u)$ for $\delta\hat{h} = (stu)^2
\prod_{x=s,t,u} \Gamma(2-x)/\Gamma(3+x)$ (`mixed_system.md` §4–5, `verify_mixed.py` line 135). -/
def qDH (n : ℕ) (t u : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n * (n : ℝ) ^ 2 /
    ((Nat.factorial (n - 2) : ℝ) * (Nat.factorial (n + 2) : ℝ))) *
    (∏ j ∈ Finset.range (n - 2), (t + 3 + (j : ℝ)) * (u + 3 + (j : ℝ)))

/-- Exact $D = 8$ Gegenbauer expansion of $q_2^{\delta h}$:
$q_2^{\delta h} = \frac{1}{6} P_0^{(8)}(x)$ (ratio $-\frac{1}{6} = -\frac{2 \cdot 1}{3 \cdot 4}$
to $q_2^{\rm VS}$). -/
theorem qDH_two_gegenbauer8 (x : ℝ) :
    qDH 2 (tKin5pt 2 x) (uKin5pt 2 x) = (1 / 6 : ℝ) * gegenbauerP 8 0 x := by
  unfold qDH
  rw [gegenbauerP8_zero]
  simp [Nat.factorial]
  norm_num

/-- Exact $D = 8$ Gegenbauer expansion of $q_3^{\delta h}$:
$q_3^{\delta h} = -\frac{81}{280} P_0^{(8)}(x) + \frac{9}{140} P_2^{(8)}(x)$
(leading-trajectory ratio $\frac{9/140}{-3/14} = -\frac{3}{10} = -\frac{3 \cdot 2}{4 \cdot 5}$). -/
theorem qDH_three_gegenbauer8 (x : ℝ) :
    qDH 3 (tKin5pt 3 x) (uKin5pt 3 x) =
      (-(81 / 280 : ℝ)) * gegenbauerP 8 0 x + (9 / 140 : ℝ) * gegenbauerP 8 2 x := by
  unfold qDH
  rw [tKin5pt, uKin5pt, gegenbauerP8_zero, gegenbauerP8_two]
  simp [Nat.factorial]
  ring

/-! ### Part III: Exact Leading-Trajectory Rigidity & Restoration Theorems (`mixed_system.md` §4–5) -/

/-! #### Exact All-$n$ Factorial Derivations of the Leading-Trajectory Ratios -/

/-- Leading-trajectory ratio of $V_{1,2}$ to $f_{\rm VS}$ for all $n \ge 2$ (dimension-independent):
$\frac{(n!)^2}{(n-1)!(n+1)!} = \frac{n}{n+1}$. -/
theorem leadRatio_sat1_factorial {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.factorial n : ℝ) ^ 2) /
      ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (n + 1) : ℝ)) =
      (n : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (m + 1) - 1 = m := by omega
  rw [h1, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hm, hm1, hm2]

/-- Leading-trajectory ratio of $W = (1+s)(1+t)(1+u) V_{2,4}$ to $f_{\rm VS}$ for all $n \ge 2$:
$-\frac{(n+1)(n!)^2}{(n-2)!(n+3)!} = -\frac{n(n-1)}{(n+2)(n+3)}$. -/
theorem leadRatio_k3_factorial {n : ℕ} (hn : 2 ≤ n) :
    -(((n : ℝ) + 1) * (Nat.factorial n : ℝ) ^ 2) /
      ((Nat.factorial (n - 2) : ℝ) * (Nat.factorial (n + 3) : ℝ)) =
      -((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : (m + 2) - 2 = m := by omega
  rw [hsub]
  have hfac1 : Nat.factorial (m + 2) = (m + 2) * (m + 1) * Nat.factorial m := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring
  have hfac2 : Nat.factorial (m + 2 + 3) =
      (m + 5) * (m + 4) * (m + 3) * Nat.factorial (m + 2) := by
    have : m + 2 + 3 = m + 5 := by omega
    rw [this, Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2)]
    ring
  rw [hfac2, hfac1]
  push_cast
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (m : ℝ) + 4 ≠ 0 := by positivity
  have h5 : (m : ℝ) + 5 ≠ 0 := by positivity
  have h4' : (m : ℝ) + 2 + 2 ≠ 0 := by positivity
  have h5' : (m : ℝ) + 2 + 3 ≠ 0 := by positivity
  field_simp [hm, h1, h2, h3, h4, h5, h4', h5']
  ring

/-- Leading-trajectory ratio of $\delta\hat{h}$ to $\hat{h}_{\rm VS}$ for all $n \ge 2$:
$-\frac{n^2 ((n-1)!)^2}{(n-2)!(n+2)!} = -\frac{n(n-1)}{(n+1)(n+2)}$. -/
theorem leadRatio_dh_factorial {n : ℕ} (hn : 2 ≤ n) :
    -((n : ℝ) ^ 2 * (Nat.factorial (n - 1) : ℝ) ^ 2) /
      ((Nat.factorial (n - 2) : ℝ) * (Nat.factorial (n + 2) : ℝ)) =
      -((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub1 : (m + 2) - 1 = m + 1 := by omega
  have hsub2 : (m + 2) - 2 = m := by omega
  rw [hsub1, hsub2]
  have hfac1 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
  have hfac2 : Nat.factorial (m + 2 + 2) =
      (m + 4) * (m + 3) * (m + 2) * Nat.factorial (m + 1) := by
    have : m + 2 + 2 = m + 4 := by omega
    rw [this, Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]
    ring
  rw [hfac2, hfac1]
  push_cast
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (m : ℝ) + 4 ≠ 0 := by positivity
  have h3' : (m : ℝ) + 2 + 1 ≠ 0 := by positivity
  have h4' : (m : ℝ) + 2 + 2 ≠ 0 := by positivity
  field_simp [hm, h1, h2, h3, h4, h3', h4']
  ring

/-! #### Leading-Trajectory Ratios & Rigidity/Restoration Theorems -/

/-- Leading-trajectory ratio $\rho^T_{\rm lead} / \rho^{\rm VS}_{\rm lead}$ for $f_{\rm sat1} = f_{\rm VS} - \epsilon V_{1,2}$. -/
def sat1LeadRatio (ε : ℝ) (n : ℕ) : ℝ :=
  1 - ε * ((n : ℝ) / ((n : ℝ) + 1))

/-- Leading-trajectory ratio $\rho^T_{\rm lead} / \rho^{\rm VS}_{\rm lead}$ for the $K = 3$ survivor $f_{\rm VS} + c W$. -/
def k3LeadRatio (c : ℝ) (n : ℕ) : ℝ :=
  1 - c * (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)))

/-- Leading-trajectory ratio $c^T_{\rm lead} / c^{\rm VS}_{\rm lead}$ for $\hat{h}_{\rm VS} + \alpha\,\delta\hat{h}$. -/
def dhLeadRatio (α : ℝ) (n : ℕ) : ℝ :=
  1 - α * (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))

lemma sat1_eps1_leadRatio (n : ℕ) : sat1LeadRatio 1 n = 1 / ((n : ℝ) + 1) := by
  unfold sat1LeadRatio
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h]
  ring

lemma k3_c1_leadRatio (n : ℕ) :
    k3LeadRatio 1 n = 6 * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  unfold k3LeadRatio
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h2, h3]
  ring

/-- **Leading-Trajectory Failure for $f_{\rm sat1}$ with String $(\hat{h}_{\rm VS}, k_{\rm VS})$**:
For EVERY $\epsilon > 0$ and EVERY level $n \ge 2$, keeping string $(\hat{h}_{\rm VS}, k_{\rm VS})$
violates the leading-trajectory $2 \times 2$ bound: $1 > 1 - \epsilon \frac{n}{n+1}$. -/
theorem leading_traj_fails_with_string_hk_sat1 {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    sat1LeadRatio ε n < 1 := by
  unfold sat1LeadRatio
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hfrac : 0 < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hden
  nlinarith

/-- Direct `IsPSD2x2` violation corollary for `leading_traj_fails_with_string_hk_sat1`. -/
theorem leading_traj_not_psd_with_string_hk_sat1 {ε ρfVS cVS ρkVS : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n)
    (hρfVS : 0 < ρfVS) (hρkVS : 0 < ρkVS) (hσ : cVS ^ 2 = ρfVS * ρkVS) :
    ¬ IsPSD2x2 (sat1LeadRatio ε n * ρfVS) cVS ρkVS := by
  intro hpsd
  have hlt := leading_traj_fails_with_string_hk_sat1 hε hn
  have hprod_pos : 0 < ρfVS * ρkVS := mul_pos hρfVS hρkVS
  have hdet := hpsd.2.2
  rw [hσ] at hdet
  nlinarith

/-- **Leading-Trajectory Failure for $f_{\rm VS} + c W$ with String $(\hat{h}_{\rm VS}, k_{\rm VS})$**:
For EVERY $c > 0$ and EVERY level $n \ge 2$, keeping string $(\hat{h}_{\rm VS}, k_{\rm VS})$
violates the leading-trajectory $2 \times 2$ bound: $1 > 1 - c \frac{n(n-1)}{(n+2)(n+3)}$. -/
theorem leading_traj_fails_with_string_hk_k3 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    k3LeadRatio c n < 1 := by
  unfold k3LeadRatio
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hden : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 3) := by nlinarith
  have hfrac : 0 < ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
    div_pos hnum hden
  nlinarith

/-- Direct `IsPSD2x2` violation corollary for `leading_traj_fails_with_string_hk_k3`. -/
theorem leading_traj_not_psd_with_string_hk_k3 {c ρfVS cVS ρkVS : ℝ}
    (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    (hρfVS : 0 < ρfVS) (hρkVS : 0 < ρkVS) (hσ : cVS ^ 2 = ρfVS * ρkVS) :
    ¬ IsPSD2x2 (k3LeadRatio c n * ρfVS) cVS ρkVS := by
  intro hpsd
  have hlt := leading_traj_fails_with_string_hk_k3 hc hn
  have hprod_pos : 0 < ρfVS * ρkVS := mul_pos hρfVS hρkVS
  have hdet := hpsd.2.2
  rw [hσ] at hdet
  nlinarith

/-- **Exact All-$n$ Leading-Trajectory Restoration for the $K = 3$ Survivor (`mixed_system.md` §5(c))**:
For EVERY $0 < c \le 1$ and EVERY integer $n \ge 2$, the deformed mixed amplitude
$\hat{h}_{\rm VS} + c\,\delta\hat{h}$ with $k = k_{\rm VS}$ satisfies the exact leading-trajectory
$2 \times 2$ inequality:
$$\left(1 - c\,\frac{n(n-1)}{(n+1)(n+2)}\right)^2 \le 1 - c\,\frac{n(n-1)}{(n+2)(n+3)}.$$ -/
theorem k3_survivor_leading_traj_restored_all_n {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 - c * (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) ^ 2 ≤
      1 - c * (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  set r' : ℝ := ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  set r : ℝ := ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hden'_pos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
  have hden_pos : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 3) := by nlinarith
  have hr'_pos : 0 < r' := div_pos hnum_pos hden'_pos
  have hr'_le_one : r' ≤ 1 := by
    rw [div_le_one hden'_pos]
    nlinarith
  have hr_le_r' : r ≤ r' := by
    apply div_le_div_of_nonneg_left (le_of_lt hnum_pos) hden'_pos
    nlinarith
  have h1_sub : 0 ≤ 1 - c * r' := by nlinarith
  have hdiff : (1 - c * r) - (1 - c * r') ^ 2 = c * ((r' - r) + r' * (1 - c * r')) := by
    ring
  have hnn : 0 ≤ c * ((r' - r) + r' * (1 - c * r')) := by
    exact mul_nonneg (le_of_lt hc0)
      (add_nonneg (sub_nonneg.mpr hr_le_r') (mul_nonneg (le_of_lt hr'_pos) h1_sub))
  linarith

/-- Direct `IsPSD2x2` restoration corollary for `k3_survivor_leading_traj_restored_all_n`. -/
theorem k3_survivor_leading_traj_psd_all_n {c ρfVS cVS ρkVS : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    (hρfVS : 0 < ρfVS) (hρkVS : 0 < ρkVS) (hσ : cVS ^ 2 = ρfVS * ρkVS) :
    IsPSD2x2 (k3LeadRatio c n * ρfVS) (dhLeadRatio c n * cVS) ρkVS := by
  have hrest := k3_survivor_leading_traj_restored_all_n hc0 hc1 hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk3_nonneg : 0 ≤ k3LeadRatio c n := by
    unfold k3LeadRatio
    have hden : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 3) := by nlinarith
    have hfrac_le : ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤ 1 := by
      rw [div_le_one hden]; nlinarith
    have hfrac_nn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
      div_nonneg (by nlinarith) (le_of_lt hden)
    nlinarith
  refine ⟨mul_nonneg hk3_nonneg (le_of_lt hρfVS), le_of_lt hρkVS, ?_⟩
  have hsq : (dhLeadRatio c n * cVS) ^ 2 = (dhLeadRatio c n) ^ 2 * (ρfVS * ρkVS) := by
    rw [mul_pow, hσ]
  rw [hsq]
  have hprod_nn : 0 ≤ ρfVS * ρkVS := mul_nonneg (le_of_lt hρfVS) (le_of_lt hρkVS)
  have hmul : (dhLeadRatio c n) ^ 2 * (ρfVS * ρkVS) ≤ k3LeadRatio c n * (ρfVS * ρkVS) :=
    mul_le_mul_of_nonneg_right hrest hprod_nn
  linarith

/-- **Sharpness of the Restoration Coefficient (`mixed_system.md` §5(c))**:
For EVERY $c > 0$, using half the deformation $\hat{h}_{\rm VS} + \frac{c}{2}\delta\hat{h}$ with
$k = k_{\rm VS}$ FAILS the leading-trajectory bound for all sufficiently large $n$. -/
theorem k3_survivor_half_dh_fails_large_n {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k3LeadRatio c n < (dhLeadRatio (c / 2) n) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / c)
  refine ⟨max 6 M, fun n hn => ?_⟩
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left 6 M) hn)
  have hnM : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right 6 M) hn)
  have hcn : 16 < c * (n : ℝ) := by
    have h1 : 16 / c < (n : ℝ) := lt_of_lt_of_le hM hnM
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  unfold k3LeadRatio dhLeadRatio
  set r' : ℝ := ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  set r : ℝ := ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hden1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hden2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hden3 : (0 : ℝ) < (n : ℝ) + 3 := by linarith
  have hnum : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hr'_pos : 0 < r' := div_pos hnum (mul_pos hden1 hden2)
  have hr'_ge_half : (1 / 2 : ℝ) ≤ r' := by
    rw [show r' = ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) from rfl]
    rw [le_div_iff₀ (mul_pos hden1 hden2)]
    nlinarith
  have hdiff_r : r' - r = 2 * r' / ((n : ℝ) + 3) := by
    have h1 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hden1
    have h2 : (n : ℝ) + 2 ≠ 0 := ne_of_gt hden2
    have h3 : (n : ℝ) + 3 ≠ 0 := ne_of_gt hden3
    simp only [r', r]
    field_simp [h1, h2, h3]
    ring
  have hkey : 2 / ((n : ℝ) + 3) < (c / 4) * r' := by
    have h1 : 2 / ((n : ℝ) + 3) < c / 8 := by
      rw [div_lt_div_iff₀ hden3 (by norm_num : (0 : ℝ) < 8)]
      linarith
    have h2 : c / 8 ≤ (c / 4) * r' := by nlinarith
    linarith
  have hpos : 0 < (c / 4) * r' ^ 2 - (r' - r) := by
    rw [hdiff_r]
    have : (c / 4) * r' ^ 2 - 2 * r' / ((n : ℝ) + 3) =
        r' * ((c / 4) * r' - 2 / ((n : ℝ) + 3)) := by ring
    rw [this]
    exact mul_pos hr'_pos (sub_pos.mpr hkey)
  have hident : (1 - (c / 2) * r') ^ 2 - (1 - c * r) = c * ((c / 4) * r' ^ 2 - (r' - r)) := by
    ring
  have := mul_pos hc hpos
  linarith

/-! #### Exact Finite Obstruction for $f_{\rm sat1}$ at $\epsilon = 1$ with Any Single Multiple $\alpha\,\delta\hat{h}$ -/

/-- At level $n = 2$, the leading-trajectory inequality for $f_{\rm sat1}$ ($\epsilon = 1$) with
$\hat{h}_{\rm VS} + \alpha\,\delta\hat{h}$ forces $\alpha > \frac{5}{2}$ (since
$(1 - \alpha/6)^2 \le 1/3$ requires $\alpha \ge 6 - 2\sqrt{3} \approx 2.536$). -/
theorem sat1_eps1_single_dh_n2_lower {α : ℝ}
    (h2 : (dhLeadRatio α 2) ^ 2 ≤ sat1LeadRatio 1 2) :
    (5 / 2 : ℝ) < α := by
  unfold dhLeadRatio sat1LeadRatio at h2
  norm_num at h2
  by_contra hle
  push Not at hle
  have h1 : (7 / 12 : ℝ) ≤ 1 - α * (1 / 6) := by linarith
  nlinarith

/-- At level $n = 20$, the leading-trajectory inequality for $f_{\rm sat1}$ ($\epsilon = 1$) with
$\hat{h}_{\rm VS} + \alpha\,\delta\hat{h}$ forces $\alpha < \frac{5}{2}$ (in fact $\alpha < 2$). -/
theorem sat1_eps1_single_dh_n20_upper {α : ℝ}
    (h20 : (dhLeadRatio α 20) ^ 2 ≤ sat1LeadRatio 1 20) :
    α < (5 / 2 : ℝ) := by
  unfold dhLeadRatio sat1LeadRatio at h20
  norm_num at h20
  by_contra hge
  push Not at hge
  have h1 : 1 - α * (190 / 231) ≤ -(244 / 231 : ℝ) := by linarith
  nlinarith

/-- **Exact Two-Point Contradiction ($n = 2$ vs. $n = 20$)**:
No $\alpha \in \mathbb{R}$ can simultaneously satisfy the $n = 2$ and $n = 20$ leading-trajectory
bounds for $f_{\rm sat1}$ at $\epsilon = 1$ with $\hat{h}_{\rm VS} + \alpha\,\delta\hat{h}$ and
$k = k_{\rm VS}$. -/
theorem sat1_eps1_single_dh_nogo_2_20 (α : ℝ) :
    ¬ ((dhLeadRatio α 2) ^ 2 ≤ sat1LeadRatio 1 2 ∧
       (dhLeadRatio α 20) ^ 2 ≤ sat1LeadRatio 1 20) := by
  intro ⟨h2, h20⟩
  have hlo := sat1_eps1_single_dh_n2_lower h2
  have hhi := sat1_eps1_single_dh_n20_upper h20
  linarith

/-- **Exact Single-$\delta\hat{h}$ Obstruction for $f_{\rm sat1}$ at $\epsilon = 1$ (`mixed_system.md` §5(c))**:
NO single constant multiple $\hat{h}_{\rm VS} + \alpha\,\delta\hat{h}$ with $k = k_{\rm VS}$ can
satisfy the leading-trajectory $2 \times 2$ bound for $f_{\rm sat1}$ at $\epsilon = 1$ for ALL
$n \ge 2$. -/
theorem sat1_eps1_single_dh_nogo :
    ¬ ∃ α : ℝ, ∀ n : ℕ, 2 ≤ n →
      (1 - α * (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) ^ 2 ≤
        1 - (n : ℝ) / ((n : ℝ) + 1) := by
  rintro ⟨α, hα⟩
  have h2 : (dhLeadRatio α 2) ^ 2 ≤ sat1LeadRatio 1 2 := by
    have := hα 2 (by omega)
    simpa [dhLeadRatio, sat1LeadRatio] using this
  have h20 : (dhLeadRatio α 20) ^ 2 ≤ sat1LeadRatio 1 20 := by
    have := hα 20 (by omega)
    simpa [dhLeadRatio, sat1LeadRatio] using this
  exact sat1_eps1_single_dh_nogo_2_20 α ⟨h2, h20⟩

/-- Direct `IsPSD2x2` obstruction corollary for `sat1_eps1_single_dh_nogo`. -/
theorem sat1_eps1_single_dh_not_psd_all_n
    (ρfVS cVS ρkVS : ℕ → ℝ)
    (hρfVS : ∀ n, 2 ≤ n → 0 < ρfVS n)
    (hρkVS : ∀ n, 2 ≤ n → 0 < ρkVS n)
    (hcVS : ∀ n, 2 ≤ n → cVS n ≠ 0)
    (hσ : ∀ n, 2 ≤ n → (cVS n) ^ 2 = ρfVS n * ρkVS n) :
    ¬ ∃ α : ℝ, ∀ n : ℕ, 2 ≤ n →
      IsPSD2x2 (sat1LeadRatio 1 n * ρfVS n) (dhLeadRatio α n * cVS n) (ρkVS n) := by
  rintro ⟨α, hα⟩
  apply sat1_eps1_single_dh_nogo
  refine ⟨α, fun n hn => ?_⟩
  have hpsd := hα n hn
  have hrat := isPSD2x2_ratio_form (hρfVS n hn) (hρkVS n hn) (hcVS n hn) (hσ n hn) hpsd
  have h1 : dhLeadRatio α n * cVS n / cVS n = dhLeadRatio α n :=
    mul_div_cancel_right₀ _ (hcVS n hn)
  have h2 : sat1LeadRatio 1 n * ρfVS n / ρfVS n = sat1LeadRatio 1 n :=
    mul_div_cancel_right₀ _ (ne_of_gt (hρfVS n hn))
  have h3 : ρkVS n / ρkVS n = 1 := div_self (ne_of_gt (hρkVS n hn))
  rw [h1, h2, h3, mul_one] at hrat
  simpa [dhLeadRatio, sat1LeadRatio] using hrat

/-! #### Exact All-$n$, All-$\epsilon \in (0, 1]$ Restoration for $f_{\rm sat1}$ via Two-Term Deformation $3 H_2 + 2 H_3$ -/

/-- Leading-trajectory ratio $c^T_{\rm lead} / c^{\rm VS}_{\rm lead}$ for the two-term
deformation $\hat{h}_{\rm VS} + \epsilon (3 H_2 + 2 H_3)$ (where $H_2 = \delta\hat{h}$ has
leading ratio $-\frac{n(n-1)}{(n+1)(n+2)}$ and $H_3$ has leading ratio
$+\frac{n(n-1)(n-2)}{(n+1)(n+2)(n+3)}$). -/
def dhTwoTermLeadRatio (ε : ℝ) (n : ℕ) : ℝ :=
  1 + ε * (3 * (-(((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) +
           2 * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) /
                (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))))

/-- At $\epsilon = 1$, the two-term deformation $\hat{h}_{\rm VS} + 3 H_2 + 2 H_3$ simplifies
identically to $-\frac{6(n^2 - 4n - 1)}{(n+1)(n+2)(n+3)}$. -/
theorem dhTwoTermLeadRatio_one (n : ℕ) :
    dhTwoTermLeadRatio 1 n =
      -(6 * ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 1)) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  unfold dhTwoTermLeadRatio
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  ring

/-- **Exact All-$n$ Strict Leading-Trajectory Restoration for $f_{\rm sat1}$ at $\epsilon = 1$**:
While NO single multiple $\alpha H_2$ works (`sat1_eps1_single_dh_nogo`), the two-term
deformation $\hat{h}_{\rm VS} + 3 H_2 + 2 H_3$ satisfies the strict leading-trajectory bound
$\left(-\frac{6(n^2 - 4n - 1)}{(n+1)(n+2)(n+3)}\right)^2 < \frac{1}{n+1}$ for EVERY $n \ge 2$! -/
theorem sat1_eps1_two_term_h_restored_all_n {n : ℕ} (hn : 2 ≤ n) :
    (dhTwoTermLeadRatio 1 n) ^ 2 < sat1LeadRatio 1 n := by
  rw [dhTwoTermLeadRatio_one, sat1_eps1_leadRatio]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set x : ℝ := (m : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 2 := by positivity
  have h3 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 3 := by positivity
  have hden : 0 < ((((m + 2 : ℕ) : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) + 2) *
      (((m + 2 : ℕ) : ℝ) + 3)) ^ 2 := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h1]
  have hpoly :
      1 * ((((m + 2 : ℕ) : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) + 2) *
        (((m + 2 : ℕ) : ℝ) + 3)) ^ 2 -
      (-(6 * ((((m + 2 : ℕ) : ℝ)) ^ 2 - 4 * (((m + 2 : ℕ) : ℝ)) - 1))) ^ 2 *
        (((m + 2 : ℕ) : ℝ) + 1) =
      (x + 3) * (x ^ 3 * ((x - 15 / 2) ^ 2 + 475 / 4) +
        1083 * x ^ 2 + 1480 * x + 300) := by
    push_cast
    simp only [x]
    ring
  have hpos :
      0 < (x + 3) * (x ^ 3 * ((x - 15 / 2) ^ 2 + 475 / 4) +
        1083 * x ^ 2 + 1480 * x + 300) := by
    have hA : 0 < x + 3 := by linarith
    have hB : 0 ≤ x ^ 3 * ((x - 15 / 2) ^ 2 + 475 / 4) := by positivity
    nlinarith
  linarith

/-- **Exact All-$n$, All-$\epsilon \in (0, 1]$ Leading-Trajectory Restoration for $f_{\rm sat1}$**:
For EVERY $\epsilon \in (0, 1]$ and EVERY $n \ge 2$, the two-term deformation
$\hat{h}_{\rm VS} + \epsilon (3 H_2 + 2 H_3)$ with $k = k_{\rm VS}$ strictly satisfies the
leading-trajectory $2 \times 2$ bound $(c^T_{\rm lead}/c^{\rm VS}_{\rm lead})^2 < 1 - \epsilon\frac{n}{n+1}$. -/
theorem sat1_two_term_h_restored_all_eps_all_n {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (dhTwoTermLeadRatio ε n) ^ 2 < sat1LeadRatio ε n := by
  have h1 := sat1_eps1_two_term_h_restored_all_n hn
  set p : ℝ :=
    -(3 * (-(((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) +
      2 * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) /
           (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))))
  set q : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hdh : ∀ t : ℝ, dhTwoTermLeadRatio t n = 1 - t * p := fun t => by
    unfold dhTwoTermLeadRatio; simp only [p]; ring
  have hsat : ∀ t : ℝ, sat1LeadRatio t n = 1 - t * q := fun t => by
    unfold sat1LeadRatio; simp only [q]
  rw [hdh ε, hsat ε]
  rw [hdh 1, hsat 1] at h1
  have hg1 : 0 < (1 - 1 * q) - (1 - 1 * p) ^ 2 := by linarith
  have hconcav :
      (1 - ε * q) - (1 - ε * p) ^ 2 =
        ε * ((1 - 1 * q) - (1 - 1 * p) ^ 2) + ε * (1 - ε) * p ^ 2 := by ring
  have hterm1 : 0 < ε * ((1 - 1 * q) - (1 - 1 * p) ^ 2) := mul_pos hε0 hg1
  have hterm2 : 0 ≤ ε * (1 - ε) * p ^ 2 := by
    have : 0 ≤ 1 - ε := by linarith
    positivity
  linarith

/-! ### Part IV: Exact $gg \to gX_1$ Superconvergence Sum-Rule Telescoping & Free-Diagonal Projection -/

/-- Rising-factorial weight $a_n(t) = \left[\frac{(t)_n}{(n-1)!}\right]^2$, so that
$R^h_n(t) = -a_n(t)$ is the level-$n$ residue of $\hat{h}_{\rm VS}$ (`mixed_system.md` §3). -/
def aVS (n : ℕ) (t : ℝ) : ℝ :=
  ((∏ j ∈ Finset.range n, (t + (j : ℝ))) / (Nat.factorial (n - 1) : ℝ)) ^ 2

/-- Level-$n$ residue $R^h_n(t) = -a_n(t)$ of $\hat{h}_{\rm VS}$. -/
def RhVS (n : ℕ) (t : ℝ) : ℝ := -aVS n t

/-- Telescoping potential $B_n(t) = \frac{(n - 1)^2}{1 + t} a_n(t)$. -/
def BVS (n : ℕ) (t : ℝ) : ℝ := (((n : ℝ) - 1) ^ 2 / (1 + t)) * aVS n t

lemma aVS_succ (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℝ) ^ 2) * aVS (n + 1) t = (t + (n : ℝ)) ^ 2 * aVS n t := by
  unfold aVS
  have hsub : (n + 1) - 1 = n := by omega
  rw [hsub, Finset.prod_range_succ]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub' : (m + 1) - 1 = m := by omega
  rw [hsub', Nat.factorial_succ m]
  push_cast
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm, hm1]

lemma BVS_step (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 1 + t ≠ 0) :
    BVS (n + 1) t - BVS n t = (2 * (n : ℝ) - 1 + t) * aVS n t := by
  unfold BVS
  have hrec := aVS_succ n hn t
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast]
  have h1 : ((n : ℝ) ^ 2 / (1 + t)) * aVS (n + 1) t =
      ((t + (n : ℝ)) ^ 2 / (1 + t)) * aVS n t := by
    have : ((n : ℝ) ^ 2 / (1 + t)) * aVS (n + 1) t =
        ((n : ℝ) ^ 2 * aVS (n + 1) t) / (1 + t) := by ring
    rw [this, hrec]
    ring
  rw [h1]
  field_simp [ht]
  ring

lemma BVS_two {t : ℝ} (ht : 1 + t ≠ 0) : BVS 2 t = t ^ 2 * (1 + t) := by
  unfold BVS aVS
  simp [Finset.prod_range_succ]
  field_simp [ht]
  ring

/-- **Exact Finite-$N$ Telescoping Superconvergence Sum Rule for $\hat{h}_{\rm VS}$ (`mixed_system.md` §3)**:
For EVERY cutoff $N \ge 2$ and EVERY $t \ne -1$,
$$\sum_{n=2}^{N} R^h_n(t)\,(2n - 1 + t) = t^2(1 + t) - B_{N+1}(t),$$
where $B_{N+1}(t) = \frac{N^2}{1+t} \left[\frac{(t)_{N+1}}{N!}\right]^2$ is the exact tail. -/
theorem hVS_sum_rule_telescoping (N : ℕ) (hN : 2 ≤ N) {t : ℝ} (ht : 1 + t ≠ 0) :
    ∑ n ∈ Finset.Icc 2 N, RhVS n t * (2 * (n : ℝ) - 1 + t) =
      t ^ 2 * (1 + t) - BVS (N + 1) t := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, RhVS]
    have hstep := BVS_step 2 (by omega) ht
    have h2 := BVS_two ht
    linarith
  | succ k ih =>
    have hIcc : Finset.Icc 2 (k + 1 + 2) = insert (k + 3) (Finset.Icc 2 (k + 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 3 ∉ Finset.Icc 2 (k + 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih (by omega)]
    have hstep := BVS_step (k + 3) (by omega) ht
    have hidx : k + 1 + 2 + 1 = k + 3 + 1 := by omega
    rw [hidx]
    unfold RhVS
    have hidx2 : k + 2 + 1 = k + 3 := by omega
    rw [hidx2]
    linarith

lemma aVS_eq_zero_of_neg_int {m n : ℕ} (hmn : m < n) :
    aVS n (-(m : ℝ)) = 0 := by
  unfold aVS
  have hprod : ∏ j ∈ Finset.range n, (-(m : ℝ) + (j : ℝ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hmn)
    ring
  rw [hprod, zero_div, zero_pow two_ne_zero]

/-- **Exact Zero-Tail Superconvergence Sum Rule at Every Negative Integer $t = -m$ ($m \ge 2$)**:
At every negative integer $t = -m$ ($m \ge 2$), the tail $B_{m+1}(-m)$ vanishes identically and
$$\sum_{n=2}^{m} R^h_n(-m)\,(2n - 1 - m) = (-m)^2(1 - m) = -m^2(m - 1),$$
matching the equivalence-principle right-hand side $t^2(1 + t)$ (`mixed_system.md` §3,
`phase4_mixed_results.json` lines 36–59). -/
theorem hVS_sum_rule_neg_int (m : ℕ) (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, RhVS n (-(m : ℝ)) * (2 * (n : ℝ) - 1 + (-(m : ℝ))) =
      (-(m : ℝ)) ^ 2 * (1 + (-(m : ℝ))) := by
  have ht : 1 + (-(m : ℝ)) ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [hVS_sum_rule_telescoping m hm ht]
  have htail : BVS (m + 1) (-(m : ℝ)) = 0 := by
    unfold BVS
    rw [aVS_eq_zero_of_neg_int (Nat.lt_succ_self m), mul_zero]
  rw [htail, sub_zero]

/-- **Free-Diagonal Projection / Convex Schur-Completion Lemma (`mixed_system.md` §6, `phase4_mixed_results.json`)**:
For any scalar-admissible $\rho^f_T \ge 0$, any string block $(\rho^f_{\rm VS}, c_{\rm VS})$ with
$\rho^f_{\rm VS} > 0$, and any $0 < \delta \le 1$, the convex mixture
$\rho^f_\delta = (1 - \delta)\rho^f_T + \delta\rho^f_{\rm VS}$ is strictly positive and admits
the exact Schur-complement free diagonal $\rho^k = c_{\rm VS}^2 / \rho^f_\delta$ making the
$2 \times 2$ block positive semidefinite. -/
theorem free_diagonal_convex_completion {ρfT ρfVS cVS δ : ℝ}
    (hρfT : 0 ≤ ρfT) (hρfVS : 0 < ρfVS) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < (1 - δ) * ρfT + δ * ρfVS ∧
    IsPSD2x2 ((1 - δ) * ρfT + δ * ρfVS) cVS (cVS ^ 2 / ((1 - δ) * ρfT + δ * ρfVS)) := by
  have hpos : 0 < (1 - δ) * ρfT + δ * ρfVS := by
    have h1 : 0 ≤ (1 - δ) * ρfT := mul_nonneg (by linarith) hρfT
    have h2 : 0 < δ * ρfVS := mul_pos hδ0 hρfVS
    linarith
  refine ⟨hpos, ?_⟩
  rw [isPSD2x2_schur_iff hpos]

end GravBootstrap
