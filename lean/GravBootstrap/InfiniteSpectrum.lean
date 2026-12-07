import GravBootstrap.GravityCert
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite Convergent UV Spectra & Exact Virasoro–Shapiro Graviton-Pole Witness

This module generalizes the finite `Spectrum D` framework of `GravBootstrap.SumRules` to genuinely
**infinite** convergent nonnegative UV towers `InfiniteSpectrum D`, and proves non-vacuity of the
exact infinite graviton-pole superconvergence sum rule using Type II superstring theory
(Virasoro–Shapiro) itself!

Main results (fully kernel-verified, zero placeholders or custom assumptions):
1. `InfiniteSpectrum D`: infinite nonnegative unitary UV tower `(mSq, spin, rho)` with
   `mSq k ≥ 1`, `Even (spin k)`, `rho k ≥ 0`, and convergent `g0 = ∑' k, rho k * (2 / mSq k)`.
2. `InfiniteSpectrum.tsum_nonneg_of_pointwise`, `InfiniteSpectrum.hasSum_nonneg_of_pointwise`,
   `InfiniteSpectrum.g0_nonneg_inf`, `InfiniteSpectrum.g2_le_half_g0_inf`,
   `InfiniteSpectrum.g4_le_half_g2_inf`: unconditional positivity and Hausdorff moment bounds
   for genuinely infinite UV towers.
3. `vsPochRatio_le_exp_harmonic` & `vsPochRatio_tendsto_zero`:
   $0 \le \frac{(t+1)_N}{N!} \le \exp\!\left(t \sum_{k=1}^N \frac{1}{k}\right) \to 0$
   as $N \to \infty$ for every $t \in (-1, 0)$.
4. **`vs_infinite_graviton_pole_sum`**: Exact pointwise Virasoro–Shapiro graviton-pole
   superconvergence sum rule for ALL $t \in (-1, 0)$:
   $$\sum_{n=0}^{\infty} (2(n+1) + t) \left(\frac{(t+1)_n}{(n+1)!}\right)^2 = -\frac{1}{t}.$$
5. **`vs_smeared_graviton_pole_sum`**: Exact smeared Virasoro–Shapiro graviton-pole sum rule
   with weight $w_G(p) = p^3 (1 - p^2)^2$ on $[0, 1]$ (proved via Dominated Convergence):
   $$\sum_{n=0}^{\infty} \int_0^1 p^3 (1 - p^2)^2 (2(n+1) - p^2)
     \left(\frac{(1 - p^2)_n}{(n+1)!}\right)^2 dp = \frac{1}{6}.$$
-/

noncomputable section

namespace GravBootstrap

open scoped BigOperators Topology
open Filter MeasureTheory intervalIntegral Spectrum

/-! ### Section 1: Infinite Convergent Unitary UV Spectra -/

/-- A genuinely infinite convergent unitary UV spectrum in `D` spacetime dimensions above the
mass gap `M = 1`, with even spins `J_k ∈ 2ℕ`, nonnegative spectral weights `rho k ≥ 0`, and
convergent leading Wilson coefficient `g0 = ∑' k, rho k * (2 / mSq k)`. -/
structure InfiniteSpectrum (D : ℕ) where
  mSq : ℕ → ℝ
  spin : ℕ → ℕ
  rho : ℕ → ℝ
  hm : ∀ k, 1 ≤ mSq k
  heven : ∀ k, Even (spin k)
  hrho : ∀ k, 0 ≤ rho k
  hsummable_g0 : Summable (fun k => rho k * k_g0 (mSq k) (spin k))

namespace InfiniteSpectrum

variable {D : ℕ}

lemma mSq_pos (S : InfiniteSpectrum D) (k : ℕ) : 0 < S.mSq k :=
  lt_of_lt_of_le zero_lt_one (S.hm k)

lemma inv_mSq_pos (S : InfiniteSpectrum D) (k : ℕ) : 0 < 1 / S.mSq k :=
  one_div_pos.mpr (S.mSq_pos k)

lemma inv_mSq_le_one (S : InfiniteSpectrum D) (k : ℕ) : 1 / S.mSq k ≤ 1 := by
  rw [div_le_one (S.mSq_pos k)]
  exact S.hm k

/-- Infinite spectral average $\langle F(m^2, J) \rangle_\rho := \sum_{k=0}^\infty \rho_k F(m_k^2, J_k)$. -/
def infAvg (S : InfiniteSpectrum D) (F : ℝ → ℕ → ℝ) : ℝ :=
  ∑' k, S.rho k * F (S.mSq k) (S.spin k)

/-- Leading EFT Wilson coefficient $g_0 = \sum_{k=0}^\infty \frac{2 \rho_k}{m_k^2}$. -/
def g0 (S : InfiniteSpectrum D) : ℝ := S.infAvg k_g0

/-- Subleading EFT Wilson coefficient $g_2 = \sum_{k=0}^\infty \frac{\rho_k}{m_k^6}$. -/
def g2 (S : InfiniteSpectrum D) : ℝ := S.infAvg k_g2

/-- EFT Wilson coefficient $g_3 = \sum_{k=0}^\infty \rho_k \frac{3 - 4 v_{J_k,1}^{(D)}}{m_k^8}$. -/
def g3 (S : InfiniteSpectrum D) : ℝ := S.infAvg (k_g3 D)

/-- EFT Wilson coefficient $g_4 = \sum_{k=0}^\infty \frac{\rho_k}{2 m_k^{10}}$. -/
def g4 (S : InfiniteSpectrum D) : ℝ := S.infAvg k_g4

/-- EFT Wilson coefficient $g_6 = \sum_{k=0}^\infty \frac{\rho_k}{4 m_k^{14}}$. -/
def g6 (S : InfiniteSpectrum D) : ℝ := S.infAvg k_g6

/-- **Infinite Master Positivity Lemma**: if $F(m^2, J) \ge 0$ for all $m^2 \ge 1$ and even $J$,
then $\sum_{k=0}^\infty \rho_k F(m_k^2, J_k) \ge 0$. -/
theorem tsum_nonneg_of_pointwise (S : InfiniteSpectrum D) (F : ℝ → ℕ → ℝ)
    (hF : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ F m2 J) :
    0 ≤ S.infAvg F := by
  unfold infAvg
  exact tsum_nonneg (fun k => mul_nonneg (S.hrho k) (hF (S.mSq k) (S.hm k) (S.spin k) (S.heven k)))

/-- If `HasSum (fun k => S.rho k * F (S.mSq k) (S.spin k)) L` and `F ≥ 0` on all heavy even-spin
states, then `0 ≤ L`. -/
theorem hasSum_nonneg_of_pointwise (S : InfiniteSpectrum D) (F : ℝ → ℕ → ℝ) {L : ℝ}
    (hsum : HasSum (fun k => S.rho k * F (S.mSq k) (S.spin k)) L)
    (hF : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ F m2 J) :
    0 ≤ L := by
  rw [← hsum.tsum_eq]
  exact S.tsum_nonneg_of_pointwise F hF

lemma hsummable_g2 (S : InfiniteSpectrum D) :
    Summable (fun k => S.rho k * k_g2 (S.mSq k) (S.spin k)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) S.hsummable_g0
  · unfold k_g2
    exact mul_nonneg (S.hrho k) (by positivity [S.mSq_pos k])
  · unfold k_g2 k_g0
    have hm1 : 1 ≤ S.mSq k := S.hm k
    have hm_pos : 0 < S.mSq k := S.mSq_pos k
    have hle : 1 / S.mSq k ^ 3 ≤ 2 / S.mSq k := by
      have hm3 : 0 < S.mSq k ^ 3 := pow_pos hm_pos 3
      rw [div_le_div_iff₀ hm3 hm_pos]
      nlinarith [sq_nonneg (S.mSq k)]
    exact mul_le_mul_of_nonneg_left hle (S.hrho k)

lemma hsummable_g4 (S : InfiniteSpectrum D) :
    Summable (fun k => S.rho k * k_g4 (S.mSq k) (S.spin k)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) S.hsummable_g2
  · unfold k_g4
    exact mul_nonneg (S.hrho k) (by positivity [S.mSq_pos k])
  · unfold k_g4 k_g2
    have hm1 : 1 ≤ S.mSq k := S.hm k
    have hm_pos : 0 < S.mSq k := S.mSq_pos k
    have hle : 1 / (2 * S.mSq k ^ 5) ≤ 1 / S.mSq k ^ 3 := by
      have hden1 : 0 < 2 * S.mSq k ^ 5 := by positivity
      have hden2 : 0 < S.mSq k ^ 3 := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsq : 1 ≤ S.mSq k ^ 2 := by nlinarith
      nlinarith [pow_pos hm_pos 3]
    exact mul_le_mul_of_nonneg_left hle (S.hrho k)

lemma hsummable_g6 (S : InfiniteSpectrum D) :
    Summable (fun k => S.rho k * k_g6 (S.mSq k) (S.spin k)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) S.hsummable_g4
  · unfold k_g6
    exact mul_nonneg (S.hrho k) (by positivity [S.mSq_pos k])
  · unfold k_g6 k_g4
    have hm1 : 1 ≤ S.mSq k := S.hm k
    have hm_pos : 0 < S.mSq k := S.mSq_pos k
    have hle : 1 / (4 * S.mSq k ^ 7) ≤ 1 / (2 * S.mSq k ^ 5) := by
      have hden1 : 0 < 4 * S.mSq k ^ 7 := by positivity
      have hden2 : 0 < 2 * S.mSq k ^ 5 := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsq : 1 ≤ S.mSq k ^ 2 := by nlinarith
      nlinarith [pow_pos hm_pos 5]
    exact mul_le_mul_of_nonneg_left hle (S.hrho k)

/-- Unconditional positivity $g_0 \ge 0$ for every `InfiniteSpectrum D`. -/
theorem g0_nonneg_inf (S : InfiniteSpectrum D) : 0 ≤ S.g0 := by
  apply S.tsum_nonneg_of_pointwise k_g0
  intro m2 hm2 _ _
  unfold k_g0
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

/-- Unconditional positivity $g_2 \ge 0$ for every `InfiniteSpectrum D`. -/
theorem g2_nonneg_inf (S : InfiniteSpectrum D) : 0 ≤ S.g2 := by
  apply S.tsum_nonneg_of_pointwise k_g2
  intro m2 hm2 _ _
  unfold k_g2
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

/-- Unconditional positivity $g_4 \ge 0$ for every `InfiniteSpectrum D`. -/
theorem g4_nonneg_inf (S : InfiniteSpectrum D) : 0 ≤ S.g4 := by
  apply S.tsum_nonneg_of_pointwise k_g4
  intro m2 hm2 _ _
  unfold k_g4
  have : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  positivity

/-- Unconditional moment bound $g_2 \le g_0 / 2$ for every `InfiniteSpectrum D`. -/
theorem g2_le_half_g0_inf (S : InfiniteSpectrum D) : S.g2 ≤ S.g0 / 2 := by
  unfold g2 g0 infAvg
  have hhalf : (∑' k, S.rho k * k_g0 (S.mSq k) (S.spin k)) / 2 =
      ∑' k, (1 / 2 : ℝ) * (S.rho k * k_g0 (S.mSq k) (S.spin k)) := by
    rw [tsum_mul_left]; ring
  rw [hhalf]
  refine S.hsummable_g2.tsum_le_tsum (fun k => ?_) (S.hsummable_g0.mul_left (1 / 2))
  unfold k_g2 k_g0
  have hm1 : 1 ≤ S.mSq k := S.hm k
  have hm_pos : 0 < S.mSq k := S.mSq_pos k
  have hle : 1 / S.mSq k ^ 3 ≤ 1 / S.mSq k := by
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) hm_pos]
    nlinarith [sq_nonneg (S.mSq k)]
  have hmul := mul_le_mul_of_nonneg_left hle (S.hrho k)
  have h1 : (1 / 2 : ℝ) * (S.rho k * (2 / S.mSq k)) = S.rho k * (1 / S.mSq k) := by ring
  linarith

/-- Unconditional moment bound $g_4 \le g_2 / 2$ for every `InfiniteSpectrum D`. -/
theorem g4_le_half_g2_inf (S : InfiniteSpectrum D) : S.g4 ≤ S.g2 / 2 := by
  unfold g4 g2 infAvg
  have hhalf : (∑' k, S.rho k * k_g2 (S.mSq k) (S.spin k)) / 2 =
      ∑' k, (1 / 2 : ℝ) * (S.rho k * k_g2 (S.mSq k) (S.spin k)) := by
    rw [tsum_mul_left]; ring
  rw [hhalf]
  refine S.hsummable_g4.tsum_le_tsum (fun k => ?_) (S.hsummable_g2.mul_left (1 / 2))
  unfold k_g4 k_g2
  have hm1 : 1 ≤ S.mSq k := S.hm k
  have hm_pos : 0 < S.mSq k := S.mSq_pos k
  have hle : 1 / (2 * S.mSq k ^ 5) ≤ (1 / 2) * (1 / S.mSq k ^ 3) := by
    have h1 : (1 / 2 : ℝ) * (1 / S.mSq k ^ 3) = 1 / (2 * S.mSq k ^ 3) := by ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 1 ≤ S.mSq k ^ 2 := by nlinarith
    nlinarith [pow_pos hm_pos 3]
  have hmul := mul_le_mul_of_nonneg_left hle (S.hrho k)
  have h1 : (1 / 2 : ℝ) * (S.rho k * (2 / S.mSq k)) = S.rho k * (1 / S.mSq k) := by ring
  linarith

end InfiniteSpectrum

/-! ### Section 2: Virasoro–Shapiro Infinite Graviton-Pole Convergence Witness

Using the already kernel-verified finite telescoping identity `vs_truncated_graviton_pole_identity`:
$$\sum_{n=0}^{N-1} (2(n+1) + t) \left(\frac{q_n(t)}{n+1}\right)^2 = -\frac{1}{t}\left(1 - q_N(t)^2\right),$$
we prove that for EVERY $t \in (-1, 0)$:
1. $0 \le q_N(t) \le \exp\!\left(t \sum_{k=1}^N \frac{1}{k}\right)$,
2. $\sum_{k=1}^N \frac{1}{k} \to +\infty$, so $q_N(t) \to 0$ as $N \to \infty$,
3. `HasSum (fun n => (2*(n+1) + t) * (vsPochRatio t n / (n+1))^2) (-(1 / t))`.
-/

/-- For every $t > -1$, the Pochhammer ratio $q_n(t) = \frac{(t+1)_n}{n!}$ is nonnegative. -/
lemma vsPochRatio_nonneg {t : ℝ} (ht : -1 < t) (n : ℕ) : 0 ≤ vsPochRatio t n := by
  induction n with
  | zero => simp [vsPochRatio]
  | succ n ih =>
    simp only [vsPochRatio]
    have hnum : 0 ≤ t + ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact mul_nonneg ih (div_nonneg hnum (le_of_lt hden))

/-- For every $t \in (-1, 0]$, $q_n(t) \le 1$. -/
lemma vsPochRatio_le_one {t : ℝ} (ht1 : -1 < t) (ht0 : t ≤ 0) (n : ℕ) :
    vsPochRatio t n ≤ 1 := by
  induction n with
  | zero => simp [vsPochRatio]
  | succ n ih =>
    simp only [vsPochRatio]
    have hfac_le : (t + ((n : ℝ) + 1)) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hfac_nn : 0 ≤ (t + ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact div_nonneg (by linarith) (by positivity)
    calc vsPochRatio t n * ((t + ((n : ℝ) + 1)) / ((n : ℝ) + 1))
        ≤ 1 * 1 := mul_le_mul ih hfac_le hfac_nn zero_le_one
      _ = 1 := one_mul 1

/-- Exact exponential-harmonic upper bound on the Virasoro–Shapiro Pochhammer ratio:
$$q_N(t) = \prod_{k=1}^{N} \left(1 + \frac{t}{k}\right) \le \exp\!\left(t \sum_{k=1}^{N} \frac{1}{k}\right)$$
for every $t > -1$ and every $N \in \mathbb{N}$. -/
theorem vsPochRatio_le_exp_harmonic {t : ℝ} (ht : -1 < t) (N : ℕ) :
    vsPochRatio t N ≤ Real.exp (t * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) := by
  induction N with
  | zero =>
    simp [vsPochRatio]
  | succ N ih =>
    simp only [vsPochRatio, Finset.sum_range_succ, mul_add, Real.exp_add]
    have hstep : (t + ((N : ℝ) + 1)) / ((N : ℝ) + 1) ≤ Real.exp (t * (1 / ((N : ℝ) + 1))) := by
      have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
      have heq : (t + ((N : ℝ) + 1)) / ((N : ℝ) + 1) = t * (1 / ((N : ℝ) + 1)) + 1 := by
        field_simp [hN]
      rw [heq]
      exact Real.add_one_le_exp _
    have hfac_nn : 0 ≤ (t + ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact div_nonneg (by linarith) (by positivity)
    exact mul_le_mul ih hstep hfac_nn (le_of_lt (Real.exp_pos _))

/-- Divergence of the harmonic partial sums $\sum_{k=0}^{N-1} \frac{1}{k+1} \to +\infty$. -/
lemma tendsto_harmonic_atTop :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop := by
  have hmono : Monotone (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => by positivity)
  have hnot_bdd : ¬ BddAbove (Set.range (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))) := by
    intro hbdd
    rcases hbdd with ⟨M, hM⟩
    have hsum : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
      refine summable_of_sum_range_le (c := M) (fun k => by positivity) (fun N => ?_)
      exact hM ⟨N, rfl⟩
    have hsum' : Summable (fun k : ℕ => ((k : ℝ) + 1)⁻¹) := by
      simpa [one_div] using hsum
    have hnat : Summable (fun k : ℕ => ((k : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum'
    exact Real.not_summable_natCast_inv hnat
  rw [Filter.tendsto_atTop_atTop]
  intro b
  by_contra h
  push Not at h
  apply hnot_bdd
  refine ⟨b, ?_⟩
  rintro _ ⟨N, rfl⟩
  rcases h N with ⟨M, hNM, hMb⟩
  exact le_trans (hmono hNM) (le_of_lt hMb)

/-- For every $t \in (-1, 0)$, the Virasoro–Shapiro Pochhammer remainder vanishes:
$\lim_{N \to \infty} \frac{(t+1)_N}{N!} = 0$. -/
theorem vsPochRatio_tendsto_zero {t : ℝ} (ht1 : -1 < t) (ht0 : t < 0) :
    Tendsto (vsPochRatio t) atTop (nhds 0) := by
  have hmul : Tendsto (fun N : ℕ => t * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))
      atTop atBot :=
    Tendsto.const_mul_atTop_of_neg ht0 tendsto_harmonic_atTop
  have hexp : Tendsto (fun N : ℕ => Real.exp (t * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  exact squeeze_zero (vsPochRatio_nonneg ht1) (vsPochRatio_le_exp_harmonic ht1) hexp

/-- **Exact Infinite Virasoro–Shapiro Graviton-Pole Sum Rule** (Type II Superstring Theory Witness):
For every $t \in (-1, 0)$, the infinite heavy string tower sums identically to the graviton pole:
$$\sum_{n=0}^{\infty} (2(n+1) + t) \left(\frac{(t+1)_n}{(n+1)!}\right)^2 = -\frac{1}{t}.$$ -/
theorem vs_infinite_graviton_pole_sum {t : ℝ} (ht1 : -1 < t) (ht0 : t < 0) :
    HasSum (fun n : ℕ => (2 * ((n : ℝ) + 1) + t) * (vsPochRatio t n / ((n : ℝ) + 1)) ^ 2)
      (-(1 / t)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (2 * ((n : ℝ) + 1) + t) * (vsPochRatio t n / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have h1 : 0 ≤ 2 * ((n : ℝ) + 1) + t := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact mul_nonneg h1 (sq_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htne : t ≠ 0 := ne_of_lt ht0
  simp_rw [vs_truncated_graviton_pole_identity _ htne]
  have hsq : Tendsto (fun N : ℕ => (vsPochRatio t N) ^ 2) atTop (nhds 0) := by
    simpa using (vsPochRatio_tendsto_zero ht1 ht0).pow 2
  have hsub : Tendsto (fun N : ℕ => -(1 / t) * (1 - (vsPochRatio t N) ^ 2))
      atTop (nhds (-(1 / t) * (1 - 0))) :=
    (tendsto_const_nhds.sub hsq).const_mul (-(1 / t))
  simpa using hsub

/-! ### Section 3: Exact Smeared Virasoro–Shapiro Graviton-Pole Sum Rule -/

lemma vsPochRatio_continuous (n : ℕ) : Continuous (fun t : ℝ => vsPochRatio t n) := by
  induction n with
  | zero =>
    change Continuous (fun _ : ℝ => (1 : ℝ))
    exact continuous_const
  | succ n ih =>
    change Continuous (fun t : ℝ => vsPochRatio t n * ((t + ((n : ℝ) + 1)) / ((n : ℝ) + 1)))
    exact ih.mul ((continuous_id.add continuous_const).div_const _)

/-- Exact pole integral of the $D \ge 7$ weight $w_G(p) = p^3 (1 - p^2)^2$:
$\int_0^1 \frac{p^3 (1 - p^2)^2}{p^2}\, dp = \int_0^1 p (1 - p^2)^2\, dp = \frac{1}{6}$. -/
theorem pole_integral_wG :
    ∫ p in (0 : ℝ)..1, p * (1 - p ^ 2) ^ 2 = 1 / 6 := by
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 2 + x ^ 6 / 6) (p * (1 - p ^ 2) ^ 2) p := by
    intro p _
    have h2 := (hasDerivAt_pow 2 p).div_const 2
    have h4 := (hasDerivAt_pow 4 p).div_const 2
    have h6 := (hasDerivAt_pow 6 p).div_const 6
    convert (h2.sub h4).add h6 using 1
    ring
  have hint : IntervalIntegrable (fun p : ℝ => p * (1 - p ^ 2) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun p : ℝ => p * (1 - p ^ 2) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- **Exact Smeared Virasoro–Shapiro Graviton-Pole Sum Rule** (Dominated Convergence):
Integrating the infinite Virasoro–Shapiro tower against $w_G(p) = p^3 (1 - p^2)^2$ over $[0, 1]$
yields the exact pole integral $\frac{1}{6}$, proving that the smeared graviton-pole sum rule
is genuinely realized by Type II superstring theory! -/
theorem vs_smeared_graviton_pole_sum :
    HasSum
      (fun n : ℕ =>
        ∫ p in (0 : ℝ)..1,
          p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
            (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2)
      (1 / 6) := by
  have hterm_cont : ∀ n : ℕ, Continuous (fun p : ℝ =>
      p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
        (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) := by
    intro n
    have hq : Continuous (fun p : ℝ => vsPochRatio (-(p ^ 2)) n) :=
      (vsPochRatio_continuous n).comp (continuous_pow 2).neg
    fun_prop
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ ∫ p in (0 : ℝ)..1,
        p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
          (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro p hp
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ 1 := hp.2
    have h2 : 0 ≤ 2 * ((n : ℝ) + 1) - p ^ 2 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h1 : 0 ≤ p ^ 3 * (1 - p ^ 2) ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg]
  -- Rewrite the N-th partial sum of integrals as a single integral using the exact telescoping identity
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        ∫ p in (0 : ℝ)..1,
          p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
            (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) =
      ∫ p in (0 : ℝ)..1, p * (1 - p ^ 2) ^ 2 * (1 - (vsPochRatio (-(p ^ 2)) N) ^ 2) := by
    intro N
    have hcont_sum : ∀ M : ℕ, Continuous (fun p : ℝ =>
        ∑ n ∈ Finset.range M,
          p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
            (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) := by
      intro M
      induction M with
      | zero => simp; exact continuous_const
      | succ m ihm =>
        have : (fun p : ℝ =>
            ∑ n ∈ Finset.range (m + 1),
              p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
                (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) =
            fun p => (∑ n ∈ Finset.range m,
              p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
                (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) +
              p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((m : ℝ) + 1) - p ^ 2) *
                (vsPochRatio (-(p ^ 2)) m / ((m : ℝ) + 1)) ^ 2 := by
          ext p; exact Finset.sum_range_succ _ m
        rw [this]
        exact ihm.add (hterm_cont m)
    have hsum_int : ∀ M : ℕ,
        (∑ n ∈ Finset.range M,
          ∫ p in (0 : ℝ)..1,
            p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
              (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) =
        ∫ p in (0 : ℝ)..1,
          ∑ n ∈ Finset.range M,
            p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
              (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        rw [← intervalIntegral.integral_add ((hcont_sum k).intervalIntegrable 0 1) ((hterm_cont k).intervalIntegrable 0 1)]
        apply intervalIntegral.integral_congr
        intro p _
        dsimp only
        rw [Finset.sum_range_succ]
    rw [hsum_int N]
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ p : ℝ, p ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with p hp_ne
    intro _
    have hneg_ne : -(p ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hp_ne)
    have hsum_id := vs_truncated_graviton_pole_identity N hneg_ne
    have hfactor :
        (∑ n ∈ Finset.range N,
          p ^ 3 * (1 - p ^ 2) ^ 2 * (2 * ((n : ℝ) + 1) - p ^ 2) *
            (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) =
        p ^ 3 * (1 - p ^ 2) ^ 2 *
          (∑ n ∈ Finset.range N,
            (2 * ((n : ℝ) + 1) + -(p ^ 2)) * (vsPochRatio (-(p ^ 2)) n / ((n : ℝ) + 1)) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hfactor, hsum_id]
    field_simp [hp_ne]
  simp_rw [hpartial]
  rw [← pole_integral_wG]
  -- Apply Dominated Convergence on Ioc 0 1!
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p : ℝ => p * (1 - p ^ 2) ^ 2) ?_ ?_ ?_ ?_
  · intro N
    have hcont : Continuous (fun p : ℝ => p * (1 - p ^ 2) ^ 2 * (1 - (vsPochRatio (-(p ^ 2)) N) ^ 2)) :=
      (by fun_prop : Continuous fun p : ℝ => p * (1 - p ^ 2) ^ 2).mul
        (continuous_const.sub ((vsPochRatio_continuous N).comp (continuous_pow 2).neg |>.pow 2))
    exact hcont.aestronglyMeasurable
  · exact ((by fun_prop : Continuous fun p : ℝ => p * (1 - p ^ 2) ^ 2).intervalIntegrable 0 1).1
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    have hp0 : 0 < p := hp.1
    have hp1 : p ≤ 1 := hp.2
    rw [Real.norm_eq_abs]
    have hq_bounds : 0 ≤ (vsPochRatio (-(p ^ 2)) N) ^ 2 ∧ (vsPochRatio (-(p ^ 2)) N) ^ 2 ≤ 1 := by
      by_cases hp1_eq : p = 1
      · subst hp1_eq
        cases N with
        | zero => simp [vsPochRatio]
        | succ m =>
          have hq0 : vsPochRatio (-1) (m + 1) = 0 := by
            induction m with
            | zero => simp [vsPochRatio]
            | succ k ih =>
              show vsPochRatio (-1) (k + 1) * _ = 0
              rw [ih, zero_mul]
          simp [hq0]
      · have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp1_eq
        have ht1 : -1 < -(p ^ 2) := by nlinarith
        have ht0 : -(p ^ 2) ≤ 0 := by nlinarith
        have hq0 := vsPochRatio_nonneg ht1 N
        have hq1 := vsPochRatio_le_one ht1 ht0 N
        exact ⟨sq_nonneg _, by nlinarith⟩
    have hnn : 0 ≤ p * (1 - p ^ 2) ^ 2 * (1 - (vsPochRatio (-(p ^ 2)) N) ^ 2) := by
      have hw : 0 ≤ p * (1 - p ^ 2) ^ 2 := by positivity
      linarith [mul_nonneg hw (show 0 ≤ 1 - (vsPochRatio (-(p ^ 2)) N) ^ 2 by linarith)]
    rw [abs_of_nonneg hnn]
    have hw : 0 ≤ p * (1 - p ^ 2) ^ 2 := by positivity
    nlinarith
  · have hmem : ∀ᵐ p ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), p ∈ Set.Ioo (0 : ℝ) 1 := by
      have hsub : Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ {1} := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
        rcases hx with ⟨⟨h1, h2⟩, h3⟩
        by_contra hne
        exact h3 ⟨h1, lt_of_le_of_ne h2 hne⟩
      have hmeas : (volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo.compl]
        refine measure_mono_null (fun x hx => ?_) (measure_singleton (1 : ℝ))
        exact hsub ⟨hx.2, hx.1⟩
      exact ae_iff.mpr hmeas
    filter_upwards [hmem] with p hp
    have ht1 : -1 < -(p ^ 2) := by nlinarith [hp.1, hp.2]
    have ht0 : -(p ^ 2) < 0 := by nlinarith [hp.1]
    have hsq : Tendsto (fun N : ℕ => (vsPochRatio (-(p ^ 2)) N) ^ 2) atTop (nhds 0) := by
      simpa using (vsPochRatio_tendsto_zero ht1 ht0).pow 2
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).const_mul (p * (1 - p ^ 2) ^ 2)
    simpa using hlim

end GravBootstrap

end
