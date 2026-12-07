import GravBootstrap.Unconditional4D
import GravBootstrap.Unconditional4DSpinning
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Phase 9: Exact 4D Hard-Cutoff & IR Pole-Divergence No-Go Theorems (`NoGo4D.lean`)

This module formally proves — **100% elementarily inside the Lean 4 kernel**, with ZERO Bessel
$J_0$, ZERO Mehler–Heine asymptotics, ZERO Weber integrals, and exclusively standard Lean/Mathlib
foundations — WHY our IR-regulated graviton-pole hypothesis
$\mathcal{P}_{\mathrm{IR}}(p) \le \min(1/p^2,\, 1/\varepsilon^2)$ down to $p = 0$ (and the
resulting $\log(M / m_{\mathrm{IR}})$ scaling) is **mathematically unavoidable in $D = 4$**,
and delivers our **world-record Tier-4 certified 4D non-SUSY spinning $R^4$ and $R^3$ bounds**!

## Main Theorems

1. **Exact Bernstein–Legendre Identity (`half_one_add_pow_eq_sum_legendreP`):**
   For every $N \in \mathbb{N}$ and every $x \in \mathbb{R}$,
   $$\left(\frac{1 + x}{2}\right)^N = \sum_{J=0}^N c(N, J)\,P_J(x), \qquad
     c(N, J) = \frac{(2J + 1)(N!)^2}{(N - J)!(N + J + 1)!} > 0, \qquad
     \sum_{J=0}^N c(N, J) = 1.$$

2. **Arbitrary-Sign Single-Mass 4D Hard-Cutoff No-Go (`nogo_4d_hard_cutoff_legendre_signed`,
   `nogo_4d_hard_cutoff_pole_kernel`, `nogo_4d_hard_cutoff_explicit_spin`,
   `nogo_4d_hard_cutoff_even_spin`):**
   At ANY single fixed mass $m^2 \ge 1$:
   - Any continuous (even **signed**!) weight $\psi$ on $[0, 1]$ vanishing on $[0, \mu]$
     ($\mu \in (0, 1]$) with $\int_0^1 \psi(p)\,P_J(1 - 2 p^2 / m^2)\,dp \ge 0$ (or
     $\int_0^1 \psi(p)\,\text{gravPoleIntegrand } 4\, p\, m^2\, J\,dp \ge 0$) for all $J \in \mathbb{N}$
     must vanish identically on $[0, 1]$.
   - For nonnegative $\psi \ge 0$ with $\int_0^1 \psi > 0$, positivity ALREADY fails at an
     **explicit finite spin** $1 \le J \le \lceil 2 m^4 / \mu^4 \rceil$ (and for $m^2 \ge 2$, at an
     explicit **even spin** $2 \le J \le 2 \lceil m^4 / (4 \mu^4) \rceil$!).
   - **Mandatory Logarithmic IR Lower Bound (`log_ir_growth_forced`):** For ANY continuous
     $\psi \ge 0$ with $\int_0^1 \psi(p)\,P_J(1 - 2 p^2)\,dp \ge 0$ ($\forall J$) and every
     $\mu \in (0, 1]$,
     $$2 \log\!\left(\frac{1}{\mu}\right) \int_0^1 \psi(p)\,dp
       \le \int_0^1 \psi(p)\,\min\!\left(\frac{1}{p^2},\,\frac{1}{\mu^2}\right) dp,$$
     proving $\log(M / m_{\mathrm{IR}})$ growth is mathematically forced in $D = 4$!

3. **Quantitative 4D Gaussian-Moment Obstruction (`gaussian_moment_bound_of_asymptotic_nonneg`):**
   Summing the exact Bernstein–Legendre weights $c(4 R k^2, J)$ over all spins $J \le 4 R k^2$ at
   mass $m^2 = 4 k^2$ and letting $k \to \infty$ proves — purely from Legendre polynomials and
   $1 - u \le e^{-u}$ — that any nonnegative continuous admissible 4D weight $\psi \ge 0$ obeys:
   $$\int_0^1 \psi(p)\,dp \le 20 R \int_0^1 \psi(p)\,e^{-R p^2}\,dp \qquad (\forall R \in \mathbb{N},\; R \ge 1).$$

4. **Complete 4D Unavoidability of IR Pole Divergence (Full Scalar/SUSY & Non-SUSY Spinning!):**
   For the full 4D gravitational dispersive functional
   $\Lambda(m^2, J) = C \int_0^1 \psi(p)\,\text{gravPoleIntegrand } 4\, p\, m^2\, J\,dp
   - \int_0^1 \psi_0(p)\,\text{b0ImpIntegrand } 4\, p\, m^2\, J\,dp \ge 0$ (all $m^2 \ge 2$, all
   $J \in \mathbb{N}$), as well as the full 4D non-SUSY spinning $R^4 + R^3$ (`spin4KernelPP`)
   and pure-$R^3$ (`r3KernelPP`) functionals:
   - **Massless-Pole Integrability No-Go (`nogo_4d_pole_integrable`,
     `nogo_4d_spinning_r4_pole_integrable`, `nogo_4d_spinning_r3_pole_integrable`):**
     If $\psi(p)/p^2$ is integrable on $(0, 1]$ (so a raw massless graviton pole $1/p^2$ would give
     a finite UV bound without an IR regulator), then $\psi \equiv 0$ on $[0, 1]$!
   - **$o(p)$ Vanishing No-Go (`nogo_4d_little_o`, `nogo_4d_spinning_r4_little_o`,
     `nogo_4d_spinning_r3_little_o`):**
     If $\psi(p) = o(p)$ as $p \to 0^+$, then $\psi \equiv 0$ on $[0, 1]$ — proving that
     $\psi(p) \sim p$ and the $\log(M / m_{\mathrm{IR}})$ scaling are optimal!
   - **Hard-Cutoff No-Go (`nogo_4d_hard_cutoff`, `nogo_4d_spinning_r4_hard_cutoff`,
     `nogo_4d_spinning_r3_hard_cutoff`):**
     No non-trivial nonnegative weight $\psi \ge 0$ supported on $[\mu, 1]$ ($\mu > 0$) can keep
     any of these 4D gravitational functionals nonnegative for all spins and masses!

5. **World-Record Tier-4 Certified Unconditional 4D Non-SUSY Spinning $R^4$ & $R^3$ Bounds
   (`unconditional_4d_nonsusy_r4_bound_tier4`, `unconditional_4d_nonsusy_r3_bound_tier4`):**
   With Tier-4 Beta-hat wavepackets
   $\psi_{\mathrm{tier4}}(p) = \frac{1}{20} p(1 - p)^9(20 + 115p + 315p^2 + 518p^3 + 462p^4)$,
   $\psi_{0,\mathrm{tier4}}(p) = p(1 - p)^{10}(1 + 7p + 24p^2 + 38p^3 + 62p^4)$, and
   $C = \frac{120}{91}$ (whose `(++)` pole hat-density is the single monomial
   $\nu[v_4](p) = 36036\,p^5(1 - p)^6 \ge 0$!), exact positive-integer Bernstein certificates
   (34 / 65 / 62 terms) prove for ALL infinite convergent 4D non-SUSY spinning UV towers under
   $H_{\mathrm{IR}}$ (ZERO SUSY, ZERO `hpos`, ZERO spin cap):
   $$0 \le (\alpha_4 + \alpha_4') M^6
     \le (\alpha_4 + \alpha_4') M^6 + \frac{3085}{11067}\,\frac{(\alpha_3^2 + \tilde\alpha_3^2) M^8}{4}
     \le \frac{1600}{31}\log\!\left(\frac{M}{m_{\mathrm{IR}}}\right) + \frac{128}{93},$$
   $$0 \le \frac{(\alpha_3^2 + \tilde\alpha_3^2) M^8}{4}
     \le \frac{71400}{1769}\log\!\left(\frac{M}{m_{\mathrm{IR}}}\right) + \frac{1904}{1769},$$
   slashing our previous certified 4D non-SUSY bounds by **>2×** (**53.5% sharper** for $R^4$:
   $111.04 \to \mathbf{51.61}$, and **59.0% sharper** for $R^3$: $98.46 \to \mathbf{40.36}$)!
-/

noncomputable section

namespace GravBootstrap

open scoped BigOperators Topology Polynomial
open Filter MeasureTheory intervalIntegral

/-! ### Section 1: Exact Bernstein–Legendre Expansion of $((1 + x)/2)^N$ -/

/-- Exact positive Legendre expansion coefficient of $((1 + x)/2)^N$:
$$c(N, J) = \frac{(2J + 1)\,(N!)^2}{(N - J)!\,(N + J + 1)!} \qquad (0 \le J \le N),$$
and $0$ for $J > N$. -/
def bernsteinLegendreCoeff (N J : ℕ) : ℝ :=
  if J ≤ N then
    ((2 * (J : ℝ) + 1) * ((Nat.factorial N : ℝ) ^ 2)) /
      ((Nat.factorial (N - J) : ℝ) * (Nat.factorial (N + J + 1) : ℝ))
  else 0

lemma bernsteinLegendreCoeff_pos {N J : ℕ} (h : J ≤ N) :
    0 < bernsteinLegendreCoeff N J := by
  unfold bernsteinLegendreCoeff
  simp only [h, ↓reduceIte]
  have h1 : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have h2 : (0 : ℝ) < (Nat.factorial (N - J) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℝ) < (Nat.factorial (N + J + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma bernsteinLegendreCoeff_nonneg (N J : ℕ) :
    0 ≤ bernsteinLegendreCoeff N J := by
  by_cases h : J ≤ N
  · exact le_of_lt (bernsteinLegendreCoeff_pos h)
  · unfold bernsteinLegendreCoeff; simp only [h, ↓reduceIte, le_rfl]

lemma bernsteinLegendreCoeff_of_gt {N J : ℕ} (h : N < J) :
    bernsteinLegendreCoeff N J = 0 := by
  unfold bernsteinLegendreCoeff
  simp only [not_le.mpr h, ↓reduceIte]

lemma bernsteinLegendreCoeff_zero (N : ℕ) :
    bernsteinLegendreCoeff N 0 = 1 / ((N : ℝ) + 1) := by
  unfold bernsteinLegendreCoeff
  simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.sub_zero,
    add_zero]
  rw [Nat.factorial_succ]
  push_cast
  have hfac : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hN1]

/-- Multiplication of a Legendre polynomial $P_J(x)$ by $(1 + x)/2$ is a nonnegative
3-term combination of $P_{J-1}(x), P_J(x), P_{J+1}(x)$. -/
lemma half_one_add_mul_legendreP (J : ℕ) (x : ℝ) :
    ((1 + x) / 2) * legendreP J x =
      (if J = 0 then 0 else ((J : ℝ) / (2 * (2 * (J : ℝ) + 1))) * legendreP (J - 1) x) +
      (1 / 2 : ℝ) * legendreP J x +
      (((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 1))) * legendreP (J + 1) x := by
  cases J with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_add, legendreP, gegenbauerP]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec := legendreP_rec k x
    have hden : (2 * (((k : ℝ) + 1) : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hden]
    linarith

/-- Exact recurrence for the Bernstein–Legendre coefficients $c(N + 1, J)$ from $c(N, \cdot)$. -/
lemma bernsteinLegendreCoeff_step (N J : ℕ) (hJ : J ≤ N + 1) :
    bernsteinLegendreCoeff (N + 1) J =
      (if J = 0 then 0
        else ((J : ℝ) / (2 * (2 * (J : ℝ) - 1))) * bernsteinLegendreCoeff N (J - 1)) +
      (1 / 2 : ℝ) * bernsteinLegendreCoeff N J +
      (((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 3))) * bernsteinLegendreCoeff N (J + 1) := by
  cases J with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_zero]
    rw [bernsteinLegendreCoeff_zero (N + 1), bernsteinLegendreCoeff_zero N]
    cases N with
    | zero =>
      rw [bernsteinLegendreCoeff_of_gt (by omega)]
      norm_num
    | succ M =>
      unfold bernsteinLegendreCoeff
      simp only [show 1 ≤ M + 1 by omega, ↓reduceIte]
      have h1 : M + 1 - 1 = M := by omega
      have h2 : M + 1 + 1 + 1 = (M + 1) + 2 := by omega
      rw [h1, h2]
      have hf1 : (Nat.factorial (M + 1) : ℝ) = ((M : ℝ) + 1) * (Nat.factorial M : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf2 : (Nat.factorial ((M + 1) + 2) : ℝ) =
          ((M : ℝ) + 3) * ((M : ℝ) + 2) * (Nat.factorial (M + 1) : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hf2, hf1]
      have hfacM : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
      have hM2 : ((M : ℝ) + 2) ≠ 0 := by positivity
      have hM3 : ((M : ℝ) + 3) ≠ 0 := by positivity
      push_cast
      field_simp [hfacM, hM1, hM2, hM3]
      ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hkN : k ≤ N := by omega
    have hLHS : bernsteinLegendreCoeff (N + 1) (k + 1) =
        ((2 * ((k : ℝ) + 1) + 1) * ((Nat.factorial (N + 1) : ℝ) ^ 2)) /
          ((Nat.factorial (N - k) : ℝ) * (Nat.factorial (N + k + 3) : ℝ)) := by
      unfold bernsteinLegendreCoeff
      simp only [hJ, ↓reduceIte]
      have ha : N + 1 - (k + 1) = N - k := by omega
      have hb : N + 1 + (k + 1) + 1 = N + k + 3 := by omega
      rw [ha, hb]; push_cast; rfl
    have hT1 : bernsteinLegendreCoeff N k =
        ((2 * (k : ℝ) + 1) * ((Nat.factorial N : ℝ) ^ 2)) /
          ((Nat.factorial (N - k) : ℝ) * (Nat.factorial (N + k + 1) : ℝ)) := by
      unfold bernsteinLegendreCoeff; simp only [hkN, ↓reduceIte]
    rw [hLHS, hT1]
    have hfacN_succ : (Nat.factorial (N + 1) : ℝ) = ((N : ℝ) + 1) * (Nat.factorial N : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_add3 : (Nat.factorial (N + k + 3) : ℝ) =
        ((N : ℝ) + (k : ℝ) + 3) * ((N : ℝ) + (k : ℝ) + 2) * (Nat.factorial (N + k + 1) : ℝ) := by
      have ha : N + k + 3 = (N + k + 2) + 1 := by omega
      have hb : N + k + 2 = (N + k + 1) + 1 := by omega
      rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]; push_cast; ring
    have hfacN_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hfacNk_ne : (Nat.factorial (N - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacAdd1_ne : (Nat.factorial (N + k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2k5 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
    have hNk2 : ((N : ℝ) + (k : ℝ) + 2) ≠ 0 := by positivity
    have hNk3 : ((N : ℝ) + (k : ℝ) + 3) ≠ 0 := by positivity
    have h2k1_rw : 2 * (((k + 1 : ℕ) : ℝ)) - 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
    have h2k5_rw : 2 * (((k + 1 : ℕ) : ℝ)) + 3 = 2 * (k : ℝ) + 5 := by push_cast; ring
    rw [h2k1_rw, h2k5_rw]
    by_cases hk_eq_N : k = N
    · -- Case J = N + 1: terms 2 and 3 vanish!
      subst hk_eq_N
      rw [bernsteinLegendreCoeff_of_gt (by omega), bernsteinLegendreCoeff_of_gt (by omega)]
      rw [hfacN_succ, hfac_add3]
      push_cast
      field_simp [hfacN_ne, hfacNk_ne, hfacAdd1_ne, h2k1, hNk2, hNk3]
      ring
    · have hk1_le : k + 1 ≤ N := by omega
      have hT2 : bernsteinLegendreCoeff N (k + 1) =
          ((2 * ((k : ℝ) + 1) + 1) * ((Nat.factorial N : ℝ) ^ 2)) /
            ((Nat.factorial (N - (k + 1)) : ℝ) * (Nat.factorial (N + k + 2) : ℝ)) := by
        unfold bernsteinLegendreCoeff
        simp only [hk1_le, ↓reduceIte]
        have hb : N + (k + 1) + 1 = N + k + 2 := by omega
        rw [hb]; push_cast; rfl
      have hfac_sub1 : (Nat.factorial (N - k) : ℝ) =
          ((N : ℝ) - (k : ℝ)) * (Nat.factorial (N - (k + 1)) : ℝ) := by
        have ha : N - k = (N - (k + 1)) + 1 := by omega
        rw [ha, Nat.factorial_succ]
        have hcast : ((N - (k + 1) : ℕ) : ℝ) + 1 = (N : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub hk1_le]; push_cast; ring
        push_cast; rw [hcast]
      have hfac_add2 : (Nat.factorial (N + k + 2) : ℝ) =
          ((N : ℝ) + (k : ℝ) + 2) * (Nat.factorial (N + k + 1) : ℝ) := by
        have ha : N + k + 2 = (N + k + 1) + 1 := by omega
        rw [ha, Nat.factorial_succ]; push_cast; ring
      have hfacSub1_ne : (Nat.factorial (N - (k + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hNmk_ne : ((N : ℝ) - (k : ℝ)) ≠ 0 := by
        have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      by_cases hk1_eq_N : k + 1 = N
      · -- Case J = N: term 3 vanishes!
        rw [hT2, bernsteinLegendreCoeff_of_gt (by omega)]
        rw [hfacN_succ, hfac_add3, hfac_add2, hfac_sub1]
        have hN_eq : (N : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk1_eq_N.symm
        push_cast
        field_simp [hfacN_ne, hfacSub1_ne, hfacAdd1_ne, h2k1, hNk2, hNk3, hNmk_ne]
        rw [hN_eq]
        ring
      · -- Generic case 1 ≤ J < N: all three terms present!
        have hk2_le : k + 2 ≤ N := by omega
        have hT3 : bernsteinLegendreCoeff N (k + 2) =
            ((2 * ((k : ℝ) + 2) + 1) * ((Nat.factorial N : ℝ) ^ 2)) /
              ((Nat.factorial (N - (k + 2)) : ℝ) * (Nat.factorial (N + k + 3) : ℝ)) := by
          unfold bernsteinLegendreCoeff
          simp only [hk2_le, ↓reduceIte]
          have hb : N + (k + 2) + 1 = N + k + 3 := by omega
          rw [hb]; push_cast; rfl
        have hfac_sub2 : (Nat.factorial (N - (k + 1)) : ℝ) =
            ((N : ℝ) - (k : ℝ) - 1) * (Nat.factorial (N - (k + 2)) : ℝ) := by
          have ha : N - (k + 1) = (N - (k + 2)) + 1 := by omega
          rw [ha, Nat.factorial_succ]
          have hcast : ((N - (k + 2) : ℕ) : ℝ) + 1 = (N : ℝ) - (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk2_le]; push_cast; ring
          push_cast; rw [hcast]
        have hfacSub2_ne : (Nat.factorial (N - (k + 2)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hNmk1_ne : ((N : ℝ) - (k : ℝ) - 1) ≠ 0 := by
          have : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
          push_cast at this; linarith
        rw [hT2, hT3, hfacN_succ, hfac_add3, hfac_add2, hfac_sub1, hfac_sub2]
        push_cast
        field_simp [hfacN_ne, hfacSub2_ne, hfacAdd1_ne, h2k1, h2k5, hNk2, hNk3, hNmk_ne, hNmk1_ne]
        ring

/-- **Exact Bernstein–Legendre Identity (ALL $N \in \mathbb{N}$, ALL $x \in \mathbb{R}$)**:
$$\left(\frac{1 + x}{2}\right)^N = \sum_{J=0}^N c(N, J)\,P_J(x).$$ -/
theorem half_one_add_pow_eq_sum_legendreP (N : ℕ) (x : ℝ) :
    ((1 + x) / 2) ^ N =
      ∑ J ∈ Finset.range (N + 1), bernsteinLegendreCoeff N J * legendreP J x := by
  induction N with
  | zero =>
    simp [bernsteinLegendreCoeff_zero, legendreP, gegenbauerP]
  | succ N ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hsplit :
        ∑ J ∈ Finset.range (N + 1), ((1 + x) / 2) * (bernsteinLegendreCoeff N J * legendreP J x) =
        (∑ J ∈ Finset.range (N + 1),
          (if J = 0 then 0
            else bernsteinLegendreCoeff N J * ((J : ℝ) / (2 * (2 * (J : ℝ) + 1))) *
              legendreP (J - 1) x)) +
        (∑ J ∈ Finset.range (N + 1),
          (1 / 2 : ℝ) * bernsteinLegendreCoeff N J * legendreP J x) +
        (∑ J ∈ Finset.range (N + 1),
          bernsteinLegendreCoeff N J * (((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 1))) *
            legendreP (J + 1) x) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hm := half_one_add_mul_legendreP J x
      have h1 : ((1 + x) / 2) * (bernsteinLegendreCoeff N J * legendreP J x) =
          bernsteinLegendreCoeff N J * (((1 + x) / 2) * legendreP J x) := by ring
      rw [h1, hm]
      split_ifs <;> ring
    rw [hsplit]
    -- Reindex all three sums onto Finset.range (N + 2)!
    have hS1 :
        ∑ J ∈ Finset.range (N + 1),
          (if J = 0 then 0
            else bernsteinLegendreCoeff N J * ((J : ℝ) / (2 * (2 * (J : ℝ) + 1))) *
              legendreP (J - 1) x) =
        ∑ J ∈ Finset.range (N + 2),
          ((((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 3))) * bernsteinLegendreCoeff N (J + 1)) *
            legendreP J x := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hpad :
          ∑ J ∈ Finset.range (N + 2),
            ((((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 3))) * bernsteinLegendreCoeff N (J + 1)) *
              legendreP J x =
          ∑ J ∈ Finset.range N,
            ((((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 3))) * bernsteinLegendreCoeff N (J + 1)) *
              legendreP J x := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
            bernsteinLegendreCoeff_of_gt (by omega), bernsteinLegendreCoeff_of_gt (by omega)]
        simp
      rw [hpad]
      refine Finset.sum_congr rfl fun J _ => ?_
      push_cast; ring
    have hS2 :
        ∑ J ∈ Finset.range (N + 1),
          (1 / 2 : ℝ) * bernsteinLegendreCoeff N J * legendreP J x =
        ∑ J ∈ Finset.range (N + 2),
          ((1 / 2 : ℝ) * bernsteinLegendreCoeff N J) * legendreP J x := by
      symm
      rw [Finset.sum_range_succ, bernsteinLegendreCoeff_of_gt (by omega)]
      simp
    have hS3 :
        ∑ J ∈ Finset.range (N + 1),
          bernsteinLegendreCoeff N J * (((J : ℝ) + 1) / (2 * (2 * (J : ℝ) + 1))) *
            legendreP (J + 1) x =
        ∑ J ∈ Finset.range (N + 2),
          (if J = 0 then 0
            else ((J : ℝ) / (2 * (2 * (J : ℝ) - 1))) * bernsteinLegendreCoeff N (J - 1)) *
            legendreP J x := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun J _ => ?_
      push_cast; ring
    rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJle : J ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
    rw [bernsteinLegendreCoeff_step N J hJle]
    ring

/-- The Bernstein–Legendre weights form a probability distribution on $\{0, \dots, N\}$:
$$\sum_{J=0}^N c(N, J) = 1.$$ -/
theorem sum_bernsteinLegendreCoeff (N : ℕ) :
    ∑ J ∈ Finset.range (N + 1), bernsteinLegendreCoeff N J = 1 := by
  have h := half_one_add_pow_eq_sum_legendreP N 1
  simp only [show ((1 + (1 : ℝ)) / 2) = 1 by norm_num, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [show legendreP J 1 = 1 from gegenbauerP_eval_one (by decide : 4 ≤ 4) J, mul_one]

/-- Helper factorial upper bound: $(N + k)! \le N! \cdot (N + k)^k$. -/
private lemma factorial_add_le (N k : ℕ) :
    (Nat.factorial (N + k) : ℝ) ≤ (Nat.factorial N : ℝ) * ((N : ℝ) + (k : ℝ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : N + (k + 1) = (N + k) + 1 := by omega
    rw [ha, Nat.factorial_succ]
    push_cast
    have hpow : ((N : ℝ) + (k : ℝ)) ^ k ≤ ((N : ℝ) + ((k : ℝ) + 1)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have hfac : (0 : ℝ) ≤ (Nat.factorial N : ℝ) := Nat.cast_nonneg _
    have h1 : (Nat.factorial (N + k) : ℝ) ≤
        (Nat.factorial N : ℝ) * ((N : ℝ) + ((k : ℝ) + 1)) ^ k :=
      le_trans ih (mul_le_mul_of_nonneg_left hpow hfac)
    calc (((N : ℝ) + (k : ℝ)) + 1) * (Nat.factorial (N + k) : ℝ)
        ≤ (((N : ℝ) + (k : ℝ)) + 1) * ((Nat.factorial N : ℝ) * ((N : ℝ) + ((k : ℝ) + 1)) ^ k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Nat.factorial N : ℝ) * (((N : ℝ) + ((k : ℝ) + 1)) ^ (k + 1)) := by
          rw [pow_succ]; ring

/-- Polynomial lower bound for EVERY fixed spin $J \le N$:
$$\frac{1}{(N + J + 1)^{J + 1}} \le c(N, J).$$ -/
lemma bernsteinLegendreCoeff_poly_lower {N J : ℕ} (hJ : J ≤ N) :
    1 / ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) ≤ bernsteinLegendreCoeff N J := by
  unfold bernsteinLegendreCoeff
  simp only [hJ, ↓reduceIte]
  have hfac_sub : (Nat.factorial (N - J) : ℝ) ≤ (Nat.factorial N : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le N J))
  have hfac_add : (Nat.factorial (N + J + 1) : ℝ) ≤
      (Nat.factorial N : ℝ) * ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) := by
    have h := factorial_add_le N (J + 1)
    have ha : N + (J + 1) = N + J + 1 := by omega
    rw [ha] at h
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hden_pos : (0 : ℝ) < (Nat.factorial (N - J) : ℝ) * (Nat.factorial (N + J + 1) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hpow_pos : (0 : ℝ) < ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) := by positivity
  rw [div_le_div_iff₀ hpow_pos hden_pos]
  have hprod : (Nat.factorial (N - J) : ℝ) * (Nat.factorial (N + J + 1) : ℝ) ≤
      ((Nat.factorial N : ℝ) ^ 2) * ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) := by
    calc (Nat.factorial (N - J) : ℝ) * (Nat.factorial (N + J + 1) : ℝ)
        ≤ (Nat.factorial N : ℝ) * ((Nat.factorial N : ℝ) * ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1)) :=
          mul_le_mul hfac_sub hfac_add (Nat.cast_nonneg _) (le_of_lt hfacN_pos)
      _ = ((Nat.factorial N : ℝ) ^ 2) * ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) := by ring
  have h2J1 : (1 : ℝ) ≤ 2 * (J : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have hnum : ((Nat.factorial N : ℝ) ^ 2) * ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) ≤
      (2 * (J : ℝ) + 1) * ((Nat.factorial N : ℝ) ^ 2) * ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) := by
    nlinarith [sq_nonneg (Nat.factorial N : ℝ), hpow_pos]
  linarith

/-- Sharp small-spin lower bound for $J \le N$:
$$\frac{2J + 1}{N + 1}\left(1 - \frac{J(J + 1)}{N + 1}\right) \le c(N, J).$$ -/
lemma bernsteinLegendreCoeff_small_J_lower (N J : ℕ) (hJ : J ≤ N) :
    ((2 * (J : ℝ) + 1) / ((N : ℝ) + 1)) * (1 - (J : ℝ) * ((J : ℝ) + 1) / ((N : ℝ) + 1)) ≤
      bernsteinLegendreCoeff N J := by
  suffices hbase : ∀ j : ℕ, j ≤ N →
      (1 / ((N : ℝ) + 1)) * (1 - (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1)) ≤
        ((Nat.factorial N : ℝ) ^ 2) /
          ((Nat.factorial (N - j) : ℝ) * (Nat.factorial (N + j + 1) : ℝ)) by
    unfold bernsteinLegendreCoeff
    simp only [hJ, ↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_left (hbase J hJ)
      (show (0 : ℝ) ≤ 2 * (J : ℝ) + 1 by positivity)
    calc ((2 * (J : ℝ) + 1) / ((N : ℝ) + 1)) * (1 - (J : ℝ) * ((J : ℝ) + 1) / ((N : ℝ) + 1))
        = (2 * (J : ℝ) + 1) * ((1 / ((N : ℝ) + 1)) * (1 - (J : ℝ) * ((J : ℝ) + 1) / ((N : ℝ) + 1))) := by ring
      _ ≤ (2 * (J : ℝ) + 1) * (((Nat.factorial N : ℝ) ^ 2) /
            ((Nat.factorial (N - J) : ℝ) * (Nat.factorial (N + J + 1) : ℝ))) := hmul
      _ = ((2 * (J : ℝ) + 1) * ((Nat.factorial N : ℝ) ^ 2)) /
            ((Nat.factorial (N - J) : ℝ) * (Nat.factorial (N + J + 1) : ℝ)) := by ring
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, mul_one, Nat.sub_zero, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hfacN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hfacN, hN1]
  | succ j ih =>
    intro hj1
    have hj : j ≤ N := by omega
    have hih := ih hj
    -- Express g(j+1) = g(j) * ((N - j) / (N + j + 2))
    have hstep :
        ((Nat.factorial N : ℝ) ^ 2) /
          ((Nat.factorial (N - (j + 1)) : ℝ) * (Nat.factorial (N + (j + 1) + 1) : ℝ)) =
        (((Nat.factorial N : ℝ) ^ 2) /
          ((Nat.factorial (N - j) : ℝ) * (Nat.factorial (N + j + 1) : ℝ))) *
        (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + (j : ℝ) + 2)) := by
      have hsub : (Nat.factorial (N - j) : ℝ) =
          ((N : ℝ) - (j : ℝ)) * (Nat.factorial (N - (j + 1)) : ℝ) := by
        have ha : N - j = (N - (j + 1)) + 1 := by omega
        rw [ha, Nat.factorial_succ]
        have hc : ((N - (j + 1) : ℕ) : ℝ) + 1 = (N : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hj1]; push_cast; ring
        push_cast; rw [hc]
      have hadd : (Nat.factorial (N + (j + 1) + 1) : ℝ) =
          ((N : ℝ) + (j : ℝ) + 2) * (Nat.factorial (N + j + 1) : ℝ) := by
        have ha : N + (j + 1) + 1 = (N + j + 1) + 1 := by omega
        rw [ha, Nat.factorial_succ]; push_cast; ring
      rw [hsub, hadd]
      have h1 : (Nat.factorial (N - (j + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (Nat.factorial (N + j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : ((N : ℝ) - (j : ℝ)) ≠ 0 := by
        have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have h4 : ((N : ℝ) + (j : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
    rw [hstep]
    have hfac_ratio_nn : 0 ≤ ((N : ℝ) - (j : ℝ)) / ((N : ℝ) + (j : ℝ) + 2) := by
      have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
      exact div_nonneg (by linarith) (by positivity)
    have hratio_ge : 1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + 1) ≤
        ((N : ℝ) - (j : ℝ)) / ((N : ℝ) + (j : ℝ) + 2) := by
      have h1 : ((N : ℝ) - (j : ℝ)) / ((N : ℝ) + (j : ℝ) + 2) =
          1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + (j : ℝ) + 2) := by
        have hne : ((N : ℝ) + (j : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [h1]
      have hle : (2 * (j : ℝ) + 2) / ((N : ℝ) + (j : ℝ) + 2) ≤ (2 * (j : ℝ) + 2) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    have hrhs_nn : 0 ≤ (((Nat.factorial N : ℝ) ^ 2) /
        ((Nat.factorial (N - j) : ℝ) * (Nat.factorial (N + j + 1) : ℝ))) *
        (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + (j : ℝ) + 2)) := by
      have h1 : 0 ≤ ((Nat.factorial N : ℝ) ^ 2) /
          ((Nat.factorial (N - j) : ℝ) * (Nat.factorial (N + j + 1) : ℝ)) := by positivity
      exact mul_nonneg h1 hfac_ratio_nn
    by_cases hneg : 1 - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1) ≤ 0
    · push_cast
      have hleft_le : (1 / ((N : ℝ) + 1)) * (1 - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    · push Not at hneg
      have ha_nn : 0 ≤ (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
      have hb_nn : 0 ≤ (2 * (j : ℝ) + 2) / ((N : ℝ) + 1) := by positivity
      have h1ma_nn : 0 ≤ 1 - (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1) := by
        have hsum : (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1) + (2 * (j : ℝ) + 2) / ((N : ℝ) + 1) =
            ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1) := by ring
        linarith
      have h1mb_nn : 0 ≤ 1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + 1) := by
        have hsum : (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1) + (2 * (j : ℝ) + 2) / ((N : ℝ) + 1) =
            ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1) := by ring
        linarith
      have hbern : 1 - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1) ≤
          (1 - (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1)) * (1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + 1)) := by
        have hid : (1 - (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1)) * (1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + 1)) -
            (1 - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1)) =
            ((j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1)) * ((2 * (j : ℝ) + 2) / ((N : ℝ) + 1)) := by ring
        nlinarith
      push_cast
      calc (1 / ((N : ℝ) + 1)) * (1 - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1) / ((N : ℝ) + 1))
          ≤ (1 / ((N : ℝ) + 1)) * ((1 - (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1)) *
              (1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = ((1 / ((N : ℝ) + 1)) * (1 - (j : ℝ) * ((j : ℝ) + 1) / ((N : ℝ) + 1))) *
              (1 - (2 * (j : ℝ) + 2) / ((N : ℝ) + 1)) := by ring
        _ ≤ (((Nat.factorial N : ℝ) ^ 2) /
              ((Nat.factorial (N - j) : ℝ) * (Nat.factorial (N + j + 1) : ℝ))) *
              (((N : ℝ) - (j : ℝ)) / ((N : ℝ) + (j : ℝ) + 2)) :=
            mul_le_mul hih hratio_ge h1mb_nn (by positivity)

/-- Sum of odd integers: $\sum_{J=0}^k (2J + 1) = (k + 1)^2$. -/
private lemma sum_two_mul_add_one (k : ℕ) :
    ∑ J ∈ Finset.range (k + 1), (2 * (J : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

/-- Collective weight of low spins $J \le k$ at degree $N = 4 R k^2$:
$$\frac{1}{10 R} \le \sum_{J=0}^k c(4 R k^2, J) \qquad (\forall R \ge 1,\; k \ge 1).$$ -/
lemma sum_bernsteinLegendreCoeff_small_J {R k : ℕ} (hR : 1 ≤ R) (hk : 1 ≤ k) :
    1 / (10 * (R : ℝ)) ≤
      ∑ J ∈ Finset.range (k + 1), bernsteinLegendreCoeff (4 * R * k ^ 2) J := by
  set N : ℕ := 4 * R * k ^ 2
  have hR_pos : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hterm : ∀ J ∈ Finset.range (k + 1),
      (2 * (J : ℝ) + 1) / (2 * ((N : ℝ) + 1)) ≤ bernsteinLegendreCoeff N J := by
    intro J hJ
    have hJk : J ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
    have hJN : J ≤ N := by
      have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      have : k ≤ 4 * R * k ^ 2 := by nlinarith
      omega
    have hlow := bernsteinLegendreCoeff_small_J_lower N J hJN
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (J : ℝ) * ((J : ℝ) + 1) / ((N : ℝ) + 1) := by
      have hJ_le_k : (J : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hJk
      have hJJ : (J : ℝ) * ((J : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      have hN_cast : (N : ℝ) = 4 * (R : ℝ) * (k : ℝ) ^ 2 := by unfold N; push_cast; ring
      have hdiv : (J : ℝ) * ((J : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [hN_cast]; nlinarith
      linarith
    have h2J1_nn : (0 : ℝ) ≤ (2 * (J : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
    calc (2 * (J : ℝ) + 1) / (2 * ((N : ℝ) + 1))
        = ((2 * (J : ℝ) + 1) / ((N : ℝ) + 1)) * (1 / 2) := by
            rw [div_mul_div_comm]; ring
      _ ≤ ((2 * (J : ℝ) + 1) / ((N : ℝ) + 1)) * (1 - (J : ℝ) * ((J : ℝ) + 1) / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hhalf h2J1_nn
      _ ≤ bernsteinLegendreCoeff N J := hlow
  have hsum := Finset.sum_le_sum hterm
  have hsum_eval :
      ∑ J ∈ Finset.range (k + 1), (2 * (J : ℝ) + 1) / (2 * ((N : ℝ) + 1)) =
        ((k : ℝ) + 1) ^ 2 / (2 * ((N : ℝ) + 1)) := by
    rw [← Finset.sum_div, sum_two_mul_add_one]
  rw [hsum_eval] at hsum
  have h10 : 1 / (10 * (R : ℝ)) ≤ ((k : ℝ) + 1) ^ 2 / (2 * ((N : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hN_cast : (N : ℝ) = 4 * (R : ℝ) * (k : ℝ) ^ 2 := by unfold N; push_cast; ring
    rw [hN_cast]
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  exact le_trans h10 hsum

/-! ### Section 2: Elementary Legendre Derivative & Small-Angle Lower Bounds -/

/-- Exact uniform derivative bound $|P_J'(x)| \le \frac{J(J + 1)}{2}$ on $[-1, 1]$. -/
theorem abs_legendreP'_le (J : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |legendreP' J x| ≤ (J : ℝ) * ((J : ℝ) + 1) / 2 := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 => simp [legendreP']
    | 1 => simp [legendreP']
    | k + 2 =>
      change |(2 * (k : ℝ) + 3) * legendreP (k + 1) x + legendreP' k x| ≤
        (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) / 2)
      have hP := abs_legendreP_le_one (k + 1) hx1 hx2
      have hk := ih k (by omega)
      have htri := abs_add_le ((2 * (k : ℝ) + 3) * legendreP (k + 1) x) (legendreP' k x)
      have hmul : |(2 * (k : ℝ) + 3) * legendreP (k + 1) x| ≤ 2 * (k : ℝ) + 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 3)]
        nlinarith [abs_nonneg (legendreP (k + 1) x)]
      push_cast
      linarith

/-- Elementary small-angle lower bound for all spins $J \in \mathbb{N}$ and all $y \in [0, 1]$:
$$1 - J(J + 1)\,y \le P_J(1 - 2y).$$ -/
theorem legendreP_one_sub_two_ge (J : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - (J : ℝ) * ((J : ℝ) + 1) * y ≤ legendreP J (1 - 2 * y) := by
  have hle : 1 - 2 * y ≤ 1 := by linarith
  have hftc : ∫ t in (1 - 2 * y)..1, legendreP' J t =
      legendreP J 1 - legendreP J (1 - 2 * y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_legendreP J t)
      ((legendreP'_continuous J).intervalIntegrable _ _)
  have hP1 : legendreP J 1 = 1 := gegenbauerP_eval_one (by decide : 4 ≤ 4) J
  have hbound : ∫ t in (1 - 2 * y)..1, legendreP' J t ≤
      ∫ _ in (1 - 2 * y)..1, ((J : ℝ) * ((J : ℝ) + 1) / 2) := by
    refine intervalIntegral.integral_mono_on hle
      ((legendreP'_continuous J).intervalIntegrable _ _)
      intervalIntegrable_const (fun t ht => ?_)
    have ht1 : -1 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ 1 := ht.2
    exact le_trans (le_abs_self _) (abs_legendreP'_le J ht1 ht2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  rw [hftc, hP1] at hbound
  linarith

/-- Helper: a continuous nonnegative function on $[0, 1]$ with zero integral vanishes everywhere
on $[0, 1]$. -/
lemma continuousOn_eq_zero_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f p)
    (hint : ∫ p in (0 : ℝ)..1, f p = 0) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, f p = 0 := by
  intro p0 hp0
  by_contra hne
  have hpos : 0 < f p0 := lt_of_le_of_ne (hf_nn p0 hp0) (Ne.symm hne)
  have hcont_at := (Metric.continuousOn_iff.mp hf_cont) p0 hp0 (f p0 / 2) (half_pos hpos)
  rcases hcont_at with ⟨δ, hδ0, hδ⟩
  set a : ℝ := max 0 (p0 - δ / 2)
  set b : ℝ := min 1 (p0 + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    unfold a b
    have h1 : 0 < min 1 (p0 + δ / 2) := lt_min zero_lt_one (by linarith [hp0.1])
    have h2 : p0 - δ / 2 < min 1 (p0 + δ / 2) := lt_min (by linarith [hp0.2]) (by linarith)
    exact max_lt h1 h2
  have hf_sub : ∀ p ∈ Set.Icc a b, f p0 / 2 ≤ f p := by
    intro p hp
    have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hp.1, le_trans hp.2 hb1⟩
    have hdist : dist p p0 < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : p0 - δ / 2 ≤ p := le_trans (le_max_right _ _) hp.1
      have h2 : p ≤ p0 + δ / 2 := le_trans hp.2 (min_le_right _ _)
      constructor <;> linarith
    have hfd := hδ p hp_icc hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith
  have hi_0a : IntervalIntegrable f volume 0 a :=
    (hf_cont.mono (by
      rw [Set.uIcc_of_le ha0]; intro t ht; exact ⟨ht.1, le_trans ht.2 (le_trans (le_of_lt hab) hb1)⟩)).intervalIntegrable
  have hi_ab : IntervalIntegrable f volume a b :=
    (hf_cont.mono (by
      rw [Set.uIcc_of_le (le_of_lt hab)]; intro t ht; exact ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩)).intervalIntegrable
  have hi_b1 : IntervalIntegrable f volume b 1 :=
    (hf_cont.mono (by
      rw [Set.uIcc_of_le hb1]; intro t ht; exact ⟨le_trans (le_trans ha0 (le_of_lt hab)) ht.1, ht.2⟩)).intervalIntegrable
  have hsplit : ∫ p in (0 : ℝ)..1, f p =
      (∫ p in (0 : ℝ)..a, f p) + (∫ p in a..b, f p) + (∫ p in b..1, f p) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab,
        intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_b1]
  have h1_nn : 0 ≤ ∫ p in (0 : ℝ)..a, f p :=
    intervalIntegral.integral_nonneg ha0 (fun t ht => hf_nn t ⟨ht.1, le_trans ht.2 (le_trans (le_of_lt hab) hb1)⟩)
  have h3_nn : 0 ≤ ∫ p in b..1, f p :=
    intervalIntegral.integral_nonneg hb1 (fun t ht => hf_nn t ⟨le_trans (le_trans ha0 (le_of_lt hab)) ht.1, ht.2⟩)
  have h2_pos : 0 < ∫ p in a..b, f p := by
    have hle := intervalIntegral.integral_mono_on (le_of_lt hab) intervalIntegrable_const hi_ab hf_sub
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hpos_rhs : 0 < (b - a) * (f p0 / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
    linarith
  linarith

/-! ### Section 3: Arbitrary-Sign Single-Mass 4D Hard-Cutoff No-Go Theorems -/

/-- Helper: interval integral distributes over finite sums of interval-integrable functions. -/
private lemma integral_finset_sum_nogo {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have ht : ∀ j ∈ t, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
      clear ih h1 hf hi
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j u hj ihu =>
        have hji : IntervalIntegrable (f j) volume a b := ht j (Finset.mem_insert_self j u)
        have hui := ihu (fun k hk => ht k (Finset.mem_insert_of_mem hk))
        have heq : (fun x => ∑ k ∈ insert j u, f k x) = fun x => f j x + ∑ k ∈ u, f k x := by
          ext x; exact Finset.sum_insert hj
        rw [heq]; exact hji.add hui
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi, ih ht]

/-- Elementary limit: for any fixed $J \in \mathbb{N}$ and any $r \in [0, 1)$,
$(N + J + 1)^{J + 1} r^N \to 0$ as $N \to \infty$. -/
private lemma tendsto_poly_mul_pow_zero (J : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) * r ^ N) atTop (nhds 0) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hne : N ≠ 0 := by omega
    simp [zero_pow hne]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    set α : ℝ := -Real.log r
    have hα_pos : 0 < α := by
      unfold α
      have : Real.log r < 0 := Real.log_neg hr_pos hr1
      linarith
    set C : ℝ := (2 : ℝ) ^ (J + 1) * (Nat.factorial (J + 2) : ℝ) / α ^ (J + 2)
    have hC_nn : 0 ≤ C := by unfold C; positivity
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
      (show Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (nhds 0) from
        tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [Filter.eventually_ge_atTop (J + 1)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_exp : r ^ N = Real.exp (-(α * (N : ℝ))) := by
      have h1 : r = Real.exp (-α) := by unfold α; rw [neg_neg, Real.exp_log hr_pos]
      conv_lhs => rw [h1]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_le : Real.exp (-(α * (N : ℝ))) ≤
        (Nat.factorial (J + 2) : ℝ) / (α * (N : ℝ)) ^ (J + 2) := by
      have h := Real.pow_div_factorial_le_exp (α * (N : ℝ)) (by positivity) (J + 2)
      rw [Real.exp_neg]
      have hpos1 : 0 < Real.exp (α * (N : ℝ)) := Real.exp_pos _
      have hpos2 : 0 < (α * (N : ℝ)) ^ (J + 2) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial (J + 2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
      rw [div_le_iff₀ hfac_pos] at h
      linarith
    have hbase : (N : ℝ) + (J : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : ((J + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      push_cast at this; linarith
    have hpow_le : ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) ≤ (2 * (N : ℝ)) ^ (J + 1) :=
      pow_le_pow_left₀ (by positivity) hbase (J + 1)
    rw [hr_exp]
    calc ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) * Real.exp (-(α * (N : ℝ)))
        ≤ (2 * (N : ℝ)) ^ (J + 1) * ((Nat.factorial (J + 2) : ℝ) / (α * (N : ℝ)) ^ (J + 2)) :=
          mul_le_mul hpow_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = C / (N : ℝ) := by
          unfold C
          rw [mul_pow, mul_pow, pow_succ (N : ℝ) (J + 1)]
          have h1 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
          have h2 : α ^ (J + 2) ≠ 0 := pow_ne_zero (J + 2) (ne_of_gt hα_pos)
          field_simp [h1, h2]

/-- Every monomial $x^n$ is a finite linear combination of Legendre polynomials
$P_0(x), \dots, P_n(x)$. -/
lemma pow_eq_sum_legendreP (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ, ∀ x : ℝ, x ^ n = ∑ j : Fin (n + 1), c j * legendreP j.1 x := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun x => ?_⟩
    rw [Fin.sum_univ_one]
    simp [legendreP, gegenbauerP]
  | succ n ih =>
    rcases ih with ⟨c, hc⟩
    have hx_mul : ∀ j : ℕ, ∀ x : ℝ,
        x * legendreP j x =
          (if j = 0 then 0 else ((j : ℝ) / (2 * (j : ℝ) + 1)) * legendreP (j - 1) x) +
          (((j : ℝ) + 1) / (2 * (j : ℝ) + 1)) * legendreP (j + 1) x := by
      intro j x
      have h := half_one_add_mul_legendreP j x
      have hden : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      split_ifs at h ⊢
      · field_simp [hden] at h ⊢; linarith
      · field_simp [hden] at h ⊢; linarith
    -- Build the new coefficient vector d : Fin (n + 2) → ℝ
    let d : Fin (n + 2) → ℝ := fun k =>
      (if h1 : k.1 + 1 < n + 1 then
        c ⟨k.1 + 1, h1⟩ * (((k.1 : ℝ) + 1) / (2 * ((k.1 : ℝ) + 1) + 1)) else 0) +
      (if h2 : 0 < k.1 then
        c ⟨k.1 - 1, by omega⟩ * ((k.1 : ℝ) / (2 * ((k.1 : ℝ) - 1) + 1)) else 0)
    refine ⟨d, fun x => ?_⟩
    rw [pow_succ', hc x, Finset.mul_sum]
    have hsplit :
        ∑ j : Fin (n + 1), x * (c j * legendreP j.1 x) =
        (∑ j : Fin (n + 1),
          (if j.1 = 0 then 0
            else c j * ((j.1 : ℝ) / (2 * (j.1 : ℝ) + 1)) * legendreP (j.1 - 1) x)) +
        (∑ j : Fin (n + 1),
          c j * (((j.1 : ℝ) + 1) / (2 * (j.1 : ℝ) + 1)) * legendreP (j.1 + 1) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := hx_mul j.1 x
      have h1 : x * (c j * legendreP j.1 x) = c j * (x * legendreP j.1 x) := by ring
      rw [h1, hm]
      split_ifs <;> ring
    rw [hsplit]
    dsimp only [d]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · -- Match shifted-down sum
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      symm
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, show ¬ (n + 1 + 1 < n + 1) by omega, ↓reduceDIte, zero_mul, add_zero,
        Fin.val_castSucc, show ¬ (n + 1 < n + 1) by omega]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : j.1 + 1 < n + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have heq : (⟨j.1 + 1, hlt⟩ : Fin (n + 1)) = j.succ := Fin.ext rfl
      rw [heq]; push_cast; ring
    · -- Match shifted-up sum
      symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring

/-- Completeness of Legendre polynomials on $[0, 1]$ under $x = 1 - 2 p^2 / m^2$:
if a continuous (possibly signed!) weight $\psi$ on $[0, 1]$ is orthogonal to every
$P_J(1 - 2 p^2 / m^2)$, then $\psi(p) = 0$ identically on $[0, 1]$. -/
theorem eq_zero_of_legendre_orthog {ψ : ℝ → ℝ} {m2 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1)) (hm2 : 0 < m2)
    (horth : ∀ J : ℕ, ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2) = 0) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 := by
  -- Step 1: Orthogonality to every polynomial in x = 1 - 2 p^2 / m^2
  have hpoly_x : ∀ q : Polynomial ℝ,
      ∫ p in (0 : ℝ)..1, ψ p * q.eval (1 - 2 * p ^ 2 / m2) = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have h1 : IntervalIntegrable (fun p => ψ p * q₁.eval (1 - 2 * p ^ 2 / m2)) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ p * q₁.eval (1 - 2 * p ^ 2 / m2)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact hψ_cont.mul (q₁.continuous.comp (by fun_prop)).continuousOn
        exact hc.intervalIntegrable
      have h2 : IntervalIntegrable (fun p => ψ p * q₂.eval (1 - 2 * p ^ 2 / m2)) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ p * q₂.eval (1 - 2 * p ^ 2 / m2)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact hψ_cont.mul (q₂.continuous.comp (by fun_prop)).continuousOn
        exact hc.intervalIntegrable
      have hrew : (fun p => ψ p * (q₁ + q₂).eval (1 - 2 * p ^ 2 / m2)) =
          fun p => ψ p * q₁.eval (1 - 2 * p ^ 2 / m2) + ψ p * q₂.eval (1 - 2 * p ^ 2 / m2) := by
        ext p; simp only [Polynomial.eval_add]; ring
      rw [hrew, intervalIntegral.integral_add h1 h2, ih₁, ih₂, add_zero]
    | monomial n a =>
      rcases pow_eq_sum_legendreP n with ⟨c, hc⟩
      have hpt : ∀ p : ℝ,
          ψ p * (Polynomial.monomial n a).eval (1 - 2 * p ^ 2 / m2) =
          ∑ j : Fin (n + 1), (a * c j) * (ψ p * legendreP j.1 (1 - 2 * p ^ 2 / m2)) := by
        intro p
        rw [Polynomial.eval_monomial, hc (1 - 2 * p ^ 2 / m2), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hpt]
      rw [integral_finset_sum_nogo]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, horth j.1, mul_zero]
      · intro j _
        have hc_int : ContinuousOn
            (fun p => (a * c j) * (ψ p * legendreP j.1 (1 - 2 * p ^ 2 / m2))) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact continuousOn_const.mul (hψ_cont.mul
            ((gegenbauerP_continuous 4 j.1).comp (by fun_prop)).continuousOn)
        exact hc_int.intervalIntegrable
  -- Step 2: Orthogonality to every polynomial in p^2
  have hpoly_p2 : ∀ Q : Polynomial ℝ, ∫ p in (0 : ℝ)..1, ψ p * Q.eval (p ^ 2) = 0 := by
    intro Q
    let q : Polynomial ℝ := Q.comp (Polynomial.C (m2 / 2) * (1 - Polynomial.X))
    have hq_eval : ∀ p : ℝ, q.eval (1 - 2 * p ^ 2 / m2) = Q.eval (p ^ 2) := by
      intro p
      unfold q
      rw [Polynomial.eval_comp]
      congr 1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X]
      have hm_ne : m2 ≠ 0 := ne_of_gt hm2
      field_simp [hm_ne]; ring
    simp_rw [← hq_eval]
    exact hpoly_x q
  -- Step 3: Weierstrass approximation of f(u) = ψ(√u) on [0, 1] gives ∫_0^1 ψ(p)^2 dp = 0!
  have hf_cont : ContinuousOn (fun u : ℝ => ψ (Real.sqrt u)) (Set.Icc 0 1) := by
    refine hψ_cont.comp Real.continuous_sqrt.continuousOn ?_
    intro u hu
    exact ⟨Real.sqrt_nonneg u, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu.2⟩
  have hsq_zero : ∫ p in (0 : ℝ)..1, (ψ p) ^ 2 = 0 := by
    have hsq_nn : 0 ≤ ∫ p in (0 : ℝ)..1, (ψ p) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun p _ => sq_nonneg _)
    have hsq_le : ∀ ε : ℝ, 0 < ε →
        ∫ p in (0 : ℝ)..1, (ψ p) ^ 2 ≤ ε * (∫ p in (0 : ℝ)..1, |ψ p|) := by
      intro ε hε
      rcases exists_polynomial_near_of_continuousOn 0 1 (fun u => ψ (Real.sqrt u)) hf_cont ε hε with
        ⟨Q, hQ⟩
      have h1 : IntervalIntegrable (fun p => (ψ p) ^ 2) volume 0 1 := by
        have hc : ContinuousOn (fun p => (ψ p) ^ 2) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]; exact hψ_cont.pow 2
        exact hc.intervalIntegrable
      have h2 : IntervalIntegrable (fun p => ψ p * Q.eval (p ^ 2)) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ p * Q.eval (p ^ 2)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact hψ_cont.mul (Q.continuous.comp (continuous_pow 2)).continuousOn
        exact hc.intervalIntegrable
      have h3 : IntervalIntegrable (fun p => ε * |ψ p|) volume 0 1 := by
        have hc : ContinuousOn (fun p => ε * |ψ p|) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hψ_cont.abs
        exact hc.intervalIntegrable
      have hsub : ∫ p in (0 : ℝ)..1, (ψ p) ^ 2 =
          ∫ p in (0 : ℝ)..1, (ψ p * (ψ p - Q.eval (p ^ 2))) := by
        have hrew : (fun p => ψ p * (ψ p - Q.eval (p ^ 2))) =
            fun p => (ψ p) ^ 2 - ψ p * Q.eval (p ^ 2) := by ext p; ring
        rw [hrew, intervalIntegral.integral_sub h1 h2, hpoly_p2 Q, sub_zero]
      rw [hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one (h1.sub h2 |>.congr (fun p _ => by ring))
        h3 (fun p hp => ?_)
      have hp2 : p ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg p, by nlinarith [hp.1, hp.2]⟩
      have hnear := hQ (p ^ 2) hp2
      rw [Real.sqrt_sq hp.1] at hnear
      have habs : |ψ p - Q.eval (p ^ 2)| ≤ ε := by
        rw [abs_sub_comm]; exact le_of_lt hnear
      calc ψ p * (ψ p - Q.eval (p ^ 2))
          ≤ |ψ p * (ψ p - Q.eval (p ^ 2))| := le_abs_self _
        _ = |ψ p| * |ψ p - Q.eval (p ^ 2)| := abs_mul _ _
        _ ≤ |ψ p| * ε := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = ε * |ψ p| := mul_comm _ _
    by_contra hne
    have hpos : 0 < ∫ p in (0 : ℝ)..1, (ψ p) ^ 2 := lt_of_le_of_ne hsq_nn (Ne.symm hne)
    set M : ℝ := ∫ p in (0 : ℝ)..1, |ψ p|
    have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
    have h := hsq_le ((∫ p in (0 : ℝ)..1, (ψ p) ^ 2) / (2 * (M + 1))) (by positivity)
    have hlt : (∫ p in (0 : ℝ)..1, (ψ p) ^ 2) / (2 * (M + 1)) * M < ∫ p in (0 : ℝ)..1, (ψ p) ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsq_eq_zero := continuousOn_eq_zero_of_integral_eq_zero (hψ_cont.pow 2)
    (fun p _ => sq_nonneg _) hsq_zero
  intro p hp
  exact sq_eq_zero_iff.mp (hsq_eq_zero p hp)

/-- **ARBITRARY-SIGN SINGLE-MASS 4D HARD-CUTOFF NO-GO THEOREM** (`nogo_4d_hard_cutoff_legendre_signed`):
At ANY single fixed mass $m^2 \ge 1$ and for ANY continuous (possibly **signed**!) weight $\psi$
on $[0, 1]$ vanishing on $[0, \mu]$ ($0 < \mu \le 1$): if
$$\int_0^1 \psi(p)\,P_J\!\left(1 - \frac{2 p^2}{m^2}\right) dp \ge 0 \qquad (\forall J \in \mathbb{N}),$$
then $\psi(p) = 0$ identically on $[0, 1]$! -/
theorem nogo_4d_hard_cutoff_legendre_signed {ψ : ℝ → ℝ} {μ m2 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hm2 : 1 ≤ m2)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hpos : ∀ J : ℕ, 0 ≤ ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 := by
  have hm2_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  set r : ℝ := 1 - μ ^ 2 / m2
  have hr0 : 0 ≤ r := by
    unfold r
    have : μ ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by nlinarith)
    linarith
  have hr1 : r < 1 := by
    unfold r
    have : 0 < μ ^ 2 / m2 := div_pos (sq_pos_of_pos hμ0) hm2_pos
    linarith
  set M : ℝ := ∫ p in μ..1, |ψ p|
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg hμ1 (fun _ _ => abs_nonneg _)
  -- Prove a_J = 0 for EVERY spin J ∈ ℕ!
  have horth : ∀ J : ℕ, ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2) = 0 := by
    intro J
    set aJ : ℝ := ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)
    have haJ_nn : 0 ≤ aJ := hpos J
    have haJ_le : ∀ N : ℕ, J ≤ N → aJ ≤ ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) * r ^ N * M := by
      intro N hJN
      have hterm_le : bernsteinLegendreCoeff N J * aJ ≤
          ∑ k ∈ Finset.range (N + 1),
            bernsteinLegendreCoeff N k *
              (∫ p in (0 : ℝ)..1, ψ p * legendreP k (1 - 2 * p ^ 2 / m2)) := by
        refine Finset.single_le_sum (f := fun k => bernsteinLegendreCoeff N k *
            ∫ p in (0 : ℝ)..1, ψ p * legendreP k (1 - 2 * p ^ 2 / m2))
          (fun k _ => mul_nonneg (bernsteinLegendreCoeff_nonneg N k) (hpos k))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hJN))
      have hsum_eq :
          ∑ k ∈ Finset.range (N + 1),
            bernsteinLegendreCoeff N k *
              (∫ p in (0 : ℝ)..1, ψ p * legendreP k (1 - 2 * p ^ 2 / m2)) =
          ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ N := by
        have hrew : ∀ p : ℝ,
            ψ p * (1 - p ^ 2 / m2) ^ N =
            ∑ k ∈ Finset.range (N + 1),
              bernsteinLegendreCoeff N k * (ψ p * legendreP k (1 - 2 * p ^ 2 / m2)) := by
          intro p
          have hexp := half_one_add_pow_eq_sum_legendreP N (1 - 2 * p ^ 2 / m2)
          have h1 : (1 + (1 - 2 * p ^ 2 / m2)) / 2 = 1 - p ^ 2 / m2 := by ring
          rw [h1] at hexp
          rw [hexp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hrew]
        rw [integral_finset_sum_nogo]
        · refine Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm
        · intro k _
          have hc : ContinuousOn
              (fun p => bernsteinLegendreCoeff N k * (ψ p * legendreP k (1 - 2 * p ^ 2 / m2)))
              (Set.uIcc 0 1) := by
            rw [Set.uIcc_of_le zero_le_one]
            exact continuousOn_const.mul (hψ_cont.mul
              ((gegenbauerP_continuous 4 k).comp (by fun_prop)).continuousOn)
          exact hc.intervalIntegrable
      have hint_bound : ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ N ≤ r ^ N * M := by
        have hc_all : ContinuousOn (fun p : ℝ => ψ p * (1 - p ^ 2 / m2) ^ N) (Set.Icc 0 1) :=
          hψ_cont.mul ((by fun_prop : Continuous fun p : ℝ => (1 - p ^ 2 / m2) ^ N).continuousOn)
        have hi0 : IntervalIntegrable (fun p => ψ p * (1 - p ^ 2 / m2) ^ N) volume 0 μ :=
          (hc_all.mono (by
            rw [Set.uIcc_of_le (le_of_lt hμ0)]; intro t ht; exact ⟨ht.1, le_trans ht.2 hμ1⟩)).intervalIntegrable
        have hi1 : IntervalIntegrable (fun p => ψ p * (1 - p ^ 2 / m2) ^ N) volume μ 1 :=
          (hc_all.mono (by
            rw [Set.uIcc_of_le hμ1]; intro t ht; exact ⟨le_trans (le_of_lt hμ0) ht.1, ht.2⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
        have hzero : ∫ p in (0 : ℝ)..μ, ψ p * (1 - p ^ 2 / m2) ^ N = 0 := by
          have hcongr : ∫ p in (0 : ℝ)..μ, ψ p * (1 - p ^ 2 / m2) ^ N = ∫ _ in (0 : ℝ)..μ, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro p hp
            rw [Set.uIcc_of_le (le_of_lt hμ0)] at hp
            dsimp only
            rw [hvanish p hp, zero_mul]
          rw [hcongr, intervalIntegral.integral_zero]
        rw [hzero, zero_add]
        have hi_rhs : IntervalIntegrable (fun p => r ^ N * |ψ p|) volume μ 1 := by
          have hc : ContinuousOn (fun p => r ^ N * |ψ p|) (Set.uIcc μ 1) := by
            rw [Set.uIcc_of_le hμ1]
            exact continuousOn_const.mul ((hψ_cont.mono
              (show Set.Icc μ 1 ⊆ Set.Icc 0 1 from fun t ht => ⟨le_trans (le_of_lt hμ0) ht.1, ht.2⟩)).abs)
          exact hc.intervalIntegrable
        rw [show r ^ N * M = ∫ p in μ..1, r ^ N * |ψ p| from (intervalIntegral.integral_const_mul _ _).symm]
        refine intervalIntegral.integral_mono_on hμ1 hi1 hi_rhs (fun p hp => ?_)
        have hp_pow_nn : 0 ≤ 1 - p ^ 2 / m2 := by
          have : p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by nlinarith [hp.1, hp.2])
          linarith
        have hp_le_r : 1 - p ^ 2 / m2 ≤ r := by
          unfold r
          have : μ ^ 2 / m2 ≤ p ^ 2 / m2 := div_le_div_of_nonneg_right (by nlinarith [hp.1]) (le_of_lt hm2_pos)
          linarith
        have hpow_le : (1 - p ^ 2 / m2) ^ N ≤ r ^ N := pow_le_pow_left₀ hp_pow_nn hp_le_r N
        calc ψ p * (1 - p ^ 2 / m2) ^ N
            ≤ |ψ p * (1 - p ^ 2 / m2) ^ N| := le_abs_self _
          _ = |ψ p| * (1 - p ^ 2 / m2) ^ N := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hp_pow_nn N)]
          _ ≤ |ψ p| * r ^ N := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
          _ = r ^ N * |ψ p| := mul_comm _ _
      have hpoly := bernsteinLegendreCoeff_poly_lower hJN
      have hcomb : (1 / ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1)) * aJ ≤ r ^ N * M := by
        calc (1 / ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1)) * aJ
            ≤ bernsteinLegendreCoeff N J * aJ := mul_le_mul_of_nonneg_right hpoly haJ_nn
          _ ≤ r ^ N * M := by linarith
      have hpos_pow : (0 : ℝ) < ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hpos_pow)
      have hcancel : ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) *
          ((1 / ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1)) * aJ) = aJ := by
        field_simp [ne_of_gt hpos_pow]
      linarith
    have htend : Tendsto (fun N : ℕ => ((N : ℝ) + (J : ℝ) + 1) ^ (J + 1) * r ^ N * M) atTop (nhds 0) := by
      simpa [zero_mul] using (tendsto_poly_mul_pow_zero J hr0 hr1).mul_const M
    have haJ_le_zero : aJ ≤ 0 :=
      ge_of_tendsto htend ((Filter.eventually_ge_atTop J).mono fun N hN => haJ_le N hN)
    linarith
  exact eq_zero_of_legendre_orthog hψ_cont hm2_pos horth

/-- **ARBITRARY-SIGN SINGLE-MASS 4D GRAVITON-POLE KERNEL HARD-CUTOFF NO-GO**
(`nogo_4d_hard_cutoff_pole_kernel`):
At ANY single fixed mass $m^2 \ge 1$ and for ANY continuous (possibly **signed**!) weight $\psi$
on $[0, 1]$ vanishing on $[0, \mu]$ ($0 < \mu \le 1$): if
$$\int_0^1 \psi(p)\,\mathrm{gravPoleIntegrand}\ 4\ p\ m^2\ J\,dp \ge 0 \qquad (\forall J \in \mathbb{N}),$$
then $\psi(p) = 0$ identically on $[0, 1]$! -/
theorem nogo_4d_hard_cutoff_pole_kernel {ψ : ℝ → ℝ} {μ m2 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hm2 : 1 ≤ m2)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hpos : ∀ J : ℕ, 0 ≤ ∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 := by
  let ψ_eff : ℝ → ℝ := fun p => ψ p * (2 * m2 - p ^ 2)
  have hcont_eff : ContinuousOn ψ_eff (Set.Icc 0 1) :=
    hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => 2 * m2 - p ^ 2).continuousOn
  have hvan_eff : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ_eff p = 0 := fun p hp => by
    unfold ψ_eff; rw [hvanish p hp, zero_mul]
  have hpos_eff : ∀ J : ℕ, 0 ≤ ∫ p in (0 : ℝ)..1, ψ_eff p * legendreP J (1 - 2 * p ^ 2 / m2) := by
    intro J
    have hrew : (fun p => ψ_eff p * legendreP J (1 - 2 * p ^ 2 / m2)) =
        fun p => ψ p * gravPoleIntegrand 4 p m2 J := by
      ext p; unfold ψ_eff gravPoleIntegrand legendreP; ring
    rw [hrew]; exact hpos J
  have heff_zero := nogo_4d_hard_cutoff_legendre_signed hcont_eff hμ0 hμ1 hm2 hvan_eff hpos_eff
  intro p hp
  have hmul := heff_zero p hp
  unfold ψ_eff at hmul
  have hfac_pos : 0 < 2 * m2 - p ^ 2 := by nlinarith [hp.1, hp.2]
  exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hfac_pos)

/-! #### 3.2 Explicit Finite-Spin Failure Bounds (All-Spin & Even-Spin) & Mandatory $\log(M/m_{\mathrm{IR}})$ Growth -/

/-- Elementary binomial inequality: for $a \in (0, 1]$ and $n \in \mathbb{N}$ with $2 \le n a^2$,
$$(n + 1)(1 - a)^n < 1.$$ -/
lemma cutoff_arith_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {n : ℕ}
    (hn : 2 ≤ (n : ℝ) * a ^ 2) :
    ((n : ℝ) + 1) * (1 - a) ^ n < 1 := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h1ma_nn : 0 ≤ 1 - a := by linarith
  have h1pa_pos : 0 < 1 + a := by linarith
  -- (1 - a)^n * (1 + a)^n = (1 - a^2)^n ≤ 1
  have hprod_le : (1 - a) ^ n * (1 + a) ^ n ≤ 1 := by
    rw [← mul_pow]
    have : 0 ≤ 1 - a ^ 2 := by nlinarith
    have : (1 - a) * (1 + a) = 1 - a ^ 2 := by ring
    rw [this]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  -- Three-term binomial lower bound: 1 + n*a + n*(n-1)/2 * a^2 ≤ (1 + a)^n
  have hbinom : 1 + (n : ℝ) * a + (n : ℝ) * ((n : ℝ) - 1) / 2 * a ^ 2 ≤ (1 + a) ^ n := by
    clear hn hn_ge2 hprod_le ha1 h1ma_nn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1 + a) m]
      have hmul : (1 + (m : ℝ) * a + (m : ℝ) * ((m : ℝ) - 1) / 2 * a ^ 2) * (1 + a) ≤
          (1 + a) ^ m * (1 + a) := mul_le_mul_of_nonneg_right ih (by linarith)
      have hmm1 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast; nlinarith
      have hextra : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * a ^ 3 := by
        have ha3 : 0 ≤ a ^ 3 := by positivity
        nlinarith
      have halg : (1 + (m : ℝ) * a + (m : ℝ) * ((m : ℝ) - 1) / 2 * a ^ 2) * (1 + a) =
          1 + ((m : ℝ) + 1) * a + ((m : ℝ) + 1) * (((m : ℝ) + 1) - 1) / 2 * a ^ 2 +
            (m : ℝ) * ((m : ℝ) - 1) / 2 * a ^ 3 := by ring
      push_cast
      linarith
  have hgt : (n : ℝ) + 1 < 1 + (n : ℝ) * a + (n : ℝ) * ((n : ℝ) - 1) / 2 * a ^ 2 := by
    -- Equivalent to n * (1 - a) < n * (n - 1) / 2 * a^2, i.e., 2*(1 - a) < (n - 1)*a^2
    -- Since n*a^2 ≥ 2, (n - 1)*a^2 = n*a^2 - a^2 ≥ 2 - a^2 > 2 - 2a (as a^2 < 2a for a ∈ (0, 1])!
    have ha2_lt : a ^ 2 < 2 * a := by nlinarith
    have h1 : 2 * (1 - a) < ((n : ℝ) - 1) * a ^ 2 := by nlinarith
    nlinarith
  have hpow_gt : (n : ℝ) + 1 < (1 + a) ^ n := lt_of_lt_of_le hgt hbinom
  have hpow_pos : 0 < (1 + a) ^ n := pow_pos h1pa_pos n
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hn_ne : n ≠ 0 := by
      intro h0; subst h0; simp at hn; linarith
    simp [zero_pow hn_ne]
  · have h1ma_pos : 0 < (1 - a) ^ n := pow_pos (by linarith [lt_of_le_of_ne ha1 ha_eq1]) n
    have hlt := mul_lt_mul_of_pos_left hpow_gt h1ma_pos
    nlinarith

/-- **EXPLICIT FINITE-SPIN SINGLE-MASS 4D HARD-CUTOFF NO-GO** (`nogo_4d_hard_cutoff_explicit_spin`):
If $\psi \ge 0$ is continuous on $[0, 1]$, vanishes on $[0, \mu]$ ($0 < \mu \le 1$), and has
$\int_0^1 \psi(p)\,dp > 0$, then at **EVERY** single mass $m^2 \ge 1$ there exists an explicit
spin $1 \le J \le \lceil 2 m^4 / \mu^4 \rceil$ with
$$\int_0^1 \psi(p)\,P_J\!\left(1 - \frac{2 p^2}{m^2}\right) dp < 0.$$ -/
theorem nogo_4d_hard_cutoff_explicit_spin {ψ : ℝ → ℝ} {μ m2 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hm2 : 1 ≤ m2)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hI_pos : 0 < ∫ p in (0 : ℝ)..1, ψ p) :
    ∃ J : ℕ, 1 ≤ J ∧ J ≤ Nat.ceil (2 * m2 ^ 2 / μ ^ 4) ∧
      ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2) < 0 := by
  set n : ℕ := Nat.ceil (2 * m2 ^ 2 / μ ^ 4)
  set a : ℝ := μ ^ 2 / m2
  have hm2_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  have ha0 : 0 < a := div_pos (sq_pos_of_pos hμ0) hm2_pos
  have ha1 : a ≤ 1 := (div_le_one hm2_pos).mpr (by nlinarith)
  have hn_ge : 2 ≤ (n : ℝ) * a ^ 2 := by
    have hceil : 2 * m2 ^ 2 / μ ^ 4 ≤ (n : ℝ) := Nat.le_ceil _
    have ha2 : a ^ 2 = μ ^ 4 / m2 ^ 2 := by unfold a; ring
    rw [ha2]
    have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ μ ^ 4 / m2 ^ 2 by positivity)
    have hcancel : (2 * m2 ^ 2 / μ ^ 4) * (μ ^ 4 / m2 ^ 2) = 2 := by
      have h1 : μ ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hμ0)
      have h2 : m2 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hm2_pos)
      field_simp [h1, h2]
    linarith
  have harith := cutoff_arith_lt_one ha0 ha1 hn_ge
  -- Suppose for contradiction all J ∈ [1, n] have ∫ ψ P_J ≥ 0!
  by_contra hall
  push Not at hall
  have hpos_all : ∀ J ∈ Finset.range (n + 1),
      0 ≤ ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2) := by
    intro J hJ
    cases J with
    | zero =>
      have : ∀ p : ℝ, ψ p * legendreP 0 (1 - 2 * p ^ 2 / m2) = ψ p := fun p => by
        simp [legendreP, gegenbauerP]
      simp_rw [this]; exact le_of_lt hI_pos
    | succ k =>
      exact hall (k + 1) (Nat.succ_pos k) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ))
  -- Then (1/(n+1)) * ∫ ψ ≤ ∑_{J=0}^n c(n, J) N_J = ∫_0^1 ψ(p) (1 - p^2/m2)^n dp ≤ (1 - a)^n ∫ ψ!
  have hsum_eq :
      ∑ J ∈ Finset.range (n + 1),
        bernsteinLegendreCoeff n J * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) =
      ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ n := by
    have hrew : ∀ p : ℝ, ψ p * (1 - p ^ 2 / m2) ^ n =
        ∑ J ∈ Finset.range (n + 1),
          bernsteinLegendreCoeff n J * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) := by
      intro p
      have hexp := half_one_add_pow_eq_sum_legendreP n (1 - 2 * p ^ 2 / m2)
      rw [show (1 + (1 - 2 * p ^ 2 / m2)) / 2 = 1 - p ^ 2 / m2 by ring] at hexp
      rw [hexp, Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
    simp_rw [hrew]
    rw [integral_finset_sum_nogo]
    · refine Finset.sum_congr rfl fun J _ => (intervalIntegral.integral_const_mul _ _).symm
    · intro J _
      have hc : ContinuousOn (fun p => bernsteinLegendreCoeff n J * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (hψ_cont.mul ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)
      exact hc.intervalIntegrable
  have hlow : (1 / ((n : ℝ) + 1)) * (∫ p in (0 : ℝ)..1, ψ p) ≤
      ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ n := by
    rw [← hsum_eq, ← bernsteinLegendreCoeff_zero n]
    have h0 : ∫ p in (0 : ℝ)..1, ψ p = ∫ p in (0 : ℝ)..1, ψ p * legendreP 0 (1 - 2 * p ^ 2 / m2) := by
      apply intervalIntegral.integral_congr; intro p _; simp [legendreP, gegenbauerP]
    rw [h0]
    exact Finset.single_le_sum (f := fun J => bernsteinLegendreCoeff n J *
        ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2))
      (fun J hJ => mul_nonneg (bernsteinLegendreCoeff_nonneg n J) (hpos_all J hJ))
      (Finset.mem_range.mpr (Nat.succ_pos n))
  have hup : ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ n ≤
      (1 - a) ^ n * ∫ p in (0 : ℝ)..1, ψ p := by
    rw [← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun p => ψ p * (1 - p ^ 2 / m2) ^ n) volume 0 1 := by
      have hc : ContinuousOn (fun p => ψ p * (1 - p ^ 2 / m2) ^ n) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => (1 - p ^ 2 / m2) ^ n).continuousOn
      exact hc.intervalIntegrable
    have hi2 : IntervalIntegrable (fun p => (1 - a) ^ n * ψ p) volume 0 1 := by
      have hc : ContinuousOn (fun p => (1 - a) ^ n * ψ p) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hψ_cont
      exact hc.intervalIntegrable
    refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 (fun p hp => ?_)
    by_cases hpμ : p ≤ μ
    · rw [hvanish p ⟨hp.1, hpμ⟩, zero_mul, mul_zero]
    · push Not at hpμ
      have h1 : 0 ≤ 1 - p ^ 2 / m2 := by
        have : p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by nlinarith [hp.1, hp.2])
        linarith
      have h2 : 1 - p ^ 2 / m2 ≤ 1 - a := by
        unfold a
        have : μ ^ 2 / m2 ≤ p ^ 2 / m2 := div_le_div_of_nonneg_right (by nlinarith [hp.1]) (le_of_lt hm2_pos)
        linarith
      have hpow := pow_le_pow_left₀ h1 h2 n
      have := mul_le_mul_of_nonneg_left hpow (hψ_nn p hp)
      linarith
  have hmul := mul_le_mul_of_nonneg_left (le_trans hlow hup) (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  have hcancel : ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * ∫ p in (0 : ℝ)..1, ψ p) =
      ∫ p in (0 : ℝ)..1, ψ p := by
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  rw [hcancel, ← mul_assoc] at hmul
  have hlt := mul_lt_mul_of_pos_right harith hI_pos
  linarith

/-- Orthogonality of $P_J$ against $1$ on $[-1, 1]$ for all $J \ge 1$:
$\int_{-1}^1 P_J(x)\,dx = 0$. -/
private lemma integral_legendreP_Icc_neg_one_one {J : ℕ} (hJ : 1 ≤ J) :
    ∫ x in (-1 : ℝ)..1, legendreP J x = 0 := by
  rw [integral_legendreP_eq_Q]
  cases J with
  | zero => omega
  | succ k =>
    simp only [legendreQ]
    have h1 : legendreP k (-1) = (-1 : ℝ) ^ k := by
      simpa [legendreP, gegenbauerP_eval_one (by decide : 4 ≤ 4)] using gegenbauerP_neg 4 k 1
    have h2 : legendreP (k + 2) (-1) = (-1 : ℝ) ^ (k + 2) := by
      simpa [legendreP, gegenbauerP_eval_one (by decide : 4 ≤ 4)] using gegenbauerP_neg 4 (k + 2) 1
    rw [h1, h2, pow_add]
    norm_num

/-- **Even-Spin Expansion of $X^{2n}$**:
For every $n \in \mathbb{N}$, there exist strictly positive coefficients $e : \mathrm{Fin}(n + 1) \to \mathbb{R}$
with $e(0) = \frac{1}{2n + 1}$ such that
$$X^{2n} = \sum_{k=0}^n e_k\,P_{2k}(X) \qquad (\forall X \in \mathbb{R}).$$ -/
theorem even_pow_eq_sum_even_legendreP (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ,
      (∀ k, 0 < e k) ∧
      e ⟨0, Nat.succ_pos n⟩ = 1 / (2 * (n : ℝ) + 1) ∧
      ∀ x : ℝ, x ^ (2 * n) = ∑ k : Fin (n + 1), e k * legendreP (2 * k.1) x := by
  -- First prove existence of positive e_k by induction on n; then extract e_0 = 1/(2n+1) by integrating on [-1, 1]!
  suffices hex : ∃ e : Fin (n + 1) → ℝ, (∀ k, 0 < e k) ∧
      ∀ x : ℝ, x ^ (2 * n) = ∑ k : Fin (n + 1), e k * legendreP (2 * k.1) x by
    rcases hex with ⟨e, he_pos, he_eq⟩
    refine ⟨e, he_pos, ?_, he_eq⟩
    have hint_lhs : ∫ x in (-1 : ℝ)..1, x ^ (2 * n) = 2 / (2 * (n : ℝ) + 1) := by
      have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (x ^ (2 * n)) x := by
        intro x _
        refine ((hasDerivAt_pow (2 * n + 1) x).div_const (2 * (n : ℝ) + 1)).congr_deriv ?_
        have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow (2 * n)).intervalIntegrable (-1) 1)]
      have hneg : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [one_pow, hneg]; ring
    have hint_rhs : ∫ x in (-1 : ℝ)..1, (∑ k : Fin (n + 1), e k * legendreP (2 * k.1) x) =
        2 * e ⟨0, Nat.succ_pos n⟩ := by
      rw [integral_finset_sum_nogo _ _ _ _ (fun k _ =>
        (continuous_const.mul (gegenbauerP_continuous 4 (2 * k.1))).intervalIntegrable (-1) 1)]
      rw [Fin.sum_univ_succ]
      have htail : ∑ k : Fin n, ∫ x in (-1 : ℝ)..1, e k.succ * legendreP (2 * k.succ.1) x = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hpos : 1 ≤ 2 * k.succ.1 := by rw [Fin.val_succ]; omega
        rw [intervalIntegral.integral_const_mul, integral_legendreP_Icc_neg_one_one hpos, mul_zero]
      rw [htail, add_zero, intervalIntegral.integral_const_mul]
      have h0 : ∫ x in (-1 : ℝ)..1, legendreP (2 * (0 : Fin (n + 1)).1) x = 2 := by
        simp only [Fin.val_zero, mul_zero, legendreP, gegenbauerP, intervalIntegral.integral_const,
          smul_eq_mul, mul_one]; norm_num
      have he0 : e (0 : Fin (n + 1)) = e ⟨0, Nat.succ_pos n⟩ := rfl
      rw [h0, he0]; ring
    have hboth : ∫ x in (-1 : ℝ)..1, x ^ (2 * n) =
        ∫ x in (-1 : ℝ)..1, (∑ k : Fin (n + 1), e k * legendreP (2 * k.1) x) :=
      intervalIntegral.integral_congr (fun x _ => he_eq x)
    rw [hint_lhs, hint_rhs] at hboth
    have hdiv : e ⟨0, Nat.succ_pos n⟩ = (2 / (2 * (n : ℝ) + 1)) / 2 := by linarith
    rw [hdiv]; ring
  -- Elementary identity for x^2 * P_L(x) in terms of P_{L-2}, P_L, P_{L+2}
  have hx_mul : ∀ L : ℕ, ∀ x : ℝ,
      x * legendreP L x =
        (if L = 0 then 0 else ((L : ℝ) / (2 * (L : ℝ) + 1)) * legendreP (L - 1) x) +
        (((L : ℝ) + 1) / (2 * (L : ℝ) + 1)) * legendreP (L + 1) x := by
    intro L x
    have h := half_one_add_mul_legendreP L x
    have hden : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
    split_ifs at h ⊢ <;> (field_simp [hden] at h ⊢; linarith)
  have hx2_mul : ∀ k : ℕ, ∃ a b c : ℝ, 0 ≤ a ∧ 0 < b ∧ 0 < c ∧
      ∀ x : ℝ, x ^ 2 * legendreP (2 * k) x =
        (if k = 0 then 0 else a * legendreP (2 * (k - 1)) x) +
        b * legendreP (2 * k) x + c * legendreP (2 * (k + 1)) x := by
    intro k
    cases k with
    | zero =>
      refine ⟨0, 1 / 3, 2 / 3, le_rfl, by norm_num, by norm_num, fun x => ?_⟩
      simp only [↓reduceIte, zero_add, mul_one, legendreP, gegenbauerP]
      norm_num; ring
    | succ m =>
      set L : ℕ := 2 * (m + 1)
      have hL1 : L - 1 = 2 * m + 1 := by unfold L; omega
      have hL2 : L - 2 = 2 * m := by unfold L; omega
      set a : ℝ := ((L : ℝ) / (2 * (L : ℝ) + 1)) * (((L : ℝ) - 1) / (2 * ((L : ℝ) - 1) + 1))
      set b : ℝ := ((L : ℝ) / (2 * (L : ℝ) + 1)) * ((L : ℝ) / (2 * ((L : ℝ) - 1) + 1)) +
        (((L : ℝ) + 1) / (2 * (L : ℝ) + 1)) * (((L : ℝ) + 1) / (2 * ((L : ℝ) + 1) + 1))
      set c : ℝ := (((L : ℝ) + 1) / (2 * (L : ℝ) + 1)) * (((L : ℝ) + 2) / (2 * ((L : ℝ) + 1) + 1))
      have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by unfold L; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have ha_nn : 0 ≤ a := by
        unfold a
        have h1 : 0 ≤ (L : ℝ) - 1 := by linarith
        have h2 : 0 < 2 * ((L : ℝ) - 1) + 1 := by linarith
        positivity
      have hb_pos : 0 < b := by
        unfold b
        have : 0 < 2 * ((L : ℝ) - 1) + 1 := by linarith
        positivity
      have hc_pos : 0 < c := by unfold c; positivity
      refine ⟨a, b, c, ha_nn, hb_pos, hc_pos, fun x => ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 := hx_mul L x
      have h2 := hx_mul (L - 1) x
      have h3 := hx_mul (L + 1) x
      have hL_ne : L ≠ 0 := by unfold L; omega
      have hLm1_ne : L - 1 ≠ 0 := by unfold L; omega
      simp only [hL_ne, hLm1_ne, Nat.succ_ne_zero, ↓reduceIte] at h1 h2 h3
      have hcast_m1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by unfold L; omega)]; norm_num
      have hidx1 : L - 1 - 1 = 2 * m := by unfold L; omega
      have hidx2 : L - 1 + 1 = 2 * (m + 1) := by unfold L; omega
      have hidx3 : L + 1 - 1 = 2 * (m + 1) := by unfold L; omega
      have hidx4 : L + 1 + 1 = 2 * (m + 1 + 1) := by unfold L; omega
      rw [hcast_m1, hidx1, hidx2] at h2
      rw [hidx3, hidx4] at h3
      have hsq : x ^ 2 * legendreP (2 * (m + 1)) x = x * (x * legendreP L x) := by unfold L; ring
      rw [hsq, h1, mul_add]
      have hA : x * ((L : ℝ) / (2 * (L : ℝ) + 1) * legendreP (L - 1) x) =
          ((L : ℝ) / (2 * (L : ℝ) + 1)) * (x * legendreP (L - 1) x) := by ring
      have hB : x * (((L : ℝ) + 1) / (2 * (L : ℝ) + 1) * legendreP (L + 1) x) =
          (((L : ℝ) + 1) / (2 * (L : ℝ) + 1)) * (x * legendreP (L + 1) x) := by ring
      rw [hA, hB, h2, h3]
      unfold a b c; push_cast; ring
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x => ?_⟩
    rw [Fin.sum_univ_one]; simp [legendreP, gegenbauerP]
  | succ n ih =>
    rcases ih with ⟨e, he_pos, he_eq⟩
    choose A B C hA_nn hB_pos hC_pos hABC using hx2_mul
    let e' : Fin (n + 2) → ℝ := fun j =>
      (if h1 : j.1 + 1 < n + 1 then e ⟨j.1 + 1, h1⟩ * A (j.1 + 1) else 0) +
      (if h2 : j.1 < n + 1 then e ⟨j.1, h2⟩ * B j.1 else 0) +
      (if h3 : 0 < j.1 then e ⟨j.1 - 1, by omega⟩ * C (j.1 - 1) else 0)
    refine ⟨e', ?_, ?_⟩
    · intro j
      dsimp only [e']
      have ht1 : 0 ≤ (if h1 : j.1 + 1 < n + 1 then e ⟨j.1 + 1, h1⟩ * A (j.1 + 1) else 0) := by
        split_ifs
        · exact mul_nonneg (le_of_lt (he_pos _)) (hA_nn _)
        · exact le_rfl
      by_cases h2 : j.1 < n + 1
      · have ht2 : 0 < (if h2 : j.1 < n + 1 then e ⟨j.1, h2⟩ * B j.1 else 0) := by
          simp only [h2, ↓reduceDIte]; exact mul_pos (he_pos _) (hB_pos _)
        have ht3 : 0 ≤ (if h3 : 0 < j.1 then e ⟨j.1 - 1, by omega⟩ * C (j.1 - 1) else 0) := by
          split_ifs
          · exact mul_nonneg (le_of_lt (he_pos _)) (le_of_lt (hC_pos _))
          · exact le_rfl
        linarith
      · have h3 : 0 < j.1 := by omega
        have ht2 : 0 ≤ (if h2 : j.1 < n + 1 then e ⟨j.1, h2⟩ * B j.1 else 0) := by
          simp only [h2, ↓reduceDIte, le_rfl]
        have ht3 : 0 < (if h3 : 0 < j.1 then e ⟨j.1 - 1, by omega⟩ * C (j.1 - 1) else 0) := by
          simp only [h3, ↓reduceDIte]; exact mul_pos (he_pos _) (hC_pos _)
        linarith
    · intro x
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, he_eq x, Finset.mul_sum]
      have hsplit :
          ∑ k : Fin (n + 1), x ^ 2 * (e k * legendreP (2 * k.1) x) =
          (∑ k : Fin (n + 1), if k.1 = 0 then 0 else e k * A k.1 * legendreP (2 * (k.1 - 1)) x) +
          (∑ k : Fin (n + 1), e k * B k.1 * legendreP (2 * k.1) x) +
          (∑ k : Fin (n + 1), e k * C k.1 * legendreP (2 * (k.1 + 1)) x) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : x ^ 2 * (e k * legendreP (2 * k.1) x) = e k * (x ^ 2 * legendreP (2 * k.1) x) := by ring
        rw [h1, hABC k.1 x]
        split_ifs <;> ring
      rw [hsplit]
      dsimp only [e']
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
          symm
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_last, show ¬ (n + 1 + 1 < n + 1) by omega, ↓reduceDIte, zero_mul, add_zero,
            Fin.val_castSucc, show ¬ (n + 1 < n + 1) by omega]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlt : j.1 + 1 < n + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          have heq : (⟨j.1 + 1, hlt⟩ : Fin (n + 1)) = j.succ := Fin.ext rfl
          rw [heq]
        · symm
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
            Fin.val_castSucc, Fin.is_lt, Fin.eta]
      · symm
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
          Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]

/-- **EVEN-SPIN-ONLY SINGLE-MASS 4D HARD-CUTOFF NO-GO** (`nogo_4d_hard_cutoff_even_spin`):
Even when testing ONLY against **even spins** (the $(++)$ graviton channel!), for any continuous
$\psi \ge 0$ vanishing on $[0, \mu]$ ($0 < \mu \le 1$) with $\int_0^1 \psi > 0$, at EVERY single
mass $m^2 \ge 2$ there exists an explicit EVEN spin $2 \le J \le 2 \lceil m^4 / (4 \mu^4) \rceil$
with $\int_0^1 \psi(p)\,P_J(1 - 2 p^2 / m^2)\,dp < 0$! -/
theorem nogo_4d_hard_cutoff_even_spin {ψ : ℝ → ℝ} {μ m2 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hm2 : 2 ≤ m2)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hI_pos : 0 < ∫ p in (0 : ℝ)..1, ψ p) :
    ∃ J : ℕ, Even J ∧ 2 ≤ J ∧ J ≤ 2 * Nat.ceil (m2 ^ 2 / (4 * μ ^ 4)) ∧
      ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2) < 0 := by
  set n : ℕ := Nat.ceil (m2 ^ 2 / (4 * μ ^ 4))
  set a : ℝ := 2 * μ ^ 2 / m2
  have hm2_pos : 0 < m2 := by linarith
  have ha0 : 0 < a := div_pos (by positivity) hm2_pos
  have ha1 : a ≤ 1 := (div_le_one hm2_pos).mpr (by nlinarith)
  have h2n_ge : 2 ≤ ((2 * n : ℕ) : ℝ) * a ^ 2 := by
    have hceil : m2 ^ 2 / (4 * μ ^ 4) ≤ (n : ℝ) := Nat.le_ceil _
    have ha2 : a ^ 2 = 4 * μ ^ 4 / m2 ^ 2 := by unfold a; ring
    push_cast; rw [ha2]
    have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ 4 * μ ^ 4 / m2 ^ 2 by positivity)
    have hcancel : (m2 ^ 2 / (4 * μ ^ 4)) * (4 * μ ^ 4 / m2 ^ 2) = 1 := by
      have h1 : 4 * μ ^ 4 ≠ 0 := by positivity
      have h2 : m2 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hm2_pos)
      field_simp [h1, h2]
    linarith
  have harith := cutoff_arith_lt_one ha0 ha1 h2n_ge
  rcases even_pow_eq_sum_even_legendreP n with ⟨e, he_pos, he0, he_eq⟩
  by_contra hall
  push Not at hall
  have hpos_all : ∀ k : Fin (n + 1),
      0 ≤ ∫ p in (0 : ℝ)..1, ψ p * legendreP (2 * k.1) (1 - 2 * p ^ 2 / m2) := by
    intro k
    cases h : k.1 with
    | zero =>
      have : ∀ p : ℝ, ψ p * legendreP 0 (1 - 2 * p ^ 2 / m2) = ψ p := fun p => by
        simp [legendreP, gegenbauerP]
      simp_rw [this]; exact le_of_lt hI_pos
    | succ r =>
      have hge2 : 2 ≤ 2 * (r + 1) := by omega
      have hle : 2 * (r + 1) ≤ 2 * n := by omega
      exact hall (2 * (r + 1)) ⟨r + 1, by omega⟩ hge2 hle
  have hsum_eq :
      ∑ k : Fin (n + 1), e k * (∫ p in (0 : ℝ)..1, ψ p * legendreP (2 * k.1) (1 - 2 * p ^ 2 / m2)) =
      ∫ p in (0 : ℝ)..1, ψ p * (1 - 2 * p ^ 2 / m2) ^ (2 * n) := by
    have hrew : ∀ p : ℝ, ψ p * (1 - 2 * p ^ 2 / m2) ^ (2 * n) =
        ∑ k : Fin (n + 1), e k * (ψ p * legendreP (2 * k.1) (1 - 2 * p ^ 2 / m2)) := by
      intro p; rw [he_eq (1 - 2 * p ^ 2 / m2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hrew]
    rw [integral_finset_sum_nogo]
    · refine Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm
    · intro k _
      have hc : ContinuousOn (fun p => e k * (ψ p * legendreP (2 * k.1) (1 - 2 * p ^ 2 / m2)))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (hψ_cont.mul ((gegenbauerP_continuous 4 (2 * k.1)).comp (by fun_prop)).continuousOn)
      exact hc.intervalIntegrable
  have hlow : (1 / (2 * (n : ℝ) + 1)) * (∫ p in (0 : ℝ)..1, ψ p) ≤
      ∫ p in (0 : ℝ)..1, ψ p * (1 - 2 * p ^ 2 / m2) ^ (2 * n) := by
    rw [← hsum_eq, ← he0]
    have h0 : ∫ p in (0 : ℝ)..1, ψ p =
        ∫ p in (0 : ℝ)..1, ψ p * legendreP (2 * (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).1) (1 - 2 * p ^ 2 / m2) := by
      apply intervalIntegral.integral_congr; intro p _; simp [legendreP, gegenbauerP]
    rw [h0]
    exact Finset.single_le_sum (f := fun k : Fin (n + 1) =>
        e k * ∫ p in (0 : ℝ)..1, ψ p * legendreP (2 * k.1) (1 - 2 * p ^ 2 / m2))
      (fun k _ => mul_nonneg (le_of_lt (he_pos k)) (hpos_all k))
      (Finset.mem_univ _)
  have hup : ∫ p in (0 : ℝ)..1, ψ p * (1 - 2 * p ^ 2 / m2) ^ (2 * n) ≤
      (1 - a) ^ (2 * n) * ∫ p in (0 : ℝ)..1, ψ p := by
    rw [← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun p => ψ p * (1 - 2 * p ^ 2 / m2) ^ (2 * n)) volume 0 1 := by
      have hc : ContinuousOn (fun p => ψ p * (1 - 2 * p ^ 2 / m2) ^ (2 * n)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => (1 - 2 * p ^ 2 / m2) ^ (2 * n)).continuousOn
      exact hc.intervalIntegrable
    have hi2 : IntervalIntegrable (fun p => (1 - a) ^ (2 * n) * ψ p) volume 0 1 := by
      have hc : ContinuousOn (fun p => (1 - a) ^ (2 * n) * ψ p) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hψ_cont
      exact hc.intervalIntegrable
    refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 (fun p hp => ?_)
    by_cases hpμ : p ≤ μ
    · rw [hvanish p ⟨hp.1, hpμ⟩, zero_mul, mul_zero]
    · push Not at hpμ
      have h1 : 0 ≤ 1 - 2 * p ^ 2 / m2 := by
        have : 2 * p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by nlinarith [hp.1, hp.2])
        linarith
      have h2 : 1 - 2 * p ^ 2 / m2 ≤ 1 - a := by
        unfold a
        have : 2 * μ ^ 2 / m2 ≤ 2 * p ^ 2 / m2 :=
          div_le_div_of_nonneg_right (by nlinarith [hp.1]) (le_of_lt hm2_pos)
        linarith
      have hpow := pow_le_pow_left₀ h1 h2 (2 * n)
      have := mul_le_mul_of_nonneg_left hpow (hψ_nn p hp)
      linarith
  have hmul := mul_le_mul_of_nonneg_left (le_trans hlow hup) (show (0 : ℝ) ≤ 2 * (n : ℝ) + 1 by positivity)
  have hcancel : (2 * (n : ℝ) + 1) * ((1 / (2 * (n : ℝ) + 1)) * ∫ p in (0 : ℝ)..1, ψ p) =
      ∫ p in (0 : ℝ)..1, ψ p := by
    have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  rw [hcancel, ← mul_assoc] at hmul
  push_cast at harith
  have hlt := mul_lt_mul_of_pos_right harith hI_pos
  linarith

/-- **MANDATORY LOGARITHMIC IR GROWTH THEOREM** (`log_ir_growth_forced`, K2):
For ANY continuous nonnegative weight $\psi \ge 0$ on $[0, 1]$ satisfying
$\int_0^1 \psi(p)\,P_J(1 - 2 p^2)\,dp \ge 0$ for all $J \in \mathbb{N}$ (true for every
admissible hat-cone weight!), and EVERY IR cutoff $\mu \in (0, 1]$:
$$2 \log\!\left(\frac{1}{\mu}\right) \int_0^1 \psi(p)\,dp
  \le \int_0^1 \psi(p)\,\min\!\left(\frac{1}{p^2},\,\frac{1}{\mu^2}\right) dp.$$
This formally proves inside Lean 4 that $\log(M / m_{\mathrm{IR}})$ growth is **mathematically
unavoidable** for all $D = 4$ IR-smeared bounds! -/
theorem log_ir_growth_forced {ψ : ℝ → ℝ} {μ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpos : ∀ J : ℕ, 0 ≤ ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2)) :
    2 * Real.log (1 / μ) * (∫ p in (0 : ℝ)..1, ψ p) ≤
      ∫ p in (0 : ℝ)..1, ψ p * min (1 / p ^ 2) (1 / μ ^ 2) := by
  set N : ℕ := Nat.floor (1 / μ ^ 2)
  have hN_ge1 : 1 ≤ N := by
    unfold N
    have h1 : (1 : ℝ) ≤ 1 / μ ^ 2 := (one_le_div (sq_pos_of_pos hμ0)).mpr (by nlinarith)
    exact Nat.le_floor h1
  -- Step 1: For every n ∈ ℕ, (1/(n+1)) * ∫ ψ ≤ ∫_0^1 ψ(p) (1 - p^2)^n dp
  have hmom : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) * (∫ p in (0 : ℝ)..1, ψ p) ≤
      ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2) ^ n := by
    intro n
    have hsum_eq :
        ∑ J ∈ Finset.range (n + 1),
          bernsteinLegendreCoeff n J * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2)) =
        ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2) ^ n := by
      have hrew : ∀ p : ℝ, ψ p * (1 - p ^ 2) ^ n =
          ∑ J ∈ Finset.range (n + 1),
            bernsteinLegendreCoeff n J * (ψ p * legendreP J (1 - 2 * p ^ 2)) := by
        intro p
        have hexp := half_one_add_pow_eq_sum_legendreP n (1 - 2 * p ^ 2)
        rw [show (1 + (1 - 2 * p ^ 2)) / 2 = 1 - p ^ 2 by ring] at hexp
        rw [hexp, Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
      simp_rw [hrew]
      rw [integral_finset_sum_nogo]
      · refine Finset.sum_congr rfl fun J _ => (intervalIntegral.integral_const_mul _ _).symm
      · intro J _
        have hc : ContinuousOn (fun p => bernsteinLegendreCoeff n J * (ψ p * legendreP J (1 - 2 * p ^ 2)))
            (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact continuousOn_const.mul (hψ_cont.mul ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)
        exact hc.intervalIntegrable
    rw [← hsum_eq, ← bernsteinLegendreCoeff_zero n]
    have h0 : ∫ p in (0 : ℝ)..1, ψ p = ∫ p in (0 : ℝ)..1, ψ p * legendreP 0 (1 - 2 * p ^ 2) := by
      apply intervalIntegral.integral_congr; intro p _; simp [legendreP, gegenbauerP]
    rw [h0]
    exact Finset.single_le_sum (f := fun J => bernsteinLegendreCoeff n J *
        ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2))
      (fun J _ => mul_nonneg (bernsteinLegendreCoeff_nonneg n J) (hpos J))
      (Finset.mem_range.mpr (Nat.succ_pos n))
  -- Step 2: Sum n = 0..N-1: H_N * ∫ ψ ≤ ∫_0^1 ψ(p) * (∑_{n<N} (1 - p^2)^n) dp
  have hsum_mom := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hmom n)
  rw [← Finset.sum_mul] at hsum_mom
  have hsum_int :
      ∑ n ∈ Finset.range N, (∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2) ^ n) =
      ∫ p in (0 : ℝ)..1, (∑ n ∈ Finset.range N, ψ p * (1 - p ^ 2) ^ n) :=
    (integral_finset_sum_nogo _ _ _ _ (fun n _ => by
      have hc : ContinuousOn (fun p => ψ p * (1 - p ^ 2) ^ n) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => (1 - p ^ 2) ^ n).continuousOn
      exact hc.intervalIntegrable)).symm
  rw [hsum_int] at hsum_mom
  -- Step 3: Compare ∑_{n<N} (1 - p^2)^n ≤ min (1 / p^2) (1 / μ^2) on (0, 1]
  have hN_le : (N : ℝ) ≤ 1 / μ ^ 2 := Nat.floor_le (by positivity)
  have hmin_int : IntervalIntegrable (fun p => ψ p * min (1 / p ^ 2) (1 / μ ^ 2)) volume 0 1 := by
    have hi_l : IntervalIntegrable (fun p => ψ p * min (1 / p ^ 2) (1 / μ ^ 2)) volume 0 μ := by
      have hc : ContinuousOn (fun p => ψ p * (1 / μ ^ 2)) (Set.uIcc 0 μ) := by
        rw [Set.uIcc_of_le (le_of_lt hμ0)]
        exact (hψ_cont.mono (Set.Icc_subset_Icc le_rfl hμ1)).mul continuousOn_const
      refine hc.intervalIntegrable.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      rw [Set.uIoc_of_le (le_of_lt hμ0)] at hp
      rw [min_eq_right (one_div_le_one_div_of_le (sq_pos_of_pos hp.1) (by nlinarith [hp.1, hp.2]))]
    have hi_r : IntervalIntegrable (fun p => ψ p * min (1 / p ^ 2) (1 / μ ^ 2)) volume μ 1 := by
      have hc : ContinuousOn (fun p => ψ p * (1 / p ^ 2)) (Set.uIcc μ 1) := by
        rw [Set.uIcc_of_le hμ1]
        exact (hψ_cont.mono (Set.Icc_subset_Icc (le_of_lt hμ0) le_rfl)).mul
          (continuousOn_const.div (continuous_pow 2).continuousOn
            (fun p hp => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hμ0 hp.1))))
      refine hc.intervalIntegrable.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      rw [Set.uIoc_of_le hμ1] at hp
      rw [min_eq_left (one_div_le_one_div_of_le (sq_pos_of_pos hμ0) (by nlinarith [hp.1, hμ0]))]
    exact hi_l.trans hi_r
  have hsum_cont_int : IntervalIntegrable (fun p => ∑ n ∈ Finset.range N, ψ p * (1 - p ^ 2) ^ n) volume 0 1 := by
    have hc : ∀ M : ℕ, ContinuousOn (fun p => ∑ n ∈ Finset.range M, ψ p * (1 - p ^ 2) ^ n) (Set.Icc 0 1) := by
      intro M
      induction M with
      | zero => simp [continuousOn_const]
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => (1 - p ^ 2) ^ k).continuousOn)
    have hcu : ContinuousOn (fun p => ∑ n ∈ Finset.range N, ψ p * (1 - p ^ 2) ^ n) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]; exact hc N
    exact hcu.intervalIntegrable
  have hdom : ∫ p in (0 : ℝ)..1, (∑ n ∈ Finset.range N, ψ p * (1 - p ^ 2) ^ n) ≤
      ∫ p in (0 : ℝ)..1, ψ p * min (1 / p ^ 2) (1 / μ ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_mono_ae hsum_cont_int.1 hmin_int.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hψ_nn p ⟨le_of_lt hp.1, hp.2⟩)
    refine le_min ?_ ?_
    · -- ∑_{n<N} (1 - p^2)^n = (1 - (1 - p^2)^N) / p^2 ≤ 1 / p^2
      have hgeom : (∑ n ∈ Finset.range N, (1 - p ^ 2) ^ n) * p ^ 2 = 1 - (1 - p ^ 2) ^ N := by
        have h := geom_sum_mul (1 - p ^ 2) N
        have h1 : (1 - p ^ 2) - 1 = -(p ^ 2) := by ring
        rw [h1] at h; linarith
      have hpow_nn : 0 ≤ (1 - p ^ 2) ^ N := pow_nonneg (by nlinarith [hp.1, hp.2]) N
      rw [le_div_iff₀ (sq_pos_of_pos hp.1)]
      linarith
    · -- ∑_{n<N} (1 - p^2)^n ≤ N ≤ 1 / μ^2
      have hleN : ∑ n ∈ Finset.range N, (1 - p ^ 2) ^ n ≤ (N : ℝ) := by
        calc ∑ n ∈ Finset.range N, (1 - p ^ 2) ^ n
            ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun n _ =>
              pow_le_one₀ (by nlinarith [hp.1, hp.2]) (by nlinarith [sq_nonneg p]))
          _ = (N : ℝ) := by simp
      linarith
  -- Step 4: Lower bound H_N ≥ log(N + 1) ≥ log(1 / μ^2) = 2 * log(1 / μ)!
  have hHN_ge : Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) := by
    have htele : ∀ n : ℕ, Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have hsub : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hpos1]; ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.range N) (fun n _ => htele n)
    have hcol : ∑ n ∈ Finset.range N, (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) =
        Real.log ((N : ℝ) + 1) := by
      clear hsum htele hN_ge1 hN_le hdom hsum_mom
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring]
        ring
    linarith
  have hlog_ge : 2 * Real.log (1 / μ) ≤ Real.log ((N : ℝ) + 1) := by
    have hlt : 1 / μ ^ 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / μ ^ 2)
    have hle := Real.log_le_log (by positivity) (le_of_lt hlt)
    have hsq : Real.log (1 / μ ^ 2) = 2 * Real.log (1 / μ) := by
      rw [show (1 / μ ^ 2 : ℝ) = (1 / μ) ^ 2 by ring, Real.log_pow]; norm_num
    linarith
  have hI_nn : 0 ≤ ∫ p in (0 : ℝ)..1, ψ p :=
    intervalIntegral.integral_nonneg zero_le_one (fun p hp => hψ_nn p hp)
  have hmul_log := mul_le_mul_of_nonneg_right (le_trans hlog_ge hHN_ge) hI_nn
  linarith

/-! ### Section 4: Quantitative Gaussian-Moment Lower Bound & Complete 4D IR Obstruction Engine -/

/-- **Quantitative 4D Gaussian-Moment Obstruction (`gaussian_moment_bound_of_asymptotic_nonneg`)**:
Let $\psi \ge 0$ be continuous on $[0, 1]$. Suppose that for every integer $R \ge 1$ there is a
vanishing error sequence $\varepsilon_k \to 0$ such that at mass $m^2 = 4 k^2$ ($k \ge 1$),
$$-\varepsilon_k \le \int_0^1 \psi(p)\,P_J\!\left(1 - \frac{2 p^2}{4 k^2}\right) dp
  \qquad (\forall J \le 4 R k^2).$$
Then for EVERY integer $R \ge 1$:
$$\int_0^1 \psi(p)\,dp \le 20 R \int_0^1 \psi(p)\,e^{-R p^2}\,dp.$$ -/
theorem gaussian_moment_bound_of_asymptotic_nonneg {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hasymp : ∀ R : ℕ, 1 ≤ R →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ J : ℕ, J ≤ 4 * R * k ^ 2 →
          -(ε k) ≤ ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / (4 * (k : ℝ) ^ 2)))
    {R : ℕ} (hR : 1 ≤ R) :
    ∫ p in (0 : ℝ)..1, ψ p ≤
      20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) := by
  rcases hasymp R hR with ⟨ε, hε_tend, hε_bound⟩
  set I : ℝ := ∫ p in (0 : ℝ)..1, ψ p
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one (fun p hp => hψ_nn p hp)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  -- For every k ≥ 1, show I / (20 * R) - |ε k| ≤ ∫_0^1 ψ(p) exp(-R p^2) dp
  have hk_bound : ∀ k : ℕ, 1 ≤ k →
      I / (20 * (R : ℝ)) - |ε k| ≤ ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) := by
    intro k hk
    set N : ℕ := 4 * R * k ^ 2
    set m2 : ℝ := 4 * (k : ℝ) ^ 2
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hm2_pos : 0 < m2 := by unfold m2; positivity
    have hk_le_N : k ≤ N := by
      have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      have : k ≤ 4 * R * k ^ 2 := by nlinarith
      exact this
    -- Step 1: Split ∑_{J=0}^N c(N, J) a_J = ∑_{J=0}^k + ∑_{J=k+1}^N
    set a : ℕ → ℝ := fun J => ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)
    have hsplit_range :
        ∑ J ∈ Finset.range (N + 1), bernsteinLegendreCoeff N J * a J =
        (∑ J ∈ Finset.range (k + 1), bernsteinLegendreCoeff N J * a J) +
        (∑ J ∈ Finset.Ico (k + 1) (N + 1), bernsteinLegendreCoeff N J * a J) := by
      have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub, add_comm]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext J
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      omega
    -- Step 2: For every J ≤ k, a J ≥ I / 2!
    have hlow_sum : I / (20 * (R : ℝ)) ≤
        ∑ J ∈ Finset.range (k + 1), bernsteinLegendreCoeff N J * a J := by
      have hterm : ∀ J ∈ Finset.range (k + 1),
          bernsteinLegendreCoeff N J * (I / 2) ≤ bernsteinLegendreCoeff N J * a J := by
        intro J hJ
        have hJk : J ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
        have haJ_ge : I / 2 ≤ a J := by
          have hhi : IntervalIntegrable (fun p => ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) volume 0 1 := by
            have hc : ContinuousOn (fun p => ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) (Set.uIcc 0 1) := by
              rw [Set.uIcc_of_le zero_le_one]
              exact hψ_cont.mul ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn
            exact hc.intervalIntegrable
          have hlo : IntervalIntegrable (fun p => (1 / 2 : ℝ) * ψ p) volume 0 1 := by
            have hc : ContinuousOn (fun p => (1 / 2 : ℝ) * ψ p) (Set.uIcc 0 1) := by
              rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hψ_cont
            exact hc.intervalIntegrable
          have hI2 : I / 2 = ∫ p in (0 : ℝ)..1, (1 / 2 : ℝ) * ψ p := by
            rw [intervalIntegral.integral_const_mul]; unfold I; ring
          rw [hI2]
          refine intervalIntegral.integral_mono_on zero_le_one hlo hhi (fun p hp => ?_)
          have hy0 : 0 ≤ p ^ 2 / m2 := div_nonneg (sq_nonneg p) (le_of_lt hm2_pos)
          have hy1 : p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by unfold m2; nlinarith [hp.1, hp.2])
          have hPge := legendreP_one_sub_two_ge J hy0 hy1
          have hJ_le : (J : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hJk
          have hJJ : (J : ℝ) * ((J : ℝ) + 1) * (p ^ 2 / m2) ≤ 1 / 2 := by
            have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
            have hJJ_le : (J : ℝ) * ((J : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
            have h1 : (J : ℝ) * ((J : ℝ) + 1) * p ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
            rw [mul_div_assoc', div_le_iff₀ hm2_pos]
            unfold m2; linarith
          have hP_half : (1 / 2 : ℝ) ≤ legendreP J (1 - 2 * p ^ 2 / m2) := by
            have harg : 1 - 2 * (p ^ 2 / m2) = 1 - 2 * p ^ 2 / m2 := by ring
            rw [harg] at hPge
            linarith
          have := mul_le_mul_of_nonneg_left hP_half (hψ_nn p hp)
          linarith
        exact mul_le_mul_of_nonneg_left haJ_ge (bernsteinLegendreCoeff_nonneg N J)
      have h1 := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul] at h1
      have h2 := sum_bernsteinLegendreCoeff_small_J hR hk
      have h3 : (1 / (10 * (R : ℝ))) * (I / 2) ≤
          (∑ J ∈ Finset.range (k + 1), bernsteinLegendreCoeff N J) * (I / 2) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have heq : (1 / (10 * (R : ℝ))) * (I / 2) = I / (20 * (R : ℝ)) := by ring
      linarith
    -- Step 3: For every J ∈ [k+1, N], a J ≥ -|ε k|, so the tail sum is ≥ -|ε k|!
    have htail_sum : -|ε k| ≤
        ∑ J ∈ Finset.Ico (k + 1) (N + 1), bernsteinLegendreCoeff N J * a J := by
      have hterm : ∀ J ∈ Finset.Ico (k + 1) (N + 1),
          bernsteinLegendreCoeff N J * (-|ε k|) ≤ bernsteinLegendreCoeff N J * a J := by
        intro J hJ
        have hJN : J ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hJ).2
        have hge := hε_bound k hk J hJN
        have habs : -|ε k| ≤ -(ε k) := neg_le_neg (le_abs_self _)
        exact mul_le_mul_of_nonneg_left (le_trans habs hge) (bernsteinLegendreCoeff_nonneg N J)
      have h1 := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul] at h1
      have hsub : Finset.Ico (k + 1) (N + 1) ⊆ Finset.range (N + 1) := by
        intro J hJ; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hJ).2
      have hsum_le1 : ∑ J ∈ Finset.Ico (k + 1) (N + 1), bernsteinLegendreCoeff N J ≤ 1 := by
        rw [← sum_bernsteinLegendreCoeff N]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun J _ _ => bernsteinLegendreCoeff_nonneg N J)
      have h2 : 1 * (-|ε k|) ≤
          (∑ J ∈ Finset.Ico (k + 1) (N + 1), bernsteinLegendreCoeff N J) * (-|ε k|) := by
        nlinarith [abs_nonneg (ε k)]
      linarith
    -- Step 4: Collapse ∑_{J=0}^N c(N, J) a_J = ∫_0^1 ψ(p) (1 - p^2 / m2)^N dp ≤ ∫_0^1 ψ(p) exp(-R p^2) dp
    have hsum_eq :
        ∑ J ∈ Finset.range (N + 1), bernsteinLegendreCoeff N J * a J =
        ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ N := by
      have hrew : ∀ p : ℝ,
          ψ p * (1 - p ^ 2 / m2) ^ N =
          ∑ J ∈ Finset.range (N + 1),
            bernsteinLegendreCoeff N J * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) := by
        intro p
        have hexp := half_one_add_pow_eq_sum_legendreP N (1 - 2 * p ^ 2 / m2)
        have h1 : (1 + (1 - 2 * p ^ 2 / m2)) / 2 = 1 - p ^ 2 / m2 := by ring
        rw [h1] at hexp
        rw [hexp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => by ring
      simp_rw [hrew]
      rw [integral_finset_sum_nogo]
      · refine Finset.sum_congr rfl fun J _ => (intervalIntegral.integral_const_mul _ _).symm
      · intro J _
        have hc : ContinuousOn
            (fun p => bernsteinLegendreCoeff N J * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)))
            (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact continuousOn_const.mul (hψ_cont.mul
            ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)
        exact hc.intervalIntegrable
    have hexp_bound :
        ∫ p in (0 : ℝ)..1, ψ p * (1 - p ^ 2 / m2) ^ N ≤
        ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) := by
      have hi1 : IntervalIntegrable (fun p => ψ p * (1 - p ^ 2 / m2) ^ N) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ p * (1 - p ^ 2 / m2) ^ N) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => (1 - p ^ 2 / m2) ^ N).continuousOn
        exact hc.intervalIntegrable
      have hi2 : IntervalIntegrable (fun p => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => Real.exp (-((R : ℝ) * p ^ 2))).continuousOn
        exact hc.intervalIntegrable
      refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 (fun p hp => ?_)
      have hbase_nn : 0 ≤ 1 - p ^ 2 / m2 := by
        have : p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by unfold m2; nlinarith [hp.1, hp.2])
        linarith
      have hbase_exp : 1 - p ^ 2 / m2 ≤ Real.exp (-(p ^ 2 / m2)) := by
        have := Real.add_one_le_exp (-(p ^ 2 / m2))
        linarith
      have hpow_exp : (1 - p ^ 2 / m2) ^ N ≤ Real.exp (-((R : ℝ) * p ^ 2)) := by
        calc (1 - p ^ 2 / m2) ^ N
            ≤ (Real.exp (-(p ^ 2 / m2))) ^ N := pow_le_pow_left₀ hbase_nn hbase_exp N
          _ = Real.exp ((N : ℝ) * (-(p ^ 2 / m2))) := (Real.exp_nat_mul _ N).symm
          _ = Real.exp (-((R : ℝ) * p ^ 2)) := by
              congr 1
              have hN_cast : (N : ℝ) = 4 * (R : ℝ) * (k : ℝ) ^ 2 := by unfold N; push_cast; ring
              rw [hN_cast]
              unfold m2
              have hk2_ne : (4 * (k : ℝ) ^ 2) ≠ 0 := by positivity
              field_simp [hk2_ne]
      exact mul_le_mul_of_nonneg_left hpow_exp (hψ_nn p hp)
    linarith
  -- Step 5: Let k → ∞!
  have htend : Tendsto (fun k : ℕ => I / (20 * (R : ℝ)) - |ε k|) atTop (nhds (I / (20 * (R : ℝ)))) := by
    have h1 : Tendsto (fun k : ℕ => |ε k|) atTop (nhds 0) := by
      simpa using hε_tend.abs
    simpa [sub_zero] using tendsto_const_nhds.sub h1
  have hlim : I / (20 * (R : ℝ)) ≤ ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) :=
    le_of_tendsto htend ((Filter.eventually_ge_atTop 1).mono hk_bound)
  have hmul := mul_le_mul_of_nonneg_left hlim (show (0 : ℝ) ≤ 20 * (R : ℝ) by positivity)
  have hcancel : 20 * (R : ℝ) * (I / (20 * (R : ℝ))) = I := by
    have hne : (20 * (R : ℝ)) ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-- Elementary limit: for any $\eta > 0$, $R\,e^{-R \eta^2} \to 0$ as $R \to \infty$. -/
private lemma tendsto_nat_mul_exp_neg_sq_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun R : ℕ => (R : ℝ) * Real.exp (-((R : ℝ) * η ^ 2))) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun R => by positivity) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 / η ^ 4))
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := Real.pow_div_factorial_le_exp ((R : ℝ) * η ^ 2) (by positivity) 2
  rw [Nat.factorial_two] at h
  push_cast at h
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp ((R : ℝ) * η ^ 2) := Real.exp_pos _
  have hden_pos : 0 < η ^ 4 * (R : ℝ) := by positivity
  calc (R : ℝ) * (Real.exp ((R : ℝ) * η ^ 2))⁻¹
      = (R : ℝ) / Real.exp ((R : ℝ) * η ^ 2) := by rw [div_eq_mul_inv]
    _ ≤ (R : ℝ) / (((R : ℝ) * η ^ 2) ^ 2 / 2) := by
        exact div_le_div_of_nonneg_left (le_of_lt hR_pos) (by positivity) h
    _ = 2 / η ^ 4 / (R : ℝ) := by
        have h1 : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
        have h2 : η ≠ 0 := ne_of_gt hη
        field_simp [h1, h2]

/-- **Consequence 1 (Strongest Form — Massless-Pole Integrability No-Go)**:
If $\psi \ge 0$ is continuous on $[0, 1]$, satisfies the Gaussian-moment obstruction
$\int_0^1 \psi \le 20 R \int_0^1 \psi(p) e^{-R p^2}\,dp$ for all $R \ge 1$, AND $\psi(p)/p^2$
is integrable on $(0, 1]$, then $\psi(p) = 0$ for ALL $p \in [0, 1]$! -/
theorem eq_zero_of_gaussian_bound_pole_integrable {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hgauss : ∀ R : ℕ, 1 ≤ R →
      ∫ p in (0 : ℝ)..1, ψ p ≤
        20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)))
    (hpole_int : IntegrableOn (fun p : ℝ => ψ p / p ^ 2) (Set.Ioc 0 1) volume) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 := by
  set I : ℝ := ∫ p in (0 : ℝ)..1, ψ p
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one (fun p hp => hψ_nn p hp)
  -- Step 1: For EVERY η ∈ (0, 1), show I ≤ 20 * ∫ p in Ioc 0 η, ψ p / p^2
  have hη_bound : ∀ η : ℝ, 0 < η → η < 1 →
      I ≤ 20 * ∫ p in Set.Ioc (0 : ℝ) η, ψ p / p ^ 2 := by
    intro η hη0 hη1
    have hR_step : ∀ R : ℕ, 1 ≤ R →
        I ≤ 20 * (∫ p in Set.Ioc (0 : ℝ) η, ψ p / p ^ 2) +
          20 * ((R : ℝ) * Real.exp (-((R : ℝ) * η ^ 2))) * I := by
      intro R hR
      have hg := hgauss R hR
      have hc_all : ContinuousOn (fun p : ℝ => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) (Set.Icc 0 1) :=
        hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => Real.exp (-((R : ℝ) * p ^ 2))).continuousOn
      have hi_left : IntervalIntegrable (fun p => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) volume 0 η :=
        (hc_all.mono (by
          rw [Set.uIcc_of_le (le_of_lt hη0)]; intro t ht; exact ⟨ht.1, le_trans ht.2 (le_of_lt hη1)⟩)).intervalIntegrable
      have hi_right : IntervalIntegrable (fun p => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) volume η 1 :=
        (hc_all.mono (by
          rw [Set.uIcc_of_le (le_of_lt hη1)]; intro t ht; exact ⟨le_trans (le_of_lt hη0) ht.1, ht.2⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right] at hg
      -- Bound the [0, η] piece by (1/R) * ∫_{Ioc 0 η} ψ(p)/p^2
      have hleft_le : (R : ℝ) * ∫ p in (0 : ℝ)..η, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤
          ∫ p in Set.Ioc (0 : ℝ) η, ψ p / p ^ 2 := by
        rw [intervalIntegral.integral_of_le (le_of_lt hη0), ← MeasureTheory.integral_const_mul]
        have hsub : Set.Ioc (0 : ℝ) η ⊆ Set.Ioc (0 : ℝ) 1 :=
          Set.Ioc_subset_Ioc_right (le_of_lt hη1)
        have hpole_sub : Integrable (fun p : ℝ => ψ p / p ^ 2) (volume.restrict (Set.Ioc 0 η)) :=
          hpole_int.mono_set hsub
        have hleft_int' : Integrable (fun p : ℝ => (R : ℝ) * (ψ p * Real.exp (-((R : ℝ) * p ^ 2))))
            (volume.restrict (Set.Ioc 0 η)) := hi_left.1.const_mul _
        refine MeasureTheory.integral_mono_ae hleft_int' hpole_sub ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
        have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hp.1, le_trans hp.2 (le_of_lt hη1)⟩
        have hR_exp_le : (R : ℝ) * Real.exp (-((R : ℝ) * p ^ 2)) ≤ 1 / p ^ 2 := by
          have hu := Real.add_one_le_exp ((R : ℝ) * p ^ 2)
          rw [Real.exp_neg, ← div_eq_mul_inv]
          rw [div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hp.1)]
          linarith
        calc (R : ℝ) * (ψ p * Real.exp (-((R : ℝ) * p ^ 2)))
            = ψ p * ((R : ℝ) * Real.exp (-((R : ℝ) * p ^ 2))) := by ring
          _ ≤ ψ p * (1 / p ^ 2) := mul_le_mul_of_nonneg_left hR_exp_le (hψ_nn p hp_icc)
          _ = ψ p / p ^ 2 := by ring
      -- Bound the [η, 1] piece by exp(-R η^2) * I
      have hright_le : ∫ p in η..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤
          Real.exp (-((R : ℝ) * η ^ 2)) * I := by
        have hi_psi_r : IntervalIntegrable (fun p => Real.exp (-((R : ℝ) * η ^ 2)) * ψ p) volume η 1 := by
          have hc : ContinuousOn (fun p => Real.exp (-((R : ℝ) * η ^ 2)) * ψ p) (Set.uIcc η 1) := by
            rw [Set.uIcc_of_le (le_of_lt hη1)]
            exact continuousOn_const.mul (hψ_cont.mono (fun t ht => ⟨le_trans (le_of_lt hη0) ht.1, ht.2⟩))
          exact hc.intervalIntegrable
        have h1 : ∫ p in η..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤
            ∫ p in η..1, Real.exp (-((R : ℝ) * η ^ 2)) * ψ p := by
          refine intervalIntegral.integral_mono_on (le_of_lt hη1) hi_right hi_psi_r (fun p hp => ?_)
          have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (le_of_lt hη0) hp.1, hp.2⟩
          have hexp_le : Real.exp (-((R : ℝ) * p ^ 2)) ≤ Real.exp (-((R : ℝ) * η ^ 2)) := by
            apply Real.exp_le_exp.mpr
            have hsq : η ^ 2 ≤ p ^ 2 := by nlinarith [hp.1, hη0]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg R))
          have := mul_le_mul_of_nonneg_left hexp_le (hψ_nn p hp_icc)
          linarith
        rw [intervalIntegral.integral_const_mul] at h1
        have hpsi_le : ∫ p in η..1, ψ p ≤ I := by
          have hi0 : IntervalIntegrable ψ volume 0 η :=
            (hψ_cont.mono (by
              rw [Set.uIcc_of_le (le_of_lt hη0)]; intro t ht; exact ⟨ht.1, le_trans ht.2 (le_of_lt hη1)⟩)).intervalIntegrable
          have hi1 : IntervalIntegrable ψ volume η 1 :=
            (hψ_cont.mono (by
              rw [Set.uIcc_of_le (le_of_lt hη1)]; intro t ht; exact ⟨le_trans (le_of_lt hη0) ht.1, ht.2⟩)).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
          have h0_nn : 0 ≤ ∫ p in (0 : ℝ)..η, ψ p :=
            intervalIntegral.integral_nonneg (le_of_lt hη0)
              (fun t ht => hψ_nn t ⟨ht.1, le_trans ht.2 (le_of_lt hη1)⟩)
          unfold I; linarith
        have h2 : Real.exp (-((R : ℝ) * η ^ 2)) * ∫ p in η..1, ψ p ≤
            Real.exp (-((R : ℝ) * η ^ 2)) * I :=
          mul_le_mul_of_nonneg_left hpsi_le (le_of_lt (Real.exp_pos _))
        linarith
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith
    have htend : Tendsto (fun R : ℕ =>
        20 * (∫ p in Set.Ioc (0 : ℝ) η, ψ p / p ^ 2) +
          20 * ((R : ℝ) * Real.exp (-((R : ℝ) * η ^ 2))) * I)
        atTop (nhds (20 * ∫ p in Set.Ioc (0 : ℝ) η, ψ p / p ^ 2)) := by
      have h0 := ((tendsto_nat_mul_exp_neg_sq_zero hη0).const_mul 20).mul_const I
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend ((Filter.eventually_ge_atTop 1).mono hR_step)
  -- Step 2: Let η = 1 / (n + 2) → 0 by Dominated Convergence on Ioc 0 1!
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set F : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2))) (fun p => ψ p / p ^ 2)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n =>
    hpole_int.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bound : ∀ n : ℕ, ∀ᵐ p ∂μ, ‖F n p‖ ≤ ψ p / p ^ 2 := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    have hnn : 0 ≤ ψ p / p ^ 2 := div_nonneg (hψ_nn p ⟨le_of_lt hp.1, hp.2⟩) (sq_nonneg p)
    unfold F
    by_cases hmem : p ∈ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2))
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg hnn]
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn
  have hF_lim : ∀ᵐ p ∂μ, Tendsto (fun n : ℕ => F n p) atTop (nhds 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / p)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hlt : 1 / ((n : ℝ) + 2) < p := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / p < (n : ℝ) + 2 := lt_of_lt_of_le hN (by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith)
      rw [div_lt_iff₀ hp.1] at h1
      linarith
    have hnot : p ∉ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2)) := fun h => not_le.mpr hlt h.2
    unfold F
    rw [Set.indicator_of_notMem hnot]
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p => ψ p / p ^ 2) hF_meas hpole_int hF_bound hF_lim
  simp only [MeasureTheory.integral_zero] at hdom
  have hF_eq : ∀ n : ℕ, ∫ p, F n p ∂μ = ∫ p in Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2)), ψ p / p ^ 2 := by
    intro n
    unfold F μ
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2)) ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2)) := by
      refine Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right ?_)
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hinter]
  have hI_le_n : ∀ n : ℕ, I ≤ 20 * ∫ p, F n p ∂μ := by
    intro n
    rw [hF_eq n]
    refine hη_bound (1 / ((n : ℝ) + 2)) (by positivity) ?_
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hI_le_zero : I ≤ 0 := by
    have h20 : Tendsto (fun n : ℕ => 20 * ∫ p, F n p ∂μ) atTop (nhds 0) := by
      simpa [mul_zero] using hdom.const_mul 20
    exact ge_of_tendsto h20 (Eventually.of_forall hI_le_n)
  have hI_zero : I = 0 := le_antisymm hI_le_zero hI_nn
  exact continuousOn_eq_zero_of_integral_eq_zero hψ_cont hψ_nn hI_zero

/-- **Consequence 2 ($o(p)$ Vanishing No-Go — Optimality of $\psi(p) \sim p$ and $\log(M/m_{\mathrm{IR}})$!)**:
If $\psi \ge 0$ is continuous on $[0, 1]$, satisfies the Gaussian-moment obstruction
$\int_0^1 \psi \le 20 R \int_0^1 \psi(p) e^{-R p^2}\,dp$ for all $R \ge 1$, AND $\psi(p) = o(p)$
as $p \to 0^+$ (meaning $\forall \delta > 0,\; \exists \eta > 0,\; \forall p \in [0, 1],\; p \le \eta \to \psi(p) \le \delta p$),
then $\psi(p) = 0$ for ALL $p \in [0, 1]$! -/
theorem eq_zero_of_gaussian_bound_little_o {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hgauss : ∀ R : ℕ, 1 ≤ R →
      ∫ p in (0 : ℝ)..1, ψ p ≤
        20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)))
    (hlittle_o : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ η → ψ p ≤ δ * p) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 := by
  set I : ℝ := ∫ p in (0 : ℝ)..1, ψ p
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one (fun p hp => hψ_nn p hp)
  have hI_le_delta : ∀ δ : ℝ, 0 < δ → I ≤ 10 * δ := by
    intro δ hδ
    rcases hlittle_o δ hδ with ⟨η', hη'0, hη'⟩
    set η : ℝ := min η' 1
    have hη0 : 0 < η := lt_min hη'0 zero_lt_one
    have hη1 : η ≤ 1 := min_le_right _ _
    have hR_step : ∀ R : ℕ, 1 ≤ R →
        I ≤ 10 * δ + 20 * ((R : ℝ) * Real.exp (-((R : ℝ) * η ^ 2))) * I := by
      intro R hR
      have hg := hgauss R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
      have hc_all : ContinuousOn (fun p : ℝ => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) (Set.Icc 0 1) :=
        hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => Real.exp (-((R : ℝ) * p ^ 2))).continuousOn
      have hi_left : IntervalIntegrable (fun p => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) volume 0 η :=
        (hc_all.mono (by
          rw [Set.uIcc_of_le (le_of_lt hη0)]; intro t ht; exact ⟨ht.1, le_trans ht.2 hη1⟩)).intervalIntegrable
      have hi_right : IntervalIntegrable (fun p => ψ p * Real.exp (-((R : ℝ) * p ^ 2))) volume η 1 :=
        (hc_all.mono (by
          rw [Set.uIcc_of_le hη1]; intro t ht; exact ⟨le_trans (le_of_lt hη0) ht.1, ht.2⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right] at hg
      -- Exact integral ∫_0^η p exp(-R p^2) dp = (1 - exp(-R η^2)) / (2 R) ≤ 1 / (2 R)
      have hp_int : ∫ p in (0 : ℝ)..η, p * Real.exp (-((R : ℝ) * p ^ 2)) =
          (1 - Real.exp (-((R : ℝ) * η ^ 2))) / (2 * (R : ℝ)) := by
        have hd : ∀ p ∈ Set.uIcc (0 : ℝ) η,
            HasDerivAt (fun x : ℝ => -(1 / (2 * (R : ℝ))) * Real.exp (-((R : ℝ) * x ^ 2)))
              (p * Real.exp (-((R : ℝ) * p ^ 2))) p := by
          intro p _
          have h1 : HasDerivAt (fun x : ℝ => -((R : ℝ) * x ^ 2)) (-(2 * (R : ℝ) * p)) p := by
            have h := ((hasDerivAt_pow 2 p).const_mul (R : ℝ)).neg
            refine h.congr_deriv ?_; ring
          have h2 := (Real.hasDerivAt_exp _).comp p h1
          refine (h2.const_mul (-(1 / (2 * (R : ℝ))))).congr_deriv ?_
          have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
          field_simp [hR_ne]
        have hc : Continuous (fun p : ℝ => p * Real.exp (-((R : ℝ) * p ^ 2))) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
        simp only [sq, mul_zero, neg_zero, Real.exp_zero]
        ring
      have hleft_le : ∫ p in (0 : ℝ)..η, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤ δ / (2 * (R : ℝ)) := by
        have hi_dom : IntervalIntegrable (fun p => δ * (p * Real.exp (-((R : ℝ) * p ^ 2)))) volume 0 η :=
          (by fun_prop : Continuous fun p : ℝ => δ * (p * Real.exp (-((R : ℝ) * p ^ 2)))).intervalIntegrable _ _
        have h1 : ∫ p in (0 : ℝ)..η, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤
            ∫ p in (0 : ℝ)..η, δ * (p * Real.exp (-((R : ℝ) * p ^ 2))) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hη0) hi_left hi_dom (fun p hp => ?_)
          have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, le_trans hp.2 hη1⟩
          have hp_le : p ≤ η' := le_trans hp.2 (min_le_left _ _)
          have hψ_le := hη' p hp_icc hp_le
          have := mul_le_mul_of_nonneg_right hψ_le (le_of_lt (Real.exp_pos (-((R : ℝ) * p ^ 2))))
          linarith
        rw [intervalIntegral.integral_const_mul, hp_int] at h1
        have h2 : δ * ((1 - Real.exp (-((R : ℝ) * η ^ 2))) / (2 * (R : ℝ))) ≤ δ / (2 * (R : ℝ)) := by
          have hexp_pos : 0 < Real.exp (-((R : ℝ) * η ^ 2)) := Real.exp_pos _
          have hdiv : (1 - Real.exp (-((R : ℝ) * η ^ 2))) / (2 * (R : ℝ)) ≤ 1 / (2 * (R : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          calc δ * ((1 - Real.exp (-((R : ℝ) * η ^ 2))) / (2 * (R : ℝ)))
              ≤ δ * (1 / (2 * (R : ℝ))) := mul_le_mul_of_nonneg_left hdiv (le_of_lt hδ)
            _ = δ / (2 * (R : ℝ)) := by ring
        linarith
      have hright_le : ∫ p in η..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤
          Real.exp (-((R : ℝ) * η ^ 2)) * I := by
        have hi_psi_r : IntervalIntegrable (fun p => Real.exp (-((R : ℝ) * η ^ 2)) * ψ p) volume η 1 := by
          have hc : ContinuousOn (fun p => Real.exp (-((R : ℝ) * η ^ 2)) * ψ p) (Set.uIcc η 1) := by
            rw [Set.uIcc_of_le hη1]
            exact continuousOn_const.mul (hψ_cont.mono (fun t ht => ⟨le_trans (le_of_lt hη0) ht.1, ht.2⟩))
          exact hc.intervalIntegrable
        have h1 : ∫ p in η..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) ≤
            ∫ p in η..1, Real.exp (-((R : ℝ) * η ^ 2)) * ψ p := by
          refine intervalIntegral.integral_mono_on hη1 hi_right hi_psi_r (fun p hp => ?_)
          have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (le_of_lt hη0) hp.1, hp.2⟩
          have hexp_le : Real.exp (-((R : ℝ) * p ^ 2)) ≤ Real.exp (-((R : ℝ) * η ^ 2)) := by
            apply Real.exp_le_exp.mpr
            have hsq : η ^ 2 ≤ p ^ 2 := by nlinarith [hp.1, hη0]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg R))
          have := mul_le_mul_of_nonneg_left hexp_le (hψ_nn p hp_icc)
          linarith
        rw [intervalIntegral.integral_const_mul] at h1
        have hpsi_le : ∫ p in η..1, ψ p ≤ I := by
          have hi0 : IntervalIntegrable ψ volume 0 η :=
            (hψ_cont.mono (by
              rw [Set.uIcc_of_le (le_of_lt hη0)]; intro t ht; exact ⟨ht.1, le_trans ht.2 hη1⟩)).intervalIntegrable
          have hi1 : IntervalIntegrable ψ volume η 1 :=
            (hψ_cont.mono (by
              rw [Set.uIcc_of_le hη1]; intro t ht; exact ⟨le_trans (le_of_lt hη0) ht.1, ht.2⟩)).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
          have h0_nn : 0 ≤ ∫ p in (0 : ℝ)..η, ψ p :=
            intervalIntegral.integral_nonneg (le_of_lt hη0)
              (fun t ht => hψ_nn t ⟨ht.1, le_trans ht.2 hη1⟩)
          unfold I; linarith
        have h2 : Real.exp (-((R : ℝ) * η ^ 2)) * ∫ p in η..1, ψ p ≤
            Real.exp (-((R : ℝ) * η ^ 2)) * I :=
          mul_le_mul_of_nonneg_left hpsi_le (le_of_lt (Real.exp_pos _))
        linarith
      have hterm1 : 20 * (R : ℝ) * (δ / (2 * (R : ℝ))) = 10 * δ := by
        have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
        field_simp [hR_ne]; ring
      nlinarith
    have htend : Tendsto (fun R : ℕ =>
        10 * δ + 20 * ((R : ℝ) * Real.exp (-((R : ℝ) * η ^ 2))) * I)
        atTop (nhds (10 * δ)) := by
      have h0 := ((tendsto_nat_mul_exp_neg_sq_zero hη0).const_mul 20).mul_const I
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend ((Filter.eventually_ge_atTop 1).mono hR_step)
  have hI_le_zero : I ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have := hI_le_delta (I / 20) (by linarith)
    linarith
  exact continuousOn_eq_zero_of_integral_eq_zero hψ_cont hψ_nn (le_antisymm hI_le_zero hI_nn)

/-- **Consequence 3 (Hard-Cutoff No-Go)**:
If $\psi \ge 0$ is continuous on $[0, 1]$, satisfies the Gaussian-moment obstruction, AND
vanishes on $[0, \mu]$ for some $\mu \in (0, 1]$, then $\psi(p) = 0$ for ALL $p \in [0, 1]$! -/
theorem eq_zero_of_gaussian_bound_hard_cutoff {ψ : ℝ → ℝ} {μ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hgauss : ∀ R : ℕ, 1 ≤ R →
      ∫ p in (0 : ℝ)..1, ψ p ≤
        20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)))
    (hμ0 : 0 < μ) (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 := by
  refine eq_zero_of_gaussian_bound_little_o hψ_cont hψ_nn hgauss (fun δ hδ => ?_)
  refine ⟨μ, hμ0, fun p hp hp_le => ?_⟩
  rw [hvanish p ⟨hp.1, hp_le⟩]
  exact mul_nonneg (le_of_lt hδ) hp.1

/-! ### Section 5: Flagship 4D Hard-Cutoff, $o(p)$, & Massless-Pole Divergence No-Go Theorems

We apply our exact Bernstein–Legendre Gaussian-moment obstruction to ALL THREE families of 4D
gravitational dispersive functionals in our library:
1. **Full 4D Scalar/SUSY Gravitational Functional** (`gravPoleIntegrand 4` & `b0ImpIntegrand 4`),
2. **Full 4D Non-SUSY Spinning $R^4 + R^3$ Functional** (`spin4KernelPP`), and
3. **Full 4D Non-SUSY Spinning Pure-$R^3$ Functional** (`r3KernelPP`).
-/

/-! #### 5.1 Full 4D Scalar/SUSY Gravitational Functional (`gravPoleIntegrand 4` & `b0ImpIntegrand 4`) -/

/-- Exact Gaussian-moment obstruction for the full 4D gravitational dispersive functional:
if $C \int_0^1 \psi\,\text{gravPoleIntegrand } 4 - \int_0^1 \psi_0\,\text{b0ImpIntegrand } 4 \ge 0$
for all $m^2 \ge 2$ and all spins $J \in \mathbb{N}$, then for every integer $R \ge 1$:
$$\int_0^1 \psi(p)\,dp \le 20 R \int_0^1 \psi(p)\,e^{-R p^2}\,dp.$$ -/
theorem nogo_4d_gaussian_bound {ψ ψ0 : ℝ → ℝ} {C : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ,
      0 ≤ C * (∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J) -
        ∫ p in (0 : ℝ)..1, ψ0 p * b0ImpIntegrand 4 p m2 J)
    {R : ℕ} (hR : 1 ≤ R) :
    ∫ p in (0 : ℝ)..1, ψ p ≤
      20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) := by
  set Iψ : ℝ := ∫ p in (0 : ℝ)..1, ψ p
  set M0 : ℝ := ∫ p in (0 : ℝ)..1, |ψ0 p|
  have hIψ_nn : 0 ≤ Iψ := intervalIntegral.integral_nonneg zero_le_one (fun p hp => hψ_nn p hp)
  have hM0_nn : 0 ≤ M0 := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  refine gaussian_moment_bound_of_asymptotic_nonneg hψ_cont hψ_nn (fun R' _ => ?_) hR
  set K : ℝ := Iψ / 8 + 5 * M0 / (32 * C)
  have hK_nn : 0 ≤ K := by unfold K; positivity
  refine ⟨fun k => K / (k : ℝ) ^ 2, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => K / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat K
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hrew : (fun k : ℕ => K / (k : ℝ) ^ 2) = fun k : ℕ => (K / (k : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
      ext k; ring
    rw [hrew]
    simpa using h1.mul h2
  · intro k hk J _
    set m2 : ℝ := 4 * (k : ℝ) ^ 2
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hm2_ge4 : 4 ≤ m2 := by unfold m2; nlinarith
    have hm2_ge2 : 2 ≤ m2 := by linarith
    have hm2_pos : 0 < m2 := by linarith
    have hfunc := hpos m2 hm2_ge2 J
    -- Bound -(5 / m2) * M0 ≤ ∫ ψ0 * b0ImpIntegrand 4
    have hb0_bound : -((5 / m2) * M0) ≤ ∫ p in (0 : ℝ)..1, ψ0 p * b0ImpIntegrand 4 p m2 J := by
      have hi_b0 : IntervalIntegrable (fun p => ψ0 p * b0ImpIntegrand 4 p m2 J) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ0 p * b0ImpIntegrand 4 p m2 J) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          refine hψ0_cont.mul ?_
          unfold b0ImpIntegrand
          have hP : ContinuousOn (fun p => gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)) (Set.Icc 0 1) :=
            ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn
          have hd1 : ContinuousOn (fun p => (2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2))) (Set.Icc 0 1) :=
            (by fun_prop : Continuous fun p : ℝ => 2 * m2 - p ^ 2).continuousOn.div
              (by fun_prop : Continuous fun p : ℝ => m2 * (m2 - p ^ 2)).continuousOn
              (fun p hp => ne_of_gt (mul_pos hm2_pos (by nlinarith [hp.1, hp.2])))
          have hd2 : ContinuousOn (fun p => 2 * p ^ 4 / (m2 * (m2 ^ 2 - p ^ 4))) (Set.Icc 0 1) :=
            (by fun_prop : Continuous fun p : ℝ => 2 * p ^ 4).continuousOn.div
              (by fun_prop : Continuous fun p : ℝ => m2 * (m2 ^ 2 - p ^ 4)).continuousOn
              (fun p hp => by
                have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
                have hp4 : p ^ 4 ≤ 1 := by nlinarith [sq_nonneg p]
                exact ne_of_gt (mul_pos hm2_pos (by nlinarith)))
          exact (hd1.mul hP).sub hd2
        exact hc.intervalIntegrable
      have hi_lhs : IntervalIntegrable (fun p => -(5 / m2) * |ψ0 p|) volume 0 1 := by
        have hc : ContinuousOn (fun p => -(5 / m2) * |ψ0 p|) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hψ0_cont.abs
        exact hc.intervalIntegrable
      rw [show -((5 / m2) * M0) = ∫ p in (0 : ℝ)..1, -(5 / m2) * |ψ0 p| by
        rw [intervalIntegral.integral_const_mul]; ring]
      refine intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_b0 (fun p hp => ?_)
      have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      have hp4 : p ^ 4 ≤ 1 := by nlinarith [sq_nonneg p]
      have hP_abs : |gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)| ≤ 1 := by
        have hdiv : 2 * p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by linarith)
        have hdiv0 : 0 ≤ 2 * p ^ 2 / m2 := div_nonneg (by positivity) (le_of_lt hm2_pos)
        exact abs_legendreP_le_one J (by linarith) (by linarith)
      have hb0_abs : |b0ImpIntegrand 4 p m2 J| ≤ 5 / m2 := by
        unfold b0ImpIntegrand
        have h1 : |(2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2)) * gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)| ≤ 4 / m2 := by
          rw [abs_mul]
          have hfrac_nn : 0 ≤ (2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2)) :=
            div_nonneg (by linarith) (mul_nonneg (le_of_lt hm2_pos) (by linarith))
          rw [abs_of_nonneg hfrac_nn]
          have hfrac_le : (2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2)) ≤ 4 / m2 := by
            rw [div_le_div_iff₀ (mul_pos hm2_pos (by linarith)) hm2_pos]
            nlinarith [sq_nonneg p]
          nlinarith [abs_nonneg (gegenbauerP 4 J (1 - 2 * p ^ 2 / m2))]
        have h2 : |2 * p ^ 4 / (m2 * (m2 ^ 2 - p ^ 4))| ≤ 1 / m2 := by
          have hnn : 0 ≤ 2 * p ^ 4 / (m2 * (m2 ^ 2 - p ^ 4)) :=
            div_nonneg (by positivity) (mul_nonneg (le_of_lt hm2_pos) (by nlinarith))
          rw [abs_of_nonneg hnn, div_le_div_iff₀ (mul_pos hm2_pos (by nlinarith)) hm2_pos]
          nlinarith
        have htri := abs_sub ((2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2)) *
          gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)) (2 * p ^ 4 / (m2 * (m2 ^ 2 - p ^ 4)))
        have hsum : 4 / m2 + 1 / m2 = 5 / m2 := by ring
        linarith
      have hprod_le : |ψ0 p * b0ImpIntegrand 4 p m2 J| ≤ (5 / m2) * |ψ0 p| := by
        rw [abs_mul]
        calc |ψ0 p| * |b0ImpIntegrand 4 p m2 J|
            ≤ |ψ0 p| * (5 / m2) := mul_le_mul_of_nonneg_left hb0_abs (abs_nonneg _)
          _ = (5 / m2) * |ψ0 p| := mul_comm _ _
      have hneg := neg_abs_le (ψ0 p * b0ImpIntegrand 4 p m2 J)
      linarith
    -- Compare gravPoleIntegrand 4 p m2 J = (2 m2 - p^2) * P_J with 2 m2 * P_J
    have hpole_split :
        ∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J ≤
          2 * m2 * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) + Iψ := by
      have hi1 : IntervalIntegrable (fun p => ψ p * gravPoleIntegrand 4 p m2 J) volume 0 1 := by
        have hc : ContinuousOn (fun p => ψ p * gravPoleIntegrand 4 p m2 J) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          unfold gravPoleIntegrand
          exact hψ_cont.mul ((by fun_prop : Continuous fun p : ℝ => 2 * m2 - p ^ 2).continuousOn.mul
            ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)
        exact hc.intervalIntegrable
      have hi2 : IntervalIntegrable (fun p => 2 * m2 * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) + ψ p) volume 0 1 := by
        have hc : ContinuousOn (fun p => 2 * m2 * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) + ψ p) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact (continuousOn_const.mul (hψ_cont.mul
            ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)).add hψ_cont
        exact hc.intervalIntegrable
      have hi2a : IntervalIntegrable (fun p => 2 * m2 * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2))) volume 0 1 := by
        have hc : ContinuousOn (fun p => 2 * m2 * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2))) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact continuousOn_const.mul (hψ_cont.mul
            ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)
        exact hc.intervalIntegrable
      have hi2b : IntervalIntegrable ψ volume 0 1 := by
        rw [← Set.uIcc_of_le zero_le_one] at hψ_cont; exact hψ_cont.intervalIntegrable
      have hmono : ∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J ≤
          ∫ p in (0 : ℝ)..1, (2 * m2 * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) + ψ p) := by
        refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 (fun p hp => ?_)
        have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
        have hP_abs : |legendreP J (1 - 2 * p ^ 2 / m2)| ≤ 1 := by
          have hdiv : 2 * p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by linarith)
          have hdiv0 : 0 ≤ 2 * p ^ 2 / m2 := div_nonneg (by positivity) (le_of_lt hm2_pos)
          exact abs_legendreP_le_one J (by linarith) (by linarith)
        have hP_ge : -1 ≤ legendreP J (1 - 2 * p ^ 2 / m2) := (abs_le.mp hP_abs).1
        unfold gravPoleIntegrand legendreP
        have hdiff : (2 * m2 * (ψ p * gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)) + ψ p) -
            ψ p * ((2 * m2 - p ^ 2) * gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)) =
            ψ p * (1 + p ^ 2 * gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)) := by ring
        have hinner : 0 ≤ 1 + p ^ 2 * gegenbauerP 4 J (1 - 2 * p ^ 2 / m2) := by
          change 0 ≤ 1 + p ^ 2 * legendreP J (1 - 2 * p ^ 2 / m2)
          nlinarith [sq_nonneg p]
        have hnn : 0 ≤ ψ p * (1 + p ^ 2 * gegenbauerP 4 J (1 - 2 * p ^ 2 / m2)) :=
          mul_nonneg (hψ_nn p hp) hinner
        linarith
      rw [intervalIntegral.integral_add hi2a hi2b, intervalIntegral.integral_const_mul] at hmono
      exact hmono
    -- Divide by 2 * C * m2 > 0!
    have hcomb : 0 ≤ C * (2 * m2 * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) + Iψ) +
        (5 / m2) * M0 := by nlinarith
    have h2Cm2 : 0 < 2 * C * m2 := by positivity
    have hdiv := div_nonneg hcomb (le_of_lt h2Cm2)
    have hsimp :
        (C * (2 * m2 * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) + Iψ) + (5 / m2) * M0) /
          (2 * C * m2) =
        (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) +
          Iψ / (2 * m2) + 5 * M0 / (2 * C * m2 ^ 2) := by
      have hC_ne : C ≠ 0 := ne_of_gt hC
      have hm_ne : m2 ≠ 0 := ne_of_gt hm2_pos
      field_simp [hC_ne, hm_ne]
    rw [hsimp] at hdiv
    have hK_ge : Iψ / (2 * m2) + 5 * M0 / (2 * C * m2 ^ 2) ≤ K / (k : ℝ) ^ 2 := by
      unfold K m2
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      have hk4_ge : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith
      have h1 : Iψ / (2 * (4 * (k : ℝ) ^ 2)) = (Iψ / 8) / (k : ℝ) ^ 2 := by ring
      have h2 : 5 * M0 / (2 * C * (4 * (k : ℝ) ^ 2) ^ 2) ≤ (5 * M0 / (32 * C)) / (k : ℝ) ^ 2 := by
        have hrw : 5 * M0 / (2 * C * (4 * (k : ℝ) ^ 2) ^ 2) =
            (5 * M0 / (32 * C)) / (k : ℝ) ^ 4 := by ring
        rw [hrw]
        exact div_le_div_of_nonneg_left (by positivity) hk2_pos hk4_ge
      rw [h1, add_div]
      linarith
    linarith

/-- **FLAGSHIP 4D MASSLESS-POLE INTEGRABILITY NO-GO THEOREM** (`nogo_4d_pole_integrable`, Theorem N(c2)):
Let $\psi, \psi_0$ be continuous on $[0, 1]$ with $\psi \ge 0$ and $C > 0$. If the full 4D
gravitational dispersive functional is nonnegative for all $m^2 \ge 2$ and all spins $J \in \mathbb{N}$,
AND $\psi(p)/p^2$ is integrable on $(0, 1]$ (meaning a raw massless graviton pole $1/p^2$ would give
a finite UV bound without an IR regulator), then **$\psi(p) = 0$ identically on $[0, 1]$**!

This formally proves inside Lean 4 that an IR-regulated graviton pole down to $p = 0$ is
**mathematically unavoidable in $D = 4$**! -/
theorem nogo_4d_pole_integrable {ψ ψ0 : ℝ → ℝ} {C : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ,
      0 ≤ C * (∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J) -
        ∫ p in (0 : ℝ)..1, ψ0 p * b0ImpIntegrand 4 p m2 J)
    (hpole_int : IntegrableOn (fun p : ℝ => ψ p / p ^ 2) (Set.Ioc 0 1) volume) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_pole_integrable hψ_cont hψ_nn
    (fun _ hR => nogo_4d_gaussian_bound hψ_cont hψ0_cont hψ_nn hC hpos hR) hpole_int

/-- **FLAGSHIP 4D $o(p)$ VANISHING NO-GO THEOREM** (`nogo_4d_little_o`, Theorem N(c1)):
Any continuous nonnegative 4D admissible weight $\psi \ge 0$ obeying $\psi(p) = o(p)$ as $p \to 0^+$
must vanish identically on $[0, 1]$ — proving that $\psi(p) \sim p$ and logarithmic IR growth
$\log(M / m_{\mathrm{IR}})$ are **mathematically optimal in $D = 4$**! -/
theorem nogo_4d_little_o {ψ ψ0 : ℝ → ℝ} {C : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ,
      0 ≤ C * (∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J) -
        ∫ p in (0 : ℝ)..1, ψ0 p * b0ImpIntegrand 4 p m2 J)
    (hlittle_o : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ η → ψ p ≤ δ * p) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_little_o hψ_cont hψ_nn
    (fun _ hR => nogo_4d_gaussian_bound hψ_cont hψ0_cont hψ_nn hC hpos hR) hlittle_o

/-- **FLAGSHIP 4D HARD-CUTOFF IR OBSTRUCTION THEOREM** (`nogo_4d_hard_cutoff`, Theorem N(b)):
No non-trivial continuous nonnegative weight $\psi \ge 0$ supported on $[\mu, 1]$ ($\mu > 0$,
vanishing on $[0, \mu]$) can keep the full 4D gravitational dispersive functional
$C \int_0^1 \psi\,\text{gravPoleIntegrand } 4 - \int_0^1 \psi_0\,\text{b0ImpIntegrand } 4 \ge 0$
for all masses $m^2 \ge 2$ and all spins $J \in \mathbb{N}$! -/
theorem nogo_4d_hard_cutoff {ψ ψ0 : ℝ → ℝ} {C μ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C) (hμ0 : 0 < μ)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ,
      0 ≤ C * (∫ p in (0 : ℝ)..1, ψ p * gravPoleIntegrand 4 p m2 J) -
        ∫ p in (0 : ℝ)..1, ψ0 p * b0ImpIntegrand 4 p m2 J) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_hard_cutoff hψ_cont hψ_nn
    (fun _ hR => nogo_4d_gaussian_bound hψ_cont hψ0_cont hψ_nn hC hpos hR) hμ0 hvanish

/-! #### 5.2 Full 4D Non-SUSY Spinning $R^4 + R^3$ Functional (`spin4KernelPP`) -/

/-- Exact Gaussian-moment obstruction for the full 4D non-SUSY spinning $R^4 + R^3$ functional
(`spin4KernelPP ψ ψ0 C γ₁ lam m2 J ≥ 0` for all $m^2 \ge 2$ and all $J \in \mathbb{N}$). -/
theorem nogo_4d_spinning_r4_gaussian_bound {ψ ψ0 : ℝ → ℝ} {C γ₁ lam : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ spin4KernelPP ψ ψ0 C γ₁ lam m2 J)
    {R : ℕ} (hR : 1 ≤ R) :
    ∫ p in (0 : ℝ)..1, ψ p ≤
      20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) := by
  set M0 : ℝ := ∫ p in (0 : ℝ)..1, |ψ0 p|
  have hM0_nn : 0 ≤ M0 := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  refine gaussian_moment_bound_of_asymptotic_nonneg hψ_cont hψ_nn (fun R' hR' => ?_) hR
  set K : ℝ := M0 / (4 * C) + (|γ₁| + 20 * |lam - γ₁| * (R' : ℝ) ^ 2) / (64 * C)
  have hK_nn : 0 ≤ K := by unfold K; positivity
  refine ⟨fun k => K / (k : ℝ) ^ 2, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => K / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat K
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hrew : (fun k : ℕ => K / (k : ℝ) ^ 2) = fun k : ℕ => (K / (k : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
      ext k; ring
    rw [hrew]
    simpa using h1.mul h2
  · intro k hk J hJN
    set m2 : ℝ := 4 * (k : ℝ) ^ 2
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hR'_ge1 : (1 : ℝ) ≤ (R' : ℝ) := Nat.one_le_cast.mpr hR'
    have hm2_ge4 : 4 ≤ m2 := by unfold m2; nlinarith
    have hm2_pos : 0 < m2 := by linarith
    have hfunc := hpos m2 (by linarith) J
    unfold spin4KernelPP at hfunc
    have hi_pole : IntervalIntegrable (fun p => C * ψ p * poleIntegrandPP p m2 J) volume 0 1 := by
      have hc : ContinuousOn (fun p => C * ψ p * poleIntegrandPP p m2 J) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        unfold poleIntegrandPP
        exact (continuousOn_const.mul hψ_cont).mul
          (continuousOn_const.mul ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn)
      exact hc.intervalIntegrable
    have hi_ruleA : IntervalIntegrable (fun p => ψ0 p * ruleAImpIntegrandPP p m2 J) volume 0 1 := by
      have hc : ContinuousOn (fun p => ψ0 p * ruleAImpIntegrandPP p m2 J) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        unfold ruleAImpIntegrandPP
        refine hψ0_cont.mul ?_
        have hnum : ContinuousOn (fun p => legendreP J (1 - 2 * p ^ 2 / m2) - p ^ 4 / m2 ^ 2) (Set.Icc 0 1) :=
          ((gegenbauerP_continuous 4 J).comp (by fun_prop)).continuousOn.sub
            (by fun_prop : Continuous fun p : ℝ => p ^ 4 / m2 ^ 2).continuousOn
        exact hnum.div (by fun_prop : Continuous fun p : ℝ => m2 - p ^ 2).continuousOn
          (fun p hp => ne_of_gt (by nlinarith [hp.1, hp.2]))
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_sub hi_pole hi_ruleA] at hfunc
    have hpole_eq : ∫ p in (0 : ℝ)..1, C * ψ p * poleIntegrandPP p m2 J =
        (C * m2) * ∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2) := by
      have hrew : (fun p => C * ψ p * poleIntegrandPP p m2 J) =
          fun p => (C * m2) * (ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) := by
        ext p; unfold poleIntegrandPP; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hpole_eq] at hfunc
    -- Bound -(1 / k^2) * M0 ≤ ∫ ψ0 * ruleAImpIntegrandPP
    have hruleA_bound : -((1 / (k : ℝ) ^ 2) * M0) ≤ ∫ p in (0 : ℝ)..1, ψ0 p * ruleAImpIntegrandPP p m2 J := by
      have hi_lhs : IntervalIntegrable (fun p => -(1 / (k : ℝ) ^ 2) * |ψ0 p|) volume 0 1 := by
        have hc : ContinuousOn (fun p => -(1 / (k : ℝ) ^ 2) * |ψ0 p|) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hψ0_cont.abs
        exact hc.intervalIntegrable
      rw [show -((1 / (k : ℝ) ^ 2) * M0) = ∫ p in (0 : ℝ)..1, -(1 / (k : ℝ) ^ 2) * |ψ0 p| by
        rw [intervalIntegral.integral_const_mul]; ring]
      refine intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_ruleA (fun p hp => ?_)
      have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      have hp4 : p ^ 4 ≤ 1 := by nlinarith [sq_nonneg p]
      have hP_abs : |legendreP J (1 - 2 * p ^ 2 / m2)| ≤ 1 := by
        have hdiv : 2 * p ^ 2 / m2 ≤ 1 := (div_le_one hm2_pos).mpr (by linarith)
        have hdiv0 : 0 ≤ 2 * p ^ 2 / m2 := div_nonneg (by positivity) (le_of_lt hm2_pos)
        exact abs_legendreP_le_one J (by linarith) (by linarith)
      have hr_abs : |ruleAImpIntegrandPP p m2 J| ≤ 1 / (k : ℝ) ^ 2 := by
        unfold ruleAImpIntegrandPP
        rw [abs_div, abs_of_pos (show 0 < m2 - p ^ 2 by linarith)]
        have hnum_le : |legendreP J (1 - 2 * p ^ 2 / m2) - p ^ 4 / m2 ^ 2| ≤ 2 := by
          have h1 : |p ^ 4 / m2 ^ 2| ≤ 1 := by
            rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
            nlinarith
          linarith [abs_sub (legendreP J (1 - 2 * p ^ 2 / m2)) (p ^ 4 / m2 ^ 2)]
        have hden_ge : 2 * (k : ℝ) ^ 2 ≤ m2 - p ^ 2 := by unfold m2; nlinarith
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have hprod_le : |ψ0 p * ruleAImpIntegrandPP p m2 J| ≤ (1 / (k : ℝ) ^ 2) * |ψ0 p| := by
        rw [abs_mul]
        calc |ψ0 p| * |ruleAImpIntegrandPP p m2 J|
            ≤ |ψ0 p| * (1 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hr_abs (abs_nonneg _)
          _ = (1 / (k : ℝ) ^ 2) * |ψ0 p| := mul_comm _ _
      have hneg := neg_abs_le (ψ0 p * ruleAImpIntegrandPP p m2 J)
      linarith
    -- Bound the tail term (γ₁ + (lam - γ₁) * J(J+1)) / m2^2
    have htail_bound : (γ₁ + (lam - γ₁) * ((J : ℝ) * ((J : ℝ) + 1))) / m2 ^ 2 ≤
        (|γ₁| + 20 * |lam - γ₁| * (R' : ℝ) ^ 2 * (k : ℝ) ^ 4) / m2 ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg m2)
      have hJ_le : (J : ℝ) ≤ 4 * (R' : ℝ) * (k : ℝ) ^ 2 := by
        have := Nat.cast_le (α := ℝ).mpr hJN
        push_cast at this; linarith
      have hJJ_le : (J : ℝ) * ((J : ℝ) + 1) ≤ 20 * (R' : ℝ) ^ 2 * (k : ℝ) ^ 4 := by
        have h1 : (J : ℝ) + 1 ≤ 5 * (R' : ℝ) * (k : ℝ) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) J]
      have hterm1 : γ₁ ≤ |γ₁| := le_abs_self _
      have hterm2 : (lam - γ₁) * ((J : ℝ) * ((J : ℝ) + 1)) ≤
          |lam - γ₁| * (20 * (R' : ℝ) ^ 2 * (k : ℝ) ^ 4) := by
        calc (lam - γ₁) * ((J : ℝ) * ((J : ℝ) + 1))
            ≤ |lam - γ₁| * ((J : ℝ) * ((J : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |lam - γ₁| * (20 * (R' : ℝ) ^ 2 * (k : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hJJ_le (abs_nonneg _)
      linarith
    -- Divide by C * m2 > 0!
    have hCm2_pos : 0 < C * m2 := by positivity
    have hcomb : 0 ≤ (C * m2) * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) +
        (1 / (k : ℝ) ^ 2) * M0 +
        (|γ₁| + 20 * |lam - γ₁| * (R' : ℝ) ^ 2 * (k : ℝ) ^ 4) / m2 ^ 2 := by linarith
    have hdiv := div_nonneg hcomb (le_of_lt hCm2_pos)
    have hsimp :
        ((C * m2) * (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) +
          (1 / (k : ℝ) ^ 2) * M0 +
          (|γ₁| + 20 * |lam - γ₁| * (R' : ℝ) ^ 2 * (k : ℝ) ^ 4) / m2 ^ 2) / (C * m2) =
        (∫ p in (0 : ℝ)..1, ψ p * legendreP J (1 - 2 * p ^ 2 / m2)) +
          M0 / (4 * C * (k : ℝ) ^ 4) +
          |γ₁| / (64 * C * (k : ℝ) ^ 6) +
          20 * |lam - γ₁| * (R' : ℝ) ^ 2 / (64 * C * (k : ℝ) ^ 2) := by
      unfold m2
      have hC_ne : C ≠ 0 := ne_of_gt hC
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp [hC_ne, hk_ne]; ring
    rw [hsimp] at hdiv
    have hK_ge :
        M0 / (4 * C * (k : ℝ) ^ 4) + |γ₁| / (64 * C * (k : ℝ) ^ 6) +
          20 * |lam - γ₁| * (R' : ℝ) ^ 2 / (64 * C * (k : ℝ) ^ 2) ≤
        K / (k : ℝ) ^ 2 := by
      unfold K
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      have hk4_ge : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith
      have hk6_ge : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := by nlinarith [sq_nonneg ((k : ℝ) ^ 2)]
      have h1 : M0 / (4 * C * (k : ℝ) ^ 4) ≤ (M0 / (4 * C)) / (k : ℝ) ^ 2 := by
        rw [show M0 / (4 * C * (k : ℝ) ^ 4) = (M0 / (4 * C)) / (k : ℝ) ^ 4 by ring]
        exact div_le_div_of_nonneg_left (by positivity) hk2_pos hk4_ge
      have h2 : |γ₁| / (64 * C * (k : ℝ) ^ 6) ≤ (|γ₁| / (64 * C)) / (k : ℝ) ^ 2 := by
        rw [show |γ₁| / (64 * C * (k : ℝ) ^ 6) = (|γ₁| / (64 * C)) / (k : ℝ) ^ 6 by ring]
        exact div_le_div_of_nonneg_left (by positivity) hk2_pos hk6_ge
      have h3 : 20 * |lam - γ₁| * (R' : ℝ) ^ 2 / (64 * C * (k : ℝ) ^ 2) =
          (20 * |lam - γ₁| * (R' : ℝ) ^ 2 / (64 * C)) / (k : ℝ) ^ 2 := by ring
      have h4 : (M0 / (4 * C) + (|γ₁| + 20 * |lam - γ₁| * (R' : ℝ) ^ 2) / (64 * C)) / (k : ℝ) ^ 2 =
          (M0 / (4 * C)) / (k : ℝ) ^ 2 + (|γ₁| / (64 * C)) / (k : ℝ) ^ 2 +
            (20 * |lam - γ₁| * (R' : ℝ) ^ 2 / (64 * C)) / (k : ℝ) ^ 2 := by ring
      linarith
    linarith

/-- **4D Non-SUSY Spinning $R^4 + R^3$ Massless-Pole Integrability No-Go** (`nogo_4d_spinning_r4_pole_integrable`). -/
theorem nogo_4d_spinning_r4_pole_integrable {ψ ψ0 : ℝ → ℝ} {C γ₁ lam : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ spin4KernelPP ψ ψ0 C γ₁ lam m2 J)
    (hpole_int : IntegrableOn (fun p : ℝ => ψ p / p ^ 2) (Set.Ioc 0 1) volume) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_pole_integrable hψ_cont hψ_nn
    (fun _ hR => nogo_4d_spinning_r4_gaussian_bound hψ_cont hψ0_cont hψ_nn hC hpos hR) hpole_int

/-- **4D Non-SUSY Spinning $R^4 + R^3$ $o(p)$ Vanishing No-Go** (`nogo_4d_spinning_r4_little_o`). -/
theorem nogo_4d_spinning_r4_little_o {ψ ψ0 : ℝ → ℝ} {C γ₁ lam : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ spin4KernelPP ψ ψ0 C γ₁ lam m2 J)
    (hlittle_o : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ η → ψ p ≤ δ * p) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_little_o hψ_cont hψ_nn
    (fun _ hR => nogo_4d_spinning_r4_gaussian_bound hψ_cont hψ0_cont hψ_nn hC hpos hR) hlittle_o

/-- **4D Non-SUSY Spinning $R^4 + R^3$ Hard-Cutoff No-Go** (`nogo_4d_spinning_r4_hard_cutoff`). -/
theorem nogo_4d_spinning_r4_hard_cutoff {ψ ψ0 : ℝ → ℝ} {C γ₁ lam μ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ0_cont : ContinuousOn ψ0 (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC : 0 < C) (hμ0 : 0 < μ)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ spin4KernelPP ψ ψ0 C γ₁ lam m2 J) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_hard_cutoff hψ_cont hψ_nn
    (fun _ hR => nogo_4d_spinning_r4_gaussian_bound hψ_cont hψ0_cont hψ_nn hC hpos hR) hμ0 hvanish

/-! #### 5.3 Full 4D Non-SUSY Spinning Pure-$R^3$ Functional (`r3KernelPP`) -/

/-- Exact Gaussian-moment obstruction for the full 4D non-SUSY spinning pure-$R^3$ functional
(`r3KernelPP ψ C3 m2 J ≥ 0` for all $m^2 \ge 2$ and all $J \in \mathbb{N}$). -/
theorem nogo_4d_spinning_r3_gaussian_bound {ψ : ℝ → ℝ} {C3 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC3 : 0 < C3)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ r3KernelPP ψ C3 m2 J)
    {R : ℕ} (hR : 1 ≤ R) :
    ∫ p in (0 : ℝ)..1, ψ p ≤
      20 * (R : ℝ) * ∫ p in (0 : ℝ)..1, ψ p * Real.exp (-((R : ℝ) * p ^ 2)) := by
  refine nogo_4d_spinning_r4_gaussian_bound (ψ0 := fun _ => 0) (C := C3) (γ₁ := 0) (lam := 1)
    hψ_cont continuousOn_const hψ_nn hC3 (fun m2 hm2 J => ?_) hR
  have h := hpos m2 hm2 J
  unfold r3KernelPP at h
  unfold spin4KernelPP
  have hrew : (fun p => C3 * ψ p * poleIntegrandPP p m2 J - (0 : ℝ) * ruleAImpIntegrandPP p m2 J) =
      fun p => C3 * (ψ p * poleIntegrandPP p m2 J) := by ext p; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  simpa using h

/-- **4D Non-SUSY Spinning Pure-$R^3$ Massless-Pole Integrability No-Go** (`nogo_4d_spinning_r3_pole_integrable`). -/
theorem nogo_4d_spinning_r3_pole_integrable {ψ : ℝ → ℝ} {C3 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC3 : 0 < C3)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ r3KernelPP ψ C3 m2 J)
    (hpole_int : IntegrableOn (fun p : ℝ => ψ p / p ^ 2) (Set.Ioc 0 1) volume) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_pole_integrable hψ_cont hψ_nn
    (fun _ hR => nogo_4d_spinning_r3_gaussian_bound hψ_cont hψ_nn hC3 hpos hR) hpole_int

/-- **4D Non-SUSY Spinning Pure-$R^3$ $o(p)$ Vanishing No-Go** (`nogo_4d_spinning_r3_little_o`). -/
theorem nogo_4d_spinning_r3_little_o {ψ : ℝ → ℝ} {C3 : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC3 : 0 < C3)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ r3KernelPP ψ C3 m2 J)
    (hlittle_o : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ η → ψ p ≤ δ * p) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_little_o hψ_cont hψ_nn
    (fun _ hR => nogo_4d_spinning_r3_gaussian_bound hψ_cont hψ_nn hC3 hpos hR) hlittle_o

/-- **4D Non-SUSY Spinning Pure-$R^3$ Hard-Cutoff No-Go** (`nogo_4d_spinning_r3_hard_cutoff`). -/
theorem nogo_4d_spinning_r3_hard_cutoff {ψ : ℝ → ℝ} {C3 μ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ p)
    (hC3 : 0 < C3) (hμ0 : 0 < μ)
    (hvanish : ∀ p ∈ Set.Icc (0 : ℝ) μ, ψ p = 0)
    (hpos : ∀ m2 : ℝ, 2 ≤ m2 → ∀ J : ℕ, 0 ≤ r3KernelPP ψ C3 m2 J) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ψ p = 0 :=
  eq_zero_of_gaussian_bound_hard_cutoff hψ_cont hψ_nn
    (fun _ hR => nogo_4d_spinning_r3_gaussian_bound hψ_cont hψ_nn hC3 hpos hR) hμ0 hvanish

/-! ### Section 6: World-Record Tier-4 Certified Unconditional 4D Non-SUSY Spinning $R^4$ & $R^3$ Bounds

With Fable's Tier-4 Beta-hat wavepackets (`theory/nogo_4d_and_sharp_spinning.md` §2 &
`theory/verify/phase9_certificates.json`):
- $v_{\mathrm{tier4}}(p) = \frac{1}{20}(1 - p)^9 (20 + 115 p + 315 p^2 + 518 p^3 + 462 p^4)$,
  $\psi_{\mathrm{tier4}}(p) = p\,v_{\mathrm{tier4}}(p)$,
- $u_{0,\mathrm{tier4}}(p) = (1 - p)^{10} (1 + 7 p + 24 p^2 + 38 p^3 + 62 p^4)$,
  $\psi_{0,\mathrm{tier4}}(p) = p\,u_{0,\mathrm{tier4}}(p)$,
- $C = \frac{120}{91}$, $N_0 = \frac{93}{3640}$, $\gamma_1 = \frac{133}{79560}$,
  $I_4 = \frac{1769}{71400}$, $\int_0^1 \psi_{\mathrm{tier4}} = \frac{2}{75}$,
  $\lambda = \frac{617}{86632}$, $C_3 = \frac{71400}{1769}$,

whose `(++)` pole hat density is the single nonnegative monomial
$\nu[v_{\mathrm{tier4}}](p) = 36036\,p^5(1 - p)^6 \ge 0$, three strictly positive integer Bernstein
certificates (34 / 65 / 62 terms) prove for ALL infinite convergent 4D non-SUSY spinning UV towers
under $H_{\mathrm{IR}}$:
- **$R^4$ World Record**: $\frac{1600}{31} \approx \mathbf{51.61}$ (**53.5% sharper** than `9438 / 85 ≈ 111.04`!)
- **$R^3$ World Record**: $\frac{71400}{1769} \approx \mathbf{40.36}$ (**59.0% sharper** than `6006 / 61 ≈ 98.46`!)
-/

/-- Tier-4 pole weight $v_{\mathrm{tier4}}(p) = \frac{1}{20}(1 - p)^9 (20 + 115p + 315p^2 + 518p^3 + 462p^4)$. -/
def vTier4 (p : ℝ) : ℝ :=
  (1 - p) ^ 9 * (20 + 115 * p + 315 * p ^ 2 + 518 * p ^ 3 + 462 * p ^ 4) / 20

/-- Tier-4 contact weight $u_{0,\mathrm{tier4}}(p) = (1 - p)^{10} (1 + 7p + 24p^2 + 38p^3 + 62p^4)$. -/
def u0Tier4 (p : ℝ) : ℝ :=
  (1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4)

/-- Tier-4 pole wavepacket $\psi_{\mathrm{tier4}}(p) = p\,v_{\mathrm{tier4}}(p)$. -/
def psiTier4 (p : ℝ) : ℝ := p * vTier4 p

/-- Tier-4 contact wavepacket $\psi_{0,\mathrm{tier4}}(p) = p\,u_{0,\mathrm{tier4}}(p)$. -/
def psi0Tier4 (p : ℝ) : ℝ := p * u0Tier4 p

private lemma vTier4_derivs (p : ℝ) :
    HasDerivAt vTier4
      ((1 - p) ^ 8 * (-65 - 520 * p - 1911 * p ^ 2 - 4368 * p ^ 3 - 6006 * p ^ 4) / 20) p ∧
    HasDerivAt (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
      ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20) p ∧
    HasDerivAt (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20)
      ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) p := by
  have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
  have hpow : ∀ n : ℕ, HasDerivAt (fun x : ℝ => (1 - x) ^ (n + 1))
      (-(((n + 1 : ℕ) : ℝ) * (1 - p) ^ n)) p := fun n => by
    refine (h1m.fun_pow (n + 1)).congr_deriv ?_; push_cast; ring
  have hpoly4 : ∀ c0 c1 c2 c3 c4 : ℝ,
      HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
        (c1 + 2 * c2 * p + 3 * c3 * p ^ 2 + 4 * c4 * p ^ 3) p := fun c0 c1 c2 c3 c4 => by
    have h1 := (hasDerivAt_const p c0).fun_add ((hasDerivAt_id' p).const_mul c1)
    have h2 := h1.fun_add ((hasDerivAt_pow 2 p).const_mul c2)
    have h3 := h2.fun_add ((hasDerivAt_pow 3 p).const_mul c3)
    have h4 := h3.fun_add ((hasDerivAt_pow 4 p).const_mul c4)
    refine h4.congr_deriv ?_; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold vTier4
    refine (((hpow 8).fun_mul (hpoly4 20 115 315 518 462)).div_const 20).congr_deriv ?_
    push_cast; ring
  · have hrew : (fun x : ℝ => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20) =
        fun x => (1 - x) ^ 8 * (-65 + (-520) * x + (-1911) * x ^ 2 + (-4368) * x ^ 3 + (-6006) * x ^ 4) / 20 := by
      ext x; ring
    rw [hrew]
    refine (((hpow 7).fun_mul (hpoly4 (-65) (-520) (-1911) (-4368) (-6006))).div_const 20).congr_deriv ?_
    push_cast; ring
  · have hrew : (fun x : ℝ => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20) =
        fun x => (1 - x) ^ 7 * (0 + 858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20 := by
      ext x; ring
    rw [hrew]
    refine (((hpow 6).fun_mul (hpoly4 0 858 6006 24024 72072)).div_const 20).congr_deriv ?_
    push_cast; ring

private lemma u0Tier4_derivs (p : ℝ) :
    HasDerivAt u0Tier4
      ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4)) p ∧
    HasDerivAt (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
      ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4)) p ∧
    HasDerivAt (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
      ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4)) p := by
  have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
  have hpow : ∀ n : ℕ, HasDerivAt (fun x : ℝ => (1 - x) ^ (n + 1))
      (-(((n + 1 : ℕ) : ℝ) * (1 - p) ^ n)) p := fun n => by
    refine (h1m.fun_pow (n + 1)).congr_deriv ?_; push_cast; ring
  have hpoly4 : ∀ c0 c1 c2 c3 c4 : ℝ,
      HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
        (c1 + 2 * c2 * p + 3 * c3 * p ^ 2 + 4 * c4 * p ^ 3) p := fun c0 c1 c2 c3 c4 => by
    have h1 := (hasDerivAt_const p c0).fun_add ((hasDerivAt_id' p).const_mul c1)
    have h2 := h1.fun_add ((hasDerivAt_pow 2 p).const_mul c2)
    have h3 := h2.fun_add ((hasDerivAt_pow 3 p).const_mul c3)
    have h4 := h3.fun_add ((hasDerivAt_pow 4 p).const_mul c4)
    refine h4.congr_deriv ?_; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold u0Tier4
    refine ((hpow 9).fun_mul (hpoly4 1 7 24 38 62)).congr_deriv ?_; push_cast; ring
  · have hrew : (fun x : ℝ => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4)) =
        fun x => (1 - x) ^ 9 * (-3 + (-29) * x + (-174) * x ^ 2 + (-246) * x ^ 3 + (-868) * x ^ 4) := by
      ext x; ring
    rw [hrew]
    refine ((hpow 8).fun_mul (hpoly4 (-3) (-29) (-174) (-246) (-868))).congr_deriv ?_; push_cast; ring
  · have hrew : (fun x : ℝ => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) =
        fun x => (1 - x) ^ 8 * (-2 + (-58) * x + 1176 * x ^ 2 + (-520) * x ^ 3 + 11284 * x ^ 4) := by
      ext x; ring
    rw [hrew]
    refine ((hpow 7).fun_mul (hpoly4 (-2) (-58) 1176 (-520) 11284)).congr_deriv ?_; push_cast; ring

/-- Elementary beta-moment helpers on $[0, 1]$: $\int_0^1 (1 - p)^n\,dp = \frac{1}{n + 1}$. -/
private lemma integral_one_sub_pow_q (n : ℕ) :
    ∫ p in (0 : ℝ)..1, (1 - p) ^ n = 1 / ((n : ℝ) + 1) := by
  have hd : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -((1 - x) ^ (n + 1)) / ((n : ℝ) + 1)) ((1 - p) ^ n) p := by
    intro p _
    have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
    have hpow := (h1m.fun_pow (n + 1)).neg.div_const ((n : ℝ) + 1)
    refine hpow.congr_deriv ?_
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun p : ℝ => (1 - p) ^ n).intervalIntegrable 0 1)]
  simp only [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero n), one_pow]
  ring

private lemma integral_pk_one_sub_pow_q (k n : ℕ) :
    ∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ n =
      (Nat.factorial k : ℝ) * (Nat.factorial n : ℝ) / (Nat.factorial (k + n + 1) : ℝ) := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [integral_one_sub_pow_q n, Nat.factorial_succ]
    push_cast
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hn1]
  | succ k ih =>
    have hsplit : ∀ p : ℝ, p ^ (k + 1) * (1 - p) ^ n =
        p ^ k * (1 - p) ^ n - p ^ k * (1 - p) ^ (n + 1) := by
      intro p; rw [pow_succ, pow_succ]; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun p : ℝ => p ^ k * (1 - p) ^ n).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun p : ℝ => p ^ k * (1 - p) ^ (n + 1)).intervalIntegrable 0 1),
        ih n, ih (n + 1)]
    have ha : k + 1 + n + 1 = (k + n + 1) + 1 := by omega
    have hb : k + (n + 1) + 1 = (k + n + 1) + 1 := by omega
    rw [ha, hb, Nat.factorial_succ (k + n + 1), Nat.factorial_succ k, Nat.factorial_succ n]
    push_cast
    have h1 : (Nat.factorial (k + n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((k : ℝ) + (n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + (n : ℝ) + 1 + 1) = (k : ℝ) + (n : ℝ) + 2 := by ring
    rw [h3]
    field_simp [h1, h2]
    ring

lemma integral_psiTier4 : ∫ p in (0 : ℝ)..1, psiTier4 p = 2 / 75 := by
  have h : (fun p : ℝ => psiTier4 p) =
      fun p => (1 / 20 : ℝ) * ((((20 * (p ^ 1 * (1 - p) ^ 9) + 115 * (p ^ 2 * (1 - p) ^ 9)) +
        315 * (p ^ 3 * (1 - p) ^ 9)) + 518 * (p ^ 4 * (1 - p) ^ 9)) + 462 * (p ^ 5 * (1 - p) ^ 9)) := by
    ext p; unfold psiTier4 vTier4; ring
  rw [h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pk_one_sub_pow_q 1 9, integral_pk_one_sub_pow_q 2 9, integral_pk_one_sub_pow_q 3 9,
      integral_pk_one_sub_pow_q 4 9, integral_pk_one_sub_pow_q 5 9]
  norm_num [Nat.factorial]

lemma integral_psi0Tier4 : ∫ p in (0 : ℝ)..1, psi0Tier4 p = 93 / 3640 := by
  have h : (fun p : ℝ => psi0Tier4 p) =
      fun p => (((p ^ 1 * (1 - p) ^ 10 + 7 * (p ^ 2 * (1 - p) ^ 10)) +
        24 * (p ^ 3 * (1 - p) ^ 10)) + 38 * (p ^ 4 * (1 - p) ^ 10)) + 62 * (p ^ 5 * (1 - p) ^ 10) := by
    ext p; unfold psi0Tier4 u0Tier4; ring
  rw [h,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pk_one_sub_pow_q 1 10, integral_pk_one_sub_pow_q 2 10, integral_pk_one_sub_pow_q 3 10,
      integral_pk_one_sub_pow_q 4 10, integral_pk_one_sub_pow_q 5 10]
  norm_num [Nat.factorial]

lemma integral_p2_psi0Tier4 : ∫ p in (0 : ℝ)..1, p ^ 2 * psi0Tier4 p = 133 / 79560 := by
  have h : (fun p : ℝ => p ^ 2 * psi0Tier4 p) =
      fun p => (((p ^ 3 * (1 - p) ^ 10 + 7 * (p ^ 4 * (1 - p) ^ 10)) +
        24 * (p ^ 5 * (1 - p) ^ 10)) + 38 * (p ^ 6 * (1 - p) ^ 10)) + 62 * (p ^ 7 * (1 - p) ^ 10) := by
    ext p; unfold psi0Tier4 u0Tier4; ring
  rw [h,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pk_one_sub_pow_q 3 10, integral_pk_one_sub_pow_q 4 10, integral_pk_one_sub_pow_q 5 10,
      integral_pk_one_sub_pow_q 6 10, integral_pk_one_sub_pow_q 7 10]
  norm_num [Nat.factorial]

lemma integral_psiTier4_one_sub_sq : ∫ p in (0 : ℝ)..1, psiTier4 p * (1 - p ^ 2) = 1769 / 71400 := by
  have h : (fun p : ℝ => psiTier4 p * (1 - p ^ 2)) =
      fun p => (1 / 20 : ℝ) * ((((((20 * (p ^ 1 * (1 - p) ^ 9) + 115 * (p ^ 2 * (1 - p) ^ 9)) +
        295 * (p ^ 3 * (1 - p) ^ 9)) + 403 * (p ^ 4 * (1 - p) ^ 9)) + 147 * (p ^ 5 * (1 - p) ^ 9)) -
        518 * (p ^ 6 * (1 - p) ^ 9)) - 462 * (p ^ 7 * (1 - p) ^ 9)) := by
    ext p; unfold psiTier4 vTier4; ring
  rw [h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1) ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pk_one_sub_pow_q 1 9, integral_pk_one_sub_pow_q 2 9, integral_pk_one_sub_pow_q 3 9,
      integral_pk_one_sub_pow_q 4 9, integral_pk_one_sub_pow_q 5 9, integral_pk_one_sub_pow_q 6 9,
      integral_pk_one_sub_pow_q 7 9]
  norm_num [Nat.factorial]

/-- Pointwise monotonicity bound $v_{\mathrm{tier4}}(p) \le 1$ on $[0, 1]$ (since $v_4'(p) \le 0$ and $v_4(0) = 1$!). -/
lemma vTier4_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : vTier4 p ≤ 1 := by
  have hanti : AntitoneOn vTier4 (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (by unfold vTier4; fun_prop : Continuous vTier4).continuousOn
    · exact fun x _ => (vTier4_derivs x).1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(vTier4_derivs x).1.deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have h1m : 0 ≤ 1 - x := le_of_lt (sub_pos.mpr hx.2)
      have hneg : -65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4 ≤ 0 := by
        have hpos : 0 ≤ 65 + 520 * x + 1911 * x ^ 2 + 4368 * x ^ 3 + 6006 * x ^ 4 := by positivity
        linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1m 8) hneg) (by norm_num)
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨hp0, hp1⟩ hp0
  have hv0 : vTier4 0 = 1 := by unfold vTier4; norm_num
  linarith

/-- Sharp universal IR-envelope pole integral bound for $\psi_{\mathrm{tier4}}$ (via exact FTC
monotonicity of $F(\varepsilon) = \varepsilon^{-2}\int_0^\varepsilon p v_4 + \int_\varepsilon^1 (v_4 - 1)/p$
using $v_4 \le 1$!):
$$\int_0^1 \psi_{\mathrm{tier4}}(p)\,\min\!\left(\frac{1}{p^2},\,\frac{1}{\varepsilon^2}\right)\,dp
  \le \log\!\left(\frac{1}{\varepsilon}\right) + \frac{2}{75} \qquad (\forall \varepsilon \in (0, 1]).$$ -/
theorem pole_integral_min_psiTier4_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ p in (0 : ℝ)..1, psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2) ≤
      Real.log (1 / ε) + 2 / 75 := by
  let wT4 : ℝ → ℝ := fun p =>
    (-65 + 143 * p ^ 2 - 4290 * p ^ 6 + 15444 * p ^ 7 - 25025 * p ^ 8 +
      22880 * p ^ 9 - 12285 * p ^ 10 + 3640 * p ^ 11 - 462 * p ^ 12) / 20
  have hwT4_eq : ∀ p : ℝ, p * wT4 p = vTier4 p - 1 := by
    intro p; unfold wT4 vTier4; ring
  let F : ℝ → ℝ := fun x => (1 / x ^ 2) * (∫ p in (0 : ℝ)..x, psiTier4 p) + ∫ p in x..1, wT4 p
  have hF_deriv : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt F ((2 / x ^ 3) * ∫ p in (0 : ℝ)..x, p * (1 - vTier4 p)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have hd_inv : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-2 / x ^ 3) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx_ne)
      refine h.congr_deriv ?_; field_simp [hx_ne]; ring
    have hd_int1 : HasDerivAt (fun t : ℝ => ∫ p in (0 : ℝ)..t, psiTier4 p) (psiTier4 x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((by unfold psiTier4 vTier4; fun_prop : Continuous psiTier4).intervalIntegrable 0 x)
        ((by unfold psiTier4 vTier4; fun_prop : Continuous psiTier4).stronglyMeasurableAtFilter _ _)
        (by unfold psiTier4 vTier4; fun_prop : Continuous psiTier4).continuousAt
    have hd_int2 : HasDerivAt (fun t : ℝ => ∫ p in t..1, wT4 p) (-wT4 x) x :=
      intervalIntegral.integral_hasDerivAt_left
        ((by unfold wT4; fun_prop : Continuous wT4).intervalIntegrable x 1)
        ((by unfold wT4; fun_prop : Continuous wT4).stronglyMeasurableAtFilter _ _)
        (by unfold wT4; fun_prop : Continuous wT4).continuousAt
    refine ((hd_inv.mul hd_int1).add hd_int2).congr_deriv ?_
    have hint_p : ∫ p in (0 : ℝ)..x, p = x ^ 2 / 2 := by
      have hd : ∀ p ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => t ^ 2 / 2) p p := fun p _ => by
        refine ((hasDerivAt_pow 2 p).div_const 2).congr_deriv ?_; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 x)]
      ring
    have hint_diff : ∫ p in (0 : ℝ)..x, p * (1 - vTier4 p) =
        x ^ 2 / 2 - ∫ p in (0 : ℝ)..x, psiTier4 p := by
      have hrew : (fun p : ℝ => p * (1 - vTier4 p)) = fun p => p - psiTier4 p := by
        ext p; unfold psiTier4; ring
      rw [hrew, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun p : ℝ => p).intervalIntegrable 0 x)
        ((by unfold psiTier4 vTier4; fun_prop : Continuous psiTier4).intervalIntegrable 0 x), hint_p]
    rw [hint_diff]
    have hwx : wT4 x = (vTier4 x - 1) / x := by
      have h := hwT4_eq x; field_simp [hx_ne]; linarith
    rw [hwx]; unfold psiTier4; field_simp [hx_ne]; ring
  have hF_mono : MonotoneOn F (Set.Ioc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc (0 : ℝ) 1)
    · exact fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
      rw [(hF_deriv x hx_ioc).deriv]
      refine mul_nonneg (by have := hx_ioc.1; positivity) ?_
      refine intervalIntegral.integral_nonneg (le_of_lt hx_ioc.1) (fun p hp => ?_)
      exact mul_nonneg hp.1 (by linarith [vTier4_le_one hp.1 (le_trans hp.2 hx_ioc.2)])
  have hF_le : F ε ≤ F 1 := hF_mono ⟨hε0, hε1⟩ ⟨zero_lt_one, le_rfl⟩ hε1
  have hF1 : F 1 = 2 / 75 := by
    unfold F; rw [intervalIntegral.integral_same, add_zero, integral_psiTier4]; norm_num
  have hi_left : IntervalIntegrable (fun p => psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2)) volume 0 ε := by
    have hc : IntervalIntegrable (fun p => psiTier4 p * (1 / ε ^ 2)) volume 0 ε :=
      ((by unfold psiTier4 vTier4; fun_prop : Continuous psiTier4).mul continuous_const).intervalIntegrable 0 ε
    refine hc.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [Set.uIoc_of_le (le_of_lt hε0)] at hp
    rw [min_eq_right (one_div_le_one_div_of_le (sq_pos_of_pos hp.1) (by nlinarith [hp.1, hp.2]))]
  have hi_right : IntervalIntegrable (fun p => psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2)) volume ε 1 := by
    have hc : ContinuousOn (fun p : ℝ => vTier4 p / p) (Set.uIcc ε 1) :=
      (by unfold vTier4; fun_prop : Continuous vTier4).continuousOn.div continuousOn_id
        (fun p hp => by rw [Set.uIcc_of_le hε1] at hp; exact ne_of_gt (lt_of_lt_of_le hε0 hp.1))
    refine hc.intervalIntegrable.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [Set.uIoc_of_le hε1] at hp
    have hp_pos : 0 < p := lt_trans hε0 hp.1
    rw [min_eq_left (one_div_le_one_div_of_le (sq_pos_of_pos hε0) (by nlinarith [hp.1, hε0]))]
    unfold psiTier4; field_simp [ne_of_gt hp_pos]
  have hval_left : ∫ p in (0 : ℝ)..ε, psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2) =
      (1 / ε ^ 2) * ∫ p in (0 : ℝ)..ε, psiTier4 p := by
    have hcongr : ∫ p in (0 : ℝ)..ε, psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2) =
        ∫ p in (0 : ℝ)..ε, (1 / ε ^ 2) * psiTier4 p := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with p hp
      rw [Set.uIoc_of_le (le_of_lt hε0)] at hp
      rw [min_eq_right (one_div_le_one_div_of_le (sq_pos_of_pos hp.1) (by nlinarith [hp.1, hp.2]))]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hval_right : ∫ p in ε..1, psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2) =
      Real.log (1 / ε) + ∫ p in ε..1, wT4 p := by
    have hcongr : ∫ p in ε..1, psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2) =
        ∫ p in ε..1, (1 / p + wT4 p) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with p hp
      rw [Set.uIoc_of_le hε1] at hp
      have hp_ne : p ≠ 0 := ne_of_gt (lt_trans hε0 hp.1)
      rw [min_eq_left (one_div_le_one_div_of_le (sq_pos_of_pos hε0) (by nlinarith [hp.1, hε0]))]
      have hw := hwT4_eq p; unfold psiTier4; field_simp [hp_ne]; linarith
    have hi_inv : IntervalIntegrable (fun p : ℝ => 1 / p) volume ε 1 :=
      (continuousOn_const.div continuousOn_id (fun p hp => by
        rw [Set.uIcc_of_le hε1] at hp; exact ne_of_gt (lt_of_lt_of_le hε0 hp.1))).intervalIntegrable
    have hi_w : IntervalIntegrable wT4 volume ε 1 :=
      (by unfold wT4; fun_prop : Continuous wT4).intervalIntegrable ε 1
    have hlog : ∫ p in ε..1, (1 / p : ℝ) = Real.log (1 / ε) := by
      have hd : ∀ p ∈ Set.uIcc ε 1, HasDerivAt Real.log (1 / p) p := fun p hp => by
        rw [Set.uIcc_of_le hε1] at hp
        simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hε0 hp.1))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_inv, Real.log_one, one_div, Real.log_inv]; ring
    rw [hcongr, intervalIntegral.integral_add hi_inv hi_w, hlog]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right, hval_left, hval_right]
  have heq : (1 / ε ^ 2) * (∫ p in (0 : ℝ)..ε, psiTier4 p) + (Real.log (1 / ε) + ∫ p in ε..1, wT4 p) =
      Real.log (1 / ε) + F ε := by unfold F; ring
  linarith

/-! #### Exact Rational Derivative Machinery & Tier-4 Bernstein Certificates -/

private lemma hasDerivAt_div_one_sub_zp2_pow_q {P : ℝ → ℝ} {dP z t : ℝ} (k : ℕ)
    (hP : HasDerivAt P dP t) (hd : 1 - z * t ^ 2 ≠ 0) :
    HasDerivAt (fun x => P x / (1 - z * x ^ 2) ^ k)
      ((dP * (1 - z * t ^ 2) + 2 * (k : ℝ) * z * t * P t) / (1 - z * t ^ 2) ^ (k + 1)) t := by
  have hbase : HasDerivAt (fun x : ℝ => 1 - z * x ^ 2) (-2 * z * t) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).const_mul z)
    refine h1.congr_deriv ?_; ring
  cases k with
  | zero =>
    simp only [pow_zero, div_one, Nat.cast_zero, zero_add, pow_one]
    refine hP.congr_deriv ?_; field_simp [hd]; ring
  | succ k' =>
    have hden : HasDerivAt (fun x : ℝ => (1 - z * x ^ 2) ^ (k' + 1))
        (((k' + 1 : ℕ) : ℝ) * (1 - z * t ^ 2) ^ k' * (-2 * z * t)) t := by
      simpa [Nat.add_sub_cancel] using hbase.fun_pow (k' + 1)
    have hdiv := hP.fun_div hden (pow_ne_zero (k' + 1) hd)
    refine hdiv.congr_deriv ?_
    have hpow : (1 - z * t ^ 2) ^ (k' + 1) = (1 - z * t ^ 2) ^ k' * (1 - z * t ^ 2) := by rw [pow_succ]
    have hpow2 : (1 - z * t ^ 2) ^ (k' + 2) = (1 - z * t ^ 2) ^ k' * (1 - z * t ^ 2) ^ 2 := by
      rw [pow_succ, pow_succ]; ring
    have hdk : (1 - z * t ^ 2) ^ k' ≠ 0 := pow_ne_zero k' hd
    push_cast; rw [hpow2, hpow]; field_simp [hd, hdk]; ring

private def ratWq (m : ℕ) (z : ℝ) (Q : ℝ → ℝ) (t : ℝ) : ℝ := Q t / (1 - z * t ^ 2) ^ m
private def ratN1q (m : ℕ) (z : ℝ) (Q Q1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  Q1 t * (1 - z * t ^ 2) + 2 * (m : ℝ) * z * t * Q t
private def ratW1q (m : ℕ) (z : ℝ) (Q Q1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  ratN1q m z Q Q1 t / (1 - z * t ^ 2) ^ (m + 1)
private def ratN2q (m : ℕ) (z : ℝ) (Q Q1 Q2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  Q2 t * (1 - z * t ^ 2) ^ 2 + 4 * (m : ℝ) * z * t * (1 - z * t ^ 2) * Q1 t +
    (2 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * z ^ 2 * t ^ 2) * Q t
private def ratW2q (m : ℕ) (z : ℝ) (Q Q1 Q2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  ratN2q m z Q Q1 Q2 t / (1 - z * t ^ 2) ^ (m + 2)
private def ratN2'q (m : ℕ) (z : ℝ) (Q Q1 Q2 Q3 : ℝ → ℝ) (t : ℝ) : ℝ :=
  Q3 t * (1 - z * t ^ 2) ^ 2 +
    4 * ((m : ℝ) - 1) * z * t * (1 - z * t ^ 2) * Q2 t +
    (6 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 - 10 * (m : ℝ)) * z ^ 2 * t ^ 2) * Q1 t +
    (8 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * z ^ 2 * t * Q t
private def ratN3q (m : ℕ) (z : ℝ) (Q Q1 Q2 Q3 : ℝ → ℝ) (t : ℝ) : ℝ :=
  ratN2'q m z Q Q1 Q2 Q3 t * (1 - z * t ^ 2) + 2 * ((m : ℝ) + 2) * z * t * ratN2q m z Q Q1 Q2 t
private def ratW3q (m : ℕ) (z : ℝ) (Q Q1 Q2 Q3 : ℝ → ℝ) (t : ℝ) : ℝ :=
  ratN3q m z Q Q1 Q2 Q3 t / (1 - z * t ^ 2) ^ (m + 3)

private def nuPolyq (m : ℕ) (z t q0 q1 q2 q3 : ℝ) : ℝ :=
  q0 * (-8 * (m : ℝ) ^ 3 * t ^ 4 * z ^ 3 - 16 * (m : ℝ) ^ 2 * t ^ 4 * z ^ 3 -
        8 * (m : ℝ) ^ 2 * t ^ 2 * z ^ 2 - 6 * (m : ℝ) * t ^ 4 * z ^ 3 -
        12 * (m : ℝ) * t ^ 2 * z ^ 2 + 2 * (m : ℝ) * z) +
  q1 * (12 * (m : ℝ) ^ 2 * t ^ 5 * z ^ 3 - 12 * (m : ℝ) ^ 2 * t ^ 3 * z ^ 2 +
        10 * (m : ℝ) * t ^ 5 * z ^ 3 - 8 * (m : ℝ) * t ^ 3 * z ^ 2 - 2 * (m : ℝ) * t * z) +
  q2 * (-6 * (m : ℝ) * t ^ 6 * z ^ 3 + 12 * (m : ℝ) * t ^ 4 * z ^ 2 -
        6 * (m : ℝ) * t ^ 2 * z - t ^ 6 * z ^ 3 + 3 * t ^ 4 * z ^ 2 - 3 * t ^ 2 * z + 1) +
  q3 * (t ^ 7 * z ^ 3 - 3 * t ^ 5 * z ^ 2 + 3 * t ^ 3 * z - t)

private lemma ratWq_hasDerivAt_chain (m : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {Q Q1 Q2 Q3 : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q1 t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q1 (Q2 t) t)
    (h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q2 (Q3 t) t)
    (h3c : ContinuousOn Q3 (Set.Icc (0 : ℝ) 1)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (ratWq m z Q) (ratW1q m z Q Q1 t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (ratW1q m z Q Q1) (ratW2q m z Q Q1 Q2 t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (ratW2q m z Q Q1 Q2) (ratW3q m z Q Q1 Q2 Q3 t) t) ∧
    ContinuousOn (ratW3q m z Q Q1 Q2 Q3) (Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ratW2q m z Q Q1 Q2 t - t * ratW3q m z Q Q1 Q2 Q3 t =
        nuPolyq m z t (Q t) (Q1 t) (Q2 t) (Q3 t) / (1 - z * t ^ 2) ^ (m + 3)) := by
  have hd_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - z * t ^ 2 := fun t ht => by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [sq_nonneg t]
  have hd_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - z * t ^ 2 ≠ 0 := fun t ht => ne_of_gt (hd_pos t ht)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact hasDerivAt_div_one_sub_zp2_pow_q m (h1 t ht) (hd_ne t ht)
  · intro t ht
    have hD : HasDerivAt (fun x : ℝ => 1 - z * x ^ 2) (-2 * z * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).const_mul z)).congr_deriv (by ring)
    have hN1 : HasDerivAt (ratN1q m z Q Q1)
        (Q2 t * (1 - z * t ^ 2) + Q1 t * (-2 * z * t) +
          (2 * (m : ℝ) * z * Q t + 2 * (m : ℝ) * z * t * Q1 t)) t := by
      unfold ratN1q
      refine (((h2 t ht).fun_mul hD).fun_add
        ((((hasDerivAt_id' t).const_mul (2 * (m : ℝ) * z)).fun_mul (h1 t ht)))).congr_deriv ?_; ring
    refine (hasDerivAt_div_one_sub_zp2_pow_q (m + 1) hN1 (hd_ne t ht)).congr_deriv ?_
    unfold ratW2q ratN2q ratN1q; push_cast; ring
  · intro t ht
    have hD : HasDerivAt (fun x : ℝ => 1 - z * x ^ 2) (-2 * z * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).const_mul z)).congr_deriv (by ring)
    have hD2 : HasDerivAt (fun x : ℝ => (1 - z * x ^ 2) ^ 2) (2 * (1 - z * t ^ 2) * (-2 * z * t)) t := by
      simpa using hD.fun_pow 2
    have hN2 : HasDerivAt (ratN2q m z Q Q1 Q2) (ratN2'q m z Q Q1 Q2 Q3 t) t := by
      unfold ratN2q ratN2'q
      have ha := (h3 t ht).fun_mul hD2
      have hcoef1 : HasDerivAt (fun x : ℝ => 4 * (m : ℝ) * z * x * (1 - z * x ^ 2))
          (4 * (m : ℝ) * z * (1 - z * t ^ 2) + 4 * (m : ℝ) * z * t * (-2 * z * t)) t :=
        ((by simpa using (hasDerivAt_id' t).const_mul (4 * (m : ℝ) * z) :
          HasDerivAt (fun x : ℝ => 4 * (m : ℝ) * z * x) (4 * (m : ℝ) * z) t).fun_mul hD)
      have hb := hcoef1.fun_mul (h2 t ht)
      have hcoef2 : HasDerivAt
          (fun x : ℝ => 2 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * z ^ 2 * x ^ 2)
          ((4 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * z ^ 2 * (2 * t)) t :=
        ((hasDerivAt_const t (2 * (m : ℝ) * z)).fun_add
          ((hasDerivAt_pow 2 t).const_mul ((4 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * z ^ 2))).congr_deriv (by ring)
      have hc := hcoef2.fun_mul (h1 t ht)
      refine ((ha.fun_add hb).fun_add hc).congr_deriv ?_; ring
    refine (hasDerivAt_div_one_sub_zp2_pow_q (m + 2) hN2 (hd_ne t ht)).congr_deriv ?_
    unfold ratW3q ratN3q; push_cast; ring
  · have h2c : ContinuousOn Q2 (Set.Icc (0 : ℝ) 1) := fun t ht => (h3 t ht).continuousAt.continuousWithinAt
    have h1c : ContinuousOn Q1 (Set.Icc (0 : ℝ) 1) := fun t ht => (h2 t ht).continuousAt.continuousWithinAt
    have h0c : ContinuousOn Q (Set.Icc (0 : ℝ) 1) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    unfold ratW3q ratN3q ratN2'q ratN2q
    have hN2c : ContinuousOn (fun t =>
        Q2 t * (1 - z * t ^ 2) ^ 2 + 4 * (m : ℝ) * z * t * (1 - z * t ^ 2) * Q1 t +
          (2 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * z ^ 2 * t ^ 2) * Q t) (Set.Icc (0 : ℝ) 1) :=
      ((h2c.mul (by fun_prop : Continuous fun t : ℝ => (1 - z * t ^ 2) ^ 2).continuousOn).add
        ((by fun_prop : Continuous fun t : ℝ => 4 * (m : ℝ) * z * t * (1 - z * t ^ 2)).continuousOn.mul h1c)).add
        ((by fun_prop : Continuous fun t : ℝ => 2 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * z ^ 2 * t ^ 2).continuousOn.mul h0c)
    have hN2'c : ContinuousOn (fun t =>
        Q3 t * (1 - z * t ^ 2) ^ 2 +
          4 * ((m : ℝ) - 1) * z * t * (1 - z * t ^ 2) * Q2 t +
          (6 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 - 10 * (m : ℝ)) * z ^ 2 * t ^ 2) * Q1 t +
          (8 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * z ^ 2 * t * Q t) (Set.Icc (0 : ℝ) 1) :=
      (((h3c.mul (by fun_prop : Continuous fun t : ℝ => (1 - z * t ^ 2) ^ 2).continuousOn).add
        ((by fun_prop : Continuous fun t : ℝ => 4 * ((m : ℝ) - 1) * z * t * (1 - z * t ^ 2)).continuousOn.mul h2c)).add
        ((by fun_prop : Continuous fun t : ℝ => 6 * (m : ℝ) * z + (4 * (m : ℝ) ^ 2 - 10 * (m : ℝ)) * z ^ 2 * t ^ 2).continuousOn.mul h1c)).add
        ((by fun_prop : Continuous fun t : ℝ => (8 * (m : ℝ) ^ 2 + 4 * (m : ℝ)) * z ^ 2 * t).continuousOn.mul h0c)
    exact ((hN2'c.mul (by fun_prop : Continuous fun t : ℝ => 1 - z * t ^ 2).continuousOn).add
      ((by fun_prop : Continuous fun t : ℝ => 2 * ((m : ℝ) + 2) * z * t).continuousOn.mul hN2c)).div
      (by fun_prop : Continuous fun t : ℝ => (1 - z * t ^ 2) ^ (m + 3)).continuousOn
      (fun t ht => pow_ne_zero (m + 3) (hd_ne t ht))
  · intro t ht
    unfold ratW2q ratW3q ratN3q ratN2'q ratN2q nuPolyq
    have hD_ne := hd_ne t ht
    have hpow : (1 - z * t ^ 2) ^ (m + 3) = (1 - z * t ^ 2) ^ (m + 2) * (1 - z * t ^ 2) := by rw [pow_succ]
    have hDm2 : (1 - z * t ^ 2) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hD_ne
    rw [hpow]; field_simp [hD_ne, hDm2]; ring

/-- Tier-4 pole `(+-)` Bernstein certificate (34 strictly positive integer terms, `den = 5`). -/
private lemma cert_tier4_pole_pm {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ nuPolyq 7 z p
          ((1 - p) ^ 9 * (20 + 115 * p + 315 * p ^ 2 + 518 * p ^ 3 + 462 * p ^ 4) / 20)
          ((1 - p) ^ 8 * (-65 - 520 * p - 1911 * p ^ 2 - 4368 * p ^ 3 - 6006 * p ^ 4) / 20)
          ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20)
          ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hw : 0 ≤ 1 - z := by linarith
  have hid : nuPolyq 7 z p
          ((1 - p) ^ 9 * (20 + 115 * p + 315 * p ^ 2 + 518 * p ^ 3 + 462 * p ^ 4) / 20)
          ((1 - p) ^ 8 * (-65 - 520 * p - 1911 * p ^ 2 - 4368 * p ^ 3 - 6006 * p ^ 4) / 20)
          ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20)
          ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) =
      ((1 - p) ^ 6 / 5) * (
        (1 - z) ^ 3 * (180180 * p ^ 11 + 1081080 * p ^ 10 * (1 - p) + 2702700 * p ^ 9 * (1 - p) ^ 2 +
          3603600 * p ^ 8 * (1 - p) ^ 3 + 2702700 * p ^ 7 * (1 - p) ^ 4 + 1081080 * p ^ 6 * (1 - p) ^ 5 +
          180180 * p ^ 5 * (1 - p) ^ 6) +
        z * (1 - z) ^ 2 * (180180 * p ^ 9 * (1 - p) ^ 2 + 670670 * p ^ 8 * (1 - p) ^ 3 + 890890 * p ^ 7 * (1 - p) ^ 4 +
          465920 * p ^ 6 * (1 - p) ^ 5 + 62790 * p ^ 5 * (1 - p) ^ 6 + 26460 * p ^ 4 * (1 - p) ^ 7 +
          37590 * p ^ 3 * (1 - p) ^ 8 + 9520 * p ^ 2 * (1 - p) ^ 9 + 1190 * p * (1 - p) ^ 10 +
          70 * (1 - p) ^ 11) +
        z ^ 2 * (1 - z) * (80080 * p ^ 8 * (1 - p) ^ 3 + 252252 * p ^ 7 * (1 - p) ^ 4 + 247884 * p ^ 6 * (1 - p) ^ 5 +
          90272 * p ^ 5 * (1 - p) ^ 6 + 57820 * p ^ 4 * (1 - p) ^ 7 + 57680 * p ^ 3 * (1 - p) ^ 8 +
          16660 * p ^ 2 * (1 - p) ^ 9 + 2380 * p * (1 - p) ^ 10 + 140 * (1 - p) ^ 11) +
        z ^ 3 * (16016 * p ^ 7 * (1 - p) ^ 4 + 38584 * p ^ 6 * (1 - p) ^ 5 + 22932 * p ^ 5 * (1 - p) ^ 6 +
          13510 * p ^ 4 * (1 - p) ^ 7 + 20090 * p ^ 3 * (1 - p) ^ 8 + 7140 * p ^ 2 * (1 - p) ^ 9 +
          1190 * p * (1 - p) ^ 10 + 70 * (1 - p) ^ 11)) := by
    unfold nuPolyq; push_cast; ring
  rw [hid]; positivity

/-- Tier-4 $R^4$ `(++)` Bernstein certificate (62 strictly positive integer terms, $C = 120/91$, `den = 1`). -/
private lemma cert_tier4_ker_pp {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (120 / 91 : ℝ) * (36036 * p ^ 5 * (1 - p) ^ 6) * (1 - z * p ^ 2) ^ 4 -
        z ^ 2 * nuPolyq 1 z p
          ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))
          ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4))
          ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4))
          ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4)) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hw : 0 ≤ 1 - z := by linarith
  have hid : (120 / 91 : ℝ) * (36036 * p ^ 5 * (1 - p) ^ 6) * (1 - z * p ^ 2) ^ 4 -
        z ^ 2 * nuPolyq 1 z p
          ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))
          ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4))
          ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4))
          ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4)) =
      (1 - p) ^ 6 * (
        (1 - z) ^ 5 * (47520 * p ^ 13 + 380160 * p ^ 12 * (1 - p) + 1330560 * p ^ 11 * (1 - p) ^ 2 +
          2661120 * p ^ 10 * (1 - p) ^ 3 + 3326400 * p ^ 9 * (1 - p) ^ 4 + 2661120 * p ^ 8 * (1 - p) ^ 5 +
          1330560 * p ^ 7 * (1 - p) ^ 6 + 380160 * p ^ 6 * (1 - p) ^ 7 + 47520 * p ^ 5 * (1 - p) ^ 8) +
        z * (1 - z) ^ 4 * (47520 * p ^ 13 + 760320 * p ^ 12 * (1 - p) + 3801600 * p ^ 11 * (1 - p) ^ 2 +
          9504000 * p ^ 10 * (1 - p) ^ 3 + 13780800 * p ^ 9 * (1 - p) ^ 4 + 12165120 * p ^ 8 * (1 - p) ^ 5 +
          6462720 * p ^ 7 * (1 - p) ^ 6 + 1900800 * p ^ 6 * (1 - p) ^ 7 + 237600 * p ^ 5 * (1 - p) ^ 8) +
        z ^ 2 * (1 - z) ^ 3 * (285120 * p ^ 12 * (1 - p) + 2967030 * p ^ 11 * (1 - p) ^ 2 + 10688370 * p ^ 10 * (1 - p) ^ 3 +
          19210026 * p ^ 9 * (1 - p) ^ 4 + 19323966 * p ^ 8 * (1 - p) ^ 5 + 11082296 * p ^ 7 * (1 - p) ^ 6 +
          3402488 * p ^ 6 * (1 - p) ^ 7 + 448032 * p ^ 5 * (1 - p) ^ 8 + 11536 * p ^ 4 * (1 - p) ^ 9 +
          5986 * p ^ 3 * (1 - p) ^ 10 + 1926 * p ^ 2 * (1 - p) ^ 11 + 38 * p * (1 - p) ^ 12 +
          2 * (1 - p) ^ 13) +
        z ^ 3 * (1 - z) ^ 2 * (641520 * p ^ 11 * (1 - p) ^ 2 + 4575120 * p ^ 10 * (1 - p) ^ 3 + 11284020 * p ^ 9 * (1 - p) ^ 4 +
          13372140 * p ^ 8 * (1 - p) ^ 5 + 8361416 * p ^ 7 * (1 - p) ^ 6 + 2726376 * p ^ 6 * (1 - p) ^ 7 +
          401824 * p ^ 5 * (1 - p) ^ 8 + 25200 * p ^ 4 * (1 - p) ^ 9 + 15400 * p ^ 3 * (1 - p) ^ 10 +
          5416 * p ^ 2 * (1 - p) ^ 11 + 76 * p * (1 - p) ^ 12 + 4 * (1 - p) ^ 13) +
        z ^ 4 * (1 - z) * (633600 * p ^ 10 * (1 - p) ^ 3 + 2687520 * p ^ 9 * (1 - p) ^ 4 + 3792720 * p ^ 8 * (1 - p) ^ 5 +
          2546910 * p ^ 7 * (1 - p) ^ 6 + 923098 * p ^ 6 * (1 - p) ^ 7 + 171046 * p ^ 5 * (1 - p) ^ 8 +
          16562 * p ^ 4 * (1 - p) ^ 9 + 13062 * p ^ 3 * (1 - p) ^ 10 + 5074 * p ^ 2 * (1 - p) ^ 11 +
          38 * p * (1 - p) ^ 12 + 2 * (1 - p) ^ 13) +
        z ^ 5 * (228096 * p ^ 9 * (1 - p) ^ 4 + 273024 * p ^ 8 * (1 - p) ^ 5 + 147096 * p ^ 7 * (1 - p) ^ 6 +
          81384 * p ^ 6 * (1 - p) ^ 7 + 27600 * p ^ 5 * (1 - p) ^ 8 + 2928 * p ^ 4 * (1 - p) ^ 9 +
          3648 * p ^ 3 * (1 - p) ^ 10 + 1584 * p ^ 2 * (1 - p) ^ 11)) := by
    unfold nuPolyq; push_cast; ring
  rw [hid]; positivity

set_option maxHeartbeats 800000 in
/-- Tier-4 $R^4$ `(+-)` Bernstein certificate (65 strictly positive integer terms, $C = 120/91$, `den = 13`). -/
private lemma cert_tier4_ker_pm {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (120 / 91 : ℝ) * nuPolyq 7 z p
          ((1 - p) ^ 9 * (20 + 115 * p + 315 * p ^ 2 + 518 * p ^ 3 + 462 * p ^ 4) / 20)
          ((1 - p) ^ 8 * (-65 - 520 * p - 1911 * p ^ 2 - 4368 * p ^ 3 - 6006 * p ^ 4) / 20)
          ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20)
          ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) * (1 - z * p ^ 2) -
        z ^ 2 * nuPolyq 8 z p
          ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))
          ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4))
          ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4))
          ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4)) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hw : 0 ≤ 1 - z := by linarith
  have hid : (120 / 91 : ℝ) * nuPolyq 7 z p
          ((1 - p) ^ 9 * (20 + 115 * p + 315 * p ^ 2 + 518 * p ^ 3 + 462 * p ^ 4) / 20)
          ((1 - p) ^ 8 * (-65 - 520 * p - 1911 * p ^ 2 - 4368 * p ^ 3 - 6006 * p ^ 4) / 20)
          ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20)
          ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) * (1 - z * p ^ 2) -
        z ^ 2 * nuPolyq 8 z p
          ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))
          ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4))
          ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4))
          ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4)) =
      ((1 - p) ^ 6 / 13) * (
        (1 - z) ^ 5 * (617760 * p ^ 13 + 4942080 * p ^ 12 * (1 - p) + 17297280 * p ^ 11 * (1 - p) ^ 2 +
          34594560 * p ^ 10 * (1 - p) ^ 3 + 43243200 * p ^ 9 * (1 - p) ^ 4 + 34594560 * p ^ 8 * (1 - p) ^ 5 +
          17297280 * p ^ 7 * (1 - p) ^ 6 + 4942080 * p ^ 6 * (1 - p) ^ 7 + 617760 * p ^ 5 * (1 - p) ^ 8) +
        z * (1 - z) ^ 4 * (617760 * p ^ 13 + 6177600 * p ^ 12 * (1 - p) + 25945920 * p ^ 11 * (1 - p) ^ 2 +
          60368880 * p ^ 10 * (1 - p) ^ 3 + 85491120 * p ^ 9 * (1 - p) ^ 4 + 75488400 * p ^ 8 * (1 - p) ^ 5 +
          40441440 * p ^ 7 * (1 - p) ^ 6 + 12002880 * p ^ 6 * (1 - p) ^ 7 + 1761120 * p ^ 5 * (1 - p) ^ 8 +
          381120 * p ^ 4 * (1 - p) ^ 9 + 198240 * p ^ 3 * (1 - p) ^ 10 + 41040 * p ^ 2 * (1 - p) ^ 11 +
          4560 * p * (1 - p) ^ 12 + 240 * (1 - p) ^ 13) +
        z ^ 2 * (1 - z) ^ 3 * (270270 * p ^ 11 * (1 - p) ^ 2 + 3144570 * p ^ 10 * (1 - p) ^ 3 + 10732722 * p ^ 9 * (1 - p) ^ 4 +
          16727334 * p ^ 8 * (1 - p) ^ 5 + 13248872 * p ^ 7 * (1 - p) ^ 6 + 5567480 * p ^ 6 * (1 - p) ^ 7 +
          2090640 * p ^ 5 * (1 - p) ^ 8 + 1530448 * p ^ 4 * (1 - p) ^ 9 + 790378 * p ^ 3 * (1 - p) ^ 10 +
          180798 * p ^ 2 * (1 - p) ^ 11 + 18734 * p * (1 - p) ^ 12 + 986 * (1 - p) ^ 13) +
        z ^ 3 * (1 - z) ^ 2 * (180180 * p ^ 10 * (1 - p) ^ 3 + 1327326 * p ^ 9 * (1 - p) ^ 4 + 3674970 * p ^ 8 * (1 - p) ^ 5 +
          5028088 * p ^ 7 * (1 - p) ^ 6 + 4053768 * p ^ 6 * (1 - p) ^ 7 + 2643872 * p ^ 5 * (1 - p) ^ 8 +
          1779840 * p ^ 4 * (1 - p) ^ 9 + 924944 * p ^ 3 * (1 - p) ^ 10 + 259052 * p ^ 2 * (1 - p) ^ 11 +
          24890 * p * (1 - p) ^ 12 + 1310 * (1 - p) ^ 13) +
        z ^ 4 * (1 - z) * (72072 * p ^ 9 * (1 - p) ^ 4 + 259584 * p ^ 8 * (1 - p) ^ 5 + 557466 * p ^ 7 * (1 - p) ^ 6 +
          916774 * p ^ 6 * (1 - p) ^ 7 + 972546 * p ^ 5 * (1 - p) ^ 8 + 642238 * p ^ 4 * (1 - p) ^ 9 +
          349922 * p ^ 3 * (1 - p) ^ 10 + 147774 * p ^ 2 * (1 - p) ^ 11 + 11818 * p * (1 - p) ^ 12 +
          622 * (1 - p) ^ 13) +
        z ^ 5 * (13104 * p ^ 8 * (1 - p) ^ 5 + 2808 * p ^ 7 * (1 - p) ^ 6 + 18876 * p ^ 6 * (1 - p) ^ 7 +
          115234 * p ^ 5 * (1 - p) ^ 8 + 78910 * p ^ 4 * (1 - p) ^ 9 + 17116 * p ^ 3 * (1 - p) ^ 10 +
          28480 * p ^ 2 * (1 - p) ^ 11 + 1102 * p * (1 - p) ^ 12 + 58 * (1 - p) ^ 13)) := by
    unfold nuPolyq; push_cast; ring
  rw [hid]; positivity

/-! #### Smeared-Kernel Positivity & All-Spin Kernel Positivity for Tier-4 Weights -/

private lemma integral_nonneg_at_one_of_dom_q {F : ℝ → ℝ → ℝ} {B : ℝ}
    (hmeas : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hbound : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ᵐ p ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖F t p‖ ≤ B)
    (htend : ∀ᵐ p ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      Tendsto (fun n : ℕ => F (1 - 1 / ((n : ℝ) + 2)) p) atTop (nhds (F 1 p)))
    (hnn : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ ∫ p in (0 : ℝ)..1, F t p) :
    0 ≤ ∫ p in (0 : ℝ)..1, F 1 p := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ_fin : IsFiniteMeasure μ := by
    unfold μ; exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let zn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hzn_mem : ∀ n : ℕ, zn n ∈ Set.Icc (1 / 2 : ℝ) 1 := fun n => by
    dsimp only [zn]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hzn_open : ∀ n : ℕ, 0 < zn n ∧ zn n < 1 := fun n => by
    have hm := hzn_mem n; dsimp only [zn] at hm ⊢
    exact ⟨by linarith [hm.1], by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hlim : Tendsto (fun n => ∫ p, F (zn n) p ∂μ) atTop (nhds (∫ p, F 1 p ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => hmeas (zn n) (hzn_mem n)) (integrable_const B)
      (fun n => hbound (zn n) (hzn_mem n)) htend
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have h0 := hnn (zn n) (hzn_open n).1 (hzn_open n).2
  rwa [intervalIntegral.integral_of_le zero_le_one] at h0

private lemma tendsto_one_sub_inv_nat_add_two_q :
    Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds (1 : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h1

private lemma smeared_pm_nonneg_of_open_q (k : ℕ) {v u0 : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hu0_cont : Continuous u0)
    (hopen : ∀ z : ℝ, 0 < z → z < 1 →
      0 ≤ ∫ p in (0 : ℝ)..1,
        ((C / z) * (p * v p) * (1 - z * p ^ 2) - z * (p * u0 p)) *
          jacobiP 0 8 k (1 - 2 * z * p ^ 2))
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..1,
      ((C / z) * (p * v p) * (1 - z * p ^ 2) - z * (p * u0 p)) *
        jacobiP 0 8 k (1 - 2 * z * p ^ 2) := by
  by_cases hlt : z < 1
  · exact hopen z hz0 hlt
  · have hzeq : z = 1 := le_antisymm hz1 (not_lt.mp hlt)
    subst hzeq
    let F : ℝ → ℝ → ℝ := fun t p =>
      ((C / t) * (p * v p) * (1 - t * p ^ 2) - t * (p * u0 p)) *
        jacobiP 0 8 k (1 - 2 * t * p ^ 2)
    have hF_joint : ContinuousOn (fun tp : ℝ × ℝ => F tp.1 tp.2)
        (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      unfold F
      exact ((((continuousOn_const.div continuousOn_fst (fun tp htp => by linarith [htp.1.1])).mul
        (continuous_snd.mul (hv_cont.comp continuous_snd)).continuousOn).mul
        (by fun_prop : Continuous fun tp : ℝ × ℝ => 1 - tp.1 * tp.2 ^ 2).continuousOn).sub
        (continuous_fst.mul (continuous_snd.mul (hu0_cont.comp continuous_snd))).continuousOn).mul
        ((jacobiP0_continuous 8 k).comp (by fun_prop : Continuous fun tp : ℝ × ℝ => 1 - 2 * tp.1 * tp.2 ^ 2)).continuousOn
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_joint
    refine integral_nonneg_at_one_of_dom_q (F := F) (B := B) ?_ ?_ ?_ hopen
    · intro t _
      exact ((((continuous_const.mul (continuous_id.mul hv_cont)).mul (by fun_prop)).sub
        (continuous_const.mul (continuous_id.mul hu0_cont))).mul
        ((jacobiP0_continuous 8 k).comp (by fun_prop))).aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact hB (t, p) ⟨ht, ⟨le_of_lt hp.1, hp.2⟩⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with p _
      have hcont_t : ContinuousAt (fun t => F t p) 1 := by
        unfold F
        exact ((((continuousAt_const.div continuousAt_id one_ne_zero).mul continuousAt_const).mul
          (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t * p ^ 2) 1)).sub
          (by fun_prop : ContinuousAt (fun t : ℝ => t * (p * u0 p)) 1)).mul
          ((jacobiP0_continuous 8 k).continuousAt.comp (by fun_prop))
      exact hcont_t.tendsto.comp tendsto_one_sub_inv_nat_add_two_q

private lemma smeared_pp_nonneg_of_open_q (J : ℕ) {v r : ℝ → ℝ} {C : ℝ}
    (hv_cont : Continuous v) (hr_cont : Continuous r)
    (hopen : ∀ z : ℝ, 0 < z → z < 1 →
      0 ≤ ∫ p in (0 : ℝ)..1,
        ((C / z) * (p * v p) - z * (p * ((1 - p) ^ 10 * r p)) / (1 - z * p ^ 2)) *
          legendreP J (1 - 2 * z * p ^ 2))
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..1,
      ((C / z) * (p * v p) - z * (p * ((1 - p) ^ 10 * r p)) / (1 - z * p ^ 2)) *
        legendreP J (1 - 2 * z * p ^ 2) := by
  by_cases hlt : z < 1
  · exact hopen z hz0 hlt
  · have hzeq : z = 1 := le_antisymm hz1 (not_lt.mp hlt)
    subst hzeq
    let F : ℝ → ℝ → ℝ := fun t p =>
      ((C / t) * (p * v p) - t * (p * ((1 - p) ^ 10 * r p)) / (1 - t * p ^ 2)) *
        legendreP J (1 - 2 * t * p ^ 2)
    obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont.continuousOn
    obtain ⟨Mr, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont.continuousOn
    have hMv_nn : 0 ≤ Mv := le_trans (norm_nonneg _) (hMv 0 ⟨le_rfl, zero_le_one⟩)
    have hMr_nn : 0 ≤ Mr := le_trans (norm_nonneg _) (hMr 0 ⟨le_rfl, zero_le_one⟩)
    set B : ℝ := 2 * |C| * Mv + Mr
    refine integral_nonneg_at_one_of_dom_q (F := F) (B := B) ?_ ?_ ?_ hopen
    · intro t ht
      have hcont_ioo : ContinuousOn (F t) (Set.Ioo (0 : ℝ) 1) := by
        unfold F
        have hden : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 1 - t * p ^ 2 ≠ 0 := fun p hp => by
          have : p ^ 2 < 1 := by nlinarith [hp.1, hp.2]
          nlinarith [ht.1, ht.2]
        exact ((continuous_const.mul (continuous_id.mul hv_cont)).continuousOn.sub
          ((continuous_const.mul (continuous_id.mul
            ((by fun_prop : Continuous fun p : ℝ => (1 - p) ^ 10).mul hr_cont))).continuousOn.div
            (by fun_prop : Continuous fun p : ℝ => 1 - t * p ^ 2).continuousOn hden)).mul
          ((gegenbauerP_continuous 4 J).comp (by fun_prop : Continuous fun p : ℝ => 1 - 2 * t * p ^ 2)).continuousOn
      have hrestrict_eq : volume.restrict (Set.Ioc (0 : ℝ) 1) = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
        Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
      rw [hrestrict_eq]
      exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    · intro t ht
      have hae : ∀ᵐ p : ℝ, p ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with p hp1 hp
      have hp_lt1 : p < 1 := lt_of_le_of_ne hp.2 hp1
      have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hp.1, hp.2⟩
      have hP : |legendreP J (1 - 2 * t * p ^ 2)| ≤ 1 := by
        have : 0 ≤ t * p ^ 2 := by nlinarith [ht.1, sq_nonneg p]
        have : t * p ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, hp.1, hp.2]
        exact abs_legendreP_le_one J (by linarith) (by linarith)
      have hv_b : |v p| ≤ Mv := by simpa [Real.norm_eq_abs] using hMv p hp_icc
      have hr_b : |r p| ≤ Mr := by simpa [Real.norm_eq_abs] using hMr p hp_icc
      have hden_ge : 1 - p ^ 2 ≤ 1 - t * p ^ 2 := by nlinarith [ht.2, sq_nonneg p]
      have h1mp2_pos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp_lt1]
      have hden_pos : 0 < 1 - t * p ^ 2 := lt_of_lt_of_le h1mp2_pos hden_ge
      have ht1 : |(C / t) * (p * v p)| ≤ 2 * |C| * Mv := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by linarith [ht.1] : 0 < t), abs_of_pos hp.1]
        have hCdiv : |C| / t ≤ 2 * |C| := by rw [div_le_iff₀ (by linarith [ht.1])]; nlinarith [ht.1, abs_nonneg C]
        have hpv : p * |v p| ≤ Mv := by nlinarith [hp.1, hp.2, abs_nonneg (v p)]
        calc |C| / t * (p * |v p|) ≤ (2 * |C|) * Mv :=
              mul_le_mul hCdiv hpv (mul_nonneg (le_of_lt hp.1) (abs_nonneg _)) (by positivity)
          _ = 2 * |C| * Mv := by ring
      have ht2 : |t * (p * ((1 - p) ^ 10 * r p)) / (1 - t * p ^ 2)| ≤ Mr := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow,
            abs_of_pos (by linarith [ht.1] : 0 < t), abs_of_pos hp.1,
            abs_of_pos (by linarith : 0 < 1 - p), abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        have h1mp_pow : (1 - p) ^ 10 ≤ 1 - p := by
          have hle1 : (1 - p) ^ 9 ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hp.1])
          rw [show (1 - p) ^ 10 = (1 - p) ^ 9 * (1 - p) by rw [pow_succ]]; nlinarith [hp_lt1]
        have h1mp_le_den : 1 - p ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp_lt1]
        have htp : t * p ≤ 1 := by nlinarith [ht.1, ht.2, hp.1, hp.2]
        have h1 : (1 - p) ^ 10 * |r p| ≤ (1 - p) * Mr :=
          mul_le_mul h1mp_pow hr_b (abs_nonneg _) (by linarith)
        have hnum_le : t * (p * ((1 - p) ^ 10 * |r p|)) ≤ (1 - p) * Mr := by
          calc t * (p * ((1 - p) ^ 10 * |r p|))
              = (t * p) * ((1 - p) ^ 10 * |r p|) := by ring
            _ ≤ 1 * ((1 - p) * Mr) :=
                mul_le_mul htp h1 (mul_nonneg (pow_nonneg (by linarith) 10) (abs_nonneg _)) zero_le_one
            _ = (1 - p) * Mr := one_mul _
        nlinarith [hMr_nn, h1mp_le_den, hden_ge]
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      have hsub : |(C / t) * (p * v p) - t * (p * ((1 - p) ^ 10 * r p)) / (1 - t * p ^ 2)| ≤ B :=
        le_trans (abs_sub _ _) (add_le_add ht1 ht2)
      calc |(C / t) * (p * v p) - t * (p * ((1 - p) ^ 10 * r p)) / (1 - t * p ^ 2)| *
              |legendreP J (1 - 2 * t * p ^ 2)|
          ≤ B * 1 := mul_le_mul hsub hP (abs_nonneg _) (by unfold B; positivity)
        _ = B := mul_one B
    · have hae : ∀ᵐ p : ℝ, p ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with p hp1 hp
      have hp_lt1 : p < 1 := lt_of_le_of_ne hp.2 hp1
      have h1mp2_ne : 1 - (1 : ℝ) * p ^ 2 ≠ 0 := by nlinarith [hp.1, hp_lt1]
      have hcont_t : ContinuousAt (fun t => F t p) 1 := by
        unfold F
        exact (((continuousAt_const.div continuousAt_id one_ne_zero).mul continuousAt_const).sub
          ((continuousAt_id.mul continuousAt_const).div
            (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) h1mp2_ne)).mul
          ((gegenbauerP_continuous 4 J).continuousAt.comp (by fun_prop))
      exact hcont_t.tendsto.comp tendsto_one_sub_inv_nat_add_two_q

lemma tier4_pole_pp_smeared_nonneg (J : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..1, (psiTier4 p / z) * legendreP J (1 - 2 * z * p ^ 2) := by
  have hrew : ∀ p : ℝ, (psiTier4 p / z) * legendreP J (1 - 2 * z * p ^ 2) =
      (1 / z) * (p * vTier4 p * legendreP J (1 - 2 * z * p ^ 2)) := by
    intro p; unfold psiTier4; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  refine mul_nonneg (by positivity) ?_
  exact hat_cone_legendre_nonneg J hz0 hz1
    (fun t _ => (vTier4_derivs t).1) (fun t _ => (vTier4_derivs t).2.1) (fun t _ => (vTier4_derivs t).2.2)
    (by fun_prop : Continuous fun x : ℝ =>
      (1 - x) ^ 6 * (858 + 5148 * x + 18018 * x ^ 2 + 48048 * x ^ 3 - 792792 * x ^ 4) / 20).continuousOn
    (by unfold vTier4; norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      have hq : 0 ≤ 1 - t := by linarith [ht.2]
      have hp : 0 ≤ t := ht.1
      have hid : (1 - t) ^ 7 * (858 * t + 6006 * t ^ 2 + 24024 * t ^ 3 + 72072 * t ^ 4) / 20 -
          t * ((1 - t) ^ 6 * (858 + 5148 * t + 18018 * t ^ 2 + 48048 * t ^ 3 - 792792 * t ^ 4) / 20) =
          36036 * t ^ 5 * (1 - t) ^ 6 := by ring
      rw [hid]; positivity)

lemma tier4_pole_pm_smeared_nonneg (k : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..1, (psiTier4 p * (1 - z * p ^ 2) / z) * jacobiP 0 8 k (1 - 2 * z * p ^ 2) := by
  have hrew0 : ∀ t p : ℝ, (psiTier4 p * (1 - t * p ^ 2) / t) * jacobiP 0 8 k (1 - 2 * t * p ^ 2) =
      ((1 / t) * (p * vTier4 p) * (1 - t * p ^ 2) - t * (p * (0 : ℝ))) * jacobiP 0 8 k (1 - 2 * t * p ^ 2) := by
    intro t p; unfold psiTier4; ring
  simp_rw [hrew0]
  refine smeared_pm_nonneg_of_open_q k (by unfold vTier4; fun_prop) continuous_const
    (fun t ht0 ht1 => ?_) hz0 hz1
  have hchain := ratWq_hasDerivAt_chain 7 (le_of_lt ht0) ht1
    (fun p _ => (vTier4_derivs p).1) (fun p _ => (vTier4_derivs p).2.1) (fun p _ => (vTier4_derivs p).2.2)
    (by fun_prop : Continuous fun x : ℝ =>
      (1 - x) ^ 6 * (858 + 5148 * x + 18018 * x ^ 2 + 48048 * x ^ 3 - 792792 * x ^ 4) / 20).continuousOn
  have hrew : ∀ p : ℝ,
      ((1 / t) * (p * vTier4 p) * (1 - t * p ^ 2) - t * (p * (0 : ℝ))) * jacobiP 0 8 k (1 - 2 * t * p ^ 2) =
      (1 / t) * (p * ratWq 7 t vTier4 p * (1 - t * p ^ 2) ^ 8 * jacobiP 0 8 k (1 - 2 * t * p ^ 2)) := by
    intro p
    by_cases hD : 1 - t * p ^ 2 = 0
    · unfold ratWq; simp [hD]
    · unfold ratWq
      have hD7 : (1 - t * p ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hD
      rw [show (1 - t * p ^ 2) ^ 8 = (1 - t * p ^ 2) ^ 7 * (1 - t * p ^ 2) by rw [pow_succ]]
      field_simp [hD7, ne_of_gt ht0]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  refine mul_nonneg (by positivity) ?_
  refine hat_cone_spin4_nonneg k ht0 (le_of_lt ht1)
    hchain.1 hchain.2.1 hchain.2.2.1 hchain.2.2.2.1
    (by unfold ratWq vTier4; simp) (by unfold ratW1q ratN1q vTier4; simp) (by unfold ratW2q ratN2q vTier4; simp)
    (fun p hp => ?_)
  rw [hchain.2.2.2.2 p hp]
  have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hD_pos : 0 < 1 - t * p ^ 2 := by nlinarith [ht0, ht1, sq_nonneg p]
  unfold vTier4
  exact div_nonneg (cert_tier4_pole_pm hp.1 hp.2 (le_of_lt ht0) (le_of_lt ht1))
    (pow_nonneg (le_of_lt hD_pos) 10)

lemma tier4_ker_pm_smeared_nonneg (k : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..1,
      ((120 / 91 : ℝ) / z * psiTier4 p * (1 - z * p ^ 2) - z * psi0Tier4 p) *
        jacobiP 0 8 k (1 - 2 * z * p ^ 2) := by
  unfold psiTier4 psi0Tier4
  refine smeared_pm_nonneg_of_open_q k (by unfold vTier4; fun_prop) (by unfold u0Tier4; fun_prop)
    (fun t ht0 ht1 => ?_) hz0 hz1
  have hcv := ratWq_hasDerivAt_chain 7 (le_of_lt ht0) ht1
    (fun p _ => (vTier4_derivs p).1) (fun p _ => (vTier4_derivs p).2.1) (fun p _ => (vTier4_derivs p).2.2)
    (by fun_prop : Continuous fun x : ℝ =>
      (1 - x) ^ 6 * (858 + 5148 * x + 18018 * x ^ 2 + 48048 * x ^ 3 - 792792 * x ^ 4) / 20).continuousOn
  have hcu := ratWq_hasDerivAt_chain 8 (le_of_lt ht0) ht1
    (fun p _ => (u0Tier4_derivs p).1) (fun p _ => (u0Tier4_derivs p).2.1) (fun p _ => (u0Tier4_derivs p).2.2)
    (by fun_prop : Continuous fun x : ℝ =>
      (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)).continuousOn
  set W : ℝ → ℝ := fun p => ((120 / 91 : ℝ) / t) * ratWq 7 t vTier4 p - t * ratWq 8 t u0Tier4 p
  have hrew :
      ∫ p in (0 : ℝ)..1,
        ((120 / 91 : ℝ) / t * (p * vTier4 p) * (1 - t * p ^ 2) - t * (p * u0Tier4 p)) *
          jacobiP 0 8 k (1 - 2 * t * p ^ 2) =
      ∫ p in (0 : ℝ)..1, p * W p * (1 - t * p ^ 2) ^ 8 * jacobiP 0 8 k (1 - 2 * t * p ^ 2) := by
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
    have hD_pos : 0 < 1 - t * p ^ 2 := by nlinarith [ht0, ht1, sq_nonneg p]
    have hD : 1 - t * p ^ 2 ≠ 0 := ne_of_gt hD_pos
    have hD7 : (1 - t * p ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hD
    have hD8 : (1 - t * p ^ 2) ^ 8 ≠ 0 := pow_ne_zero 8 hD
    unfold W ratWq
    rw [show (1 - t * p ^ 2) ^ 8 = (1 - t * p ^ 2) ^ 7 * (1 - t * p ^ 2) by rw [pow_succ]]
    field_simp [hD, hD7, hD8, ne_of_gt ht0]
  rw [hrew]
  refine hat_cone_spin4_nonneg k ht0 (le_of_lt ht1)
    (fun p hp => ((hcv.1 p hp).const_mul _).fun_sub ((hcu.1 p hp).const_mul t))
    (fun p hp => ((hcv.2.1 p hp).const_mul _).fun_sub ((hcu.2.1 p hp).const_mul t))
    (fun p hp => ((hcv.2.2.1 p hp).const_mul _).fun_sub ((hcu.2.2.1 p hp).const_mul t))
    ((continuousOn_const.mul hcv.2.2.2.1).sub (continuousOn_const.mul hcu.2.2.2.1))
    (by unfold W ratWq vTier4 u0Tier4; simp)
    (by unfold ratW1q ratN1q vTier4 u0Tier4; simp)
    (by unfold ratW2q ratN2q vTier4 u0Tier4; simp)
    (fun p hp => ?_)
  have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hD_pos : 0 < 1 - t * p ^ 2 := by nlinarith [ht0, ht1, sq_nonneg p]
  have hD_ne : 1 - t * p ^ 2 ≠ 0 := ne_of_gt hD_pos
  have hD10 : (1 - t * p ^ 2) ^ 10 ≠ 0 := pow_ne_zero 10 hD_ne
  have hdiff :
      ((120 / 91 : ℝ) / t * ratW2q 7 t vTier4
          (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
          (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20) p -
        t * ratW2q 8 t u0Tier4
          (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
          (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) p) -
      p * ((120 / 91 : ℝ) / t * ratW3q 7 t vTier4
          (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
          (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20)
          (fun x => (1 - x) ^ 6 * (858 + 5148 * x + 18018 * x ^ 2 + 48048 * x ^ 3 - 792792 * x ^ 4) / 20) p -
        t * ratW3q 8 t u0Tier4
          (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
          (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
          (fun x => (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)) p) =
      ((120 / 91 : ℝ) * nuPolyq 7 t p
          ((1 - p) ^ 9 * (20 + 115 * p + 315 * p ^ 2 + 518 * p ^ 3 + 462 * p ^ 4) / 20)
          ((1 - p) ^ 8 * (-65 - 520 * p - 1911 * p ^ 2 - 4368 * p ^ 3 - 6006 * p ^ 4) / 20)
          ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20)
          ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) *
          (1 - t * p ^ 2) -
        t ^ 2 * nuPolyq 8 t p
          ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))
          ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4))
          ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4))
          ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4))) /
      (t * (1 - t * p ^ 2) ^ 11) := by
    have h1 := hcv.2.2.2.2 p hp
    have h2 := hcu.2.2.2.2 p hp
    rw [show (7 + 3 : ℕ) = 10 by norm_num] at h1
    rw [show (8 + 3 : ℕ) = 11 by norm_num] at h2
    have hlin :
        ((120 / 91 : ℝ) / t * ratW2q 7 t vTier4
            (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
            (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20) p -
          t * ratW2q 8 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) p) -
        p * ((120 / 91 : ℝ) / t * ratW3q 7 t vTier4
            (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
            (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20)
            (fun x => (1 - x) ^ 6 * (858 + 5148 * x + 18018 * x ^ 2 + 48048 * x ^ 3 - 792792 * x ^ 4) / 20) p -
          t * ratW3q 8 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
            (fun x => (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)) p) =
        ((120 / 91 : ℝ) / t) * (ratW2q 7 t vTier4
            (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
            (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20) p -
          p * ratW3q 7 t vTier4
            (fun x => (1 - x) ^ 8 * (-65 - 520 * x - 1911 * x ^ 2 - 4368 * x ^ 3 - 6006 * x ^ 4) / 20)
            (fun x => (1 - x) ^ 7 * (858 * x + 6006 * x ^ 2 + 24024 * x ^ 3 + 72072 * x ^ 4) / 20)
            (fun x => (1 - x) ^ 6 * (858 + 5148 * x + 18018 * x ^ 2 + 48048 * x ^ 3 - 792792 * x ^ 4) / 20) p) -
        t * (ratW2q 8 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) p -
          p * ratW3q 8 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
            (fun x => (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)) p) := by ring
    rw [hlin, h1, h2]
    unfold vTier4 u0Tier4
    rw [show (1 - t * p ^ 2) ^ 11 = (1 - t * p ^ 2) ^ 10 * (1 - t * p ^ 2) by rw [pow_succ]]
    field_simp [hD_ne, hD10, ne_of_gt ht0]
  rw [hdiff]
  exact div_nonneg (cert_tier4_ker_pm hp.1 hp.2 (le_of_lt ht0) (le_of_lt ht1))
    (mul_nonneg (le_of_lt ht0) (pow_nonneg (le_of_lt hD_pos) 11))

lemma tier4_ker_pp_smeared_nonneg (J : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..1,
      ((120 / 91 : ℝ) / z * psiTier4 p - z * psi0Tier4 p / (1 - z * p ^ 2)) *
        legendreP J (1 - 2 * z * p ^ 2) := by
  have hrew0 : ∀ t p : ℝ,
      ((120 / 91 : ℝ) / t * psiTier4 p - t * psi0Tier4 p / (1 - t * p ^ 2)) *
        legendreP J (1 - 2 * t * p ^ 2) =
      ((120 / 91 : ℝ) / t * (p * vTier4 p) -
        t * (p * ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))) /
        (1 - t * p ^ 2)) * legendreP J (1 - 2 * t * p ^ 2) := by
    intro t p; unfold psiTier4 psi0Tier4 u0Tier4; ring
  simp_rw [hrew0]
  refine smeared_pp_nonneg_of_open_q J (by unfold vTier4; fun_prop) (by fun_prop)
    (fun t ht0 ht1 => ?_) hz0 hz1
  have hcu := ratWq_hasDerivAt_chain 1 (le_of_lt ht0) ht1
    (fun p _ => (u0Tier4_derivs p).1) (fun p _ => (u0Tier4_derivs p).2.1) (fun p _ => (u0Tier4_derivs p).2.2)
    (by fun_prop : Continuous fun x : ℝ =>
      (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)).continuousOn
  set W : ℝ → ℝ := fun p => ((120 / 91 : ℝ) / t) * vTier4 p - t * ratWq 1 t u0Tier4 p
  have hrew : ∀ p : ℝ,
      ((120 / 91 : ℝ) / t * (p * vTier4 p) -
        t * (p * ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))) /
        (1 - t * p ^ 2)) * legendreP J (1 - 2 * t * p ^ 2) =
      p * W p * legendreP J (1 - 2 * t * p ^ 2) := by
    intro p; unfold W ratWq u0Tier4; ring
  simp_rw [hrew]
  refine hat_cone_legendre_nonneg J ht0 (le_of_lt ht1)
    (fun p hp => ((vTier4_derivs p).1.const_mul _).fun_sub ((hcu.1 p hp).const_mul t))
    (fun p hp => ((vTier4_derivs p).2.1.const_mul _).fun_sub ((hcu.2.1 p hp).const_mul t))
    (fun p hp => ((vTier4_derivs p).2.2.const_mul _).fun_sub ((hcu.2.2.1 p hp).const_mul t))
    ((by fun_prop : Continuous fun p : ℝ =>
      ((120 / 91 : ℝ) / t) * ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20)).continuousOn.sub
      (continuousOn_const.mul hcu.2.2.2.1))
    (by unfold W ratWq vTier4 u0Tier4; simp)
    (by unfold ratW1q ratN1q u0Tier4; simp)
    (by unfold ratW2q ratN2q u0Tier4; simp)
    (fun p hp => ?_)
  have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hD_pos : 0 < 1 - t * p ^ 2 := by nlinarith [ht0, ht1, sq_nonneg p]
  have hD_ne : 1 - t * p ^ 2 ≠ 0 := ne_of_gt hD_pos
  have hD4 : (1 - t * p ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 hD_ne
  have hdiff :
      ((120 / 91 : ℝ) / t * ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20) -
        t * ratW2q 1 t u0Tier4
          (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
          (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) p) -
      p * ((120 / 91 : ℝ) / t * ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) -
        t * ratW3q 1 t u0Tier4
          (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
          (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
          (fun x => (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)) p) =
      ((120 / 91 : ℝ) * (36036 * p ^ 5 * (1 - p) ^ 6) * (1 - t * p ^ 2) ^ 4 -
        t ^ 2 * nuPolyq 1 t p
          ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4))
          ((1 - p) ^ 9 * (-3 - 29 * p - 174 * p ^ 2 - 246 * p ^ 3 - 868 * p ^ 4))
          ((1 - p) ^ 8 * (-2 - 58 * p + 1176 * p ^ 2 - 520 * p ^ 3 + 11284 * p ^ 4))
          ((1 - p) ^ 7 * (-42 + 2874 * p - 13320 * p ^ 2 + 50856 * p ^ 3 - 135408 * p ^ 4))) /
      (t * (1 - t * p ^ 2) ^ 4) := by
    have h2 := hcu.2.2.2.2 p hp
    have hlin :
        ((120 / 91 : ℝ) / t * ((1 - p) ^ 7 * (858 * p + 6006 * p ^ 2 + 24024 * p ^ 3 + 72072 * p ^ 4) / 20) -
          t * ratW2q 1 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) p) -
        p * ((120 / 91 : ℝ) / t * ((1 - p) ^ 6 * (858 + 5148 * p + 18018 * p ^ 2 + 48048 * p ^ 3 - 792792 * p ^ 4) / 20) -
          t * ratW3q 1 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
            (fun x => (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)) p) =
        ((120 / 91 : ℝ) / t) * (36036 * p ^ 5 * (1 - p) ^ 6) -
        t * (ratW2q 1 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4)) p -
          p * ratW3q 1 t u0Tier4
            (fun x => (1 - x) ^ 9 * (-3 - 29 * x - 174 * x ^ 2 - 246 * x ^ 3 - 868 * x ^ 4))
            (fun x => (1 - x) ^ 8 * (-2 - 58 * x + 1176 * x ^ 2 - 520 * x ^ 3 + 11284 * x ^ 4))
            (fun x => (1 - x) ^ 7 * (-42 + 2874 * x - 13320 * x ^ 2 + 50856 * x ^ 3 - 135408 * x ^ 4)) p) := by ring
    rw [hlin, h2]; unfold u0Tier4; field_simp [hD4, ne_of_gt ht0]
  rw [hdiff]
  exact div_nonneg (cert_tier4_ker_pp hp.1 hp.2 (le_of_lt ht0) (le_of_lt ht1))
    (mul_nonneg (le_of_lt ht0) (pow_nonneg (le_of_lt hD_pos) 4))

/-! #### All-Spin, All-Mass Kernel Positivity (`spin4KernelPM`, `spin4KernelPP`, `r3KernelPM`, `r3KernelPP`) -/

theorem spinning_g4_kernel_pm_tier4_nonneg {m2 : ℝ} (hm2 : 1 ≤ m2) {J : ℕ} (hJ : 4 ≤ J) :
    0 ≤ spin4KernelPM psiTier4 psi0Tier4 (120 / 91) (133 / 79560) (617 / 86632) m2 J := by
  have hm2_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
  set z : ℝ := 1 / m2
  have hz0 : 0 < z := one_div_pos.mpr hm2_pos
  have hz1 : z ≤ 1 := by unfold z; rw [div_le_one hm2_pos]; exact hm2
  have hψ_cont : Continuous psiTier4 := by unfold psiTier4 vTier4; fun_prop
  have hψ0_cont : Continuous psi0Tier4 := by unfold psi0Tier4 u0Tier4; fun_prop
  have hψ_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ psiTier4 p := fun p hp => by
    unfold psiTier4 vTier4; have h1m : 0 ≤ 1 - p := by linarith [hp.2]
    have hp0 : 0 ≤ p := hp.1; positivity
  have hψ0_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ psi0Tier4 p := fun p hp => by
    unfold psi0Tier4 u0Tier4; have h1m : 0 ≤ 1 - p := by linarith [hp.2]
    have hp0 : 0 ≤ p := hp.1; positivity
  have hsplit : ∀ p : ℝ,
      (120 / 91 : ℝ) * psiTier4 p * poleIntegrandPM p m2 J - psi0Tier4 p * ruleAImpIntegrandPM p m2 J =
      ((120 / 91 : ℝ) / z * psiTier4 p * (1 - z * p ^ 2) - z * psi0Tier4 p) *
        jacobiP 0 8 (J - 4) (1 - 2 * z * p ^ 2) +
      psi0Tier4 p * (p ^ 4 / (m2 ^ 2 * (m2 + p ^ 2))) := by
    intro p; unfold poleIntegrandPM ruleAImpIntegrandPM z
    rw [show 1 - 2 * p ^ 2 / m2 = 1 - 2 * (1 / m2) * p ^ 2 by ring]
    field_simp [hm2_ne]; ring
  have hi1 : IntervalIntegrable
      (fun p => ((120 / 91 : ℝ) / z * psiTier4 p * (1 - z * p ^ 2) - z * psi0Tier4 p) *
        jacobiP 0 8 (J - 4) (1 - 2 * z * p ^ 2)) volume 0 1 :=
    ((((continuous_const.mul hψ_cont).mul (by fun_prop)).sub (continuous_const.mul hψ0_cont)).mul
      ((jacobiP0_continuous 8 (J - 4)).comp (by fun_prop))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun p => psi0Tier4 p * (p ^ 4 / (m2 ^ 2 * (m2 + p ^ 2)))) volume 0 1 :=
    (hψ0_cont.continuousOn.mul
      ((by fun_prop : Continuous fun p : ℝ => p ^ 4).continuousOn.div
        (by fun_prop : Continuous fun p : ℝ => m2 ^ 2 * (m2 + p ^ 2)).continuousOn
        (fun p _ => ne_of_gt (mul_pos (sq_pos_of_pos hm2_pos) (by nlinarith [sq_nonneg p]))))).intervalIntegrable
  have hrem_nn : 0 ≤ ∫ p in (0 : ℝ)..1, psi0Tier4 p * (p ^ 4 / (m2 ^ 2 * (m2 + p ^ 2))) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun p hp => ?_
    have h0 := hψ0_nn p hp
    have hd : 0 < m2 ^ 2 * (m2 + p ^ 2) := mul_pos (sq_pos_of_pos hm2_pos) (by nlinarith [sq_nonneg p])
    positivity
  unfold spin4KernelPM
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add hi1 hi2]
  by_cases hJeq : J = 4
  · subst hJeq
    have hP0 : ∀ p : ℝ, jacobiP 0 8 (4 - 4) (1 - 2 * z * p ^ 2) = 1 := fun _ => rfl
    simp_rw [hP0, mul_one]
    have hia : IntervalIntegrable (fun p => (120 / 91 : ℝ) / z * psiTier4 p * (1 - z * p ^ 2)) volume 0 1 :=
      ((continuous_const.mul hψ_cont).mul (by fun_prop : Continuous fun p : ℝ => 1 - z * p ^ 2)).intervalIntegrable 0 1
    have hib : IntervalIntegrable (fun p => z * psi0Tier4 p) volume 0 1 :=
      (continuous_const.mul hψ0_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hia hib, intervalIntegral.integral_const_mul, integral_psi0Tier4]
    have h1 : (120 / 91 : ℝ) * (1769 / 71400 : ℝ) ≤
        ∫ p in (0 : ℝ)..1, (120 / 91 : ℝ) / z * psiTier4 p * (1 - z * p ^ 2) := by
      rw [← integral_psiTier4_one_sub_sq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul (hψ_cont.mul (by fun_prop : Continuous fun p : ℝ => 1 - p ^ 2))).intervalIntegrable 0 1)
        hia fun p hp => ?_
      have hψp := hψ_nn p hp
      have h1m : 1 - p ^ 2 ≤ 1 - z * p ^ 2 := by nlinarith [sq_nonneg p]
      have h1m_nn : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
      have hCz : (120 / 91 : ℝ) ≤ (120 / 91 : ℝ) / z := by rw [le_div_iff₀ hz0]; nlinarith
      calc (120 / 91 : ℝ) * (psiTier4 p * (1 - p ^ 2)) = (120 / 91 : ℝ) * psiTier4 p * (1 - p ^ 2) := by ring
        _ ≤ ((120 / 91 : ℝ) / z) * psiTier4 p * (1 - z * p ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCz hψp) h1m h1m_nn
              (mul_nonneg (by positivity) hψp)
    have h2 : z * (93 / 3640 : ℝ) ≤ 93 / 3640 := by nlinarith
    have htail : -(617 / 86632 : ℝ) ≤
        ((617 / 86632 - 133 / 79560 : ℝ) * ((4 : ℝ) * ((4 : ℝ) + 1) - 21) - 133 / 79560) / m2 ^ 2 := by
      have hnum : (617 / 86632 - 133 / 79560 : ℝ) * ((4 : ℝ) * ((4 : ℝ) + 1) - 21) - 133 / 79560 =
          -(617 / 86632 : ℝ) := by norm_num
      rw [hnum, neg_div]
      have hdiv : (617 / 86632 : ℝ) / m2 ^ 2 ≤ 617 / 86632 := div_le_self (by norm_num) (by nlinarith)
      linarith
    have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [hcast]
    linarith
  · have hJ5_nat : 5 ≤ J := by omega
    have hJ5_real : (5 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ5_nat
    have hsm_nn := tier4_ker_pm_smeared_nonneg (J - 4) hz0 hz1
    have hspin_ge : (9 : ℝ) ≤ (J : ℝ) * ((J : ℝ) + 1) - 21 := by nlinarith
    have htail_nn : 0 ≤ ((617 / 86632 - 133 / 79560 : ℝ) * ((J : ℝ) * ((J : ℝ) + 1) - 21) - 133 / 79560) / m2 ^ 2 :=
      div_nonneg (by nlinarith) (sq_nonneg m2)
    linarith

theorem spinning_g4_kernel_pp_tier4_nonneg {m2 : ℝ} (hm2 : 1 ≤ m2) (J : ℕ) :
    0 ≤ spin4KernelPP psiTier4 psi0Tier4 (120 / 91) (133 / 79560) (617 / 86632) m2 J := by
  have hm2_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
  set z : ℝ := 1 / m2
  have hz0 : 0 < z := one_div_pos.mpr hm2_pos
  have hz1 : z ≤ 1 := by unfold z; rw [div_le_one hm2_pos]; exact hm2
  let r : ℝ → ℝ := fun p => 1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4
  have hψ_cont : Continuous psiTier4 := by unfold psiTier4 vTier4; fun_prop
  have hr_cont : Continuous r := by unfold r; fun_prop
  have hsplit_ae : ∀ᵐ p : ℝ, p ∈ Set.uIoc (0 : ℝ) 1 →
      (120 / 91 : ℝ) * psiTier4 p * poleIntegrandPP p m2 J - psi0Tier4 p * ruleAImpIntegrandPP p m2 J =
      ((120 / 91 : ℝ) / z * psiTier4 p - z * psi0Tier4 p / (1 - z * p ^ 2)) * legendreP J (1 - 2 * z * p ^ 2) +
      psi0Tier4 p * (p ^ 4 / (m2 ^ 2 * (m2 - p ^ 2))) := by
    have hae : ∀ᵐ p : ℝ, p ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hae] with p hp1 hp
    rw [Set.uIoc_of_le zero_le_one] at hp
    have hmp2_ne : m2 - p ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hp.1, lt_of_le_of_ne hp.2 hp1])
    unfold poleIntegrandPP ruleAImpIntegrandPP z
    rw [show 1 - 2 * p ^ 2 / m2 = 1 - 2 * (1 / m2) * p ^ 2 by ring,
        show 1 - 1 / m2 * p ^ 2 = (m2 - p ^ 2) / m2 by field_simp [hm2_ne]]
    field_simp [hm2_ne, hmp2_ne]; ring
  have hi_rat : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun p => (1 - p) ^ 10 * f p / (m2 - p ^ 2)) volume 0 1 := by
    intro f hf
    by_cases hm1 : m2 = 1
    · subst hm1
      have hcont : ContinuousOn (fun p : ℝ => (1 - p) ^ 9 * f p / (1 + p)) (Set.uIcc 0 1) :=
        ((by fun_prop : Continuous fun p : ℝ => (1 - p) ^ 9).mul hf).continuousOn.div
          (by fun_prop : Continuous fun p : ℝ => 1 + p).continuousOn
          (fun p hp => by rw [Set.uIcc_of_le zero_le_one] at hp; linarith [hp.1])
      refine hcont.intervalIntegrable.congr_ae ?_
      have hae : ∀ᵐ p : ℝ, p ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with p hp1 hp
      rw [Set.uIoc_of_le zero_le_one] at hp
      have h1mp : 1 - p ≠ 0 := by linarith [lt_of_le_of_ne hp.2 hp1]
      have h1pp : 1 + p ≠ 0 := by linarith [hp.1]
      rw [show (1 : ℝ) - p ^ 2 = (1 - p) * (1 + p) by ring,
          show (1 - p) ^ 10 = (1 - p) ^ 9 * (1 - p) by rw [pow_succ]]
      field_simp [h1mp, h1pp]
    · have hm_gt1 : 1 < m2 := lt_of_le_of_ne hm2 (Ne.symm hm1)
      exact (((by fun_prop : Continuous fun p : ℝ => (1 - p) ^ 10).mul hf).continuousOn.div
        (by fun_prop : Continuous fun p : ℝ => m2 - p ^ 2).continuousOn
        (fun p hp => by rw [Set.uIcc_of_le zero_le_one] at hp; nlinarith [hp.1, hp.2])).intervalIntegrable
  have hi1 : IntervalIntegrable
      (fun p => ((120 / 91 : ℝ) / z * psiTier4 p - z * psi0Tier4 p / (1 - z * p ^ 2)) *
        legendreP J (1 - 2 * z * p ^ 2)) volume 0 1 := by
    have hA : IntervalIntegrable (fun p => (120 / 91 : ℝ) / z * psiTier4 p * legendreP J (1 - 2 * z * p ^ 2)) volume 0 1 :=
      ((continuous_const.mul hψ_cont).mul ((gegenbauerP_continuous 4 J).comp (by fun_prop))).intervalIntegrable 0 1
    have hB := hi_rat (fun p => p * r p * legendreP J (1 - 2 * z * p ^ 2))
      ((continuous_id.mul hr_cont).mul ((gegenbauerP_continuous 4 J).comp (by fun_prop)))
    refine (hA.sub hB).congr_ae ?_
    filter_upwards with p
    unfold psi0Tier4 u0Tier4 r z
    rw [show 1 - 1 / m2 * p ^ 2 = (m2 - p ^ 2) / m2 by field_simp [hm2_ne]]
    by_cases hmp2 : m2 - p ^ 2 = 0
    · simp [hmp2]
    · field_simp [hm2_ne, hmp2]
  have hi2 : IntervalIntegrable (fun p => psi0Tier4 p * (p ^ 4 / (m2 ^ 2 * (m2 - p ^ 2)))) volume 0 1 := by
    have hB := hi_rat (fun p => p ^ 5 * r p / m2 ^ 2) (by unfold r; fun_prop)
    refine hB.congr_ae ?_
    filter_upwards with p
    unfold psi0Tier4 u0Tier4 r
    by_cases hmp2 : m2 - p ^ 2 = 0
    · simp [hmp2]
    · field_simp [hm2_ne, hmp2]
  have hrem_nn : 0 ≤ ∫ p in (0 : ℝ)..1, psi0Tier4 p * (p ^ 4 / (m2 ^ 2 * (m2 - p ^ 2))) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    have hae : ∀ᵐ p : ℝ, p ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with p hp1 hp
    have hp_lt1 : p < 1 := lt_of_le_of_ne hp.2 hp1
    have hp0 : 0 ≤ p := le_of_lt hp.1
    have hden : 0 < m2 ^ 2 * (m2 - p ^ 2) := mul_pos (sq_pos_of_pos hm2_pos) (by nlinarith [hp.1, hp_lt1])
    have h1mp : 0 ≤ 1 - p := by linarith
    unfold psi0Tier4 u0Tier4; positivity
  unfold spin4KernelPP
  rw [intervalIntegral.integral_congr_ae hsplit_ae, intervalIntegral.integral_add hi1 hi2]
  have hsm_nn := tier4_ker_pp_smeared_nonneg J hz0 hz1
  have htail_nn : 0 ≤ (133 / 79560 + (617 / 86632 - 133 / 79560 : ℝ) * ((J : ℝ) * ((J : ℝ) + 1))) / m2 ^ 2 := by
    have : 0 ≤ (J : ℝ) * ((J : ℝ) + 1) := by positivity
    exact div_nonneg (by nlinarith) (sq_nonneg m2)
  linarith

theorem spinning_r3_kernel_pm_tier4_nonneg {m2 : ℝ} (hm2 : 1 ≤ m2) {J : ℕ} (hJ : 4 ≤ J) :
    0 ≤ r3KernelPM psiTier4 (71400 / 1769) m2 J := by
  have hm2_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
  set z : ℝ := 1 / m2
  have hz0 : 0 < z := one_div_pos.mpr hm2_pos
  have hz1 : z ≤ 1 := by unfold z; rw [div_le_one hm2_pos]; exact hm2
  have hrew : ∀ p : ℝ, psiTier4 p * poleIntegrandPM p m2 J =
      (psiTier4 p * (1 - z * p ^ 2) / z) * jacobiP 0 8 (J - 4) (1 - 2 * z * p ^ 2) := by
    intro p; unfold poleIntegrandPM z
    rw [show 1 - 2 * p ^ 2 / m2 = 1 - 2 * (1 / m2) * p ^ 2 by ring]
    field_simp [hm2_ne]
  unfold r3KernelPM
  simp_rw [hrew]
  by_cases hJeq : J = 4
  · subst hJeq
    have hP0 : ∀ p : ℝ, jacobiP 0 8 (4 - 4) (1 - 2 * z * p ^ 2) = 1 := fun _ => rfl
    simp_rw [hP0, mul_one]
    have hge : (1769 / 71400 : ℝ) ≤ ∫ p in (0 : ℝ)..1, psiTier4 p * (1 - z * p ^ 2) / z := by
      rw [← integral_psiTier4_one_sub_sq]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by unfold psiTier4 vTier4; fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by unfold psiTier4 vTier4; fun_prop : Continuous _).intervalIntegrable 0 1) fun p hp => ?_
      have hψp : 0 ≤ psiTier4 p := by
        unfold psiTier4 vTier4; have h1m : 0 ≤ 1 - p := by linarith [hp.2]
        have hp0 : 0 ≤ p := hp.1; positivity
      have h1m : 1 - p ^ 2 ≤ 1 - z * p ^ 2 := by nlinarith [sq_nonneg p]
      have h1m_nn : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
      have hle1 : psiTier4 p * (1 - p ^ 2) ≤ psiTier4 p * (1 - z * p ^ 2) :=
        mul_le_mul_of_nonneg_left h1m hψp
      rw [le_div_iff₀ hz0]
      nlinarith [mul_nonneg hψp h1m_nn]
    have htail : -(1 : ℝ) ≤ ((4 : ℝ) * ((4 : ℝ) + 1) - 21) / m2 ^ 2 := by
      rw [show ((4 : ℝ) * ((4 : ℝ) + 1) - 21) = -(1 : ℝ) by norm_num, neg_div]
      have : (1 : ℝ) / m2 ^ 2 ≤ 1 := div_le_self zero_le_one (by nlinarith)
      linarith
    have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [hcast]
    linarith
  · have hJ5_nat : 5 ≤ J := by omega
    have hJ5_real : (5 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ5_nat
    have hsm_nn := tier4_pole_pm_smeared_nonneg (J - 4) hz0 hz1
    have htail_nn : 0 ≤ ((J : ℝ) * ((J : ℝ) + 1) - 21) / m2 ^ 2 :=
      div_nonneg (by nlinarith) (sq_nonneg m2)
    linarith

theorem spinning_r3_kernel_pp_tier4_nonneg {m2 : ℝ} (hm2 : 1 ≤ m2) (J : ℕ) :
    0 ≤ r3KernelPP psiTier4 (71400 / 1769) m2 J := by
  have hm2_pos : 0 < m2 := lt_of_lt_of_le zero_lt_one hm2
  set z : ℝ := 1 / m2
  have hz0 : 0 < z := one_div_pos.mpr hm2_pos
  have hz1 : z ≤ 1 := by unfold z; rw [div_le_one hm2_pos]; exact hm2
  have hrew : ∀ p : ℝ, psiTier4 p * poleIntegrandPP p m2 J =
      (psiTier4 p / z) * legendreP J (1 - 2 * z * p ^ 2) := by
    intro p; unfold poleIntegrandPP z
    rw [show 1 - 2 * p ^ 2 / m2 = 1 - 2 * (1 / m2) * p ^ 2 by ring]
    field_simp [ne_of_gt hm2_pos]
  unfold r3KernelPP
  simp_rw [hrew]
  have hsm_nn := tier4_pole_pp_smeared_nonneg J hz0 hz1
  have htail_nn : 0 ≤ ((J : ℝ) * ((J : ℝ) + 1)) / m2 ^ 2 := by positivity
  linarith

/-! #### World-Record Flagship Tier-4 Infinite-Tower Unconditional 4D Non-SUSY Spinning Bounds -/

/-- **WORLD-RECORD TIER-4 UNCONDITIONAL 4D NON-SUSY SPINNING $R^4$ QUANTUM GRAVITY BOUND**
(`unconditional_4d_nonsusy_r4_bound_tier4`, $1600 / 31 \approx \mathbf{51.61}$!,
**53.5% sharper** than `9438 / 85 ≈ 111.04`, ZERO supersymmetry, ZERO `hpos`, ZERO spin cap!):
$$0 \le (\alpha_4 + \alpha_4') M^6
  \le (\alpha_4 + \alpha_4') M^6 + \frac{3085}{11067}\,\frac{(\alpha_3^2 + \tilde\alpha_3^2) M^8}{4}
  \le \frac{1600}{31}\log\!\left(\frac{M}{m_{\mathrm{IR}}}\right) + \frac{128}{93}.$$ -/
theorem unconditional_4d_nonsusy_r4_bound_tier4 (T : Spinning4DTower)
    {M m_IR α4 α4' α3 α3tilde : ℝ} (hM : 0 < M) (hmIR0 : 0 < m_IR) (hmIR_le : m_IR ≤ M)
    (hg4 : T.g4 = (α4 + α4') * M ^ 6)
    (hc3 : T.c3 = (α3 ^ 2 + α3tilde ^ 2) * M ^ 8 / 4)
    (P_IR G : ℝ → ℝ)
    (hP_le : ∀ p ∈ Set.Ioo (0 : ℝ) 1, P_IR p ≤ min (1 / p ^ 2) ((M / m_IR) ^ 2))
    (hG_ge : ∀ p ∈ Set.Ioo (0 : ℝ) 1, T.g4 + (T.g5 + T.c3) * p ^ 2 ≤ G p)
    (hpole : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n => (T.level n).poleSum p) (P_IR p))
    (hruleA : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n => (T.level n).ruleAImpSum p) (G p))
    (hL1 : Summable (fun n => ∫ p in Set.Ioc (0 : ℝ) 1,
      ‖(120 / 91 : ℝ) * psiTier4 p * (T.level n).poleSum p - psi0Tier4 p * (T.level n).ruleAImpSum p‖)) :
    0 ≤ (α4 + α4') * M ^ 6 ∧
    (α4 + α4') * M ^ 6 + (3085 / 11067 : ℝ) * ((α3 ^ 2 + α3tilde ^ 2) * M ^ 8 / 4) ≤
      (1600 / 31 : ℝ) * Real.log (M / m_IR) + 128 / 93 ∧
    (α4 + α4') * M ^ 6 ≤ (1600 / 31 : ℝ) * Real.log (M / m_IR) + 128 / 93 := by
  set ε : ℝ := m_IR / M
  have hε0 : 0 < ε := div_pos hmIR0 hM
  have hε1 : ε ≤ 1 := (div_le_one hM).mpr hmIR_le
  have hinv : 1 / ε = M / m_IR := by unfold ε; field_simp [ne_of_gt hM, ne_of_gt hmIR0]
  have hP_le' : ∀ p ∈ Set.Ioo (0 : ℝ) 1, P_IR p ≤ min (1 / p ^ 2) (1 / ε ^ 2) := by
    intro p hp
    have hsq : 1 / ε ^ 2 = (M / m_IR) ^ 2 := by rw [← hinv]; ring
    rw [hsq]; exact hP_le p hp
  have hfun : psi0Tier4 = fun p => p * ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4)) := by
    ext p; unfold psi0Tier4 u0Tier4; ring
  have hfun_pt : ∀ p : ℝ, p * ((1 - p) ^ 10 * (1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4)) = psi0Tier4 p :=
    fun p => by unfold psi0Tier4 u0Tier4; ring
  have hU_int : IntervalIntegrable (fun p => psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2)) volume 0 1 := by
    unfold psiTier4; exact pole_min_intervalIntegrable (by unfold vTier4; fun_prop) hε0 hε1
  have hmain := T.master_r4_r3_bound (ψ := psiTier4)
    (r := fun p => 1 + 7 * p + 24 * p ^ 2 + 38 * p ^ 3 + 62 * p ^ 4)
    (C := 120 / 91) (N0 := 93 / 3640) (γ₁ := 133 / 79560) (lam := 617 / 86632)
    (by unfold psiTier4 vTier4; fun_prop) (by fun_prop)
    (fun p hp => by
      unfold psiTier4 vTier4; have h1m : 0 ≤ 1 - p := by linarith [hp.2]
      have hp0 : 0 ≤ p := hp.1; positivity)
    (fun p hp => by have hp0 : 0 ≤ p := hp.1; positivity) (by norm_num)
    (by simp_rw [hfun_pt]; exact integral_psi0Tier4)
    (by simp_rw [hfun_pt]; exact integral_p2_psi0Tier4)
    (fun m2 J hm2 hJ => by rw [← hfun]; exact spinning_g4_kernel_pm_tier4_nonneg hm2 hJ)
    (fun m2 J hm2 => by rw [← hfun]; exact spinning_g4_kernel_pp_tier4_nonneg hm2 J)
    P_IR G (fun p => min (1 / p ^ 2) (1 / ε ^ 2))
    hU_int hP_le' hG_ge hpole hruleA (by simp_rw [hfun_pt]; exact hL1)
  have hpole_le := pole_integral_min_psiTier4_le hε0 hε1
  rw [hinv] at hpole_le
  rw [hg4, hc3] at hmain
  have hc3_nn : 0 ≤ (α3 ^ 2 + α3tilde ^ 2) * M ^ 8 / 4 := by positivity
  refine ⟨hmain.1, ?_, ?_⟩
  · linarith [hmain.2]
  · linarith [hmain.2]

/-- **WORLD-RECORD TIER-4 UNCONDITIONAL 4D NON-SUSY SPINNING $R^3$ QUANTUM GRAVITY BOUND**
(`unconditional_4d_nonsusy_r3_bound_tier4`, $71400 / 1769 \approx \mathbf{40.36}$!,
**59.0% sharper** than `6006 / 61 ≈ 98.46`, ZERO supersymmetry, ZERO `hpos`, ZERO spin cap!):
$$0 \le \frac{(\alpha_3^2 + \tilde\alpha_3^2) M^8}{4}
  \le \frac{71400}{1769}\log\!\left(\frac{M}{m_{\mathrm{IR}}}\right) + \frac{1904}{1769}.$$ -/
theorem unconditional_4d_nonsusy_r3_bound_tier4 (T : Spinning4DTower)
    {M m_IR α3 α3tilde : ℝ} (hM : 0 < M) (hmIR0 : 0 < m_IR) (hmIR_le : m_IR ≤ M)
    (hc3 : T.c3 = (α3 ^ 2 + α3tilde ^ 2) * M ^ 8 / 4)
    (P_IR : ℝ → ℝ)
    (hP_le : ∀ p ∈ Set.Ioo (0 : ℝ) 1, P_IR p ≤ min (1 / p ^ 2) ((M / m_IR) ^ 2))
    (hpole : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n => (T.level n).poleSum p) (P_IR p))
    (hL1 : Summable (fun n => ∫ p in Set.Ioc (0 : ℝ) 1, ‖psiTier4 p * (T.level n).poleSum p‖)) :
    0 ≤ (α3 ^ 2 + α3tilde ^ 2) * M ^ 8 / 4 ∧
    (α3 ^ 2 + α3tilde ^ 2) * M ^ 8 / 4 ≤ (71400 / 1769 : ℝ) * Real.log (M / m_IR) + 1904 / 1769 := by
  set ε : ℝ := m_IR / M
  have hε0 : 0 < ε := div_pos hmIR0 hM
  have hε1 : ε ≤ 1 := (div_le_one hM).mpr hmIR_le
  have hinv : 1 / ε = M / m_IR := by unfold ε; field_simp [ne_of_gt hM, ne_of_gt hmIR0]
  have hP_le' : ∀ p ∈ Set.Ioo (0 : ℝ) 1, P_IR p ≤ min (1 / p ^ 2) (1 / ε ^ 2) := by
    intro p hp
    have hsq : 1 / ε ^ 2 = (M / m_IR) ^ 2 := by rw [← hinv]; ring
    rw [hsq]; exact hP_le p hp
  have hU_int : IntervalIntegrable (fun p => psiTier4 p * min (1 / p ^ 2) (1 / ε ^ 2)) volume 0 1 := by
    unfold psiTier4; exact pole_min_intervalIntegrable (by unfold vTier4; fun_prop) hε0 hε1
  have hmain := T.master_r3_bound (ψ := psiTier4) (C3 := 71400 / 1769)
    (by unfold psiTier4 vTier4; fun_prop)
    (fun p hp => by
      unfold psiTier4 vTier4; have h1m : 0 ≤ 1 - p := by linarith [hp.2]
      have hp0 : 0 ≤ p := hp.1; positivity)
    (by norm_num)
    (fun m2 J hm2 hJ => spinning_r3_kernel_pm_tier4_nonneg hm2 hJ)
    (fun m2 J hm2 => spinning_r3_kernel_pp_tier4_nonneg hm2 J)
    P_IR (fun p => min (1 / p ^ 2) (1 / ε ^ 2)) hU_int hP_le' hpole hL1
  have hpole_le := pole_integral_min_psiTier4_le hε0 hε1
  rw [hinv] at hpole_le
  rw [hc3] at hmain
  exact ⟨by positivity, by linarith⟩

end GravBootstrap
end
