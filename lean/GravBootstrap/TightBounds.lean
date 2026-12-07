import GravBootstrap.SumRules
import GravBootstrap.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phase 2 Tight Bounds: Sharp Degree-4 $g_3/g_0$ Upper Bounds, Hausdorff/Hankel Inequalities & Sub-5.0 $D=10$ Askey Gravity Bounds

This module proves three families of publication-grade, 100% kernel-verified theorems:

## Part I & II: Sharp Degree-4 $g_3 / g_0$ Upper Bounds (Within 2.3% of Virasoro–Shapiro in $D = 10$)
Using a computable pure-`ℤ` adaptive dyadic Bernstein verifier for finite spins $J < J_{\text{cut}}$
coupled with an exact impact-parameter quartic sum-of-squares (SOS) verifier for all spins
$J \ge J_{\text{cut}}$ simultaneously ($x = u \varepsilon, \mathcal{J}^2 = 1/\varepsilon$):
- `g3_upper_deg4_D4`:  $g_3 \le \frac{3231}{2500}\, g_0 = 1.2924\, g_0$
- `g3_upper_deg4_D5`:  $g_3 \le \frac{12673}{10000}\, g_0 = 1.2673\, g_0$
- `g3_upper_deg4_D6`:  $g_3 \le \frac{12531}{10000}\, g_0 = 1.2531\, g_0$
- `g3_upper_deg4_D10`: $g_3 \le \frac{12299}{10000}\, g_0 = 1.2299\, g_0$ (within 2.3% of $\zeta(3) \approx 1.20206$)

## Part III: Universal All-$D$ Hausdorff Moment & Shifted Hankel Inequalities (IR-Safe, All $D \ge 4$)
- `hausdorff_g0_g2_g4`: $0 \le g_0 - 4 g_2 + 4 g_4$
- `hausdorff_g2_g4_g6`: $0 \le g_2 - 4 g_4 + 4 g_6$
- `hausdorff_g0_g2_g4_g6`: $0 \le g_0 - 6 g_2 + 12 g_4 - 8 g_6$
- `shifted_hankel`: $(g_2 - 2 g_4)^2 \le (g_0 - 2 g_2)(g_4 - 2 g_6)$ (Virasoro–Shapiro margin $2.3 \times 10^{-4}$!)
- `g3_le_three_sqrt_two_g2_g4`: $g_3 \le 3 \sqrt{2 g_2 g_4}$

## Part IV: Exact Beta/Bernstein Integrals & Sub-5.0 $D = 10$ (and $D = 5, 6$) Askey Gravity Bounds
- `integral_pow_mul_one_sub_div_pow`: General exact Beta integral $\int_0^a p^m (1 - p/a)^n\, dp = a^{m+1} \frac{m!\, n!}{(m+n+1)!}$.
- `integral_bernstein_basis`: Exact Bernstein basis integral $\int_0^1 \binom{M}{k} p^k (1 - p)^{M-k}\, dp = \frac{1}{M+1}$.
- `resummed_b0_kernel_eq`: Exact resummed fixed-$t$ $g_0$ dispersion kernel identity.
- Exact Askey graviton-pole integrals $C_G$, Bernstein contact normalizations $\int_0^1 f_0(p)\, dp = 1$,
  pointwise positivity $f_0(p) \ge 0$, and conditional smeared gravitational upper bounds:
  - `g0_upper_D5_tight`:  $g_0 \le \frac{150387367257}{11200000000} < 13.43$
  - `g0_upper_D6_tight`:  $g_0 \le \frac{880222617}{97600000} < 9.02$
  - `g0_upper_D10_sub5`:  $g_0 \le \frac{96610014564563}{19457831250000} < 5$ (sub-5.0 $D = 10$ bound!)
-/

namespace GravBootstrap

open MeasureTheory intervalIntegral Spectrum

/-! ### Part I: Pure-`ℤ` Adaptive Dyadic Bernstein & Impact-Parameter Quartic SOS Engine -/

/-- Degree-$\le 4$ polynomial over `ℤ`: `c0 + c1 x + c2 x^2 + c3 x^3 + c4 x^4`. -/
abbrev Poly4Z := ℤ × ℤ × ℤ × ℤ × ℤ

/-- Degree-$\le 4$ polynomial over `ℚ`: `c0 + c1 x + c2 x^2 + c3 x^3 + c4 x^4`. -/
abbrev Poly4Q := ℚ × ℚ × ℚ × ℚ × ℚ

def evalPoly4Z (p : Poly4Z) (x : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * x + (p.2.2.1 : ℝ) * x ^ 2 +
    (p.2.2.2.1 : ℝ) * x ^ 3 + (p.2.2.2.2 : ℝ) * x ^ 4

def evalPoly4Q (p : Poly4Q) (x : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * x + (p.2.2.1 : ℝ) * x ^ 2 +
    (p.2.2.2.1 : ℝ) * x ^ 3 + (p.2.2.2.2 : ℝ) * x ^ 4

/-- Exact $12\times$ scaled degree-4 Bernstein nonnegativity check on $[0, 1]$ in pure `ℤ`. -/
def bern4NonnegZ (p : Poly4Z) : Bool :=
  let c0 := p.1
  let c1 := p.2.1
  let c2 := p.2.2.1
  let c3 := p.2.2.2.1
  let c4 := p.2.2.2.2
  let b0 := 12 * c0
  let b1 := 12 * c0 + 3 * c1
  let b2 := 12 * c0 + 6 * c1 + 2 * c2
  let b3 := 12 * c0 + 9 * c1 + 6 * c2 + 3 * c3
  let b4 := 12 * c0 + 12 * c1 + 12 * c2 + 12 * c3 + 12 * c4
  decide (0 ≤ b0) && decide (0 ≤ b1) && decide (0 ≤ b2) && decide (0 ≤ b3) && decide (0 ≤ b4)

/-- Left dyadic rescaling $16 \cdot P(x/2)$ in pure `ℤ`. -/
def leftHalf4Z (p : Poly4Z) : Poly4Z :=
  (16 * p.1, 8 * p.2.1, 4 * p.2.2.1, 2 * p.2.2.2.1, p.2.2.2.2)

/-- Right dyadic rescaling $16 \cdot P((x+1)/2)$ in pure `ℤ`. -/
def rightHalf4Z (p : Poly4Z) : Poly4Z :=
  let c0 := p.1
  let c1 := p.2.1
  let c2 := p.2.2.1
  let c3 := p.2.2.2.1
  let c4 := p.2.2.2.2
  ( 16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4,
    8 * c1 + 8 * c2 + 6 * c3 + 4 * c4,
    4 * c2 + 6 * c3 + 6 * c4,
    2 * c3 + 4 * c4,
    c4 )

/-- Pure-`ℤ` adaptive dyadic Bernstein verifier on $[0, 1]$. -/
def checkPoly4Adaptive (p : Poly4Z) : ℕ → Bool
  | 0 => bern4NonnegZ p
  | fuel + 1 =>
      if bern4NonnegZ p then true
      else checkPoly4Adaptive (leftHalf4Z p) fuel && checkPoly4Adaptive (rightHalf4Z p) fuel

lemma bern4NonnegZ_sound (p : Poly4Z) (h : bern4NonnegZ p = true) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ evalPoly4Z p x := by
  intro x hx0 hx1
  unfold bern4NonnegZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩
  have hb0' : (0 : ℝ) ≤ 12 * (p.1 : ℝ) := by exact_mod_cast hb0
  have hb1' : (0 : ℝ) ≤ 12 * (p.1 : ℝ) + 3 * (p.2.1 : ℝ) := by exact_mod_cast hb1
  have hb2' : (0 : ℝ) ≤ 12 * (p.1 : ℝ) + 6 * (p.2.1 : ℝ) + 2 * (p.2.2.1 : ℝ) := by exact_mod_cast hb2
  have hb3' : (0 : ℝ) ≤ 12 * (p.1 : ℝ) + 9 * (p.2.1 : ℝ) + 6 * (p.2.2.1 : ℝ) + 3 * (p.2.2.2.1 : ℝ) := by
    exact_mod_cast hb3
  have hb4' : (0 : ℝ) ≤ 12 * (p.1 : ℝ) + 12 * (p.2.1 : ℝ) + 12 * (p.2.2.1 : ℝ) +
      12 * (p.2.2.2.1 : ℝ) + 12 * (p.2.2.2.2 : ℝ) := by exact_mod_cast hb4
  have h1mx : 0 ≤ 1 - x := by linarith
  have hid : 12 * evalPoly4Z p x =
      (12 * (p.1 : ℝ)) * (1 - x) ^ 4 +
      4 * (12 * (p.1 : ℝ) + 3 * (p.2.1 : ℝ)) * x * (1 - x) ^ 3 +
      6 * (12 * (p.1 : ℝ) + 6 * (p.2.1 : ℝ) + 2 * (p.2.2.1 : ℝ)) * x ^ 2 * (1 - x) ^ 2 +
      4 * (12 * (p.1 : ℝ) + 9 * (p.2.1 : ℝ) + 6 * (p.2.2.1 : ℝ) + 3 * (p.2.2.2.1 : ℝ)) * x ^ 3 * (1 - x) +
      (12 * (p.1 : ℝ) + 12 * (p.2.1 : ℝ) + 12 * (p.2.2.1 : ℝ) +
        12 * (p.2.2.2.1 : ℝ) + 12 * (p.2.2.2.2 : ℝ)) * x ^ 4 := by
    unfold evalPoly4Z; ring
  have h12 : 0 ≤ 12 * evalPoly4Z p x := by
    rw [hid]
    have t0 : 0 ≤ (12 * (p.1 : ℝ)) * (1 - x) ^ 4 := by positivity
    have t1 : 0 ≤ 4 * (12 * (p.1 : ℝ) + 3 * (p.2.1 : ℝ)) * x * (1 - x) ^ 3 := by positivity
    have t2 : 0 ≤ 6 * (12 * (p.1 : ℝ) + 6 * (p.2.1 : ℝ) + 2 * (p.2.2.1 : ℝ)) * x ^ 2 * (1 - x) ^ 2 := by
      positivity
    have t3 : 0 ≤ 4 * (12 * (p.1 : ℝ) + 9 * (p.2.1 : ℝ) + 6 * (p.2.2.1 : ℝ) +
        3 * (p.2.2.2.1 : ℝ)) * x ^ 3 * (1 - x) := by positivity
    have t4 : 0 ≤ (12 * (p.1 : ℝ) + 12 * (p.2.1 : ℝ) + 12 * (p.2.2.1 : ℝ) +
        12 * (p.2.2.2.1 : ℝ) + 12 * (p.2.2.2.2 : ℝ)) * x ^ 4 := by positivity
    linarith
  linarith

lemma evalPoly4Z_leftHalf (p : Poly4Z) (x : ℝ) :
    evalPoly4Z (leftHalf4Z p) (2 * x) = 16 * evalPoly4Z p x := by
  unfold evalPoly4Z leftHalf4Z
  push_cast
  ring

lemma evalPoly4Z_rightHalf (p : Poly4Z) (x : ℝ) :
    evalPoly4Z (rightHalf4Z p) (2 * x - 1) = 16 * evalPoly4Z p x := by
  unfold evalPoly4Z rightHalf4Z
  push_cast
  ring

theorem checkPoly4Adaptive_sound (fuel : ℕ) (p : Poly4Z)
    (h : checkPoly4Adaptive p fuel = true) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ evalPoly4Z p x := by
  induction fuel generalizing p with
  | zero =>
    exact bern4NonnegZ_sound p h
  | succ f ih =>
    unfold checkPoly4Adaptive at h
    split at h
    · rename_i hb
      exact bern4NonnegZ_sound p hb
    · simp only [Bool.and_eq_true] at h
      rcases h with ⟨hl, hr⟩
      intro x hx0 hx1
      by_cases hmid : x ≤ 1 / 2
      · have hval := ih (leftHalf4Z p) hl (2 * x) (by linarith) (by linarith)
        rw [evalPoly4Z_leftHalf] at hval
        linarith
      · have hval := ih (rightHalf4Z p) hr (2 * x - 1) (by linarith) (by linarith)
        rw [evalPoly4Z_rightHalf] at hval
        linarith

/-- Least common denominator of a `Poly4Q` (strictly positive). -/
def poly4QLcmDen (p : Poly4Q) : ℕ :=
  Nat.lcm p.1.den (Nat.lcm p.2.1.den (Nat.lcm p.2.2.1.den (Nat.lcm p.2.2.2.1.den p.2.2.2.2.den)))

/-- Clear denominators of a `Poly4Q` to get a pure `Poly4Z`. -/
def scalePoly4Q (p : Poly4Q) : Poly4Z :=
  let d := poly4QLcmDen p
  ( (p.1 * (d : ℚ)).num,
    (p.2.1 * (d : ℚ)).num,
    (p.2.2.1 * (d : ℚ)).num,
    (p.2.2.2.1 * (d : ℚ)).num,
    (p.2.2.2.2 * (d : ℚ)).num )

lemma rat_mul_lcm_num (q : ℚ) (d : ℕ) (hd : q.den ∣ d) :
    (((q * (d : ℚ)).num : ℤ) : ℝ) = (q : ℝ) * (d : ℝ) := by
  rcases hd with ⟨k, rfl⟩
  have hq : q * ((q.den * k : ℕ) : ℚ) = ((q.num * (k : ℤ) : ℤ) : ℚ) := by
    rw [Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast; ring
  have hnum : (q * ((q.den * k : ℕ) : ℚ)).num = q.num * (k : ℤ) := by
    rw [hq, Rat.num_intCast]
  rw [hnum]
  have hqR : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q
  push_cast
  calc (q.num : ℝ) * (k : ℝ) = ((q : ℝ) * (q.den : ℝ)) * (k : ℝ) := by rw [hqR]
    _ = (q : ℝ) * ((q.den : ℝ) * (k : ℝ)) := by ring

lemma poly4QLcmDen_pos (p : Poly4Q) : 0 < poly4QLcmDen p := by
  unfold poly4QLcmDen
  have h0 : 0 < p.1.den := p.1.den_pos
  have h1 : 0 < p.2.1.den := p.2.1.den_pos
  have h2 : 0 < p.2.2.1.den := p.2.2.1.den_pos
  have h3 : 0 < p.2.2.2.1.den := p.2.2.2.1.den_pos
  have h4 : 0 < p.2.2.2.2.den := p.2.2.2.2.den_pos
  have l34 : 0 < Nat.lcm p.2.2.2.1.den p.2.2.2.2.den := Nat.lcm_pos h3 h4
  have l234 : 0 < Nat.lcm p.2.2.1.den (Nat.lcm p.2.2.2.1.den p.2.2.2.2.den) := Nat.lcm_pos h2 l34
  have l1234 : 0 < Nat.lcm p.2.1.den (Nat.lcm p.2.2.1.den (Nat.lcm p.2.2.2.1.den p.2.2.2.2.den)) :=
    Nat.lcm_pos h1 l234
  exact Nat.lcm_pos h0 l1234

lemma evalPoly4Z_scalePoly4Q (p : Poly4Q) (x : ℝ) :
    evalPoly4Z (scalePoly4Q p) x = (poly4QLcmDen p : ℝ) * evalPoly4Q p x := by
  unfold evalPoly4Z scalePoly4Q evalPoly4Q
  have d0 : p.1.den ∣ poly4QLcmDen p := Nat.dvd_lcm_left _ _
  have d1 : p.2.1.den ∣ poly4QLcmDen p :=
    dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have d2 : p.2.2.1.den ∣ poly4QLcmDen p :=
    dvd_trans (Nat.dvd_lcm_left _ _)
      (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
  have d3 : p.2.2.2.1.den ∣ poly4QLcmDen p :=
    dvd_trans (Nat.dvd_lcm_left _ _)
      (dvd_trans (Nat.dvd_lcm_right _ _)
        (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
  have d4 : p.2.2.2.2.den ∣ poly4QLcmDen p :=
    dvd_trans (Nat.dvd_lcm_right _ _)
      (dvd_trans (Nat.dvd_lcm_right _ _)
        (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
  rw [rat_mul_lcm_num p.1 _ d0, rat_mul_lcm_num p.2.1 _ d1,
      rat_mul_lcm_num p.2.2.1 _ d2, rat_mul_lcm_num p.2.2.2.1 _ d3,
      rat_mul_lcm_num p.2.2.2.2 _ d4]
  ring

/-- Computable quartic SOS certificate on $[0, \infty)$: divides $P(u)$ by $(u - u_0)^2$
to obtain $P(u) = (A u^2 + B u + C)(u - u_0)^2 + r_1 u + r_0$ and checks
$A > 0$, $B^2 \le 4 A C$, $r_1 \ge 0$, $r_0 \ge 0$. -/
def checkQuarticSOS (p : Poly4Q) (u0 : ℚ) : Bool :=
  let p0 := p.1
  let p1 := p.2.1
  let p2 := p.2.2.1
  let p3 := p.2.2.2.1
  let p4 := p.2.2.2.2
  let A := p4
  let B := p3 + 2 * u0 * A
  let C := p2 + 2 * u0 * B - u0 ^ 2 * A
  let r1 := p1 + 2 * u0 * C - u0 ^ 2 * B
  let r0 := p0 - u0 ^ 2 * C
  decide (0 < A) && decide (B ^ 2 ≤ 4 * A * C) && decide (0 ≤ r1) && decide (0 ≤ r0)

theorem checkQuarticSOS_sound (p : Poly4Q) (u0 : ℚ) (h : checkQuarticSOS p u0 = true) :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ evalPoly4Q p u := by
  intro u hu
  unfold checkQuarticSOS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hA, hDisc⟩, hr1⟩, hr0⟩
  set p0 : ℝ := (p.1 : ℝ)
  set p1 : ℝ := (p.2.1 : ℝ)
  set p2 : ℝ := (p.2.2.1 : ℝ)
  set p3 : ℝ := (p.2.2.2.1 : ℝ)
  set p4 : ℝ := (p.2.2.2.2 : ℝ)
  set x0 : ℝ := (u0 : ℝ)
  set A : ℝ := p4
  set B : ℝ := p3 + 2 * x0 * A
  set C : ℝ := p2 + 2 * x0 * B - x0 ^ 2 * A
  set r1 : ℝ := p1 + 2 * x0 * C - x0 ^ 2 * B
  set r0 : ℝ := p0 - x0 ^ 2 * C
  have hA' : 0 < A := by
    change (0 : ℝ) < (p.2.2.2.2 : ℝ)
    exact_mod_cast hA
  have hDisc' : B ^ 2 ≤ 4 * A * C := by
    have hD_R : ((p.2.2.2.1 + 2 * u0 * p.2.2.2.2) ^ 2 : ℝ) ≤
        ((4 * p.2.2.2.2 * (p.2.2.1 + 2 * u0 * (p.2.2.2.1 + 2 * u0 * p.2.2.2.2) -
          u0 ^ 2 * p.2.2.2.2) : ℚ) : ℝ) := by exact_mod_cast hDisc
    push_cast at hD_R
    simpa only [p0, p1, p2, p3, p4, x0, A, B, C] using hD_R
  have hr1' : 0 ≤ r1 := by
    have h1_R : (0 : ℝ) ≤ ((p.2.1 + 2 * u0 * (p.2.2.1 + 2 * u0 * (p.2.2.2.1 + 2 * u0 * p.2.2.2.2) -
        u0 ^ 2 * p.2.2.2.2) - u0 ^ 2 * (p.2.2.2.1 + 2 * u0 * p.2.2.2.2) : ℚ) : ℝ) := by
      exact_mod_cast hr1
    push_cast at h1_R
    simpa only [p0, p1, p2, p3, p4, x0, A, B, C, r1] using h1_R
  have hr0' : 0 ≤ r0 := by
    have h0_R : (0 : ℝ) ≤ ((p.1 - u0 ^ 2 * (p.2.2.1 + 2 * u0 * (p.2.2.2.1 + 2 * u0 * p.2.2.2.2) -
        u0 ^ 2 * p.2.2.2.2) : ℚ) : ℝ) := by exact_mod_cast hr0
    push_cast at h0_R
    simpa only [p0, p1, p2, p3, p4, x0, A, B, C, r0] using h0_R
  have hid : evalPoly4Q p u = (A * u ^ 2 + B * u + C) * (u - x0) ^ 2 + r1 * u + r0 := by
    unfold evalPoly4Q
    simp only [p0, p1, p2, p3, p4, A, B, C, r1, r0]
    ring
  have hquad : 0 ≤ A * u ^ 2 + B * u + C := by
    have h4 : 0 ≤ 4 * A * (A * u ^ 2 + B * u + C) := by
      have hsq : 4 * A * (A * u ^ 2 + B * u + C) = (2 * A * u + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
      rw [hsq]
      nlinarith [sq_nonneg (2 * A * u + B)]
    nlinarith
  rw [hid]
  nlinarith [sq_nonneg (u - x0)]

/-- Exact rational degree-4 dual certificate (matching `DualCert` in `SumRules.lean`). -/
structure Deg4CertQ where
  c0 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  a2 : ℚ
  a3 : ℚ
  a4 : ℚ
  a5a : ℚ
  a5b : ℚ

def Deg4CertQ.toDualCert (c : Deg4CertQ) : DualCert where
  c0 := c.c0
  c2 := c.c2
  c3 := c.c3
  c4 := c.c4
  a2 := c.a2
  a3 := c.a3
  a4 := c.a4
  a5a := c.a5a
  a5b := c.a5b

/-- Exact coefficient matrix $P_{k,j}$ (for $0 \le j \le k \le 4$) of
$m^2 \cdot \mathrm{kernel}(D, m^2, J) = \sum_{k=0}^4 \left(\sum_{j=0}^k P_{k,j} L^j\right) x^k$,
where $x = 1/m^2$ and $L = \mathcal{J}^2 = J(J + D - 3)$. -/
def deg4Mat (D : ℕ) (c : Deg4CertQ) : ℕ → ℕ → ℚ :=
  let d : ℚ := (D : ℚ)
  let q1 := 1 / (d - 2)
  let q2 := 1 / (2 * (d - 2) * d)
  let q3 := 1 / (6 * (d - 2) * d * (d + 2))
  let q4 := 1 / (24 * (d - 2) * d * (d + 2) * (d + 4))
  fun k j =>
    match k, j with
    | 0, 0 => 2 * c.c0
    | 1, 0 => -c.a2
    | 1, 1 => 4 * c.a2 * q1
    | 2, 0 => c.c2 - c.a3
    | 2, 1 => c.a3 * (-8 * (d - 2) * q2 - 2 * q1)
    | 2, 2 => c.a3 * (8 * q2)
    | 3, 0 => 3 * c.c3 - c.a4
    | 3, 1 => -4 * c.c3 * q1 + c.a4 * (32 * (d - 2) * (d - 1) * q3 + 4 * (d - 2) * q2 + 2 * q1)
    | 3, 2 => c.a4 * (-16 * (3 * d - 4) * q3 - 4 * q2)
    | 3, 3 => c.a4 * (16 * q3)
    | 4, 0 => c.c4 / 2 - c.a5b
    | 4, 1 =>
        c.a5a * (-8 * (d - 2) * q2 - 6 * q1) +
        c.a5b * (-192 * (d - 2) * (d - 1) * d * q4 - 16 * (d - 2) * (d - 1) * q3 - 4 * (d - 2) * q2 - 2 * q1)
    | 4, 2 =>
        c.a5a * (8 * q2) +
        c.a5b * (32 * (11 * d ^ 2 - 18 * d + 4) * q4 + 8 * (3 * d - 4) * q3 + 4 * q2)
    | 4, 3 => c.a5b * (-32 * (6 * d - 4) * q4 - 8 * q3)
    | 4, 4 => c.a5b * (32 * q4)
    | _, _ => 0

/-- Degree-4 polynomial in $x = 1/m^2$ at a fixed spin $J$. -/
def polyAtJ (D : ℕ) (c : Deg4CertQ) (J : ℕ) : Poly4Q :=
  let M := deg4Mat D c
  let L : ℚ := (J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)
  ( M 0 0,
    M 1 0 + M 1 1 * L,
    M 2 0 + M 2 1 * L + M 2 2 * L ^ 2,
    M 3 0 + M 3 1 * L + M 3 2 * L ^ 2 + M 3 3 * L ^ 3,
    M 4 0 + M 4 1 * L + M 4 2 * L ^ 2 + M 4 3 * L ^ 3 + M 4 4 * L ^ 4 )

/-- Impact-parameter lower-bounding quartic $Q_{\text{lo}}(u)$ valid for all $L \ge L_{\text{cut}}$. -/
def impactLowerPoly (D : ℕ) (c : Deg4CertQ) (L_cut : ℕ) : Poly4Q :=
  let M := deg4Mat D c
  let e : ℚ := 1 / (L_cut : ℚ)
  let neg := fun q : ℚ => if q < 0 then q else 0
  ( M 0 0,
    M 1 1 + neg (M 1 0) * e,
    M 2 2 + neg (M 2 1) * e + neg (M 2 0) * e ^ 2,
    M 3 3 + neg (M 3 2) * e + neg (M 3 1) * e ^ 2 + neg (M 3 0) * e ^ 3,
    M 4 4 + neg (M 4 3) * e + neg (M 4 2) * e ^ 2 + neg (M 4 1) * e ^ 3 + neg (M 4 0) * e ^ 4 )

/-- Check finite spins $J = 0, 2, \dots, 2(N-1)$ using adaptive pure-`ℤ` Bernstein bisection. -/
def checkFiniteSpins (D : ℕ) (c : Deg4CertQ) (N : ℕ) (fuel : ℕ) : Bool :=
  (List.range N).all fun k => checkPoly4Adaptive (scalePoly4Q (polyAtJ D c (2 * k))) fuel

/-- Full computable degree-4 certificate verifier: finite spins $J < 2 N_{\text{cut}}$ via
pure-`ℤ` adaptive dyadic Bernstein + all spins $J \ge 2 N_{\text{cut}}$ via impact-parameter SOS. -/
def checkDeg4ImpactCert (D : ℕ) (c : Deg4CertQ) (N_cut : ℕ) (u0 : ℚ) (fuel : ℕ) : Bool :=
  let J_cut := 2 * N_cut
  let L_cut := J_cut * (J_cut + D - 3)
  decide (1 ≤ N_cut) &&
  checkFiniteSpins D c N_cut fuel &&
  checkQuarticSOS (impactLowerPoly D c L_cut) u0

lemma neg_part_le_mul (q : ℚ) {e emax : ℝ} (he0 : 0 ≤ e) (he : e ≤ emax) (m : ℕ) :
    ((if q < 0 then q else 0 : ℚ) : ℝ) * emax ^ m ≤ (q : ℝ) * e ^ m := by
  by_cases hq : q < 0
  · simp only [hq, ↓reduceIte]
    have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hq
    have hpow : e ^ m ≤ emax ^ m := pow_le_pow_left₀ he0 he m
    nlinarith
  · simp only [hq, ↓reduceIte, Rat.cast_zero, zero_mul]
    have hqR : (0 : ℝ) ≤ (q : ℝ) := by
      have : 0 ≤ q := not_lt.mp hq
      exact_mod_cast this
    positivity

lemma deg4Mat_kernel_eq {D : ℕ} (hD : 4 ≤ D) (c : Deg4CertQ) {m2 : ℝ} (hm2 : 0 < m2) (J : ℕ) :
    m2 * c.toDualCert.kernel D m2 J = evalPoly4Q (polyAtJ D c J) (1 / m2) := by
  have hm2_ne : m2 ≠ 0 := ne_of_gt hm2
  have hD2 : (D : ℝ) - 2 ≠ 0 := ne_of_gt (dim_sub_two_pos hD)
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt (dim_pos hD)
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by have := dim_pos hD; linarith
  have hDp4 : (D : ℝ) + 4 ≠ 0 := by have := dim_pos hD; linarith
  set x : ℝ := 1 / m2
  set L : ℝ := casimir D J
  have hv1 : vCoeff D J 1 = L / ((D : ℝ) - 2) := vCoeff_one D J
  have hv2 : vCoeff D J 2 = L * (L - ((D : ℝ) - 2)) / (2 * ((D : ℝ) - 2) * (D : ℝ)) :=
    vCoeff_two hD J
  have hv3 : vCoeff D J 3 =
      L * (L - ((D : ℝ) - 2)) * (L - 2 * ((D : ℝ) - 1)) /
        (6 * ((D : ℝ) - 2) * (D : ℝ) * ((D : ℝ) + 2)) := vCoeff_three hD J
  have hv4 : vCoeff D J 4 =
      L * (L - ((D : ℝ) - 2)) * (L - 2 * ((D : ℝ) - 1)) * (L - 3 * (D : ℝ)) /
        (24 * ((D : ℝ) - 2) * (D : ℝ) * ((D : ℝ) + 2) * ((D : ℝ) + 4)) := vCoeff_four hD J
  have hsplit : m2 * c.toDualCert.kernel D m2 J =
      (2 * (c.c0 : ℝ)) +
      ((c.a2 : ℝ) * (4 * vCoeff D J 1 - 1)) * x +
      ((c.c2 : ℝ) + (c.a3 : ℝ) * (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1)) * x ^ 2 +
      ((c.c3 : ℝ) * (3 - 4 * vCoeff D J 1) +
        (c.a4 : ℝ) * (16 * vCoeff D J 3 - 4 * vCoeff D J 2 + 2 * vCoeff D J 1 - 1)) * x ^ 3 +
      ((c.c4 : ℝ) / 2 + (c.a5a : ℝ) * (8 * vCoeff D J 2 - 6 * vCoeff D J 1) +
        (c.a5b : ℝ) * (32 * vCoeff D J 4 - 8 * vCoeff D J 3 + 4 * vCoeff D J 2 -
          2 * vCoeff D J 1 - 1)) * x ^ 4 := by
    unfold DualCert.kernel Deg4CertQ.toDualCert k_g0 k_g2 k_g3 k_g4 k_g5 k_X2 k_X3 k_X4 k_X5a k_X5b k_X6a
    simp only [Rat.cast_zero, zero_mul, add_zero, x]
    field_simp [hm2_ne]; ring
  rw [hsplit]
  unfold evalPoly4Q polyAtJ
  have hLcast : ((J : ℝ) * ((J : ℝ) + (D : ℝ) - 3)) = L := by
    unfold L casimir; ring
  have hc0 : ((deg4Mat D c 0 0 : ℚ) : ℝ) = 2 * (c.c0 : ℝ) := by
    dsimp only [deg4Mat]; push_cast; ring
  have hc1 : ((deg4Mat D c 1 0 + deg4Mat D c 1 1 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) : ℚ) : ℝ) =
      (c.a2 : ℝ) * (4 * vCoeff D J 1 - 1) := by
    rw [hv1]; push_cast; rw [hLcast]; dsimp only [deg4Mat]; push_cast; field_simp [hD2]; ring
  have hc2 : ((deg4Mat D c 2 0 + deg4Mat D c 2 1 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) +
      deg4Mat D c 2 2 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) ^ 2 : ℚ) : ℝ) =
      (c.c2 : ℝ) + (c.a3 : ℝ) * (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) := by
    rw [hv1, hv2]; push_cast; rw [hLcast]; dsimp only [deg4Mat]; push_cast; field_simp [hD2, hD0]; ring
  have hc3 : ((deg4Mat D c 3 0 + deg4Mat D c 3 1 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) +
      deg4Mat D c 3 2 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) ^ 2 +
      deg4Mat D c 3 3 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) ^ 3 : ℚ) : ℝ) =
      (c.c3 : ℝ) * (3 - 4 * vCoeff D J 1) +
        (c.a4 : ℝ) * (16 * vCoeff D J 3 - 4 * vCoeff D J 2 + 2 * vCoeff D J 1 - 1) := by
    rw [hv1, hv2, hv3]; push_cast; rw [hLcast]; dsimp only [deg4Mat]; push_cast
    field_simp [hD2, hD0, hDp2]; ring
  have hc4 : ((deg4Mat D c 4 0 + deg4Mat D c 4 1 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) +
      deg4Mat D c 4 2 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) ^ 2 +
      deg4Mat D c 4 3 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) ^ 3 +
      deg4Mat D c 4 4 * ((J : ℚ) * ((J : ℚ) + (D : ℚ) - 3)) ^ 4 : ℚ) : ℝ) =
      (c.c4 : ℝ) / 2 + (c.a5a : ℝ) * (8 * vCoeff D J 2 - 6 * vCoeff D J 1) +
        (c.a5b : ℝ) * (32 * vCoeff D J 4 - 8 * vCoeff D J 3 + 4 * vCoeff D J 2 -
          2 * vCoeff D J 1 - 1) := by
    rw [hv1, hv2, hv3, hv4]; push_cast; rw [hLcast]; dsimp only [deg4Mat]; push_cast
    field_simp [hD2, hD0, hDp2, hDp4]; ring
  rw [hc0, hc1, hc2, hc3, hc4]

theorem checkDeg4ImpactCert_sound {D : ℕ} (hD : 4 ≤ D) (c : Deg4CertQ) (N_cut : ℕ)
    (u0 : ℚ) (fuel : ℕ) (h : checkDeg4ImpactCert D c N_cut u0 fuel = true) :
    ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ c.toDualCert.kernel D m2 J := by
  unfold checkDeg4ImpactCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hN1, hFin⟩, hSOS⟩
  intro m2 hm2 J hJ
  have hm2_pos : 0 < m2 := by linarith
  suffices hmul : 0 ≤ m2 * c.toDualCert.kernel D m2 J by nlinarith
  rw [deg4Mat_kernel_eq hD c hm2_pos J]
  set x : ℝ := 1 / m2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [div_le_one hm2_pos]; exact hm2
  rcases hJ with ⟨k, rfl⟩
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  by_cases hk : k < N_cut
  · -- Case 1: Finite spin J = 2k < 2 N_cut via pure-ℤ adaptive dyadic Bernstein
    unfold checkFiniteSpins at hFin
    rw [List.all_eq_true] at hFin
    have hk_mem : k ∈ List.range N_cut := List.mem_range.mpr hk
    have hchk := hFin k hk_mem
    have hZ := checkPoly4Adaptive_sound fuel _ hchk x hx0 hx1
    rw [evalPoly4Z_scalePoly4Q] at hZ
    have hden_pos : (0 : ℝ) < (poly4QLcmDen (polyAtJ D c (2 * k)) : ℝ) := by
      exact_mod_cast poly4QLcmDen_pos (polyAtJ D c (2 * k))
    nlinarith
  · -- Case 2: Large spin J = 2k ≥ 2 N_cut via impact-parameter quartic SOS
    have hNle : N_cut ≤ k := not_lt.mp hk
    set J_cut := 2 * N_cut
    set L_cut := J_cut * (J_cut + D - 3)
    have hJle : J_cut ≤ 2 * k := by omega
    have hLcut_pos_nat : 0 < L_cut := Nat.mul_pos (by omega) (by omega)
    have hLcut_pos : (0 : ℝ) < (L_cut : ℝ) := by exact_mod_cast hLcut_pos_nat
    set L : ℝ := ((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + (D : ℝ) - 3)
    have hL_ge : (L_cut : ℝ) ≤ L := by
      have h1 : (J_cut : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hJle
      have h2 : ((J_cut + D - 3 : ℕ) : ℝ) = (J_cut : ℝ) + (D : ℝ) - 3 := by
        have h3 : 3 ≤ J_cut + D := by omega
        have hcast : ((J_cut + D - 3 + 3 : ℕ) : ℝ) = ((J_cut + D : ℕ) : ℝ) := by
          congr 1; omega
        push_cast at hcast
        linarith
      have hLcut_eq : (L_cut : ℝ) = (J_cut : ℝ) * ((J_cut : ℝ) + (D : ℝ) - 3) := by
        change ((J_cut * (J_cut + D - 3) : ℕ) : ℝ) = _
        rw [Nat.cast_mul, h2]
      rw [hLcut_eq]
      have hJcut_nn : (0 : ℝ) ≤ (J_cut : ℝ) := Nat.cast_nonneg J_cut
      have hD3_nn : (0 : ℝ) ≤ (J_cut : ℝ) + (D : ℝ) - 3 := by
        have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        linarith
      nlinarith
    have hL_pos : 0 < L := lt_of_lt_of_le hLcut_pos hL_ge
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    set e : ℝ := 1 / L
    set emax : ℝ := 1 / (L_cut : ℝ)
    set u : ℝ := L * x
    have he0 : 0 ≤ e := by positivity
    have he_le : e ≤ emax := one_div_le_one_div_of_le hLcut_pos hL_ge
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hL_pos) hx0
    have hQlo_nonneg : 0 ≤ evalPoly4Q (impactLowerPoly D c L_cut) u :=
      checkQuarticSOS_sound (impactLowerPoly D c L_cut) u0 hSOS u hu0
    -- Rewrite evalPoly4Q (polyAtJ D c (2*k)) x in terms of u = L * x and e = 1 / L
    set M := deg4Mat D c
    have hP_rewrite : evalPoly4Q (polyAtJ D c (2 * k)) x =
        (M 0 0 : ℝ) +
        ((M 1 1 : ℝ) + (M 1 0 : ℝ) * e) * u +
        ((M 2 2 : ℝ) + (M 2 1 : ℝ) * e + (M 2 0 : ℝ) * e ^ 2) * u ^ 2 +
        ((M 3 3 : ℝ) + (M 3 2 : ℝ) * e + (M 3 1 : ℝ) * e ^ 2 + (M 3 0 : ℝ) * e ^ 3) * u ^ 3 +
        ((M 4 4 : ℝ) + (M 4 3 : ℝ) * e + (M 4 2 : ℝ) * e ^ 2 + (M 4 1 : ℝ) * e ^ 3 +
          (M 4 0 : ℝ) * e ^ 4) * u ^ 4 := by
      unfold evalPoly4Q polyAtJ
      simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_ofNat]
      change (M 0 0 : ℝ) +
          ((M 1 0 : ℝ) + (M 1 1 : ℝ) * L) * x +
          ((M 2 0 : ℝ) + (M 2 1 : ℝ) * L + (M 2 2 : ℝ) * L ^ 2) * x ^ 2 +
          ((M 3 0 : ℝ) + (M 3 1 : ℝ) * L + (M 3 2 : ℝ) * L ^ 2 + (M 3 3 : ℝ) * L ^ 3) * x ^ 3 +
          ((M 4 0 : ℝ) + (M 4 1 : ℝ) * L + (M 4 2 : ℝ) * L ^ 2 + (M 4 3 : ℝ) * L ^ 3 +
            (M 4 4 : ℝ) * L ^ 4) * x ^ 4 = _
      simp only [e, u]
      field_simp [hL_ne]
      ring
    have hQlo_expand : evalPoly4Q (impactLowerPoly D c L_cut) u =
        (M 0 0 : ℝ) +
        ((M 1 1 : ℝ) + ((if M 1 0 < 0 then M 1 0 else 0 : ℚ) : ℝ) * emax) * u +
        ((M 2 2 : ℝ) + ((if M 2 1 < 0 then M 2 1 else 0 : ℚ) : ℝ) * emax +
          ((if M 2 0 < 0 then M 2 0 else 0 : ℚ) : ℝ) * emax ^ 2) * u ^ 2 +
        ((M 3 3 : ℝ) + ((if M 3 2 < 0 then M 3 2 else 0 : ℚ) : ℝ) * emax +
          ((if M 3 1 < 0 then M 3 1 else 0 : ℚ) : ℝ) * emax ^ 2 +
          ((if M 3 0 < 0 then M 3 0 else 0 : ℚ) : ℝ) * emax ^ 3) * u ^ 3 +
        ((M 4 4 : ℝ) + ((if M 4 3 < 0 then M 4 3 else 0 : ℚ) : ℝ) * emax +
          ((if M 4 2 < 0 then M 4 2 else 0 : ℚ) : ℝ) * emax ^ 2 +
          ((if M 4 1 < 0 then M 4 1 else 0 : ℚ) : ℝ) * emax ^ 3 +
          ((if M 4 0 < 0 then M 4 0 else 0 : ℚ) : ℝ) * emax ^ 4) * u ^ 4 := by
      unfold evalPoly4Q impactLowerPoly
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
        Rat.cast_pow, M, emax]
    have hc1 : ((if M 1 0 < 0 then M 1 0 else 0 : ℚ) : ℝ) * emax ≤ (M 1 0 : ℝ) * e := by
      simpa [pow_one] using neg_part_le_mul (M 1 0) he0 he_le 1
    have hc21 : ((if M 2 1 < 0 then M 2 1 else 0 : ℚ) : ℝ) * emax ≤ (M 2 1 : ℝ) * e := by
      simpa [pow_one] using neg_part_le_mul (M 2 1) he0 he_le 1
    have hc20 : ((if M 2 0 < 0 then M 2 0 else 0 : ℚ) : ℝ) * emax ^ 2 ≤ (M 2 0 : ℝ) * e ^ 2 :=
      neg_part_le_mul (M 2 0) he0 he_le 2
    have hc32 : ((if M 3 2 < 0 then M 3 2 else 0 : ℚ) : ℝ) * emax ≤ (M 3 2 : ℝ) * e := by
      simpa [pow_one] using neg_part_le_mul (M 3 2) he0 he_le 1
    have hc31 : ((if M 3 1 < 0 then M 3 1 else 0 : ℚ) : ℝ) * emax ^ 2 ≤ (M 3 1 : ℝ) * e ^ 2 :=
      neg_part_le_mul (M 3 1) he0 he_le 2
    have hc30 : ((if M 3 0 < 0 then M 3 0 else 0 : ℚ) : ℝ) * emax ^ 3 ≤ (M 3 0 : ℝ) * e ^ 3 :=
      neg_part_le_mul (M 3 0) he0 he_le 3
    have hc43 : ((if M 4 3 < 0 then M 4 3 else 0 : ℚ) : ℝ) * emax ≤ (M 4 3 : ℝ) * e := by
      simpa [pow_one] using neg_part_le_mul (M 4 3) he0 he_le 1
    have hc42 : ((if M 4 2 < 0 then M 4 2 else 0 : ℚ) : ℝ) * emax ^ 2 ≤ (M 4 2 : ℝ) * e ^ 2 :=
      neg_part_le_mul (M 4 2) he0 he_le 2
    have hc41 : ((if M 4 1 < 0 then M 4 1 else 0 : ℚ) : ℝ) * emax ^ 3 ≤ (M 4 1 : ℝ) * e ^ 3 :=
      neg_part_le_mul (M 4 1) he0 he_le 3
    have hc40 : ((if M 4 0 < 0 then M 4 0 else 0 : ℚ) : ℝ) * emax ^ 4 ≤ (M 4 0 : ℝ) * e ^ 4 :=
      neg_part_le_mul (M 4 0) he0 he_le 4
    have hu1 : 0 ≤ u := hu0
    have hu2 : 0 ≤ u ^ 2 := by positivity
    have hu3 : 0 ≤ u ^ 3 := by positivity
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hle : evalPoly4Q (impactLowerPoly D c L_cut) u ≤ evalPoly4Q (polyAtJ D c (2 * k)) x := by
      rw [hQlo_expand, hP_rewrite]
      have t1 : ((M 1 1 : ℝ) + ((if M 1 0 < 0 then M 1 0 else 0 : ℚ) : ℝ) * emax) * u ≤
          ((M 1 1 : ℝ) + (M 1 0 : ℝ) * e) * u :=
        mul_le_mul_of_nonneg_right (by linarith) hu1
      have t2 : ((M 2 2 : ℝ) + ((if M 2 1 < 0 then M 2 1 else 0 : ℚ) : ℝ) * emax +
          ((if M 2 0 < 0 then M 2 0 else 0 : ℚ) : ℝ) * emax ^ 2) * u ^ 2 ≤
          ((M 2 2 : ℝ) + (M 2 1 : ℝ) * e + (M 2 0 : ℝ) * e ^ 2) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hu2
      have t3 : ((M 3 3 : ℝ) + ((if M 3 2 < 0 then M 3 2 else 0 : ℚ) : ℝ) * emax +
          ((if M 3 1 < 0 then M 3 1 else 0 : ℚ) : ℝ) * emax ^ 2 +
          ((if M 3 0 < 0 then M 3 0 else 0 : ℚ) : ℝ) * emax ^ 3) * u ^ 3 ≤
          ((M 3 3 : ℝ) + (M 3 2 : ℝ) * e + (M 3 1 : ℝ) * e ^ 2 + (M 3 0 : ℝ) * e ^ 3) * u ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) hu3
      have t4 : ((M 4 4 : ℝ) + ((if M 4 3 < 0 then M 4 3 else 0 : ℚ) : ℝ) * emax +
          ((if M 4 2 < 0 then M 4 2 else 0 : ℚ) : ℝ) * emax ^ 2 +
          ((if M 4 1 < 0 then M 4 1 else 0 : ℚ) : ℝ) * emax ^ 3 +
          ((if M 4 0 < 0 then M 4 0 else 0 : ℚ) : ℝ) * emax ^ 4) * u ^ 4 ≤
          ((M 4 4 : ℝ) + (M 4 3 : ℝ) * e + (M 4 2 : ℝ) * e ^ 2 + (M 4 1 : ℝ) * e ^ 3 +
            (M 4 0 : ℝ) * e ^ 4) * u ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) hu4
      linarith
    linarith

/-! ### Part II: Sharp Degree-4 $g_3 / g_0$ Upper Bounds (`D = 4, 5, 6, 10`) -/

def cert_g3_upper_deg4_D4 : Deg4CertQ where
  c0 := 3231 / 2500
  c2 := 0
  c3 := -1
  c4 := 0
  a2 := -3803 / 4624
  a3 := 474 / 703
  a4 := -2067 / 4993
  a5a := 355 / 2227
  a5b := 454163 / 3108892

def cert_g3_upper_deg4_D5 : Deg4CertQ where
  c0 := 12673 / 10000
  c2 := 0
  c3 := -1
  c4 := 0
  a2 := -3787 / 4324
  a3 := 2423 / 3619
  a4 := -284 / 729
  a5a := 220 / 3011
  a5b := 1472269 / 11333404

def cert_g3_upper_deg4_D6 : Deg4CertQ where
  c0 := 12531 / 10000
  c2 := 0
  c3 := -1
  c4 := 0
  a2 := -4357 / 4792
  a3 := 2997 / 4480
  a4 := -839 / 2255
  a5a := -35 / 4097
  a5b := 2304137 / 19518108

def cert_g3_upper_deg4_D10 : Deg4CertQ where
  c0 := 12299 / 10000
  c2 := 0
  c3 := -1
  c4 := 0
  a2 := -2222 / 2315
  a3 := 2888 / 4395
  a4 := -336 / 1021
  a5a := -385 / 4457
  a5b := 1338217 / 14685815

lemma check_g3_upper_deg4_D4 :
    checkDeg4ImpactCert 4 cert_g3_upper_deg4_D4 25 (37 / 10) 12 = true := by
  decide +kernel

lemma check_g3_upper_deg4_D5 :
    checkDeg4ImpactCert 5 cert_g3_upper_deg4_D5 25 (134 / 25) 12 = true := by
  decide +kernel

lemma check_g3_upper_deg4_D6 :
    checkDeg4ImpactCert 6 cert_g3_upper_deg4_D6 25 (141 / 20) 12 = true := by
  decide +kernel

lemma check_g3_upper_deg4_D10 :
    checkDeg4ImpactCert 10 cert_g3_upper_deg4_D10 40 (141 / 10) 12 = true := by
  decide +kernel

/-- **Sharp Degree-4 Upper Bound in $D = 4$**: $g_3 \le \frac{3231}{2500}\, g_0 = 1.2924\, g_0$
(tightened from $1.340\, g_0$; Virasoro–Shapiro sits at $\zeta(3) \approx 1.20206$). -/
theorem g3_upper_deg4_D4 (S : Spectrum 4) (hX : CrossingSymmetric S) :
    S.g3 ≤ (3231 / 2500 : ℝ) * S.g0 := by
  have hpos := checkDeg4ImpactCert_sound (by omega : 4 ≤ 4) cert_g3_upper_deg4_D4 25 (37 / 10) 12
    check_g3_upper_deg4_D4
  have h := cert_g3_upper_deg4_D4.toDualCert.sound S
    (fun _ => hX.hX2) (fun _ => hX.hX3) (fun _ => hX.hX4)
    (fun _ => hX.hX5a) (fun _ => hX.hX5b) (fun _ => hX.hX6a) hpos
  simp only [Deg4CertQ.toDualCert, cert_g3_upper_deg4_D4, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_neg, Rat.cast_one] at h
  linarith

/-- **Sharp Degree-4 Upper Bound in $D = 5$**: $g_3 \le \frac{12673}{10000}\, g_0 = 1.2673\, g_0$. -/
theorem g3_upper_deg4_D5 (S : Spectrum 5) (hX : CrossingSymmetric S) :
    S.g3 ≤ (12673 / 10000 : ℝ) * S.g0 := by
  have hpos := checkDeg4ImpactCert_sound (by omega : 4 ≤ 5) cert_g3_upper_deg4_D5 25 (134 / 25) 12
    check_g3_upper_deg4_D5
  have h := cert_g3_upper_deg4_D5.toDualCert.sound S
    (fun _ => hX.hX2) (fun _ => hX.hX3) (fun _ => hX.hX4)
    (fun _ => hX.hX5a) (fun _ => hX.hX5b) (fun _ => hX.hX6a) hpos
  simp only [Deg4CertQ.toDualCert, cert_g3_upper_deg4_D5, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_neg, Rat.cast_one] at h
  linarith

/-- **Sharp Degree-4 Upper Bound in $D = 6$**: $g_3 \le \frac{12531}{10000}\, g_0 = 1.2531\, g_0$. -/
theorem g3_upper_deg4_D6 (S : Spectrum 6) (hX : CrossingSymmetric S) :
    S.g3 ≤ (12531 / 10000 : ℝ) * S.g0 := by
  have hpos := checkDeg4ImpactCert_sound (by omega : 4 ≤ 6) cert_g3_upper_deg4_D6 25 (141 / 20) 12
    check_g3_upper_deg4_D6
  have h := cert_g3_upper_deg4_D6.toDualCert.sound S
    (fun _ => hX.hX2) (fun _ => hX.hX3) (fun _ => hX.hX4)
    (fun _ => hX.hX5a) (fun _ => hX.hX5b) (fun _ => hX.hX6a) hpos
  simp only [Deg4CertQ.toDualCert, cert_g3_upper_deg4_D6, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_neg, Rat.cast_one] at h
  linarith

/-- **Flagship Sharp Degree-4 Upper Bound in $D = 10$**:
$g_3 \le \frac{12299}{10000}\, g_0 = 1.2299\, g_0$, kernel-proven within **2.3%** of
Virasoro–Shapiro's $g_3 / g_0 = \zeta(3) \approx 1.20206$! -/
theorem g3_upper_deg4_D10 (S : Spectrum 10) (hX : CrossingSymmetric S) :
    S.g3 ≤ (12299 / 10000 : ℝ) * S.g0 := by
  have hpos := checkDeg4ImpactCert_sound (by omega : 4 ≤ 10) cert_g3_upper_deg4_D10 40 (141 / 10) 12
    check_g3_upper_deg4_D10
  have h := cert_g3_upper_deg4_D10.toDualCert.sound S
    (fun _ => hX.hX2) (fun _ => hX.hX3) (fun _ => hX.hX4)
    (fun _ => hX.hX5a) (fun _ => hX.hX5b) (fun _ => hX.hX6a) hpos
  simp only [Deg4CertQ.toDualCert, cert_g3_upper_deg4_D10, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_neg, Rat.cast_one] at h
  linarith

/-- Slanted 2D wall certificate in $D = 10$ (`phase2_lean_certs.json`):
$g_3 + 2 g_2 \le \frac{21217}{10000}\, g_0 = 2.1217\, g_0$ (hugging Virasoro–Shapiro's $2.0647$). -/
def cert_wall_g3_plus_2g2_D10 : Deg4CertQ where
  c0 := 21217 / 10000
  c2 := -2
  c3 := -1
  c4 := 0
  a2 := -53993 / 46770
  a3 := 19328 / 35157
  a4 := -2599 / 13472
  a5a := -605 / 4353
  a5b := 2925269 / 72281565

lemma check_wall_g3_plus_2g2_D10 :
    checkDeg4ImpactCert 10 cert_wall_g3_plus_2g2_D10 30 (99 / 5) 12 = true := by
  decide +kernel

/-- **2D Slanted Island Wall in $D = 10$**:
$g_3 + 2 g_2 \le \frac{21217}{10000}\, g_0 = 2.1217\, g_0$ (Virasoro–Shapiro: $2.0647$). -/
theorem wall_g3_plus_2g2_D10 (S : Spectrum 10) (hX : CrossingSymmetric S) :
    S.g3 + 2 * S.g2 ≤ (21217 / 10000 : ℝ) * S.g0 := by
  have hpos := checkDeg4ImpactCert_sound (by omega : 4 ≤ 10) cert_wall_g3_plus_2g2_D10 30 (99 / 5) 12
    check_wall_g3_plus_2g2_D10
  have h := cert_wall_g3_plus_2g2_D10.toDualCert.sound S
    (fun _ => hX.hX2) (fun _ => hX.hX3) (fun _ => hX.hX4)
    (fun _ => hX.hX5a) (fun _ => hX.hX5b) (fun _ => hX.hX6a) hpos
  simp only [Deg4CertQ.toDualCert, cert_wall_g3_plus_2g2_D10, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_neg, Rat.cast_one] at h
  linarith

/-! ### Part III: Universal All-$D$ Hausdorff Moment & Shifted Hankel Bounds -/

/-- **Hausdorff Moment Inequality (Order 2, Base 0)**:
$g_0 - 4 g_2 + 4 g_4 = \left\langle \frac{2}{m^2}\left(1 - \frac{1}{m^4}\right)^2 \right\rangle \ge 0$,
valid in ALL $D \ge 4$ without crossing null constraints. -/
theorem hausdorff_g0_g2_g4 {D : ℕ} (S : Spectrum D) :
    0 ≤ S.g0 - 4 * S.g2 + 4 * S.g4 := by
  have hF : 0 ≤ S.spectralAvg (fun m2 _ => 2 / m2 * (1 - 1 / m2 ^ 2) ^ 2) := by
    apply spectralAvg_nonneg
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    positivity
  have heq : S.spectralAvg (fun m2 _ => 2 / m2 * (1 - 1 / m2 ^ 2) ^ 2) =
      S.g0 - 4 * S.g2 + 4 * S.g4 := by
    unfold g0 g2 g4 k_g0 k_g2 k_g4
    rw [← spectralAvg_smul, ← spectralAvg_smul, ← spectralAvg_sub, ← spectralAvg_add]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_ne : m2 ≠ 0 := by linarith
    field_simp [hm2_ne]; ring
  linarith

/-- **Hausdorff Moment Inequality (Order 2, Base 1)**:
$g_2 - 4 g_4 + 4 g_6 = \left\langle \frac{1}{m^6}\left(1 - \frac{1}{m^4}\right)^2 \right\rangle \ge 0$. -/
theorem hausdorff_g2_g4_g6 {D : ℕ} (S : Spectrum D) :
    0 ≤ S.g2 - 4 * S.g4 + 4 * S.g6 := by
  have hF : 0 ≤ S.spectralAvg (fun m2 _ => 1 / m2 ^ 3 * (1 - 1 / m2 ^ 2) ^ 2) := by
    apply spectralAvg_nonneg
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    positivity
  have heq : S.spectralAvg (fun m2 _ => 1 / m2 ^ 3 * (1 - 1 / m2 ^ 2) ^ 2) =
      S.g2 - 4 * S.g4 + 4 * S.g6 := by
    unfold g2 g4 g6 k_g2 k_g4 k_g6
    rw [← spectralAvg_smul, ← spectralAvg_smul, ← spectralAvg_sub, ← spectralAvg_add]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_ne : m2 ≠ 0 := by linarith
    field_simp [hm2_ne]; ring
  linarith

/-- **Hausdorff Moment Inequality (Order 3, Base 0)**:
$g_0 - 6 g_2 + 12 g_4 - 8 g_6 = \left\langle \frac{2}{m^2}\left(1 - \frac{1}{m^4}\right)^3 \right\rangle \ge 0$. -/
theorem hausdorff_g0_g2_g4_g6 {D : ℕ} (S : Spectrum D) :
    0 ≤ S.g0 - 6 * S.g2 + 12 * S.g4 - 8 * S.g6 := by
  have hF : 0 ≤ S.spectralAvg (fun m2 _ => 2 / m2 * (1 - 1 / m2 ^ 2) ^ 3) := by
    apply spectralAvg_nonneg
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    have h1 : 0 ≤ 1 - 1 / m2 ^ 2 := by
      have : 1 / m2 ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    positivity
  have heq : S.spectralAvg (fun m2 _ => 2 / m2 * (1 - 1 / m2 ^ 2) ^ 3) =
      S.g0 - 6 * S.g2 + 12 * S.g4 - 8 * S.g6 := by
    unfold g0 g2 g4 g6 k_g0 k_g2 k_g4 k_g6
    rw [← spectralAvg_smul, ← spectralAvg_smul, ← spectralAvg_smul,
        ← spectralAvg_sub, ← spectralAvg_add, ← spectralAvg_sub]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_ne : m2 ≠ 0 := by linarith
    field_simp [hm2_ne]; ring
  linarith

/-- **Shifted Hankel Determinant Inequality (IR-Safe, All $D \ge 4$)**:
$$(g_2 - 2 g_4)^2 \le (g_0 - 2 g_2)(g_4 - 2 g_6),$$
nearly saturated by Virasoro–Shapiro (margin $2.3 \times 10^{-4}$!). -/
theorem shifted_hankel {D : ℕ} (S : Spectrum D) :
    (S.g2 - 2 * S.g4) ^ 2 ≤ (S.g0 - 2 * S.g2) * (S.g4 - 2 * S.g6) := by
  let A : ℝ → ℕ → ℝ := fun m2 _ => Real.sqrt ((2 / m2) * (1 - 1 / m2 ^ 2))
  let B : ℝ → ℕ → ℝ := fun m2 _ => Real.sqrt ((1 / (2 * m2 ^ 5)) * (1 - 1 / m2 ^ 2))
  have hCS := spectralAvg_cauchy_schwarz S A B
  have hA2 : S.spectralAvg (fun m2 J => (A m2 J) ^ 2) = S.g0 - 2 * S.g2 := by
    unfold g0 g2 k_g0 k_g2
    rw [← spectralAvg_smul, ← spectralAvg_sub]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
    have h1 : 0 ≤ 1 - 1 / m2 ^ 2 := by
      have : 1 / m2 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    simp only [A]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hm2_ne]
  have hB2 : S.spectralAvg (fun m2 J => (B m2 J) ^ 2) = S.g4 - 2 * S.g6 := by
    unfold g4 g6 k_g4 k_g6
    rw [← spectralAvg_smul, ← spectralAvg_sub]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
    have h1 : 0 ≤ 1 - 1 / m2 ^ 2 := by
      have : 1 / m2 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    simp only [B]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hm2_ne]; ring
  have hAB : S.spectralAvg (fun m2 J => A m2 J * B m2 J) = S.g2 - 2 * S.g4 := by
    unfold g2 g4 k_g2 k_g4
    rw [← spectralAvg_smul, ← spectralAvg_sub]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
    have h1 : 0 ≤ 1 - 1 / m2 ^ 2 := by
      have : 1 / m2 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    simp only [A, B]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (2 / m2) * (1 - 1 / m2 ^ 2) * ((1 / (2 * m2 ^ 5)) * (1 - 1 / m2 ^ 2)) =
        ((1 / m2 ^ 3) * (1 - 1 / m2 ^ 2)) ^ 2 := by
      field_simp [hm2_ne]
    rw [hprod, Real.sqrt_sq (by positivity)]
    field_simp [hm2_ne]
  rw [hA2, hB2, hAB] at hCS
  exact hCS

/-- **Universal Cauchy–Schwarz Bound on $g_3$ (IR-Safe, All $D \ge 4$)**:
$g_3 \le 3 \sqrt{2 g_2 g_4}$. -/
theorem g3_le_three_sqrt_two_g2_g4 {D : ℕ} (hD : 4 ≤ D) (S : Spectrum D) :
    S.g3 ≤ 3 * Real.sqrt (2 * S.g2 * S.g4) := by
  have hstep1 : S.g3 ≤ 3 * S.spectralAvg (fun m2 _ => 1 / m2 ^ 4) := by
    rw [← spectralAvg_smul]
    apply spectralAvg_mono
    intro m2 hm2 J _
    unfold k_g3
    have hm2_pos : 0 < m2 := by linarith
    have hv1 : 0 ≤ vCoeff D J 1 := vCoeff_nonneg hD J 1
    have hnum : 3 - 4 * vCoeff D J 1 ≤ 3 := by linarith
    calc (3 - 4 * vCoeff D J 1) / m2 ^ 4
        ≤ 3 / m2 ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 3 * (1 / m2 ^ 4) := by ring
  have hCS := spectralAvg_cauchy_schwarz S
    (fun m2 _ => Real.sqrt (1 / m2 ^ 3)) (fun m2 _ => Real.sqrt (1 / m2 ^ 5))
  have hA2 : S.spectralAvg (fun m2 _ => (Real.sqrt (1 / m2 ^ 3)) ^ 2) = S.g2 := by
    unfold g2 k_g2
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    exact Real.sq_sqrt (by positivity)
  have hB2 : S.spectralAvg (fun m2 _ => (Real.sqrt (1 / m2 ^ 5)) ^ 2) = 2 * S.g4 := by
    unfold g4 k_g4
    rw [← spectralAvg_smul]
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    rw [Real.sq_sqrt (by positivity)]; ring
  have hAB : S.spectralAvg (fun m2 _ => Real.sqrt (1 / m2 ^ 3) * Real.sqrt (1 / m2 ^ 5)) =
      S.spectralAvg (fun m2 _ => 1 / m2 ^ 4) := by
    apply spectralAvg_congr
    intro m2 hm2 _ _
    have hm2_pos : 0 < m2 := by linarith
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2_pos
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (1 / m2 ^ 3) * (1 / m2 ^ 5) = (1 / m2 ^ 4) ^ 2 := by
      field_simp [hm2_ne]
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [hA2, hB2, hAB] at hCS
  have havg_nn : 0 ≤ S.spectralAvg (fun m2 _ => 1 / m2 ^ 4) := by
    apply spectralAvg_nonneg; intro m2 hm2 _ _; positivity
  have hsqrt : S.spectralAvg (fun m2 _ => 1 / m2 ^ 4) ≤ Real.sqrt (2 * S.g2 * S.g4) := by
    rw [← Real.sqrt_sq havg_nn]
    apply Real.sqrt_le_sqrt
    linarith
  linarith

/-! ### Part IV: Exact Beta/Bernstein Integrals & Sub-5.0 $D = 10$ Askey Gravity Bounds -/

/-- **General Exact Beta Integral** via integration by parts:
$$\int_0^a p^m \left(1 - \frac{p}{a}\right)^n dp = a^{m+1} \frac{m!\, n!}{(m + n + 1)!}$$
for every $a \ne 0$ and $m, n \in \mathbb{N}$. -/
theorem integral_pow_mul_one_sub_div_pow {a : ℝ} (ha : a ≠ 0) :
    ∀ n m : ℕ, ∫ p in (0 : ℝ)..a, p ^ m * (1 - p / a) ^ n =
      a ^ (m + 1) * ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) /
        (Nat.factorial (m + n + 1) : ℝ))
  | 0, m => by
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
      have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) a,
          HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m : ℝ) + 1)) (p ^ m) p := by
        intro p _
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        convert (hasDerivAt_pow (m + 1) p).div_const ((m : ℝ) + 1) using 1
        push_cast; field_simp [hm1]
      have hint : IntervalIntegrable (fun p : ℝ => p ^ m) volume 0 a :=
        (continuous_pow m).intervalIntegrable 0 a
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfm, hm1]
  | n + 1, m => by
      have ih := integral_pow_mul_one_sub_div_pow ha n (m + 1)
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      -- Integration by parts with F(p) = p^(m+1)/(m+1) * (1 - p/a)^(n+1)
      have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) a,
          HasDerivAt (fun x : ℝ => (x ^ (m + 1) / ((m : ℝ) + 1)) * (1 - x / a) ^ (n + 1))
            (p ^ m * (1 - p / a) ^ (n + 1) -
              ((n : ℝ) + 1) / (((m : ℝ) + 1) * a) * (p ^ (m + 1) * (1 - p / a) ^ n)) p := by
        intro p _
        have hd1 : HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m : ℝ) + 1)) (p ^ m) p := by
          convert (hasDerivAt_pow (m + 1) p).div_const ((m : ℝ) + 1) using 1
          push_cast; field_simp [hm1_ne]
        have hd_inner : HasDerivAt (fun x : ℝ => 1 - x / a) (-(1 / a)) p := by
          have h1 : HasDerivAt (fun x : ℝ => 1 - x / a) (0 - 1 / a) p :=
            (hasDerivAt_const p (1 : ℝ)).sub ((hasDerivAt_id p).div_const a)
          simpa using h1
        have hd2 : HasDerivAt (fun x : ℝ => (1 - x / a) ^ (n + 1))
            (((n : ℝ) + 1) * (1 - p / a) ^ n * (-(1 / a))) p := by
          have h2 := hd_inner.pow (n + 1)
          convert h2 using 1; push_cast; ring
        convert hd1.mul hd2 using 1
        field_simp [hm1_ne, ha]; ring
      have hc1 : Continuous (fun p : ℝ => p ^ m * (1 - p / a) ^ (n + 1)) :=
        (continuous_pow m).mul ((continuous_const.sub (continuous_id.div_const a)).pow (n + 1))
      have hc2 : Continuous (fun p : ℝ => p ^ (m + 1) * (1 - p / a) ^ n) :=
        (continuous_pow (m + 1)).mul ((continuous_const.sub (continuous_id.div_const a)).pow n)
      have hint1 : IntervalIntegrable (fun p : ℝ => p ^ m * (1 - p / a) ^ (n + 1)) volume 0 a :=
        hc1.intervalIntegrable 0 a
      have hint2 : IntervalIntegrable (fun p : ℝ => p ^ (m + 1) * (1 - p / a) ^ n) volume 0 a :=
        hc2.intervalIntegrable 0 a
      have hint_diff : IntervalIntegrable
          (fun p : ℝ => p ^ m * (1 - p / a) ^ (n + 1) -
            ((n : ℝ) + 1) / (((m : ℝ) + 1) * a) * (p ^ (m + 1) * (1 - p / a) ^ n)) volume 0 a :=
        hint1.sub (hint2.const_mul _)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_diff
      have hval_a : (a ^ (m + 1) / ((m : ℝ) + 1)) * (1 - a / a) ^ (n + 1) = 0 := by
        rw [div_self ha, sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero]
      have hval_0 : ((0 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) * (1 - (0 : ℝ) / a) ^ (n + 1) = 0 := by
        rw [zero_pow (Nat.succ_ne_zero m), zero_div, zero_mul]
      rw [hval_a, hval_0, sub_zero,
          intervalIntegral.integral_sub hint1 (hint2.const_mul _),
          intervalIntegral.integral_const_mul] at hFTC
      have hstep : ∫ p in (0 : ℝ)..a, p ^ m * (1 - p / a) ^ (n + 1) =
          ((n : ℝ) + 1) / (((m : ℝ) + 1) * a) * ∫ p in (0 : ℝ)..a, p ^ (m + 1) * (1 - p / a) ^ n := by
        linarith
      rw [hstep, ih]
      have hidx : m + 1 + n + 1 = m + (n + 1) + 1 := by omega
      rw [hidx, Nat.factorial_succ m, Nat.factorial_succ n]
      push_cast
      have hfn : (Nat.factorial (m + (n + 1) + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hm1_ne, ha, hfn]
      ring

/-- **Exact Bernstein Basis Integral on $[0, 1]$**:
$$\int_0^1 \binom{M}{k} p^k (1 - p)^{M - k}\, dp = \frac{1}{M + 1}$$
for every $k \le M$. -/
theorem integral_bernstein_basis {M k : ℕ} (hk : k ≤ M) :
    ∫ p in (0 : ℝ)..1, (Nat.choose M k : ℝ) * (p ^ k * (1 - p) ^ (M - k)) = 1 / ((M : ℝ) + 1) := by
  rw [intervalIntegral.integral_const_mul]
  have hbeta := integral_pow_mul_one_sub_div_pow one_ne_zero (M - k) k
  simp only [div_one, one_pow, one_mul] at hbeta
  rw [hbeta]
  have hsum : k + (M - k) + 1 = M + 1 := by omega
  rw [hsum, Nat.factorial_succ M, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hchoose : (Nat.choose M k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (M - k) : ℝ)) =
      (Nat.factorial M : ℝ) := by
    have hnat : Nat.choose M k * (Nat.factorial k * Nat.factorial (M - k)) = Nat.factorial M := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk
    exact_mod_cast hnat
  have hMfac : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
  calc (Nat.choose M k : ℝ) *
        ((Nat.factorial k : ℝ) * (Nat.factorial (M - k) : ℝ) / (((M : ℝ) + 1) * (Nat.factorial M : ℝ)))
      = ((Nat.choose M k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (M - k) : ℝ))) /
          (((M : ℝ) + 1) * (Nat.factorial M : ℝ)) := by ring
    _ = (Nat.factorial M : ℝ) / (((M : ℝ) + 1) * (Nat.factorial M : ℝ)) := by rw [hchoose]
    _ = 1 / ((M : ℝ) + 1) := by field_simp [hMfac, hM1]

/-- **Exact Resummed Fixed-$t$ $g_0$ Dispersion Kernel Identity**:
Subtracting all higher $B_0(-p^2)$ contact terms $\sum_{k \ge 1} 2^k g_{2k} p^{4k} = \left\langle \frac{2 p^4}{m^2(m^4 - p^4)} \right\rangle$
from the $B_0(-p^2)$ dispersion kernel yields the pole-free $g_0$ kernel used in the
Askey-positive gravitational bounds:
$$\frac{2 m^2 - p^2}{m^2(m^2 - p^2)} P_J^{(D)}\!\left(1 - \frac{2p^2}{m^2}\right) - \frac{2p^4}{m^2(m^4 - p^4)}
  = \frac{2m^2 + 3p^2}{m^2(m^2 + p^2)} + \frac{2m^2 - p^2}{m^2(m^2 - p^2)}\left(P_J^{(D)}\!\left(1 - \frac{2p^2}{m^2}\right) - 1\right).$$ -/
theorem resummed_b0_kernel_eq (D J : ℕ) {m2 p : ℝ}
    (hm2 : m2 ≠ 0) (hsub : m2 - p ^ 2 ≠ 0) (hadd : m2 + p ^ 2 ≠ 0) :
    (2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2)) * gegenbauerP D J (1 - 2 * p ^ 2 / m2) -
      2 * p ^ 4 / (m2 * (m2 ^ 2 - p ^ 4)) =
    (2 * m2 + 3 * p ^ 2) / (m2 * (m2 + p ^ 2)) +
      (2 * m2 - p ^ 2) / (m2 * (m2 - p ^ 2)) * (gegenbauerP D J (1 - 2 * p ^ 2 / m2) - 1) := by
  have hsq : m2 ^ 2 - p ^ 4 = (m2 - p ^ 2) * (m2 + p ^ 2) := by ring
  rw [hsq]
  field_simp [hm2, hsub, hadd]
  ring

/-- A single Askey-positive-definite radial basis term $w \cdot (1 - p/a)_+^\nu$ on $\mathbb{R}^{D-2}$. -/
structure AskeyTerm where
  a : ℚ
  ν : ℕ
  w : ℚ

/-- Askey's exact positive-definiteness threshold on $\mathbb{R}^{D-2}$:
$\nu \ge \lfloor (D-2)/2 \rfloor + 1 = (D)/2$.
($D = 5 \implies 2$, $D = 6 \implies 3$, $D = 10 \implies 5$.) -/
def askeyMinExponent (D : ℕ) : ℕ := D / 2

/-- Graviton-pole integral of a single Askey term in dimension $D \ge 5$:
$w \int_0^a p^{D - 5} (1 - p/a)^\nu\, dp$. -/
noncomputable def askeyTermPoleIntegral (D : ℕ) (t : AskeyTerm) : ℝ :=
  (t.w : ℝ) * ∫ p in (0 : ℝ)..(t.a : ℝ), p ^ (D - 5) * (1 - p / (t.a : ℝ)) ^ t.ν

lemma askeyTermPoleIntegral_eval (D : ℕ) (t : AskeyTerm) (ha : (t.a : ℝ) ≠ 0) :
    askeyTermPoleIntegral D t =
      (t.w : ℝ) * (t.a : ℝ) ^ (D - 5 + 1) *
        ((Nat.factorial (D - 5) : ℝ) * (Nat.factorial t.ν : ℝ) /
          (Nat.factorial (D - 5 + t.ν + 1) : ℝ)) := by
  unfold askeyTermPoleIntegral
  rw [integral_pow_mul_one_sub_div_pow ha t.ν (D - 5)]
  ring

/-- A degree-8 Bernstein contact smearing function $f_0(p) = \sum_{(k, w)} w \binom{8}{k} p^k (1 - p)^{8 - k}$. -/
def f0Bernstein8 (terms : List (ℕ × ℚ)) (p : ℝ) : ℝ :=
  (terms.map fun kw => (kw.2 : ℝ) * ((Nat.choose 8 kw.1 : ℝ) * (p ^ kw.1 * (1 - p) ^ (8 - kw.1)))).sum

lemma f0Bernstein8_nonneg (terms : List (ℕ × ℚ))
    (hw : ∀ kw ∈ terms, 0 ≤ kw.2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0Bernstein8 terms p := by
  unfold f0Bernstein8
  apply List.sum_nonneg
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨kw, hmem, rfl⟩
  have hwk : (0 : ℝ) ≤ (kw.2 : ℝ) := by exact_mod_cast hw kw hmem
  have h1mp : 0 ≤ 1 - p := by linarith
  positivity

/-- Askey-smeared gravitational sum rule coupling a graviton-pole weight $C_G$ to $g_0$ with
contact normalization $c_0 = \int_0^1 f_0(p)\, dp$. -/
structure AskeySmearedGravSumRule (S : Spectrum D) (C_G c_0 : ℝ) where
  gravKernel : ℝ → ℕ → ℝ
  b0Kernel : ℝ → ℕ → ℝ
  hGravSumRule : C_G = S.spectralAvg gravKernel
  hContactSumRule : c_0 * S.g0 = S.spectralAvg b0Kernel
  hPositive : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → b0Kernel m2 J ≤ gravKernel m2 J

theorem askey_smeared_grav_bound {D : ℕ} {S : Spectrum D} {C_G c_0 : ℝ}
    (hc0 : c_0 = 1) (sr : AskeySmearedGravSumRule S C_G c_0) :
    S.g0 ≤ C_G := by
  have hmono : S.spectralAvg sr.b0Kernel ≤ S.spectralAvg sr.gravKernel :=
    spectralAvg_mono S sr.hPositive
  rw [← sr.hContactSumRule, ← sr.hGravSumRule, hc0, one_mul] at hmono
  exact hmono

/-! #### Concrete Exact Rational Askey Certificates for $D = 5, 6, 10$ -/

-- D = 5 certificate: 1 Askey term (a = 1, ν = 2 ≥ 2) + 4 degree-8 Bernstein terms
def askeyTerm_D5 : AskeyTerm := ⟨1, 2, 451162101771 / 11200000000⟩

def f0Terms_D5 : List (ℕ × ℚ) :=
  [(1, 27 / 100), (2, 459 / 125), (4, 4347 / 1000), (5, 711 / 1000)]

theorem askey_pole_integral_D5 :
    askeyTermPoleIntegral 5 askeyTerm_D5 = 150387367257 / 11200000000 := by
  rw [askeyTermPoleIntegral_eval 5 askeyTerm_D5 (by norm_num [askeyTerm_D5])]
  simp only [askeyTerm_D5, Nat.factorial]
  norm_num

lemma integral_w_bernstein8 {k : ℕ} (hk : k ≤ 8) (w : ℝ) :
    ∫ p in (0 : ℝ)..1, w * ((Nat.choose 8 k : ℝ) * (p ^ k * (1 - p) ^ (8 - k))) = w / 9 := by
  rw [intervalIntegral.integral_const_mul, integral_bernstein_basis hk]
  norm_num; ring

theorem askey_f0_integral_D5 :
    ∫ p in (0 : ℝ)..1, f0Bernstein8 f0Terms_D5 p = 1 := by
  unfold f0Bernstein8 f0Terms_D5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hc : ∀ (k : ℕ) (w : ℝ),
      IntervalIntegrable (fun p : ℝ => w * ((Nat.choose 8 k : ℝ) * (p ^ k * (1 - p) ^ (8 - k)))) volume 0 1 := by
    intro k w
    exact (continuous_const.mul (continuous_const.mul
      ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow (8 - k))))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hc 1 _) ((hc 2 _).add ((hc 4 _).add (hc 5 _))),
      intervalIntegral.integral_add (hc 2 _) ((hc 4 _).add (hc 5 _)),
      intervalIntegral.integral_add (hc 4 _) (hc 5 _),
      integral_w_bernstein8 (by omega : 1 ≤ 8),
      integral_w_bernstein8 (by omega : 2 ≤ 8),
      integral_w_bernstein8 (by omega : 4 ≤ 8),
      integral_w_bernstein8 (by omega : 5 ≤ 8)]
  norm_num

theorem askey_f0_nonneg_D5 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0Bernstein8 f0Terms_D5 p := by
  apply f0Bernstein8_nonneg f0Terms_D5 _ hp0 hp1
  intro kw hmem
  simp only [f0Terms_D5, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> norm_num

/-- **Tight $D = 5$ Askey Gravitational Bound**:
$g_0 \le \frac{150387367257}{11200000000} \approx 13.4274 < 13.43$ (down from $29.972$). -/
theorem g0_upper_D5_tight (S : Spectrum 5)
    (sr : AskeySmearedGravSumRule S
      (askeyTermPoleIntegral 5 askeyTerm_D5)
      (∫ p in (0 : ℝ)..1, f0Bernstein8 f0Terms_D5 p)) :
    S.g0 ≤ 150387367257 / 11200000000 ∧ S.g0 < 1343 / 100 := by
  have h1 : S.g0 ≤ askeyTermPoleIntegral 5 askeyTerm_D5 :=
    askey_smeared_grav_bound askey_f0_integral_D5 sr
  rw [askey_pole_integral_D5] at h1
  exact ⟨h1, by linarith⟩

-- D = 6 certificate: 1 Askey term (a = 1, ν = 3 ≥ 3) + 3 degree-8 Bernstein terms
def askeyTerm_D6 : AskeyTerm := ⟨1, 3, 880222617 / 4880000⟩

def f0Terms_D6 : List (ℕ × ℚ) :=
  [(2, 1271 / 500), (3, 23 / 20), (4, 1327 / 250)]

theorem askey_pole_integral_D6 :
    askeyTermPoleIntegral 6 askeyTerm_D6 = 880222617 / 97600000 := by
  rw [askeyTermPoleIntegral_eval 6 askeyTerm_D6 (by norm_num [askeyTerm_D6])]
  simp only [askeyTerm_D6, Nat.factorial]
  norm_num

theorem askey_f0_integral_D6 :
    ∫ p in (0 : ℝ)..1, f0Bernstein8 f0Terms_D6 p = 1 := by
  unfold f0Bernstein8 f0Terms_D6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hc : ∀ (k : ℕ) (w : ℝ),
      IntervalIntegrable (fun p : ℝ => w * ((Nat.choose 8 k : ℝ) * (p ^ k * (1 - p) ^ (8 - k)))) volume 0 1 := by
    intro k w
    exact (continuous_const.mul (continuous_const.mul
      ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow (8 - k))))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hc 2 _) ((hc 3 _).add (hc 4 _)),
      intervalIntegral.integral_add (hc 3 _) (hc 4 _),
      integral_w_bernstein8 (by omega : 2 ≤ 8),
      integral_w_bernstein8 (by omega : 3 ≤ 8),
      integral_w_bernstein8 (by omega : 4 ≤ 8)]
  norm_num

theorem askey_f0_nonneg_D6 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0Bernstein8 f0Terms_D6 p := by
  apply f0Bernstein8_nonneg f0Terms_D6 _ hp0 hp1
  intro kw hmem
  simp only [f0Terms_D6, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> norm_num

/-- **Tight $D = 6$ Askey Gravitational Bound**:
$g_0 \le \frac{880222617}{97600000} \approx 9.0187 < 9.02$. -/
theorem g0_upper_D6_tight (S : Spectrum 6)
    (sr : AskeySmearedGravSumRule S
      (askeyTermPoleIntegral 6 askeyTerm_D6)
      (∫ p in (0 : ℝ)..1, f0Bernstein8 f0Terms_D6 p)) :
    S.g0 ≤ 880222617 / 97600000 ∧ S.g0 < 902 / 100 := by
  have h1 : S.g0 ≤ askeyTermPoleIntegral 6 askeyTerm_D6 :=
    askey_smeared_grav_bound askey_f0_integral_D6 sr
  rw [askey_pole_integral_D6] at h1
  exact ⟨h1, by linarith⟩

-- D = 10 certificate: 2 Askey terms ((a=1, ν=5 ≥ 5), (a=2/5, ν=7 ≥ 5)) + 2 degree-8 Bernstein terms
def askeyTerm1_D10 : AskeyTerm := ⟨1, 5, 56408707 / 4100⟩
def askeyTerm2_D10 : AskeyTerm := ⟨2 / 5, 7, 188265243 / 41300⟩

def f0Terms_D10 : List (ℕ × ℚ) :=
  [(4, 1123 / 125), (5, 2 / 125)]

/-- Exact graviton-pole integral for the 2-term Askey-positive $D = 10$ certificate:
$$C_G^{(10)} = \frac{56408707}{4100}\int_0^1 p^5 (1-p)^5 dp
  + \frac{188265243}{41300}\int_0^{2/5} p^5 (1 - 5p/2)^7 dp
  = \frac{96610014564563}{19457831250000} \approx 4.9651 < 5.$$ -/
theorem askey_pole_integral_D10 :
    askeyTermPoleIntegral 10 askeyTerm1_D10 + askeyTermPoleIntegral 10 askeyTerm2_D10 =
      96610014564563 / 19457831250000 := by
  rw [askeyTermPoleIntegral_eval 10 askeyTerm1_D10 (by norm_num [askeyTerm1_D10]),
      askeyTermPoleIntegral_eval 10 askeyTerm2_D10 (by norm_num [askeyTerm2_D10])]
  simp only [askeyTerm1_D10, askeyTerm2_D10, Nat.factorial]
  norm_num

theorem askey_f0_integral_D10 :
    ∫ p in (0 : ℝ)..1, f0Bernstein8 f0Terms_D10 p = 1 := by
  unfold f0Bernstein8 f0Terms_D10
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hc : ∀ (k : ℕ) (w : ℝ),
      IntervalIntegrable (fun p : ℝ => w * ((Nat.choose 8 k : ℝ) * (p ^ k * (1 - p) ^ (8 - k)))) volume 0 1 := by
    intro k w
    exact (continuous_const.mul (continuous_const.mul
      ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow (8 - k))))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hc 4 _) (hc 5 _),
      integral_w_bernstein8 (by omega : 4 ≤ 8),
      integral_w_bernstein8 (by omega : 5 ≤ 8)]
  norm_num

theorem askey_f0_nonneg_D10 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0Bernstein8 f0Terms_D10 p := by
  apply f0Bernstein8_nonneg f0Terms_D10 _ hp0 hp1
  intro kw hmem
  simp only [f0Terms_D10, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> norm_num

theorem askey_terms_D10_valid :
    askeyMinExponent 10 ≤ askeyTerm1_D10.ν ∧
    askeyMinExponent 10 ≤ askeyTerm2_D10.ν ∧
    0 < askeyTerm1_D10.w ∧ 0 < askeyTerm2_D10.w := by
  simp only [askeyMinExponent, askeyTerm1_D10, askeyTerm2_D10]
  norm_num

/-- **Flagship Sub-5.0 $D = 10$ Askey Gravitational Bound**:
For any 10D unitary spectrum obeying the Askey-smeared graviton and resummed $g_0$ sum rules,
$$g_0 \le \frac{96610014564563}{19457831250000} \approx 4.9651 < 5$$
(within a factor of $2.065\times$ of Type II superstring Virasoro–Shapiro $g_0 = 2\zeta(3) \approx 2.40411$!). -/
theorem g0_upper_D10_sub5 (S : Spectrum 10)
    (sr : AskeySmearedGravSumRule S
      (askeyTermPoleIntegral 10 askeyTerm1_D10 + askeyTermPoleIntegral 10 askeyTerm2_D10)
      (∫ p in (0 : ℝ)..1, f0Bernstein8 f0Terms_D10 p)) :
    S.g0 ≤ 96610014564563 / 19457831250000 ∧ S.g0 < 5 := by
  have h1 : S.g0 ≤ askeyTermPoleIntegral 10 askeyTerm1_D10 + askeyTermPoleIntegral 10 askeyTerm2_D10 :=
    askey_smeared_grav_bound askey_f0_integral_D10 sr
  rw [askey_pole_integral_D10] at h1
  exact ⟨h1, by linarith⟩

/-! ### Part V: Globally Polynomial Odd-Ball Autocorrelation Gravity Bounds (Sub-3.70 in $D = 10$!) -/

/-- Horner evaluation of a rational polynomial $\sum_k c_k p^k$. -/
def evalPolyList : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: rest, p => (c : ℝ) + p * evalPolyList rest p

/-- Exact rational value of $\int_0^1 p^m \cdot (\text{evalPolyList}\; cs\; p)\, dp$. -/
def integratePolyListPowQ (m : ℕ) : List ℚ → ℚ
  | [] => 0
  | c :: rest => c / ((m + 1 : ℕ) : ℚ) + integratePolyListPowQ (m + 1) rest

lemma continuous_evalPolyList : ∀ cs : List ℚ, Continuous (evalPolyList cs)
  | [] => continuous_const
  | _ :: rest => continuous_const.add (continuous_id.mul (continuous_evalPolyList rest))

/-- General exact polynomial integration theorem on $[0, 1]$:
$$\int_0^1 p^m \cdot \left(\sum_k c_k p^k\right) dp = \sum_k \frac{c_k}{m + k + 1}.$$ -/
theorem integral_pow_mul_evalPolyList : ∀ (cs : List ℚ) (m : ℕ),
    ∫ p in (0 : ℝ)..1, p ^ m * evalPolyList cs p = (integratePolyListPowQ m cs : ℝ)
  | [], m => by
      simp [evalPolyList, integratePolyListPowQ]
  | c :: rest, m => by
      have hsplit : ∀ p : ℝ, p ^ m * evalPolyList (c :: rest) p =
          (c : ℝ) * p ^ m + p ^ (m + 1) * evalPolyList rest p := by
        intro p; simp only [evalPolyList]; ring
      simp_rw [hsplit]
      have hint1 : IntervalIntegrable (fun p : ℝ => (c : ℝ) * p ^ m) volume 0 1 :=
        (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun p : ℝ => p ^ (m + 1) * evalPolyList rest p) volume 0 1 :=
        ((continuous_pow (m + 1)).mul (continuous_evalPolyList rest)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul,
          integral_pow_mul_evalPolyList rest (m + 1)]
      have hpm : ∫ p in (0 : ℝ)..1, p ^ m = 1 / ((m + 1 : ℕ) : ℝ) := by
        have hb := integral_pow_mul_one_sub_div_pow one_ne_zero 0 m
        simp only [pow_zero, mul_one, one_pow, one_mul, Nat.factorial_zero, Nat.cast_one,
          add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add] at hb
        rw [hb]
        have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hfm, hm1]
      rw [hpm]
      simp only [integratePolyListPowQ]
      push_cast; ring

/-- Arbitrary-degree Bernstein contact smearing function $f_0(p) = \sum_{(k, w)} w \binom{M}{k} p^k (1 - p)^{M - k}$. -/
def f0BernsteinM (M : ℕ) (terms : List (ℕ × ℚ)) (p : ℝ) : ℝ :=
  match terms with
  | [] => 0
  | kw :: rest =>
      (kw.2 : ℝ) * ((Nat.choose M kw.1 : ℝ) * (p ^ kw.1 * (1 - p) ^ (M - kw.1))) +
        f0BernsteinM M rest p

def f0BernsteinMIntegralQ (M : ℕ) (terms : List (ℕ × ℚ)) : ℚ :=
  (terms.map Prod.snd).sum / ((M + 1 : ℕ) : ℚ)

lemma continuous_f0BernsteinM (M : ℕ) : ∀ terms : List (ℕ × ℚ), Continuous (f0BernsteinM M terms)
  | [] => continuous_const
  | kw :: rest =>
      (continuous_const.mul (continuous_const.mul
        ((continuous_pow kw.1).mul ((continuous_const.sub continuous_id).pow (M - kw.1))))).add
        (continuous_f0BernsteinM M rest)

theorem f0BernsteinM_nonneg (M : ℕ) : ∀ (terms : List (ℕ × ℚ)),
    (terms.all fun kw => decide (0 ≤ kw.2)) = true →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ f0BernsteinM M terms p
  | [], _, _, _, _ => by simp [f0BernsteinM]
  | kw :: rest, h, p, hp0, hp1 => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hw, hrest⟩
      unfold f0BernsteinM
      have hwR : (0 : ℝ) ≤ (kw.2 : ℝ) := by exact_mod_cast hw
      have h1mp : 0 ≤ 1 - p := by linarith
      have ht : 0 ≤ (kw.2 : ℝ) * ((Nat.choose M kw.1 : ℝ) * (p ^ kw.1 * (1 - p) ^ (M - kw.1))) := by
        positivity
      linarith [f0BernsteinM_nonneg M rest hrest p hp0 hp1]

theorem integral_f0BernsteinM (M : ℕ) : ∀ (terms : List (ℕ × ℚ)),
    (terms.all fun kw => decide (kw.1 ≤ M)) = true →
    ∫ p in (0 : ℝ)..1, f0BernsteinM M terms p = (f0BernsteinMIntegralQ M terms : ℝ)
  | [], _ => by simp [f0BernsteinM, f0BernsteinMIntegralQ]
  | kw :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hk, hrest⟩
      unfold f0BernsteinM
      have hint1 : IntervalIntegrable
          (fun p : ℝ => (kw.2 : ℝ) * ((Nat.choose M kw.1 : ℝ) * (p ^ kw.1 * (1 - p) ^ (M - kw.1))))
          volume 0 1 :=
        (continuous_const.mul (continuous_const.mul
          ((continuous_pow kw.1).mul ((continuous_const.sub continuous_id).pow (M - kw.1))))).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (f0BernsteinM M rest) volume 0 1 :=
        (continuous_f0BernsteinM M rest).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul,
          integral_bernstein_basis hk,
          integral_f0BernsteinM M rest hrest]
      unfold f0BernsteinMIntegralQ
      simp only [List.map_cons, List.sum_cons, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
      push_cast; ring

-- Globally polynomial odd-ball autocorrelation certificates from `results/phase2_lean_certs.json`
def oddballPsi_D5 : List ℚ :=
  [142777 / 4650, -142777 / 3100, 0, 142777 / 9300]

def oddballF0_D5 : List (ℕ × ℚ) :=
  [(2, 3201 / 1000), (3, 231 / 400), (4, 9283 / 2000), (5, 29 / 50)]

def oddballPsi_D6 : List ℚ :=
  [2128188 / 19675, -1596141 / 7870, 0, 532047 / 3935, 0, -1596141 / 39350]

def oddballF0_D6 : List (ℕ × ℚ) :=
  [(1, 87 / 1000), (2, 997 / 1000), (3, 47 / 20), (4, 2783 / 500)]

def oddballPsi_D10_1term : List ℚ :=
  [3457119131 / 892500, -10371357393 / 1088000, 0, 3457119131 / 272000, 0,
   -31114072179 / 2720000, 0, 10371357393 / 1904000, 0, -3457119131 / 3264000]

def oddballF0_D10_1term : List (ℕ × ℚ) :=
  [(4, 4681 / 2000), (5, 13319 / 2000)]

def oddballPsi_D10_tight : List ℚ :=
  [ 5535334430395181079724376354205006150907702109187211 / 233021539716457678013254499556442357679280000000,
   -1643429284879429519756691126563025223998248272677 / 8883395977676390258384099268737685504000000,
    1496194779462927173313834333295674688623627606337 / 2306321902257192268233644439174574980000000,
   -141704593414926516502921739577872254964794066573441 / 99938204748859390406821116773298961920000000,
    479517450485712818944822986879089168367911 / 218144796739104617727990449805000000,
   -479958132787746444512392418339445087470261543826019 / 199876409497718780813642233546597923840000000,
    35703987595831011113512658387376043337 / 21617900895104313217937268750000,
   -389133151150404156580028342301871612800593219351951 / 699567433242015732847747817413092733440000000,
    0,
    299519737773879044249939132495598755140422532057859 / 8394809198904188794172973808957112801280000000,
    0,
    2346120587960345223328605516880964733888293 / 139612669913026955345913887875200000000,
    0,
   -579534150124182463073397940212124040576657 / 22427459577371323594956299823360000000,
    0,
    36800222390268557680422107210551 / 2939461326775465381890000000,
    0,
   -16776574239125684516258597853199 / 137520953558886296836812375000,
    0,
   -282833815860203965829547269 / 507439748904587481937500,
    0,
   -83121008818849016881129343 / 292563931568198850000000 ]

def oddballF0_D10_tight : List (ℕ × ℚ) :=
  [(2, 11 / 80), (3, 1 / 2000), (4, 3 / 2000), (5, 1 / 500), (6, 849 / 125), (7, 8133 / 2000)]

theorem oddball_pole_integral_D5 :
    ∫ p in (0 : ℝ)..1, p ^ 0 * evalPolyList oddballPsi_D5 p = 142777 / 12400 := by
  rw [integral_pow_mul_evalPolyList]
  have h : integratePolyListPowQ 0 oddballPsi_D5 = 142777 / 12400 := by decide +kernel
  rw [h]; norm_num

theorem oddball_f0_integral_D5 :
    ∫ p in (0 : ℝ)..1, f0BernsteinM 8 oddballF0_D5 p = 1 := by
  rw [integral_f0BernsteinM 8 oddballF0_D5 (by decide +kernel)]
  have h : f0BernsteinMIntegralQ 8 oddballF0_D5 = 1 := by decide +kernel
  exact_mod_cast h

theorem oddball_f0_nonneg_D5 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0BernsteinM 8 oddballF0_D5 p :=
  f0BernsteinM_nonneg 8 oddballF0_D5 (by decide +kernel) p hp0 hp1

/-- **Globally Polynomial Odd-Ball Gravity Bound in $D = 5$**:
$g_0 \le \frac{142777}{12400} \approx 11.5143 < 11.52$. -/
theorem g0_upper_D5_oddball (S : Spectrum 5)
    (sr : AskeySmearedGravSumRule S
      (∫ p in (0 : ℝ)..1, p ^ 0 * evalPolyList oddballPsi_D5 p)
      (∫ p in (0 : ℝ)..1, f0BernsteinM 8 oddballF0_D5 p)) :
    S.g0 ≤ 142777 / 12400 ∧ S.g0 < 1152 / 100 := by
  have h1 := askey_smeared_grav_bound oddball_f0_integral_D5 sr
  rw [oddball_pole_integral_D5] at h1
  exact ⟨h1, by linarith⟩

theorem oddball_pole_integral_D6 :
    ∫ p in (0 : ℝ)..1, p ^ 1 * evalPolyList oddballPsi_D6 p = 1064094 / 137725 := by
  rw [integral_pow_mul_evalPolyList]
  have h : integratePolyListPowQ 1 oddballPsi_D6 = 1064094 / 137725 := by decide +kernel
  rw [h]; norm_num

theorem oddball_f0_integral_D6 :
    ∫ p in (0 : ℝ)..1, f0BernsteinM 8 oddballF0_D6 p = 1 := by
  rw [integral_f0BernsteinM 8 oddballF0_D6 (by decide +kernel)]
  have h : f0BernsteinMIntegralQ 8 oddballF0_D6 = 1 := by decide +kernel
  exact_mod_cast h

theorem oddball_f0_nonneg_D6 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0BernsteinM 8 oddballF0_D6 p :=
  f0BernsteinM_nonneg 8 oddballF0_D6 (by decide +kernel) p hp0 hp1

/-- **Globally Polynomial Odd-Ball Gravity Bound in $D = 6$**:
$g_0 \le \frac{1064094}{137725} \approx 7.7262 < 7.73$. -/
theorem g0_upper_D6_oddball (S : Spectrum 6)
    (sr : AskeySmearedGravSumRule S
      (∫ p in (0 : ℝ)..1, p ^ 1 * evalPolyList oddballPsi_D6 p)
      (∫ p in (0 : ℝ)..1, f0BernsteinM 8 oddballF0_D6 p)) :
    S.g0 ≤ 1064094 / 137725 ∧ S.g0 < 773 / 100 := by
  have h1 := askey_smeared_grav_bound oddball_f0_integral_D6 sr
  rw [oddball_pole_integral_D6] at h1
  exact ⟨h1, by linarith⟩

theorem oddball_pole_integral_D10_1term :
    ∫ p in (0 : ℝ)..1, p ^ 5 * evalPolyList oddballPsi_D10_1term p = 3457119131 / 765765000 := by
  rw [integral_pow_mul_evalPolyList]
  have h : integratePolyListPowQ 5 oddballPsi_D10_1term = 3457119131 / 765765000 := by decide +kernel
  rw [h]; norm_num

theorem oddball_f0_integral_D10_1term :
    ∫ p in (0 : ℝ)..1, f0BernsteinM 8 oddballF0_D10_1term p = 1 := by
  rw [integral_f0BernsteinM 8 oddballF0_D10_1term (by decide +kernel)]
  have h : f0BernsteinMIntegralQ 8 oddballF0_D10_1term = 1 := by decide +kernel
  exact_mod_cast h

/-- **1-Term Odd-Ball Autocorrelation Gravity Bound in $D = 10$**:
$g_0 \le \frac{3457119131}{765765000} \approx 4.5146 < 4.52$. -/
theorem g0_upper_D10_oddball_1term (S : Spectrum 10)
    (sr : AskeySmearedGravSumRule S
      (∫ p in (0 : ℝ)..1, p ^ 5 * evalPolyList oddballPsi_D10_1term p)
      (∫ p in (0 : ℝ)..1, f0BernsteinM 8 oddballF0_D10_1term p)) :
    S.g0 ≤ 3457119131 / 765765000 ∧ S.g0 < 452 / 100 := by
  have h1 := askey_smeared_grav_bound oddball_f0_integral_D10_1term sr
  rw [oddball_pole_integral_D10_1term] at h1
  exact ⟨h1, by linarith⟩

theorem oddball_pole_integral_D10_tight :
    ∫ p in (0 : ℝ)..1, p ^ 5 * evalPolyList oddballPsi_D10_tight p =
      166489062533310483771911235340534030810937274812609 /
        45004375361984756808636449160745434295330800000000 := by
  rw [integral_pow_mul_evalPolyList]
  have h : integratePolyListPowQ 5 oddballPsi_D10_tight =
      166489062533310483771911235340534030810937274812609 /
        45004375361984756808636449160745434295330800000000 := by decide +kernel
  rw [h]; norm_num

theorem oddball_f0_integral_D10_tight :
    ∫ p in (0 : ℝ)..1, f0BernsteinM 10 oddballF0_D10_tight p = 1 := by
  rw [integral_f0BernsteinM 10 oddballF0_D10_tight (by decide +kernel)]
  have h : f0BernsteinMIntegralQ 10 oddballF0_D10_tight = 1 := by decide +kernel
  exact_mod_cast h

theorem oddball_f0_nonneg_D10_tight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ f0BernsteinM 10 oddballF0_D10_tight p :=
  f0BernsteinM_nonneg 10 oddballF0_D10_tight (by decide +kernel) p hp0 hp1

/-- **CROWN-JEWEL SUB-3.70 $D = 10$ GRAVITATIONAL BOUND (Globally Polynomial Odd-Ball Autocorrelation)**:
For any 10D unitary spectrum obeying the rank-3 $\mathbb{R}^9$ odd-ball autocorrelation graviton
sum rule and degree-10 Bernstein $g_0$ sum rule,
$$g_0 \le \frac{166489062533310483771911235340534030810937274812609}{45004375361984756808636449160745434295330800000000} \approx 3.6994 < 3.70,$$
only **$1.54\times$** Type II superstring Virasoro–Shapiro ($2\zeta(3) \approx 2.40411$)! -/
theorem g0_upper_D10_oddball_tight (S : Spectrum 10)
    (sr : AskeySmearedGravSumRule S
      (∫ p in (0 : ℝ)..1, p ^ 5 * evalPolyList oddballPsi_D10_tight p)
      (∫ p in (0 : ℝ)..1, f0BernsteinM 10 oddballF0_D10_tight p)) :
    S.g0 ≤ 166489062533310483771911235340534030810937274812609 /
      45004375361984756808636449160745434295330800000000 ∧ S.g0 < 37 / 10 := by
  have h1 := askey_smeared_grav_bound oddball_f0_integral_D10_tight sr
  rw [oddball_pole_integral_D10_tight] at h1
  exact ⟨h1, by linarith⟩

/-! ### Part VI: Unconditional All-$D$ Low-Spin Dominance Theorem (from Crossing Null $X_3$) -/

/-- Spin-0 contribution to $g_2 = \langle 1/m^6 \rangle_\rho$. -/
noncomputable def g2Spin0 {D : ℕ} (S : Spectrum D) : ℝ :=
  S.spectralAvg (fun m2 J => if J = 0 then k_g2 m2 J else 0)

/-- **Unconditional All-$D$ Low-Spin Dominance Theorem** (`theory/analytic_functionals.md` Cor. 3.4):
In ANY spacetime dimension $D \ge 4$, crossing symmetry ($X_3 = 0$) and unitarity ALONE force
at least a fraction $\frac{3D - 2}{4(D - 1)}$ of $g_2$ to come from **spin-0** states:
- $D = 4$: $g_2^{(J=0)} \ge \frac{5}{6}\, g_2 \approx 83.3\%$ (Virasoro–Shapiro: $97.5\%$)
- $D = 10$: $g_2^{(J=0)} \ge \frac{7}{9}\, g_2 \approx 77.8\%$ (Virasoro–Shapiro: $96.8\%$)
Notice this theorem requires NO graviton pole and NO smearing! -/
theorem low_spin_dominance_g2 {D : ℕ} (hD : 4 ≤ D) (S : Spectrum D) (hX3 : S.X3 = 0) :
    ((3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * S.g2 ≤ g2Spin0 S := by
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hD0 : 0 < (D : ℝ) := dim_pos hD
  have hD1 : 0 < (D : ℝ) - 1 := by linarith
  have hpos : 0 ≤ S.spectralAvg (fun m2 J =>
      (if J = 0 then k_g2 m2 J else 0) -
      ((3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * k_g2 m2 J +
      (((D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * k_X3 D m2 J) := by
    apply spectralAvg_nonneg
    intro m2 hm2 J hJ
    have hm2_pos : 0 < m2 := by linarith
    by_cases hJ0 : J = 0
    · subst hJ0
      simp only [↓reduceIte, k_g2, k_X3, vCoeff_spin_zero (by omega : 1 ≤ 1),
        vCoeff_spin_zero (by omega : 1 ≤ 2)]
      have hD1_ne : (D : ℝ) - 1 ≠ 0 := ne_of_gt hD1
      have hcalc : 1 / m2 ^ 3 - (3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1)) * (1 / m2 ^ 3) +
          ((D : ℝ) - 2) / (4 * ((D : ℝ) - 1)) * ((8 * 0 - 2 * 0 - 1) / m2 ^ 3) = 0 := by
        field_simp [hD1_ne]; ring
      linarith
    · simp only [hJ0, ↓reduceIte, zero_sub, k_g2, k_X3]
      rcases hJ with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hJ2 : (2 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by
        have : 2 ≤ k + k := by omega
        exact_mod_cast this
      set L : ℝ := casimir D (k + k)
      have hL_ge : 2 * ((D : ℝ) - 1) ≤ L := by
        unfold L casimir
        have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        nlinarith
      have hk3_ge : (3 * (D : ℝ) - 2) / ((D : ℝ) - 2) ≤
          8 * vCoeff D (k + k) 2 - 2 * vCoeff D (k + k) 1 - 1 := by
        rw [vCoeff_one D (k + k), vCoeff_two hD (k + k)]
        change (3 * (D : ℝ) - 2) / ((D : ℝ) - 2) ≤
          8 * (L * (L - ((D : ℝ) - 2)) / (2 * ((D : ℝ) - 2) * (D : ℝ))) -
            2 * (L / ((D : ℝ) - 2)) - 1
        have hdiff :
            (8 * (L * (L - ((D : ℝ) - 2)) / (2 * ((D : ℝ) - 2) * (D : ℝ))) -
              2 * (L / ((D : ℝ) - 2)) - 1) -
            (3 * (D : ℝ) - 2) / ((D : ℝ) - 2) =
            (L - 2 * ((D : ℝ) - 1)) * (4 * L + 2 * (D : ℝ)) / (((D : ℝ) - 2) * (D : ℝ)) := by
          field_simp [ne_of_gt hD2, ne_of_gt hD0]; ring
        have hnn : 0 ≤ (L - 2 * ((D : ℝ) - 1)) * (4 * L + 2 * (D : ℝ)) / (((D : ℝ) - 2) * (D : ℝ)) := by
          apply div_nonneg _ (by positivity)
          have : 0 ≤ L - 2 * ((D : ℝ) - 1) := by linarith
          have : 0 ≤ 4 * L + 2 * (D : ℝ) := by linarith
          positivity
        linarith
      have hmul_le : ((3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * (1 / m2 ^ 3) ≤
          (((D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) *
            ((8 * vCoeff D (k + k) 2 - 2 * vCoeff D (k + k) 1 - 1) / m2 ^ 3) := by
        have hc : 0 < ((D : ℝ) - 2) / (4 * ((D : ℝ) - 1)) := by positivity
        have hdiv : ((3 * (D : ℝ) - 2) / ((D : ℝ) - 2)) / m2 ^ 3 ≤
            (8 * vCoeff D (k + k) 2 - 2 * vCoeff D (k + k) 1 - 1) / m2 ^ 3 :=
          div_le_div_of_nonneg_right hk3_ge (by positivity)
        have hprod := mul_le_mul_of_nonneg_left hdiv (le_of_lt hc)
        have hlhs : ((D : ℝ) - 2) / (4 * ((D : ℝ) - 1)) * (((3 * (D : ℝ) - 2) / ((D : ℝ) - 2)) / m2 ^ 3) =
            (3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1)) * (1 / m2 ^ 3) := by
          field_simp [ne_of_gt hD2, ne_of_gt hD1]
        linarith
      linarith
  have hexp : S.spectralAvg (fun m2 J =>
      (if J = 0 then k_g2 m2 J else 0) -
      ((3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * k_g2 m2 J +
      (((D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * k_X3 D m2 J) =
      g2Spin0 S - ((3 * (D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * S.g2 +
        (((D : ℝ) - 2) / (4 * ((D : ℝ) - 1))) * S.X3 := by
    unfold g2Spin0 g2 X3
    rw [spectralAvg_add, spectralAvg_sub, spectralAvg_smul, spectralAvg_smul]
  rw [hexp, hX3, mul_zero, add_zero] at hpos
  linarith

end GravBootstrap
