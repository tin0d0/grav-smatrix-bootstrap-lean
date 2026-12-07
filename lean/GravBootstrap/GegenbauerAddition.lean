import GravBootstrap.Gegenbauer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Elementary Proof of $D = 7$ Intrinsic-Sphere Positivity & $D \ge 7$ Dimension Branching

This module proves **100% inside Lean 4** (zero external papers, zero Askey–Schoenberg assumptions,
fully kernel-verified with zero placeholders) the exact intrinsic-sphere addition-theorem positivity
identity for $D = 7$ normalized Gegenbauer polynomials $P_J^{(7)}$ and its exact positive
dimension-restriction branching to **all** dimensions $D \ge 7$ (including $D = 10$ Type II
Superstring Theory!).

Main results:
1. **`chebT_cos`, `chebU_cos_mul_sin`, `hasDerivAt_chebT`, `hasDerivAt_chebU`**:
   Exact singularity-free polynomial differentiation identities for Chebyshev polynomials
   $T_n, U_n$ and $P_J^{(7)}$:
   $$T'_{n+1}(x) = (n+1) U_n(x), \qquad
     U'_{J+1}(x) = \frac{(J+1)(J+2)(J+3)}{3} P_J^{(7)}(x) \qquad \forall x \in \mathbb{R}.$$
2. **`gegenbauer7_intrinsic_sphere_identity`**:
   Double integration by parts + Chebyshev antiderivative + trigonometric simplification yields:
   $$\frac{3}{4} \int_{-1}^{1} (1 - u^2)\, P_J^{(7)}\!\big(c^2 + (1 - c^2) u\big)\, du
     = \left[P_J^{(7)}(c)\right]^2 \ge 0 \qquad \forall J \in \mathbb{N},\; c \in [-1, 1].$$
3. **`gegenbauer7_shell_integral_eq` & `gegenbauer7_shell_grav_nonneg`**:
   Change of variables $u = 1 - 2 p^2 / a^2$ and the 3-term recurrence
   $x P_J^{(7)}(x) = \frac{J+4}{2(J+2)} P_{J+1}^{(7)}(x) + \frac{J}{2(J+2)} P_{J-1}^{(7)}(x)$
   establish for ALL $J \in \mathbb{N}$, $a > 0$, $z \ge 0$ with $z a^2 \le 1$:
   $$\int_0^a \frac{4 p^3}{a^4}\!\left(1 - \frac{p^2}{a^2}\right) P_J^{(7)}(1 - 2 z p^2)\, dp
     = \frac{1}{3} \left[P_J^{(7)}\!\big(\sqrt{1 - z a^2}\big)\right]^2 \ge 0,$$
   $$\int_0^a \frac{4 p^3}{a^4}\!\left(1 - \frac{p^2}{a^2}\right) (2 - z p^2)\, P_J^{(7)}(1 - 2 z p^2)\, dp \ge 0.$$
4. **`gegenbauerP_dim_step` & `gegenbauerP_shell_grav_nonneg`**:
   Exact Gegenbauer positive connection formula for ALL $D \ge 4$ and ALL $J \in \mathbb{N}$:
   $$P_J^{(D+1)}(x) = \sum_{k=0}^{\lfloor J/2 \rfloor} \alpha_{J,k}^{(D)}\, P_{J-2k}^{(D)}(x),
     \qquad \alpha_{J,k}^{(D)} > 0,$$
   yielding **all-dimension positivity** for EVERY $D \ge 7$ (including $D = 7, 8, 9, 10, \dots$)!
-/

noncomputable section

namespace GravBootstrap

open scoped BigOperators
open MeasureTheory intervalIntegral

/-! ### Section 1: Chebyshev Polynomials $T_n, U_n$ and Singularity-Free Derivatives -/

/-- Chebyshev polynomial of the first kind $T_n(x)$. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Chebyshev polynomial of the second kind $U_n(x)$. -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

lemma chebT_eval_one (n : ℕ) : chebT n 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [chebT]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

lemma chebT_continuous (n : ℕ) : Continuous (chebT n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_id
    | k + 2 =>
      change Continuous (fun x => 2 * x * chebT (k + 1) x - chebT k x)
      exact ((continuous_const.mul continuous_id).mul (ih (k + 1) (by omega))).sub
        (ih k (by omega))

lemma chebU_continuous (n : ℕ) : Continuous (chebU n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_const.mul continuous_id
    | k + 2 =>
      change Continuous (fun x => 2 * x * chebU (k + 1) x - chebU k x)
      exact ((continuous_const.mul continuous_id).mul (ih (k + 1) (by omega))).sub
        (ih k (by omega))

lemma gegenbauerP_continuous (D J : ℕ) : Continuous (gegenbauerP D J) := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 => exact continuous_const
    | 1 => exact continuous_id
    | k + 2 =>
      change Continuous (fun x =>
        ((2 * ((k : ℝ) + 1) + (D : ℝ) - 3) * x * gegenbauerP D (k + 1) x
          - ((k : ℝ) + 1) * gegenbauerP D k x) / (((k : ℝ) + 1) + (D : ℝ) - 3))
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      fun_prop

/-- Exact trigonometric evaluation: $T_n(\cos\theta) = \cos(n\theta)$. -/
lemma chebT_cos (n : ℕ) (θ : ℝ) : chebT n (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | k + 2 =>
      simp only [chebT]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h1 : (((k + 2 : ℕ) : ℝ)) * θ = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
      have h2 : ((k : ℝ)) * θ = (((k + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

/-- Exact trigonometric evaluation: $U_n(\cos\theta)\sin\theta = \sin((n+1)\theta)$. -/
lemma chebU_cos_mul_sin (n : ℕ) (θ : ℝ) :
    chebU n (Real.cos θ) * Real.sin θ = Real.sin (((n : ℝ) + 1) * θ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebU]
    | 1 =>
      simp only [chebU, Nat.cast_one]
      have h2 : ((1 : ℝ) + 1) * θ = θ + θ := by ring
      rw [h2, Real.sin_add]
      ring
    | k + 2 =>
      simp only [chebU]
      have hstep :
          (2 * Real.cos θ * chebU (k + 1) (Real.cos θ) - chebU k (Real.cos θ)) * Real.sin θ =
          2 * Real.cos θ * (chebU (k + 1) (Real.cos θ) * Real.sin θ) -
            chebU k (Real.cos θ) * Real.sin θ := by ring
      rw [hstep, ih (k + 1) (by omega), ih k (by omega)]
      have ha : (((k + 2 : ℕ) : ℝ) + 1) * θ = (((k + 1 : ℕ) : ℝ) + 1) * θ + θ := by
        push_cast; ring
      have hb : ((k : ℝ) + 1) * θ = (((k + 1 : ℕ) : ℝ) + 1) * θ - θ := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring

lemma chebT_eq_chebU_sub (n : ℕ) (x : ℝ) :
    chebT (n + 1) x = chebU (n + 1) x - x * chebU n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebT, chebU]; ring
    | 1 => simp [chebT, chebU]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hT : chebT (k + 3) x = 2 * x * chebT (k + 2) x - chebT (k + 1) x := rfl
      have hU : chebU (k + 3) x = 2 * x * chebU (k + 2) x - chebU (k + 1) x := rfl
      have hU2 : chebU (k + 2) x = 2 * x * chebU (k + 1) x - chebU k x := rfl
      rw [hT, hU, h1, h0, hU2]
      ring

lemma two_mul_chebT_eq_chebU_sub (n : ℕ) (x : ℝ) :
    2 * chebT (n + 2) x = chebU (n + 2) x - chebU n x := by
  have h1 := chebT_eq_chebU_sub (n + 1) x
  have h2 : chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl
  linarith

/-- Singularity-free derivative of $T_{n+1}$: $\frac{d}{dx} T_{n+1}(x) = (n+1) U_n(x)$ for all $x \in \mathbb{R}$. -/
lemma hasDerivAt_chebT (n : ℕ) (x : ℝ) :
    HasDerivAt (chebT (n + 1)) (((n : ℝ) + 1) * chebU n x) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have hf : chebT 1 = fun y : ℝ => y := rfl
      rw [hf]
      simpa [chebU] using hasDerivAt_id' x
    | 1 =>
      have hf : chebT 2 = fun y : ℝ => 2 * y ^ 2 - 1 := by ext y; simp [chebT]; ring
      rw [hf]
      have hd := ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub (hasDerivAt_const x (1 : ℝ))
      convert hd using 1
      unfold chebU; norm_num
    | k + 2 =>
      have hf : chebT (k + 3) = fun y : ℝ => 2 * y * chebT (k + 2) y - chebT (k + 1) y := rfl
      rw [hf]
      have hd1 := ih (k + 1) (by omega)
      have hd0 := ih k (by omega)
      have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hmul := h2x.mul hd1
      have hsub := hmul.sub hd0
      convert hsub using 1
      have hTU := chebT_eq_chebU_sub (k + 1) x
      have hUrec : chebU (k + 2) x = 2 * x * chebU (k + 1) x - chebU k x := rfl
      push_cast
      nlinarith

/-- Exact polynomial antiderivative of $T_{n+2}(x)$ for all $n \in \mathbb{N}, x \in \mathbb{R}$. -/
lemma hasDerivAt_chebT_antideriv (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        chebT (n + 3) y / (2 * ((n : ℝ) + 3)) - chebT (n + 1) y / (2 * ((n : ℝ) + 1)))
      (chebT (n + 2) x) x := by
  have hd1 := (hasDerivAt_chebT (n + 2) x).div_const (2 * ((n : ℝ) + 3))
  have hd0 := (hasDerivAt_chebT n x).div_const (2 * ((n : ℝ) + 1))
  convert hd1.sub hd0 using 1
  have h1 : ((n : ℝ) + 3) ≠ 0 := by positivity
  have h0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2T := two_mul_chebT_eq_chebU_sub n x
  push_cast
  field_simp [h1, h0]
  nlinarith

/-! ### Section 2: Exact Relation Between `chebU` and `gegenbauerP 7` -/

/-- Normalization factor $K_J := \frac{(J+1)(J+2)(J+3)}{3} = 2 C_J^{(2)}(1)$. -/
def coeffD7 (J : ℕ) : ℝ := ((J : ℝ) + 1) * ((J : ℝ) + 2) * ((J : ℝ) + 3) / 3

lemma coeffD7_pos (J : ℕ) : 0 < coeffD7 J := by
  unfold coeffD7; positivity

/-- Auxiliary sequence $S_J(x) := 2 C_J^{(2)}(x)$ defined via its telescoping relation with $U_J$. -/
def scaledC2 : ℕ → ℝ → ℝ
  | 0, _ => 2
  | 1, x => 8 * x
  | J + 2, x => scaledC2 J x + 2 * ((J : ℝ) + 3) * chebU (J + 2) x

lemma scaledC2_aux_zero (J : ℕ) (x : ℝ) :
    2 * scaledC2 J x - 2 * x * scaledC2 (J + 1) x + 2 * ((J : ℝ) + 2) * chebU (J + 2) x = 0 := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 =>
      simp only [scaledC2, chebU, Nat.cast_zero]
      ring
    | 1 =>
      simp only [scaledC2, chebU, Nat.cast_one]
      ring
    | k + 2 =>
      have hprev := ih k (by omega)
      have hS2 : scaledC2 (k + 2) x = scaledC2 k x + 2 * ((k : ℝ) + 3) * chebU (k + 2) x := rfl
      have hS3 : scaledC2 (k + 3) x = scaledC2 (k + 1) x + 2 * ((k : ℝ) + 4) * chebU (k + 3) x := by
        simp only [scaledC2]; push_cast; ring
      have hU4 : chebU (k + 4) x = 2 * x * chebU (k + 3) x - chebU (k + 2) x := rfl
      rw [hS2, hS3, hU4]
      push_cast
      linarith

lemma scaledC2_eq_coeffD7_mul_P7 (J : ℕ) (x : ℝ) :
    scaledC2 J x = coeffD7 J * gegenbauerP 7 J x := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 => simp [scaledC2, coeffD7, gegenbauerP]
    | 1 => unfold scaledC2 coeffD7 gegenbauerP; norm_num
    | k + 2 =>
      have hS2 : scaledC2 (k + 2) x = scaledC2 k x + 2 * ((k : ℝ) + 3) * chebU (k + 2) x := rfl
      have haux := scaledC2_aux_zero k x
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      -- From hS2 and haux, scaledC2 satisfies the exact 3-term recurrence of coeffD7 * P_7!
      have hrecS : ((k : ℝ) + 2) * scaledC2 (k + 2) x =
          2 * ((k : ℝ) + 3) * x * scaledC2 (k + 1) x - ((k : ℝ) + 4) * scaledC2 k x := by
        nlinarith
      rw [h1, h0] at hrecS
      have hP : gegenbauerP 7 (k + 2) x =
          ((2 * ((k : ℝ) + 1) + (7 : ℝ) - 3) * x * gegenbauerP 7 (k + 1) x
            - ((k : ℝ) + 1) * gegenbauerP 7 k x) / (((k : ℝ) + 1) + (7 : ℝ) - 3) := by
        simp only [gegenbauerP]; norm_num
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hk5 : (((k : ℝ) + 1) + (7 : ℝ) - 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrecP : ((k : ℝ) + 2) * (coeffD7 (k + 2) * gegenbauerP 7 (k + 2) x) =
          2 * ((k : ℝ) + 3) * x * (coeffD7 (k + 1) * gegenbauerP 7 (k + 1) x) -
            ((k : ℝ) + 4) * (coeffD7 k * gegenbauerP 7 k x) := by
        rw [hP]
        unfold coeffD7
        push_cast
        field_simp [hk5]
        ring
      have heq : ((k : ℝ) + 2) * scaledC2 (k + 2) x =
          ((k : ℝ) + 2) * (coeffD7 (k + 2) * gegenbauerP 7 (k + 2) x) := by linarith
      exact mul_left_cancel₀ hk2 heq

/-- Singularity-free derivative of $U_{J+1}$:
$$\frac{d}{dx} U_{J+1}(x) = \frac{(J+1)(J+2)(J+3)}{3}\, P_J^{(7)}(x) \qquad \forall x \in \mathbb{R}.$$ -/
lemma hasDerivAt_chebU (J : ℕ) (x : ℝ) :
    HasDerivAt (chebU (J + 1)) (coeffD7 J * gegenbauerP 7 J x) x := by
  rw [← scaledC2_eq_coeffD7_mul_P7 J x]
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 =>
      have hf : chebU 1 = fun y : ℝ => 2 * y := rfl
      rw [hf]
      simpa [scaledC2] using (hasDerivAt_id' x).const_mul 2
    | 1 =>
      have hf : chebU 2 = fun y : ℝ => 4 * y ^ 2 - 1 := by ext y; simp [chebU]; ring
      rw [hf]
      have hd := ((hasDerivAt_pow 2 x).const_mul (4 : ℝ)).sub (hasDerivAt_const x (1 : ℝ))
      convert hd using 1
      simp [scaledC2]; ring
    | k + 2 =>
      have hf : chebU (k + 3) = fun y : ℝ => 2 * y * chebU (k + 2) y - chebU (k + 1) y := rfl
      rw [hf]
      have hd1 := ih (k + 1) (by omega)
      have hd0 := ih k (by omega)
      have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      convert (h2x.mul hd1).sub hd0 using 1
      have hS2 : scaledC2 (k + 2) x = scaledC2 k x + 2 * ((k : ℝ) + 3) * chebU (k + 2) x := rfl
      have haux := scaledC2_aux_zero k x
      linarith

/-- Exact trigonometric closed form for $K_J P_J^{(7)}(\cos\theta)$:
$$\frac{(J+1)(J+2)(J+3)}{3} P_J^{(7)}(\cos\theta) \sin^3\theta
  = \sin((J+2)\theta)\cos\theta - (J+2)\cos((J+2)\theta)\sin\theta.$$ -/
lemma coeffD7_mul_P7_cos_mul_sin_cube (J : ℕ) (θ : ℝ) :
    coeffD7 J * gegenbauerP 7 J (Real.cos θ) * (Real.sin θ) ^ 3 =
      Real.sin (((J : ℝ) + 2) * θ) * Real.cos θ -
        ((J : ℝ) + 2) * Real.cos (((J : ℝ) + 2) * θ) * Real.sin θ := by
  have hfun : (fun t : ℝ => chebU (J + 1) (Real.cos t) * Real.sin t) =
      fun t : ℝ => Real.sin (((J : ℝ) + 2) * t) := by
    ext t
    have h := chebU_cos_mul_sin (J + 1) t
    push_cast at h
    convert h using 2
    ring
  have hdL : HasDerivAt (fun t : ℝ => chebU (J + 1) (Real.cos t) * Real.sin t)
      ((coeffD7 J * gegenbauerP 7 J (Real.cos θ) * (-Real.sin θ)) * Real.sin θ +
        chebU (J + 1) (Real.cos θ) * Real.cos θ) θ :=
    ((hasDerivAt_chebU J (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).mul (Real.hasDerivAt_sin θ)
  have hdR : HasDerivAt (fun t : ℝ => Real.sin (((J : ℝ) + 2) * t))
      (Real.cos (((J : ℝ) + 2) * θ) * ((J : ℝ) + 2)) θ := by
    have hlin : HasDerivAt (fun t : ℝ => ((J : ℝ) + 2) * t) ((J : ℝ) + 2) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((J : ℝ) + 2)
    exact (Real.hasDerivAt_sin (((J : ℝ) + 2) * θ)).comp θ hlin
  rw [hfun] at hdL
  have hdeq := hdL.unique hdR
  have hUsin : chebU (J + 1) (Real.cos θ) * Real.sin θ = Real.sin (((J : ℝ) + 2) * θ) := by
    have h := chebU_cos_mul_sin (J + 1) θ
    push_cast at h
    convert h using 2
    ring
  -- Multiply hdeq by sin θ and substitute hUsin
  have hmul := congrArg (fun z => z * Real.sin θ) hdeq
  have hre : ((coeffD7 J * gegenbauerP 7 J (Real.cos θ) * -Real.sin θ) * Real.sin θ +
      chebU (J + 1) (Real.cos θ) * Real.cos θ) * Real.sin θ =
      - (coeffD7 J * gegenbauerP 7 J (Real.cos θ) * (Real.sin θ) ^ 3) +
        (chebU (J + 1) (Real.cos θ) * Real.sin θ) * Real.cos θ := by ring
  rw [hre, hUsin] at hmul
  linarith

/-! ### Section 3: Exact $D = 7$ Intrinsic-Sphere Positivity Identity -/

/-- Exact value of $\int_{-1}^1 (1 - u^2)\, du = \frac{4}{3}$. -/
lemma integral_one_sub_sq : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) = 4 / 3 := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - u ^ 2) u := by
    intro u _
    have h := (hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 3)
    convert h using 1
    ring
  have hi : IntervalIntegrable (fun u : ℝ => 1 - u ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous fun u : ℝ => 1 - u ^ 2).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  norm_num

/-- Parity of $P_J^{(D)}(-1)^2 = 1$ (since $P_J^{(D)}(-x) = (-1)^J P_J^{(D)}(x)$). -/
lemma gegenbauerP_neg (D J : ℕ) (x : ℝ) :
    gegenbauerP D J (-x) = (-1 : ℝ) ^ J * gegenbauerP D J x := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 => simp [gegenbauerP]
    | 1 => simp [gegenbauerP]
    | k + 2 =>
      simp only [gegenbauerP]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

lemma gegenbauerP_eval_neg_one_sq {D : ℕ} (hD : 4 ≤ D) (J : ℕ) :
    (gegenbauerP D J (-1)) ^ 2 = 1 := by
  rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, gegenbauerP_neg, gegenbauerP_eval_one hD]
  rw [mul_one, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t : ℝ => b + a * t) a x := by
  have h := (hasDerivAt_const x b).add ((hasDerivAt_id' x).const_mul a)
  convert h using 1
  ring

/-- **Historic $D = 7$ Intrinsic-Sphere Addition Identity (100% Elementary Lean 4 Proof):**
For EVERY spin $J \in \mathbb{N}$ and EVERY $c \in [-1, 1]$:
$$\frac{3}{4} \int_{-1}^{1} (1 - u^2)\, P_J^{(7)}\!\big(c^2 + (1 - c^2) u\big)\, du
  = \left[P_J^{(7)}(c)\right]^2.$$ -/
theorem gegenbauer7_intrinsic_sphere_identity (J : ℕ) {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    (3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * gegenbauerP 7 J (c ^ 2 + (1 - c ^ 2) * u) =
      (gegenbauerP 7 J c) ^ 2 := by
  -- Handle boundary cases c = 1 and c = -1 directly
  by_cases hc_end : c = 1 ∨ c = -1
  · rcases hc_end with rfl | rfl
    · simp only [one_pow, sub_self, zero_mul, add_zero, gegenbauerP_eval_one (by decide : 4 ≤ 7)]
      simp only [mul_one, integral_one_sub_sq]
      norm_num
    · have hcsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [hcsq, sub_self]
      simp only [zero_mul, add_zero, gegenbauerP_eval_one (by decide : 4 ≤ 7), mul_one,
        integral_one_sub_sq, gegenbauerP_eval_neg_one_sq (by decide : 4 ≤ 7)]
      norm_num
  · push Not at hc_end
    have hc_lt1 : c < 1 := lt_of_le_of_ne hc2 hc_end.1
    have hc_gt_neg1 : -1 < c := lt_of_le_of_ne hc1 (Ne.symm hc_end.2)
    set a : ℝ := 1 - c ^ 2
    have ha_pos : 0 < a := by unfold a; nlinarith
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    set n : ℝ := (J : ℝ) + 2
    have hn_pos : 0 < n := by unfold n; positivity
    have hn_ne : n ≠ 0 := ne_of_gt hn_pos
    have hK_pos : 0 < coeffD7 J := coeffD7_pos J
    have hK_ne : coeffD7 J ≠ 0 := ne_of_gt hK_pos
    -- Step 1: Multiply integral by K_J = coeffD7 J to expose U'_{J+1}(c^2 + a u)
    set I : ℝ := ∫ u in (-1 : ℝ)..1,
        (1 - u ^ 2) * (coeffD7 J * gegenbauerP 7 J (c ^ 2 + a * u))
    have hI_scale : I = coeffD7 J *
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * gegenbauerP 7 J (c ^ 2 + a * u) := by
      unfold I
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      ring
    -- Step 2: First Integration by Parts: I = (2/a) ∫_{-1}^1 u * U_{J+1}(c^2 + a u) du
    have hIBP1 : I = (2 / a) * ∫ u in (-1 : ℝ)..1, u * chebU (J + 1) (c ^ 2 + a * u) := by
      have hu_deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
        intro u _
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1
        ring
      have hv_deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ => chebU (J + 1) (c ^ 2 + a * x) / a)
            (coeffD7 J * gegenbauerP 7 J (c ^ 2 + a * u)) u := by
        intro u _
        have hcomp := ((hasDerivAt_chebU J (c ^ 2 + a * u)).comp u (hasDerivAt_affine a (c ^ 2) u)).div_const a
        have hval : coeffD7 J * gegenbauerP 7 J (c ^ 2 + a * u) * a / a =
            coeffD7 J * gegenbauerP 7 J (c ^ 2 + a * u) := by field_simp [ha_ne]
        rw [hval] at hcomp
        exact hcomp
      have hu_int : IntervalIntegrable (fun u : ℝ => -2 * u) volume (-1) 1 :=
        (by fun_prop : Continuous fun u : ℝ => -2 * u).intervalIntegrable (-1) 1
      have hv_int : IntervalIntegrable
          (fun u : ℝ => coeffD7 J * gegenbauerP 7 J (c ^ 2 + a * u)) volume (-1) 1 := by
        have hcont : Continuous (fun u : ℝ => coeffD7 J * gegenbauerP 7 J (c ^ 2 + a * u)) :=
          continuous_const.mul ((gegenbauerP_continuous 7 J).comp
            (continuous_const.add (continuous_const.mul continuous_id)))
        exact hcont.intervalIntegrable (-1) 1
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int
      change I = _ at h1
      rw [h1]
      have hbdry : (1 - (1 : ℝ) ^ 2) * (chebU (J + 1) (c ^ 2 + a * 1) / a) -
          (1 - (-1 : ℝ) ^ 2) * (chebU (J + 1) (c ^ 2 + a * (-1)) / a) = 0 := by ring
      rw [hbdry, zero_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u _
      field_simp [ha_ne]
    -- Step 3: Second Integration by Parts on ∫_{-1}^1 u * U_{J+1}(c^2 + a u) du
    have hIBP2 : ∫ u in (-1 : ℝ)..1, u * chebU (J + 1) (c ^ 2 + a * u) =
        (1 / (n * a)) * (chebT (J + 2) 1 + chebT (J + 2) (2 * c ^ 2 - 1)) -
        (1 / (n * a)) * ∫ u in (-1 : ℝ)..1, chebT (J + 2) (c ^ 2 + a * u) := by
      have hu_deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x : ℝ => x) 1 u := by
        intro u _; exact hasDerivAt_id' u
      have hv_deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ => chebT (J + 2) (c ^ 2 + a * x) / (n * a))
            (chebU (J + 1) (c ^ 2 + a * u)) u := by
        intro u _
        have hcomp := ((hasDerivAt_chebT (J + 1) (c ^ 2 + a * u)).comp u (hasDerivAt_affine a (c ^ 2) u)).div_const (n * a)
        have hcast : ((J + 1 : ℕ) : ℝ) + 1 = n := by unfold n; push_cast; ring
        have hval : (((J + 1 : ℕ) : ℝ) + 1) * chebU (J + 1) (c ^ 2 + a * u) * a / (n * a) =
            chebU (J + 1) (c ^ 2 + a * u) := by
          rw [hcast]; field_simp [hn_ne, ha_ne]
        rw [hval] at hcomp
        exact hcomp
      have hu_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 1 :=
        continuous_const.intervalIntegrable (-1) 1
      have hv_int : IntervalIntegrable
          (fun u : ℝ => chebU (J + 1) (c ^ 2 + a * u)) volume (-1) 1 := by
        have hcont : Continuous (fun u : ℝ => chebU (J + 1) (c ^ 2 + a * u)) :=
          (chebU_continuous (J + 1)).comp (continuous_const.add (continuous_const.mul continuous_id))
        exact hcont.intervalIntegrable (-1) 1
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int
      rw [h2]
      have harg1 : c ^ 2 + a * 1 = 1 := by unfold a; ring
      have hargm1 : c ^ 2 + a * (-1) = 2 * c ^ 2 - 1 := by unfold a; ring
      rw [harg1, hargm1]
      have hint_eq : ∫ u in (-1 : ℝ)..1, 1 * (chebT (J + 2) (c ^ 2 + a * u) / (n * a)) =
          (1 / (n * a)) * ∫ u in (-1 : ℝ)..1, chebT (J + 2) (c ^ 2 + a * u) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _; ring
      rw [hint_eq]
      ring
    -- Step 4: Evaluate ∫_{-1}^1 T_{J+2}(c^2 + a u) du via the exact polynomial antiderivative
    have hIntT : ∫ u in (-1 : ℝ)..1, chebT (J + 2) (c ^ 2 + a * u) =
        ((chebT (J + 3) 1 - chebT (J + 3) (2 * c ^ 2 - 1)) / (2 * (n + 1)) -
         (chebT (J + 1) 1 - chebT (J + 1) (2 * c ^ 2 - 1)) / (2 * (n - 1))) / a := by
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt
            (fun x : ℝ =>
              (chebT (J + 3) (c ^ 2 + a * x) / (2 * ((J : ℝ) + 3)) -
               chebT (J + 1) (c ^ 2 + a * x) / (2 * ((J : ℝ) + 1))) / a)
            (chebT (J + 2) (c ^ 2 + a * u)) u := by
        intro u _
        have hcomp := ((hasDerivAt_chebT_antideriv J (c ^ 2 + a * u)).comp u (hasDerivAt_affine a (c ^ 2) u)).div_const a
        have hval : chebT (J + 2) (c ^ 2 + a * u) * a / a = chebT (J + 2) (c ^ 2 + a * u) := by
          field_simp [ha_ne]
        rw [hval] at hcomp
        exact hcomp
      have hint : IntervalIntegrable (fun u : ℝ => chebT (J + 2) (c ^ 2 + a * u)) volume (-1) 1 := by
        have hcont : Continuous (fun u : ℝ => chebT (J + 2) (c ^ 2 + a * u)) :=
          (chebT_continuous (J + 2)).comp (continuous_const.add (continuous_const.mul continuous_id))
        exact hcont.intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have harg1 : c ^ 2 + a * 1 = 1 := by unfold a; ring
      have hargm1 : c ^ 2 + a * (-1) = 2 * c ^ 2 - 1 := by unfold a; ring
      rw [harg1, hargm1]
      have hn1 : (J : ℝ) + 3 = n + 1 := by unfold n; ring
      have hnm1 : (J : ℝ) + 1 = n - 1 := by unfold n; ring
      rw [hn1, hnm1]
      ring
    -- Step 5: Substitute c = cos θ (θ = arccos c ∈ (0, π)) and close with pure trig algebra!
    set θ : ℝ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos hc1 hc2
    have hsin_sq : (Real.sin θ) ^ 2 = a := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcos] at this
      unfold a
      linarith
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro hs
      rw [hs] at hsin_sq
      linarith
    have hcos2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := by
      rw [Real.cos_two_mul, hcos]
    have hT_eval : ∀ m : ℕ, chebT m (2 * c ^ 2 - 1) = Real.cos (2 * ((m : ℝ) * θ)) := by
      intro m
      rw [← hcos2, chebT_cos]
      congr 1; ring
    have hI_val : I = (2 / a) *
        ((1 / (n * a)) * (1 + Real.cos (2 * (n * θ))) -
         (1 / (n * a ^ 2)) *
           ((1 - Real.cos (2 * ((n + 1) * θ))) / (2 * (n + 1)) -
            (1 - Real.cos (2 * ((n - 1) * θ))) / (2 * (n - 1)))) := by
      rw [hIBP1, hIBP2, hIntT]
      rw [chebT_eval_one, chebT_eval_one, chebT_eval_one, hT_eval, hT_eval, hT_eval]
      have hc2' : ((J + 2 : ℕ) : ℝ) = n := by unfold n; push_cast; ring
      have hc3' : ((J + 3 : ℕ) : ℝ) = n + 1 := by unfold n; push_cast; ring
      have hc1' : ((J + 1 : ℕ) : ℝ) = n - 1 := by unfold n; push_cast; ring
      rw [hc2', hc3', hc1']
      ring
    -- Rewrite cos(2α) = 1 - 2 sin^2(α) and 1 + cos(2α) = 2 cos^2(α)!
    have h1p : 1 + Real.cos (2 * (n * θ)) = 2 * (Real.cos (n * θ)) ^ 2 := by
      rw [Real.cos_two_mul]; ring
    have h1m_p : 1 - Real.cos (2 * ((n + 1) * θ)) = 2 * (Real.sin ((n + 1) * θ)) ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq ((n + 1) * θ)]
    have h1m_m : 1 - Real.cos (2 * ((n - 1) * θ)) = 2 * (Real.sin ((n - 1) * θ)) ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq ((n - 1) * θ)]
    have hsin_p : Real.sin ((n + 1) * θ) =
        Real.sin (n * θ) * Real.cos θ + Real.cos (n * θ) * Real.sin θ := by
      rw [show (n + 1) * θ = n * θ + θ by ring, Real.sin_add]
    have hsin_m : Real.sin ((n - 1) * θ) =
        Real.sin (n * θ) * Real.cos θ - Real.cos (n * θ) * Real.sin θ := by
      rw [show (n - 1) * θ = n * θ - θ by ring, Real.sin_sub]
    have htrig_P7 := coeffD7_mul_P7_cos_mul_sin_cube J θ
    rw [hcos] at htrig_P7
    -- Show (3/4) * coeffD7 J * I * sin^6 θ = (coeffD7 J * P_7(c) * sin^3 θ)^2!
    have hmain_num :
        (3 / 4 : ℝ) * coeffD7 J * I * (Real.sin θ) ^ 6 =
          (coeffD7 J * gegenbauerP 7 J c * (Real.sin θ) ^ 3) ^ 2 := by
      rw [htrig_P7, hI_val, h1p, h1m_p, h1m_m, hsin_p, hsin_m]
      have hK_eq : coeffD7 J = ((J : ℝ) + 1) * ((J : ℝ) + 2) * ((J : ℝ) + 3) / 3 := rfl
      have ha_eq : a = (Real.sin θ) ^ 2 := hsin_sq.symm
      rw [hK_eq, ha_eq]
      have hn_eq : n = (J : ℝ) + 2 := rfl
      have hnp1 : n + 1 = (J : ℝ) + 3 := by rw [hn_eq]; ring
      have hnm1 : n - 1 = (J : ℝ) + 1 := by rw [hn_eq]; ring
      rw [hnp1, hnm1, hn_eq, hcos]
      field_simp
      ring
    -- Divide out (coeffD7 J)^2 * (sin θ)^6 > 0!
    have hsin6_ne : (Real.sin θ) ^ 6 ≠ 0 := pow_ne_zero 6 hsin_ne
    have hK2_ne : (coeffD7 J) ^ 2 ≠ 0 := pow_ne_zero 2 hK_ne
    have hfinal :
        (coeffD7 J) ^ 2 * (Real.sin θ) ^ 6 *
          ((3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1,
            (1 - u ^ 2) * gegenbauerP 7 J (c ^ 2 + (1 - c ^ 2) * u)) =
        (coeffD7 J) ^ 2 * (Real.sin θ) ^ 6 * (gegenbauerP 7 J c) ^ 2 := by
      calc (coeffD7 J) ^ 2 * (Real.sin θ) ^ 6 *
            ((3 / 4 : ℝ) * ∫ u in (-1 : ℝ)..1,
              (1 - u ^ 2) * gegenbauerP 7 J (c ^ 2 + (1 - c ^ 2) * u))
          = (3 / 4 : ℝ) * coeffD7 J * I * (Real.sin θ) ^ 6 := by
            rw [hI_scale]; ring
        _ = (coeffD7 J * gegenbauerP 7 J c * (Real.sin θ) ^ 3) ^ 2 := hmain_num
        _ = (coeffD7 J) ^ 2 * (Real.sin θ) ^ 6 * (gegenbauerP 7 J c) ^ 2 := by ring
    exact mul_left_cancel₀ (mul_ne_zero hK2_ne hsin6_ne) hfinal

/-! ### Section 4: Change of Variables to $p \in [0, a]$ and $(2 - z p^2)$ Positivity in $D = 7$ -/

/-- **Exact $D = 7$ Shell Integral Identity**:
For every spin $J \in \mathbb{N}$, radius $a > 0$, and $z \ge 0$ with $z a^2 \le 1$:
$$\int_0^a \frac{4 p^3}{a^4}\!\left(1 - \frac{p^2}{a^2}\right) P_J^{(7)}(1 - 2 z p^2)\, dp
  = \frac{1}{3} \left[P_J^{(7)}\!\big(\sqrt{1 - z a^2}\big)\right]^2 \ge 0.$$ -/
theorem gegenbauer7_shell_integral_eq (J : ℕ) {a z : ℝ}
    (ha : 0 < a) (hz0 : 0 ≤ z) (hza : z * a ^ 2 ≤ 1) :
    ∫ p in (0 : ℝ)..a,
      (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 J (1 - 2 * z * p ^ 2) =
      (1 / 3 : ℝ) * (gegenbauerP 7 J (Real.sqrt (1 - z * a ^ 2))) ^ 2 := by
  set c : ℝ := Real.sqrt (1 - z * a ^ 2)
  have h1mza : 0 ≤ 1 - z * a ^ 2 := by linarith
  have hc_sq : c ^ 2 = 1 - z * a ^ 2 := Real.sq_sqrt h1mza
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_le1 : c ≤ 1 := by
    have h1 : 1 - z * a ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    calc c = Real.sqrt (1 - z * a ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have hid := gegenbauer7_intrinsic_sphere_identity J (by linarith : -1 ≤ c) hc_le1
  -- Change of variables u = g(p) = 1 - 2 p^2 / a^2 on [0, a]
  set g : ℝ → ℝ := fun p => 1 - 2 * p ^ 2 / a ^ 2
  set g' : ℝ → ℝ := fun p => -4 * p / a ^ 2
  set f : ℝ → ℝ := fun u => (1 - u ^ 2) * gegenbauerP 7 J (c ^ 2 + (1 - c ^ 2) * u)
  have hg_deriv : ∀ p ∈ Set.uIcc (0 : ℝ) a, HasDerivAt g (g' p) p := by
    intro p _
    unfold g g'
    have h1 := ((hasDerivAt_pow 2 p).const_mul 2).div_const (a ^ 2)
    convert (hasDerivAt_const p (1 : ℝ)).sub h1 using 1
    ring
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 a) := by
    unfold g'; fun_prop
  have hf_cont : Continuous f := by
    unfold f
    exact (continuous_const.sub (continuous_pow 2)).mul
      ((gegenbauerP_continuous 7 J).comp
        (continuous_const.add (continuous_const.mul continuous_id)))
  have hsub := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont.continuousOn
  have hg0 : g 0 = 1 := by unfold g; ring
  have hga : g a = -1 := by
    unfold g
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
    field_simp [ha2]; ring
  rw [hg0, hga, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  -- Simplify f(g(p)) * g'(p) = -4 * (4 p^3 / a^4) * (1 - p^2 / a^2) * P_J^(7)(1 - 2 z p^2)
  have hpoint : ∀ p : ℝ,
      g' p * f (g p) =
        -4 * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 J (1 - 2 * z * p ^ 2)) := by
    intro p
    unfold f g g'
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
    have harg : c ^ 2 + (1 - c ^ 2) * (1 - 2 * p ^ 2 / a ^ 2) = 1 - 2 * z * p ^ 2 := by
      rw [hc_sq]
      field_simp [ha2]
      ring
    rw [harg]
    field_simp [ha2]
    ring
  have hsub_eq : ∫ x in (0 : ℝ)..a, (f ∘ g) x * g' x =
      ∫ p in (0 : ℝ)..a,
        -4 * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 J (1 - 2 * z * p ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [Function.comp_def]
    rw [mul_comm, hpoint p]
  rw [hsub_eq, intervalIntegral.integral_const_mul] at hsub
  linarith

lemma gegenbauer7_shell_nonneg (J : ℕ) {a z : ℝ}
    (ha : 0 < a) (hz0 : 0 ≤ z) (hza : z * a ^ 2 ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..a,
      (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 J (1 - 2 * z * p ^ 2) := by
  rw [gegenbauer7_shell_integral_eq J ha hz0 hza]
  positivity

/-- Exact 3-term multiplication recurrence for $x P_J^{(D)}(x)$ ($D \ge 4$, $J \ge 1$):
$$x P_J^{(D)}(x) = \frac{J + D - 3}{2 J + D - 3} P_{J+1}^{(D)}(x)
                 + \frac{J}{2 J + D - 3} P_{J-1}^{(D)}(x).$$ -/
lemma x_mul_gegenbauerP_succ {D : ℕ} (hD : 4 ≤ D) (J : ℕ) (x : ℝ) :
    x * gegenbauerP D (J + 1) x =
      (((J : ℝ) + 1 + (D : ℝ) - 3) / (2 * ((J : ℝ) + 1) + (D : ℝ) - 3)) * gegenbauerP D (J + 2) x +
      (((J : ℝ) + 1) / (2 * ((J : ℝ) + 1) + (D : ℝ) - 3)) * gegenbauerP D J x := by
  have hrec : gegenbauerP D (J + 2) x =
      ((2 * ((J : ℝ) + 1) + (D : ℝ) - 3) * x * gegenbauerP D (J + 1) x
        - ((J : ℝ) + 1) * gegenbauerP D J x) / (((J : ℝ) + 1) + (D : ℝ) - 3) := rfl
  have hD3 : (0 : ℝ) < (D : ℝ) - 3 := dim_sub_three_pos hD
  have hden1 : ((J : ℝ) + 1) + (D : ℝ) - 3 ≠ 0 := by
    have : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J; linarith
  have hden2 : 2 * ((J : ℝ) + 1) + (D : ℝ) - 3 ≠ 0 := by
    have : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J; linarith
  rw [hrec]
  have h1 : (((J : ℝ) + 1 + (D : ℝ) - 3) / (2 * ((J : ℝ) + 1) + (D : ℝ) - 3)) *
      (((2 * ((J : ℝ) + 1) + (D : ℝ) - 3) * x * gegenbauerP D (J + 1) x
        - ((J : ℝ) + 1) * gegenbauerP D J x) / (((J : ℝ) + 1) + (D : ℝ) - 3)) =
      ((2 * ((J : ℝ) + 1) + (D : ℝ) - 3) * x * gegenbauerP D (J + 1) x
        - ((J : ℝ) + 1) * gegenbauerP D J x) / (2 * ((J : ℝ) + 1) + (D : ℝ) - 3) := by
    field_simp [hden1, hden2]
  rw [h1]
  field_simp [hden2]
  ring

/-- **Exact $D = 7$ Gravitational Shell Positivity** (ALL spins $J \in \mathbb{N}$):
$$\int_0^a \frac{4 p^3}{a^4}\!\left(1 - \frac{p^2}{a^2}\right) (2 - z p^2)\, P_J^{(7)}(1 - 2 z p^2)\, dp \ge 0.$$ -/
theorem gegenbauer7_shell_grav_nonneg (J : ℕ) {a z : ℝ}
    (ha : 0 < a) (hz0 : 0 ≤ z) (hza : z * a ^ 2 ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..a,
      (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * (2 - z * p ^ 2) *
        gegenbauerP 7 J (1 - 2 * z * p ^ 2) := by
  have hint_shell : ∀ m : ℕ, IntervalIntegrable
      (fun p : ℝ => (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 m (1 - 2 * z * p ^ 2))
      volume 0 a := by
    intro m
    have hcont : Continuous (fun p : ℝ =>
        (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 m (1 - 2 * z * p ^ 2)) := by
      have hP : Continuous (fun p : ℝ => gegenbauerP 7 m (1 - 2 * z * p ^ 2)) :=
        (gegenbauerP_continuous 7 m).comp (by fun_prop)
      fun_prop
    exact hcont.intervalIntegrable 0 a
  cases J with
  | zero =>
    have hdecomp : ∀ p : ℝ,
        (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * (2 - z * p ^ 2) *
          gegenbauerP 7 0 (1 - 2 * z * p ^ 2) =
        (3 / 2 : ℝ) * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 0 (1 - 2 * z * p ^ 2)) +
        (1 / 2 : ℝ) * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 1 (1 - 2 * z * p ^ 2)) := by
      intro p; simp [gegenbauerP]; ring
    simp_rw [hdecomp]
    rw [intervalIntegral.integral_add ((hint_shell 0).const_mul _) ((hint_shell 1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0 := gegenbauer7_shell_nonneg 0 ha hz0 hza
    have h1 := gegenbauer7_shell_nonneg 1 ha hz0 hza
    linarith
  | succ k =>
    set α : ℝ := (((k : ℝ) + 1 + (7 : ℝ) - 3) / (2 * ((k : ℝ) + 1) + (7 : ℝ) - 3))
    set β : ℝ := (((k : ℝ) + 1) / (2 * ((k : ℝ) + 1) + (7 : ℝ) - 3))
    have hα : 0 ≤ α := by
      unfold α; apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hβ : 0 ≤ β := by
      unfold β; apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdecomp : ∀ p : ℝ,
        (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * (2 - z * p ^ 2) *
          gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2) =
        (3 / 2 : ℝ) * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2)) +
        ((α / 2) * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 (k + 2) (1 - 2 * z * p ^ 2)) +
         (β / 2) * ((4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP 7 k (1 - 2 * z * p ^ 2))) := by
      intro p
      have hrec := x_mul_gegenbauerP_succ (by decide : 4 ≤ 7) k (1 - 2 * z * p ^ 2)
      have h2z : 2 - z * p ^ 2 = (3 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - 2 * z * p ^ 2) := by ring
      have hlin : (2 - z * p ^ 2) * gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2) =
          (3 / 2 : ℝ) * gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2) +
          (α / 2) * gegenbauerP 7 (k + 2) (1 - 2 * z * p ^ 2) +
          (β / 2) * gegenbauerP 7 k (1 - 2 * z * p ^ 2) := by
        rw [h2z]
        have : ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - 2 * z * p ^ 2)) *
            gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2) =
            (3 / 2 : ℝ) * gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2) +
            (1 / 2 : ℝ) * ((1 - 2 * z * p ^ 2) * gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2)) := by ring
        rw [this, hrec]
        unfold α β
        ring
      calc (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * (2 - z * p ^ 2) *
              gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2)
          = (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) *
              ((2 - z * p ^ 2) * gegenbauerP 7 (k + 1) (1 - 2 * z * p ^ 2)) := by ring
        _ = _ := by rw [hlin]; ring
    simp_rw [hdecomp]
    rw [intervalIntegral.integral_add ((hint_shell (k + 1)).const_mul _)
          (((hint_shell (k + 2)).const_mul _).add ((hint_shell k).const_mul _)),
        intervalIntegral.integral_add ((hint_shell (k + 2)).const_mul _) ((hint_shell k).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have h1 := gegenbauer7_shell_nonneg (k + 1) ha hz0 hza
    have h2 := gegenbauer7_shell_nonneg (k + 2) ha hz0 hza
    have h0 := gegenbauer7_shell_nonneg k ha hz0 hza
    nlinarith

/-! ### Section 5: Exact All-Dimension Positive Gegenbauer Connection Formula ($D \to D+1$)

We prove directly by induction on $J$ from the three-term recurrence that for **every** $D \ge 4$
and **every** spin $J \in \mathbb{N}$:
$$P_J^{(D+1)}(x) = \sum_{k=0}^{\lfloor J/2 \rfloor} \alpha_{J,k}^{(D)}\, P_{J-2k}^{(D)}(x),
  \qquad \alpha_{J,k}^{(D)} > 0.$$
By induction on $D$, this yields **unconditional dimension-restriction positivity** from $D = 7$
to **ALL** $D \ge 7$ (including $D = 8, 9, 10, \dots$)!
-/

/-- Rising factorial (Pochhammer symbol) $(a)_n = \prod_{i=0}^{n-1} (a + i)$. -/
def pochR (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochR a n * (a + (n : ℝ))

lemma pochR_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < pochR a n := by
  induction n with
  | zero => simp [pochR]
  | succ n ih =>
    simp only [pochR]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma pochR_succ (a : ℝ) (n : ℕ) : pochR a (n + 1) = pochR a n * (a + (n : ℝ)) := rfl

/-- Exact normalized Gegenbauer connection coefficient $\alpha_{J,k}^{(D)}$ for $D \to D + 1$
($\lambda = \frac{D-3}{2}$, $\mu = \frac{D-2}{2} = \lambda + \frac{1}{2}$). -/
def connCoeff (D J k : ℕ) : ℝ :=
  if 2 * k ≤ J then
    let lam : ℝ := ((D : ℝ) - 3) / 2
    let mu : ℝ := ((D : ℝ) - 2) / 2
    let m : ℕ := J - 2 * k
    (((m : ℝ) + lam) * pochR (1 / 2) k * pochR mu (J - k) /
      ((Nat.factorial k : ℝ) * pochR lam (J - k + 1))) *
      (pochR ((D : ℝ) - 3) m / (Nat.factorial m : ℝ)) /
      (pochR ((D : ℝ) - 2) J / (Nat.factorial J : ℝ))
  else 0

lemma connCoeff_pos {D : ℕ} (hD : 4 ≤ D) {J k : ℕ} (hk : 2 * k ≤ J) :
    0 < connCoeff D J k := by
  unfold connCoeff
  simp only [hk, ↓reduceIte]
  have hD3 : 0 < (D : ℝ) - 3 := dim_sub_three_pos hD
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hlam : 0 < ((D : ℝ) - 3) / 2 := by linarith
  have hmu : 0 < ((D : ℝ) - 2) / 2 := by linarith
  have h1 : 0 < ((J - 2 * k : ℕ) : ℝ) + ((D : ℝ) - 3) / 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (J - 2 * k)]
  have h2 : 0 < pochR (1 / 2) k := pochR_pos (by norm_num) k
  have h3 : 0 < pochR (((D : ℝ) - 2) / 2) (J - k) := pochR_pos hmu _
  have h4 : 0 < (Nat.factorial k : ℝ) := by positivity
  have h5 : 0 < pochR (((D : ℝ) - 3) / 2) (J - k + 1) := pochR_pos hlam _
  have h6 : 0 < pochR ((D : ℝ) - 3) (J - 2 * k) := pochR_pos hD3 _
  have h7 : 0 < (Nat.factorial (J - 2 * k) : ℝ) := by positivity
  have h8 : 0 < pochR ((D : ℝ) - 2) J := pochR_pos hD2 _
  have h9 : 0 < (Nat.factorial J : ℝ) := by positivity
  positivity

lemma connCoeff_nonneg {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) : 0 ≤ connCoeff D J k := by
  by_cases hk : 2 * k ≤ J
  · exact le_of_lt (connCoeff_pos hD hk)
  · simp [connCoeff, hk]

/-- Exact ratio $\alpha_{J+2, k}^{(D)} / \alpha_{J+1, k}^{(D)}$ for $2k \le J + 1$. -/
lemma connCoeff_ratio_J {D : ℕ} (hD : 4 ≤ D) {J k : ℕ} (hk : 2 * k ≤ J + 1) :
    connCoeff D (J + 2) k = connCoeff D (J + 1) k *
      (((2 * ((J + 1 - 2 * k : ℕ) : ℝ) + (D : ℝ) - 1) /
        (2 * ((J + 1 - 2 * k : ℕ) : ℝ) + (D : ℝ) - 3)) *
       ((2 * ((J + 1 - k : ℕ) : ℝ) + (D : ℝ) - 2) /
        (2 * ((J + 1 - k : ℕ) : ℝ) + (D : ℝ) - 1)) *
       ((((J + 1 - 2 * k : ℕ) : ℝ) + (D : ℝ) - 3) / (((J + 1 - 2 * k : ℕ) : ℝ) + 1)) *
       (((J : ℝ) + 2) / ((J : ℝ) + (D : ℝ) - 1))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hk2 : 2 * k ≤ J + 2 := by omega
  unfold connCoeff
  simp only [hk, hk2, ↓reduceIte]
  set m : ℕ := J + 1 - 2 * k
  set r : ℕ := J + 1 - k
  have hm2 : J + 2 - 2 * k = m + 1 := by omega
  have hr2 : J + 2 - k = r + 1 := by omega
  rw [hm2, hr2]
  have hD3 : ((d + 4 : ℕ) : ℝ) - 3 = (d : ℝ) + 1 := by push_cast; ring
  have hD2 : ((d + 4 : ℕ) : ℝ) - 2 = (d : ℝ) + 2 := by push_cast; ring
  have hD1 : ((d + 4 : ℕ) : ℝ) - 1 = (d : ℝ) + 3 := by push_cast; ring
  rw [pochR_succ ((((d + 4 : ℕ) : ℝ) - 2) / 2) r,
      pochR_succ ((((d + 4 : ℕ) : ℝ) - 3) / 2) (r + 1),
      pochR_succ (((d + 4 : ℕ) : ℝ) - 3) m,
      pochR_succ (((d + 4 : ℕ) : ℝ) - 2) (J + 1),
      Nat.factorial_succ m, Nat.factorial_succ (J + 1)]
  rw [hD3, hD2]
  have hne1 : pochR (1 / 2) k ≠ 0 := ne_of_gt (pochR_pos (by norm_num) k)
  have hne2 : pochR (((d : ℝ) + 2) / 2) r ≠ 0 := ne_of_gt (pochR_pos (by positivity) r)
  have hne3 : pochR (((d : ℝ) + 1) / 2) (r + 1) ≠ 0 := ne_of_gt (pochR_pos (by positivity) (r + 1))
  have hne4 : pochR ((d : ℝ) + 1) m ≠ 0 := ne_of_gt (pochR_pos (by positivity) m)
  have hne5 : pochR ((d : ℝ) + 2) (J + 1) ≠ 0 := ne_of_gt (pochR_pos (by positivity) (J + 1))
  set P1 := pochR (1 / 2) k
  set P2 := pochR (((d : ℝ) + 2) / 2) r
  set P3 := pochR (((d : ℝ) + 1) / 2) (r + 1)
  set P4 := pochR ((d : ℝ) + 1) m
  set P5 := pochR ((d : ℝ) + 2) (J + 1)
  have h1 : 2 * (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + (d : ℝ) + 3 := by push_cast; ring
  have h2 : 2 * (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 3 = 2 * (m : ℝ) + (d : ℝ) + 1 := by push_cast; ring
  have h3 : 2 * (r : ℝ) + ((d + 4 : ℕ) : ℝ) - 2 = 2 * (r : ℝ) + (d : ℝ) + 2 := by push_cast; ring
  have h4 : 2 * (r : ℝ) + ((d + 4 : ℕ) : ℝ) - 1 = 2 * (r : ℝ) + (d : ℝ) + 3 := by push_cast; ring
  have h5 : (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 3 = (m : ℝ) + (d : ℝ) + 1 := by push_cast; ring
  have h6 : (J : ℝ) + ((d + 4 : ℕ) : ℝ) - 1 = (J : ℝ) + (d : ℝ) + 3 := by push_cast; ring
  rw [h1, h2, h3, h4, h5, h6]
  push_cast
  field_simp
  ring

/-- Exact ratio $\alpha_{J+1, k}^{(D)} / \alpha_{J+1, k+1}^{(D)}$ for $2(k+1) \le J + 1$. -/
lemma connCoeff_ratio_k {D : ℕ} (hD : 4 ≤ D) {J k : ℕ} (hk : 2 * (k + 1) ≤ J + 1) :
    connCoeff D (J + 1) k = connCoeff D (J + 1) (k + 1) *
      (((2 * ((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) + 1) /
        (2 * ((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) - 3)) *
       ((2 * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 1)) *
       ((2 * ((J + 1 - (k + 1) : ℕ) : ℝ) + (D : ℝ) - 2) /
        (2 * ((J + 1 - (k + 1) : ℕ) : ℝ) + (D : ℝ) - 1)) *
       ((((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) - 3) *
        (((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) - 2) /
        ((((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + 1) * (((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + 2)))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hk0 : 2 * k ≤ J + 1 := by omega
  unfold connCoeff
  simp only [hk, hk0, ↓reduceIte]
  set m : ℕ := J + 1 - 2 * (k + 1)
  set r : ℕ := J + 1 - (k + 1)
  have hm0 : J + 1 - 2 * k = m + 2 := by omega
  have hr0 : J + 1 - k = r + 1 := by omega
  rw [hm0, hr0]
  have hD3 : ((d + 4 : ℕ) : ℝ) - 3 = (d : ℝ) + 1 := by push_cast; ring
  have hD2 : ((d + 4 : ℕ) : ℝ) - 2 = (d : ℝ) + 2 := by push_cast; ring
  rw [pochR_succ (1 / 2) k,
      pochR_succ ((((d + 4 : ℕ) : ℝ) - 2) / 2) r,
      pochR_succ ((((d + 4 : ℕ) : ℝ) - 3) / 2) (r + 1),
      pochR_succ (((d + 4 : ℕ) : ℝ) - 3) (m + 1),
      pochR_succ (((d + 4 : ℕ) : ℝ) - 3) m,
      Nat.factorial_succ k, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  rw [hD3, hD2]
  have hne1 : pochR (1 / 2) k ≠ 0 := ne_of_gt (pochR_pos (by norm_num) k)
  have hne2 : pochR (((d : ℝ) + 2) / 2) r ≠ 0 := ne_of_gt (pochR_pos (by positivity) r)
  have hne3 : pochR (((d : ℝ) + 1) / 2) (r + 1) ≠ 0 := ne_of_gt (pochR_pos (by positivity) (r + 1))
  have hne4 : pochR ((d : ℝ) + 1) m ≠ 0 := ne_of_gt (pochR_pos (by positivity) m)
  have hne5 : pochR ((d : ℝ) + 2) (J + 1) ≠ 0 := ne_of_gt (pochR_pos (by positivity) (J + 1))
  set P1 := pochR (1 / 2) k
  set P2 := pochR (((d : ℝ) + 2) / 2) r
  set P3 := pochR (((d : ℝ) + 1) / 2) (r + 1)
  set P4 := pochR ((d : ℝ) + 1) m
  set P5 := pochR ((d : ℝ) + 2) (J + 1)
  have h1 : 2 * (m : ℝ) + ((d + 4 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + (d : ℝ) + 5 := by push_cast; ring
  have h2 : 2 * (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 3 = 2 * (m : ℝ) + (d : ℝ) + 1 := by push_cast; ring
  have h3 : 2 * (r : ℝ) + ((d + 4 : ℕ) : ℝ) - 2 = 2 * (r : ℝ) + (d : ℝ) + 2 := by push_cast; ring
  have h4 : 2 * (r : ℝ) + ((d + 4 : ℕ) : ℝ) - 1 = 2 * (r : ℝ) + (d : ℝ) + 3 := by push_cast; ring
  have h5 : (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 3 = (m : ℝ) + (d : ℝ) + 1 := by push_cast; ring
  have h6 : (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 2 = (m : ℝ) + (d : ℝ) + 2 := by push_cast; ring
  rw [h1, h2, h3, h4, h5, h6]
  push_cast
  field_simp
  ring

/-- Exact ratio $\alpha_{J, k}^{(D)} / \alpha_{J+1, k+1}^{(D)}$ for $2(k+1) \le J + 1$. -/
lemma connCoeff_ratio_Jk {D : ℕ} (hD : 4 ≤ D) {J k : ℕ} (hk : 2 * (k + 1) ≤ J + 1) :
    connCoeff D J k = connCoeff D (J + 1) (k + 1) *
      (((2 * ((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) - 1) /
        (2 * ((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) - 3)) *
       ((2 * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 1)) *
       ((((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + (D : ℝ) - 3) /
        (((J + 1 - 2 * (k + 1) : ℕ) : ℝ) + 1)) *
       (((J : ℝ) + (D : ℝ) - 2) / ((J : ℝ) + 1))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hk0 : 2 * k ≤ J := by omega
  unfold connCoeff
  simp only [hk, hk0, ↓reduceIte]
  set m : ℕ := J + 1 - 2 * (k + 1)
  set r : ℕ := J + 1 - (k + 1)
  have hm0 : J - 2 * k = m + 1 := by omega
  have hr0 : J - k = r := by omega
  rw [hm0, hr0]
  have hD3 : ((d + 4 : ℕ) : ℝ) - 3 = (d : ℝ) + 1 := by push_cast; ring
  have hD2 : ((d + 4 : ℕ) : ℝ) - 2 = (d : ℝ) + 2 := by push_cast; ring
  rw [pochR_succ (1 / 2) k,
      pochR_succ (((d + 4 : ℕ) : ℝ) - 3) m,
      pochR_succ (((d + 4 : ℕ) : ℝ) - 2) J,
      Nat.factorial_succ k, Nat.factorial_succ m, Nat.factorial_succ J]
  rw [hD3, hD2]
  have hne1 : pochR (1 / 2) k ≠ 0 := ne_of_gt (pochR_pos (by norm_num) k)
  have hne2 : pochR (((d : ℝ) + 2) / 2) r ≠ 0 := ne_of_gt (pochR_pos (by positivity) r)
  have hne3 : pochR (((d : ℝ) + 1) / 2) (r + 1) ≠ 0 := ne_of_gt (pochR_pos (by positivity) (r + 1))
  have hne4 : pochR ((d : ℝ) + 1) m ≠ 0 := ne_of_gt (pochR_pos (by positivity) m)
  have hne5 : pochR ((d : ℝ) + 2) J ≠ 0 := ne_of_gt (pochR_pos (by positivity) J)
  set P1 := pochR (1 / 2) k
  set P2 := pochR (((d : ℝ) + 2) / 2) r
  set P3 := pochR (((d : ℝ) + 1) / 2) (r + 1)
  set P4 := pochR ((d : ℝ) + 1) m
  set P5 := pochR ((d : ℝ) + 2) J
  have h1 : 2 * (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + (d : ℝ) + 3 := by push_cast; ring
  have h2 : 2 * (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 3 = 2 * (m : ℝ) + (d : ℝ) + 1 := by push_cast; ring
  have h3 : (m : ℝ) + ((d + 4 : ℕ) : ℝ) - 3 = (m : ℝ) + (d : ℝ) + 1 := by push_cast; ring
  have h4 : (J : ℝ) + ((d + 4 : ℕ) : ℝ) - 2 = (J : ℝ) + (d : ℝ) + 2 := by push_cast; ring
  rw [h1, h2, h3, h4]
  push_cast
  field_simp
  ring

/-- Boundary case for even $J = 2r$: exact recurrence at the top index $k = r + 1$. -/
lemma connCoeff_boundary_even {D : ℕ} (hD : 4 ≤ D) (r : ℕ) :
    connCoeff D (2 * r + 2) (r + 1) =
      ((2 * ((2 * r : ℕ) : ℝ) + (D : ℝ)) / (((2 * r : ℕ) : ℝ) + (D : ℝ) - 1)) *
        (connCoeff D (2 * r + 1) r * (1 / ((D : ℝ) - 1))) -
      ((((2 * r : ℕ) : ℝ) + 1) / (((2 * r : ℕ) : ℝ) + (D : ℝ) - 1)) *
        connCoeff D (2 * r) r := by
  have hk0 : 2 * r ≤ 2 * r := le_rfl
  have hk1 : 2 * r ≤ 2 * r + 1 := by omega
  have hk2 : 2 * (r + 1) ≤ 2 * r + 2 := by omega
  unfold connCoeff
  simp only [hk0, hk1, hk2, ↓reduceIte]
  have hm0 : 2 * r - 2 * r = 0 := by omega
  have hm1 : 2 * r + 1 - 2 * r = 1 := by omega
  have hm2 : 2 * r + 2 - 2 * (r + 1) = 0 := by omega
  have hr0 : 2 * r - r = r := by omega
  have hr1 : 2 * r + 1 - r = r + 1 := by omega
  have hr2 : 2 * r + 2 - (r + 1) = r + 1 := by omega
  rw [hm0, hm1, hm2, hr0, hr1, hr2]
  have hD3 : 0 < (D : ℝ) - 3 := dim_sub_three_pos hD
  have hD2 : 0 < (D : ℝ) - 2 := dim_sub_two_pos hD
  have hlam : 0 < ((D : ℝ) - 3) / 2 := by linarith
  have hmu : 0 < ((D : ℝ) - 2) / 2 := by linarith
  rw [pochR_succ (1 / 2) r, pochR_succ (((D : ℝ) - 2) / 2) r,
      pochR_succ (((D : ℝ) - 3) / 2) (r + 1),
      pochR_succ ((D : ℝ) - 2) (2 * r + 1), pochR_succ ((D : ℝ) - 2) (2 * r),
      Nat.factorial_succ r, Nat.factorial_succ (2 * r + 1), Nat.factorial_succ (2 * r)]
  have hpoch0 : ∀ a : ℝ, pochR a 0 = 1 := fun _ => rfl
  have hpoch1 : ∀ a : ℝ, pochR a 1 = a := fun a => by simp [pochR]
  rw [hpoch0, hpoch1, Nat.factorial_zero, Nat.factorial_one]
  push_cast
  have hne1 : pochR (1 / 2) r ≠ 0 := ne_of_gt (pochR_pos (by norm_num) r)
  have hne2 : pochR (((D : ℝ) - 2) / 2) r ≠ 0 := ne_of_gt (pochR_pos hmu r)
  have hne3 : pochR (((D : ℝ) - 3) / 2) (r + 1) ≠ 0 := ne_of_gt (pochR_pos hlam (r + 1))
  have hne4 : pochR ((D : ℝ) - 2) (2 * r) ≠ 0 := ne_of_gt (pochR_pos hD2 (2 * r))
  have hfr : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  have hf2r : (Nat.factorial (2 * r) : ℝ) ≠ 0 := by positivity
  have hD1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hD3_ne : (D : ℝ) - 3 ≠ 0 := ne_of_gt hD3
  have hlam_r : ((D : ℝ) - 3) / 2 + ((r : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have h2rD2 : (D : ℝ) - 2 + 2 * (r : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h2rD1 : (D : ℝ) - 2 + (2 * (r : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h2rD1' : 2 * (r : ℝ) + (D : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  field_simp [hne1, hne2, hne3, hne4, hfr, hf2r, hD1, hD3_ne, hlam_r, hr1_ne, h2rD2, h2rD1, h2rD1']
  ring

/-- Interior recurrence for $\alpha_{J+2, k}^{(D)}$ matching the 3-term recurrence of $P_J^{(D+1)}$. -/
lemma connCoeff_recurrence_step {D : ℕ} (hD : 4 ≤ D) (J k : ℕ) (hk : 2 * k ≤ J + 2) :
    let A : ℝ := (2 * ((J : ℝ) + 1) + (D : ℝ) - 2) / (((J : ℝ) + 1) + (D : ℝ) - 2)
    let B : ℝ := ((J : ℝ) + 1) / (((J : ℝ) + 1) + (D : ℝ) - 2)
    let u : ℕ → ℝ := fun m => if m = 0 then 1 else ((m : ℝ) + (D : ℝ) - 3) / (2 * (m : ℝ) + (D : ℝ) - 3)
    let d : ℕ → ℝ := fun m => if m = 0 then 0 else (m : ℝ) / (2 * (m : ℝ) + (D : ℝ) - 3)
    connCoeff D (J + 2) k =
      A * ((if 2 * k ≤ J + 1 then connCoeff D (J + 1) k * u (J + 1 - 2 * k) else 0) +
           (if 1 ≤ k then connCoeff D (J + 1) (k - 1) * d (J + 3 - 2 * k) else 0)) -
      B * (if 1 ≤ k then connCoeff D J (k - 1) else 0) := by
  dsimp only
  have hD3 : 0 < (D : ℝ) - 3 := dim_sub_three_pos hD
  have hJD1 : ((J : ℝ) + 1) + (D : ℝ) - 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) J]
  cases k with
  | zero =>
    have hk0 : 2 * 0 ≤ J + 1 := by omega
    have hnot1 : ¬ (1 ≤ 0) := by omega
    simp only [hnot1, ↓reduceIte, add_zero, mul_zero, sub_zero, Nat.sub_zero]
    rw [connCoeff_ratio_J hD hk0]
    simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h2JD : 2 * ((J : ℝ) + 1) + (D : ℝ) - 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) J]
    have h2JD1 : 2 * ((J : ℝ) + 1) + (D : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) J]
    have hJD1' : (J : ℝ) + (D : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) J]
    push_cast
    field_simp
    ring
  | succ k' =>
    have h1le : 1 ≤ k' + 1 := by omega
    simp only [h1le, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk_in : 2 * (k' + 1) ≤ J + 1
    · -- Interior case: 2*(k'+1) ≤ J + 1
      simp only [hk_in, ↓reduceIte]
      rw [connCoeff_ratio_J hD hk_in, connCoeff_ratio_k hD hk_in, connCoeff_ratio_Jk hD hk_in]
      set m : ℕ := J + 1 - 2 * (k' + 1)
      set r : ℕ := J + 1 - (k' + 1)
      have hm_plus2 : J + 3 - 2 * (k' + 1) = m + 2 := by omega
      rw [hm_plus2]
      have hne_m2 : m + 2 ≠ 0 := by omega
      simp only [hne_m2, ↓reduceIte]
      have h2m3 : 2 * (m : ℝ) + (D : ℝ) - 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h2m1 : 2 * ((m + 2 : ℕ) : ℝ) + (D : ℝ) - 3 ≠ 0 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have h2r1 : 2 * (r : ℝ) + (D : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have h2k1 : 2 * (k' : ℝ) + 1 ≠ 0 := by positivity
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
      have hJD1' : (J : ℝ) + (D : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) J]
      have hr_rel : (r : ℝ) = (m : ℝ) + (k' : ℝ) + 1 := by
        have : r = m + k' + 1 := by omega
        exact_mod_cast this
      have hJ_rel : (J : ℝ) = (m : ℝ) + 2 * (k' : ℝ) + 1 := by
        have : J = m + 2 * k' + 1 := by omega
        exact_mod_cast this
      by_cases hm0 : m = 0
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
        simp only [hm0, ↓reduceIte]
        rw [hm0] at hr_rel hJ_rel
        simp only [Nat.cast_zero, zero_add] at hr_rel hJ_rel ⊢
        push_cast
        rw [hr_rel, hJ_rel]
        have h1 : (2 * (k' : ℝ) + 1 + 1 + ((d : ℝ) + 4) - 2) = 2 * (k' : ℝ) + (d : ℝ) + 4 := by ring
        have h2 : (2 * (k' : ℝ) + 1 + ((d : ℝ) + 4) - 1) = 2 * (k' : ℝ) + (d : ℝ) + 4 := by ring
        have h3 : (2 * (k' : ℝ) + 1 + ((d : ℝ) + 4) - 2) = 2 * (k' : ℝ) + (d : ℝ) + 3 := by ring
        have h4 : (2 * ((k' : ℝ) + 1) + ((d : ℝ) + 4) - 1) = 2 * (k' : ℝ) + (d : ℝ) + 5 := by ring
        have h5 : (2 * ((k' : ℝ) + 1) + ((d : ℝ) + 4) - 2) = 2 * (k' : ℝ) + (d : ℝ) + 4 := by ring
        have h6 : (2 * (2 : ℝ) + ((d : ℝ) + 4) - 3) = (d : ℝ) + 5 := by ring
        have h7 : (((d : ℝ) + 4) - 3) = (d : ℝ) + 1 := by ring
        have h8 : (((d : ℝ) + 4) - 2) = (d : ℝ) + 2 := by ring
        have h11 : 2 * (0 : ℝ) + ((d : ℝ) + 4) - 3 = (d : ℝ) + 1 := by ring
        have h12 : 2 * (0 : ℝ) + ((d : ℝ) + 4) - 1 = (d : ℝ) + 3 := by ring
        have h13 : 2 * (0 : ℝ) + ((d : ℝ) + 4) + 1 = (d : ℝ) + 5 := by ring
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h11, h12, h13]
        field_simp
        ring
      · simp only [hm0, ↓reduceIte]
        push_cast
        rw [hr_rel, hJ_rel]
        have h2mk1 : 2 * ((m : ℝ) + (k' : ℝ) + 1) + (D : ℝ) - 1 ≠ 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k']
        have hJD_eq1 : (m : ℝ) + 2 * (k' : ℝ) + 1 + 1 + (D : ℝ) - 2 ≠ 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k']
        have hJD_eq2 : (m : ℝ) + 2 * (k' : ℝ) + 1 + (D : ℝ) - 1 ≠ 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k']
        have hJ1' : (m : ℝ) + 2 * (k' : ℝ) + 1 + 1 ≠ 0 := by positivity
        have h2m1' : 2 * ((m : ℝ) + 2) + (D : ℝ) - 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        field_simp [h2m3, h2m1', h2mk1, h2k1, hm1, hm2, hJD_eq1, hJD_eq2, hJ1']
        ring
    · -- Boundary case: 2*(k'+1) = J + 2, so J = 2*k' is even!
      have hJeq : J = 2 * k' := by omega
      simp only [hk_in, ↓reduceIte, zero_add]
      subst hJeq
      have harg1 : 2 * k' + 3 - 2 * (k' + 1) = 1 := by omega
      rw [harg1]
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one]
      have hbe := connCoeff_boundary_even hD k'
      rw [hbe]
      have h1 : (2 * ((2 * k' : ℕ) : ℝ) + (D : ℝ)) / (((2 * k' : ℕ) : ℝ) + (D : ℝ) - 1) =
          (2 * (((2 * k' : ℕ) : ℝ) + 1) + (D : ℝ) - 2) / ((((2 * k' : ℕ) : ℝ) + 1) + (D : ℝ) - 2) := by
        congr 1 <;> ring
      have h2 : (((2 * k' : ℕ) : ℝ) + 1) / (((2 * k' : ℕ) : ℝ) + (D : ℝ) - 1) =
          (((2 * k' : ℕ) : ℝ) + 1) / ((((2 * k' : ℕ) : ℝ) + 1) + (D : ℝ) - 2) := by
        congr 1; ring
      have h3 : 1 / ((D : ℝ) - 1) = 1 / (2 * (1 : ℝ) + (D : ℝ) - 3) := by
        congr 1; ring
      rw [h1, h2, h3]

/-- **Exact All-Dimension Positive Gegenbauer Connection Theorem** (ALL $D \ge 4$, ALL $J \in \mathbb{N}$):
$$P_J^{(D+1)}(x) = \sum_{k=0}^{\lfloor J/2 \rfloor} \alpha_{J,k}^{(D)}\, P_{J-2k}^{(D)}(x),
  \qquad \alpha_{J,k}^{(D)} > 0.$$ -/
theorem gegenbauerP_dim_step {D : ℕ} (hD : 4 ≤ D) (J : ℕ) (x : ℝ) :
    gegenbauerP (D + 1) J x =
      ∑ k ∈ Finset.range (J / 2 + 1), connCoeff D J k * gegenbauerP D (J - 2 * k) x := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    match J with
    | 0 =>
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.mul_zero, Nat.sub_zero, gegenbauerP]
      unfold connCoeff
      simp only [Nat.mul_zero, le_refl, ↓reduceIte, Nat.sub_zero, pochR, Nat.factorial_zero,
        Nat.cast_zero, Nat.cast_one, zero_add, mul_one, one_mul, div_one]
      have hD3 : (D : ℝ) - 3 ≠ 0 := ne_of_gt (dim_sub_three_pos hD)
      field_simp [hD3]
      ring
    | 1 =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
      have h1div : 1 / 2 = 0 := rfl
      simp only [h1div, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.mul_zero, Nat.sub_zero, gegenbauerP]
      unfold connCoeff
      simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pochR, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_zero, Nat.cast_one, mul_one, one_mul, div_one]
      push_cast
      have h1 : ((d : ℝ) + 4) - 3 = (d : ℝ) + 1 := by ring
      have h2 : ((d : ℝ) + 4) - 2 = (d : ℝ) + 2 := by ring
      rw [h1, h2]
      field_simp
      ring
    | m + 2 =>
      set A : ℝ := (2 * ((m : ℝ) + 1) + (D : ℝ) - 2) / (((m : ℝ) + 1) + (D : ℝ) - 2)
      set B : ℝ := ((m : ℝ) + 1) / (((m : ℝ) + 1) + (D : ℝ) - 2)
      have hP_rec : gegenbauerP (D + 1) (m + 2) x =
          A * (x * gegenbauerP (D + 1) (m + 1) x) - B * gegenbauerP (D + 1) m x := by
        simp only [gegenbauerP]
        push_cast
        have hden : ((m : ℝ) + 1) + ((D : ℝ) + 1) - 3 ≠ 0 := by
          linarith [dim_sub_three_pos hD, Nat.cast_nonneg (α := ℝ) m]
        have hden' : ((m : ℝ) + 1) + (D : ℝ) - 2 ≠ 0 := by
          linarith [dim_sub_three_pos hD, Nat.cast_nonneg (α := ℝ) m]
        unfold A B
        field_simp [hden, hden']
        ring
      rw [hP_rec, ih (m + 1) (by omega), ih m (by omega)]
      -- Expand x * P_r^(D)(x) = u_r * P_{r+1}^(D)(x) + d_r * P_{r-1}^(D)(x)
      set u : ℕ → ℝ := fun r => if r = 0 then 1 else ((r : ℝ) + (D : ℝ) - 3) / (2 * (r : ℝ) + (D : ℝ) - 3)
      set d : ℕ → ℝ := fun r => if r = 0 then 0 else (r : ℝ) / (2 * (r : ℝ) + (D : ℝ) - 3)
      have hxP : ∀ r : ℕ, x * gegenbauerP D r x =
          u r * gegenbauerP D (r + 1) x + d r * gegenbauerP D (r - 1) x := by
        intro r
        cases r with
        | zero => simp [u, d, gegenbauerP]
        | succ r' =>
          simp only [u, d, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have := x_mul_gegenbauerP_succ hD r' x
          push_cast at this ⊢
          exact this
      -- Step A: Distribute x * ∑_{k=0}^{(m+1)/2} connCoeff (m+1) k * P_{m+1-2k}
      have hmul_x :
          x * (∑ k ∈ Finset.range ((m + 1) / 2 + 1),
              connCoeff D (m + 1) k * gegenbauerP D (m + 1 - 2 * k) x) =
          (∑ k ∈ Finset.range ((m + 2) / 2 + 1),
              (if 2 * k ≤ m + 1 then connCoeff D (m + 1) k * u (m + 1 - 2 * k) else 0) *
                gegenbauerP D (m + 2 - 2 * k) x) +
          (∑ k ∈ Finset.range ((m + 2) / 2 + 1),
              (if 1 ≤ k then connCoeff D (m + 1) (k - 1) * d (m + 3 - 2 * k) else 0) *
                gegenbauerP D (m + 2 - 2 * k) x) := by
        rw [Finset.mul_sum]
        have hstep1 : ∀ k ∈ Finset.range ((m + 1) / 2 + 1),
            x * (connCoeff D (m + 1) k * gegenbauerP D (m + 1 - 2 * k) x) =
            (connCoeff D (m + 1) k * u (m + 1 - 2 * k)) * gegenbauerP D (m + 1 - 2 * k + 1) x +
            (connCoeff D (m + 1) k * d (m + 1 - 2 * k)) * gegenbauerP D (m + 1 - 2 * k - 1) x := by
          intro k _
          have := hxP (m + 1 - 2 * k)
          calc x * (connCoeff D (m + 1) k * gegenbauerP D (m + 1 - 2 * k) x)
              = connCoeff D (m + 1) k * (x * gegenbauerP D (m + 1 - 2 * k) x) := by ring
            _ = _ := by rw [this]; ring
        rw [Finset.sum_congr rfl hstep1, Finset.sum_add_distrib]
        congr 1
        · -- First sum: extend range from (m+1)/2 + 1 to (m+2)/2 + 1
          have hsub : Finset.range ((m + 1) / 2 + 1) ⊆ Finset.range ((m + 2) / 2 + 1) :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have hk_le : 2 * k ≤ m + 1 := by omega
            have hidx : m + 1 - 2 * k + 1 = m + 2 - 2 * k := by omega
            simp only [hk_le, ↓reduceIte, hidx]
          · intro k _ hnot
            rw [Finset.mem_range] at hnot
            have hk_gt : ¬ (2 * k ≤ m + 1) := by omega
            simp [hk_gt]
        · -- Second sum: shift index k ↦ k + 1 in Finset.range ((m + 2) / 2 + 1)
          conv_rhs => rw [Finset.sum_range_succ']
          have hnot1 : ¬ (1 ≤ 0) := by omega
          simp only [hnot1, ↓reduceIte, zero_mul, add_zero]
          have hlen : (m + 2) / 2 = m / 2 + 1 := by omega
          -- Compare ∑_{k < (m+1)/2 + 1} (connCoeff (m+1) k * d(m+1-2k)) * P_{m+1-2k-1}
          -- with    ∑_{k < (m+2)/2}     (connCoeff (m+1) k * d(m+3-2(k+1))) * P_{m+2-2(k+1)}
          -- Notice: when m is odd, (m+1)/2 + 1 = (m+2)/2 + 1 and the last term has m+1-2k = 0 so d 0 = 0!
          -- When m is even, (m+1)/2 + 1 = (m+2)/2 directly!
          by_cases hpar : Even m
          · rcases hpar with ⟨r, hr⟩
            have hr1 : (m + 1) / 2 + 1 = r + 1 := by omega
            have hr2 : (m + 2) / 2 = r + 1 := by omega
            rw [hr1, hr2]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have h1 : 1 ≤ k + 1 := by omega
            have h2 : m + 3 - 2 * (k + 1) = m + 1 - 2 * k := by omega
            have h3 : m + 2 - 2 * (k + 1) = m + 1 - 2 * k - 1 := by omega
            simp only [h1, ↓reduceIte, Nat.add_sub_cancel, h2, h3]
          · rw [Nat.not_even_iff_odd] at hpar
            rcases hpar with ⟨r, hr⟩
            have hr1 : (m + 1) / 2 + 1 = (r + 1) + 1 := by omega
            have hr2 : (m + 2) / 2 = r + 1 := by omega
            rw [hr1, hr2, Finset.sum_range_succ]
            have hlast : m + 1 - 2 * (r + 1) = 0 := by omega
            simp only [hlast, d, ↓reduceIte, mul_zero, zero_mul, add_zero]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have h1 : 1 ≤ k + 1 := by omega
            have h2 : m + 3 - 2 * (k + 1) = m + 1 - 2 * k := by omega
            have h3 : m + 2 - 2 * (k + 1) = m + 1 - 2 * k - 1 := by omega
            simp only [h1, ↓reduceIte, Nat.add_sub_cancel, h2, h3]
      -- Step B: Shift the B * ∑_{k=0}^{m/2} connCoeff m k * P_{m-2k} sum into range ((m+2)/2 + 1)
      have hshift_B :
          (∑ k ∈ Finset.range (m / 2 + 1), connCoeff D m k * gegenbauerP D (m - 2 * k) x) =
          ∑ k ∈ Finset.range ((m + 2) / 2 + 1),
            (if 1 ≤ k then connCoeff D m (k - 1) else 0) * gegenbauerP D (m + 2 - 2 * k) x := by
        conv_rhs => rw [Finset.sum_range_succ']
        have hnot1 : ¬ (1 ≤ 0) := by omega
        simp only [hnot1, ↓reduceIte, zero_mul, add_zero]
        have hlen : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hlen]
        apply Finset.sum_congr rfl
        intro k _
        have h1 : 1 ≤ k + 1 := by omega
        have h2 : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
        simp only [h1, ↓reduceIte, Nat.add_sub_cancel, h2]
      -- Step C: Combine all three sums over Finset.range ((m+2)/2 + 1) and apply connCoeff_recurrence_step!
      rw [hmul_x, hshift_B, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : 2 * k ≤ m + 2 := by omega
      have hstep := connCoeff_recurrence_step hD m k hk_le
      dsimp only at hstep
      have hA : (2 * ((m : ℝ) + 1) + (D : ℝ) - 2) / (((m : ℝ) + 1) + (D : ℝ) - 2) = A := rfl
      have hB : ((m : ℝ) + 1) / (((m : ℝ) + 1) + (D : ℝ) - 2) = B := rfl
      rw [hA, hB] at hstep
      rw [hstep]
      ring

/-- **All-Dimension Integral Positivity Transfer** ($D_0 \ge 4 \implies \forall D \ge D_0$):
Any continuous weight $w(p)$ whose integral against $P_J^{(D_0)}(\varphi(p))$ is nonnegative for
all $J \in \mathbb{N}$ automatically has nonnegative integral against $P_J^{(D)}(\varphi(p))$ for
ALL dimensions $D \ge D_0$ and ALL spins $J \in \mathbb{N}$! -/
theorem gegenbauerP_integral_nonneg_of_dim_le {D0 D : ℕ} (hD0 : 4 ≤ D0) (hD : D0 ≤ D)
    {a b : ℝ} (w φ : ℝ → ℝ) (hw : Continuous w) (hφ : Continuous φ)
    (hpos : ∀ J : ℕ, 0 ≤ ∫ p in a..b, w p * gegenbauerP D0 J (φ p)) :
    ∀ J : ℕ, 0 ≤ ∫ p in a..b, w p * gegenbauerP D J (φ p) := by
  induction hD with
  | refl => exact hpos
  | @step d hd ih =>
    have hd4 : 4 ≤ d := le_trans hD0 hd
    intro J
    have hpoint : ∀ p : ℝ,
        w p * gegenbauerP (d + 1) J (φ p) =
          ∑ k ∈ Finset.range (J / 2 + 1),
            connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p)) := by
      intro p
      rw [gegenbauerP_dim_step hd4 J (φ p), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [hpoint]
    -- Exchange integral and finite sum by induction on range M
    have hcont_term : ∀ k : ℕ, Continuous (fun p : ℝ =>
        connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p))) := by
      intro k
      exact continuous_const.mul (hw.mul ((gegenbauerP_continuous d (J - 2 * k)).comp hφ))
    have hsum_int : ∀ M : ℕ,
        ∫ p in a..b, ∑ k ∈ Finset.range M,
          connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p)) =
        ∑ k ∈ Finset.range M,
          connCoeff d J k * ∫ p in a..b, w p * gegenbauerP d (J - 2 * k) (φ p) := by
      intro M
      induction M with
      | zero => simp
      | succ m ihm =>
        have hcont_m : Continuous (fun p : ℝ =>
            ∑ k ∈ Finset.range m,
              connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p))) := by
          clear ihm
          induction m with
          | zero => simp; exact continuous_const
          | succ r ihr =>
            have : (fun p : ℝ =>
                ∑ k ∈ Finset.range (r + 1),
                  connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p))) =
                fun p => (∑ k ∈ Finset.range r,
                  connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p))) +
                  connCoeff d J r * (w p * gegenbauerP d (J - 2 * r) (φ p)) := by
              ext p; exact Finset.sum_range_succ _ r
            rw [this]
            exact ihr.add (hcont_term r)
        have hsplit : (fun p : ℝ =>
            ∑ k ∈ Finset.range (m + 1),
              connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p))) =
            fun p => (∑ k ∈ Finset.range m,
              connCoeff d J k * (w p * gegenbauerP d (J - 2 * k) (φ p))) +
              connCoeff d J m * (w p * gegenbauerP d (J - 2 * m) (φ p)) := by
          ext p; exact Finset.sum_range_succ _ m
        rw [hsplit, intervalIntegral.integral_add (hcont_m.intervalIntegrable a b)
              ((hcont_term m).intervalIntegrable a b),
            ihm, intervalIntegral.integral_const_mul, Finset.sum_range_succ]
    rw [hsum_int (J / 2 + 1)]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (connCoeff_nonneg hd4 J k) (ih (J - 2 * k)))

/-- **All-Dimension ($D \ge 7$) Shell Positivity** (covering $D = 7, 8, 9, 10, \dots$!):
$$\int_0^a \frac{4 p^3}{a^4}\!\left(1 - \frac{p^2}{a^2}\right) P_J^{(D)}(1 - 2 z p^2)\, dp \ge 0
  \qquad \forall D \ge 7,\; J \in \mathbb{N},\; a > 0,\; z \ge 0,\; z a^2 \le 1.$$ -/
theorem gegenbauerP_shell_nonneg {D : ℕ} (hD : 7 ≤ D) (J : ℕ) {a z : ℝ}
    (ha : 0 < a) (hz0 : 0 ≤ z) (hza : z * a ^ 2 ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..a,
      (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * gegenbauerP D J (1 - 2 * z * p ^ 2) :=
  gegenbauerP_integral_nonneg_of_dim_le (by decide : 4 ≤ 7) hD
    (fun p => (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2))
    (fun p => 1 - 2 * z * p ^ 2)
    (by fun_prop) (by fun_prop)
    (fun m => gegenbauer7_shell_nonneg m ha hz0 hza) J

/-- **All-Dimension ($D \ge 7$) Gravitational Shell Positivity** (covering $D = 7, 8, 9, 10, \dots$!):
$$\int_0^a \frac{4 p^3}{a^4}\!\left(1 - \frac{p^2}{a^2}\right) (2 - z p^2)\, P_J^{(D)}(1 - 2 z p^2)\, dp \ge 0
  \qquad \forall D \ge 7,\; J \in \mathbb{N},\; a > 0,\; z \ge 0,\; z a^2 \le 1.$$ -/
theorem gegenbauerP_shell_grav_nonneg {D : ℕ} (hD : 7 ≤ D) (J : ℕ) {a z : ℝ}
    (ha : 0 < a) (hz0 : 0 ≤ z) (hza : z * a ^ 2 ≤ 1) :
    0 ≤ ∫ p in (0 : ℝ)..a,
      (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * (2 - z * p ^ 2) *
        gegenbauerP D J (1 - 2 * z * p ^ 2) := by
  have h := gegenbauerP_integral_nonneg_of_dim_le (by decide : 4 ≤ 7) hD
    (fun p => (4 * p ^ 3 / a ^ 4) * (1 - p ^ 2 / a ^ 2) * (2 - z * p ^ 2))
    (fun p => 1 - 2 * z * p ^ 2)
    (by fun_prop) (by fun_prop)
    (fun m => gegenbauer7_shell_grav_nonneg m ha hz0 hza) J
  simpa only [mul_assoc] using h

end GravBootstrap

end
