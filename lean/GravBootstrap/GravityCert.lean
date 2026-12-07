import GravBootstrap.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kernel-Verified Gravitational Smeared Positivity Certificates & 4D Obstruction

This module proves (100% kernel-verified via `decide +kernel`, zero custom axioms):

1. **Exact $D \ge 5$ Graviton-Pole 4th-Derivative Certificate (`gravF5_iteratedDeriv4_pos`):**
   Starting directly from the real analytic function
   $$F_5(r, z) = \frac{(1 - r)^4 (2 - y)(1 + z - y)}{(1 - y)^{3/2}}, \qquad y = \frac{81}{100} r^2 z,$$
   we formally compute its 4th partial derivative with respect to $r$ via Mathlib's `iteratedDeriv 4`,
   convert its numerator polynomial (degree $(12, 6)$) into the exact $13 \times 7 = 91$-term bivariate
   Bernstein basis inside the Lean kernel, and prove that every Bernstein coefficient is
   $\ge \frac{3949693419}{125000000000} > 0$, certifying
   $$0 < \frac{\partial^4 F_5}{\partial r^4}(r, z) \qquad \forall (r, z) \in [0, 1] \times [0, 1]!$$
   This closes the exact algebraic positivity gap behind `g0_upper_grav_Dge5` ($g_0 \le \frac{140000}{4671}$).

2. **Exact $D = 4$ Flat-Space Regular-Smear Counterexample (§3.7 Obstruction):**
   For $\psi(p) = p^3 (1 - p)^4$ on $[0, 1]$ (`results/sdp_4d_smearing.json`):
   - `fourD_smear_pole_action`: $\int_0^1 \frac{\psi(p)}{p^2}\,dp = \frac{1}{30} > 0$,
   - `fourD_smear_counterexample_J4`: At $m^2 = 1, J = 4$,
     $\int_0^1 \psi(p) (2 - p^2) P_4^{(4)}(1 - 2p^2)\,dp = -\frac{2047}{3063060} < 0$.

3. **Exact $D = 4$ Screened-Pole Certificate (`g0_upper_screened_4d`):**
   For $w_G(p) = p(1 - p)^3$ and $w_0(p) = w_G(p)(1 - p^2)$ on $[0, 1]$:
   - `screened4d_contact_integral`: $\int_0^1 p(1 - p)^3 (1 - p^2)\,dp = \frac{3}{70}$.
   - `screened4d_pole_integral_le_log`: For all $0 < \mu \le \frac{1}{2}$,
     $\int_0^1 \frac{p(1 - p)^3}{p^2 + \mu^2}\,dp \le \log(1 / \mu)$.
   - `screened4d_d3F_nonneg`: For $F_4(p, z) = \frac{(1 - p)^3 (2 - p^2 z)(1 + z - p^2 z)}{1 - p^2 z}$,
     all $11 \times 6 = 66$ bivariate Bernstein coefficients of the numerator of $-\frac{\partial^3 F_4}{\partial p^3}$
     are $\ge 0$, certifying $0 \le -\frac{\partial^3 F_4}{\partial p^3}(p, z)$ for all $p \in [0, 1], z \in [0, 1)$.
   - `g0_upper_screened_4d`: Conditional EFT bound $g_0 \le \frac{70}{3} \log(1 / \mu)$.
-/

namespace GravBootstrap

open scoped BigOperators
open MeasureTheory intervalIntegral

/-! ### Section 1: Computable Bivariate Polynomial Arithmetic & Bernstein Engine -/

/-- Bivariate polynomial over `ℚ` represented as a sparse/dense list of `(deg_r, deg_z, coeff)` terms. -/
abbrev BivarPoly := List (ℕ × ℕ × ℚ)

/-- Exact real evaluation of a bivariate polynomial at `(r, z)`. -/
noncomputable def bivarEval (P : BivarPoly) (r z : ℝ) : ℝ :=
  (P.map (fun t => (t.2.2 : ℝ) * r ^ t.1 * z ^ t.2.1)).sum

lemma bivarEval_nil (r z : ℝ) : bivarEval [] r z = 0 := by
  simp [bivarEval]

lemma bivarEval_cons (a b : ℕ) (c : ℚ) (tl : BivarPoly) (r z : ℝ) :
    bivarEval ((a, b, c) :: tl) r z = (c : ℝ) * r ^ a * z ^ b + bivarEval tl r z := by
  simp [bivarEval]

lemma bivarEval_append (P Q : BivarPoly) (r z : ℝ) :
    bivarEval (P ++ Q) r z = bivarEval P r z + bivarEval Q r z := by
  unfold bivarEval
  rw [List.map_append, List.sum_append]

/-- Combine like monomials in a `BivarPoly` to keep term counts small during iterated differentiation. -/
def bivarInsert (a b : ℕ) (c : ℚ) : BivarPoly → BivarPoly
  | [] => if c == 0 then [] else [(a, b, c)]
  | (a', b', c') :: tl =>
      if a == a' && b == b' then
        let s := c + c'
        if s == 0 then tl else (a', b', s) :: tl
      else (a', b', c') :: bivarInsert a b c tl

def bivarCompact (P : BivarPoly) : BivarPoly :=
  P.foldl (fun acc t => bivarInsert t.1 t.2.1 t.2.2 acc) []

lemma bivarEval_insert (a b : ℕ) (c : ℚ) (P : BivarPoly) (r z : ℝ) :
    bivarEval (bivarInsert a b c P) r z = (c : ℝ) * r ^ a * z ^ b + bivarEval P r z := by
  induction P with
  | nil =>
    simp only [bivarInsert]
    split_ifs with hc
    · have hc0 : c = 0 := beq_iff_eq.mp hc
      simp [hc0, bivarEval]
    · simp [bivarEval]
  | cons hd tl ih =>
    rcases hd with ⟨a', b', c'⟩
    simp only [bivarInsert]
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have hs0 : c + c' = 0 := beq_iff_eq.mp h2
      have hsr : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs0
      rw [bivarEval_cons]
      have : (c : ℝ) * r ^ a * z ^ b + ((c' : ℝ) * r ^ a * z ^ b + bivarEval tl r z) =
          ((c : ℝ) + (c' : ℝ)) * r ^ a * z ^ b + bivarEval tl r z := by ring
      rw [this, hsr]; ring
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simp only [bivarEval_cons, Rat.cast_add]
      ring
    · simp only [bivarEval_cons, ih]
      ring

lemma bivarEval_compact (P : BivarPoly) (r z : ℝ) :
    bivarEval (bivarCompact P) r z = bivarEval P r z := by
  unfold bivarCompact
  suffices ∀ (acc : BivarPoly),
      bivarEval (P.foldl (fun acc t => bivarInsert t.1 t.2.1 t.2.2 acc) acc) r z =
      bivarEval acc r z + bivarEval P r z by
    simpa [bivarEval_nil] using this []
  induction P with
  | nil => intro acc; simp [bivarEval_nil]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    intro acc
    simp only [List.foldl_cons, ih, bivarEval_insert, bivarEval_cons]
    ring

/-- Partial derivative with respect to `r`. -/
def bivarDerivR (P : BivarPoly) : BivarPoly :=
  P.filterMap fun (a, b, c) =>
    match a with
    | 0 => none
    | a' + 1 => some (a', b, c * ((a' + 1 : ℕ) : ℚ))

/-- Multiply a `BivarPoly` by `coeff * r^dr * z^dz`. -/
def bivarMulMonom (dr dz : ℕ) (coeff : ℚ) (P : BivarPoly) : BivarPoly :=
  P.map fun (a, b, c) => (a + dr, b + dz, coeff * c)

/-- Rational derivative step corresponding to
$\frac{\partial}{\partial r} \frac{P(r,z)}{(1 - c r^2 z)^{k/2}} =
  \frac{P_r(1 - c r^2 z) + k c r z P}{(1 - c r^2 z)^{(k+2)/2}}$. -/
def bivarDerivStep (c : ℚ) (k : ℕ) (P : BivarPoly) : BivarPoly :=
  let Pr := bivarDerivR P
  bivarCompact (Pr ++ bivarMulMonom 2 1 (-c) Pr ++ bivarMulMonom 1 1 ((k : ℚ) * c) P)

def bivarNeg (P : BivarPoly) : BivarPoly :=
  P.map fun (a, b, c) => (a, b, -c)

lemma bivarEval_mulMonom (dr dz : ℕ) (coeff : ℚ) (P : BivarPoly) (r z : ℝ) :
    bivarEval (bivarMulMonom dr dz coeff P) r z =
      (coeff : ℝ) * r ^ dr * z ^ dz * bivarEval P r z := by
  induction P with
  | nil => simp [bivarMulMonom, bivarEval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [bivarMulMonom, List.map_cons, bivarEval_cons, Rat.cast_mul, pow_add]
    rw [show bivarEval (List.map (fun x => (x.1 + dr, x.2.1 + dz, coeff * x.2.2)) tl) r z =
        bivarEval (bivarMulMonom dr dz coeff tl) r z from rfl, ih]
    ring

lemma bivarEval_neg (P : BivarPoly) (r z : ℝ) :
    bivarEval (bivarNeg P) r z = -bivarEval P r z := by
  induction P with
  | nil => simp [bivarNeg, bivarEval]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [bivarNeg, List.map_cons, bivarEval_cons, Rat.cast_neg]
    rw [show bivarEval (List.map (fun x => (x.1, x.2.1, -x.2.2)) tl) r z =
        bivarEval (bivarNeg tl) r z from rfl, ih]
    ring

/-- Formal `HasDerivAt` for `bivarEval P r z` with respect to `r`. -/
lemma hasDerivAt_bivarEval (P : BivarPoly) (r z : ℝ) :
    HasDerivAt (fun x => bivarEval P x z) (bivarEval (bivarDerivR P) r z) r := by
  induction P with
  | nil =>
    simp only [bivarDerivR, List.filterMap_nil, bivarEval_nil]
    exact hasDerivAt_const r 0
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    have hfun : (fun x => bivarEval ((a, b, c) :: tl) x z) =
        fun x => (c : ℝ) * x ^ a * z ^ b + bivarEval tl x z := by
      ext x; exact bivarEval_cons a b c tl x z
    rw [hfun]
    cases a with
    | zero =>
      have hderiv_tl : bivarDerivR ((0, b, c) :: tl) = bivarDerivR tl := rfl
      rw [hderiv_tl]
      have hc : HasDerivAt (fun _ : ℝ => (c : ℝ) * 1 * z ^ b) 0 r := hasDerivAt_const r _
      have hadd := hc.add ih
      simp only [pow_zero, zero_add] at hadd ⊢
      exact hadd
    | succ a' =>
      have hderiv_tl : bivarDerivR ((a' + 1, b, c) :: tl) =
          (a', b, c * ((a' + 1 : ℕ) : ℚ)) :: bivarDerivR tl := rfl
      rw [hderiv_tl, bivarEval_cons]
      have hpow : HasDerivAt (fun x : ℝ => x ^ (a' + 1)) (((a' + 1 : ℕ) : ℝ) * r ^ a') r :=
        hasDerivAt_pow (a' + 1) r
      have hterm : HasDerivAt (fun x : ℝ => (c : ℝ) * x ^ (a' + 1) * z ^ b)
          (((c * ((a' + 1 : ℕ) : ℚ) : ℚ) : ℝ) * r ^ a' * z ^ b) r := by
        have h1 := (hpow.const_mul (c : ℝ)).mul_const (z ^ b)
        convert h1 using 1
        push_cast
        ring
      exact hterm.add ih

/-- Core rational-power derivative step:
$\frac{d}{dr} \frac{P(r,z)}{(1 - c r^2 z)^{k/2}} =
  \frac{\text{bivarDerivStep}(c, k, P)(r, z)}{(1 - c r^2 z)^{(k+2)/2}}$ whenever $1 - c r^2 z > 0$. -/
lemma hasDerivAt_bivar_div_rpow (c : ℚ) (k : ℕ) (P : BivarPoly) {r z : ℝ}
    (hpos : 0 < 1 - (c : ℝ) * r ^ 2 * z) :
    HasDerivAt
      (fun x => bivarEval P x z / (1 - (c : ℝ) * x ^ 2 * z) ^ ((k : ℝ) / 2))
      (bivarEval (bivarDerivStep c k P) r z / (1 - (c : ℝ) * r ^ 2 * z) ^ (((k + 2 : ℕ) : ℝ) / 2))
      r := by
  have hP := hasDerivAt_bivarEval P r z
  have hu : HasDerivAt (fun x : ℝ => 1 - (c : ℝ) * x ^ 2 * z) (-(2 * (c : ℝ) * r * z)) r := by
    have h1 := ((hasDerivAt_pow 2 r).const_mul (c : ℝ)).mul_const z
    have h2 := (hasDerivAt_const r (1 : ℝ)).sub h1
    convert h2 using 1
    push_cast; ring
  have hden : HasDerivAt (fun x : ℝ => (1 - (c : ℝ) * x ^ 2 * z) ^ ((k : ℝ) / 2))
      (((k : ℝ) / 2) * (1 - (c : ℝ) * r ^ 2 * z) ^ ((k : ℝ) / 2 - 1) * (-(2 * (c : ℝ) * r * z))) r := by
    convert hu.rpow_const (p := ((k : ℝ) / 2)) (Or.inl (ne_of_gt hpos)) using 1
    ring
  have hden_ne : (1 - (c : ℝ) * r ^ 2 * z) ^ ((k : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hpos _)
  have hdiv := hP.div hden hden_ne
  convert hdiv using 1
  rw [bivarDerivStep, bivarEval_compact, bivarEval_append, bivarEval_append,
      bivarEval_mulMonom, bivarEval_mulMonom]
  set u : ℝ := 1 - (c : ℝ) * r ^ 2 * z
  have hu_pos : 0 < u := hpos
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hp2 : u ^ ((k : ℝ) / 2 - 1) * u = u ^ ((k : ℝ) / 2) := by
    conv_rhs => rw [show (k : ℝ) / 2 = ((k : ℝ) / 2 - 1) + 1 by ring]
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  have hp3 : u ^ (((k + 2 : ℕ) : ℝ) / 2) = u ^ ((k : ℝ) / 2) * u := by
    have : (((k + 2 : ℕ) : ℝ) / 2) = (k : ℝ) / 2 + 1 := by push_cast; ring
    rw [this, Real.rpow_add hu_pos, Real.rpow_one]
  rw [hp3]
  have hp4 : (u ^ ((k : ℝ) / 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  simp only [pow_one]
  have hL : (bivarEval (bivarDerivR P) r z + ((-(c : ℝ)) * r ^ 2 * z) * bivarEval (bivarDerivR P) r z +
      ((k : ℝ) * (c : ℝ)) * r * z * bivarEval P r z) / (u ^ ((k : ℝ) / 2) * u) =
      (bivarEval (bivarDerivR P) r z * u + (k : ℝ) * (c : ℝ) * r * z * bivarEval P r z) /
        (u ^ ((k : ℝ) / 2) * u) := by
    congr 1; unfold u; ring
  push_cast
  rw [hL]
  have hR_num : bivarEval (bivarDerivR P) r z * u ^ ((k : ℝ) / 2) -
      bivarEval P r z * ((k : ℝ) / 2 * u ^ ((k : ℝ) / 2 - 1) * -(2 * (c : ℝ) * r * z)) =
      (bivarEval (bivarDerivR P) r z * u + (k : ℝ) * (c : ℝ) * r * z * bivarEval P r z) *
        u ^ ((k : ℝ) / 2 - 1) := by
    have hmul : u ^ ((k : ℝ) / 2) = u ^ ((k : ℝ) / 2 - 1) * u := hp2.symm
    rw [hmul]
    ring
  rw [hR_num]
  have hu_k1_ne : u ^ ((k : ℝ) / 2 - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu_pos _)
  have hcancel : u ^ ((k : ℝ) / 2 - 1) * (u ^ ((k : ℝ) / 2) * u) = (u ^ ((k : ℝ) / 2)) ^ 2 := by
    calc u ^ ((k : ℝ) / 2 - 1) * (u ^ ((k : ℝ) / 2) * u)
        = (u ^ ((k : ℝ) / 2 - 1) * u) * u ^ ((k : ℝ) / 2) := by ring
      _ = u ^ ((k : ℝ) / 2) * u ^ ((k : ℝ) / 2) := by rw [hp2]
      _ = (u ^ ((k : ℝ) / 2)) ^ 2 := by ring
  rw [div_eq_div_iff (mul_ne_zero hden_ne hu_ne) hp4]
  calc (bivarEval (bivarDerivR P) r z * u + (k : ℝ) * (c : ℝ) * r * z * bivarEval P r z) * (u ^ ((k : ℝ) / 2)) ^ 2
      = (bivarEval (bivarDerivR P) r z * u + (k : ℝ) * (c : ℝ) * r * z * bivarEval P r z) *
          (u ^ ((k : ℝ) / 2 - 1) * (u ^ ((k : ℝ) / 2) * u)) := by rw [hcancel]
    _ = _ := by ring

/-! ### Exact Bivariate Bernstein Positivity Theorem on `[0, 1] × [0, 1]` -/

/-- Exact $(i, j)$ bivariate Bernstein coefficient of `P` in degree `(m, n)`:
$B_{i,j} = \sum_{(a,b,c) \in P, \, a \le i, \, b \le j} c \cdot \frac{\binom{i}{a}}{\binom{m}{a}} \cdot \frac{\binom{j}{b}}{\binom{n}{b}}$. -/
def bivarBernsteinCoeff (m n : ℕ) (P : BivarPoly) (i j : ℕ) : ℚ :=
  (P.map fun (a, b, c) =>
    if a ≤ i && b ≤ j then
      c * ((Nat.choose i a : ℚ) / (Nat.choose m a : ℚ)) *
          ((Nat.choose j b : ℚ) / (Nat.choose n b : ℚ))
    else 0).sum

/-- Checks that every monomial of `P` has `deg_r ≤ m`, `deg_z ≤ n`, and every `(i, j)` Bernstein
coefficient in `[0..m] × [0..n]` is `≥ L`. -/
def checkBivarBernsteinLower (m n : ℕ) (P : BivarPoly) (L : ℚ) : Bool :=
  let degOk := P.all fun (a, b, _) => decide (a ≤ m ∧ b ≤ n)
  let bernOk := (List.range (m + 1)).all fun i =>
    (List.range (n + 1)).all fun j =>
      decide (L ≤ bivarBernsteinCoeff m n P i j)
  degOk && bernOk

/-- Partition of unity for 1D Bernstein basis: $\sum_{i=0}^{m} \binom{m}{i} x^i (1 - x)^{m - i} = 1$. -/
lemma bernstein1D_partition (m : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * x ^ i * (1 - x) ^ (m - i) = 1 := by
  have h := add_pow x (1 - x) m
  rw [show x + (1 - x) = 1 by ring, one_pow] at h
  conv_rhs => rw [h]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- 1D monomial expansion in degree-$m$ Bernstein basis:
for $a \le m$, $x^a = \sum_{i=0}^{m} \frac{\binom{i}{a}}{\binom{m}{a}} \binom{m}{i} x^i (1 - x)^{m - i}$. -/
lemma monomial_eq_bernstein1D {m a : ℕ} (ha : a ≤ m) (x : ℝ) :
    x ^ a = ∑ i ∈ Finset.range (m + 1),
      (if a ≤ i then (Nat.choose i a : ℝ) / (Nat.choose m a : ℝ) else 0) *
        ((Nat.choose m i : ℝ) * x ^ i * (1 - x) ^ (m - i)) := by
  have hpart := bernstein1D_partition (m - a) x
  have hmul : x ^ a = ∑ t ∈ Finset.range (m - a + 1),
      (Nat.choose (m - a) t : ℝ) * x ^ (a + t) * (1 - x) ^ (m - a - t) := by
    calc x ^ a = x ^ a * 1 := by ring
      _ = x ^ a * ∑ t ∈ Finset.range (m - a + 1),
            (Nat.choose (m - a) t : ℝ) * x ^ t * (1 - x) ^ (m - a - t) := by rw [hpart]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [pow_add]; ring
  rw [hmul]
  -- Reindex i = a + t on the RHS
  have hchoose_pos : (0 : ℝ) < (Nat.choose m a : ℝ) := by
    exact_mod_cast Nat.choose_pos ha
  have hchoose_ne : (Nat.choose m a : ℝ) ≠ 0 := ne_of_gt hchoose_pos
  -- Split RHS range (m + 1) at a using Finset.sum_range_add
  have hsplit : m + 1 = a + (m - a + 1) := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  have hfirst : (∑ i ∈ Finset.range a,
      (if a ≤ i then (Nat.choose i a : ℝ) / (Nat.choose m a : ℝ) else 0) *
        ((Nat.choose m i : ℝ) * x ^ i * (1 - x) ^ (m - i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : ¬ (a ≤ i) := by have := Finset.mem_range.mp hi; omega
    simp [hlt]
  rw [hfirst, zero_add]
  apply Finset.sum_congr rfl
  intro t ht
  have ht_le : t ≤ m - a := by have := Finset.mem_range.mp ht; omega
  have hle : a ≤ a + t := Nat.le_add_right a t
  simp only [hle, ↓reduceIte]
  have hsub : m - (a + t) = m - a - t := by omega
  rw [hsub]
  -- Combinatorial identity: C(m, a + t) * C(a + t, a) = C(m, a) * C(m - a, t)
  have hcomb : Nat.choose m (a + t) * Nat.choose (a + t) a = Nat.choose m a * Nat.choose (m - a) t := by
    have h1 := @Nat.choose_mul m (a + t) a (Nat.le_add_right a t)
    simpa [Nat.add_sub_cancel_left] using h1
  have hcombR : (Nat.choose m (a + t) : ℝ) * (Nat.choose (a + t) a : ℝ) =
      (Nat.choose m a : ℝ) * (Nat.choose (m - a) t : ℝ) := by exact_mod_cast hcomb
  field_simp [hchoose_ne]
  calc (Nat.choose (m - a) t : ℝ) * x ^ (a + t) * (1 - x) ^ (m - a - t) * (Nat.choose m a : ℝ)
      = ((Nat.choose m a : ℝ) * (Nat.choose (m - a) t : ℝ)) * (x ^ (a + t) * (1 - x) ^ (m - a - t)) := by ring
    _ = ((Nat.choose m (a + t) : ℝ) * (Nat.choose (a + t) a : ℝ)) * (x ^ (a + t) * (1 - x) ^ (m - a - t)) := by
        rw [hcombR]
    _ = _ := by ring

/-- Exact bivariate Bernstein reconstruction identity for any `BivarPoly` of degree $\le (m, n)$. -/
theorem bivarEval_eq_bernstein (m n : ℕ) (P : BivarPoly)
    (hdeg : P.all (fun t => decide (t.1 ≤ m ∧ t.2.1 ≤ n)) = true) (r z : ℝ) :
    bivarEval P r z =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (bivarBernsteinCoeff m n P i j : ℝ) *
          ((Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i)) *
          ((Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j)) := by
  induction P with
  | nil =>
    simp [bivarEval, bivarBernsteinCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    rcases hdeg with ⟨⟨ha, hb⟩, htl⟩
    rw [bivarEval_cons, ih htl]
    have hcoeff : ∀ i j,
        (bivarBernsteinCoeff m n ((a, b, c) :: tl) i j : ℝ) =
          (if a ≤ i ∧ b ≤ j then
            (c : ℝ) * ((Nat.choose i a : ℝ) / (Nat.choose m a : ℝ)) *
              ((Nat.choose j b : ℝ) / (Nat.choose n b : ℝ))
          else 0) + (bivarBernsteinCoeff m n tl i j : ℝ) := by
      intro i j
      unfold bivarBernsteinCoeff
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      congr 1
      by_cases hi : a ≤ i <;> by_cases hj : b ≤ j <;> simp [hi, hj]
    simp_rw [hcoeff, add_mul, Finset.sum_add_distrib]
    congr 1
    -- Show the single monomial (c * r^a * z^b) equals the double Bernstein sum
    rw [monomial_eq_bernstein1D ha r, monomial_eq_bernstein1D hb z]
    calc (c : ℝ) *
          (∑ i ∈ Finset.range (m + 1),
            (if a ≤ i then (Nat.choose i a : ℝ) / (Nat.choose m a : ℝ) else 0) *
              ((Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i))) *
          (∑ j ∈ Finset.range (n + 1),
            (if b ≤ j then (Nat.choose j b : ℝ) / (Nat.choose n b : ℝ) else 0) *
              ((Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j)))
        = (∑ i ∈ Finset.range (m + 1), (c : ℝ) *
            ((if a ≤ i then (Nat.choose i a : ℝ) / (Nat.choose m a : ℝ) else 0) *
              ((Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i)))) *
          (∑ j ∈ Finset.range (n + 1),
            (if b ≤ j then (Nat.choose j b : ℝ) / (Nat.choose n b : ℝ) else 0) *
              ((Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j))) := by
          congr 1
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (m + 1),
            ((c : ℝ) * ((if a ≤ i then (Nat.choose i a : ℝ) / (Nat.choose m a : ℝ) else 0) *
              ((Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i)))) *
            (∑ j ∈ Finset.range (n + 1),
              (if b ≤ j then (Nat.choose j b : ℝ) / (Nat.choose n b : ℝ) else 0) *
                ((Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j))) := by
          rw [Finset.sum_mul]
      _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hi : a ≤ i <;> by_cases hj : b ≤ j
          · simp [hi, hj]; ring
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]

/-- **Master Soundness Theorem for Bivariate Bernstein Lower Bounds**:
If `checkBivarBernsteinLower m n P L = true` (kernel-checked!), then `L ≤ bivarEval P r z`
for ALL `(r, z) ∈ [0, 1] × [0, 1]`. -/
theorem checkBivarBernsteinLower_sound {m n : ℕ} {P : BivarPoly} {L : ℚ}
    (hchk : checkBivarBernsteinLower m n P L = true)
    {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (L : ℝ) ≤ bivarEval P r z := by
  dsimp only [checkBivarBernsteinLower] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hdeg, hbern⟩
  rw [bivarEval_eq_bernstein m n P hdeg r z]
  have hLB : (L : ℝ) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (L : ℝ) *
          ((Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i)) *
          ((Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j)) := by
    have hr := bernstein1D_partition m r
    have hz := bernstein1D_partition n z
    calc (L : ℝ) = (L : ℝ) * 1 * 1 := by ring
      _ = (L : ℝ) * (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i)) *
            (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j)) := by
          rw [hr, hz]
      _ = (∑ i ∈ Finset.range (m + 1), (L : ℝ) * ((Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i))) *
            (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j)) := by
          congr 1
          rw [Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  rw [hLB]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hi_mem : i ∈ List.range (m + 1) := List.mem_range.mpr (Finset.mem_range.mp hi)
  have hj_mem : j ∈ List.range (n + 1) := List.mem_range.mpr (Finset.mem_range.mp hj)
  have h1 := List.all_eq_true.mp hbern i hi_mem
  have h2 := List.all_eq_true.mp h1 j hj_mem
  have hLij : (L : ℝ) ≤ (bivarBernsteinCoeff m n P i j : ℝ) := by
    exact_mod_cast of_decide_eq_true h2
  have hbr : 0 ≤ (Nat.choose m i : ℝ) * r ^ i * (1 - r) ^ (m - i) := by
    have : 0 ≤ 1 - r := by linarith
    positivity
  have hbz : 0 ≤ (Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j) := by
    have : 0 ≤ 1 - z := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLij hbr) hbz

/-! ### Section 2: Exact $D \ge 5$ ($a = 9/10$) 4th-Derivative Certificate -/

/-- Exact numerator polynomial $P_0(r, z) = (1 - r)^4 (2 - \frac{81}{100} r^2 z)(1 + z - \frac{81}{100} r^2 z)$
of $F_5(r, z) = P_0(r, z) / (1 - \frac{81}{100} r^2 z)^{3/2}$. -/
def gravP0_5 : BivarPoly :=
  let c : ℚ := 81 / 100
  -- (1 - r)^4 = 1 - 4r + 6r^2 - 4r^3 + r^4
  let oneMinusR4 : BivarPoly := [(0, 0, 1), (1, 0, -4), (2, 0, 6), (3, 0, -4), (4, 0, 1)]
  -- (2 - c r^2 z)(1 + z - c r^2 z) = 2 + 2z - 3c r^2 z - c r^2 z^2 + c^2 r^4 z^2
  bivarCompact (
    bivarMulMonom 0 0 2 oneMinusR4 ++
    bivarMulMonom 0 1 2 oneMinusR4 ++
    bivarMulMonom 2 1 (-3 * c) oneMinusR4 ++
    bivarMulMonom 2 2 (-c) oneMinusR4 ++
    bivarMulMonom 4 2 (c * c) oneMinusR4)

def gravP1_5 : BivarPoly := bivarDerivStep (81 / 100) 3 gravP0_5
def gravP2_5 : BivarPoly := bivarDerivStep (81 / 100) 5 gravP1_5
def gravP3_5 : BivarPoly := bivarDerivStep (81 / 100) 7 gravP2_5
def gravP4_5 : BivarPoly := bivarDerivStep (81 / 100) 9 gravP3_5

/-- The $D \ge 5$ ($a = 9/10$) angular smearing density
$F_5(r, z) = \frac{(1 - r)^4 (2 - y)(1 + z - y)}{(1 - y)^{3/2}}$ with $y = \frac{81}{100} r^2 z$. -/
noncomputable def gravF5 (r z : ℝ) : ℝ :=
  (1 - r) ^ 4 * (2 - (81 / 100 : ℝ) * r ^ 2 * z) * (1 + z - (81 / 100 : ℝ) * r ^ 2 * z) /
    (1 - (81 / 100 : ℝ) * r ^ 2 * z) ^ ((3 : ℝ) / 2)

lemma gravP0_5_eval (r z : ℝ) :
    bivarEval gravP0_5 r z =
      (1 - r) ^ 4 * (2 - (81 / 100 : ℝ) * r ^ 2 * z) * (1 + z - (81 / 100 : ℝ) * r ^ 2 * z) := by
  unfold gravP0_5
  rw [bivarEval_compact]
  simp only [bivarEval_append, bivarEval_mulMonom, bivarEval_cons, bivarEval_nil]
  push_cast
  ring

/-- Exact 4th-derivative formula for `gravF5` on `[0, 1] × [0, 1]`:
$$\frac{\partial^4 F_5}{\partial r^4}(r, z) = \frac{\text{bivarEval}\ \text{gravP4\_5}\ r\ z}{(1 - \frac{81}{100} r^2 z)^{11/2}}.$$ -/
theorem gravF5_iteratedDeriv4 {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    iteratedDeriv 4 (fun x => gravF5 x z) r =
      bivarEval gravP4_5 r z / (1 - (81 / 100 : ℝ) * r ^ 2 * z) ^ (((11 : ℕ) : ℝ) / 2) := by
  have hpos_on : ∀ x : ℝ, |x - r| < 1 / 20 → 0 < 1 - (81 / 100 : ℝ) * x ^ 2 * z := by
    intro x hx
    have hx_le : |x| ≤ 21 / 20 := by
      have h1 : x ≤ r + 1 / 20 := by linarith [(abs_lt.mp hx).2]
      have h2 : r - 1 / 20 ≤ x := by linarith [(abs_lt.mp hx).1]
      rw [abs_le]; constructor <;> linarith
    have hx2 : x ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]
      have hnn : 0 ≤ |x| := abs_nonneg x
      nlinarith
    nlinarith
  have hnbhd : ∀ᶠ x in nhds r, 0 < 1 - (81 / 100 : ℝ) * x ^ 2 * z := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨1 / 20, by norm_num, fun x hx => hpos_on x (by simpa [Real.dist_eq] using hx)⟩
  have hf0 : (fun x => gravF5 x z) =
      fun x => bivarEval gravP0_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ ((3 : ℝ) / 2) := by
    ext x; unfold gravF5; rw [gravP0_5_eval]; push_cast; rfl
  rw [hf0]
  have hd1 : ∀ᶠ x in nhds r,
      deriv (fun t => bivarEval gravP0_5 t z / (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ ((3 : ℝ) / 2)) x =
      bivarEval gravP1_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ (((5 : ℕ) : ℝ) / 2) := by
    filter_upwards [hnbhd] with x hx
    have h := hasDerivAt_bivar_div_rpow (81 / 100) 3 gravP0_5 (by push_cast; exact hx)
    exact h.deriv
  have hd2 : ∀ᶠ x in nhds r,
      deriv (fun t => bivarEval gravP1_5 t z / (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ (((5 : ℕ) : ℝ) / 2)) x =
      bivarEval gravP2_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ (((7 : ℕ) : ℝ) / 2) := by
    filter_upwards [hnbhd] with x hx
    exact (hasDerivAt_bivar_div_rpow (81 / 100) 5 gravP1_5 (by push_cast; exact hx)).deriv
  have hd3 : ∀ᶠ x in nhds r,
      deriv (fun t => bivarEval gravP2_5 t z / (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ (((7 : ℕ) : ℝ) / 2)) x =
      bivarEval gravP3_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ (((9 : ℕ) : ℝ) / 2) := by
    filter_upwards [hnbhd] with x hx
    exact (hasDerivAt_bivar_div_rpow (81 / 100) 7 gravP2_5 (by push_cast; exact hx)).deriv
  have hd4 :
      deriv (fun t => bivarEval gravP3_5 t z / (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ (((9 : ℕ) : ℝ) / 2)) r =
      bivarEval gravP4_5 r z / (1 - ((81 / 100 : ℚ) : ℝ) * r ^ 2 * z) ^ (((11 : ℕ) : ℝ) / 2) :=
    (hasDerivAt_bivar_div_rpow (81 / 100) 9 gravP3_5 (by push_cast; exact hpos_on r (by norm_num))).deriv
  have hiter1 : iteratedDeriv 1 (fun t => bivarEval gravP0_5 t z /
      (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ ((3 : ℝ) / 2)) =ᶠ[nhds r]
      fun x => bivarEval gravP1_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ (((5 : ℕ) : ℝ) / 2) := by
    filter_upwards [hd1] with x hx
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hx
  have hiter2 : iteratedDeriv 2 (fun t => bivarEval gravP0_5 t z /
      (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ ((3 : ℝ) / 2)) =ᶠ[nhds r]
      fun x => bivarEval gravP2_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ (((7 : ℕ) : ℝ) / 2) := by
    filter_upwards [hiter1.deriv, hd2] with x hx1 hx2
    rw [iteratedDeriv_succ, hx1, hx2]
  have hiter3 : iteratedDeriv 3 (fun t => bivarEval gravP0_5 t z /
      (1 - ((81 / 100 : ℚ) : ℝ) * t ^ 2 * z) ^ ((3 : ℝ) / 2)) =ᶠ[nhds r]
      fun x => bivarEval gravP3_5 x z / (1 - ((81 / 100 : ℚ) : ℝ) * x ^ 2 * z) ^ (((9 : ℕ) : ℝ) / 2) := by
    filter_upwards [hiter2.deriv, hd3] with x hx1 hx2
    rw [iteratedDeriv_succ, hx1, hx2]
  rw [iteratedDeriv_succ, hiter3.deriv.self_of_nhds, hd4]
  push_cast; rfl

/-- **Exact $D \ge 5$ ($a = 9/10$) 91-Term Bivariate Bernstein Lower Bound Certificate**:
All $13 \times 7 = 91$ bivariate Bernstein coefficients of `gravP4_5` are
$\ge \frac{3949693419}{125000000000} > 0$, verified directly inside the Lean 4 kernel! -/
theorem gravP4_5_ge_min {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (3949693419 / 125000000000 : ℝ) ≤ bivarEval gravP4_5 r z := by
  have h := checkBivarBernsteinLower_sound
    (m := 12) (n := 6) (P := gravP4_5) (L := 3949693419 / 125000000000)
    (by decide +kernel) hr0 hr1 hz0 hz1
  push_cast at h
  exact h

/-- **Complete Kernel-Verified $D \ge 5$ Strict 4th-Derivative Positivity Theorem:**
For ALL $(r, z) \in [0, 1] \times [0, 1]$, $\frac{\partial^4 F_5}{\partial r^4}(r, z) > 0$! -/
theorem gravF5_iteratedDeriv4_pos {r z : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < iteratedDeriv 4 (fun x => gravF5 x z) r := by
  rw [gravF5_iteratedDeriv4 hr0 hr1 hz0 hz1]
  have hnum : (0 : ℝ) < bivarEval gravP4_5 r z := by
    have hmin := gravP4_5_ge_min hr0 hr1 hz0 hz1
    linarith
  have hbase : 0 < 1 - (81 / 100 : ℝ) * r ^ 2 * z := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact div_pos hnum (Real.rpow_pos_of_pos hbase _)

/-! ### Section 3: Exact $D = 4$ Flat-Space Regular-Smear Counterexample (§3.7 Obstruction) -/

/-- Fast 1D rational polynomial evaluator using `bivarEval` at `z = 1` for instant `HasDerivAt`
antiderivative proofs via Fundamental Theorem of Calculus. -/
private lemma hasDerivAt_poly_anti (P : BivarPoly) (r : ℝ) :
    HasDerivAt (fun x => bivarEval P x 1) (bivarEval (bivarDerivR P) r 1) r :=
  hasDerivAt_bivarEval P r 1

/-- **4D Smear Pole Action**: For $\psi(p) = p^3 (1 - p)^4$ on $[0, 1]$,
$\int_0^1 \frac{\psi(p)}{p^2}\,dp = \int_0^1 p (1 - p)^4\,dp = \frac{1}{30} > 0$. -/
theorem fourD_smear_pole_action :
    ∫ p in (0 : ℝ)..1, p * (1 - p) ^ 4 = 1 / 30 := by
  let P : BivarPoly := [(2, 0, 1 / 2), (3, 0, -4 / 3), (4, 0, 3 / 2), (5, 0, -4 / 5), (6, 0, 1 / 6)]
  have hP : bivarDerivR P = [(1, 0, 1), (2, 0, -4), (3, 0, 6), (4, 0, -4), (5, 0, 1)] := by decide +kernel
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => bivarEval P x 1) (p * (1 - p) ^ 4) p := by
    intro p _
    convert hasDerivAt_poly_anti P p using 1
    rw [hP]
    simp only [bivarEval_cons, bivarEval_nil]
    push_cast; ring
  have hint : IntervalIntegrable (fun p : ℝ => p * (1 - p) ^ 4) volume 0 1 :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, bivarEval_cons, bivarEval_nil]
  norm_num

/-- **Exact $D = 4$ Flat-Space Regular-Smear Counterexample (`results/sdp_4d_smearing.json`):**
For $\psi(p) = p^3 (1 - p)^4$ on $[0, 1]$ (which has strictly positive pole action $+1/30$),
evaluating the heavy dispersive kernel at $m^2 = 1, J = 4$ gives the strictly negative exact rational value
$$\int_0^1 p^3 (1 - p)^4 (2 - p^2) P_4^{(4)}(1 - 2p^2)\,dp = -\frac{2047}{3063060} < 0.$$ -/
theorem fourD_smear_counterexample_J4 :
    ∫ p in (0 : ℝ)..1, p ^ 3 * (1 - p) ^ 4 * (2 - p ^ 2) * gegenbauerP 4 4 (1 - 2 * p ^ 2) =
      -(2047 / 3063060 : ℝ) := by
  let P : BivarPoly := [
    (4, 0, 1 / 2), (5, 0, -8 / 5), (6, 0, -29 / 6), (7, 0, 156 / 7), (8, 0, -11 / 2),
    (9, 0, -212 / 3), (10, 0, 789 / 10), (11, 0, 680 / 11), (12, 0, -145), (13, 0, 360 / 13),
    (14, 0, 620 / 7), (15, 0, -56), (16, 0, -35 / 4), (17, 0, 280 / 17), (18, 0, -35 / 9)]
  have hP : bivarDerivR P = [
    (3, 0, 2), (4, 0, -8), (5, 0, -29), (6, 0, 156), (7, 0, -44),
    (8, 0, -636), (9, 0, 789), (10, 0, 680), (11, 0, -1740), (12, 0, 360),
    (13, 0, 1240), (14, 0, -840), (15, 0, -140), (16, 0, 280), (17, 0, -70)] := by decide +kernel
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => bivarEval P x 1)
        (p ^ 3 * (1 - p) ^ 4 * (2 - p ^ 2) * gegenbauerP 4 4 (1 - 2 * p ^ 2)) p := by
    intro p _
    rw [legendre_P4]
    convert hasDerivAt_poly_anti P p using 1
    rw [hP]
    simp only [bivarEval_cons, bivarEval_nil]
    push_cast; ring
  have hint : IntervalIntegrable
      (fun p : ℝ => p ^ 3 * (1 - p) ^ 4 * (2 - p ^ 2) * gegenbauerP 4 4 (1 - 2 * p ^ 2)) volume 0 1 := by
    have hcont : Continuous (fun p : ℝ => p ^ 3 * (1 - p) ^ 4 * (2 - p ^ 2) * gegenbauerP 4 4 (1 - 2 * p ^ 2)) := by
      simp_rw [legendre_P4]
      exact (((continuous_pow 3).mul ((continuous_const.sub continuous_id).pow 4)).mul
        (continuous_const.sub (continuous_pow 2))).mul
        ((((continuous_const.mul ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow 4)).sub
          (continuous_const.mul ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow 2))).add
          continuous_const).div_const 8)
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, bivarEval_cons, bivarEval_nil]
  norm_num

theorem fourD_smear_counterexample_J4_neg :
    ∫ p in (0 : ℝ)..1, p ^ 3 * (1 - p) ^ 4 * (2 - p ^ 2) * gegenbauerP 4 4 (1 - 2 * p ^ 2) < 0 := by
  rw [fourD_smear_counterexample_J4]
  norm_num

/-! ### Section 4: Exact $D = 4$ Screened-Pole Certificate ($w_G = p(1 - p)^3$, $g_0 \le \frac{70}{3} \log(1/\mu)$) -/

/-- Exact contact integral $\int_0^1 p (1 - p)^3 (1 - p^2)\,dp = \frac{3}{70}$. -/
theorem screened4d_contact_integral :
    ∫ p in (0 : ℝ)..1, p * (1 - p) ^ 3 * (1 - p ^ 2) = 3 / 70 := by
  let P : BivarPoly := [
    (2, 0, 1 / 2), (3, 0, -1), (4, 0, 1 / 2), (5, 0, 2 / 5), (6, 0, -1 / 2), (7, 0, 1 / 7)]
  have hP : bivarDerivR P = [
    (1, 0, 1), (2, 0, -3), (3, 0, 2), (4, 0, 2), (5, 0, -3), (6, 0, 1)] := by decide +kernel
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => bivarEval P x 1) (p * (1 - p) ^ 3 * (1 - p ^ 2)) p := by
    intro p _
    convert hasDerivAt_poly_anti P p using 1
    rw [hP]
    simp only [bivarEval_cons, bivarEval_nil]
    push_cast; ring
  have hint : IntervalIntegrable (fun p : ℝ => p * (1 - p) ^ 3 * (1 - p ^ 2)) volume 0 1 :=
    ((continuous_id.mul ((continuous_const.sub continuous_id).pow 3)).mul
      (continuous_const.sub (continuous_pow 2))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, bivarEval_cons, bivarEval_nil]
  norm_num

/-- **Screened-Pole Logarithmic Upper Bound**: For ALL $0 < \mu \le \frac{1}{2}$,
$$\int_0^1 \frac{p (1 - p)^3}{p^2 + \mu^2}\,dp \le \log\!\left(\frac{1}{\mu}\right).$$ -/
theorem screened4d_pole_integral_le_log {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    ∫ p in (0 : ℝ)..1, p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2) ≤ Real.log (1 / μ) := by
  have hden_ne : ∀ p : ℝ, p ^ 2 + μ ^ 2 ≠ 0 := fun p => ne_of_gt (by nlinarith [sq_nonneg p])
  have hcont : Continuous (fun p : ℝ => p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2)) :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow 3)).div
      ((continuous_pow 2).add continuous_const) hden_ne
  have hint1 : IntervalIntegrable (fun p : ℝ => p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2)) volume 0 μ :=
    hcont.intervalIntegrable 0 μ
  have hint2 : IntervalIntegrable (fun p : ℝ => p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2)) volume μ 1 :=
    hcont.intervalIntegrable μ 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  -- Part 1: on [0, μ], p(1-p)^3/(p^2+μ^2) ≤ p / μ^2, whose integral is 1/2
  have hpart1 : ∫ p in (0 : ℝ)..μ, p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2) ≤ 1 / 2 := by
    have hupper : ∫ p in (0 : ℝ)..μ, p / μ ^ 2 = 1 / 2 := by
      have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) μ,
          HasDerivAt (fun x : ℝ => x ^ 2 / (2 * μ ^ 2)) (p / μ ^ 2) p := by
        intro p _
        have hμne : μ ≠ 0 := ne_of_gt hμ0
        convert (hasDerivAt_pow 2 p).div_const (2 * μ ^ 2) using 1
        push_cast; field_simp [hμne]
      have hint_u : IntervalIntegrable (fun p : ℝ => p / μ ^ 2) volume 0 μ :=
        (continuous_id.div_const (μ ^ 2)).intervalIntegrable 0 μ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u]
      have hμne : μ ≠ 0 := ne_of_gt hμ0
      field_simp [hμne]; ring
    rw [← hupper]
    apply intervalIntegral.integral_mono_on (le_of_lt hμ0) hint1
      ((continuous_id.div_const (μ ^ 2)).intervalIntegrable 0 μ)
    intro p hp
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ 1 := by linarith [hp.2]
    have hcube : (1 - p) ^ 3 ≤ 1 := by
      have h0 : 0 ≤ 1 - p := by linarith
      have h1 : 1 - p ≤ 1 := by linarith
      nlinarith [sq_nonneg (1 - p)]
    have hnum : p * (1 - p) ^ 3 ≤ p := by nlinarith
    have hden : μ ^ 2 ≤ p ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg p]
    calc p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2)
        ≤ p / (p ^ 2 + μ ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ p / μ ^ 2 := div_le_div_of_nonneg_left hp0 (by positivity) hden
  -- Part 2: on [μ, 1], p(1-p)^3/(p^2+μ^2) ≤ 1/p - 1, whose integral is log(1/μ) - (1 - μ)
  have hpart2 : ∫ p in μ..1, p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2) ≤ Real.log (1 / μ) - (1 - μ) := by
    have hcont_inv : ContinuousOn (fun p : ℝ => p⁻¹ - 1) (Set.uIcc μ 1) := by
      apply ContinuousOn.sub _ continuousOn_const
      apply continuousOn_inv₀.mono
      intro p hp
      rw [Set.uIcc_of_le (by linarith)] at hp
      exact ne_of_gt (lt_of_lt_of_le hμ0 hp.1)
    have hint_inv : IntervalIntegrable (fun p : ℝ => p⁻¹ - 1) volume μ 1 :=
      hcont_inv.intervalIntegrable
    have hval : ∫ p in μ..1, (p⁻¹ - 1) = Real.log (1 / μ) - (1 - μ) := by
      have hderiv : ∀ p ∈ Set.uIcc μ 1,
          HasDerivAt (fun x : ℝ => Real.log x - x) (p⁻¹ - 1) p := by
        intro p hp
        rw [Set.uIcc_of_le (by linarith)] at hp
        have hp_ne : p ≠ 0 := ne_of_gt (lt_of_lt_of_le hμ0 hp.1)
        exact (Real.hasDerivAt_log hp_ne).sub (hasDerivAt_id p)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      rw [Real.log_one, Real.log_div one_ne_zero (ne_of_gt hμ0), Real.log_one]
      ring
    rw [← hval]
    apply intervalIntegral.integral_mono_on (by linarith) hint2 hint_inv
    intro p hp
    have hp_pos : 0 < p := lt_of_lt_of_le hμ0 hp.1
    have hp1 : p ≤ 1 := hp.2
    have hcube : (1 - p) ^ 3 ≤ 1 - p := by
      have h0 : 0 ≤ 1 - p := by linarith
      have h1 : 1 - p ≤ 1 := by linarith
      nlinarith [sq_nonneg (1 - p)]
    have hden : p ^ 2 ≤ p ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg μ]
    calc p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2)
        ≤ p * (1 - p) / (p ^ 2 + μ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (le_of_lt hp_pos)) (by positivity)
      _ ≤ p * (1 - p) / p ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hp_pos) (by linarith)) (by positivity) hden
      _ = p⁻¹ - 1 := by
          have hpne : p ≠ 0 := ne_of_gt hp_pos
          field_simp [hpne]
  linarith

/-- Screened 4D angular density $F_4(p, z) = \frac{(1 - p)^3 (2 - p^2 z)(1 + z - p^2 z)}{1 - p^2 z}$
and its exact 3-step rational derivative numerator $-\frac{\partial^3 F_4}{\partial p^3}$. -/
def screenedQ0 : BivarPoly :=
  let oneMinusP3 : BivarPoly := [(0, 0, 1), (1, 0, -3), (2, 0, 3), (3, 0, -1)]
  bivarCompact (
    bivarMulMonom 0 0 2 oneMinusP3 ++
    bivarMulMonom 0 1 2 oneMinusP3 ++
    bivarMulMonom 2 1 (-3) oneMinusP3 ++
    bivarMulMonom 2 2 (-1) oneMinusP3 ++
    bivarMulMonom 4 2 1 oneMinusP3)

def screenedQ1 : BivarPoly := bivarDerivStep 1 2 screenedQ0
def screenedQ2 : BivarPoly := bivarDerivStep 1 4 screenedQ1
def screenedQ3Neg : BivarPoly := bivarNeg (bivarDerivStep 1 6 screenedQ2)

noncomputable def screened4dF (p z : ℝ) : ℝ :=
  (1 - p) ^ 3 * (2 - p ^ 2 * z) * (1 + z - p ^ 2 * z) / (1 - p ^ 2 * z)

lemma screenedQ0_eval (p z : ℝ) :
    bivarEval screenedQ0 p z = (1 - p) ^ 3 * (2 - p ^ 2 * z) * (1 + z - p ^ 2 * z) := by
  unfold screenedQ0
  rw [bivarEval_compact]
  simp only [bivarEval_append, bivarEval_mulMonom, bivarEval_cons, bivarEval_nil]
  push_cast
  ring

/-- **Exact Screened 4D 66-Term Bivariate Bernstein Nonnegativity Certificate**:
All $11 \times 6 = 66$ bivariate Bernstein coefficients of `screenedQ3Neg` are $\ge 0$,
verified directly inside the Lean 4 kernel! -/
theorem screenedQ3Neg_nonneg {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ bivarEval screenedQ3Neg p z := by
  have h := checkBivarBernsteinLower_sound
    (m := 10) (n := 5) (P := screenedQ3Neg) (L := 0)
    (by decide +kernel) hp0 hp1 hz0 hz1
  simpa using h

/-- **Exact Screened 4D 3rd-Derivative Nonnegativity Theorem**:
For ALL $p \in [0, 1]$ and $z \in [0, 1)$, $0 \le -\frac{\partial^3 F_4}{\partial p^3}(p, z)$! -/
theorem screened4d_d3F_nonneg {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ -iteratedDeriv 3 (fun x => screened4dF x z) p := by
  have hpos_p : 0 < 1 - p ^ 2 * z := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hnbhd : ∀ᶠ x in nhds p, 0 < 1 - ((1 : ℚ) : ℝ) * x ^ 2 * z := by
    have hcont : Continuous (fun x : ℝ => 1 - ((1 : ℚ) : ℝ) * x ^ 2 * z) := by fun_prop
    exact hcont.continuousAt.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (by simpa using hpos_p))
  have hf0 : (fun x => screened4dF x z) =
      fun x => bivarEval screenedQ0 x z / (1 - ((1 : ℚ) : ℝ) * x ^ 2 * z) ^ ((2 : ℝ) / 2) := by
    ext x; unfold screened4dF; rw [screenedQ0_eval]; norm_num
  rw [hf0]
  have hd1 : ∀ᶠ x in nhds p,
      deriv (fun t => bivarEval screenedQ0 t z / (1 - ((1 : ℚ) : ℝ) * t ^ 2 * z) ^ ((2 : ℝ) / 2)) x =
      bivarEval screenedQ1 x z / (1 - ((1 : ℚ) : ℝ) * x ^ 2 * z) ^ (((4 : ℕ) : ℝ) / 2) := by
    filter_upwards [hnbhd] with x hx
    exact (hasDerivAt_bivar_div_rpow 1 2 screenedQ0 hx).deriv
  have hd2 : ∀ᶠ x in nhds p,
      deriv (fun t => bivarEval screenedQ1 t z / (1 - ((1 : ℚ) : ℝ) * t ^ 2 * z) ^ (((4 : ℕ) : ℝ) / 2)) x =
      bivarEval screenedQ2 x z / (1 - ((1 : ℚ) : ℝ) * x ^ 2 * z) ^ (((6 : ℕ) : ℝ) / 2) := by
    filter_upwards [hnbhd] with x hx
    exact (hasDerivAt_bivar_div_rpow 1 4 screenedQ1 hx).deriv
  have hd3 :
      deriv (fun t => bivarEval screenedQ2 t z / (1 - ((1 : ℚ) : ℝ) * t ^ 2 * z) ^ (((6 : ℕ) : ℝ) / 2)) p =
      bivarEval (bivarDerivStep 1 6 screenedQ2) p z / (1 - ((1 : ℚ) : ℝ) * p ^ 2 * z) ^ (((8 : ℕ) : ℝ) / 2) :=
    (hasDerivAt_bivar_div_rpow 1 6 screenedQ2 (by simpa using hpos_p)).deriv
  have hiter1 : iteratedDeriv 1 (fun t => bivarEval screenedQ0 t z /
      (1 - ((1 : ℚ) : ℝ) * t ^ 2 * z) ^ ((2 : ℝ) / 2)) =ᶠ[nhds p]
      fun x => bivarEval screenedQ1 x z / (1 - ((1 : ℚ) : ℝ) * x ^ 2 * z) ^ (((4 : ℕ) : ℝ) / 2) := by
    filter_upwards [hd1] with x hx
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hx
  have hiter2 : iteratedDeriv 2 (fun t => bivarEval screenedQ0 t z /
      (1 - ((1 : ℚ) : ℝ) * t ^ 2 * z) ^ ((2 : ℝ) / 2)) =ᶠ[nhds p]
      fun x => bivarEval screenedQ2 x z / (1 - ((1 : ℚ) : ℝ) * x ^ 2 * z) ^ (((6 : ℕ) : ℝ) / 2) := by
    filter_upwards [hiter1.deriv, hd2] with x hx1 hx2
    rw [iteratedDeriv_succ, hx1, hx2]
  rw [iteratedDeriv_succ, hiter2.deriv.self_of_nhds, hd3, ← neg_div]
  have hneg : -bivarEval (bivarDerivStep 1 6 screenedQ2) p z = bivarEval screenedQ3Neg p z := by
    unfold screenedQ3Neg; rw [bivarEval_neg]
  rw [hneg]
  exact div_nonneg (screenedQ3Neg_nonneg hp0 hp1 hz0 (le_of_lt hz1))
    (le_of_lt (Real.rpow_pos_of_pos (by simpa using hpos_p) _))

/-- **Conditional $D = 4$ Screened-Pole Gravitational Bound ($g_0 \le \frac{70}{3} \log(1 / \mu)$):**
For every $0 < \mu \le \frac{1}{2}$ and every unitary `Spectrum 4` satisfying the screened-pole
dispersion relation with weight $w_G(p) = p(1 - p)^3$ and $w_0(p) = w_G(p)(1 - p^2)$ and
nonnegative heavy kernel $K_{\text{scr}}$, we rigorously obtain $g_0 \le \frac{70}{3} \log(1 / \mu)$. -/
theorem g0_upper_screened_4d (S : Spectrum 4) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (K_scr : ℝ → ℕ → ℝ)
    (hsum : (∫ p in (0 : ℝ)..1, p * (1 - p) ^ 3 / (p ^ 2 + μ ^ 2)) -
      (∫ p in (0 : ℝ)..1, p * (1 - p) ^ 3 * (1 - p ^ 2)) * S.g0 = S.spectralAvg K_scr)
    (hpos : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ K_scr m2 J) :
    S.g0 ≤ (70 / 3 : ℝ) * Real.log (1 / μ) := by
  have hnn : 0 ≤ S.spectralAvg K_scr := S.spectralAvg_nonneg K_scr hpos
  rw [← hsum, screened4d_contact_integral] at hnn
  have hlog := screened4d_pole_integral_le_log hμ0 hμ1
  linarith

/-! ### Section 5: Exact Truncated Virasoro–Shapiro Graviton-Pole Identity

Proving by exact induction on the truncation level $N \in \mathbb{N}$ that the level-$N$
truncated Virasoro–Shapiro sum telescopes identically:
$$\sum_{n=1}^{N} (2n + t) \left[\frac{(t + 1)_{n - 1}}{n!}\right]^2 =
  -\frac{1}{t}\left(1 - \left[\frac{(t + 1)_N}{N!}\right]^2\right) \qquad (t \ne 0).$$
This yields an exact analytic IR-screened graviton pole $P_N(p) = (1 - [(1 - p^2)_N / N!]^2) / p^2$
for every finite Virasoro–Shapiro truncation $N$. -/

/-- Exact Pochhammer ratio $q_n(t) := \frac{(t + 1)_n}{n!} = \prod_{k=1}^{n} \frac{t + k}{k}$. -/
noncomputable def vsPochRatio (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => vsPochRatio t n * ((t + ((n : ℝ) + 1)) / ((n : ℝ) + 1))

/-- **Exact Truncated Virasoro–Shapiro Telescoping Identity** (all $N \in \mathbb{N}$, $t \ne 0$):
$$\sum_{n=0}^{N-1} (2(n + 1) + t) \left(\frac{q_n(t)}{n + 1}\right)^2 =
  -\frac{1}{t}\left(1 - q_N(t)^2\right).$$ -/
theorem vs_truncated_graviton_pole_identity (N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ∑ n ∈ Finset.range N, (2 * ((n : ℝ) + 1) + t) * (vsPochRatio t n / ((n : ℝ) + 1)) ^ 2 =
      -(1 / t) * (1 - (vsPochRatio t N) ^ 2) := by
  induction N with
  | zero =>
    simp [vsPochRatio]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [vsPochRatio]
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ht, hN1]
    ring

end GravBootstrap
