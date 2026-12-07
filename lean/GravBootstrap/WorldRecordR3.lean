import GravBootstrap.RealWorld4D

/-!
# Phase 9: Formal World-Record 4D Non-Supersymmetric Cubic Gravity Bound ($r \le \frac{723649}{1000000}$)

This module formally proves our **world-record 4D non-supersymmetric $R^3/R^4$ causality ceiling**
directly inside the Lean 4 kernel — beating the published 2022 literature record (`0.72399`,
Chiang–Huang–Li–Rodina–Weng, `arXiv:2201.07177` Eq. 3.13) by `341/1000000`, with completely
verified pure-kernel proofs (no placeholders, no extra postulates, and no external reduction)!

## Contents
- **Part I — First-Principles Degree-6 4D Spinning Crossing Nulls (`mhvNull`, `crossedNull`)**:
  Defined directly from the exact spinning Wigner-$d$ / Jacobi partial-wave forward-limit Taylor
  coefficients `jacobiP0Coeff` ($P_J(1+2y)$, $P_{J-4}^{(0,8)}(1+2y)$) and `flipJacobiCoeff`
  ($P_{J-4}^{(8,0)}(1-2y) = d^J_{4,-4}(1-2y)/y^4$), matching `phase6_real_4d_sdp.py` 1-to-1, with
  universal all-$J$ Casimir-product equivalence theorems proved from first principles.
- **Part II — Pure-Integer Homogeneous Bernstein Positivity Engine**:
  1D and 2D exact integer homogeneous Bernstein conversion (`toBern`, `toBern2D`), quarter-interval
  shift for low spins ($J < 16$), and the exact fixed-impact-parameter compactification
  $t = 1/J \in (0, 1/16]$, $s = J^2 z / (24 + J^2 z) \in (0, 1)$ for ALL high spins $J \ge 16$
  and ALL masses $m^2 \ge M^2$ simultaneously!
- **Part III — Exact Degree-6 Crossed Dual Certificate Verification**:
  18 exact rational dual weights (common denominator $D = 10^{10}$, leading bound
  $\lambda_0 = 723649/1000000$), exact algebraic equivalence of the first-principles dual slack
  to the 28-coefficient integer polynomials in all three spinning sectors ($h = 0$ even $J$,
  $h = 4$ even $J \ge 4$, $h = 4$ odd $J \ge 5$), and pure-kernel positivity certification across
  all 1,652 integer Bernstein coefficients (all strictly positive!).
- **Part IV — Flagship World-Record Theorems**:
  - `gravity_cubic_world_record_723649`:
    $(2\pi G) M^2 (\alpha_3^2 + \tilde\alpha_3^2) \le \frac{723649}{1000000}\, g_4$,
  - `world_record_beats_chiang_2022`:
    $\frac{723649}{1000000} < \frac{72399}{100000}$ (beating Chiang et al. 2022 by `341/1000000`),
  - `r3_world_record_uv_cutoff`:
    sharpened UV cutoff $M^2 \le \frac{723649}{1000000}\frac{g_4}{(2\pi G)(\alpha_3^2+\tilde\alpha_3^2)}$
    and ringdown EFT ceiling
    $M \le \frac{2\sqrt{723649/1000000}}{3}\frac{\ell_{\text{qEFT}}^3}{\ell_{\text{cEFT}}^4}$.
- **Part V — Exact Non-Vacuity & Sharpness Witnesses**:
  - `world_record_scalar_witness`: 1-state $s$-channel $J = 0$ exchange ($g_4 = 1 > 0, r = 0$).
  - `world_record_nonvacuous_witness`: 13-state exact unitary spinning UV spectrum satisfying ALL
    17 degree-6 crossing nulls identically with $g_4 > 0$, $r > 0$, and
    $\frac{r}{g_4} > \frac{723611}{1000000}$ (certifying sharpness to within $3.8 \times 10^{-5}$!).
-/

noncomputable section

namespace GravBootstrap

open scoped BigOperators

/-! ### Part I: First-Principles Degree-6 4D Spinning Crossing Nulls & Casimir Identities -/

/-- Helicity-flip Wigner-$d$ Taylor coefficient $\binom{J+4}{8+a}\binom{J+4+a}{a}$ appearing in
$d^J_{4,-4}(1 - 2y) / y^4 = (-1)^{J-4} P_{J-4}^{(8,0)}(1 - 2y) = \sum_{a \ge 0} (-y)^a \binom{J+4}{8+a}\binom{J+4+a}{a}$
(vanishes automatically when $a > J - 4$ since $8 + a > J + 4$). -/
def flipJacobiCoeff (J a : ℕ) : ℝ :=
  (Nat.choose (J + 4) (8 + a) : ℝ) * (Nat.choose (J + 4 + a) a : ℝ)

/-- Exact $s$-channel ($h = 0$) MHV partial-wave Taylor coefficient $[S^{k-i} T^i]$ (with $z^k$ removed):
$a_0(J, i) = \binom{J}{i}\binom{J+i}{i} = \text{jacobiP0Coeff } 0\, J\, i$. -/
def taylorAtomS (J i : ℕ) : ℝ :=
  jacobiP0Coeff 0 J i

/-- Exact $u$-channel ($h = 4$) MHV partial-wave Taylor coefficient $[S^{k-i} T^i]$ (with $z^k$ removed),
expanding $d^J_{4,4}(1 + 2T/m^2) / (1 + T/m^2)$:
$a_4(J, k, i) = \sum_{n=0}^{i} (-1)^{k-n} \binom{k-n}{i-n} \text{jacobiP0Coeff } 8\, (J - 4)\, n$. -/
def taylorAtomU (J k i : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (i + 1),
    ((-1 : ℝ) ^ (k - n)) * (Nat.choose (k - n) (i - n) : ℝ) * jacobiP0Coeff 8 (J - 4) n

/-- Exact $s$-channel MHV $t \leftrightarrow u$ crossing null kernel at degree $k$ and odd index $i$
about $T = -S/2$ (matching `gravity_atom` in `phase6_real_4d_sdp.py`). -/
def mhvNullKernelS (k i : ℕ) (z : ℝ) (J : ℕ) : ℝ :=
  z ^ k * ∑ n ∈ Finset.Icc i k,
    (Nat.choose n i : ℝ) * (-(1 / 2 : ℝ)) ^ (n - i) * taylorAtomS J n

/-- Exact $u$-channel MHV $t \leftrightarrow u$ crossing null kernel at degree $k$ and odd index $i$
about $T = -S/2$ (matching `gravity_atom` in `phase6_real_4d_sdp.py`). -/
def mhvNullKernelU (k i : ℕ) (z : ℝ) (J : ℕ) : ℝ :=
  z ^ k * ∑ n ∈ Finset.Icc i k,
    (Nat.choose n i : ℝ) * (-(1 / 2 : ℝ)) ^ (n - i) * taylorAtomU J k n

/-- Exact $u$-channel helicity-flip propagator expansion coefficient `flip_coeff(J, k, i)` from
$d^J_{4,-4} / \sin^8(\theta/2) = P_{J-4}^{(8,0)}$ (matching `flip_coeff` in `phase6_real_4d_sdp.py`). -/
def flipCoeffU (J k i : ℕ) : ℝ :=
  ((-1 : ℝ) ^ J) * (flipJacobiCoeff J i +
    ∑ a ∈ Finset.range (i + 1),
      ((-1 : ℝ) ^ (k - a)) * (Nat.choose (k - a) (i - a) : ℝ) * flipJacobiCoeff J a)

/-- Exact $s$-channel helicity-relabeling ($d^J_{4,-4}$) crossed null kernel at $(k, i)$. -/
def crossedNullKernelS (k i : ℕ) (z : ℝ) (J : ℕ) : ℝ :=
  z ^ k * taylorAtomS J (k - i)

/-- Exact $u$-channel helicity-relabeling ($d^J_{4,-4}$) crossed null kernel at $(k, i)$. -/
def crossedNullKernelU (k i : ℕ) (z : ℝ) (J : ℕ) : ℝ :=
  z ^ k * (taylorAtomU J k (k - i) - flipCoeffU J k i)

namespace Gravity4DArcSpectrum

variable {M : ℝ}

/-- Dispersive MHV $t \leftrightarrow u$ crossing null functional at degree $k$ and odd index $i$. -/
def mhvNull (S : Gravity4DArcSpectrum M) (k i : ℕ) : ℝ :=
  S.arcAvg (mhvNullKernelS k i) (mhvNullKernelU k i)

/-- Dispersive $d^J_{4,-4}$ helicity-relabeling crossed null functional at $(k, i)$ ($0 \le i \le k - 4$). -/
def crossedNull (S : Gravity4DArcSpectrum M) (k i : ℕ) : ℝ :=
  S.arcAvg (crossedNullKernelS k i) (crossedNullKernelU k i)

/-- **All 17 Exact Degree-6 4D Crossing Null Constraints**:
- 11 MHV $t \leftrightarrow u$ crossing nulls (`mhvNull k i = 0` for $k \in \{2,\dots,6\}$, odd $i \le k$),
- 6 $d^J_{4,-4}$ helicity-relabeling crossed nulls (`crossedNull k i = 0` for $k \in \{4,5,6\}$, $0 \le i \le k-4$),
matching `gravity_continuum_cubic_degree_6_crossed` in `phase6_real_4d_sdp.py` and `arXiv:2201.07177`. -/
structure Degree6CrossedNulls (S : Gravity4DArcSpectrum M) : Prop where
  mhv_2_1 : S.mhvNull 2 1 = 0
  mhv_3_1 : S.mhvNull 3 1 = 0
  mhv_3_3 : S.mhvNull 3 3 = 0
  mhv_4_1 : S.mhvNull 4 1 = 0
  mhv_4_3 : S.mhvNull 4 3 = 0
  mhv_5_1 : S.mhvNull 5 1 = 0
  mhv_5_3 : S.mhvNull 5 3 = 0
  mhv_5_5 : S.mhvNull 5 5 = 0
  mhv_6_1 : S.mhvNull 6 1 = 0
  mhv_6_3 : S.mhvNull 6 3 = 0
  mhv_6_5 : S.mhvNull 6 5 = 0
  cross_4_0 : S.crossedNull 4 0 = 0
  cross_5_0 : S.crossedNull 5 0 = 0
  cross_5_1 : S.crossedNull 5 1 = 0
  cross_6_0 : S.crossedNull 6 0 = 0
  cross_6_1 : S.crossedNull 6 1 = 0
  cross_6_2 : S.crossedNull 6 2 = 0

end Gravity4DArcSpectrum

/-! #### Universal All-$J$ Casimir Product Identities -/

/-- Exact step recurrence for `jacobiP0Coeff β k i`:
$(i + 1)^2 \text{jacobiP0Coeff } \beta\, k\, (i + 1) = (k - i)(k + \beta + i + 1) \text{jacobiP0Coeff } \beta\, k\, i$. -/
lemma jacobiP0Coeff_step (β k i : ℕ) :
    ((i : ℝ) + 1) ^ 2 * jacobiP0Coeff β k (i + 1) =
      ((k : ℝ) - (i : ℝ)) * ((k : ℝ) + (β : ℝ) + (i : ℝ) + 1) * jacobiP0Coeff β k i := by
  unfold jacobiP0Coeff
  have ha := choose_mul_succ_right_real k i
  have hb := choose_succ_succ_mul_real (k + β + i) i
  have hidx : k + β + (i + 1) = (k + β + i) + 1 := by omega
  rw [hidx]
  calc
    ((i : ℝ) + 1) ^ 2 * ((Nat.choose k (i + 1) : ℝ) * (Nat.choose (k + β + i + 1) (i + 1) : ℝ))
        = (((i : ℝ) + 1) * (Nat.choose k (i + 1) : ℝ)) *
          (((i : ℝ) + 1) * (Nat.choose (k + β + i + 1) (i + 1) : ℝ)) := by ring
    _ = ((k : ℝ) - (i : ℝ)) * (Nat.choose k i : ℝ) *
          ((((k + β + i : ℕ) : ℝ) + 1) * (Nat.choose (k + β + i) i : ℝ)) := by rw [ha, hb]
    _ = ((k : ℝ) - (i : ℝ)) * ((k : ℝ) + (β : ℝ) + (i : ℝ) + 1) *
          ((Nat.choose k i : ℝ) * (Nat.choose (k + β + i) i : ℝ)) := by push_cast; ring

/-- Universal all-$J$, all-$i$ Casimir product formula for $s$-channel Legendre Taylor coefficients:
$$\binom{J}{i}\binom{J+i}{i} = \frac{1}{(i!)^2} \prod_{l=0}^{i-1} (C(J) - C(l)).$$ -/
theorem jacobiP0Coeff_zero_eq_casimir (J i : ℕ) :
    jacobiP0Coeff 0 J i =
      (∏ l ∈ Finset.range i, (casimir4D J - casimir4D l)) / ((Nat.factorial i : ℝ) ^ 2) := by
  induction i with
  | zero => simp [jacobiP0Coeff]
  | succ r ih =>
    have hr1 : ((r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hfac : (Nat.factorial (r + 1) : ℝ) = ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (Nat.factorial r : ℝ) ^ 2 ≠ 0 := by positivity
    have hstep := jacobiP0Coeff_step 0 J r
    rw [ih] at hstep
    rw [Finset.prod_range_succ, hfac]
    apply mul_left_cancel₀ hr1
    have hcas : ((J : ℝ) - (r : ℝ)) * ((J : ℝ) + (0 : ℕ) + (r : ℝ) + 1) =
        casimir4D J - casimir4D r := by
      unfold casimir4D; push_cast; ring
    rw [hstep, hcas]
    field_simp [hr1, hfac_ne]

/-- Universal all-$J \ge 4$, all-$i$ Casimir product formula for $u$-channel $P_{J-4}^{(0,8)}$ Taylor coefficients:
$$\binom{J-4}{i}\binom{J+4+i}{i} = \frac{1}{(i!)^2} \prod_{l=0}^{i-1} (C(J) - C(l + 4)).$$ -/
theorem jacobiP0Coeff_eight_eq_casimir (J i : ℕ) (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) i =
      (∏ l ∈ Finset.range i, (casimir4D J - casimir4D (l + 4))) / ((Nat.factorial i : ℝ) ^ 2) := by
  induction i with
  | zero => simp [jacobiP0Coeff]
  | succ r ih =>
    have hr1 : ((r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hfac : (Nat.factorial (r + 1) : ℝ) = ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (Nat.factorial r : ℝ) ^ 2 ≠ 0 := by positivity
    have hstep := jacobiP0Coeff_step 8 (J - 4) r
    rw [ih] at hstep
    rw [Finset.prod_range_succ, hfac]
    apply mul_left_cancel₀ hr1
    have hsub : ((J - 4 : ℕ) : ℝ) = (J : ℝ) - 4 := Nat.cast_sub hJ
    have hcas : (((J - 4 : ℕ) : ℝ) - (r : ℝ)) * (((J - 4 : ℕ) : ℝ) + (8 : ℕ) + (r : ℝ) + 1) =
        casimir4D J - casimir4D (r + 4) := by
      rw [hsub]; unfold casimir4D; push_cast; ring
    rw [hstep, hcas]
    field_simp [hr1, hfac_ne]

/-- Base case $a = 0$ of `flipJacobiCoeff`:
$\binom{J+4}{8} = \frac{1}{8!} \prod_{l=0}^{3} (C(J) - C(l))$ for all $J \in \mathbb{N}$. -/
lemma flipJacobiCoeff_zero_eq_casimir (J : ℕ) :
    flipJacobiCoeff J 0 =
      (∏ l ∈ Finset.range 4, (casimir4D J - casimir4D l)) / (Nat.factorial 8 : ℝ) := by
  unfold flipJacobiCoeff
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h1 := choose_mul_succ_right_real (J + 4) 0
  have h2 := choose_mul_succ_right_real (J + 4) 1
  have h3 := choose_mul_succ_right_real (J + 4) 2
  have h4 := choose_mul_succ_right_real (J + 4) 3
  have h5 := choose_mul_succ_right_real (J + 4) 4
  have h6 := choose_mul_succ_right_real (J + 4) 5
  have h7 := choose_mul_succ_right_real (J + 4) 6
  have h8 := choose_mul_succ_right_real (J + 4) 7
  simp only [Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_add, sub_zero,
    mul_one, Nat.cast_add, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6 h7 h8
  have hprod : (Nat.factorial 8 : ℝ) * (Nat.choose (J + 4) 8 : ℝ) =
      ((J : ℝ) + 4) * ((J : ℝ) + 3) * ((J : ℝ) + 2) * ((J : ℝ) + 1) *
      (J : ℝ) * ((J : ℝ) - 1) * ((J : ℝ) - 2) * ((J : ℝ) - 3) := by
    have hf8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf8]
    calc
      (40320 : ℝ) * (Nat.choose (J + 4) 8 : ℝ)
          = 5040 * ((7 + 1) * (Nat.choose (J + 4) 8 : ℝ)) := by ring
      _ = 5040 * (((J : ℝ) + 4 - 7) * (Nat.choose (J + 4) 7 : ℝ)) := by rw [h8]
      _ = 720 * ((J : ℝ) - 3) * ((6 + 1) * (Nat.choose (J + 4) 7 : ℝ)) := by ring
      _ = 720 * ((J : ℝ) - 3) * (((J : ℝ) + 4 - 6) * (Nat.choose (J + 4) 6 : ℝ)) := by rw [h7]
      _ = 120 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((5 + 1) * (Nat.choose (J + 4) 6 : ℝ)) := by ring
      _ = 120 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * (((J : ℝ) + 4 - 5) * (Nat.choose (J + 4) 5 : ℝ)) := by rw [h6]
      _ = 24 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * ((4 + 1) * (Nat.choose (J + 4) 5 : ℝ)) := by ring
      _ = 24 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (((J : ℝ) + 4 - 4) * (Nat.choose (J + 4) 4 : ℝ)) := by rw [h5]
      _ = 6 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((3 + 1) * (Nat.choose (J + 4) 4 : ℝ)) := by ring
      _ = 6 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * (((J : ℝ) + 4 - 3) * (Nat.choose (J + 4) 3 : ℝ)) := by rw [h4]
      _ = 2 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((J : ℝ) + 1) * ((2 + 1) * (Nat.choose (J + 4) 3 : ℝ)) := by ring
      _ = 2 * ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((J : ℝ) + 1) * (((J : ℝ) + 4 - 2) * (Nat.choose (J + 4) 2 : ℝ)) := by rw [h3]
      _ = ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) * ((1 + 1) * (Nat.choose (J + 4) 2 : ℝ)) := by ring
      _ = ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) * (((J : ℝ) + 4 - 1) * (Nat.choose (J + 4) 1 : ℝ)) := by rw [h2]
      _ = ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) * ((J : ℝ) + 3) * (1 * (Nat.choose (J + 4) 1 : ℝ)) := by ring
      _ = ((J : ℝ) - 3) * ((J : ℝ) - 2) * ((J : ℝ) - 1) * (J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) * ((J : ℝ) + 3) * ((J : ℝ) + 4) := by rw [h1]
      _ = ((J : ℝ) + 4) * ((J : ℝ) + 3) * ((J : ℝ) + 2) * ((J : ℝ) + 1) *
            (J : ℝ) * ((J : ℝ) - 1) * ((J : ℝ) - 2) * ((J : ℝ) - 3) := by ring
  have hf8_ne : (Nat.factorial 8 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hf8_ne, mul_comm, hprod]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  unfold casimir4D
  push_cast
  ring

/-- Universal all-$J$, all-$a$ Casimir product formula for helicity-flip $d^J_{4,-4}$ Taylor
coefficients:
$$\binom{J+4}{8+a}\binom{J+4+a}{a} = \frac{1}{a!\,(a + 8)!} \prod_{l=0}^{a+3} (C(J) - C(l)).$$ -/
theorem flipJacobiCoeff_eq_casimir (J a : ℕ) :
    flipJacobiCoeff J a =
      (∏ l ∈ Finset.range (a + 4), (casimir4D J - casimir4D l)) /
        ((Nat.factorial a : ℝ) * (Nat.factorial (a + 8) : ℝ)) := by
  induction a with
  | zero =>
    simpa [Nat.factorial] using flipJacobiCoeff_zero_eq_casimir J
  | succ r ih =>
    have hden : ((r : ℝ) + 1) * ((r : ℝ) + 9) ≠ 0 := by positivity
    have hstep : ((r : ℝ) + 1) * ((r : ℝ) + 9) * flipJacobiCoeff J (r + 1) =
        (casimir4D J - casimir4D (r + 4)) * flipJacobiCoeff J r := by
      unfold flipJacobiCoeff
      have ha := choose_mul_succ_right_real (J + 4) (8 + r)
      have hb := choose_succ_succ_mul_real (J + 4 + r) r
      have hidx1 : 8 + (r + 1) = (8 + r) + 1 := by omega
      have hidx2 : J + 4 + (r + 1) = (J + 4 + r) + 1 := by omega
      rw [hidx1, hidx2]
      calc
        ((r : ℝ) + 1) * ((r : ℝ) + 9) *
            ((Nat.choose (J + 4) ((8 + r) + 1) : ℝ) * (Nat.choose ((J + 4 + r) + 1) (r + 1) : ℝ))
            = ((((8 + r : ℕ) : ℝ) + 1) * (Nat.choose (J + 4) ((8 + r) + 1) : ℝ)) *
              (((r : ℝ) + 1) * (Nat.choose ((J + 4 + r) + 1) (r + 1) : ℝ)) := by push_cast; ring
        _ = ((((J + 4 : ℕ) : ℝ) - ((8 + r : ℕ) : ℝ)) * (Nat.choose (J + 4) (8 + r) : ℝ)) *
              ((((J + 4 + r : ℕ) : ℝ) + 1) * (Nat.choose (J + 4 + r) r : ℝ)) := by rw [ha, hb]
        _ = (casimir4D J - casimir4D (r + 4)) *
              ((Nat.choose (J + 4) (8 + r) : ℝ) * (Nat.choose (J + 4 + r) r : ℝ)) := by
            unfold casimir4D; push_cast; ring
    have hf1 : (Nat.factorial (r + 1) : ℝ) = ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : (Nat.factorial (r + 1 + 8) : ℝ) = ((r : ℝ) + 9) * (Nat.factorial (r + 8) : ℝ) := by
      have hidx : r + 1 + 8 = (r + 8) + 1 := by omega
      rw [hidx, Nat.factorial_succ]; push_cast; ring
    have hfr_ne : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    have hfr8_ne : (Nat.factorial (r + 8) : ℝ) ≠ 0 := by positivity
    rw [ih] at hstep
    have hr_idx : r + 1 + 4 = (r + 4) + 1 := by omega
    rw [hr_idx, Finset.prod_range_succ, hf1, hf2]
    apply mul_left_cancel₀ hden
    rw [hstep]
    field_simp [hden, hfr_ne, hfr8_ne]

/-! #### Explicit Low-Index Specializations ($i \le 6$, $a \le 2$) -/

private lemma jacobi0_0 (J : ℕ) : jacobiP0Coeff 0 J 0 = 1 := jacobiP0Coeff_zero_right 0 J
private lemma jacobi0_1 (J : ℕ) : jacobiP0Coeff 0 J 1 = casimir4D J := by
  rw [jacobiP0Coeff_zero_eq_casimir]; simp [casimir4D]
private lemma jacobi0_2 (J : ℕ) : jacobiP0Coeff 0 J 2 = casimir4D J * (casimir4D J - 2) / 4 := by
  rw [jacobiP0Coeff_zero_eq_casimir]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  rw [h0, h1]; push_cast; ring
private lemma jacobi0_3 (J : ℕ) :
    jacobiP0Coeff 0 J 3 = casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) / 36 := by
  rw [jacobiP0Coeff_zero_eq_casimir]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  rw [h0, h1, h2]; push_cast; ring
private lemma jacobi0_4 (J : ℕ) :
    jacobiP0Coeff 0 J 4 =
      casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) * (casimir4D J - 12) / 576 := by
  rw [jacobiP0Coeff_zero_eq_casimir]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  have h3 : casimir4D 3 = 12 := by unfold casimir4D; norm_num
  rw [h0, h1, h2, h3]; push_cast; ring
private lemma jacobi0_5 (J : ℕ) :
    jacobiP0Coeff 0 J 5 =
      casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) * (casimir4D J - 12) *
        (casimir4D J - 20) / 14400 := by
  rw [jacobiP0Coeff_zero_eq_casimir]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  have h3 : casimir4D 3 = 12 := by unfold casimir4D; norm_num
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  rw [h0, h1, h2, h3, h4]; push_cast; ring
private lemma jacobi0_6 (J : ℕ) :
    jacobiP0Coeff 0 J 6 =
      casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) * (casimir4D J - 12) *
        (casimir4D J - 20) * (casimir4D J - 30) / 518400 := by
  rw [jacobiP0Coeff_zero_eq_casimir]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  have h3 : casimir4D 3 = 12 := by unfold casimir4D; norm_num
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  rw [h0, h1, h2, h3, h4, h5]; push_cast; ring

private lemma jacobi8_0 (J : ℕ) : jacobiP0Coeff 8 (J - 4) 0 = 1 :=
  jacobiP0Coeff_zero_right 8 (J - 4)
private lemma jacobi8_1 {J : ℕ} (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) 1 = casimir4D J - 20 := by
  rw [jacobiP0Coeff_eight_eq_casimir J 1 hJ]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  rw [h4]; push_cast; ring
private lemma jacobi8_2 {J : ℕ} (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) 2 = (casimir4D J - 20) * (casimir4D J - 30) / 4 := by
  rw [jacobiP0Coeff_eight_eq_casimir J 2 hJ]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  rw [h4, h5]; push_cast; ring
private lemma jacobi8_3 {J : ℕ} (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) 3 =
      (casimir4D J - 20) * (casimir4D J - 30) * (casimir4D J - 42) / 36 := by
  rw [jacobiP0Coeff_eight_eq_casimir J 3 hJ]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  have h6 : casimir4D 6 = 42 := by unfold casimir4D; norm_num
  rw [h4, h5, h6]; push_cast; ring
private lemma jacobi8_4 {J : ℕ} (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) 4 =
      (casimir4D J - 20) * (casimir4D J - 30) * (casimir4D J - 42) * (casimir4D J - 56) / 576 := by
  rw [jacobiP0Coeff_eight_eq_casimir J 4 hJ]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  have h6 : casimir4D 6 = 42 := by unfold casimir4D; norm_num
  have h7 : casimir4D 7 = 56 := by unfold casimir4D; norm_num
  rw [h4, h5, h6, h7]; push_cast; ring
private lemma jacobi8_5 {J : ℕ} (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) 5 =
      (casimir4D J - 20) * (casimir4D J - 30) * (casimir4D J - 42) * (casimir4D J - 56) *
        (casimir4D J - 72) / 14400 := by
  rw [jacobiP0Coeff_eight_eq_casimir J 5 hJ]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  have h6 : casimir4D 6 = 42 := by unfold casimir4D; norm_num
  have h7 : casimir4D 7 = 56 := by unfold casimir4D; norm_num
  have h8 : casimir4D 8 = 72 := by unfold casimir4D; norm_num
  rw [h4, h5, h6, h7, h8]; push_cast; ring
private lemma jacobi8_6 {J : ℕ} (hJ : 4 ≤ J) :
    jacobiP0Coeff 8 (J - 4) 6 =
      (casimir4D J - 20) * (casimir4D J - 30) * (casimir4D J - 42) * (casimir4D J - 56) *
        (casimir4D J - 72) * (casimir4D J - 90) / 518400 := by
  rw [jacobiP0Coeff_eight_eq_casimir J 6 hJ]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.factorial]
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  have h6 : casimir4D 6 = 42 := by unfold casimir4D; norm_num
  have h7 : casimir4D 7 = 56 := by unfold casimir4D; norm_num
  have h8 : casimir4D 8 = 72 := by unfold casimir4D; norm_num
  have h9 : casimir4D 9 = 90 := by unfold casimir4D; norm_num
  rw [h4, h5, h6, h7, h8, h9]; push_cast; ring

private lemma flip_0 (J : ℕ) :
    flipJacobiCoeff J 0 =
      casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) * (casimir4D J - 12) / 40320 := by
  rw [flipJacobiCoeff_eq_casimir J 0]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  have h3 : casimir4D 3 = 12 := by unfold casimir4D; norm_num
  have hf0 : (Nat.factorial 0 : ℝ) = 1 := by norm_num [Nat.factorial]
  have hf8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [h0, h1, h2, h3, hf0, hf8]; ring

private lemma flip_1 (J : ℕ) :
    flipJacobiCoeff J 1 =
      casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) * (casimir4D J - 12) *
        (casimir4D J - 20) / 362880 := by
  rw [flipJacobiCoeff_eq_casimir J 1]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  have h3 : casimir4D 3 = 12 := by unfold casimir4D; norm_num
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have hf1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num [Nat.factorial]
  have hf9 : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [h0, h1, h2, h3, h4, hf1, hf9]; ring

private lemma flip_2 (J : ℕ) :
    flipJacobiCoeff J 2 =
      casimir4D J * (casimir4D J - 2) * (casimir4D J - 6) * (casimir4D J - 12) *
        (casimir4D J - 20) * (casimir4D J - 30) / 7257600 := by
  rw [flipJacobiCoeff_eq_casimir J 2]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  have h0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have h1 : casimir4D 1 = 2 := by unfold casimir4D; norm_num
  have h2 : casimir4D 2 = 6 := by unfold casimir4D; norm_num
  have h3 : casimir4D 3 = 12 := by unfold casimir4D; norm_num
  have h4 : casimir4D 4 = 20 := by unfold casimir4D; norm_num
  have h5 : casimir4D 5 = 30 := by unfold casimir4D; norm_num
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf10 : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [h0, h1, h2, h3, h4, h5, hf2, hf10]; ring

/-- Bridge to `RealWorld4D.lean`: the degree-2 MHV crossing null is exact $-1/4$ times `X4Null`. -/
theorem mhvNull_2_1_eq_neg_quarter_X4Null {M : ℝ} (S : Gravity4DArcSpectrum M) :
    S.mhvNull 2 1 = -(1 / 4 : ℝ) * S.X4Null := by
  unfold Gravity4DArcSpectrum.mhvNull Gravity4DArcSpectrum.X4Null
  rw [← S.arcAvg_smul]
  have hs : ∀ z : ℝ, ∀ J : ℕ, mhvNullKernelS 2 1 z J =
      -(1 / 4 : ℝ) * (casimir4D J * (casimir4D J - 6) * z ^ 2) := by
    intro z J
    unfold mhvNullKernelS taylorAtomS
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    rw [jacobi0_1, jacobi0_2]
    norm_num; ring
  have hu : ∀ z : ℝ, ∀ J : ℕ, 4 ≤ J → mhvNullKernelU 2 1 z J =
      -(1 / 4 : ℝ) * ((casimir4D J ^ 2 - 50 * casimir4D J + 596) * z ^ 2) := by
    intro z J hJ
    unfold mhvNullKernelU taylorAtomU
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [jacobi8_0, jacobi8_1 hJ, jacobi8_2 hJ]
    norm_num; ring
  unfold Gravity4DArcSpectrum.arcAvg
  congr 1
  · congr 1
    refine List.map_congr_left fun st _ => ?_
    rw [hs]
  · congr 1
    refine List.map_congr_left fun st _ => ?_
    rw [hu _ _ st.hJ]

/-! ### Part II: Pure-Integer Homogeneous Bernstein Positivity Engine -/

namespace WorldRecordCert

/-- Evaluate a real-coefficient polynomial in Horner ascending form: `[c₀, c₁, ...] ↦ c₀ + x(c₁ + ...)`. -/
def evalPolyR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyR cs x

/-- Evaluate an integer-coefficient polynomial in Horner ascending form. -/
def evalPolyZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPolyZ cs x

/-- Evaluate a homogeneous polynomial `[b₀, b₁, ..., b_N]` at `(a, b)`:
$\sum_{i=0}^{N} b_i \, a^i b^{N - i}$. -/
def evalHomogR : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [c], _, _ => c
  | c :: cs, a, b => c * b ^ cs.length + a * evalHomogR cs a b

/-- Integer-coefficient version of `evalHomogR`. -/
def evalHomogZ : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [c], _, _ => (c : ℝ)
  | c :: cs, a, b => (c : ℝ) * b ^ cs.length + a * evalHomogZ cs a b

lemma evalHomogZ_eq_map (p : List ℤ) (a b : ℝ) :
    evalHomogZ p a b = evalHomogR (p.map (fun x : ℤ => (x : ℝ))) a b := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      simp only [List.map_cons, evalHomogZ, evalHomogR, List.length_map, List.length_cons] at ih ⊢
      rw [ih]

lemma evalHomogR_append_singleton (p : List ℝ) (d a b : ℝ) (hp : p ≠ []) :
    evalHomogR (p ++ [d]) a b = b * evalHomogR p a b + d * a ^ p.length := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [List.singleton_append, evalHomogR, List.length_singleton, pow_one]
      ring
    | cons c' cs' =>
      have hne : c' :: cs' ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      simp only [List.cons_append]
      change c * b ^ ((c' :: cs') ++ [d]).length + a * evalHomogR ((c' :: cs') ++ [d]) a b =
        b * (c * b ^ (c' :: cs').length + a * evalHomogR (c' :: cs') a b) +
          d * a ^ (c :: c' :: cs').length
      rw [hih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ, pow_succ]
      ring

lemma evalHomogR_zero_cons (p : List ℝ) (a b : ℝ) (hp : p ≠ []) :
    evalHomogR (0 :: p) a b = a * evalHomogR p a b := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons c cs => simp [evalHomogR]

/-- Pointwise addition of two `List ℝ`. -/
def zipAddR : List ℝ → List ℝ → List ℝ
  | x :: xs, y :: ys => (x + y) :: zipAddR xs ys
  | [], ys => ys
  | xs, [] => xs

/-- Pointwise addition of two `List ℤ`. -/
def zipAddZ : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x + y) :: zipAddZ xs ys
  | [], ys => ys
  | xs, [] => xs

lemma zipAddZ_length (p q : List ℤ) (h : p.length = q.length) :
    (zipAddZ p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [zipAddZ]
  | cons x xs ih =>
    cases q with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [zipAddZ, ih ys h]

lemma zipAddZ_map (p q : List ℤ) :
    (zipAddZ p q).map (fun x : ℤ => (x : ℝ)) =
      zipAddR (p.map (fun x : ℤ => (x : ℝ))) (q.map (fun x : ℤ => (x : ℝ))) := by
  induction p generalizing q with
  | nil => cases q <;> simp [zipAddZ, zipAddR]
  | cons x xs ih =>
    cases q with
    | nil => simp [zipAddZ, zipAddR]
    | cons y ys => simp [zipAddZ, zipAddR, ih ys]

lemma zipAddR_length (p q : List ℝ) (h : p.length = q.length) :
    (zipAddR p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [zipAddR]
  | cons x xs ih =>
    cases q with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [zipAddR, ih ys h]

lemma evalHomogR_zipAddR (p q : List ℝ) (hlen : p.length = q.length) (a b : ℝ) :
    evalHomogR (zipAddR p q) a b = evalHomogR p a b + evalHomogR q a b := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [zipAddR, evalHomogR]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases q with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [zipAddR, evalHomogR]
        | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          have hsub := ih (y' :: ys') hlen
          have hzl := zipAddR_length (x' :: xs') (y' :: ys') hlen
          change (x + y) * b ^ (zipAddR (x' :: xs') (y' :: ys')).length +
              a * evalHomogR (zipAddR (x' :: xs') (y' :: ys')) a b =
            (x * b ^ (x' :: xs').length + a * evalHomogR (x' :: xs') a b) +
            (y * b ^ (y' :: ys').length + a * evalHomogR (y' :: ys') a b)
          rw [hzl, hlen, hsub]
          ring

/-- Pure-integer homogeneous Bernstein conversion auxiliary step:
elevates `acc` from degree $k$ to $k + 1$ via `zipAddZ (acc ++ [d]) (0 :: acc)` with ZERO multiplications! -/
def toBernAuxZ (acc : List ℤ) : List ℤ → List ℤ
  | [] => acc
  | d :: rest => toBernAuxZ (zipAddZ (acc ++ [d]) (0 :: acc)) rest

/-- Pure-integer 1D Bernstein transform on $[0, 1]$: converts ascending monomial coefficients
$[d_0, d_1, \dots, d_N]$ to homogeneous Bernstein coefficients $[B_0, B_1, \dots, B_N]$ such that
$\sum_{e=0}^N d_e u^e = \sum_{i=0}^N B_i u^i (1 - u)^{N - i}$. -/
def toBernZ : List ℤ → List ℤ
  | [] => []
  | d :: rest => toBernAuxZ [d] rest

lemma toBernAuxZ_sound (acc rest : List ℤ) (hacc : acc ≠ []) (u : ℝ) :
    evalHomogZ (toBernAuxZ acc rest) u (1 - u) =
      evalHomogZ acc u (1 - u) + u ^ acc.length * evalPolyZ rest u := by
  induction rest generalizing acc with
  | nil => simp [toBernAuxZ, evalPolyZ]
  | cons d rest' ih =>
    simp only [toBernAuxZ, evalPolyZ]
    set acc' : List ℤ := zipAddZ (acc ++ [d]) (0 :: acc)
    have hlen_eq : (acc ++ [d]).length = (0 :: acc).length := by simp
    have hacc'_len : acc'.length = acc.length + 1 := by
      dsimp [acc']
      rw [zipAddZ_length _ _ hlen_eq]; simp
    have hacc'_ne : acc' ≠ [] := by
      intro h; rw [h] at hacc'_len; simp at hacc'_len
    rw [ih acc' hacc'_ne, hacc'_len]
    have hstep : evalHomogZ acc' u (1 - u) = evalHomogZ acc u (1 - u) + (d : ℝ) * u ^ acc.length := by
      dsimp [acc']
      rw [evalHomogZ_eq_map, zipAddZ_map]
      have hlen_map : ((acc ++ [d]).map (fun x : ℤ => (x : ℝ))).length =
          ((0 :: acc).map (fun x : ℤ => (x : ℝ))).length := by simp
      rw [evalHomogR_zipAddR _ _ hlen_map]
      have hmap_ne : acc.map (fun x : ℤ => (x : ℝ)) ≠ [] := by
        intro h; exact hacc (List.map_eq_nil_iff.mp h)
      simp only [List.map_append, List.map_cons, List.map_nil, Int.cast_zero]
      rw [evalHomogR_append_singleton _ _ _ _ hmap_ne, evalHomogR_zero_cons _ _ _ hmap_ne]
      rw [List.length_map, ← evalHomogZ_eq_map]
      ring
    rw [hstep, pow_succ]
    ring

/-- **Exact 1D Integer Bernstein Identity**: for ANY list `ds : List ℤ` and ANY $u \in \mathbb{R}$,
`evalHomogZ (toBernZ ds) u (1 - u) = evalPolyZ ds u`. -/
theorem toBernZ_sound (ds : List ℤ) (u : ℝ) :
    evalHomogZ (toBernZ ds) u (1 - u) = evalPolyZ ds u := by
  cases ds with
  | nil => simp [toBernZ, evalHomogZ, evalPolyZ]
  | cons d rest =>
    simp only [toBernZ, evalPolyZ]
    rw [toBernAuxZ_sound [d] rest (List.cons_ne_nil _ _) u]
    simp [evalHomogZ]

lemma evalHomogR_nonneg {p : List ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hall : ∀ x ∈ p, 0 ≤ x) : 0 ≤ evalHomogR p a b := by
  induction p with
  | nil => simp [evalHomogR]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [evalHomogR]
      exact hall c (List.mem_cons_self ..)
    | cons c' cs' =>
      simp only [evalHomogR]
      have hc : 0 ≤ c := hall c (List.mem_cons_self ..)
      have hrest : 0 ≤ evalHomogR (c' :: cs') a b :=
        ih (fun x hx => hall x (List.mem_cons_of_mem c hx))
      exact add_nonneg (mul_nonneg hc (pow_nonneg hb _)) (mul_nonneg ha hrest)

/-- **1D Pure-Integer Bernstein Positivity Soundness Theorem**:
if every entry of `toBernZ ds` is nonnegative (`ds` checked by kernel `decide`),
then `0 ≤ evalPolyZ ds u` for EVERY $u \in [0, 1]$! -/
theorem evalPolyZ_nonneg_of_toBernZ {ds : List ℤ}
    (h : (toBernZ ds).all (fun x => decide (0 ≤ x)) = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ evalPolyZ ds u := by
  rw [← toBernZ_sound ds u, evalHomogZ_eq_map]
  refine evalHomogR_nonneg hu0 (sub_nonneg.mpr hu1) ?_
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hdec : decide (0 ≤ x) = true := List.all_eq_true.mp h x hx
  have hx0 : 0 ≤ x := of_decide_eq_true hdec
  exact_mod_cast hx0

/-! #### 2D Pure-Integer Bivariate Bernstein Engine -/

/-- Pointwise addition of two matrices (`List (List ℤ)`). -/
def zipAdd2D : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | r1 :: rs1, r2 :: rs2 => zipAddZ r1 r2 :: zipAdd2D rs1 rs2
  | [], rs2 => rs2
  | rs1, [] => rs1

lemma zipAdd2D_length (A B : List (List ℤ)) (h : A.length = B.length) :
    (zipAdd2D A B).length = A.length := by
  induction A generalizing B with
  | nil => cases B <;> simp_all [zipAdd2D]
  | cons r1 rs1 ih =>
    cases B with
    | nil => simp at h
    | cons r2 rs2 =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [zipAdd2D, ih rs2 h]

/-- 2D homogeneous Bernstein evaluation: $\sum_{i,j} B_{i,j} u^i (1-u)^{N_1-i} v^j (1-v)^{N_2-j}$. -/
def evalHomog2D (M : List (List ℤ)) (u₁ b₁ u₂ b₂ : ℝ) : ℝ :=
  evalHomogR (M.map (fun row => evalHomogZ row u₂ b₂)) u₁ b₁

/-- 2D monomial polynomial evaluation: $\sum_{p, q} D_{p, q} u^p v^q$. -/
def evalPoly2DZ (M : List (List ℤ)) (u v : ℝ) : ℝ :=
  evalPolyR (M.map (fun row => evalPolyZ row v)) u

/-- Outer Bernstein pass over rows (all rows have the same length `w`). -/
def toBern2DAux (zrow : List ℤ) (acc : List (List ℤ)) : List (List ℤ) → List (List ℤ)
  | [] => acc
  | r :: rest => toBern2DAux zrow (zipAdd2D (acc ++ [r]) (zrow :: acc)) rest

/-- **Pure-Integer 2D Bivariate Bernstein Transform**: converts a rectangular matrix of monomial
coefficients $D_{p,q}$ ($0 \le p \le N_1, 0 \le q \le N_2$) to exact integer bivariate Bernstein
coefficients $B_{i,j}$ on $[0, 1] \times [0, 1]$ using pure integer additions! -/
def toBern2D (rows : List (List ℤ)) : List (List ℤ) :=
  match rows.map toBernZ with
  | [] => []
  | r :: rest => toBern2DAux (List.replicate r.length 0) [r] rest

lemma evalHomogZ_replicate_zero (n : ℕ) (a b : ℝ) :
    evalHomogZ (List.replicate n 0) a b = 0 := by
  induction n with
  | zero => simp [evalHomogZ]
  | succ k ih =>
    cases k with
    | zero => simp [evalHomogZ]
    | succ k' =>
      change (0 : ℝ) * b ^ (List.replicate (k' + 1) 0).length +
        a * evalHomogZ (List.replicate (k' + 1) 0) a b = 0
      rw [ih]; ring

lemma toBernAuxZ_length (acc rest : List ℤ) :
    (toBernAuxZ acc rest).length = acc.length + rest.length := by
  induction rest generalizing acc with
  | nil => simp [toBernAuxZ]
  | cons d rest' ih =>
    simp only [toBernAuxZ]
    rw [ih]
    have hlen : (acc ++ [d]).length = (0 :: acc).length := by simp
    rw [zipAddZ_length _ _ hlen]
    simp; omega

lemma toBernZ_length (ds : List ℤ) : (toBernZ ds).length = ds.length := by
  cases ds with
  | nil => rfl
  | cons d rest =>
    simp [toBernZ, toBernAuxZ_length]
    omega

lemma evalHomogZ_zipAddZ (p q : List ℤ) (h : p.length = q.length) (a b : ℝ) :
    evalHomogZ (zipAddZ p q) a b = evalHomogZ p a b + evalHomogZ q a b := by
  rw [evalHomogZ_eq_map, zipAddZ_map]
  have hm : (p.map (fun x : ℤ => (x : ℝ))).length = (q.map (fun x : ℤ => (x : ℝ))).length := by
    simp [h]
  rw [evalHomogR_zipAddR _ _ hm, ← evalHomogZ_eq_map, ← evalHomogZ_eq_map]

lemma zipAdd2D_map_evalHomogZ (A B : List (List ℤ)) (w : ℕ)
    (hlen : A.length = B.length)
    (hA : ∀ r ∈ A, r.length = w) (hB : ∀ r ∈ B, r.length = w) (u₂ b₂ : ℝ) :
    (zipAdd2D A B).map (fun r => evalHomogZ r u₂ b₂) =
      zipAddR (A.map (fun r => evalHomogZ r u₂ b₂)) (B.map (fun r => evalHomogZ r u₂ b₂)) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp [zipAdd2D, zipAddR]
    | cons _ _ => simp at hlen
  | cons r1 rs1 ih =>
    cases B with
    | nil => simp at hlen
    | cons r2 rs2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [zipAdd2D, List.map_cons, zipAddR]
      congr 1
      · have hr1 := hA r1 (List.mem_cons_self ..)
        have hr2 := hB r2 (List.mem_cons_self ..)
        exact evalHomogZ_zipAddZ r1 r2 (by omega) u₂ b₂
      · exact ih rs2 hlen (fun r hr => hA r (List.mem_cons_of_mem _ hr))
          (fun r hr => hB r (List.mem_cons_of_mem _ hr))

lemma zipAdd2D_row_length (A B : List (List ℤ)) (w : ℕ)
    (hlen : A.length = B.length)
    (hA : ∀ r ∈ A, r.length = w) (hB : ∀ r ∈ B, r.length = w) :
    ∀ r ∈ zipAdd2D A B, r.length = w := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp [zipAdd2D]
    | cons _ _ => simp at hlen
  | cons r1 rs1 ih =>
    cases B with
    | nil => simp at hlen
    | cons r2 rs2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro r hr
      simp only [zipAdd2D, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · have hr1 := hA r1 (List.mem_cons_self ..)
        have hr2 := hB r2 (List.mem_cons_self ..)
        rw [zipAddZ_length r1 r2 (by omega), hr1]
      · exact ih rs2 hlen (fun x hx => hA x (List.mem_cons_of_mem _ hx))
          (fun x hx => hB x (List.mem_cons_of_mem _ hx)) r hr'

lemma toBern2DAux_sound (w : ℕ) (acc rest : List (List ℤ))
    (hacc_ne : acc ≠ [])
    (hacc_w : ∀ r ∈ acc, r.length = w)
    (hrest_w : ∀ r ∈ rest, r.length = w) (u v : ℝ) :
    evalHomog2D (toBern2DAux (List.replicate w 0) acc rest) u (1 - u) v (1 - v) =
      evalHomog2D acc u (1 - u) v (1 - v) +
        u ^ acc.length * evalPolyR (rest.map (fun r => evalHomogZ r v (1 - v))) u := by
  induction rest generalizing acc with
  | nil => simp [toBern2DAux, evalPolyR]
  | cons r rest' ih =>
    simp only [toBern2DAux, List.map_cons, evalPolyR]
    set zrow : List ℤ := List.replicate w 0
    set acc' : List (List ℤ) := zipAdd2D (acc ++ [r]) (zrow :: acc)
    have hlen_eq : (acc ++ [r]).length = (zrow :: acc).length := by simp
    have hacc'_len : acc'.length = acc.length + 1 := by
      dsimp [acc']; rw [zipAdd2D_length _ _ hlen_eq]; simp
    have hacc'_ne : acc' ≠ [] := by
      intro h; rw [h] at hacc'_len; simp at hacc'_len
    have hr_w : r.length = w := hrest_w r (List.mem_cons_self ..)
    have hA_w : ∀ x ∈ acc ++ [r], x.length = w := by
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc_w x hx
      · exact hr_w
    have hB_w : ∀ x ∈ zrow :: acc, x.length = w := by
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [zrow]
      · exact hacc_w x hx
    have hacc'_w : ∀ x ∈ acc', x.length = w :=
      zipAdd2D_row_length _ _ w hlen_eq hA_w hB_w
    rw [ih acc' hacc'_ne hacc'_w (fun x hx => hrest_w x (List.mem_cons_of_mem _ hx)), hacc'_len]
    have hstep : evalHomog2D acc' u (1 - u) v (1 - v) =
        evalHomog2D acc u (1 - u) v (1 - v) + evalHomogZ r v (1 - v) * u ^ acc.length := by
      unfold evalHomog2D
      dsimp [acc']
      rw [zipAdd2D_map_evalHomogZ _ _ w hlen_eq hA_w hB_w]
      have hm_len : ((acc ++ [r]).map (fun x => evalHomogZ x v (1 - v))).length =
          ((zrow :: acc).map (fun x => evalHomogZ x v (1 - v))).length := by simp
      rw [evalHomogR_zipAddR _ _ hm_len]
      have hmap_ne : acc.map (fun x => evalHomogZ x v (1 - v)) ≠ [] := by
        intro h; exact hacc_ne (List.map_eq_nil_iff.mp h)
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [evalHomogZ_replicate_zero]
      rw [evalHomogR_append_singleton _ _ _ _ hmap_ne, evalHomogR_zero_cons _ _ _ hmap_ne]
      rw [List.length_map]
      ring
    rw [hstep, pow_succ]
    ring

/-- **Exact 2D Integer Bivariate Bernstein Identity**:
for any rectangular matrix `M : List (List ℤ)` (all rows equal length `w`) and ANY $u, v \in \mathbb{R}$,
`evalHomog2D (toBern2D M) u (1 - u) v (1 - v) = evalPoly2DZ M u v`. -/
theorem toBern2D_sound (M : List (List ℤ)) (w : ℕ) (hw : ∀ r ∈ M, r.length = w) (u v : ℝ) :
    evalHomog2D (toBern2D M) u (1 - u) v (1 - v) = evalPoly2DZ M u v := by
  unfold toBern2D evalPoly2DZ
  cases M with
  | nil => simp [evalHomog2D, evalHomogR, evalPolyR]
  | cons r0 rest =>
    simp only [List.map_cons, evalPolyR]
    have hr0_len : (toBernZ r0).length = w := by
      rw [toBernZ_length, hw r0 (List.mem_cons_self ..)]
    rw [hr0_len]
    have hrest_w : ∀ x ∈ rest.map toBernZ, x.length = w := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨r, hr, rfl⟩
      rw [toBernZ_length, hw r (List.mem_cons_of_mem _ hr)]
    rw [toBern2DAux_sound w [toBernZ r0] (rest.map toBernZ) (List.cons_ne_nil _ _)
      (by intro x hx; simp at hx; subst hx; exact hr0_len) hrest_w u v]
    have h1 : evalHomog2D [toBernZ r0] u (1 - u) v (1 - v) = evalPolyZ r0 v := by
      simp [evalHomog2D, evalHomogR, toBernZ_sound]
    have h2 : (rest.map toBernZ).map (fun r => evalHomogZ r v (1 - v)) =
        rest.map (fun r => evalPolyZ r v) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      exact toBernZ_sound r v
    rw [h1, h2]
    simp

/-- **2D Pure-Integer Bivariate Bernstein Positivity Soundness Theorem**:
if every entry of `toBern2D M` is nonnegative (verified by pure kernel `decide`),
then `0 ≤ evalPoly2DZ M u v` for EVERY $(u, v) \in [0, 1]^2$! -/
theorem evalPoly2DZ_nonneg_of_toBern2D {M : List (List ℤ)} {w : ℕ}
    (hw : ∀ r ∈ M, r.length = w)
    (h : (toBern2D M).all (fun row => row.all (fun x => decide (0 ≤ x))) = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2DZ M u v := by
  rw [← toBern2D_sound M w hw u v]
  unfold evalHomog2D
  refine evalHomogR_nonneg hu0 (sub_nonneg.mpr hu1) ?_
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨row, hrow, rfl⟩
  rw [evalHomogZ_eq_map]
  refine evalHomogR_nonneg hv0 (sub_nonneg.mpr hv1) ?_
  intro z hz
  rw [List.mem_map] at hz
  rcases hz with ⟨x, hx, rfl⟩
  have hrow_ok := List.all_eq_true.mp h row hrow
  have hx_ok := of_decide_eq_true (List.all_eq_true.mp hrow_ok x hx)
  exact_mod_cast hx_ok

/-! #### Quarter-Interval Shift & High-Spin Compactification ($J \ge 16$) -/

/-- Exact integer polynomial multiplication (ascending powers). -/
def mulPolyZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => zipAddZ (bs.map (fun b => a * b)) (0 :: mulPolyZ as bs)

/-- Exact integer polynomial power. -/
def powPolyZ (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulPolyZ p (powPolyZ p n)

lemma evalPolyZ_zipAddZ (p q : List ℤ) (x : ℝ) :
    evalPolyZ (zipAddZ p q) x = evalPolyZ p x + evalPolyZ q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [zipAddZ, evalPolyZ]
  | cons a as ih =>
    cases q with
    | nil => simp [zipAddZ, evalPolyZ]
    | cons b bs =>
      simp only [zipAddZ, evalPolyZ, ih bs, Int.cast_add]
      ring

lemma evalPolyZ_scale (a : ℤ) (bs : List ℤ) (x : ℝ) :
    evalPolyZ (bs.map (fun b => a * b)) x = (a : ℝ) * evalPolyZ bs x := by
  induction bs with
  | nil => simp [evalPolyZ]
  | cons b bs ih =>
    simp only [List.map_cons, evalPolyZ, ih, Int.cast_mul]
    ring

lemma evalPolyZ_mulPolyZ (p q : List ℤ) (x : ℝ) :
    evalPolyZ (mulPolyZ p q) x = evalPolyZ p x * evalPolyZ q x := by
  induction p with
  | nil => simp [mulPolyZ, evalPolyZ]
  | cons a as ih =>
    simp only [mulPolyZ, evalPolyZ_zipAddZ, evalPolyZ_scale, evalPolyZ, ih, Int.cast_zero, zero_add]
    ring

lemma evalPolyZ_powPolyZ (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalPolyZ (powPolyZ p n) x = (evalPolyZ p x) ^ n := by
  induction n with
  | zero => simp [powPolyZ, evalPolyZ]
  | succ k ih =>
    simp only [powPolyZ, evalPolyZ_mulPolyZ, ih, pow_succ']

/-- Exact bivariate polynomial evaluation in `(z, C)` for a triangular table `A : List (List ℤ)`
(row `k` is the ascending `C`-polynomial multiplying `z^k`). -/
def evalBivarZC (A : List (List ℤ)) (z C : ℝ) : ℝ :=
  evalPolyR (A.map (fun row => evalPolyZ row C)) z

/-- Evaluate `A` at a fixed integer Casimir value `C : ℤ`, yielding a univariate `z`-polynomial. -/
def evalPolyZAtZ (p : List ℤ) (C : ℤ) : ℤ :=
  match p with
  | [] => 0
  | a :: as => a + C * evalPolyZAtZ as C

lemma evalPolyZAtZ_eq (p : List ℤ) (C : ℤ) :
    (evalPolyZAtZ p C : ℝ) = evalPolyZ p (C : ℝ) := by
  induction p with
  | nil => simp [evalPolyZAtZ, evalPolyZ]
  | cons a as ih =>
    simp only [evalPolyZAtZ, evalPolyZ, Int.cast_add, Int.cast_mul, ih]

/-- Evaluate triangular `A` at integer Casimir `C`, giving ascending `z`-coefficients. -/
def evalBivarAtC (A : List (List ℤ)) (C : ℤ) : List ℤ :=
  A.map (fun row => evalPolyZAtZ row C)

lemma evalPolyZ_evalBivarAtC (A : List (List ℤ)) (C : ℤ) (z : ℝ) :
    evalPolyZ (evalBivarAtC A C) z = evalBivarZC A z (C : ℝ) := by
  unfold evalBivarAtC evalBivarZC
  induction A with
  | nil => simp [evalPolyZ, evalPolyR]
  | cons r rs ih =>
    simp only [List.map_cons, evalPolyZ, evalPolyR, evalPolyZAtZ_eq, ih]

/-- Exact integer quarter-interval shift of a degree-$\le 6$ polynomial `cs` on $[a/4, (a+1)/4]$:
computes the integer polynomial representing $4^6 \cdot P((a + u)/4)$. -/
def shiftQuarter6 (cs : List ℤ) (a : ℤ) : List ℤ :=
  let rec go (k : ℕ) : List ℤ → List ℤ
    | [] => []
    | c :: rest =>
      let term := (powPolyZ [a, 1] k).map (fun v => c * (4 ^ (6 - k) : ℤ) * v)
      zipAddZ term (go (k + 1) rest)
  go 0 cs

lemma shiftQuarter6_go_sound (cs : List ℤ) (a : ℤ) (k : ℕ) (hk : k + cs.length ≤ 7) (u : ℝ) :
    evalPolyZ (shiftQuarter6.go a k cs) u =
      (4 : ℝ) ^ (6 - k) * ((a : ℝ) + u) ^ k * evalPolyZ cs (((a : ℝ) + u) / 4) := by
  induction cs generalizing k with
  | nil => simp [shiftQuarter6.go, evalPolyZ]
  | cons c rest ih =>
    simp only [List.length_cons] at hk
    simp only [shiftQuarter6.go, evalPolyZ_zipAddZ, evalPolyZ_scale, evalPolyZ_powPolyZ, evalPolyZ]
    rw [ih (k + 1) (by omega)]
    have hk6 : k ≤ 6 := by omega
    cases rest with
    | nil =>
      simp only [evalPolyZ, mul_zero, add_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      ring
    | cons r' rs' =>
      have hk5 : k + 1 ≤ 6 := by simp at hk; omega
      have hpow4 : (4 : ℝ) ^ (6 - k) = 4 * (4 : ℝ) ^ (6 - (k + 1)) := by
        have : 6 - k = (6 - (k + 1)) + 1 := by omega
        rw [this, pow_succ']
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      rw [hpow4]
      ring

lemma shiftQuarter6_sound (cs : List ℤ) (hlen : cs.length ≤ 7) (a : ℤ) (u : ℝ) :
    evalPolyZ (shiftQuarter6 cs a) u = (4 : ℝ) ^ 6 * evalPolyZ cs (((a : ℝ) + u) / 4) := by
  unfold shiftQuarter6
  have h := shiftQuarter6_go_sound cs a 0 (by omega) u
  simpa using h

/-- **Low-Spin Quarter-Mesh Positivity Theorem**:
if `shiftQuarter6 (evalBivarAtC A C)` has all nonnegative Bernstein coefficients on all 4 quarters
$a \in \{0, 1, 2, 3\}$, then `0 ≤ evalBivarZC A z C` for ALL $z \in [0, 1]$! -/
theorem evalBivarZC_nonneg_of_quarters {A : List (List ℤ)} (hA : A.length ≤ 7) (C : ℤ)
    (h0 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 0)).all (fun x => decide (0 ≤ x)) = true)
    (h1 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 1)).all (fun x => decide (0 ≤ x)) = true)
    (h2 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 2)).all (fun x => decide (0 ≤ x)) = true)
    (h3 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 3)).all (fun x => decide (0 ≤ x)) = true)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ evalBivarZC A z (C : ℝ) := by
  rw [← evalPolyZ_evalBivarAtC]
  have hlen : (evalBivarAtC A C).length ≤ 7 := by simp [evalBivarAtC, hA]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ 6 := by positivity
  have hquarter : ∀ a : ℤ,
      (toBernZ (shiftQuarter6 (evalBivarAtC A C) a)).all (fun x => decide (0 ≤ x)) = true →
      (a : ℝ) / 4 ≤ z → z ≤ ((a : ℝ) + 1) / 4 →
      0 ≤ evalPolyZ (evalBivarAtC A C) z := by
    intro a ha hlo hhi
    set u : ℝ := 4 * z - (a : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hzu : ((a : ℝ) + u) / 4 = z := by dsimp [u]; ring
    have hnn := evalPolyZ_nonneg_of_toBernZ ha hu0 hu1
    rw [shiftQuarter6_sound _ hlen a u, hzu] at hnn
    nlinarith
  by_cases c1 : z ≤ 1 / 4
  · exact hquarter 0 h0 (by norm_num; linarith) (by norm_num; linarith)
  · by_cases c2 : z ≤ 1 / 2
    · exact hquarter 1 h1 (by norm_num; linarith) (by norm_num; linarith)
    · by_cases c3 : z ≤ 3 / 4
      · exact hquarter 2 h2 (by norm_num; linarith) (by norm_num; linarith)
      · exact hquarter 3 h3 (by norm_num; linarith) (by norm_num; linarith)

/-! #### High-Spin Tail Compactification ($J \ge 16$, ALL $J \in \mathbb{N}$ up to $\infty$!) -/

/-- Pad a `List ℤ` on the right with zeros to length `n`. -/
def padTo (n : ℕ) (l : List ℤ) : List ℤ :=
  l ++ List.replicate (n - l.length) 0

lemma padTo_length (n : ℕ) (l : List ℤ) (hl : l.length ≤ n) : (padTo n l).length = n := by
  unfold padTo; simp; omega

lemma evalPolyZ_append_zeros (l : List ℤ) (m : ℕ) (x : ℝ) :
    evalPolyZ (l ++ List.replicate m 0) x = evalPolyZ l x := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction m with
    | zero => simp [evalPolyZ]
    | succ k ih =>
      simp only [List.replicate_succ, evalPolyZ, Int.cast_zero, zero_add, ih, mul_zero]
  | cons a as ih =>
    simp only [List.cons_append, evalPolyZ, ih]

lemma evalPolyZ_padTo (n : ℕ) (l : List ℤ) (x : ℝ) :
    evalPolyZ (padTo n l) x = evalPolyZ l x :=
  evalPolyZ_append_zeros l (n - l.length) x

/-- Outer product of two polynomials `sp` (length 7) and `tp` (length 13) scaled by `coeff`:
produces a $7 \times 13$ integer matrix representing `coeff * evalPolyZ sp u * evalPolyZ tp v`. -/
def outerPoly7x13 (coeff : ℤ) (sp tp : List ℤ) : List (List ℤ) :=
  let sp7 := padTo 7 sp
  let tp13 := padTo 13 tp
  sp7.map (fun s => tp13.map (fun t => coeff * s * t))

lemma outerPoly7x13_rows_len (coeff : ℤ) (sp tp : List ℤ) (htp : tp.length ≤ 13) :
    ∀ r ∈ outerPoly7x13 coeff sp tp, r.length = 13 := by
  intro r hr
  unfold outerPoly7x13 at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨s, _, rfl⟩
  rw [List.length_map, padTo_length 13 tp htp]

lemma outerPoly7x13_len (coeff : ℤ) (sp tp : List ℤ) (hsp : sp.length ≤ 7) :
    (outerPoly7x13 coeff sp tp).length = 7 := by
  unfold outerPoly7x13
  rw [List.length_map, padTo_length 7 sp hsp]

lemma evalPolyR_scale (c : ℝ) (l : List ℝ) (x : ℝ) :
    evalPolyR (l.map (fun a => c * a)) x = c * evalPolyR l x := by
  induction l with
  | nil => simp [evalPolyR]
  | cons a as ih => simp only [List.map_cons, evalPolyR, ih]; ring

lemma evalPolyR_map_mul_right (c : ℝ) (l : List ℤ) (x : ℝ) :
    evalPolyR (l.map (fun s : ℤ => (s : ℝ) * c)) x = evalPolyZ l x * c := by
  induction l with
  | nil => simp [evalPolyR, evalPolyZ]
  | cons s ss ih => simp only [List.map_cons, evalPolyR, evalPolyZ, ih]; ring

lemma evalPoly2DZ_outerPoly7x13 (coeff : ℤ) (sp tp : List ℤ) (u v : ℝ) :
    evalPoly2DZ (outerPoly7x13 coeff sp tp) u v =
      (coeff : ℝ) * evalPolyZ sp u * evalPolyZ tp v := by
  unfold evalPoly2DZ outerPoly7x13
  rw [List.map_map]
  have hrow : (fun s : ℤ => evalPolyZ ((padTo 13 tp).map (fun t => coeff * s * t)) v) =
      (fun s : ℤ => (s : ℝ) * ((coeff : ℝ) * evalPolyZ tp v)) := by
    ext s
    have h1 : (padTo 13 tp).map (fun t => coeff * s * t) =
        (padTo 13 tp).map (fun t => (coeff * s) * t) := rfl
    rw [h1, evalPolyZ_scale, evalPolyZ_padTo]
    push_cast; ring
  have hcomp : ((fun row => evalPolyZ row v) ∘ (fun s : ℤ => (padTo 13 tp).map (fun t => coeff * s * t))) =
      (fun s : ℤ => (s : ℝ) * ((coeff : ℝ) * evalPolyZ tp v)) := by
    ext s; exact congrFun hrow s
  rw [hcomp, evalPolyR_map_mul_right, evalPolyZ_padTo]
  ring

/-- Zero $7 \times 13$ integer matrix. -/
def zeroMat7x13 : List (List ℤ) := List.replicate 7 (List.replicate 13 0)

lemma evalPolyZ_replicate_zero (m : ℕ) (x : ℝ) :
    evalPolyZ (List.replicate m 0) x = 0 := by
  induction m with
  | zero => simp [evalPolyZ]
  | succ k ih => simp [List.replicate_succ, evalPolyZ, ih]

lemma evalPoly2DZ_zeroMat7x13 (u v : ℝ) : evalPoly2DZ zeroMat7x13 u v = 0 := by
  unfold evalPoly2DZ zeroMat7x13
  rw [List.map_replicate, evalPolyZ_replicate_zero]
  simp [evalPolyR]

lemma evalPoly2DZ_zipAdd2D (A B : List (List ℤ)) (u v : ℝ) :
    evalPoly2DZ (zipAdd2D A B) u v = evalPoly2DZ A u v + evalPoly2DZ B u v := by
  unfold evalPoly2DZ
  induction A generalizing B with
  | nil => cases B <;> simp [zipAdd2D, evalPolyR]
  | cons r1 rs1 ih =>
    cases B with
    | nil => simp [zipAdd2D, evalPolyR]
    | cons r2 rs2 =>
      simp only [zipAdd2D, List.map_cons, evalPolyR, evalPolyZ_zipAddZ, ih rs2]
      ring

/-- Compactified $s$-basis polynomial $(a + u)^k ((4 - a) - u)^{6 - k}$ (degree 6 in $u$). -/
def sPoly6 (a : ℤ) (k : ℕ) : List ℤ :=
  mulPolyZ (powPolyZ [a, 1] k) (powPolyZ [4 - a, -1] (6 - k))

/-- Compactified $t$-basis polynomial $v^{2k - 2n} (16 + v)^n$ (degree $\le 12$ in $v$). -/
def tPoly12 (k n : ℕ) : List ℤ :=
  List.replicate (2 * k - 2 * n) 0 ++ powPolyZ [16, 1] n

lemma zipAddZ_length_le (x y : List ℤ) : (zipAddZ x y).length ≤ max x.length y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [zipAddZ]
  | cons u us ih =>
    cases y with
    | nil => simp [zipAddZ]
    | cons v vs => simp only [zipAddZ, List.length_cons]; have := ih vs; omega

lemma powPolyZ_ne_nil (a b : ℤ) (n : ℕ) : powPolyZ [a, b] n ≠ [] := by
  induction n with
  | zero => simp [powPolyZ]
  | succ k ih =>
    simp only [powPolyZ, mulPolyZ]
    cases h : powPolyZ [a, b] k with
    | nil => exact (ih h).elim
    | cons x xs => simp [zipAddZ]

lemma powPolyZ_lin_length (a b : ℤ) (n : ℕ) : (powPolyZ [a, b] n).length ≤ n + 1 := by
  induction n with
  | zero => simp [powPolyZ]
  | succ k ih =>
    simp only [powPolyZ]
    have hqne : powPolyZ [a, b] k ≠ [] := powPolyZ_ne_nil a b k
    have hqpos : 1 ≤ (powPolyZ [a, b] k).length := List.length_pos_of_ne_nil hqne
    have hlen : ∀ q : List ℤ, 1 ≤ q.length → (mulPolyZ [a, b] q).length ≤ q.length + 1 := by
      intro q hq
      simp only [mulPolyZ]
      have h1 := zipAddZ_length_le (q.map (fun x => a * x))
        (0 :: zipAddZ (q.map (fun x => b * x)) [0])
      have h2 := zipAddZ_length_le (q.map (fun x => b * x)) [0]
      simp only [List.length_map, List.length_cons, List.length_nil] at h1 h2
      omega
    have := hlen (powPolyZ [a, b] k) hqpos
    omega

lemma mulPolyZ_length_pred (p q : List ℤ) (hp : p ≠ []) (hq : q ≠ []) :
    (mulPolyZ p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [mulPolyZ, List.length_singleton]
      have h1 := zipAddZ_length_le (q.map (fun b => a * b)) [0]
      have hqpos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
      simp only [List.length_map, List.length_singleton] at h1
      omega
    | cons a' as' =>
      have hne : a' :: as' ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      change (zipAddZ (q.map (fun b => a * b)) (0 :: mulPolyZ (a' :: as') q)).length ≤
        (a :: a' :: as').length + q.length - 1
      have h1 := zipAddZ_length_le (q.map (fun b => a * b)) (0 :: mulPolyZ (a' :: as') q)
      simp only [List.length_map, List.length_cons] at h1 hih ⊢
      omega

lemma sPoly6_length (a : ℤ) (k : ℕ) (hk : k ≤ 6) : (sPoly6 a k).length ≤ 7 := by
  unfold sPoly6
  have h1 := mulPolyZ_length_pred (powPolyZ [a, 1] k) (powPolyZ [4 - a, -1] (6 - k))
    (powPolyZ_ne_nil a 1 k) (powPolyZ_ne_nil (4 - a) (-1) (6 - k))
  have h2 := powPolyZ_lin_length a 1 k
  have h3 := powPolyZ_lin_length (4 - a) (-1) (6 - k)
  omega

lemma tPoly12_length (k n : ℕ) (hk : k ≤ 6) (hn : n ≤ k) : (tPoly12 k n).length ≤ 13 := by
  unfold tPoly12
  rw [List.length_append, List.length_replicate]
  have h1 := powPolyZ_lin_length 16 1 n
  omega

lemma evalPolyZ_sPoly6 (a : ℤ) (k : ℕ) (u : ℝ) :
    evalPolyZ (sPoly6 a k) u = ((a : ℝ) + u) ^ k * ((4 - (a : ℝ)) - u) ^ (6 - k) := by
  unfold sPoly6
  rw [evalPolyZ_mulPolyZ, evalPolyZ_powPolyZ, evalPolyZ_powPolyZ]
  have h1 : evalPolyZ [a, 1] u = (a : ℝ) + u := by simp [evalPolyZ]
  have h2 : evalPolyZ [4 - a, -1] u = (4 - (a : ℝ)) - u := by simp [evalPolyZ]; ring
  rw [h1, h2]

lemma evalPolyZ_replicate_zero_append (m : ℕ) (p : List ℤ) (v : ℝ) :
    evalPolyZ (List.replicate m 0 ++ p) v = v ^ m * evalPolyZ p v := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalPolyZ, Int.cast_zero, zero_add, ih, pow_succ']
    ring

lemma evalPolyZ_tPoly12 (k n : ℕ) (v : ℝ) :
    evalPolyZ (tPoly12 k n) v = v ^ (2 * k - 2 * n) * (16 + v) ^ n := by
  unfold tPoly12
  rw [evalPolyZ_replicate_zero_append, evalPolyZ_powPolyZ]
  have h1 : evalPolyZ [16, 1] v = 16 + v := by simp [evalPolyZ]
  rw [h1]

/-- Assemble the exact $7 \times 13$ integer matrix $D_{\text{tail}}(A, a)$ representing
$4^6 \cdot 16^{12} \cdot (1 - s)^6 \cdot F(z, J(J+1))$ on $s \in [a/4, (a+1)/4]$, $t \in [0, 1/16]$! -/
def tailDMatRow (a : ℤ) (k : ℕ) (row : List ℤ) : List (List ℤ) :=
  let sp := sPoly6 a k
  let s24 : ℤ := (24 : ℤ) ^ k
  let rec go (n : ℕ) : List ℤ → List (List ℤ)
    | [] => zeroMat7x13
    | c :: rest =>
      let coeff := c * s24 * ((16 : ℤ) ^ (12 - 2 * k + n))
      zipAdd2D (outerPoly7x13 coeff sp (tPoly12 k n)) (go (n + 1) rest)
  go 0 row

def tailDMat (A : List (List ℤ)) (a : ℤ) : List (List ℤ) :=
  let rec go (k : ℕ) : List (List ℤ) → List (List ℤ)
    | [] => zeroMat7x13
    | row :: rest => zipAdd2D (tailDMatRow a k row) (go (k + 1) rest)
  go 0 A

lemma tailDMatRow_dims (a : ℤ) (k : ℕ) (hk : k ≤ 6) (row : List ℤ) (hrow : row.length ≤ k + 1) :
    (tailDMatRow a k row).length = 7 ∧ ∀ r ∈ tailDMatRow a k row, r.length = 13 := by
  unfold tailDMatRow
  suffices ∀ n (l : List ℤ), n + l.length ≤ k + 1 →
      (tailDMatRow.go k (sPoly6 a k) (24 ^ k) n l).length = 7 ∧
      ∀ r ∈ tailDMatRow.go k (sPoly6 a k) (24 ^ k) n l, r.length = 13 from
    this 0 row (by omega)
  intro n l
  induction l generalizing n with
  | nil =>
    intro _
    simp only [tailDMatRow.go, zeroMat7x13, List.length_replicate, true_and]
    intro r hr; rw [List.mem_replicate] at hr; rw [hr.2, List.length_replicate]
  | cons c rest ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    simp only [tailDMatRow.go]
    have hrec := ih (n + 1) (by omega)
    have hsp := sPoly6_length a k hk
    have htp := tPoly12_length k n hk (by omega)
    have ho_len := outerPoly7x13_len (c * 24 ^ k * 16 ^ (12 - 2 * k + n)) (sPoly6 a k) (tPoly12 k n) hsp
    have ho_rows := outerPoly7x13_rows_len (c * 24 ^ k * 16 ^ (12 - 2 * k + n)) (sPoly6 a k) (tPoly12 k n) htp
    refine ⟨?_, ?_⟩
    · rw [zipAdd2D_length _ _ (by omega), ho_len]
    · exact zipAdd2D_row_length _ _ 13 (by omega) ho_rows hrec.2

lemma tailDMat_dims (A : List (List ℤ)) (a : ℤ)
    (hA_len : A.length ≤ 7)
    (hA_tri : ∀ k (hk : k < A.length), (A[k]'hk).length ≤ k + 1) :
    (tailDMat A a).length = 7 ∧ ∀ r ∈ tailDMat A a, r.length = 13 := by
  unfold tailDMat
  suffices ∀ k (L : List (List ℤ)), k + L.length ≤ 7 →
      (∀ j (hj : j < L.length), (L[j]'hj).length ≤ k + j + 1) →
      (tailDMat.go a k L).length = 7 ∧ ∀ r ∈ tailDMat.go a k L, r.length = 13 from
    this 0 A (by omega) (fun j hj => by simpa using hA_tri j hj)
  intro k L
  induction L generalizing k with
  | nil =>
    intro _ _
    simp only [tailDMat.go, zeroMat7x13, List.length_replicate, true_and]
    intro r hr; rw [List.mem_replicate] at hr; rw [hr.2, List.length_replicate]
  | cons row rest ih =>
    intro hlen htri
    simp only [List.length_cons] at hlen
    simp only [tailDMat.go]
    have hrow_len : row.length ≤ k + 1 := by
      have := htri 0 (by simp)
      simpa using this
    have h1 := tailDMatRow_dims a k (by omega) row hrow_len
    have h2 := ih (k + 1) (by omega) (fun j hj => by
      have := htri (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    refine ⟨?_, ?_⟩
    · rw [zipAdd2D_length _ _ (by omega), h1.1]
    · exact zipAdd2D_row_length _ _ 13 (by omega) h1.2 h2.2

/-- Key compactification algebra lemma for a single row $k$ ($0 \le k \le 6$):
when $s = (a + u)/4$, $t = v / 16 > 0$, $z = 24 t^2 s / (1 - s)$, $C = (1 + t) / t^2$,
`evalPoly2DZ (tailDMatRow a k row) u v = 4^6 * 16^12 * (1 - s)^6 * z^k * evalPolyZ row C`! -/
lemma evalPoly2DZ_tailDMatRow (a : ℤ) (k : ℕ) (hk : k ≤ 6) (row : List ℤ) (hrow : row.length ≤ k + 1)
    {u v : ℝ} (hv0 : 0 < v) (h1s : 0 < 1 - ((a : ℝ) + u) / 4) :
    let s : ℝ := ((a : ℝ) + u) / 4
    let t : ℝ := v / 16
    let z : ℝ := 24 * t ^ 2 * s / (1 - s)
    let C : ℝ := (1 + t) / t ^ 2
    evalPoly2DZ (tailDMatRow a k row) u v =
      (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 * z ^ k * evalPolyZ row C := by
  intro s t z C
  have ht0 : t ≠ 0 := by dsimp [t]; positivity
  have h1s_ne : 1 - s ≠ 0 := ne_of_gt h1s
  unfold tailDMatRow
  suffices ∀ n (l : List ℤ), n + l.length ≤ k + 1 →
      evalPoly2DZ (tailDMatRow.go k (sPoly6 a k) (24 ^ k) n l) u v =
        (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 * z ^ k * (C ^ n * evalPolyZ l C) by
    simpa using this 0 row (by omega)
  intro n l
  induction l generalizing n with
  | nil =>
    intro _
    simp [tailDMatRow.go, evalPoly2DZ_zeroMat7x13, evalPolyZ]
  | cons c rest ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    simp only [tailDMatRow.go, evalPoly2DZ_zipAdd2D, evalPoly2DZ_outerPoly7x13,
      evalPolyZ_sPoly6, evalPolyZ_tPoly12, evalPolyZ]
    rw [ih (n + 1) (by omega)]
    -- Prove the single-monomial identity for (k, n):
    have hmono :
        ((c * (24 : ℤ) ^ k * (16 : ℤ) ^ (12 - 2 * k + n) : ℤ) : ℝ) *
          (((a : ℝ) + u) ^ k * ((4 - (a : ℝ)) - u) ^ (6 - k)) *
          (v ^ (2 * k - 2 * n) * (16 + v) ^ n) =
        (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 * z ^ k * (C ^ n * (c : ℝ)) := by
      have hnk : n ≤ k := by omega
      have h2k : 2 * k ≤ 12 := by omega
      have h1 : ((a : ℝ) + u) ^ k * ((4 - (a : ℝ)) - u) ^ (6 - k) =
          (4 : ℝ) ^ 6 * s ^ k * (1 - s) ^ (6 - k) := by
        have hs_eq : (a : ℝ) + u = 4 * s := by dsimp [s]; ring
        have h1ms_eq : (4 - (a : ℝ)) - u = 4 * (1 - s) := by dsimp [s]; ring
        rw [hs_eq, h1ms_eq, mul_pow, mul_pow]
        have hpow : (4 : ℝ) ^ k * (4 : ℝ) ^ (6 - k) = (4 : ℝ) ^ 6 := by
          rw [← pow_add]; congr 1; omega
        linear_combination (s ^ k * (1 - s) ^ (6 - k)) * hpow
      have h2 : (16 : ℝ) ^ (12 - 2 * k + n) * (v ^ (2 * k - 2 * n) * (16 + v) ^ n) =
          (16 : ℝ) ^ 12 * t ^ (2 * k - 2 * n) * (1 + t) ^ n := by
        have hv_eq : v = 16 * t := by dsimp [t]; ring
        have h1pt_eq : 16 + v = 16 * (1 + t) := by dsimp [t]; ring
        rw [h1pt_eq, hv_eq, mul_pow, mul_pow]
        have hpow16 : (16 : ℝ) ^ (12 - 2 * k + n) * (16 : ℝ) ^ (2 * k - 2 * n) * (16 : ℝ) ^ n =
            (16 : ℝ) ^ 12 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination (t ^ (2 * k - 2 * n) * (1 + t) ^ n) * hpow16
      have h3_gen : ∀ (s' t' : ℝ), t' ≠ 0 → 1 - s' ≠ 0 →
          (1 - s') ^ 6 * (24 * t' ^ 2 * s' / (1 - s')) ^ k * ((1 + t') / t' ^ 2) ^ n =
          (24 : ℝ) ^ k * s' ^ k * (1 - s') ^ (6 - k) * (t' ^ (2 * k - 2 * n) * (1 + t') ^ n) := by
        intro s' t' ht' h1s'
        rw [div_pow, mul_pow, mul_pow, div_pow]
        have h1s_split : (1 - s') ^ 6 = (1 - s') ^ (6 - k) * (1 - s') ^ k := by
          rw [← pow_add]; congr 1; omega
        have ht_split : (t' ^ 2) ^ k = t' ^ (2 * k - 2 * n) * (t' ^ 2) ^ n := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
        rw [h1s_split, ht_split]
        have h1sk : (1 - s') ^ k ≠ 0 := pow_ne_zero k h1s'
        have ht2n : (t' ^ 2) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero 2 ht')
        field_simp [h1sk, ht2n]
      have h3 : (1 - s) ^ 6 * z ^ k * C ^ n =
          (24 : ℝ) ^ k * s ^ k * (1 - s) ^ (6 - k) * (t ^ (2 * k - 2 * n) * (1 + t) ^ n) :=
        h3_gen s t ht0 h1s_ne
      have hrew :
          (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 * z ^ k * (C ^ n * (c : ℝ)) =
          (c : ℝ) * (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * ((1 - s) ^ 6 * z ^ k * C ^ n) := by ring
      push_cast
      rw [h1, hrew, h3]
      linear_combination ((c : ℝ) * (24 : ℝ) ^ k * ((4 : ℝ) ^ 6 * s ^ k * (1 - s) ^ (6 - k))) * h2
    rw [hmono, pow_succ]
    ring

/-- Master high-spin compactification identity:
`evalPoly2DZ (tailDMat A a) u v = 4^6 * 16^12 * (1 - s)^6 * evalBivarZC A z C`! -/
lemma evalPoly2DZ_tailDMat (A : List (List ℤ)) (a : ℤ)
    (hA_len : A.length ≤ 7)
    (hA_tri : ∀ k (hk : k < A.length), (A[k]'hk).length ≤ k + 1)
    {u v : ℝ} (hv0 : 0 < v) (h1s : 0 < 1 - ((a : ℝ) + u) / 4) :
    let s : ℝ := ((a : ℝ) + u) / 4
    let t : ℝ := v / 16
    let z : ℝ := 24 * t ^ 2 * s / (1 - s)
    let C : ℝ := (1 + t) / t ^ 2
    evalPoly2DZ (tailDMat A a) u v =
      (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 * evalBivarZC A z C := by
  intro s t z C
  unfold tailDMat evalBivarZC
  suffices ∀ k (L : List (List ℤ)), k + L.length ≤ 7 →
      (∀ j (hj : j < L.length), (L[j]'hj).length ≤ k + j + 1) →
      evalPoly2DZ (tailDMat.go a k L) u v =
        (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 * (z ^ k * evalPolyR (L.map (fun r => evalPolyZ r C)) z) by
    simpa using this 0 A (by omega) (fun j hj => by simpa using hA_tri j hj)
  intro k L
  induction L generalizing k with
  | nil =>
    intro _ _
    simp [tailDMat.go, evalPoly2DZ_zeroMat7x13, evalPolyR]
  | cons row rest ih =>
    intro hlen htri
    simp only [List.length_cons] at hlen
    simp only [tailDMat.go, evalPoly2DZ_zipAdd2D, List.map_cons, evalPolyR]
    have hrow_len : row.length ≤ k + 1 := by
      have := htri 0 (by simp)
      simpa using this
    have h1 := evalPoly2DZ_tailDMatRow a k (by omega) row hrow_len hv0 h1s
    have h2 := ih (k + 1) (by omega) (fun j hj => by
      have := htri (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    dsimp only at h1
    rw [h1, h2, pow_succ]
    ring

/-- **Infinite High-Spin Tail Positivity Theorem (ALL $J \ge 16$, ALL $z > 0$!!)**:
if `toBern2D (tailDMat A a)` has all nonnegative integer entries for $a \in \{0, 1, 2, 3\}$,
then `0 ≤ evalBivarZC A z (casimir4D J)` for EVERY $J \ge 16$ and EVERY $z > 0$! -/
theorem evalBivarZC_nonneg_tail {A : List (List ℤ)}
    (hA_len : A.length ≤ 7)
    (hA_tri : ∀ k (hk : k < A.length), (A[k]'hk).length ≤ k + 1)
    (h0 : (toBern2D (tailDMat A 0)).all (fun row => row.all (fun x => decide (0 ≤ x))) = true)
    (h1 : (toBern2D (tailDMat A 1)).all (fun row => row.all (fun x => decide (0 ≤ x))) = true)
    (h2 : (toBern2D (tailDMat A 2)).all (fun row => row.all (fun x => decide (0 ≤ x))) = true)
    (h3 : (toBern2D (tailDMat A 3)).all (fun row => row.all (fun x => decide (0 ≤ x))) = true)
    {z : ℝ} (hz : 0 < z) {J : ℕ} (hJ : 16 ≤ J) :
    0 ≤ evalBivarZC A z (casimir4D J) := by
  have hJr : (16 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < (J : ℝ) := by linarith
  set t : ℝ := 1 / (J : ℝ)
  set v : ℝ := 16 * t
  have hv0 : 0 < v := by dsimp [v, t]; positivity
  have hv1 : v ≤ 1 := by
    dsimp [v, t]
    rw [mul_one_div, div_le_one hJpos]
    exact hJr
  have hdenom : 0 < 24 + (J : ℝ) ^ 2 * z := by positivity
  set s : ℝ := (J : ℝ) ^ 2 * z / (24 + (J : ℝ) ^ 2 * z)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s]
    rw [div_lt_one hdenom]
    linarith
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hz_eq : 24 * (v / 16) ^ 2 * s / (1 - s) = z := by
    have hvt : v / 16 = 1 / (J : ℝ) := by dsimp [v, t]; ring
    have h1ms : 1 - s = 24 / (24 + (J : ℝ) ^ 2 * z) := by
      dsimp [s]; field_simp [ne_of_gt hdenom]; ring
    rw [hvt, h1ms]
    dsimp [s]
    field_simp [ne_of_gt hJpos, ne_of_gt hdenom]
  have hC_eq : (1 + v / 16) / (v / 16) ^ 2 = casimir4D J := by
    have hvt : v / 16 = 1 / (J : ℝ) := by dsimp [v, t]; ring
    rw [hvt]
    unfold casimir4D
    field_simp [ne_of_gt hJpos]
  have hquarter : ∀ a : ℤ,
      (toBern2D (tailDMat A a)).all (fun row => row.all (fun x => decide (0 ≤ x))) = true →
      (a : ℝ) / 4 ≤ s → s ≤ ((a : ℝ) + 1) / 4 →
      0 ≤ evalBivarZC A z (casimir4D J) := by
    intro a ha hlo hhi
    set u : ℝ := 4 * s - (a : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hsu : ((a : ℝ) + u) / 4 = s := by dsimp [u]; ring
    have hdims := tailDMat_dims A a hA_len hA_tri
    have hnn := evalPoly2DZ_nonneg_of_toBern2D hdims.2 ha hu0 hu1 (le_of_lt hv0) hv1
    have h1su : 0 < 1 - ((a : ℝ) + u) / 4 := by rw [hsu]; exact h1s_pos
    have hid := evalPoly2DZ_tailDMat A a hA_len hA_tri hv0 h1su
    dsimp only at hid
    rw [hsu, hz_eq, hC_eq] at hid
    rw [hid] at hnn
    have hpos_fac : 0 < (4 : ℝ) ^ 6 * (16 : ℝ) ^ 12 * (1 - s) ^ 6 := by positivity
    nlinarith
  by_cases c1 : s ≤ 1 / 4
  · exact hquarter 0 h0 (by norm_num; linarith) (by norm_num; linarith)
  · by_cases c2 : s ≤ 1 / 2
    · exact hquarter 1 h1 (by norm_num; linarith) (by norm_num; linarith)
    · by_cases c3 : s ≤ 3 / 4
      · exact hquarter 2 h2 (by norm_num; linarith) (by norm_num; linarith)
      · exact hquarter 3 h3 (by norm_num; linarith) (by norm_num; linarith)

/-! ### Part III: Exact World-Record Degree-6 Crossed Dual Functional & Kernel Verification -/

/-- Common denominator $D = 10^{10}$ of the 18 exact rational dual weights, and common scale
$M_{\text{scale}} = D \cdot 58060800 = 580608000000000000$ clearing all crossing-null denominators. -/
def dualDenom : ℝ := 10000000000
def certScale : ℝ := 580608000000000000

/-- Exact rational dual weights $\lambda_m = w_m / 10^{10}$ for the 17 degree-6 crossing nulls
(rounded from `phase6_lean_certs.json` to common denominator $10^{10}$, preserving the exact
world-record ceiling $\lambda_0 = 723649 / 1000000$ with 100% strictly positive Bernstein slack!). -/
def lam1  : ℝ := 3942917532 / dualDenom
def lam2  : ℝ := 2053989660 / dualDenom
def lam3  : ℝ := -(116695629 : ℝ) / dualDenom
def lam4  : ℝ := 661667854 / dualDenom
def lam5  : ℝ := 93482890 / dualDenom
def lam6  : ℝ := -(533245553 : ℝ) / dualDenom
def lam7  : ℝ := 138763837 / dualDenom
def lam8  : ℝ := 0
def lam9  : ℝ := -(290840785 : ℝ) / dualDenom
def lam10 : ℝ := 56636217 / dualDenom
def lam11 : ℝ := 3533055536 / dualDenom
def lam12 : ℝ := 243765465 / dualDenom
def lam13 : ℝ := -(154274161 : ℝ) / dualDenom
def lam14 : ℝ := -(67981410 : ℝ) / dualDenom
def lam15 : ℝ := 10689862617 / dualDenom
def lam16 : ℝ := -(3583910301 : ℝ) / dualDenom
def lam17 : ℝ := 13008803 / dualDenom

/-- Exact integer polynomial table $A^{(h=0)}_{k,n}$ for `certScale * worldRecordDualS z J`. -/
def polyA_h0 : List (List ℤ) :=
  [ [420156398592000000],
    [0, 580608000000000000],
    [0, 343393419362918400, -57232236560486400],
    [0, 206440014464409600, -48184464171110400, 2296299182284800],
    [0, 73016580930048000, -20196468736012800, 1503575673062400, -27622651593600],
    [0, -50048658640431360, 10009604398082688, -208933843856976, -12144406317120, 104816663028],
    [0, -29147599845302400, 6827621201311680, -358954054377912, 5272267523964, -29135545530, 407468733] ]

/-- Exact integer polynomial table $A^{(h=4,\text{even})}_{k,n}$ for `certScale * worldRecordDualU z J` ($J$ even). -/
def polyA_h4e : List (List ℤ) :=
  [ [420156398592000000],
    [-12192768000000000000, 580608000000000000],
    [-34110412990049894400, 2861611828024320000, -57232236560486400],
    [-51729189074996428800, 5706049376266444800, -202112146697932800, 2296299182284800],
    [-23783515362638438400, 3311112361220121600, -166587836801875200, 3593033110944000, -28324696132800],
    [17174625950834553600, -1521684943558516800, 29006394907261968, 538006830911424, -19087970845860, 126570714228],
    [10424133774567878400, -1461233106259513920, 77139887319276912, -1916690611397144, 22714954023120, -115394545638, 199327885] ]

/-- Exact integer polynomial table $A^{(h=4,\text{odd})}_{k,n}$ for `certScale * worldRecordDualU z J` ($J$ odd). -/
def polyA_h4o : List (List ℤ) :=
  [ [420156398592000000],
    [-12192768000000000000, 580608000000000000],
    [-34110412990049894400, 2861611828024320000, -57232236560486400],
    [-51729189074996428800, 5706049376266444800, -202112146697932800, 2296299182284800],
    [-23783515362638438400, 3310910172392832000, -166436195181408000, 3564951329376000, -26920607054400],
    [17174625950834553600, -1521951213145204800, 29212362264023568, 496326068812224, -16368714445860, 83062611828],
    [10424133774567878400, -1461358626692834880, 77240022100690032, -1938679791794968, 24464145514128, -165348349158, 615609581] ]

/-- Check helper for a concrete list of low spins across all 4 quarters $a \in \{0,1,2,3\}$. -/
def checkLowSpin (A : List (List ℤ)) (C : ℤ) : Bool :=
  [0, 1, 2, 3].all (fun a => (toBernZ (shiftQuarter6 (evalBivarAtC A C) a)).all (fun x => decide (0 ≤ x)))

/-- Check helper for the infinite high-spin tail $J \ge 16$ across all 4 quarters $a \in \{0,1,2,3\}$. -/
def checkTailQuarter (A : List (List ℤ)) (a : ℤ) : Bool :=
  (toBern2D (tailDMat A a)).all (fun row => row.all (fun x => decide (0 ≤ x)))

/-! #### Pure-Kernel `decide` Positivity Verification (ALL 1,652 Integer Bernstein Coefficients!) -/

-- Low spins: s-channel even J ∈ {0, 2, 4, 6, 8, 10, 12, 14}
private lemma cert_h0_low :
    ([0, 6, 20, 42, 72, 110, 156, 210] : List ℤ).all (checkLowSpin polyA_h0) = true := by
  decide

-- Low spins: u-channel even J ∈ {4, 6, 8, 10, 12, 14}
private lemma cert_h4e_low :
    ([20, 42, 72, 110, 156, 210] : List ℤ).all (checkLowSpin polyA_h4e) = true := by
  decide

-- Low spins: u-channel odd J ∈ {5, 7, 9, 11, 13, 15}
private lemma cert_h4o_low :
    ([30, 56, 90, 132, 182, 240] : List ℤ).all (checkLowSpin polyA_h4o) = true := by
  decide

-- Infinite tail J ≥ 16: s-channel (4 quarters of s ∈ [0, 1] × t ∈ [0, 1/16])
private lemma cert_h0_tail0 : checkTailQuarter polyA_h0 0 = true := by decide
private lemma cert_h0_tail1 : checkTailQuarter polyA_h0 1 = true := by decide
private lemma cert_h0_tail2 : checkTailQuarter polyA_h0 2 = true := by decide
private lemma cert_h0_tail3 : checkTailQuarter polyA_h0 3 = true := by decide

-- Infinite tail J ≥ 16: u-channel even J
private lemma cert_h4e_tail0 : checkTailQuarter polyA_h4e 0 = true := by decide
private lemma cert_h4e_tail1 : checkTailQuarter polyA_h4e 1 = true := by decide
private lemma cert_h4e_tail2 : checkTailQuarter polyA_h4e 2 = true := by decide
private lemma cert_h4e_tail3 : checkTailQuarter polyA_h4e 3 = true := by decide

-- Infinite tail J ≥ 16: u-channel odd J
private lemma cert_h4o_tail0 : checkTailQuarter polyA_h4o 0 = true := by decide
private lemma cert_h4o_tail1 : checkTailQuarter polyA_h4o 1 = true := by decide
private lemma cert_h4o_tail2 : checkTailQuarter polyA_h4o 2 = true := by decide
private lemma cert_h4o_tail3 : checkTailQuarter polyA_h4o 3 = true := by decide

private lemma lowSpin_nonneg_of_check {A : List (List ℤ)} (hA : A.length ≤ 7) (C : ℤ)
    (hc : checkLowSpin A C = true) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ evalBivarZC A z (C : ℝ) := by
  unfold checkLowSpin at hc
  have h0 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 0)).all (fun x => decide (0 ≤ x)) = true :=
    List.all_eq_true.mp hc 0 (by simp)
  have h1 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 1)).all (fun x => decide (0 ≤ x)) = true :=
    List.all_eq_true.mp hc 1 (by simp)
  have h2 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 2)).all (fun x => decide (0 ≤ x)) = true :=
    List.all_eq_true.mp hc 2 (by simp)
  have h3 : (toBernZ (shiftQuarter6 (evalBivarAtC A C) 3)).all (fun x => decide (0 ≤ x)) = true :=
    List.all_eq_true.mp hc 3 (by simp)
  exact evalBivarZC_nonneg_of_quarters hA C h0 h1 h2 h3 hz0 hz1

private lemma polyA_h0_tri :
    ∀ k (hk : k < polyA_h0.length), (polyA_h0[k]'hk).length ≤ k + 1 := by
  intro k hk
  have hk7 : k < 7 := by simpa [polyA_h0] using hk
  interval_cases k <;> simp [polyA_h0]

private lemma polyA_h4e_tri :
    ∀ k (hk : k < polyA_h4e.length), (polyA_h4e[k]'hk).length ≤ k + 1 := by
  intro k hk
  have hk7 : k < 7 := by simpa [polyA_h4e] using hk
  interval_cases k <;> simp [polyA_h4e]

private lemma polyA_h4o_tri :
    ∀ k (hk : k < polyA_h4o.length), (polyA_h4o[k]'hk).length ≤ k + 1 := by
  intro k hk
  have hk7 : k < 7 := by simpa [polyA_h4o] using hk
  interval_cases k <;> simp [polyA_h4o]

/-- **All-Spin, All-Mass Positivity of `polyA_h0`**: for EVERY even $J \in 2\mathbb{N}$ and EVERY $z \in (0, 1]$. -/
theorem polyA_h0_nonneg {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) {J : ℕ} (hJ : Even J) :
    0 ≤ evalBivarZC polyA_h0 z (casimir4D J) := by
  by_cases h16 : 16 ≤ J
  · exact evalBivarZC_nonneg_tail (by decide) polyA_h0_tri
      cert_h0_tail0 cert_h0_tail1 cert_h0_tail2 cert_h0_tail3 hz0 h16
  · rcases hJ with ⟨k, hk⟩
    have hk8 : k < 8 := by omega
    have hlow : ∀ C ∈ ([0, 6, 20, 42, 72, 110, 156, 210] : List ℤ),
        0 ≤ evalBivarZC polyA_h0 z (C : ℝ) := fun C hC =>
      lowSpin_nonneg_of_check (by decide) C (List.all_eq_true.mp cert_h0_low C hC) (le_of_lt hz0) hz1
    interval_cases k
    · have : casimir4D J = ((0 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 0 (by simp)
    · have : casimir4D J = ((6 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 6 (by simp)
    · have : casimir4D J = ((20 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 20 (by simp)
    · have : casimir4D J = ((42 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 42 (by simp)
    · have : casimir4D J = ((72 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 72 (by simp)
    · have : casimir4D J = ((110 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 110 (by simp)
    · have : casimir4D J = ((156 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 156 (by simp)
    · have : casimir4D J = ((210 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 210 (by simp)

/-- **All-Spin, All-Mass Positivity of `polyA_h4e`**: for EVERY even $J \ge 4$ and EVERY $z \in (0, 1]$. -/
theorem polyA_h4e_nonneg {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) {J : ℕ} (hJ4 : 4 ≤ J) (hJe : Even J) :
    0 ≤ evalBivarZC polyA_h4e z (casimir4D J) := by
  by_cases h16 : 16 ≤ J
  · exact evalBivarZC_nonneg_tail (by decide) polyA_h4e_tri
      cert_h4e_tail0 cert_h4e_tail1 cert_h4e_tail2 cert_h4e_tail3 hz0 h16
  · rcases hJe with ⟨k, hk⟩
    have hklo : 2 ≤ k := by omega
    have hkhi : k < 8 := by omega
    have hlow : ∀ C ∈ ([20, 42, 72, 110, 156, 210] : List ℤ),
        0 ≤ evalBivarZC polyA_h4e z (C : ℝ) := fun C hC =>
      lowSpin_nonneg_of_check (by decide) C (List.all_eq_true.mp cert_h4e_low C hC) (le_of_lt hz0) hz1
    interval_cases k
    · have : casimir4D J = ((20 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 20 (by simp)
    · have : casimir4D J = ((42 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 42 (by simp)
    · have : casimir4D J = ((72 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 72 (by simp)
    · have : casimir4D J = ((110 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 110 (by simp)
    · have : casimir4D J = ((156 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 156 (by simp)
    · have : casimir4D J = ((210 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 210 (by simp)

/-- **All-Spin, All-Mass Positivity of `polyA_h4o`**: for EVERY odd $J \ge 5$ and EVERY $z \in (0, 1]$. -/
theorem polyA_h4o_nonneg {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) {J : ℕ} (hJ4 : 4 ≤ J) (hJo : Odd J) :
    0 ≤ evalBivarZC polyA_h4o z (casimir4D J) := by
  by_cases h16 : 16 ≤ J
  · exact evalBivarZC_nonneg_tail (by decide) polyA_h4o_tri
      cert_h4o_tail0 cert_h4o_tail1 cert_h4o_tail2 cert_h4o_tail3 hz0 h16
  · rcases hJo with ⟨k, hk⟩
    have hklo : 2 ≤ k := by omega
    have hkhi : k < 8 := by omega
    have hlow : ∀ C ∈ ([30, 56, 90, 132, 182, 240] : List ℤ),
        0 ≤ evalBivarZC polyA_h4o z (C : ℝ) := fun C hC =>
      lowSpin_nonneg_of_check (by decide) C (List.all_eq_true.mp cert_h4o_low C hC) (le_of_lt hz0) hz1
    interval_cases k
    · have : casimir4D J = ((30 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 30 (by simp)
    · have : casimir4D J = ((56 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 56 (by simp)
    · have : casimir4D J = ((90 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 90 (by simp)
    · have : casimir4D J = ((132 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 132 (by simp)
    · have : casimir4D J = ((182 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 182 (by simp)
    · have : casimir4D J = ((240 : ℤ) : ℝ) := by subst hk; unfold casimir4D; norm_num
      rw [this]; exact hlow 240 (by simp)

/-! #### Exact Algebraic Identification of the First-Principles Dual Slack with `polyA` -/

/-- Exact first-principles dual slack function in the $s$-channel ($h = 0$). -/
def worldRecordDualS (z : ℝ) (J : ℕ) : ℝ :=
  (723649 / 1000000 : ℝ) * 1 +
  lam1  * mhvNullKernelS 2 1 z J +
  lam2  * mhvNullKernelS 3 1 z J +
  lam3  * mhvNullKernelS 3 3 z J +
  lam4  * mhvNullKernelS 4 1 z J +
  lam5  * mhvNullKernelS 4 3 z J +
  lam6  * mhvNullKernelS 5 1 z J +
  lam7  * mhvNullKernelS 5 3 z J +
  lam8  * mhvNullKernelS 5 5 z J +
  lam9  * mhvNullKernelS 6 1 z J +
  lam10 * mhvNullKernelS 6 3 z J +
  lam11 * mhvNullKernelS 6 5 z J +
  lam12 * crossedNullKernelS 4 0 z J +
  lam13 * crossedNullKernelS 5 0 z J +
  lam14 * crossedNullKernelS 5 1 z J +
  lam15 * crossedNullKernelS 6 0 z J +
  lam16 * crossedNullKernelS 6 1 z J +
  lam17 * crossedNullKernelS 6 2 z J +
  (-1) * (-casimir4D J * z)

/-- Exact first-principles dual slack function in the $u$-channel ($h = 4$). -/
def worldRecordDualU (z : ℝ) (J : ℕ) : ℝ :=
  (723649 / 1000000 : ℝ) * 1 +
  lam1  * mhvNullKernelU 2 1 z J +
  lam2  * mhvNullKernelU 3 1 z J +
  lam3  * mhvNullKernelU 3 3 z J +
  lam4  * mhvNullKernelU 4 1 z J +
  lam5  * mhvNullKernelU 4 3 z J +
  lam6  * mhvNullKernelU 5 1 z J +
  lam7  * mhvNullKernelU 5 3 z J +
  lam8  * mhvNullKernelU 5 5 z J +
  lam9  * mhvNullKernelU 6 1 z J +
  lam10 * mhvNullKernelU 6 3 z J +
  lam11 * mhvNullKernelU 6 5 z J +
  lam12 * crossedNullKernelU 4 0 z J +
  lam13 * crossedNullKernelU 5 0 z J +
  lam14 * crossedNullKernelU 5 1 z J +
  lam15 * crossedNullKernelU 6 0 z J +
  lam16 * crossedNullKernelU 6 1 z J +
  lam17 * crossedNullKernelU 6 2 z J +
  (-1) * ((21 - casimir4D J) * z)

private lemma sum_icc_1_2 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 1 2, f n = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} from by decide]; simp
private lemma sum_icc_1_3 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 1 3, f n = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide]; simp [add_assoc]
private lemma sum_icc_3_3 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 3 3, f n = f 3 := by
  rw [show Finset.Icc 3 3 = {3} from by decide]; simp
private lemma sum_icc_1_4 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 1 4, f n = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]; simp [add_assoc]
private lemma sum_icc_3_4 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 3 4, f n = f 3 + f 4 := by
  rw [show Finset.Icc 3 4 = {3, 4} from by decide]; simp
private lemma sum_icc_1_5 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 5, f n = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} from by decide]; simp [add_assoc]
private lemma sum_icc_3_5 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 3 5, f n = f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 3 5 = {3, 4, 5} from by decide]; simp [add_assoc]
private lemma sum_icc_5_5 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 5 5, f n = f 5 := by
  rw [show Finset.Icc 5 5 = {5} from by decide]; simp
private lemma sum_icc_1_6 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 6, f n = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} from by decide]; simp [add_assoc]
private lemma sum_icc_3_6 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 3 6, f n = f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc 3 6 = {3, 4, 5, 6} from by decide]; simp [add_assoc]
private lemma sum_icc_5_6 (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 5 6, f n = f 5 + f 6 := by
  rw [show Finset.Icc 5 6 = {5, 6} from by decide]; simp

/-- Exact algebraic identity: `certScale * worldRecordDualS z J = evalBivarZC polyA_h0 z (casimir4D J)`. -/
theorem worldRecordDualS_eq (z : ℝ) (J : ℕ) :
    certScale * worldRecordDualS z J = evalBivarZC polyA_h0 z (casimir4D J) := by
  unfold worldRecordDualS mhvNullKernelS crossedNullKernelS taylorAtomS
    lam1 lam2 lam3 lam4 lam5 lam6 lam7 lam8 lam9 lam10 lam11 lam12 lam13 lam14 lam15 lam16 lam17
    dualDenom certScale evalBivarZC polyA_h0
  simp only [sum_icc_1_2, sum_icc_1_3, sum_icc_3_3, sum_icc_1_4, sum_icc_3_4, sum_icc_1_5,
    sum_icc_3_5, sum_icc_5_5, sum_icc_1_6, sum_icc_3_6, sum_icc_5_6,
    List.map_cons, List.map_nil, evalPolyR, evalPolyZ]
  rw [jacobi0_1, jacobi0_2, jacobi0_3, jacobi0_4, jacobi0_5, jacobi0_6]
  norm_num [Nat.choose]
  ring

/-- Exact algebraic identity (even $J \ge 4$): `certScale * worldRecordDualU z J = evalBivarZC polyA_h4e z (casimir4D J)`. -/
theorem worldRecordDualU_even_eq (z : ℝ) {J : ℕ} (hJ4 : 4 ≤ J) (hJe : Even J) :
    certScale * worldRecordDualU z J = evalBivarZC polyA_h4e z (casimir4D J) := by
  have hpar : (-1 : ℝ) ^ J = 1 := Even.neg_one_pow hJe
  unfold worldRecordDualU mhvNullKernelU crossedNullKernelU taylorAtomU flipCoeffU
    lam1 lam2 lam3 lam4 lam5 lam6 lam7 lam8 lam9 lam10 lam11 lam12 lam13 lam14 lam15 lam16 lam17
    dualDenom certScale evalBivarZC polyA_h4e
  simp only [sum_icc_1_2, sum_icc_1_3, sum_icc_3_3, sum_icc_1_4, sum_icc_3_4, sum_icc_1_5,
    sum_icc_3_5, sum_icc_5_5, sum_icc_1_6, sum_icc_3_6, sum_icc_5_6,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, evalPolyR, evalPolyZ, hpar]
  rw [jacobi8_0, jacobi8_1 hJ4, jacobi8_2 hJ4, jacobi8_3 hJ4, jacobi8_4 hJ4,
    jacobi8_5 hJ4, jacobi8_6 hJ4, flip_0, flip_1, flip_2]
  norm_num [Nat.choose]
  ring

/-- Exact algebraic identity (odd $J \ge 5$): `certScale * worldRecordDualU z J = evalBivarZC polyA_h4o z (casimir4D J)`. -/
theorem worldRecordDualU_odd_eq (z : ℝ) {J : ℕ} (hJ4 : 4 ≤ J) (hJo : Odd J) :
    certScale * worldRecordDualU z J = evalBivarZC polyA_h4o z (casimir4D J) := by
  have hpar : (-1 : ℝ) ^ J = -1 := Odd.neg_one_pow hJo
  unfold worldRecordDualU mhvNullKernelU crossedNullKernelU taylorAtomU flipCoeffU
    lam1 lam2 lam3 lam4 lam5 lam6 lam7 lam8 lam9 lam10 lam11 lam12 lam13 lam14 lam15 lam16 lam17
    dualDenom certScale evalBivarZC polyA_h4o
  simp only [sum_icc_1_2, sum_icc_1_3, sum_icc_3_3, sum_icc_1_4, sum_icc_3_4, sum_icc_1_5,
    sum_icc_3_5, sum_icc_5_5, sum_icc_1_6, sum_icc_3_6, sum_icc_5_6,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, evalPolyR, evalPolyZ, hpar]
  rw [jacobi8_0, jacobi8_1 hJ4, jacobi8_2 hJ4, jacobi8_3 hJ4, jacobi8_4 hJ4,
    jacobi8_5 hJ4, jacobi8_6 hJ4, flip_0, flip_1, flip_2]
  norm_num [Nat.choose]
  ring

theorem worldRecordDualS_nonneg {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) {J : ℕ} (hJ : Even J) :
    0 ≤ worldRecordDualS z J := by
  have hscale : (0 : ℝ) < certScale := by unfold certScale; positivity
  have hpoly := polyA_h0_nonneg hz0 hz1 hJ
  rw [← worldRecordDualS_eq] at hpoly
  nlinarith

theorem worldRecordDualU_nonneg {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) {J : ℕ} (hJ4 : 4 ≤ J) :
    0 ≤ worldRecordDualU z J := by
  have hscale : (0 : ℝ) < certScale := by unfold certScale; positivity
  rcases Nat.even_or_odd J with hJe | hJo
  · have hpoly := polyA_h4e_nonneg hz0 hz1 hJ4 hJe
    rw [← worldRecordDualU_even_eq z hJ4 hJe] at hpoly
    nlinarith
  · have hpoly := polyA_h4o_nonneg hz0 hz1 hJ4 hJo
    rw [← worldRecordDualU_odd_eq z hJ4 hJo] at hpoly
    nlinarith

end WorldRecordCert

/-! ### Part IV: Flagship World-Record 4D Cubic Gravity Theorems -/

/-- **FLAGSHIP THEOREM 1 (`gravity_cubic_world_record_723649`)**:
Under the exact degree-6 4D crossing null constraints (11 MHV $t \leftrightarrow u$ nulls +
6 $d^J_{4,-4}$ helicity-relabeling crossed nulls), for **EVERY** unitary 4D non-supersymmetric
spinning quantum gravity UV spectrum `S : Gravity4DArcSpectrum M` (ALL spins $J$, ALL masses
$m^2 \ge M^2$):
$$(2\pi G)\, M^2 (\alpha_3^2 + \tilde\alpha_3^2) = S.\text{rScaled} \le \frac{723649}{1000000}\, S.g_4.$$
Beating the published 2022 literature world record `0.72399` (Chiang et al., `arXiv:2201.07177`
Eq. 3.13) directly inside the Lean 4 kernel using pure-kernel verification! -/
theorem gravity_cubic_world_record_723649 {M : ℝ} (S : Gravity4DArcSpectrum M)
    (hNull : S.Degree6CrossedNulls) :
    S.rScaled ≤ (723649 / 1000000 : ℝ) * S.g4 := by
  have hpos : 0 ≤ S.arcAvg WorldRecordCert.worldRecordDualS WorldRecordCert.worldRecordDualU :=
    S.arcAvg_nonneg _ _
      (fun _ hz0 hz1 _ hJ => WorldRecordCert.worldRecordDualS_nonneg hz0 hz1 hJ)
      (fun _ hz0 hz1 _ hJ4 => WorldRecordCert.worldRecordDualU_nonneg hz0 hz1 hJ4)
  unfold WorldRecordCert.worldRecordDualS WorldRecordCert.worldRecordDualU at hpos
  repeat rw [S.arcAvg_add] at hpos
  repeat rw [S.arcAvg_smul] at hpos
  change 0 ≤
    (723649 / 1000000 : ℝ) * S.g4 +
    WorldRecordCert.lam1 * S.mhvNull 2 1 +
    WorldRecordCert.lam2 * S.mhvNull 3 1 +
    WorldRecordCert.lam3 * S.mhvNull 3 3 +
    WorldRecordCert.lam4 * S.mhvNull 4 1 +
    WorldRecordCert.lam5 * S.mhvNull 4 3 +
    WorldRecordCert.lam6 * S.mhvNull 5 1 +
    WorldRecordCert.lam7 * S.mhvNull 5 3 +
    WorldRecordCert.lam8 * S.mhvNull 5 5 +
    WorldRecordCert.lam9 * S.mhvNull 6 1 +
    WorldRecordCert.lam10 * S.mhvNull 6 3 +
    WorldRecordCert.lam11 * S.mhvNull 6 5 +
    WorldRecordCert.lam12 * S.crossedNull 4 0 +
    WorldRecordCert.lam13 * S.crossedNull 5 0 +
    WorldRecordCert.lam14 * S.crossedNull 5 1 +
    WorldRecordCert.lam15 * S.crossedNull 6 0 +
    WorldRecordCert.lam16 * S.crossedNull 6 1 +
    WorldRecordCert.lam17 * S.crossedNull 6 2 +
    (-1) * S.rScaled at hpos
  rw [hNull.mhv_2_1, hNull.mhv_3_1, hNull.mhv_3_3, hNull.mhv_4_1, hNull.mhv_4_3,
    hNull.mhv_5_1, hNull.mhv_5_3, hNull.mhv_5_5, hNull.mhv_6_1, hNull.mhv_6_3, hNull.mhv_6_5,
    hNull.cross_4_0, hNull.cross_5_0, hNull.cross_5_1, hNull.cross_6_0, hNull.cross_6_1,
    hNull.cross_6_2] at hpos
  linarith

/-- Physical-coupling form of `gravity_cubic_world_record_723649`. -/
theorem gravity_cubic_world_record_723649_physical {M G α3 α3tilde : ℝ}
    (S : Gravity4DArcSpectrum M) (hNull : S.Degree6CrossedNulls)
    (hr_eq : (2 * Real.pi * G) * M ^ 2 * (α3 ^ 2 + α3tilde ^ 2) = S.rScaled) :
    (2 * Real.pi * G) * M ^ 2 * (α3 ^ 2 + α3tilde ^ 2) ≤ (723649 / 1000000 : ℝ) * S.g4 := by
  rw [hr_eq]
  exact gravity_cubic_world_record_723649 S hNull

/-- **FLAGSHIP THEOREM 2 (`world_record_beats_chiang_2022`)**:
Our Lean-proved ceiling $\frac{723649}{1000000}$ strictly beats:
1. Chiang–Huang–Li–Rodina–Weng (`arXiv:2201.07177` Eq. 3.13, `0.72399 = 72399/100000`) by
   **exact margin `341/1000000`**,
2. The degree-6 uncrossed MHV bound (`725529/1000000`), and
3. The degree-3 compact bound (`13/15`). -/
theorem world_record_beats_chiang_2022 :
    (723649 / 1000000 : ℝ) < (72399 / 100000 : ℝ) ∧
    (72399 / 100000 : ℝ) - (723649 / 1000000 : ℝ) = (341 / 1000000 : ℝ) ∧
    (723649 / 1000000 : ℝ) < (725529 / 1000000 : ℝ) ∧
    (723649 / 1000000 : ℝ) < (13 / 15 : ℝ) := by
  norm_num

/-- **FLAGSHIP THEOREM 3 (`r3_world_record_uv_cutoff`)**:
Under degree-6 crossed 4D quantum-gravity causality (`Degree6CrossedNulls S`), ANY nonzero cubic
$R^3$ coupling ($\alpha_3^2 + \tilde\alpha_3^2 > 0$) forces:
1. **Sharpened UV Mass-Scale Ceiling**:
   $$M^2 \le \frac{723649}{1000000}\,\frac{g_4}{(2\pi G)(\alpha_3^2 + \tilde\alpha_3^2)},$$
2. **Sharpened Ringdown / EFT Mass Ceiling**: whenever the cubic and quartic EFT length scales
   $\ell_{\text{cEFT}} > 0$, $\ell_{\text{qEFT}} > 0$ satisfy
   $\alpha_3^2 + \tilde\alpha_3^2 = 36\,\ell_{\text{cEFT}}^8$ and
   $g_4 = 32\pi G\,\ell_{\text{qEFT}}^6$
   (matching `phase6_sm_benchmarks.py` and `phase6_real_4d_sdp.py`:
   $\ell_{\text{cEFT}}^4 = \frac{1}{6}\sqrt{\alpha_3^2+\tilde\alpha_3^2}$,
   $\ell_{\text{qEFT}}^6 = \xi_1 + \xi_2 = \frac{g_4}{32\pi G}$):
   $$M \le \frac{2\sqrt{723649 / 1000000}}{3}\,\frac{\ell_{\text{qEFT}}^3}{\ell_{\text{cEFT}}^4}!$$ -/
theorem r3_world_record_uv_cutoff {M G α3 α3tilde : ℝ}
    (S : Gravity4DArcSpectrum M) (hNull : S.Degree6CrossedNulls)
    (hG : 0 < G)
    (hr_eq : (2 * Real.pi * G) * M ^ 2 * (α3 ^ 2 + α3tilde ^ 2) = S.rScaled)
    (hobs : 0 < α3 ^ 2 + α3tilde ^ 2) :
    M ^ 2 ≤ (723649 / 1000000 : ℝ) * S.g4 / ((2 * Real.pi * G) * (α3 ^ 2 + α3tilde ^ 2)) ∧
    (∀ ℓ_cEFT ℓ_qEFT : ℝ, 0 < ℓ_cEFT → 0 < ℓ_qEFT →
      α3 ^ 2 + α3tilde ^ 2 = 36 * ℓ_cEFT ^ 8 →
      S.g4 = 32 * Real.pi * G * ℓ_qEFT ^ 6 →
      M ≤ (2 * Real.sqrt (723649 / 1000000 : ℝ) / 3) * (ℓ_qEFT ^ 3 / ℓ_cEFT ^ 4)) := by
  have hbound := gravity_cubic_world_record_723649 S hNull
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piG : 0 < 2 * Real.pi * G := by positivity
  have hdenom : 0 < (2 * Real.pi * G) * (α3 ^ 2 + α3tilde ^ 2) := mul_pos h2piG hobs
  have hM2 : M ^ 2 ≤ (723649 / 1000000 : ℝ) * S.g4 / ((2 * Real.pi * G) * (α3 ^ 2 + α3tilde ^ 2)) := by
    rw [le_div_iff₀ hdenom]
    nlinarith
  refine ⟨hM2, ?_⟩
  intro ℓc ℓq hℓc hℓq hα3 hg4
  have hM2_eft : M ^ 2 ≤ ((2 * Real.sqrt (723649 / 1000000 : ℝ) / 3) * (ℓq ^ 3 / ℓc ^ 4)) ^ 2 := by
    have hrhs_sq :
        ((2 * Real.sqrt (723649 / 1000000 : ℝ) / 3) * (ℓq ^ 3 / ℓc ^ 4)) ^ 2 =
        (723649 / 1000000 : ℝ) * S.g4 / ((2 * Real.pi * G) * (α3 ^ 2 + α3tilde ^ 2)) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 723649 / 1000000),
        hg4, hα3]
      have hℓc8 : ℓc ^ 8 ≠ 0 := ne_of_gt (pow_pos hℓc 8)
      have hpiG : Real.pi * G ≠ 0 := ne_of_gt (mul_pos hpi hG)
      field_simp [hℓc8, hpiG]
      ring
    rw [hrhs_sq]
    exact hM2
  have hM_nn : 0 ≤ M := le_of_lt S.hM
  have hrhs_nn : 0 ≤ (2 * Real.sqrt (723649 / 1000000 : ℝ) / 3) * (ℓq ^ 3 / ℓc ^ 4) := by
    positivity
  calc
    M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_nn).symm
    _ ≤ Real.sqrt (((2 * Real.sqrt (723649 / 1000000 : ℝ) / 3) * (ℓq ^ 3 / ℓc ^ 4)) ^ 2) :=
        Real.sqrt_le_sqrt hM2_eft
    _ = (2 * Real.sqrt (723649 / 1000000 : ℝ) / 3) * (ℓq ^ 3 / ℓc ^ 4) :=
        Real.sqrt_sq hrhs_nn

/-! ### Part V: Exact Non-Vacuity & Sharpness Witnesses -/

/-- **Scalar Exchange Non-Vacuity Witness (`world_record_scalar_witness`)**:
For EVERY mass gap $M > 0$, a single unit-weight $s$-channel spin-0 scalar state ($J = 0, m^2 = M^2$)
satisfies ALL 17 exact degree-6 crossing null equations with $g_4 = 1 > 0$ and $r = 0$. -/
theorem world_record_scalar_witness {M : ℝ} (hM : 0 < M) :
    ∃ S : Gravity4DArcSpectrum M,
      S.Degree6CrossedNulls ∧ S.g4 = 1 ∧ S.rScaled = 0 := by
  let st : GravArcSState M := ⟨M ^ 2, 0, 1, le_rfl, ⟨0, rfl⟩, zero_le_one⟩
  let S : Gravity4DArcSpectrum M := ⟨hM, [st], []⟩
  have hM2 : M ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hM)
  have hC0 : casimir4D 0 = 0 := by unfold casimir4D; norm_num
  have hmhv0 : ∀ k i : ℕ, 1 ≤ i → mhvNullKernelS k i 1 0 = 0 := by
    intro k i hi
    unfold mhvNullKernelS taylorAtomS
    have hzero : ∀ n ∈ Finset.Icc i k,
        (Nat.choose n i : ℝ) * (-(1 / 2 : ℝ)) ^ (n - i) * jacobiP0Coeff 0 0 n = 0 := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hi (Finset.mem_Icc.mp hn).1
      rw [jacobiP0Coeff_eq_zero_of_gt (by omega)]
      ring
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hcross0 : ∀ k i : ℕ, i < k → crossedNullKernelS k i 1 0 = 0 := by
    intro k i hik
    unfold crossedNullKernelS taylorAtomS
    rw [jacobiP0Coeff_eq_zero_of_gt (by omega), mul_zero]
  refine ⟨S, ?_, ?_, ?_⟩
  · constructor <;>
      simp only [Gravity4DArcSpectrum.mhvNull, Gravity4DArcSpectrum.crossedNull,
        Gravity4DArcSpectrum.arcAvg, S, st, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, one_mul, div_self hM2]
    · exact hmhv0 2 1 (by omega)
    · exact hmhv0 3 1 (by omega)
    · exact hmhv0 3 3 (by omega)
    · exact hmhv0 4 1 (by omega)
    · exact hmhv0 4 3 (by omega)
    · exact hmhv0 5 1 (by omega)
    · exact hmhv0 5 3 (by omega)
    · exact hmhv0 5 5 (by omega)
    · exact hmhv0 6 1 (by omega)
    · exact hmhv0 6 3 (by omega)
    · exact hmhv0 6 5 (by omega)
    · exact hcross0 4 0 (by omega)
    · exact hcross0 5 0 (by omega)
    · exact hcross0 5 1 (by omega)
    · exact hcross0 6 0 (by omega)
    · exact hcross0 6 1 (by omega)
    · exact hcross0 6 2 (by omega)
  · simp [Gravity4DArcSpectrum.g4, Gravity4DArcSpectrum.arcAvg, S, st]
  · simp [Gravity4DArcSpectrum.rScaled, Gravity4DArcSpectrum.arcAvg, S, st, hC0]

/-- **FLAGSHIP THEOREM 4 (`world_record_nonvacuous_witness` — Exact 13-State Spinning Witness & Sharpness Proof)**:
For EVERY mass gap $M > 0$, there exists an explicit 13-state unitary 4D spinning UV spectrum
($s$-channel $J \in \{4,6,8,10\}$; $u$-channel even $J \in \{4,6,8,10,12,18\}$ and odd
$J \in \{7,9,11\}$, all at $m^2 = M^2$) satisfying:
1. **ALL 17 exact degree-6 crossing null equations** (`S.Degree6CrossedNulls`),
2. **Strictly positive quartic coupling** $g_4 = 826491505378992960 > 0$,
3. **Strictly positive cubic gravity coupling** $r_{\text{scaled}} = 598058540486928300 > 0$, AND
4. **Sharpness sandwich**: $\frac{723611}{1000000}\, g_4 < r_{\text{scaled}} \le \frac{723649}{1000000}\, g_4$
   — proving BOTH non-vacuity AND that our Lean-proved world-record ceiling `723649/1000000` is
   within `38/1000000` of the exact optimum of the degree-6 crossed 4D bootstrap! -/
theorem world_record_nonvacuous_witness {M : ℝ} (hM : 0 < M) :
    ∃ S : Gravity4DArcSpectrum M,
      S.Degree6CrossedNulls ∧
      0 < S.g4 ∧
      0 < S.rScaled ∧
      (723611 / 1000000 : ℝ) * S.g4 < S.rScaled ∧
      S.rScaled ≤ (723649 / 1000000 : ℝ) * S.g4 := by
  let s4  : GravArcSState M := ⟨M ^ 2, 4,  4024550982216180, le_rfl, ⟨2, rfl⟩, by norm_num⟩
  let s6  : GravArcSState M := ⟨M ^ 2, 6,  144994866709420,  le_rfl, ⟨3, rfl⟩, by norm_num⟩
  let s8  : GravArcSState M := ⟨M ^ 2, 8,  4464470112830,    le_rfl, ⟨4, rfl⟩, by norm_num⟩
  let s10 : GravArcSState M := ⟨M ^ 2, 10, 231719902050,     le_rfl, ⟨5, rfl⟩, by norm_num⟩
  let u4  : GravArcUState M := ⟨M ^ 2, 4,  816333818979116850, le_rfl, by omega, by norm_num⟩
  let u6  : GravArcUState M := ⟨M ^ 2, 6,  5712832995419875,   le_rfl, by omega, by norm_num⟩
  let u8  : GravArcUState M := ⟨M ^ 2, 8,  100067315324669,    le_rfl, by omega, by norm_num⟩
  let u10 : GravArcUState M := ⟨M ^ 2, 10, 2315795663272,      le_rfl, by omega, by norm_num⟩
  let u12 : GravArcUState M := ⟨M ^ 2, 12, 50286092220,        le_rfl, by omega, by norm_num⟩
  let u18 : GravArcUState M := ⟨M ^ 2, 18, 96593796,           le_rfl, by omega, by norm_num⟩
  let u7  : GravArcUState M := ⟨M ^ 2, 7,  163310116094255,    le_rfl, by omega, by norm_num⟩
  let u9  : GravArcUState M := ⟨M ^ 2, 9,  4630546929073,      le_rfl, by omega, by norm_num⟩
  let u11 : GravArcUState M := ⟨M ^ 2, 11, 237208818470,       le_rfl, by omega, by norm_num⟩
  let S : Gravity4DArcSpectrum M := ⟨hM, [s4, s6, s8, s10], [u4, u6, u8, u10, u12, u18, u7, u9, u11]⟩
  have hM2 : M ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hM)
  -- Helper: evaluate mhvNull and crossedNull at z = 1 cleanly via exact rational arithmetic
  have hNull : S.Degree6CrossedNulls := by
    have hmhv : ∀ k i : ℕ,
        S.mhvNull k i =
          (4024550982216180 : ℝ) * mhvNullKernelS k i 1 4 +
          (144994866709420 : ℝ) * mhvNullKernelS k i 1 6 +
          (4464470112830 : ℝ) * mhvNullKernelS k i 1 8 +
          (231719902050 : ℝ) * mhvNullKernelS k i 1 10 +
          (816333818979116850 : ℝ) * mhvNullKernelU k i 1 4 +
          (5712832995419875 : ℝ) * mhvNullKernelU k i 1 6 +
          (100067315324669 : ℝ) * mhvNullKernelU k i 1 8 +
          (2315795663272 : ℝ) * mhvNullKernelU k i 1 10 +
          (50286092220 : ℝ) * mhvNullKernelU k i 1 12 +
          (96593796 : ℝ) * mhvNullKernelU k i 1 18 +
          (163310116094255 : ℝ) * mhvNullKernelU k i 1 7 +
          (4630546929073 : ℝ) * mhvNullKernelU k i 1 9 +
          (237208818470 : ℝ) * mhvNullKernelU k i 1 11 := by
      intro k i
      simp only [Gravity4DArcSpectrum.mhvNull, Gravity4DArcSpectrum.arcAvg, S,
        s4, s6, s8, s10, u4, u6, u8, u10, u12, u18, u7, u9, u11,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, div_self hM2]
      ring
    have hcross : ∀ k i : ℕ,
        S.crossedNull k i =
          (4024550982216180 : ℝ) * crossedNullKernelS k i 1 4 +
          (144994866709420 : ℝ) * crossedNullKernelS k i 1 6 +
          (4464470112830 : ℝ) * crossedNullKernelS k i 1 8 +
          (231719902050 : ℝ) * crossedNullKernelS k i 1 10 +
          (816333818979116850 : ℝ) * crossedNullKernelU k i 1 4 +
          (5712832995419875 : ℝ) * crossedNullKernelU k i 1 6 +
          (100067315324669 : ℝ) * crossedNullKernelU k i 1 8 +
          (2315795663272 : ℝ) * crossedNullKernelU k i 1 10 +
          (50286092220 : ℝ) * crossedNullKernelU k i 1 12 +
          (96593796 : ℝ) * crossedNullKernelU k i 1 18 +
          (163310116094255 : ℝ) * crossedNullKernelU k i 1 7 +
          (4630546929073 : ℝ) * crossedNullKernelU k i 1 9 +
          (237208818470 : ℝ) * crossedNullKernelU k i 1 11 := by
      intro k i
      simp only [Gravity4DArcSpectrum.crossedNull, Gravity4DArcSpectrum.arcAvg, S,
        s4, s6, s8, s10, u4, u6, u8, u10, u12, u18, u7, u9, u11,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, div_self hM2]
      ring
    have hj8_1 : ∀ m : ℕ, jacobiP0Coeff 8 m 1 = casimir4D (m + 4) - 20 := fun m => by
      simpa using jacobi8_1 (show 4 ≤ m + 4 by omega)
    have hj8_2 : ∀ m : ℕ, jacobiP0Coeff 8 m 2 = (casimir4D (m + 4) - 20) * (casimir4D (m + 4) - 30) / 4 := fun m => by
      simpa using jacobi8_2 (show 4 ≤ m + 4 by omega)
    have hj8_3 : ∀ m : ℕ, jacobiP0Coeff 8 m 3 =
        (casimir4D (m + 4) - 20) * (casimir4D (m + 4) - 30) * (casimir4D (m + 4) - 42) / 36 := fun m => by
      simpa using jacobi8_3 (show 4 ≤ m + 4 by omega)
    have hj8_4 : ∀ m : ℕ, jacobiP0Coeff 8 m 4 =
        (casimir4D (m + 4) - 20) * (casimir4D (m + 4) - 30) * (casimir4D (m + 4) - 42) *
          (casimir4D (m + 4) - 56) / 576 := fun m => by
      simpa using jacobi8_4 (show 4 ≤ m + 4 by omega)
    have hj8_5 : ∀ m : ℕ, jacobiP0Coeff 8 m 5 =
        (casimir4D (m + 4) - 20) * (casimir4D (m + 4) - 30) * (casimir4D (m + 4) - 42) *
          (casimir4D (m + 4) - 56) * (casimir4D (m + 4) - 72) / 14400 := fun m => by
      simpa using jacobi8_5 (show 4 ≤ m + 4 by omega)
    have hj8_6 : ∀ m : ℕ, jacobiP0Coeff 8 m 6 =
        (casimir4D (m + 4) - 20) * (casimir4D (m + 4) - 30) * (casimir4D (m + 4) - 42) *
          (casimir4D (m + 4) - 56) * (casimir4D (m + 4) - 72) * (casimir4D (m + 4) - 90) / 518400 := fun m => by
      simpa using jacobi8_6 (show 4 ≤ m + 4 by omega)
    constructor
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_1_2, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_1, jacobi0_2, jacobiP0Coeff_zero_right, hj8_1, hj8_2, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_1_3, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_1, jacobi0_2, jacobi0_3, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_3_3, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_3, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_1_4, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_1, jacobi0_2, jacobi0_3, jacobi0_4, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, hj8_4, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_3_4, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_3, jacobi0_4, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, hj8_4, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_1_5, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_1, jacobi0_2, jacobi0_3, jacobi0_4, jacobi0_5,
        jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_3_5, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_3, jacobi0_4, jacobi0_5, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_5_5, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_5, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_1_6, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_1, jacobi0_2, jacobi0_3, jacobi0_4, jacobi0_5,
        jacobi0_6, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, hj8_6, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_3_6, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_3, jacobi0_4, jacobi0_5, jacobi0_6, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, hj8_6, casimir4D]
      norm_num [Nat.choose]
    · rw [hmhv]; unfold mhvNullKernelS mhvNullKernelU taylorAtomS taylorAtomU
      simp only [WorldRecordCert.sum_icc_5_6, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, jacobi0_5, jacobi0_6, jacobiP0Coeff_zero_right,
        hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, hj8_6, casimir4D]
      norm_num [Nat.choose]
    · rw [hcross]; unfold crossedNullKernelS crossedNullKernelU taylorAtomS taylorAtomU flipCoeffU
      simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        jacobi0_4, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, flip_0, casimir4D]
      norm_num [Nat.choose]
    · rw [hcross]; unfold crossedNullKernelS crossedNullKernelU taylorAtomS taylorAtomU flipCoeffU
      simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        jacobi0_5, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, flip_0, casimir4D]
      norm_num [Nat.choose]
    · rw [hcross]; unfold crossedNullKernelS crossedNullKernelU taylorAtomS taylorAtomU flipCoeffU
      have hs51 : (5 - 1 : ℕ) = 4 := rfl
      simp only [hs51, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        jacobi0_4, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, flip_0, flip_1, casimir4D]
      norm_num [Nat.choose]
    · rw [hcross]; unfold crossedNullKernelS crossedNullKernelU taylorAtomS taylorAtomU flipCoeffU
      simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        jacobi0_6, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, hj8_6, flip_0, casimir4D]
      norm_num [Nat.choose]
    · rw [hcross]; unfold crossedNullKernelS crossedNullKernelU taylorAtomS taylorAtomU flipCoeffU
      have hs61 : (6 - 1 : ℕ) = 5 := rfl
      simp only [hs61, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        jacobi0_5, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, hj8_5, flip_0, flip_1, casimir4D]
      norm_num [Nat.choose]
    · rw [hcross]; unfold crossedNullKernelS crossedNullKernelU taylorAtomS taylorAtomU flipCoeffU
      have hs62 : (6 - 2 : ℕ) = 4 := rfl
      simp only [hs62, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        jacobi0_4, jacobiP0Coeff_zero_right, hj8_1, hj8_2, hj8_3, hj8_4, flip_0, flip_1, flip_2, casimir4D]
      norm_num [Nat.choose]
  have hg4_val : S.g4 = 826491505378992960 := by
    simp only [Gravity4DArcSpectrum.g4, Gravity4DArcSpectrum.arcAvg, S,
      s4, s6, s8, s10, u4, u6, u8, u10, u12, u18, u7, u9, u11,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
    norm_num
  have hr_val : S.rScaled = 598058540486928300 := by
    simp only [Gravity4DArcSpectrum.rScaled, Gravity4DArcSpectrum.arcAvg, S,
      s4, s6, s8, s10, u4, u6, u8, u10, u12, u18, u7, u9, u11,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, div_self hM2,
      casimir4D]
    norm_num
  refine ⟨S, hNull, ?_, ?_, ?_, gravity_cubic_world_record_723649 S hNull⟩
  · rw [hg4_val]; norm_num
  · rw [hr_val]; norm_num
  · rw [hg4_val, hr_val]; norm_num

end GravBootstrap
