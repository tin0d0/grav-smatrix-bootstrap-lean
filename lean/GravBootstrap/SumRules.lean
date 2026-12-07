import GravBootstrap.Gegenbauer

/-!
# Gravitational Fixed-$t$ Dispersion Sum Rules & Crossing Null Constraints

This module formalizes the positive spectral representation of the $\mathcal{R}^4$-stripped
maximally supersymmetric 4-graviton amplitude
$$f(s, t) = \frac{1}{stu} + g_0 + g_2 \sigma_2 + g_3 \sigma_3 + g_4 \sigma_2^2 + g_5 \sigma_2 \sigma_3 + g_6 \sigma_2^3 + \dots$$
where $\sigma_2 = s^2 + t^2 + u^2$, $\sigma_3 = stu$, $s + t + u = 0$, $8\pi G = 1$, and UV mass gap $M = 1$.

With $z = s(s+t) = -su$, the fixed-$t$ dispersion relation yields the exact arc expansion
$$B_k(t) := [z^k]\left(f(s,t) - \frac{1}{stu}\right)
  = \left\langle \frac{2m^2 + t}{\left[m^2(m^2 + t)\right]^{k+1}}\, P_J^{(D)}\!\left(1 + \frac{2t}{m^2}\right) \right\rangle_\rho.$$
Expanding around $t = 0$ produces:
- Dispersive Wilson sum rules for $g_0, g_2, g_3, g_4, g_5, g_6$;
- Crossing null constraints $X_2 = 0, X_3 = 0, X_4 = 0, X_{5a} = 0, X_{5b} = 0, X_{6a} = 0$
  (matching both the fixed-$t$ $B_k(t)$ arcs and the $s^a t^b - s^b t^a$ crossing basis identically);
- The **Master Positivity Lemma** (`spectralAvg_nonneg`), **Cauchy–Schwarz Moment Inequality**
  (`spectralAvg_cauchy_schwarz`), **Rational Dual Functional Certificate Engine** (`DualCert.sound`),
  and **Smeared Graviton-Pole Bound Framework** (`smeared_grav_bound`).
-/

noncomputable section

namespace GravBootstrap

/-- A single heavy unitary exchange state $(m^2, J, \rho)$ in the UV spectrum above the
mass gap $M = 1$, with even spin $J \in 2\mathbb{N}$ and nonnegative spectral weight $\rho \ge 0$. -/
structure UVState where
  m2 : ℝ
  J : ℕ
  rho : ℝ
  hm2 : 1 ≤ m2
  hJ : Even J
  hrho : 0 ≤ rho

namespace UVState

lemma m2_pos (st : UVState) : 0 < st.m2 := lt_of_lt_of_le zero_lt_one st.hm2

lemma inv_m2_pos (st : UVState) : 0 < 1 / st.m2 := one_div_pos.mpr st.m2_pos

lemma inv_m2_le_one (st : UVState) : 1 / st.m2 ≤ 1 := by
  rw [div_le_one st.m2_pos]
  exact st.hm2

end UVState

/-- A finite positive spectral representation in $D$ spacetime dimensions (with mass gap $M = 1$). -/
structure Spectrum (D : ℕ) where
  states : List UVState

namespace Spectrum

variable {D : ℕ}

/-- Spectral average $\langle F(m^2, J) \rangle_\rho := \sum_{(m^2, J, \rho) \in S} \rho\, F(m^2, J)$. -/
def spectralAvg (S : Spectrum D) (F : ℝ → ℕ → ℝ) : ℝ :=
  (S.states.map (fun st => st.rho * F st.m2 st.J)).sum

lemma spectralAvg_zero (S : Spectrum D) : S.spectralAvg (fun _ _ => 0) = 0 := by
  unfold spectralAvg
  induction S.states with
  | nil => simp
  | cons st tl ih => simp [List.map_cons, List.sum_cons]

lemma spectralAvg_add (S : Spectrum D) (F G : ℝ → ℕ → ℝ) :
    S.spectralAvg (fun m2 J => F m2 J + G m2 J) = S.spectralAvg F + S.spectralAvg G := by
  unfold spectralAvg
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

lemma spectralAvg_sub (S : Spectrum D) (F G : ℝ → ℕ → ℝ) :
    S.spectralAvg (fun m2 J => F m2 J - G m2 J) = S.spectralAvg F - S.spectralAvg G := by
  unfold spectralAvg
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

lemma spectralAvg_smul (S : Spectrum D) (c : ℝ) (F : ℝ → ℕ → ℝ) :
    S.spectralAvg (fun m2 J => c * F m2 J) = c * S.spectralAvg F := by
  unfold spectralAvg
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

lemma spectralAvg_congr (S : Spectrum D) {F G : ℝ → ℕ → ℝ}
    (h : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → F m2 J = G m2 J) :
    S.spectralAvg F = S.spectralAvg G := by
  unfold spectralAvg
  induction S.states with
  | nil => rfl
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h st.m2 st.hm2 st.J st.hJ, ih]

/-- **Master Positivity Lemma**: If a functional $F(m^2, J)$ is nonnegative for every
$m^2 \ge 1$ and every even spin $J \in 2\mathbb{N}$, then its spectral average is nonnegative
for every unitary `Spectrum D`. -/
theorem spectralAvg_nonneg (S : Spectrum D) (F : ℝ → ℕ → ℝ)
    (hF : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ F m2 J) :
    0 ≤ S.spectralAvg F := by
  unfold spectralAvg
  induction S.states with
  | nil => simp
  | cons st tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg st.hrho (hF st.m2 st.hm2 st.J st.hJ)) ih

theorem spectralAvg_mono (S : Spectrum D) {F G : ℝ → ℕ → ℝ}
    (h : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → F m2 J ≤ G m2 J) :
    S.spectralAvg F ≤ S.spectralAvg G := by
  have hsub : 0 ≤ S.spectralAvg (fun m2 J => G m2 J - F m2 J) := by
    apply spectralAvg_nonneg
    intro m2 hm2 J hJ
    linarith [h m2 hm2 J hJ]
  rw [spectralAvg_sub] at hsub
  linarith

/-- **Cauchy–Schwarz Moment Inequality** for any unitary spectrum:
$\langle A \cdot B \rangle_\rho^2 \le \langle A^2 \rangle_\rho \langle B^2 \rangle_\rho$. -/
theorem spectralAvg_cauchy_schwarz (S : Spectrum D) (A B : ℝ → ℕ → ℝ) :
    (S.spectralAvg (fun m2 J => A m2 J * B m2 J)) ^ 2 ≤
      S.spectralAvg (fun m2 J => (A m2 J) ^ 2) * S.spectralAvg (fun m2 J => (B m2 J) ^ 2) := by
  set a := S.spectralAvg (fun m2 J => (A m2 J) ^ 2)
  set b := S.spectralAvg (fun m2 J => A m2 J * B m2 J)
  set c := S.spectralAvg (fun m2 J => (B m2 J) ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have h0 : 0 ≤ S.spectralAvg (fun m2 J => (t * A m2 J + B m2 J) ^ 2) := by
      apply spectralAvg_nonneg
      intro m2 _ J _
      positivity
    have heq : S.spectralAvg (fun m2 J => (t * A m2 J + B m2 J) ^ 2) =
        a * t ^ 2 + 2 * b * t + c := by
      have hpoint : ∀ m2 J, (t * A m2 J + B m2 J) ^ 2 =
          (t ^ 2) * (A m2 J) ^ 2 + (2 * t) * (A m2 J * B m2 J) + (B m2 J) ^ 2 := by
        intro m2 J; ring
      simp_rw [hpoint]
      rw [spectralAvg_add, spectralAvg_add, spectralAvg_smul, spectralAvg_smul]
      ring
    linarith
  have ha : 0 ≤ a := by
    apply spectralAvg_nonneg; intro m2 _ J _; positivity
  by_cases ha0 : a = 0
  · rw [ha0] at hquad ⊢
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(c + 1) / (2 * b))
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [h2b]
        ring
      linarith
    rw [hb0]
    norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmin := hquad (-b / a)
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha_ne]; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-! ### Dispersive Wilson Coefficient Kernels and Sum Rules -/

/-- Kernel for $g_0 = \langle 2 / m^2 \rangle_\rho$ (from $B_0(0)$). -/
def k_g0 (m2 : ℝ) (_J : ℕ) : ℝ := 2 / m2

/-- Kernel for $g_2 = \langle 1 / m^6 \rangle_\rho$ (from $B_1(0) = 2 g_2$). -/
def k_g2 (m2 : ℝ) (_J : ℕ) : ℝ := 1 / m2 ^ 3

/-- Kernel for $g_3 = \langle (3 - 4 v_{J,1}^{(D)}) / m^8 \rangle_\rho$ (from $[t^1] B_1(t) = -g_3$). -/
noncomputable def k_g3 (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (3 - 4 * vCoeff D J 1) / m2 ^ 4

/-- Kernel for $g_4 = \langle 1 / (2 m^{10}) \rangle_\rho$ (from $B_2(0) = 4 g_4$). -/
def k_g4 (m2 : ℝ) (_J : ℕ) : ℝ := 1 / (2 * m2 ^ 5)

/-- Kernel for $g_5 = \langle (5 - 4 v_{J,1}^{(D)}) / (2 m^{12}) \rangle_\rho$ (from $[t^1] B_2(t) = -2 g_5$). -/
noncomputable def k_g5 (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (5 - 4 * vCoeff D J 1) / (2 * m2 ^ 6)

/-- Kernel for $g_6 = \langle 1 / (4 m^{14}) \rangle_\rho$ (from $B_3(0) = 8 g_6$). -/
def k_g6 (m2 : ℝ) (_J : ℕ) : ℝ := 1 / (4 * m2 ^ 7)

def g0 (S : Spectrum D) : ℝ := S.spectralAvg k_g0
def g2 (S : Spectrum D) : ℝ := S.spectralAvg k_g2
noncomputable def g3 (S : Spectrum D) : ℝ := S.spectralAvg (k_g3 D)
def g4 (S : Spectrum D) : ℝ := S.spectralAvg k_g4
noncomputable def g5 (S : Spectrum D) : ℝ := S.spectralAvg (k_g5 D)
def g6 (S : Spectrum D) : ℝ := S.spectralAvg k_g6

/-! ### Crossing Null Constraint Kernels

Each null constraint arises directly from $s \leftrightarrow t$ crossing of the fixed-$t$
dispersion arcs $B_k(t)$ and coincides term-for-term with the $s^a t^b - s^b t^a$ basis:
- $X_2$: $[t^1] B_0(t) = 0$ $\iff$ $s^0 t^1 - s^1 t^0$, weight $1/m^4$.
- $X_3$: $[t^2] B_0(t) - B_1(0) = 0$ $\iff$ $s^0 t^2 - s^2 t^0$, weight $1/m^6$.
- $X_4$: $[t^3] B_0(t) = 0$ $\iff$ $s^0 t^3 - s^3 t^0$, weight $1/m^8$.
- $X_{5a}$: $[t^2] B_1(t) - 2 B_2(0) = 0$ $\iff$ $s^1 t^3 - s^3 t^1$, weight $1/m^{10}$ (purely $B_1, B_2$).
- $X_{5b}$: $[t^4] B_0(t) - B_2(0) = 0$ $\iff$ $s^0 t^4 - s^4 t^0$, weight $1/m^{10}$.
- $X_{6a}$: $[t^3] B_1(t) - [t^1] B_2(t) = 0$, weight $1/m^{12}$ (purely $B_1, B_2$).
-/

noncomputable def k_X2 (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (4 * vCoeff D J 1 - 1) / m2 ^ 2

noncomputable def k_X3 (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (8 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) / m2 ^ 3

noncomputable def k_X4 (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (16 * vCoeff D J 3 - 4 * vCoeff D J 2 + 2 * vCoeff D J 1 - 1) / m2 ^ 4

noncomputable def k_X5a (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (8 * vCoeff D J 2 - 6 * vCoeff D J 1) / m2 ^ 5

noncomputable def k_X5b (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (32 * vCoeff D J 4 - 8 * vCoeff D J 3 + 4 * vCoeff D J 2 - 2 * vCoeff D J 1 - 1) / m2 ^ 5

noncomputable def k_X6a (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (16 * vCoeff D J 3 - 12 * vCoeff D J 2 + 4 * vCoeff D J 1) / m2 ^ 6

noncomputable def X2 (S : Spectrum D) : ℝ := S.spectralAvg (k_X2 D)
noncomputable def X3 (S : Spectrum D) : ℝ := S.spectralAvg (k_X3 D)
noncomputable def X4 (S : Spectrum D) : ℝ := S.spectralAvg (k_X4 D)
noncomputable def X5a (S : Spectrum D) : ℝ := S.spectralAvg (k_X5a D)
noncomputable def X5b (S : Spectrum D) : ℝ := S.spectralAvg (k_X5b D)
noncomputable def X6a (S : Spectrum D) : ℝ := S.spectralAvg (k_X6a D)

/-- Full set of degree-$\le 5$ crossing null constraints for a crossing-symmetric UV spectrum. -/
structure CrossingSymmetric (S : Spectrum D) : Prop where
  hX2 : S.X2 = 0
  hX3 : S.X3 = 0
  hX4 : S.X4 = 0
  hX5a : S.X5a = 0
  hX5b : S.X5b = 0
  hX6a : S.X6a = 0

/-! ### Rational Dual Functional Certificate Engine -/

/-- An exact rational dual functional certificate specifying linear combinations of
Wilson coefficients $(g_0, g_2, g_3, g_4, g_5)$ and crossing null constraints
$(X_2, X_3, X_4, X_{5a}, X_{5b}, X_{6a})$. -/
structure DualCert where
  c0 : ℚ := 0
  c2 : ℚ := 0
  c3 : ℚ := 0
  c4 : ℚ := 0
  c5 : ℚ := 0
  a2 : ℚ := 0
  a3 : ℚ := 0
  a4 : ℚ := 0
  a5a : ℚ := 0
  a5b : ℚ := 0
  a6a : ℚ := 0

/-- Pointwise spectral kernel evaluated by a `DualCert` at $(m^2, J)$ in $D$ dimensions. -/
noncomputable def DualCert.kernel (cert : DualCert) (D : ℕ) (m2 : ℝ) (J : ℕ) : ℝ :=
  (cert.c0 : ℝ) * k_g0 m2 J +
  (cert.c2 : ℝ) * k_g2 m2 J +
  (cert.c3 : ℝ) * k_g3 D m2 J +
  (cert.c4 : ℝ) * k_g4 m2 J +
  (cert.c5 : ℝ) * k_g5 D m2 J +
  (cert.a2 : ℝ) * k_X2 D m2 J +
  (cert.a3 : ℝ) * k_X3 D m2 J +
  (cert.a4 : ℝ) * k_X4 D m2 J +
  (cert.a5a : ℝ) * k_X5a D m2 J +
  (cert.a5b : ℝ) * k_X5b D m2 J +
  (cert.a6a : ℝ) * k_X6a D m2 J

/-- **Dual Certificate Soundness Theorem**: Any rational dual certificate whose pointwise
spectral kernel is nonnegative on $m^2 \ge 1, J \in 2\mathbb{N}$ automatically yields a
rigorous EFT inequality on $(g_0, g_2, g_3, g_4, g_5)$ for every crossing-symmetric spectrum. -/
theorem DualCert.sound (cert : DualCert) (S : Spectrum D)
    (hX2 : cert.a2 ≠ 0 → S.X2 = 0)
    (hX3 : cert.a3 ≠ 0 → S.X3 = 0)
    (hX4 : cert.a4 ≠ 0 → S.X4 = 0)
    (hX5a : cert.a5a ≠ 0 → S.X5a = 0)
    (hX5b : cert.a5b ≠ 0 → S.X5b = 0)
    (hX6a : cert.a6a ≠ 0 → S.X6a = 0)
    (hpos : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ cert.kernel D m2 J) :
    0 ≤ (cert.c0 : ℝ) * S.g0 + (cert.c2 : ℝ) * S.g2 + (cert.c3 : ℝ) * S.g3 +
        (cert.c4 : ℝ) * S.g4 + (cert.c5 : ℝ) * S.g5 := by
  have havg : 0 ≤ S.spectralAvg (cert.kernel D) := S.spectralAvg_nonneg _ hpos
  have hexp : S.spectralAvg (cert.kernel D) =
      (cert.c0 : ℝ) * S.g0 + (cert.c2 : ℝ) * S.g2 + (cert.c3 : ℝ) * S.g3 +
      (cert.c4 : ℝ) * S.g4 + (cert.c5 : ℝ) * S.g5 +
      (cert.a2 : ℝ) * S.X2 + (cert.a3 : ℝ) * S.X3 + (cert.a4 : ℝ) * S.X4 +
      (cert.a5a : ℝ) * S.X5a + (cert.a5b : ℝ) * S.X5b + (cert.a6a : ℝ) * S.X6a := by
    unfold DualCert.kernel g0 g2 g3 g4 g5 X2 X3 X4 X5a X5b X6a
    simp only [spectralAvg_add, spectralAvg_smul]
  have hz : ∀ (q : ℚ) (x : ℝ), (q ≠ 0 → x = 0) → (q : ℝ) * x = 0 := by
    intro q x hq
    by_cases h : q = 0
    · simp [h]
    · rw [hq h, mul_zero]
  rw [hexp, hz _ _ hX2, hz _ _ hX3, hz _ _ hX4, hz _ _ hX5a, hz _ _ hX5b, hz _ _ hX6a] at havg
  linarith

/-! ### Smeared Graviton-Pole Dispersion Framework ($8\pi G = 1$) -/

/-- A smeared graviton-pole dispersion relation pairing the superconvergent $1/(-t)$ graviton-pole
arc $B_{-1}(-p^2)$ with an improved $B_0(-p^2)$ arc, normalized to $8\pi G = 1$.
For any concrete smearing weight $w(p)$ yielding EFT constant $C_G$ (from $\int w(p) p^{-2}\,dp$)
and EFT coefficient $c_0$ on $g_0$ (from $\int w_0(p)\,dp$), the UV dispersive side equals
`S.spectralAvg K_grav`. -/
structure SmearedGravSumRule (S : Spectrum D) where
  C_G : ℝ
  c0 : ℝ
  K_grav : ℝ → ℕ → ℝ
  hc0_pos : 0 < c0
  hsum : C_G - c0 * S.g0 = S.spectralAvg K_grav

/-- **Master Smeared Graviton-Pole Bound Theorem**: Whenever the smeared gravitational kernel
is pointwise nonnegative for all $m^2 \ge 1$ and even spins $J \in 2\mathbb{N}$, the EFT
Wilson coefficient $g_0$ is rigorously bounded above in units of $8\pi G / M^6 = 1$ by
$g_0 \le C_G / c_0$. -/
theorem smeared_grav_bound (S : Spectrum D) (sr : SmearedGravSumRule S)
    (hpos : ∀ m2 : ℝ, 1 ≤ m2 → ∀ J : ℕ, Even J → 0 ≤ sr.K_grav m2 J) :
    S.g0 ≤ sr.C_G / sr.c0 := by
  have hnn : 0 ≤ S.spectralAvg sr.K_grav := S.spectralAvg_nonneg _ hpos
  rw [← sr.hsum] at hnn
  rw [le_div_iff₀ sr.hc0_pos]
  linarith

end Spectrum

end GravBootstrap

end
