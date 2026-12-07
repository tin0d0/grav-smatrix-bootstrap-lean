import GravBootstrap.RealWorld4D

/-!
# Phase 8: Formal Proof of the 4D Black-Hole Weak Gravity Conjecture (WGC)
# from 4D S-Matrix Causality in Lean 4

This module formally proves the black-hole Weak Gravity Conjecture (WGC) and the exact
Goon–Penco / Cheung–Liu–Remmen entropy–extremality correspondence directly from our
4D non-supersymmetric spinning S-matrix causality theorems (`GravBootstrap.RealWorld4D`),
with every single rational prefactor independently derived from first principles on the
4D dyonic Reissner–Nordström metric in `python/track2/phase8_wgc_verify.py` (64/64 checks).

## Physical Action & Conventions (100% Reconciled with `RealWorld4D.lean`)
In 4D mostly-plus signature $(-,+,+,+)$, MTW/Wald curvature ($R(S^3) = +6$, $R_{\mu\nu} = +\kappa^2 T_{\mu\nu}$),
$\kappa^2 = 8\pi G = 1 / M_{\text{Pl}}^2$, the field-redefined Weyl-basis 4D Einstein–Maxwell + $R^4$ EFT is:
$$\mathcal{L} = \frac{M_{\text{Pl}}^2}{2} R - \frac{1}{4} F^2
  + \frac{c_1}{4} (F^2)^2 + \frac{c_2}{4} (F\tilde F)^2 + \frac{c_3}{4} (F^2)(F\tilde F)
  + \beta_{\text{Weyl}}\, W_{\mu\nu\rho\sigma} F^{\mu\nu} F^{\rho\sigma}
  + \frac{M_{\text{Pl}}^2}{2}\big(\xi_1 \mathcal{C}^2 + \xi_2 \tilde{\mathcal{C}}^2 + \xi_3 \mathcal{C}\tilde{\mathcal{C}}\big),$$
where $c_i = 4 a_i$ matches `c1_QED`, `c2_QED`, `c3_QED` in `RealWorld4D.lean`, $\xi_1 = \alpha_4 / 4$
matches `bhLovePolar` and `bhHorizonShift` in `RealWorld4D.lean`, and $\tilde{\mathcal{C}} = 0$
identically on static spherically symmetric dyonic Reissner–Nordström black holes.

For a dyonic Reissner–Nordström black hole of electric charge $q = Q\cos\theta$, magnetic charge
$p = Q\sin\theta$, outer/inner horizons $r_+ > r_- \ge 0$, extremal horizon radius
$r_0 = G M_{\text{ext}} = Q / (\sqrt{2} M_{\text{Pl}})$, Hawking temperature
$T_0 = (r_+ - r_-) / (4\pi r_+^2)$, and extremal mass $M_{\text{ext}} = 8\pi M_{\text{Pl}}^2 r_0$:

- **Exact Dyonic Extremality Shift:**
  $$\frac{\Delta(Q/M)_{\text{ext}}(\theta)}{(Q/M)_0}
    = \frac{2 M_{\text{Pl}}^2}{5 r_0^2}\Big[c_1\cos^2(2\theta) + c_2\sin^2(2\theta)
      + c_3\cos(2\theta)\sin(2\theta) - \frac{\beta_{\text{Weyl}}}{M_{\text{Pl}}^2}\cos(2\theta)\Big]
      + \frac{64}{715}\,\frac{\xi_1}{r_0^6}.$$
- **Exact Non-Extremal Wald Entropy Shift (at fixed $M, q, p$; equals Reall–Santos identically):**
  $$\Delta S_{\text{Wald}}(r_+, r_-, \theta) = \frac{16\pi^2 M_{\text{Pl}}^2}{r_+ - r_-}\left[
      \frac{4 M_{\text{Pl}}^2 r_-^2}{5 r_+}\big(c_1\cos^2(2\theta) + c_2\sin^2(2\theta) + c_3\cos(2\theta)\sin(2\theta)\big)
      + \frac{2 r_-(3 r_- - 5 r_+)}{5 r_+}\beta_{\text{Weyl}}\cos(2\theta)
      + \frac{8\xi_1}{715 r_+^7} P_4(r_+, r_-)\right],$$
  where $P_4(r_+, r_-) = 715 r_+^4 - 2288 r_+^3 r_- + 2886 r_+^2 r_-^2 - 1664 r_+ r_-^3 + 367 r_-^4$.

## Six Flagship Theorems Proved (Fully Kernel-Verified, Zero Placeholders or Custom Assumptions)
1. `wgc_entropy_extremality_equiv`: Universal Goon–Penco / Cheung–Liu–Remmen equivalence
   $\Delta(Q/M)_{\text{ext}} \ge 0 \iff \mathcal{S}_{\text{ext}} \ge 0 \iff \Delta M_{\text{ext}} \le 0$
   (and strict variants), plus exact non-extremal $T_0 \Delta S_{\text{Wald}}$ pole cancellation.
2. `wgc_pure_f4_dyonic_unconditional`: From `Photon4DSpectrum M` (`RealWorld4D.lean`), pure-$F^4$
   causality (allowing arbitrary CP violation $c_3^2 \le 4 c_1 c_2$) unconditionally proves
   $\Delta(Q/M)_{\text{ext}}(\theta) \ge 0$ AND $\Delta S_{\text{Wald}}(r_+, r_-, \theta) \ge 0$ for ALL
   dyonic angles $\theta \in \mathbb{R}$ and ALL $0 \le r_- < r_+$, with strict positivity theorems.
3. `wgc_einstein_maxwell_dyonic_iff` & `wgc_einstein_maxwell_dyonic_criterion` &
   `wgc_rf2_violation_witness`: Exact necessary-and-sufficient condition on $(c_1, c_2, \beta_{\text{Weyl}}, M_{\text{Pl}})$
   for all-angle dyonic WGC, general CP-violating dominance criterion, and explicit intermediate-angle
   counterexample witness where electric, magnetic, and $45^\circ$-dyonic black holes all satisfy WGC
   yet an intermediate dyonic angle violates it!
4. `wgc_real_universe_qed_and_sm`: Formal proof that our actual universe's 1-loop Spinor QED (electron),
   1-loop Scalar QED, and 1-loop Standard Model $W^\pm$ boson satisfy STRICT dyonic WGC for EVERY
   $\theta \in \mathbb{R}$, with exact dyonic ratios $7/4$, $1/7$, and $27/29$ and exact gravitational
   $z$-thresholds ($z > \sqrt{6}$ for Dirac, $3 z^4 > 48 z^2 + 2$ for scalar).
5. `wgc_r4_gravity_contribution` & `wgc_combined_f4_r4_unconditional`: From `Gravity4DSpectrum M`
   (`RealWorld4D.lean`), pure-$R^4$ causality proves BOTH $\Delta(Q/M)_{\text{ext}}|_{R^4} \ge 0$
   AND $\Delta S_{\text{Wald}}|_{R^4}(r_+, r_-) \ge 0$ for ALL charged black holes $0 \le r_- < r_+$
   (from Schwarzschild $r_- = 0$ where $\Delta S_{\text{Wald}}/S_0 = +\frac{1}{4}\xi_1/R^6$ to extremal RN!).
6. `wgc_multi_species_qed_gr_bound`: Using `QEDGRSpecies` from `RealWorld4D.lean`, ANY non-empty
   mixture of $N$ minimally coupled massive charged Dirac fermions and complex scalars with
   $z_i = 2\sqrt{2}|q_i| M_{\text{Pl}} / M_i \ge z_{\min}$ ($z_{\min}^2 \ge 321/20$, e.g. $z_i \ge \sqrt{17}$)
   satisfies STRICT dyonic WGC for EVERY $\theta \in \mathbb{R}$!
-/

noncomputable section

namespace GravBootstrap

/-! ### Part I: Exact 4D Dyonic Reissner–Nordström EFT Observables & Wald Entropy -/

/-- Exact dyonic angular electromagnetic quadratic + Weyl-tidal form (in `c_i = 4 a_i` convention):
$$\mathcal{Q}_{\text{EM}}(\theta) = c_1 \cos^2(2\theta) + c_2 \sin^2(2\theta)
  + c_3 \cos(2\theta)\sin(2\theta) - \frac{\beta_{\text{Weyl}}}{M_{\text{Pl}}^2}\cos(2\theta).$$ -/
def emWGCForm (c₁ c₂ c₃ β M_Pl θ : ℝ) : ℝ :=
  c₁ * (Real.cos (2 * θ)) ^ 2 +
  c₂ * (Real.sin (2 * θ)) ^ 2 +
  c₃ * Real.cos (2 * θ) * Real.sin (2 * θ) -
  (β / M_Pl ^ 2) * Real.cos (2 * θ)

/-- Exact first-order fractional extremality shift $\Delta(Q/M)_{\text{ext}}(\theta) / (Q/M)_0$
of a 4D dyonic Reissner–Nordström black hole of extremal horizon radius
$r_0 = G M_{\text{ext}} = Q / (\sqrt{2} M_{\text{Pl}})$ in the 4D Einstein–Maxwell + $F^4$ + $W F^2$ + $R^4$ EFT:
$$\frac{\Delta(Q/M)_{\text{ext}}(\theta)}{(Q/M)_0}
  = \frac{2 M_{\text{Pl}}^2}{5 r_0^2}\,\mathcal{Q}_{\text{EM}}(\theta) + \frac{64}{715}\,\frac{\xi_1}{r_0^6}.$$ -/
def bhExtremalityShift (c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ : ℝ) : ℝ :=
  (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * emWGCForm c₁ c₂ c₃ β M_Pl θ +
  (64 / 715 : ℝ) * (ξ₁ / r₀ ^ 6)

/-- Unperturbed Hawking temperature $T_0 = (r_+ - r_-) / (4\pi r_+^2)$ of a 4D Reissner–Nordström
black hole with outer/inner horizons $r_+ > r_- \ge 0$. -/
def bhHawkingTemp0 (rp rm : ℝ) : ℝ :=
  (rp - rm) / (4 * Real.pi * rp ^ 2)

/-- Unperturbed extremal ADM mass $M_{\text{ext}} = 8\pi M_{\text{Pl}}^2 r_0$ (since $r_0 = G M_{\text{ext}}$
and $8\pi G = M_{\text{Pl}}^{-2}$). -/
def bhExtremalMass0 (M_Pl r₀ : ℝ) : ℝ :=
  8 * Real.pi * M_Pl ^ 2 * r₀

/-- Unperturbed Bekenstein–Hawking entropy $S_0 = 8\pi^2 M_{\text{Pl}}^2 r_+^2 = A_H / (4 G)$. -/
def bhBekensteinEntropy0 (M_Pl rp : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * M_Pl ^ 2 * rp ^ 2

/-- Exact non-extremal pure-$R^4$ ($\mathcal{C}^2$) Wald-entropy quartic polynomial
$P_4(r_+, r_-) = 715 r_+^4 - 2288 r_+^3 r_- + 2886 r_+^2 r_-^2 - 1664 r_+ r_-^3 + 367 r_-^4$. -/
def r4EntropyPoly (rp rm : ℝ) : ℝ :=
  715 * rp ^ 4 - 2288 * rp ^ 3 * rm + 2886 * rp ^ 2 * rm ^ 2 -
  1664 * rp * rm ^ 3 + 367 * rm ^ 4

/-- Exact positive-integer identity for `r4EntropyPoly` in terms of $(r_+, r_+ - r_-)$:
$$P_4(r_+, r_-) = 367(r_+ - r_-)^4 + 196 r_+(r_+ - r_-)^3 + 96 r_+^2(r_+ - r_-)^2
  + 40 r_+^3(r_+ - r_-) + 16 r_+^4.$$ -/
theorem r4EntropyPoly_pos_expansion (rp rm : ℝ) :
    r4EntropyPoly rp rm =
      367 * (rp - rm) ^ 4 + 196 * rp * (rp - rm) ^ 3 +
      96 * rp ^ 2 * (rp - rm) ^ 2 + 40 * rp ^ 3 * (rp - rm) + 16 * rp ^ 4 := by
  unfold r4EntropyPoly; ring

/-- `r4EntropyPoly rp rm ≥ 16 rp^4 > 0` for EVERY charged black hole with $r_- \le r_+$ and $r_+ > 0$! -/
theorem r4EntropyPoly_ge_16_pow4 {rp rm : ℝ} (hrp : 0 < rp) (hle : rm ≤ rp) :
    16 * rp ^ 4 ≤ r4EntropyPoly rp rm := by
  rw [r4EntropyPoly_pos_expansion]
  have hd : 0 ≤ rp - rm := sub_nonneg.mpr hle
  have h1 : 0 ≤ 367 * (rp - rm) ^ 4 + 196 * rp * (rp - rm) ^ 3 +
      96 * rp ^ 2 * (rp - rm) ^ 2 + 40 * rp ^ 3 * (rp - rm) := by positivity
  linarith

theorem r4EntropyPoly_pos {rp rm : ℝ} (hrp : 0 < rp) (hle : rm ≤ rp) :
    0 < r4EntropyPoly rp rm := by
  have h := r4EntropyPoly_ge_16_pow4 hrp hle
  have h16 : 0 < 16 * rp ^ 4 := by positivity
  linarith

lemma r4EntropyPoly_diag (r₀ : ℝ) : r4EntropyPoly r₀ r₀ = 16 * r₀ ^ 4 := by
  unfold r4EntropyPoly; ring

lemma r4EntropyPoly_schwarzschild (rp : ℝ) : r4EntropyPoly rp 0 = 715 * rp ^ 4 := by
  unfold r4EntropyPoly; ring

/-- Exact finite numerator $T_0 \cdot \Delta S_{\text{Wald}}(r_+, r_-, \theta)$ (free of the
$1/(r_+ - r_-)$ extremal pole!) for ANY non-extremal dyonic Reissner–Nordström black hole. -/
def bhTempTimesWaldShift (c₁ c₂ c₃ β ξ₁ M_Pl rp rm θ : ℝ) : ℝ :=
  (4 * Real.pi * M_Pl ^ 2 / rp ^ 2) *
    ((4 * M_Pl ^ 2 * rm ^ 2 / (5 * rp)) *
        (c₁ * (Real.cos (2 * θ)) ^ 2 + c₂ * (Real.sin (2 * θ)) ^ 2 +
          c₃ * Real.cos (2 * θ) * Real.sin (2 * θ)) +
      (2 * rm * (3 * rm - 5 * rp) / (5 * rp)) * β * Real.cos (2 * θ) +
      (8 / 715 : ℝ) * (ξ₁ / rp ^ 7) * r4EntropyPoly rp rm)

/-- Exact first-order non-extremal Wald entropy shift $\Delta S_{\text{Wald}}(r_+, r_-, \theta)$
at fixed ADM mass $M$ and charges $(q, p)$ (independently verified to equal both
$\delta S_{\text{area}} + \delta S_{\text{explicit}}$ and the Reall–Santos Euclidean free-energy
integral $\frac{4\pi}{T_0} \int_{r_+}^{\infty} r^2 \Delta\mathcal{L}|_0\,dr$ identically for all
$r_+ > r_-$ and all $\theta$). -/
def bhWaldEntropyShift (c₁ c₂ c₃ β ξ₁ M_Pl rp rm θ : ℝ) : ℝ :=
  bhTempTimesWaldShift c₁ c₂ c₃ β ξ₁ M_Pl rp rm θ / bhHawkingTemp0 rp rm

/-- Exact Goon–Penco extremal entropy-shift residue $\mathcal{S}_{\text{ext}}(\theta) \equiv
\lim_{r_- \to r_0^-} T_0 \, \Delta S_{\text{Wald}}(r_0, r_-, \theta)$, obtained by evaluating the
pole-free product `bhTempTimesWaldShift` at $r_+ = r_- = r_0$. -/
def bhExtremalEntropyResidue (c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ : ℝ) : ℝ :=
  bhTempTimesWaldShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ r₀ θ

/-- Exact first-order extremal mass shift $\Delta M_{\text{ext}}(q, p)$ at fixed dyonic charge
$(q, p)$: since $Q/M = (Q/M)_0 (1 - \Delta M_{\text{ext}} / M_{\text{ext}})$,
$\Delta M_{\text{ext}} = -M_{\text{ext}} \cdot \frac{\Delta(Q/M)_{\text{ext}}}{(Q/M)_0}$. -/
def bhExtremalMassShift (c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ : ℝ) : ℝ :=
  -bhExtremalMass0 M_Pl r₀ * bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ

/-! ### Part II: Theorem 1 — Universal Goon–Penco / Cheung–Liu–Remmen Entropy–Extremality Equivalence -/

/-- Exact non-extremal pole-cancellation identity: for EVERY $r_+ > r_-$,
$T_0 \cdot \Delta S_{\text{Wald}}(r_+, r_-, \theta) = \text{bhTempTimesWaldShift}(r_+, r_-, \theta)$. -/
theorem bh_temp_mul_wald_shift (c₁ c₂ c₃ β ξ₁ M_Pl rp rm θ : ℝ)
    (hrp : 0 < rp) (hlt : rm < rp) :
    bhHawkingTemp0 rp rm * bhWaldEntropyShift c₁ c₂ c₃ β ξ₁ M_Pl rp rm θ =
      bhTempTimesWaldShift c₁ c₂ c₃ β ξ₁ M_Pl rp rm θ := by
  unfold bhWaldEntropyShift bhHawkingTemp0
  have hT : (rp - rm) / (4 * Real.pi * rp ^ 2) ≠ 0 := by
    have hnum : 0 < rp - rm := sub_pos.mpr hlt
    have hden : 0 < 4 * Real.pi * rp ^ 2 := by positivity [Real.pi_pos]
    exact ne_of_gt (div_pos hnum hden)
  exact mul_div_cancel₀ _ hT

/-- **Universal Goon–Penco Thermodynamic Identity (`wgc_goon_penco_identity`)**:
For ANY 4D Einstein–Maxwell + $F^4$ + $W F^2$ + $R^4$ EFT, ANY $M_{\text{Pl}} > 0$, ANY $r_0 > 0$,
and ANY dyonic angle $\theta \in \mathbb{R}$:
$$\lim_{T_0 \to 0} \Big(T_0 \, \Delta S_{\text{Wald}}\Big|_{M,q,p}\Big)
  = M_{\text{ext}} \cdot \frac{\Delta(Q/M)_{\text{ext}}(\theta)}{(Q/M)_0}
  = -\Delta M_{\text{ext}}(q, p).$$ -/
theorem wgc_goon_penco_identity (c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ : ℝ)
    (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    bhExtremalEntropyResidue c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ =
      bhExtremalMass0 M_Pl r₀ * bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ ∧
    bhExtremalMassShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ =
      -bhExtremalEntropyResidue c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ := by
  have h1 : bhExtremalEntropyResidue c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ =
      bhExtremalMass0 M_Pl r₀ * bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ := by
    unfold bhExtremalEntropyResidue bhTempTimesWaldShift bhExtremalMass0
      bhExtremalityShift emWGCForm
    rw [r4EntropyPoly_diag]
    have hMp0 : M_Pl ≠ 0 := ne_of_gt hMp
    have hr0ne : r₀ ≠ 0 := ne_of_gt hr0
    field_simp [hMp0, hr0ne]
    ring
  refine ⟨h1, ?_⟩
  unfold bhExtremalMassShift
  linarith

/-- **Flagship Theorem 1 (`wgc_entropy_extremality_equiv`)**:
For ANY 4D Einstein–Maxwell higher-derivative EFT ($c_1, c_2, c_3, \beta_{\text{Weyl}}, \xi_1$),
ANY $M_{\text{Pl}} > 0$, ANY $r_0 > 0$, and ANY dyonic angle $\theta \in \mathbb{R}$,
positive extremality shift (WGC), positive extremal entropy-shift residue, and negative extremal
mass shift are **logically equivalent** (both weak and strict):
1. $\Delta(Q/M)_{\text{ext}}(\theta) \ge 0 \iff \mathcal{S}_{\text{ext}}(\theta) \ge 0$,
2. $\Delta(Q/M)_{\text{ext}}(\theta) > 0 \iff \mathcal{S}_{\text{ext}}(\theta) > 0$,
3. $\Delta(Q/M)_{\text{ext}}(\theta) \ge 0 \iff \Delta M_{\text{ext}}(\theta) \le 0$,
4. $\Delta(Q/M)_{\text{ext}}(\theta) > 0 \iff \Delta M_{\text{ext}}(\theta) < 0$. -/
theorem wgc_entropy_extremality_equiv (c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ : ℝ)
    (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    (0 ≤ bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ ↔
      0 ≤ bhExtremalEntropyResidue c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ) ∧
    (0 < bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ ↔
      0 < bhExtremalEntropyResidue c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ) ∧
    (0 ≤ bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ ↔
      bhExtremalMassShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ ≤ 0) ∧
    (0 < bhExtremalityShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ ↔
      bhExtremalMassShift c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ < 0) := by
  have hgp := wgc_goon_penco_identity c₁ c₂ c₃ β ξ₁ M_Pl r₀ θ hMp hr0
  have hMext : 0 < bhExtremalMass0 M_Pl r₀ := by
    unfold bhExtremalMass0; positivity [Real.pi_pos]
  rw [hgp.1, hgp.2, hgp.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun h => mul_nonneg (le_of_lt hMext) h,
           fun h => nonneg_of_mul_nonneg_right h hMext⟩
  · exact ⟨fun h => mul_pos hMext h,
           fun h => pos_of_mul_pos_right h (le_of_lt hMext)⟩
  · constructor
    · intro h; have := mul_nonneg (le_of_lt hMext) h; linarith
    · intro h; exact nonneg_of_mul_nonneg_right (by linarith) hMext
  · constructor
    · intro h; have := mul_pos hMext h; linarith
    · intro h; exact pos_of_mul_pos_right (by linarith) (le_of_lt hMext)

/-! ### Part III: Theorem 2 — Unconditional Pure-$F^4$ Dyonic WGC from 4D S-Matrix Causality -/

/-- Exact $2 \times 2$ quadratic-form positivity lemma for the dyonic $F^4$ form
$c_1 x^2 + c_2 y^2 + c_3 x y$ under the 4D photon causality cone $c_1 \ge 0, c_2 \ge 0, c_3^2 \le 4 c_1 c_2$. -/
lemma f4_quad_form_nonneg {c₁ c₂ c₃ : ℝ}
    (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hcs : c₃ ^ 2 ≤ 4 * c₁ * c₂) (x y : ℝ) :
    0 ≤ c₁ * x ^ 2 + c₂ * y ^ 2 + c₃ * x * y := by
  by_cases h1 : c₁ = 0
  · subst h1
    have h3 : c₃ = 0 := by nlinarith [sq_nonneg c₃]
    subst h3
    nlinarith [sq_nonneg y]
  · have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1 (Ne.symm h1)
    have hid : 4 * c₁ * (c₁ * x ^ 2 + c₂ * y ^ 2 + c₃ * x * y) =
        (2 * c₁ * x + c₃ * y) ^ 2 + (4 * c₁ * c₂ - c₃ ^ 2) * y ^ 2 := by ring
    have hrhs : 0 ≤ (2 * c₁ * x + c₃ * y) ^ 2 + (4 * c₁ * c₂ - c₃ ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith

/-- Strict $2 \times 2$ quadratic-form positivity on the unit circle $x^2 + y^2 = 1$
whenever $c_1 > 0, c_2 > 0, c_3^2 < 4 c_1 c_2$. -/
lemma f4_quad_form_pos_on_circle {c₁ c₂ c₃ : ℝ}
    (hc1 : 0 < c₁) (hcs : c₃ ^ 2 < 4 * c₁ * c₂) {x y : ℝ} (hcirc : x ^ 2 + y ^ 2 = 1) :
    0 < c₁ * x ^ 2 + c₂ * y ^ 2 + c₃ * x * y := by
  have hid : 4 * c₁ * (c₁ * x ^ 2 + c₂ * y ^ 2 + c₃ * x * y) =
      (2 * c₁ * x + c₃ * y) ^ 2 + (4 * c₁ * c₂ - c₃ ^ 2) * y ^ 2 := by ring
  have hdisc : 0 < 4 * c₁ * c₂ - c₃ ^ 2 := by linarith
  by_cases hy : y = 0
  · have hx2 : x ^ 2 = 1 := by rw [hy] at hcirc; linarith
    have hval : c₁ * x ^ 2 + c₂ * y ^ 2 + c₃ * x * y = c₁ := by rw [hy, hx2]; ring
    rw [hval]; exact hc1
  · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hprod : 0 < (4 * c₁ * c₂ - c₃ ^ 2) * y ^ 2 := mul_pos hdisc hy2
    have hsum : 0 < (2 * c₁ * x + c₃ * y) ^ 2 + (4 * c₁ * c₂ - c₃ ^ 2) * y ^ 2 := by
      nlinarith [sq_nonneg (2 * c₁ * x + c₃ * y)]
    nlinarith

/-- **Flagship Theorem 2 (`wgc_pure_f4_dyonic_unconditional`)**:
For **ANY** unitary, causal 4D light-by-light UV completion `S : Photon4DSpectrum M`
(imported from `GravBootstrap.RealWorld4D`, allowing arbitrary parity and CP violation $c_3 \ne 0$!),
ANY positive normalization $\kappa > 0$, ANY $M_{\text{Pl}} > 0$, and ANY extremal horizon radius
$r_0 > 0$:
1. **Unconditional Dyonic WGC:** For **EVERY** dyonic angle $\theta \in \mathbb{R}$ (electric,
   magnetic, or arbitrary dyonic black hole),
   $$\frac{\Delta(Q/M)_{\text{ext}}(\theta)}{(Q/M)_0} \ge 0.$$
2. **Unconditional Non-Extremal Wald Entropy Positivity:** For **EVERY** non-extremal charged
   black hole ($0 \le r_- < r_+$) and **EVERY** dyonic angle $\theta \in \mathbb{R}$,
   $$\Delta S_{\text{Wald}}(r_+, r_-, \theta) \ge 0.$$
3. **Strict All-Angle Positivity:** Whenever $c_1^{F^4} > 0$, $c_2^{F^4} > 0$, and
   $(c_3^{F^4})^2 < 4 c_1^{F^4} c_2^{F^4}$ (strictly interior to the causal cone),
   $\Delta(Q/M)_{\text{ext}}(\theta) > 0$ for **EVERY** $\theta \in \mathbb{R}$.
4. **Strict Non-Triviality:** Whenever $c_1^{F^4} > 0 \lor c_2^{F^4} > 0$, the dyonic
   electric + $45^\circ$-dyon average is **strictly positive** (and hence $\exists \theta$ with
   $\Delta(Q/M)_{\text{ext}}(\theta) > 0$!). -/
theorem wgc_pure_f4_dyonic_unconditional {M κ M_Pl r₀ : ℝ}
    (S : Photon4DSpectrum M) (hκ : 0 < κ) (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    let c₁ := κ * S.c1_F4
    let c₂ := κ * S.c2_F4
    let c₃ := κ * S.c3_F4
    (∀ θ : ℝ, 0 ≤ bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ θ) ∧
    (∀ θ rp rm : ℝ, 0 ≤ rm → rm < rp →
      0 ≤ bhWaldEntropyShift c₁ c₂ c₃ 0 0 M_Pl rp rm θ) ∧
    (0 < S.c1_F4 ∧ S.c3_F4 ^ 2 < 4 * S.c1_F4 * S.c2_F4 →
      ∀ θ : ℝ, 0 < bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ θ) ∧
    (0 < S.c1_F4 ∨ 0 < S.c2_F4 →
      0 < bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ 0 +
          bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ (Real.pi / 4) ∧
      ∃ θ : ℝ, 0 < bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ θ) := by
  intro c₁ c₂ c₃
  have hc1_nn : 0 ≤ c₁ := mul_nonneg (le_of_lt hκ) (f4_c1_nonneg S)
  have hc2_nn : 0 ≤ c₂ := mul_nonneg (le_of_lt hκ) (f4_c2_nonneg S)
  have hcs : c₃ ^ 2 ≤ 4 * c₁ * c₂ := by
    dsimp [c₁, c₂, c₃]
    have h := f4_cp_cauchy_schwarz S
    have hrew1 : (κ * S.c3_F4) ^ 2 = κ ^ 2 * S.c3_F4 ^ 2 := by ring
    have hrew2 : 4 * (κ * S.c1_F4) * (κ * S.c2_F4) = κ ^ 2 * (4 * S.c1_F4 * S.c2_F4) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg κ)
  have hpref_pos : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    unfold bhExtremalityShift emWGCForm
    have hq := f4_quad_form_nonneg hc1_nn hc2_nn hcs (Real.cos (2 * θ)) (Real.sin (2 * θ))
    have hsimp : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
        (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
          c₃ * Real.cos (2 * θ) * Real.sin (2 * θ) - 0 / M_Pl ^ 2 * Real.cos (2 * θ)) +
        64 / 715 * (0 / r₀ ^ 6) =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
        (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
          c₃ * Real.cos (2 * θ) * Real.sin (2 * θ)) := by ring
    rw [hsimp]
    exact mul_nonneg (le_of_lt hpref_pos) hq
  · intro θ rp rm hrm hlt
    have hrp : 0 < rp := lt_of_le_of_lt hrm hlt
    unfold bhWaldEntropyShift bhTempTimesWaldShift bhHawkingTemp0
    have hq := f4_quad_form_nonneg hc1_nn hc2_nn hcs (Real.cos (2 * θ)) (Real.sin (2 * θ))
    have hTpos : 0 < (rp - rm) / (4 * Real.pi * rp ^ 2) :=
      div_pos (sub_pos.mpr hlt) (by positivity [Real.pi_pos])
    have hnum_nn : 0 ≤ (4 * Real.pi * M_Pl ^ 2 / rp ^ 2) *
        ((4 * M_Pl ^ 2 * rm ^ 2 / (5 * rp)) *
            (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
              c₃ * Real.cos (2 * θ) * Real.sin (2 * θ)) +
          2 * rm * (3 * rm - 5 * rp) / (5 * rp) * 0 * Real.cos (2 * θ) +
          8 / 715 * (0 / rp ^ 7) * r4EntropyPoly rp rm) := by
      have hterm : 0 ≤ (4 * M_Pl ^ 2 * rm ^ 2 / (5 * rp)) *
          (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
            c₃ * Real.cos (2 * θ) * Real.sin (2 * θ)) :=
        mul_nonneg (by positivity) hq
      have hpre : 0 ≤ 4 * Real.pi * M_Pl ^ 2 / rp ^ 2 := by positivity [Real.pi_pos]
      have hz : 2 * rm * (3 * rm - 5 * rp) / (5 * rp) * 0 * Real.cos (2 * θ) +
          8 / 715 * (0 / rp ^ 7) * r4EntropyPoly rp rm = 0 := by ring
      nlinarith
    exact div_nonneg hnum_nn (le_of_lt hTpos)
  · rintro ⟨hs1, hscs⟩ θ
    have hc1_pos : 0 < c₁ := mul_pos hκ hs1
    have hcs_lt : c₃ ^ 2 < 4 * c₁ * c₂ := by
      dsimp [c₁, c₂, c₃]
      have hrew1 : (κ * S.c3_F4) ^ 2 = κ ^ 2 * S.c3_F4 ^ 2 := by ring
      have hrew2 : 4 * (κ * S.c1_F4) * (κ * S.c2_F4) = κ ^ 2 * (4 * S.c1_F4 * S.c2_F4) := by ring
      rw [hrew1, hrew2]
      exact mul_lt_mul_of_pos_left hscs (sq_pos_of_pos hκ)
    have hcirc : (Real.cos (2 * θ)) ^ 2 + (Real.sin (2 * θ)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * θ)
    have hq := f4_quad_form_pos_on_circle hc1_pos hcs_lt hcirc
    unfold bhExtremalityShift emWGCForm
    have hsimp : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
        (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
          c₃ * Real.cos (2 * θ) * Real.sin (2 * θ) - 0 / M_Pl ^ 2 * Real.cos (2 * θ)) +
        64 / 715 * (0 / r₀ ^ 6) =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
        (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
          c₃ * Real.cos (2 * θ) * Real.sin (2 * θ)) := by ring
    rw [hsimp]
    exact mul_pos hpref_pos hq
  · intro hor
    have h0 : bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ 0 =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * c₁ := by
      unfold bhExtremalityShift emWGCForm
      simp
    have h45 : bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ (Real.pi / 4) =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * c₂ := by
      unfold bhExtremalityShift emWGCForm
      have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    rcases hor with h1 | h2
    · have hc1_pos : 0 < c₁ := mul_pos hκ h1
      have hpos0 : 0 < bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ 0 := by
        rw [h0]; exact mul_pos hpref_pos hc1_pos
      have hnn45 : 0 ≤ bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ (Real.pi / 4) := by
        rw [h45]; exact mul_nonneg (le_of_lt hpref_pos) hc2_nn
      exact ⟨by linarith, ⟨0, hpos0⟩⟩
    · have hc2_pos : 0 < c₂ := mul_pos hκ h2
      have hnn0 : 0 ≤ bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ 0 := by
        rw [h0]; exact mul_nonneg (le_of_lt hpref_pos) hc1_nn
      have hpos45 : 0 < bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ (Real.pi / 4) := by
        rw [h45]; exact mul_pos hpref_pos hc2_pos
      exact ⟨by linarith, ⟨Real.pi / 4, hpos45⟩⟩

/-! ### Part IV: Theorem 3 — Full 4D Einstein–Maxwell ($F^4 + W F^2$) Exact Dyonic WGC Criterion
### & Explicit $R F^2$ Violation Witness -/

/-- Pure-algebraic exact characterization of when $(c_1 - c_2) u^2 - \gamma u + c_2 \ge 0$
for all $u \in [-1, 1]$ (with $c_1 \ge 0, c_2 \ge 0$). -/
theorem dyonic_quadratic_nonneg_iff {c₁ c₂ γ : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) :
    (∀ u : ℝ, -1 ≤ u → u ≤ 1 → 0 ≤ (c₁ - c₂) * u ^ 2 - γ * u + c₂) ↔
      ((c₁ ≤ 2 * c₂ ∧ |γ| ≤ c₁) ∨ (2 * c₂ < c₁ ∧ γ ^ 2 ≤ 4 * c₂ * (c₁ - c₂))) := by
  constructor
  · intro hall
    have hpos1 := hall 1 (by norm_num) (by norm_num)
    have hneg1 := hall (-1) (by norm_num) (by norm_num)
    have habs : |γ| ≤ c₁ := abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hsplit : c₁ ≤ 2 * c₂
    · exact Or.inl ⟨hsplit, habs⟩
    · push Not at hsplit
      right
      refine ⟨hsplit, ?_⟩
      have hd : 0 < c₁ - c₂ := by linarith
      have h2d : c₁ < 2 * (c₁ - c₂) := by linarith
      have hγ_le : |γ| ≤ 2 * (c₁ - c₂) := le_trans habs (le_of_lt h2d)
      set ustar : ℝ := γ / (2 * (c₁ - c₂))
      have hu_abs : |ustar| ≤ 1 := by
        dsimp [ustar]
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (c₁ - c₂)), div_le_one (by linarith)]
        exact hγ_le
      have hu_b := abs_le.mp hu_abs
      have hmin := hall ustar hu_b.1 hu_b.2
      have heval : (c₁ - c₂) * ustar ^ 2 - γ * ustar + c₂ =
          (4 * c₂ * (c₁ - c₂) - γ ^ 2) / (4 * (c₁ - c₂)) := by
        dsimp [ustar]
        have hden : 2 * (c₁ - c₂) ≠ 0 := ne_of_gt (by linarith)
        field_simp [hden]; ring
      rw [heval] at hmin
      have h4d : 0 < 4 * (c₁ - c₂) := by linarith
      have hnum : 0 ≤ 4 * c₂ * (c₁ - c₂) - γ ^ 2 := by
        by_contra hlt; push Not at hlt
        have := div_neg_of_neg_of_pos hlt h4d
        linarith
      linarith
  · intro hcond u hu1 hu2
    have hu2_le : u ^ 2 ≤ 1 := by nlinarith
    rcases hcond with ⟨hle, habs⟩ | ⟨hgt, hdisc⟩
    · have hγb := abs_le.mp habs
      by_cases h12 : c₁ ≤ c₂
      · -- Concave on [-1, 1]: bounded below by linear interpolation of endpoints!
        have h1 : 0 ≤ (c₂ - c₁) * (1 - u ^ 2) := mul_nonneg (by linarith) (by linarith)
        have h2 : γ * u ≤ c₁ := by
          have : |γ * u| ≤ c₁ := by
            rw [abs_mul]
            have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
            calc |γ| * |u| ≤ c₁ * 1 := mul_le_mul habs hu_abs (abs_nonneg u) hc1
              _ = c₁ := mul_one c₁
          exact (abs_le.mp this).2
        nlinarith
      · -- Convex with c₂ < c₁ ≤ 2 c₂:
        push Not at h12
        by_cases hsmall : |γ| ≤ 2 * (c₁ - c₂)
        · -- Unconstrained minimum is already ≥ 0 since γ^2 ≤ 4 (c₁ - c₂)^2 ≤ 4 c₂ (c₁ - c₂)!
          have hγ2 : γ ^ 2 ≤ 4 * (c₁ - c₂) ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg γ) hsmall 2
            rw [sq_abs] at h
            nlinarith
          have hdisc' : γ ^ 2 ≤ 4 * c₂ * (c₁ - c₂) := by nlinarith
          have hid : 4 * (c₁ - c₂) * ((c₁ - c₂) * u ^ 2 - γ * u + c₂) =
              (2 * (c₁ - c₂) * u - γ) ^ 2 + (4 * c₂ * (c₁ - c₂) - γ ^ 2) := by ring
          nlinarith [sq_nonneg (2 * (c₁ - c₂) * u - γ)]
        · -- |γ| > 2(c₁ - c₂), so the parabola is monotone on [-1, 1] and min is at u = ±1!
          push Not at hsmall
          have h1 : 0 ≤ (c₁ - c₂) * (1 - u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          have h2 : 0 ≤ (c₁ - c₂) * (1 + u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          rcases le_or_gt 0 γ with hγ0 | hγ0
          · rw [abs_of_nonneg hγ0] at hsmall
            have hlin : (c₁ - c₂) * u ^ 2 - γ * u + c₂ =
                (c₁ - γ) + (c₁ - c₂) * (1 - u) ^ 2 + (γ - 2 * (c₁ - c₂)) * (1 - u) := by ring
            rw [hlin]
            have h3 : 0 ≤ (γ - 2 * (c₁ - c₂)) * (1 - u) := mul_nonneg (by linarith) (by linarith)
            linarith
          · rw [abs_of_neg hγ0] at hsmall
            have hlin : (c₁ - c₂) * u ^ 2 - γ * u + c₂ =
                (c₁ + γ) + (c₁ - c₂) * (1 + u) ^ 2 + (-γ - 2 * (c₁ - c₂)) * (1 + u) := by ring
            rw [hlin]
            have h3 : 0 ≤ (-γ - 2 * (c₁ - c₂)) * (1 + u) := mul_nonneg (by linarith) (by linarith)
            linarith
    · -- 2 c₂ < c₁ and γ^2 ≤ 4 c₂ (c₁ - c₂): globally nonnegative for ALL u ∈ ℝ!
      have hd : 0 < c₁ - c₂ := by linarith
      have hid : 4 * (c₁ - c₂) * ((c₁ - c₂) * u ^ 2 - γ * u + c₂) =
          (2 * (c₁ - c₂) * u - γ) ^ 2 + (4 * c₂ * (c₁ - c₂) - γ ^ 2) := by ring
      nlinarith [sq_nonneg (2 * (c₁ - c₂) * u - γ)]

/-- **Flagship Theorem 3A (`wgc_einstein_maxwell_dyonic_iff` — Exact Sharp Criterion)**:
For ANY CP-conserving 4D Einstein–Maxwell EFT ($c_1 = 4 a_1 \ge 0$, $c_2 = 4 a_2 \ge 0$, $c_3 = 0$,
arbitrary Weyl–photon coupling $\beta_{\text{Weyl}} \in \mathbb{R}$, $M_{\text{Pl}} > 0$, $r_0 > 0$),
**ALL** dyonic extremal black holes satisfy the Weak Gravity Conjecture if and only if:
$$\big(c_1 \le 2 c_2 \;\land\; |\beta_{\text{Weyl}} / M_{\text{Pl}}^2| \le c_1\big)
  \;\;\lor\;\;
  \big(2 c_2 < c_1 \;\land\; (\beta_{\text{Weyl}} / M_{\text{Pl}}^2)^2 \le 4 c_2 (c_1 - c_2)\big).$$
In particular, when $c_1 > 2 c_2$ (as in Scalar QED!), dyonic black holes impose a **strictly stronger**
bound on $|\beta_{\text{Weyl}}|$ than purely electric and purely magnetic black holes! -/
theorem wgc_einstein_maxwell_dyonic_iff {c₁ c₂ β M_Pl r₀ : ℝ}
    (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    (∀ θ : ℝ, 0 ≤ bhExtremalityShift c₁ c₂ 0 β 0 M_Pl r₀ θ) ↔
      ((c₁ ≤ 2 * c₂ ∧ |β / M_Pl ^ 2| ≤ c₁) ∨
       (2 * c₂ < c₁ ∧ (β / M_Pl ^ 2) ^ 2 ≤ 4 * c₂ * (c₁ - c₂))) := by
  have hpref_pos : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  have hrew : ∀ θ : ℝ,
      bhExtremalityShift c₁ c₂ 0 β 0 M_Pl r₀ θ =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
          ((c₁ - c₂) * (Real.cos (2 * θ)) ^ 2 - (β / M_Pl ^ 2) * Real.cos (2 * θ) + c₂) := by
    intro θ
    unfold bhExtremalityShift emWGCForm
    have hsc : (Real.sin (2 * θ)) ^ 2 = 1 - (Real.cos (2 * θ)) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (2 * θ)]
    rw [hsc]; ring
  rw [← dyonic_quadratic_nonneg_iff hc1 hc2]
  constructor
  · intro hall u hu1 hu2
    set θ : ℝ := Real.arccos u / 2
    have hcos : Real.cos (2 * θ) = u := by
      have h2θ : 2 * θ = Real.arccos u := by dsimp [θ]; ring
      rw [h2θ, Real.cos_arccos hu1 hu2]
    have h := hall θ
    rw [hrew θ, hcos] at h
    exact nonneg_of_mul_nonneg_right h hpref_pos
  · intro hall θ
    rw [hrew θ]
    exact mul_nonneg (le_of_lt hpref_pos)
      (hall (Real.cos (2 * θ)) (Real.neg_one_le_cos (2 * θ)) (Real.cos_le_one (2 * θ)))

/-- **Flagship Theorem 3B (`wgc_einstein_maxwell_dyonic_criterion` — General CP-Violating Dominance)**:
For ANY unitary causal 4D photon UV completion `S : Photon4DSpectrum M` (allowing arbitrary CP
violation $c_3 \ne 0$) and ANY Weyl–photon coupling $\beta_{\text{Weyl}}$ obeying the gravitational
dominance condition
$$|\beta_{\text{Weyl}} / M_{\text{Pl}}^2| \le c_1,\quad
  |\beta_{\text{Weyl}} / M_{\text{Pl}}^2| \le c_2,\quad
  c_3^2 \le 4\big(c_1 - |\beta_{\text{Weyl}} / M_{\text{Pl}}^2|\big)
             \big(c_2 - |\beta_{\text{Weyl}} / M_{\text{Pl}}^2|\big),$$
**ALL** dyonic extremal black holes satisfy $\Delta(Q/M)_{\text{ext}}(\theta) \ge 0$ for EVERY
$\theta \in \mathbb{R}$! -/
theorem wgc_einstein_maxwell_dyonic_criterion {M κ β M_Pl r₀ : ℝ}
    (S : Photon4DSpectrum M) (_hκ : 0 < κ) (hMp : 0 < M_Pl) (hr0 : 0 < r₀)
    (hdom1 : |β / M_Pl ^ 2| ≤ κ * S.c1_F4)
    (hdom2 : |β / M_Pl ^ 2| ≤ κ * S.c2_F4)
    (hdom3 : (κ * S.c3_F4) ^ 2 ≤
      4 * (κ * S.c1_F4 - |β / M_Pl ^ 2|) * (κ * S.c2_F4 - |β / M_Pl ^ 2|)) :
    ∀ θ : ℝ, 0 ≤ bhExtremalityShift (κ * S.c1_F4) (κ * S.c2_F4) (κ * S.c3_F4) β 0 M_Pl r₀ θ := by
  intro θ
  set c₁ := κ * S.c1_F4
  set c₂ := κ * S.c2_F4
  set c₃ := κ * S.c3_F4
  set g := |β / M_Pl ^ 2|
  have hpref_pos : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  have hq := f4_quad_form_nonneg (sub_nonneg.mpr hdom1) (sub_nonneg.mpr hdom2) hdom3
      (Real.cos (2 * θ)) (Real.sin (2 * θ))
  have hcos_abs : |Real.cos (2 * θ)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have htid : (β / M_Pl ^ 2) * Real.cos (2 * θ) ≤ g := by
    have habs : |(β / M_Pl ^ 2) * Real.cos (2 * θ)| ≤ g := by
      rw [abs_mul]
      calc g * |Real.cos (2 * θ)| ≤ g * 1 := mul_le_mul_of_nonneg_left hcos_abs (abs_nonneg _)
        _ = g := mul_one g
    exact (abs_le.mp habs).2
  have hsplit : emWGCForm c₁ c₂ c₃ β M_Pl θ =
      ((c₁ - g) * (Real.cos (2 * θ)) ^ 2 + (c₂ - g) * (Real.sin (2 * θ)) ^ 2 +
        c₃ * Real.cos (2 * θ) * Real.sin (2 * θ)) +
      (g * ((Real.cos (2 * θ)) ^ 2 + (Real.sin (2 * θ)) ^ 2) - (β / M_Pl ^ 2) * Real.cos (2 * θ)) := by
    unfold emWGCForm; ring
  have hem_nn : 0 ≤ emWGCForm c₁ c₂ c₃ β M_Pl θ := by
    rw [hsplit, Real.cos_sq_add_sin_sq (2 * θ), mul_one]
    linarith
  unfold bhExtremalityShift
  have hz : (64 / 715 : ℝ) * (0 / r₀ ^ 6) = 0 := by ring
  rw [hz, add_zero]
  exact mul_nonneg (le_of_lt hpref_pos) hem_nn

/-- **Flagship Theorem 3C (`wgc_rf2_violation_witness` — Honest $R F^2$ Subtlety)**:
Explicitly formalizes the famous $R F^2$ WGC violation regime:
1. Whenever $|\beta_{\text{Weyl}} / M_{\text{Pl}}^2| > c_1$, either the purely electric ($\theta = 0$)
   or purely magnetic ($\theta = \pi/2$) extremal black hole has $\Delta(Q/M)_{\text{ext}} < 0$.
2. Even more subtly, at $(c_1, c_2, \beta_{\text{Weyl}}/M_{\text{Pl}}^2) = (7, 1, 5)$ (Scalar-QED-like
   ratio $c_1 > 2 c_2$), the purely electric ($\theta = 0$), purely magnetic ($\theta = \pi/2$),
   AND $45^\circ$-dyonic ($\theta = \pi/4$) extremal black holes ALL satisfy strict WGC
   ($\Delta > 0$), **YET** the intermediate dyonic black hole at $\theta_* = \frac{1}{2}\arccos(5/12)$
   violates WGC ($\Delta(Q/M)_{\text{ext}}(\theta_*) < 0$)! -/
theorem wgc_rf2_violation_witness {M_Pl r₀ : ℝ} (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    (∀ c₁ c₂ β : ℝ, c₁ < |β / M_Pl ^ 2| →
      bhExtremalityShift c₁ c₂ 0 β 0 M_Pl r₀ 0 < 0 ∨
      bhExtremalityShift c₁ c₂ 0 β 0 M_Pl r₀ (Real.pi / 2) < 0) ∧
    (let β := 5 * M_Pl ^ 2
     0 < bhExtremalityShift 7 1 0 β 0 M_Pl r₀ 0 ∧
     0 < bhExtremalityShift 7 1 0 β 0 M_Pl r₀ (Real.pi / 2) ∧
     0 < bhExtremalityShift 7 1 0 β 0 M_Pl r₀ (Real.pi / 4) ∧
     bhExtremalityShift 7 1 0 β 0 M_Pl r₀ (Real.arccos (5 / 12) / 2) < 0) := by
  have hpref_pos : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  have hMp2_ne : M_Pl ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hMp)
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ β hgt
    have helec : bhExtremalityShift c₁ c₂ 0 β 0 M_Pl r₀ 0 =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * (c₁ - β / M_Pl ^ 2) := by
      unfold bhExtremalityShift emWGCForm; simp
    have hmag : bhExtremalityShift c₁ c₂ 0 β 0 M_Pl r₀ (Real.pi / 2) =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * (c₁ + β / M_Pl ^ 2) := by
      unfold bhExtremalityShift emWGCForm
      have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h2, Real.cos_pi, Real.sin_pi]; ring
    rcases lt_or_ge (β / M_Pl ^ 2) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hgt
      right; rw [hmag]
      exact mul_neg_of_pos_of_neg hpref_pos (by linarith)
    · rw [abs_of_nonneg hnn] at hgt
      left; rw [helec]
      exact mul_neg_of_pos_of_neg hpref_pos (by linarith)
  · dsimp only
    have hdiv : 5 * M_Pl ^ 2 / M_Pl ^ 2 = 5 := by field_simp [hMp2_ne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold bhExtremalityShift emWGCForm
      rw [mul_zero, Real.cos_zero, Real.sin_zero, hdiv]
      have hval : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * (7 * 1 ^ 2 + 1 * 0 ^ 2 + 0 * 1 * 0 - 5 * 1) +
          64 / 715 * (0 / r₀ ^ 6) = (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * 2 := by ring
      rw [hval]; positivity
    · unfold bhExtremalityShift emWGCForm
      have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h2, Real.cos_pi, Real.sin_pi, hdiv]
      have hval : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
          (7 * (-1) ^ 2 + 1 * 0 ^ 2 + 0 * -1 * 0 - 5 * -1) +
          64 / 715 * (0 / r₀ ^ 6) = (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * 12 := by ring
      rw [hval]; positivity
    · unfold bhExtremalityShift emWGCForm
      have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two, hdiv]
      have hval : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
          (7 * 0 ^ 2 + 1 * 1 ^ 2 + 0 * 0 * 1 - 5 * 0) +
          64 / 715 * (0 / r₀ ^ 6) = (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * 1 := by ring
      rw [hval]; positivity
    · unfold bhExtremalityShift emWGCForm
      set θs : ℝ := Real.arccos (5 / 12) / 2
      have h2 : 2 * θs = Real.arccos (5 / 12) := by dsimp [θs]; ring
      have hcos : Real.cos (2 * θs) = 5 / 12 := by
        rw [h2]; exact Real.cos_arccos (by norm_num) (by norm_num)
      have hsin2 : (Real.sin (2 * θs)) ^ 2 = 1 - (5 / 12 : ℝ) ^ 2 := by
        have := Real.cos_sq_add_sin_sq (2 * θs)
        rw [hcos] at this; linarith
      rw [hcos, hsin2, hdiv]
      have hval : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
          (7 * (5 / 12) ^ 2 + 1 * (1 - (5 / 12) ^ 2) + 0 * (5 / 12) * Real.sin (2 * θs) - 5 * (5 / 12)) +
          64 / 715 * (0 / r₀ ^ 6) = -(1 / 24 : ℝ) * (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) := by ring
      rw [hval]; linarith

/-! ### Part V: Theorem 4 — Real-World Universe 1-Loop QED, Scalar QED & SM $W^\pm$ WGC Proofs -/

/-- Exact 1-loop Scalar QED Euler–Heisenberg coefficients (in `c_i = 4 a_i` convention):
$c_1^{\text{sQED}} = \frac{7\alpha^2}{360 m^4}$, $c_2^{\text{sQED}} = \frac{\alpha^2}{360 m^4}$. -/
def c1_sQED (α m : ℝ) : ℝ := 7 * α ^ 2 / (360 * m ^ 4)
def c2_sQED (α m : ℝ) : ℝ := α ^ 2 / (360 * m ^ 4)

/-- Exact 1-loop Standard Model $W^\pm$ boson Euler–Heisenberg coefficients (in `c_i = 4 a_i` convention):
$c_1^W = \frac{29\alpha^2}{40 m_W^4}$, $c_2^W = \frac{27\alpha^2}{40 m_W^4}$. -/
def c1_Wboson (α m_W : ℝ) : ℝ := 29 * α ^ 2 / (40 * m_W ^ 4)
def c2_Wboson (α m_W : ℝ) : ℝ := 27 * α ^ 2 / (40 * m_W ^ 4)

/-- Full 1-loop Spinor QED + GR Weyl-basis effective couplings (including the exact on-shell
Drummond–Hathrell gravitational shift $\Delta c_i = -\frac{11\alpha}{360\pi m_e^2 M_{\text{Pl}}^2}$
and Weyl coupling $\beta_{\text{Weyl}} = +\frac{\alpha}{360\pi m_e^2}$). -/
def c1_QED_GR (α m_e M_Pl : ℝ) : ℝ :=
  c1_QED α m_e - 11 * α / (360 * Real.pi * m_e ^ 2 * M_Pl ^ 2)

def c2_QED_GR (α m_e M_Pl : ℝ) : ℝ :=
  c2_QED α m_e - 11 * α / (360 * Real.pi * m_e ^ 2 * M_Pl ^ 2)

def betaWeyl_QED (α m_e : ℝ) : ℝ :=
  α / (360 * Real.pi * m_e ^ 2)

/-- Full 1-loop Scalar QED + GR Weyl-basis effective couplings (including the exact on-shell
Drummond–Hathrell gravitational shift $\Delta c_i = -\frac{\alpha}{180\pi m^2 M_{\text{Pl}}^2}$
and Weyl coupling $\beta_{\text{Weyl}} = -\frac{\alpha}{720\pi m^2}$). -/
def c1_sQED_GR (α m M_Pl : ℝ) : ℝ :=
  c1_sQED α m - α / (180 * Real.pi * m ^ 2 * M_Pl ^ 2)

def c2_sQED_GR (α m M_Pl : ℝ) : ℝ :=
  c2_sQED α m - α / (180 * Real.pi * m ^ 2 * M_Pl ^ 2)

def betaWeyl_sQED (α m : ℝ) : ℝ :=
  -α / (720 * Real.pi * m ^ 2)

/-- Helper: exact pure-$F^4$ strict dyonic WGC & ratio lemma for any $c_1 > 0, c_2 > 0$. -/
lemma pure_f4_strict_and_ratios {c₁ c₂ M_Pl r₀ : ℝ}
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    (∀ θ : ℝ, 0 < bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ θ) ∧
    bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ (Real.pi / 2) =
      bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ 0 ∧
    bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ (Real.pi / 4) /
      bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ 0 = c₂ / c₁ := by
  have hpref_pos : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  have h0 : bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ 0 =
      (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * c₁ := by
    unfold bhExtremalityShift emWGCForm; simp
  have hpi2 : bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ (Real.pi / 2) =
      (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * c₁ := by
    unfold bhExtremalityShift emWGCForm
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.cos_pi, Real.sin_pi]; ring
  have hpi4 : bhExtremalityShift c₁ c₂ 0 0 0 M_Pl r₀ (Real.pi / 4) =
      (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) * c₂ := by
    unfold bhExtremalityShift emWGCForm
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  refine ⟨?_, by rw [h0, hpi2], ?_⟩
  · intro θ
    have hcs : (0 : ℝ) ^ 2 < 4 * c₁ * c₂ := by nlinarith
    have hq := f4_quad_form_pos_on_circle hc1 hcs (Real.cos_sq_add_sin_sq (2 * θ))
    unfold bhExtremalityShift emWGCForm
    have hsimp : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
        (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
          0 * Real.cos (2 * θ) * Real.sin (2 * θ) - 0 / M_Pl ^ 2 * Real.cos (2 * θ)) +
        64 / 715 * (0 / r₀ ^ 6) =
        (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) *
        (c₁ * Real.cos (2 * θ) ^ 2 + c₂ * Real.sin (2 * θ) ^ 2 +
          0 * Real.cos (2 * θ) * Real.sin (2 * θ)) := by ring
    rw [hsimp]; exact mul_pos hpref_pos hq
  · rw [h0, hpi4]
    have hne : (2 * M_Pl ^ 2 / (5 * r₀ ^ 2)) ≠ 0 := ne_of_gt hpref_pos
    exact mul_div_mul_left c₂ c₁ hne

/-- **Exact 1-Loop Spinor QED + GR Dyonic WGC Theorem (`wgc_spinor_qed_gr_strict`)**:
Including the FULL gravitational Drummond–Hathrell curvature-photon terms $(a, b, c)$, a charged
Dirac fermion of mass $m_e > 0$ and fine-structure constant $\alpha > 0$ (charge-to-mass ratio
$z_e^2 = 8\pi \alpha M_{\text{Pl}}^2 / m_e^2$) satisfies the **STRICT dyonic WGC**
$\Delta(Q/M)_{\text{ext}}(\theta) > 0$ for **EVERY** dyonic angle $\theta \in \mathbb{R}$
whenever $z_e^2 > 6$ (recall our universe's electron has $z_e \approx 2.04 \times 10^{21} \gg \sqrt{6}$!). -/
theorem wgc_spinor_qed_gr_strict {α m_e M_Pl r₀ : ℝ}
    (hα : 0 < α) (hm : 0 < m_e) (hMp : 0 < M_Pl) (hr0 : 0 < r₀)
    (hz : 6 < 8 * Real.pi * α * M_Pl ^ 2 / m_e ^ 2) :
    ∀ θ : ℝ, 0 < bhExtremalityShift (c1_QED_GR α m_e M_Pl) (c2_QED_GR α m_e M_Pl) 0
      (betaWeyl_QED α m_e) 0 M_Pl r₀ θ := by
  intro θ
  set z2 : ℝ := 8 * Real.pi * α * M_Pl ^ 2 / m_e ^ 2
  set u : ℝ := Real.cos (2 * θ)
  have hu1 : -1 ≤ u := Real.neg_one_le_cos (2 * θ)
  have hu2 : u ≤ 1 := Real.cos_le_one (2 * θ)
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hscale : 0 < α / (1440 * Real.pi * m_e ^ 2 * M_Pl ^ 2) := by positivity
  have hpref : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  have hform : emWGCForm (c1_QED_GR α m_e M_Pl) (c2_QED_GR α m_e M_Pl) 0
      (betaWeyl_QED α m_e) M_Pl θ =
      (α / (1440 * Real.pi * m_e ^ 2 * M_Pl ^ 2)) *
        ((8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u) := by
    unfold emWGCForm c1_QED_GR c2_QED_GR c1_QED c2_QED betaWeyl_QED
    have hsc : (Real.sin (2 * θ)) ^ 2 = 1 - u ^ 2 := by
      dsimp [u]; linarith [Real.cos_sq_add_sin_sq (2 * θ)]
    rw [hsc]
    dsimp only [z2, u]
    have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
    have hm0 : m_e ≠ 0 := ne_of_gt hm
    have hMp0 : M_Pl ≠ 0 := ne_of_gt hMp
    field_simp [hpi0, hm0, hMp0]
    ring
  have hpoly : 0 < (8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u := by
    have hrew : (8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u =
        8 * (z2 - 6) + 6 * z2 * (1 - u ^ 2) + 4 * (1 - u) := by ring
    rw [hrew]
    have h1 : 0 < 8 * (z2 - 6) := by linarith
    have h2 : 0 ≤ 6 * z2 * (1 - u ^ 2) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ 4 * (1 - u) := by linarith
    linarith
  unfold bhExtremalityShift
  rw [hform]
  have hz0 : (64 / 715 : ℝ) * (0 / r₀ ^ 6) = 0 := by ring
  rw [hz0, add_zero]
  exact mul_pos hpref (mul_pos hscale hpoly)

/-- **Exact 1-Loop Scalar QED + GR Dyonic WGC Theorem (`wgc_scalar_qed_gr_strict`)**:
Including the FULL gravitational Drummond–Hathrell terms $(a, b, c)$, a charged complex scalar of
mass $m > 0$ and fine-structure constant $\alpha > 0$ ($z^2 = 8\pi\alpha M_{\text{Pl}}^2 / m^2$)
satisfies the **STRICT dyonic WGC** $\Delta(Q/M)_{\text{ext}}(\theta) > 0$ for **EVERY** dyonic angle
$\theta \in \mathbb{R}$ whenever $3 z^4 > 48 z^2 + 2$ (in particular whenever $z^2 \ge 321/20 = 16.05$,
e.g. $z^2 \ge 17$). -/
theorem wgc_scalar_qed_gr_strict {α m M_Pl r₀ : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hMp : 0 < M_Pl) (hr0 : 0 < r₀)
    (hz : 48 * (8 * Real.pi * α * M_Pl ^ 2 / m ^ 2) + 2 <
      3 * (8 * Real.pi * α * M_Pl ^ 2 / m ^ 2) ^ 2) :
    ∀ θ : ℝ, 0 < bhExtremalityShift (c1_sQED_GR α m M_Pl) (c2_sQED_GR α m M_Pl) 0
      (betaWeyl_sQED α m) 0 M_Pl r₀ θ := by
  intro θ
  set z2 : ℝ := 8 * Real.pi * α * M_Pl ^ 2 / m ^ 2
  set u : ℝ := Real.cos (2 * θ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz2_pos : 0 < z2 := by dsimp [z2]; positivity
  have hscale : 0 < α / (1440 * Real.pi * m ^ 2 * M_Pl ^ 2) := by positivity
  have hpref : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  have hform : emWGCForm (c1_sQED_GR α m M_Pl) (c2_sQED_GR α m M_Pl) 0
      (betaWeyl_sQED α m) M_Pl θ =
      (α / (1440 * Real.pi * m ^ 2 * M_Pl ^ 2)) *
        ((7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u) := by
    unfold emWGCForm c1_sQED_GR c2_sQED_GR c1_sQED c2_sQED betaWeyl_sQED
    have hsc : (Real.sin (2 * θ)) ^ 2 = 1 - u ^ 2 := by
      dsimp [u]; linarith [Real.cos_sq_add_sin_sq (2 * θ)]
    rw [hsc]
    dsimp only [z2, u]
    have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
    have hm0 : m ≠ 0 := ne_of_gt hm
    have hMp0 : M_Pl ≠ 0 := ne_of_gt hMp
    field_simp [hpi0, hm0, hMp0]
    ring
  have hpoly : 0 < (7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u := by
    have hid : 6 * z2 * ((7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u) =
        2 * (3 * z2 * u + 1) ^ 2 + (3 * z2 ^ 2 - 48 * z2 - 2) := by ring
    have hrhs : 0 < 2 * (3 * z2 * u + 1) ^ 2 + (3 * z2 ^ 2 - 48 * z2 - 2) := by
      nlinarith [sq_nonneg (3 * z2 * u + 1)]
    nlinarith
  unfold bhExtremalityShift
  rw [hform]
  have hz0 : (64 / 715 : ℝ) * (0 / r₀ ^ 6) = 0 := by ring
  rw [hz0, add_zero]
  exact mul_pos hpref (mul_pos hscale hpoly)

/-- **Flagship Theorem 4 (`wgc_real_universe_qed_and_sm`)**:
Formally proves inside Lean 4 that our actual universe's three benchmark charged QFT sectors —
**1-loop Spinor QED (electron)**, **1-loop Scalar QED**, and **1-loop Standard Model $W^\pm$ boson** —
ALL satisfy the **STRICT dyonic Weak Gravity Conjecture** $\Delta(Q/M)_{\text{ext}}(\theta) > 0$
for EVERY dyonic angle $\theta \in \mathbb{R}$, with exact dyonic shift ratios
$\Delta(\pi/4) / \Delta(0) = 7/4$ (Spinor QED), $1/7$ (Scalar QED), and $27/29$ ($W^\pm$),
and exact electric–magnetic duality $\Delta(\pi/2) = \Delta(0)$! -/
theorem wgc_real_universe_qed_and_sm {α m_e m_s m_W M_Pl r₀ : ℝ}
    (hα : 0 < α) (hme : 0 < m_e) (hms : 0 < m_s) (hmW : 0 < m_W)
    (hMp : 0 < M_Pl) (hr0 : 0 < r₀)
    (hze : 6 < 8 * Real.pi * α * M_Pl ^ 2 / m_e ^ 2)
    (hzs : 48 * (8 * Real.pi * α * M_Pl ^ 2 / m_s ^ 2) + 2 <
      3 * (8 * Real.pi * α * M_Pl ^ 2 / m_s ^ 2) ^ 2) :
    -- 1. Spinor QED (electron): pure-F^4 strict dyonic WGC, exact ratio 7/4, AND full QED+GR strict WGC
    ((∀ θ : ℝ, 0 < bhExtremalityShift (c1_QED α m_e) (c2_QED α m_e) c3_QED 0 0 M_Pl r₀ θ) ∧
     bhExtremalityShift (c1_QED α m_e) (c2_QED α m_e) c3_QED 0 0 M_Pl r₀ (Real.pi / 2) =
       bhExtremalityShift (c1_QED α m_e) (c2_QED α m_e) c3_QED 0 0 M_Pl r₀ 0 ∧
     bhExtremalityShift (c1_QED α m_e) (c2_QED α m_e) c3_QED 0 0 M_Pl r₀ (Real.pi / 4) /
       bhExtremalityShift (c1_QED α m_e) (c2_QED α m_e) c3_QED 0 0 M_Pl r₀ 0 = 7 / 4 ∧
     (∀ θ : ℝ, 0 < bhExtremalityShift (c1_QED_GR α m_e M_Pl) (c2_QED_GR α m_e M_Pl) 0
       (betaWeyl_QED α m_e) 0 M_Pl r₀ θ)) ∧
    -- 2. Scalar QED: pure-F^4 strict dyonic WGC, exact ratio 1/7, AND full Scalar QED+GR strict WGC
    ((∀ θ : ℝ, 0 < bhExtremalityShift (c1_sQED α m_s) (c2_sQED α m_s) 0 0 0 M_Pl r₀ θ) ∧
     bhExtremalityShift (c1_sQED α m_s) (c2_sQED α m_s) 0 0 0 M_Pl r₀ (Real.pi / 2) =
       bhExtremalityShift (c1_sQED α m_s) (c2_sQED α m_s) 0 0 0 M_Pl r₀ 0 ∧
     bhExtremalityShift (c1_sQED α m_s) (c2_sQED α m_s) 0 0 0 M_Pl r₀ (Real.pi / 4) /
       bhExtremalityShift (c1_sQED α m_s) (c2_sQED α m_s) 0 0 0 M_Pl r₀ 0 = 1 / 7 ∧
     (∀ θ : ℝ, 0 < bhExtremalityShift (c1_sQED_GR α m_s M_Pl) (c2_sQED_GR α m_s M_Pl) 0
       (betaWeyl_sQED α m_s) 0 M_Pl r₀ θ)) ∧
    -- 3. Standard Model W+/- boson: pure-F^4 strict dyonic WGC and exact ratio 27/29
    ((∀ θ : ℝ, 0 < bhExtremalityShift (c1_Wboson α m_W) (c2_Wboson α m_W) 0 0 0 M_Pl r₀ θ) ∧
     bhExtremalityShift (c1_Wboson α m_W) (c2_Wboson α m_W) 0 0 0 M_Pl r₀ (Real.pi / 2) =
       bhExtremalityShift (c1_Wboson α m_W) (c2_Wboson α m_W) 0 0 0 M_Pl r₀ 0 ∧
     bhExtremalityShift (c1_Wboson α m_W) (c2_Wboson α m_W) 0 0 0 M_Pl r₀ (Real.pi / 4) /
       bhExtremalityShift (c1_Wboson α m_W) (c2_Wboson α m_W) 0 0 0 M_Pl r₀ 0 = 27 / 29) := by
  have hα2 : α ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hα)
  have hqed := qed_satisfies_causal_cone hα hme
  have h1 := pure_f4_strict_and_ratios hqed.1 hqed.2.1 hMp hr0
  have h2 := pure_f4_strict_and_ratios
    (show 0 < c1_sQED α m_s by unfold c1_sQED; positivity)
    (show 0 < c2_sQED α m_s by unfold c2_sQED; positivity) hMp hr0
  have h3 := pure_f4_strict_and_ratios
    (show 0 < c1_Wboson α m_W by unfold c1_Wboson; positivity)
    (show 0 < c2_Wboson α m_W by unfold c2_Wboson; positivity) hMp hr0
  have hr_s : c2_sQED α m_s / c1_sQED α m_s = 1 / 7 := by
    unfold c1_sQED c2_sQED
    have hm4 : m_s ^ 4 ≠ 0 := ne_of_gt (pow_pos hms 4)
    field_simp [hα2, hm4]
  have hr_W : c2_Wboson α m_W / c1_Wboson α m_W = 27 / 29 := by
    unfold c1_Wboson c2_Wboson
    have hm4 : m_W ^ 4 ≠ 0 := ne_of_gt (pow_pos hmW 4)
    field_simp [hα2, hm4]
  refine ⟨⟨?_, ?_, ?_, wgc_spinor_qed_gr_strict hα hme hMp hr0 hze⟩,
          ⟨h2.1, h2.2.1, by rw [h2.2.2, hr_s], wgc_scalar_qed_gr_strict hα hms hMp hr0 hzs⟩,
          ⟨h3.1, h3.2.1, by rw [h3.2.2, hr_W]⟩⟩
  · simpa [c3_QED] using h1.1
  · simpa [c3_QED] using h1.2.1
  · simpa [c3_QED, hqed.2.2.2] using h1.2.2

/-! ### Part VI: Theorem 5 — Gravitational Pure-$R^4$ Contribution to Extremal & Non-Extremal Black Holes -/

/-- **Flagship Theorem 5A (`wgc_r4_gravity_contribution`)**:
For **ANY** unitary, causal 4D non-supersymmetric quantum gravity UV completion
`S : Gravity4DSpectrum M` (imported from `GravBootstrap.RealWorld4D`, with $\xi_1 = \kappa S.c1\_R4$,
$\kappa > 0$), ANY $M_{\text{Pl}} > 0$, and ANY extremal horizon radius $r_0 > 0$:
1. The pure-$R^4$ ($\xi_1 \mathcal{C}^2 + \xi_2 \tilde{\mathcal{C}}^2 + \xi_3 \mathcal{C}\tilde{\mathcal{C}}$)
   extremality shift is **dyonic-angle independent and unconditionally nonnegative**:
   $$\frac{\Delta(Q/M)_{\text{ext}}(\theta)}{(Q/M)_0}\Big|_{R^4} = \frac{64}{715}\,\frac{\xi_1}{r_0^6} \ge 0$$
   (and **strictly positive** whenever $S.c1\_R4 > 0$!).
2. The pure-$R^4$ non-extremal Wald entropy shift is **unconditionally nonnegative for EVERY
   charged dyonic black hole** with $0 \le r_- < r_+$ (from uncharged Schwarzschild $r_- = 0$
   all the way to extremal Reissner–Nordström $r_- \to r_+^-$!), and **strictly positive**
   whenever $S.c1\_R4 > 0$! -/
theorem wgc_r4_gravity_contribution {M κ M_Pl r₀ : ℝ}
    (S : Gravity4DSpectrum M) (hκ : 0 < κ) (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    let ξ₁ := κ * S.c1_R4
    (∀ θ : ℝ, bhExtremalityShift 0 0 0 0 ξ₁ M_Pl r₀ θ = (64 / 715 : ℝ) * (ξ₁ / r₀ ^ 6)) ∧
    (∀ θ : ℝ, 0 ≤ bhExtremalityShift 0 0 0 0 ξ₁ M_Pl r₀ θ) ∧
    (0 < S.c1_R4 → ∀ θ : ℝ, 0 < bhExtremalityShift 0 0 0 0 ξ₁ M_Pl r₀ θ) ∧
    (∀ θ rp rm : ℝ, 0 ≤ rm → rm < rp →
      0 ≤ bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl rp rm θ) ∧
    (0 < S.c1_R4 → ∀ θ rp rm : ℝ, 0 ≤ rm → rm < rp →
      0 < bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl rp rm θ) := by
  intro ξ₁
  have hξ_nn : 0 ≤ ξ₁ := mul_nonneg (le_of_lt hκ) (r4_c1_nonneg S)
  have hform : ∀ θ : ℝ, bhExtremalityShift 0 0 0 0 ξ₁ M_Pl r₀ θ =
      (64 / 715 : ℝ) * (ξ₁ / r₀ ^ 6) := by
    intro θ; unfold bhExtremalityShift emWGCForm; ring
  have hwald_form : ∀ θ rp rm : ℝ,
      bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl rp rm θ =
        ((4 * Real.pi * M_Pl ^ 2 / rp ^ 2) * ((8 / 715 : ℝ) * (ξ₁ / rp ^ 7) * r4EntropyPoly rp rm)) /
          bhHawkingTemp0 rp rm := by
    intro θ rp rm
    unfold bhWaldEntropyShift bhTempTimesWaldShift
    congr 1; ring
  refine ⟨hform, ?_, ?_, ?_, ?_⟩
  · intro θ; rw [hform θ]; positivity
  · intro hpos θ
    have hξ_pos : 0 < ξ₁ := mul_pos hκ hpos
    rw [hform θ]; positivity
  · intro θ rp rm hrm hlt
    have hrp : 0 < rp := lt_of_le_of_lt hrm hlt
    have hP : 0 < r4EntropyPoly rp rm := r4EntropyPoly_pos hrp (le_of_lt hlt)
    have hT : 0 < bhHawkingTemp0 rp rm := by
      unfold bhHawkingTemp0
      exact div_pos (sub_pos.mpr hlt) (by positivity [Real.pi_pos])
    rw [hwald_form]
    exact div_nonneg (by positivity [Real.pi_pos]) (le_of_lt hT)
  · intro hpos θ rp rm hrm hlt
    have hrp : 0 < rp := lt_of_le_of_lt hrm hlt
    have hξ_pos : 0 < ξ₁ := mul_pos hκ hpos
    have hP : 0 < r4EntropyPoly rp rm := r4EntropyPoly_pos hrp (le_of_lt hlt)
    have hT : 0 < bhHawkingTemp0 rp rm := by
      unfold bhHawkingTemp0
      exact div_pos (sub_pos.mpr hlt) (by positivity [Real.pi_pos])
    rw [hwald_form]
    exact div_pos (by positivity [Real.pi_pos]) hT

/-- **Flagship Theorem 5B (`wgc_combined_f4_r4_unconditional`)**:
For **ANY** unitary causal 4D photon UV completion `S_ph : Photon4DSpectrum M_ph` AND **ANY**
unitary causal 4D quantum gravity UV completion `S_gr : Gravity4DSpectrum M_gr`, the combined
pure-$F^4$ + pure-$R^4$ EFT satisfies **BOTH**:
- $\Delta(Q/M)_{\text{ext}}(\theta) \ge 0$ for EVERY dyonic angle $\theta \in \mathbb{R}$, AND
- $\Delta S_{\text{Wald}}(r_+, r_-, \theta) \ge 0$ for EVERY charged dyonic black hole ($0 \le r_- < r_+$)! -/
theorem wgc_combined_f4_r4_unconditional {M_ph M_gr κ_ph κ_gr M_Pl r₀ : ℝ}
    (S_ph : Photon4DSpectrum M_ph) (S_gr : Gravity4DSpectrum M_gr)
    (hκp : 0 < κ_ph) (hκg : 0 < κ_gr) (hMp : 0 < M_Pl) (hr0 : 0 < r₀) :
    let c₁ := κ_ph * S_ph.c1_F4
    let c₂ := κ_ph * S_ph.c2_F4
    let c₃ := κ_ph * S_ph.c3_F4
    let ξ₁ := κ_gr * S_gr.c1_R4
    (∀ θ : ℝ, 0 ≤ bhExtremalityShift c₁ c₂ c₃ 0 ξ₁ M_Pl r₀ θ) ∧
    (∀ θ rp rm : ℝ, 0 ≤ rm → rm < rp →
      0 ≤ bhWaldEntropyShift c₁ c₂ c₃ 0 ξ₁ M_Pl rp rm θ) := by
  intro c₁ c₂ c₃ ξ₁
  have hph := wgc_pure_f4_dyonic_unconditional S_ph hκp hMp hr0
  have hgr := wgc_r4_gravity_contribution S_gr hκg hMp hr0
  refine ⟨?_, ?_⟩
  · intro θ
    have hsplit : bhExtremalityShift c₁ c₂ c₃ 0 ξ₁ M_Pl r₀ θ =
        bhExtremalityShift c₁ c₂ c₃ 0 0 M_Pl r₀ θ +
        bhExtremalityShift 0 0 0 0 ξ₁ M_Pl r₀ θ := by
      unfold bhExtremalityShift emWGCForm; ring
    rw [hsplit]
    exact add_nonneg (hph.1 θ) (hgr.2.1 θ)
  · intro θ rp rm hrm hlt
    have hsplit : bhWaldEntropyShift c₁ c₂ c₃ 0 ξ₁ M_Pl rp rm θ =
        bhWaldEntropyShift c₁ c₂ c₃ 0 0 M_Pl rp rm θ +
        bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl rp rm θ := by
      unfold bhWaldEntropyShift bhTempTimesWaldShift
      rw [← add_div]; congr 1; ring
    rw [hsplit]
    exact add_nonneg (hph.2.1 θ rp rm hrm hlt) (hgr.2.2.2.1 θ rp rm hrm hlt)

/-- **Schwarzschild Limit Consistency (`r4_schwarzschild_wald_entropy_shift`)**:
At $r_- = 0$ and $r_+ = 2 R$ ($R = G M_{\text{BH}}$), our general non-extremal Wald entropy formula
reduces to $\Delta S_{\text{Wald}} / S_0 = +\frac{1}{4}\frac{\xi_1}{R^6} \ge 0$, reconciling the
shrinking horizon area (`2 * bhHorizonShift R ξ₁ = -(5/4) ξ₁ / R^6 ≤ 0`) with the larger positive
explicit Wald higher-curvature entropy term (`+(3/2) ξ₁ / R^6`) in exact agreement with the First Law! -/
theorem r4_schwarzschild_wald_entropy_shift {M R κ M_Pl : ℝ}
    (S : Gravity4DSpectrum M) (hR : 0 < R) (hκ : 0 < κ) (hMp : 0 < M_Pl) (θ : ℝ) :
    let ξ₁ := κ * S.c1_R4
    bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl (2 * R) 0 θ / bhBekensteinEntropy0 M_Pl (2 * R) =
      (1 / 4 : ℝ) * (ξ₁ / R ^ 6) ∧
    0 ≤ bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl (2 * R) 0 θ / bhBekensteinEntropy0 M_Pl (2 * R) ∧
    (1 / 4 : ℝ) * (ξ₁ / R ^ 6) = 2 * bhHorizonShift R ξ₁ + (3 / 2 : ℝ) * (ξ₁ / R ^ 6) := by
  intro ξ₁
  have hξ : 0 ≤ ξ₁ := mul_nonneg (le_of_lt hκ) (r4_c1_nonneg S)
  have heq : bhWaldEntropyShift 0 0 0 0 ξ₁ M_Pl (2 * R) 0 θ / bhBekensteinEntropy0 M_Pl (2 * R) =
      (1 / 4 : ℝ) * (ξ₁ / R ^ 6) := by
    unfold bhWaldEntropyShift bhTempTimesWaldShift bhHawkingTemp0 bhBekensteinEntropy0
    rw [r4EntropyPoly_schwarzschild]
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hMp0 : M_Pl ≠ 0 := ne_of_gt hMp
    have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hR0, hMp0, hpi0]
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; positivity
  · unfold bhHorizonShift; ring

/-! ### Part VII: Theorem 6 — Multi-Species 1-Loop QED + GR Dyonic WGC Bound (`QEDGRSpecies`) -/

/-- Exact 1-loop QED + GR per-species coefficients in `QEDGRSpecies` threshold units $M_i = 2 m_i$
(matching `RealWorld4D.lean` `g2Coeff`, `f2Coeff`, `dhCoeff` identically):
- `c1Coeff = (g2Coeff + f2Coeff) / 4`: `32 / 45` (Dirac), `14 / 45` (complex scalar),
- `c2Coeff = (g2Coeff - f2Coeff) / 4`: `56 / 45` (Dirac), `2 / 45` (complex scalar),
- `gravShiftCoeff`: on-shell gravitational shift to $c_1, c_2$ in units $\alpha_i / (\pi M_i^2 M_{\text{Pl}}^2)$:
  `-11 / 90` (Dirac), `-1 / 45` (complex scalar),
- `betaWeylCoeff = -2 * dhCoeff`: Weyl-basis coefficient in units $\alpha_i / (\pi M_i^2)$:
  `+1 / 90` (Dirac), `-1 / 180` (complex scalar). -/
def QEDGRSpecies.c1Coeff (sp : QEDGRSpecies) : ℝ :=
  (sp.g2Coeff + sp.f2Coeff) / 4

def QEDGRSpecies.c2Coeff (sp : QEDGRSpecies) : ℝ :=
  (sp.g2Coeff - sp.f2Coeff) / 4

def QEDGRSpecies.gravShiftCoeff (sp : QEDGRSpecies) : ℝ :=
  if sp.isDirac then -(11 / 90 : ℝ) else -(1 / 45 : ℝ)

def QEDGRSpecies.betaWeylCoeff (sp : QEDGRSpecies) : ℝ :=
  -2 * sp.dhCoeff

/-- Charge-to-mass ratio squared $z_i^2 = 8 q_i^2 M_{\text{Pl}}^2 / M_i^2 = 2 q_i^2 M_{\text{Pl}}^2 / m_i^2$
of a charged species `sp : QEDGRSpecies` (in natural units where $\alpha_i = q_i^2 / (4\pi)$, so
$\alpha_i M_{\text{Pl}}^2 / M_i^2 = z_i^2 / (32\pi)$). -/
def QEDGRSpecies.zSq (sp : QEDGRSpecies) (M_Pl : ℝ) : ℝ :=
  8 * sp.q ^ 2 * M_Pl ^ 2 / sp.M ^ 2

/-- Single-species contribution of `sp : QEDGRSpecies` to the Weyl-basis effective couplings
$(c_1^{\text{eff}}, c_2^{\text{eff}}, \beta_{\text{Weyl}})$ with $\alpha_i = q_i^2 / (4\pi)$
and $M_i = 2 m_i$. -/
def QEDGRSpecies.c1Eff (sp : QEDGRSpecies) (M_Pl : ℝ) : ℝ :=
  let αi := sp.q ^ 2 / (4 * Real.pi)
  sp.c1Coeff * αi ^ 2 / sp.M ^ 4 +
    sp.gravShiftCoeff * αi / (Real.pi * sp.M ^ 2 * M_Pl ^ 2)

def QEDGRSpecies.c2Eff (sp : QEDGRSpecies) (M_Pl : ℝ) : ℝ :=
  let αi := sp.q ^ 2 / (4 * Real.pi)
  sp.c2Coeff * αi ^ 2 / sp.M ^ 4 +
    sp.gravShiftCoeff * αi / (Real.pi * sp.M ^ 2 * M_Pl ^ 2)

def QEDGRSpecies.betaWeyl (sp : QEDGRSpecies) : ℝ :=
  let αi := sp.q ^ 2 / (4 * Real.pi)
  sp.betaWeylCoeff * αi / (Real.pi * sp.M ^ 2)

/-- Exact single-species dyonic WGC positivity lemma for any `sp : QEDGRSpecies` with
$z_i^2 \ge z_{\min}^2$ where $z_{\min}^2 \ge 321 / 20$ (e.g. $z_{\min} = \sqrt{17}$). -/
lemma qedGRSpecies_emWGCForm_pos (sp : QEDGRSpecies) {M_Pl : ℝ} (hMp : 0 < M_Pl)
    (hz : (321 / 20 : ℝ) ≤ sp.zSq M_Pl) (θ : ℝ) :
    0 < emWGCForm (sp.c1Eff M_Pl) (sp.c2Eff M_Pl) 0 sp.betaWeyl M_Pl θ := by
  have hM : 0 < sp.M := sp.hM
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz2_pos : 0 < sp.zSq M_Pl := lt_of_lt_of_le (by norm_num) hz
  have hq2_pos : 0 < sp.q ^ 2 := by
    by_contra hle; push Not at hle
    have hq0 : sp.q ^ 2 = 0 := le_antisymm hle (sq_nonneg sp.q)
    unfold QEDGRSpecies.zSq at hz2_pos
    rw [hq0] at hz2_pos
    simp at hz2_pos
  set αi : ℝ := sp.q ^ 2 / (4 * Real.pi)
  have hαi_pos : 0 < αi := div_pos hq2_pos (by positivity)
  have hscale : 0 < αi / (360 * Real.pi * sp.M ^ 2 * M_Pl ^ 2) := by positivity
  set z2 : ℝ := sp.zSq M_Pl
  set u : ℝ := Real.cos (2 * θ)
  have hu1 : -1 ≤ u := Real.neg_one_le_cos (2 * θ)
  have hu2 : u ≤ 1 := Real.cos_le_one (2 * θ)
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hsc : (Real.sin (2 * θ)) ^ 2 = 1 - u ^ 2 := by
    dsimp [u]; linarith [Real.cos_sq_add_sin_sq (2 * θ)]
  have hαi_rel : αi = z2 * sp.M ^ 2 / (32 * Real.pi * M_Pl ^ 2) := by
    dsimp [αi, z2]; unfold QEDGRSpecies.zSq
    have hM0 : sp.M ≠ 0 := ne_of_gt hM
    have hMp0 : M_Pl ≠ 0 := ne_of_gt hMp
    have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
    field_simp [hM0, hMp0, hpi0]; ring
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
  have hM0 : sp.M ≠ 0 := ne_of_gt hM
  have hMp0 : M_Pl ≠ 0 := ne_of_gt hMp
  cases hdir : sp.isDirac
  · -- Complex scalar species
    have hc1 : sp.c1Coeff = 14 / 45 := by
      simp [QEDGRSpecies.c1Coeff, QEDGRSpecies.g2Coeff, QEDGRSpecies.f2Coeff, hdir]; norm_num
    have hc2 : sp.c2Coeff = 2 / 45 := by
      simp [QEDGRSpecies.c2Coeff, QEDGRSpecies.g2Coeff, QEDGRSpecies.f2Coeff, hdir]; norm_num
    have hgr : sp.gravShiftCoeff = -(1 / 45 : ℝ) := by
      simp [QEDGRSpecies.gravShiftCoeff, hdir]
    have hbw : sp.betaWeylCoeff = -(1 / 180 : ℝ) := by
      simp [QEDGRSpecies.betaWeylCoeff, QEDGRSpecies.dhCoeff, hdir]; norm_num
    have hform : emWGCForm (sp.c1Eff M_Pl) (sp.c2Eff M_Pl) 0 sp.betaWeyl M_Pl θ =
        (αi / (360 * Real.pi * sp.M ^ 2 * M_Pl ^ 2)) *
          ((7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u) := by
      unfold emWGCForm QEDGRSpecies.c1Eff QEDGRSpecies.c2Eff QEDGRSpecies.betaWeyl
      rw [hc1, hc2, hgr, hbw, hsc]
      change (14 / 45 * αi ^ 2 / sp.M ^ 4 + -(1 / 45) * αi / (Real.pi * sp.M ^ 2 * M_Pl ^ 2)) * u ^ 2 +
        (2 / 45 * αi ^ 2 / sp.M ^ 4 + -(1 / 45) * αi / (Real.pi * sp.M ^ 2 * M_Pl ^ 2)) * (1 - u ^ 2) +
        0 * u * Real.sin (2 * θ) -
        (-(1 / 180) * αi / (Real.pi * sp.M ^ 2) / M_Pl ^ 2) * u =
        αi / (360 * Real.pi * sp.M ^ 2 * M_Pl ^ 2) *
          ((7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u)
      have hαsq : αi ^ 2 = αi * (z2 * sp.M ^ 2 / (32 * Real.pi * M_Pl ^ 2)) := by
        rw [sq, ← hαi_rel]
      rw [hαsq]
      field_simp [hpi0, hM0, hMp0]
      ring
    have hdisc : 0 < 3 * z2 ^ 2 - 48 * z2 - 2 := by
      have hid : 3 * z2 ^ 2 - 48 * z2 - 2 =
          3 * (z2 - 321 / 20) ^ 2 + (483 / 10) * (z2 - 321 / 20) + 163 / 400 := by ring
      rw [hid]
      have hd : 0 ≤ z2 - 321 / 20 := sub_nonneg.mpr hz
      positivity
    have hpoly : 0 < (7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u := by
      have hid : 6 * z2 * ((7 / 2 * z2 - 8) * u ^ 2 + (1 / 2 * z2 - 8) * (1 - u ^ 2) + 2 * u) =
          2 * (3 * z2 * u + 1) ^ 2 + (3 * z2 ^ 2 - 48 * z2 - 2) := by ring
      nlinarith [sq_nonneg (3 * z2 * u + 1)]
    rw [hform]; exact mul_pos hscale hpoly
  · -- Dirac fermion species
    have hc1 : sp.c1Coeff = 32 / 45 := by
      simp [QEDGRSpecies.c1Coeff, QEDGRSpecies.g2Coeff, QEDGRSpecies.f2Coeff, hdir]; norm_num
    have hc2 : sp.c2Coeff = 56 / 45 := by
      simp [QEDGRSpecies.c2Coeff, QEDGRSpecies.g2Coeff, QEDGRSpecies.f2Coeff, hdir]; norm_num
    have hgr : sp.gravShiftCoeff = -(11 / 90 : ℝ) := by
      simp [QEDGRSpecies.gravShiftCoeff, hdir]
    have hbw : sp.betaWeylCoeff = 1 / 90 := by
      simp [QEDGRSpecies.betaWeylCoeff, QEDGRSpecies.dhCoeff, hdir]; norm_num
    have hform : emWGCForm (sp.c1Eff M_Pl) (sp.c2Eff M_Pl) 0 sp.betaWeyl M_Pl θ =
        (αi / (360 * Real.pi * sp.M ^ 2 * M_Pl ^ 2)) *
          ((8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u) := by
      unfold emWGCForm QEDGRSpecies.c1Eff QEDGRSpecies.c2Eff QEDGRSpecies.betaWeyl
      rw [hc1, hc2, hgr, hbw, hsc]
      change (32 / 45 * αi ^ 2 / sp.M ^ 4 + -(11 / 90) * αi / (Real.pi * sp.M ^ 2 * M_Pl ^ 2)) * u ^ 2 +
        (56 / 45 * αi ^ 2 / sp.M ^ 4 + -(11 / 90) * αi / (Real.pi * sp.M ^ 2 * M_Pl ^ 2)) * (1 - u ^ 2) +
        0 * u * Real.sin (2 * θ) -
        (1 / 90 * αi / (Real.pi * sp.M ^ 2) / M_Pl ^ 2) * u =
        αi / (360 * Real.pi * sp.M ^ 2 * M_Pl ^ 2) *
          ((8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u)
      have hαsq : αi ^ 2 = αi * (z2 * sp.M ^ 2 / (32 * Real.pi * M_Pl ^ 2)) := by
        rw [sq, ← hαi_rel]
      rw [hαsq]
      field_simp [hpi0, hM0, hMp0]
      ring
    have hpoly : 0 < (8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u := by
      have hrew : (8 * z2 - 44) * u ^ 2 + (14 * z2 - 44) * (1 - u ^ 2) - 4 * u =
          8 * (z2 - 6) + 6 * z2 * (1 - u ^ 2) + 4 * (1 - u) := by ring
      rw [hrew]
      have h1 : 0 < 8 * (z2 - 6) := by linarith
      have h2 : 0 ≤ 6 * z2 * (1 - u ^ 2) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ 4 * (1 - u) := by linarith
      linarith
    rw [hform]; exact mul_pos hscale hpoly

/-- **Flagship Theorem 6 (`wgc_multi_species_qed_gr_bound`)**:
For **ANY** non-empty finite collection `species : List QEDGRSpecies` of $N \ge 1$ minimally coupled
massive charged Dirac fermions and complex scalars (with arbitrary masses $m_i = M_i / 2 > 0$
and arbitrary charges $q_i$), if every species has charge-to-mass ratio
$z_i = 2\sqrt{2}|q_i| M_{\text{Pl}} / M_i \ge z_{\min}$ with $z_{\min}^2 \ge 321/20 = 16.05$
(for instance $z_{\min} = \sqrt{17} \approx 4.123$ or $z_{\min} = 5$), then the TOTAL multi-species
1-loop QED + GR effective field theory satisfies the **STRICT dyonic Weak Gravity Conjecture**
$$\frac{\Delta(Q/M)_{\text{ext}}^{\text{total}}(\theta)}{(Q/M)_0} > 0$$
for **EVERY** dyonic angle $\theta \in \mathbb{R}$! -/
theorem wgc_multi_species_qed_gr_bound (species : List QEDGRSpecies)
    {M_Pl r₀ z_min : ℝ} (hne : species ≠ []) (hMp : 0 < M_Pl) (hr0 : 0 < r₀)
    (hzmin : (321 / 20 : ℝ) ≤ z_min ^ 2)
    (hall : ∀ sp ∈ species, z_min ^ 2 ≤ sp.zSq M_Pl) :
    let c1Tot := (species.map (fun sp => sp.c1Eff M_Pl)).sum
    let c2Tot := (species.map (fun sp => sp.c2Eff M_Pl)).sum
    let betaTot := (species.map (fun sp => sp.betaWeyl)).sum
    ∀ θ : ℝ, 0 < bhExtremalityShift c1Tot c2Tot 0 betaTot 0 M_Pl r₀ θ := by
  intro c1Tot c2Tot betaTot θ
  have hpref : 0 < 2 * M_Pl ^ 2 / (5 * r₀ ^ 2) := by positivity
  -- Linearity of emWGCForm over the species list:
  have hlin : ∀ l : List QEDGRSpecies,
      emWGCForm (l.map (fun sp => sp.c1Eff M_Pl)).sum
        (l.map (fun sp => sp.c2Eff M_Pl)).sum 0
        (l.map (fun sp => sp.betaWeyl)).sum M_Pl θ =
      (l.map (fun sp => emWGCForm (sp.c1Eff M_Pl) (sp.c2Eff M_Pl) 0 sp.betaWeyl M_Pl θ)).sum := by
    intro l
    induction l with
    | nil => unfold emWGCForm; simp
    | cons sp tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      unfold emWGCForm; ring
  have hsum_pos :
      0 < (species.map (fun sp =>
        emWGCForm (sp.c1Eff M_Pl) (sp.c2Eff M_Pl) 0 sp.betaWeyl M_Pl θ)).sum := by
    induction species with
    | nil => contradiction
    | cons sp tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsp_pos : 0 < emWGCForm (sp.c1Eff M_Pl) (sp.c2Eff M_Pl) 0 sp.betaWeyl M_Pl θ :=
        qedGRSpecies_emWGCForm_pos sp hMp
          (le_trans hzmin (hall sp (List.mem_cons_self ..))) θ
      cases tl with
      | nil => simp [hsp_pos]
      | cons sp2 tl2 =>
        have htl_pos : 0 < ((sp2 :: tl2).map (fun s =>
            emWGCForm (s.c1Eff M_Pl) (s.c2Eff M_Pl) 0 s.betaWeyl M_Pl θ)).sum :=
          ih (List.cons_ne_nil sp2 tl2) (fun s hs => hall s (List.mem_cons_of_mem sp hs))
        linarith
  unfold bhExtremalityShift
  have hz0 : (64 / 715 : ℝ) * (0 / r₀ ^ 6) = 0 := by ring
  rw [hz0, add_zero]
  dsimp only [c1Tot, c2Tot, betaTot]
  rw [hlin species]
  exact mul_pos hpref hsum_pos

end GravBootstrap
