# Phase 8 — D = 4 gravitons without supersymmetry: an all-spin, all-mass functional for `g₄` and `|ĝ₃|²`

Check: `theory/verify/verify_uncond_4d_spinning.py` (33 checks, exit 0, about 50 s). Labels `A…`–`G…` refer to it.
Status tags: **[E]** elementary (polynomial identities, one-variable calculus, exact certificates), **[H]** rests on the scalar hat
lemma proved in Lean by `lean-4d-neon` (`ball4D_atom_nonneg`, `lean/GravBootstrap/Unconditional4D.lean`; re-checked here in exact
rationals), **[N]** numerical only. Conventions are those of `real_world_4d_eft.md` §1.

## 0. Verdict

**Yes: a single wavepacket is positive in both channels, for every spin and every mass.** With

`ψ(p) = p(1 − p)⁹`,  `ψ₀(p) = p(1 − p)¹⁰`,  `C = 23/18`,  `λ = 37/10296`  (units `8πG = M = 1`)

the functional of §3 is non-negative on every `(+−)` state (`J ≥ 4`, kernel `d^J_{4,4}`) and every `(++)` state (all `J ≥ 0`, kernel `P_J`),
for all `m ≥ M`. Under the same IR hypothesis as Phase 7 (`B(p) ≤ 8πG/max(p, m_IR)²`, `μ = m_IR/M`):

    (α₄ + α₄′)·M⁶ + (37/78)·¼(α₃² + α̃₃²)·M⁸  ≤  (506/3)·[ln(1/μ) + 𝓅(μ)]  ≤  (506/3)·ln(M/m_IR) + 23/15
                         ¼(α₃² + α̃₃²)·M⁸  ≤  (572/5)·[ln(1/μ) + 𝓅(μ)]  ≤  (572/5)·ln(M/m_IR) + 26/25

with `g₄ = 8πG(α₄ + α₄′) ≥ 0`, `2πG|ĝ₃|² = 2πG(α₃² + α̃₃²)`, and `𝓅` the explicit polynomial of §4 (`𝓅(1) = 1/110`).
Certified better constants: `9438/85 ≈ 111.0` and `6006/61 ≈ 98.5` (§4). Numerically, not certified: `85.3` and `77`.

What made it work, and what does not:

1. **The spin-4 carrier.** The scalar ball atom fails against `d^J_{4,4}` (`−17/4095` at `J = 5`), but succeeds once multiplied by
   `d⁴_{4,4} = cos⁸(θ/2) = (1 − zp²)⁴`. In the variables of the sum rule: `(1 − y)⁸·P^{(0,8)}_k(1 − 2y)` is a **positive** combination
   of nine Legendre polynomials. This is the "spin-weighted self-convolution": scalar positive-definite × the lowest spin-4 matrix element.
2. **The price** is a zero of order 9 of the wavepacket at `p = M`, hence the larger constants than in the scalar case (`820/51`).
3. **A second obstruction, specific to non-supersymmetric amplitudes** (§5): the standard forward-improved `g₄` rule is negative at large `J`
   in the `(+−)` channel for *every* choice of weights. It is cured by moving the `g₅` subtraction onto the first `u`-derivative rule,
   which adds `+2πG|ĝ₃|²·λ` to the low-energy side: harmless, and it is why `|ĝ₃|²` is bounded at the same time.
4. The flat-space obstruction of Phase 7 (Theorem N) is unchanged: both channels tend to `J₀(bp)`, so an IR hypothesis is still required.

Not done: 4D loops; the Weak-Gravity `Δ(Q/M)` cross-check; bounds on `g₅`, `g₆`, `ĝ₄`, `β_φ²`; optimisation of the weights.

## 1. Sum rules at fixed `u = −p²`

`M(1⁺2⁻3⁻4⁺) = ⟨23⟩⁴[14]⁴ f(s,u)`, `f(s,u) = f(u,s)`, and
`f = 8πG/(stu) − β_φ²/t + 2πG|ĝ₃|²·su/t + Σ_{a,b≥0} g_{ab} t^a (su)^b` (`g₀₀ = g₄`, `g₁₀ = g₅`, `g₂₀ = g₆`, `g₀₁ = −g₆′`).
Spin-2 convergence `M = o(s²)` at fixed `u < 0` means `f = o(s⁻²)`, so `∮ f·φ ds = 0` for `φ = s^a t^b`, `a + b ≤ 1`.
A heavy state of mass `m` (`z = 1/m²`, `y = zp²`) contributes, with weight `c·z⁴ ≥ 0`:

| channel | pole | residue polynomial |
| --- | --- | --- |
| `(+−)`, `J ≥ 4` | `s = m²` | `𝒫_k(y) := P^{(0,8)}_k(1 − 2y)`, `k = J − 4`; `d^J_{4,4} = (1 − y)⁴𝒫_k` |
| `(++)`, `J` even | `t = m²` | `P_J(1 − 2y)` |

`⟨·⟩_{+−}`, `⟨·⟩_{++}` are the two positive averages. The rules used (all checked on type II, heterotic and bosonic strings, A0–A4):

- **Pole rule**, `φ = −t`:  `8πG/p² = ⟨(1 − y)𝒫_k/z⟩_{+−} + ⟨P_J/z⟩_{++} =: B(p)`. The factor `t` removes the dilaton and `R³` poles, so the left side is pure Newton.
- **Rule (A)**, `φ = 1/s`:  `g₄ + 2πG|ĝ₃|²p² + Σ_{a≥1} g_{a0} p^{2a} = ⟨z𝒫_k⟩_{+−} + ⟨zP_J/(1 − y)⟩_{++}`.
- **Forward jets**, `φ = s^{−a−1}` at `u = 0`:  `(−1)^a g_{a0} = ⟨z^{a+1}⟩_{+−} + (−1)^a⟨z^{a+1}⟩_{++}`. At `a = 0`: `g₄ = ⟨z⟩_{+−} + ⟨z⟩_{++} ≥ 0`.
- **First `u`-derivative of (A)** at `u = 0`:  `−g₅ − 2πG|ĝ₃|² = ⟨z²·k(k+9)⟩_{+−} + ⟨z²·(J(J+1) − 1)⟩_{++}`, with `k(k+9) = J(J+1) − 20` (B3).

## 2. Positivity tools

**Lemma H (scalar atom) [H].** `h(q) = (1 − q)²(1 + q/2)`. For every `L ≥ 0` and `z ∈ (0,1]`: `∫₀¹ q·h(q)·P_L(1 − 2zq²) dq ≥ 0`.
It is the overlap of two balls in R³ restricted to the sphere of radius `m/2` (C2 checks the Gram identity; C1: exact rationals, `L ≤ 80`).

**Lemma M (hat mixtures) [E].** If `W ∈ C³[0,1]`, `W(1) = W′(1) = 0`, then (C3)

`W(p) = (W″(1)/3)·h(p) + ∫_p¹ h(p/t)·ν(t) dt`,  `ν(t) = (t/3)·(W″(t) − t·W‴(t))`.

So if `W″(1) ≥ 0` and `W″ − pW‴ ≥ 0`, then `∫₀¹ p·W(p)·P_L(1 − 2zp²) dp ≥ 0` for all `L`, `z` (rescale `p = tq`, `z′ = zt² ≤ 1`).
Call this set of `W` the *hat cone*. (Proof: both sides have the same second derivative and the same value and slope at `p = 1`.)

**Lemma C (carrier) [E].** For every `k ≥ 0`: `(1 − y)⁸·P^{(0,8)}_k(1 − 2y) = Σ_{L=k}^{k+8} e_{k,L}·P_L(1 − 2y)` with `e_{k,L} > 0`, `Σ_L e_{k,L} = 1` (B2).
Proof: eight applications of the contiguous relation (B1)

`((1+X)/2)·(2n + β + 1)·P^{(0,β)}_n = (n + β)·P^{(0,β−1)}_n + (n + 1)·P^{(0,β−1)}_{n+1}`,  `β = 8, 7, …, 1`,

each with positive coefficients. Group-theoretically `e_{k,L} = ⟨4,4; J,−4 | L,0⟩²` (B2b): the product `d⁴_{4,4}·d^J_{4,4}` decomposes into `P_L`.

**Corollary.** If `W` is in the hat cone then `∫₀¹ p·W(p)·(1 − zp²)⁸·P^{(0,8)}_k(1 − 2zp²) dp ≥ 0` for all `k ≥ 0`, `z ∈ (0,1]`.

## 3. The functional

Weights `ψ = p·v(p)`, `ψ₀ = p·u₀(p)`; `N₀ = ∫ψ₀`, `γ_a = ∫ψ₀p^{2a}`, `λ = γ₁ + δ`. Take

`T := ∫ψ₀·(A) dp + λ·[jet a=1] + (γ₁ − λ)·[u-derivative rule] − Σ_{a≥2} (−1)^a γ_a·[jet a]`.

Low-energy side: every `g_{a0}` with `a ≥ 1` cancels and `T = N₀·g₄ + λ·2πG|ĝ₃|²`. With `Λ := C·∫ψ·(pole kernel) dp − (T kernel)`:

    Λ⁺⁻(z,J) = ∫₀¹ 𝒫_k(y)·[Cψ(1 − y)/z − ψ₀z] dp + z²·[δ·(J(J+1) − 21) − γ₁] + z·∫₀¹ ψ₀·y²/(1 + y) dp
    Λ⁺⁺(z,J) = ∫₀¹ P_J(1 − 2y)·[Cψ/z − ψ₀z/(1 − y)] dp + z²·[γ₁ + δ·J(J+1)] + z·∫₀¹ ψ₀·y²/(1 − y) dp

(G1 confirms these against the level sums of two string amplitudes computed directly from residues.) Write the smeared parts as
`∫ p·W⁺⁻_z·(1 − y)⁸𝒫_k dp` and `∫ p·W⁺⁺_z·P_J dp`:

`W⁺⁻_z(p) = (C/z)·v/(1 − zp²)⁷ − z·u₀/(1 − zp²)⁸`,   `W⁺⁺_z(p) = (C/z)·v − z·u₀/(1 − zp²)`.

**Theorem S.** `v = (1 − p)⁹`, `u₀ = (1 − p)¹⁰`, `C = 23/18`, `δ = λ − γ₁` with `γ₁/9 ≤ δ` and `λ ≤ C·∫ψ(1 − p²) − N₀`.
Then `Λ⁺⁻(z,J) ≥ 0` for all `J ≥ 4` and `Λ⁺⁺(z,J) ≥ 0` for all `J ≥ 0`, for every `z ∈ (0,1]`.

*Proof.*
1. `W⁺⁺_z` and `W⁺⁻_z` lie in the hat cone for every `z ∈ (0,1]`. Boundary conditions: for `z < 1` both vanish to order 9 at `p = 1`; at `z = 1`
   they are `(1 − p)²×` smooth with `W″(1) > 0` (D5). The inequality `W″ − pW‴ ≥ 0` is a polynomial inequality on the unit square after
   clearing `(1 − p)⁶` and powers of `1 − zp²`; under `p = 1/(1+α)`, `z = 1/(1+β)` its numerator has only non-negative coefficients
   (D3: 47 coefficients, D4: 48). `C = 23/18` is sharp for `(++)`: the ratio is `23/18` at `p = 0`, `z = 1`, and `C = 5/4` fails (D4).
2. By Lemma M and the Corollary the smeared parts are `≥ 0` for all `k ≥ 0` and all `J ≥ 0` (E2: grid cross-check).
3. `(++)`: the other two terms are `≥ 0`. `(+−)`, `J ≥ 5`: `J(J+1) − 21 ≥ 9`, so `δ ≥ γ₁/9` suffices.
4. `(+−)`, `J = 4`: `𝒫₀ = 1`, and `Λ ≥ (C/z)·∫ψ(1 − p²) − z·N₀ − z²·λ ≥ C·∫ψ(1 − p²) − N₀ − λ ≥ 0` (E4). ∎

Constants (E1): `N₀ = 1/132`, `γ₁ = 1/4004`, `∫ψ(1 − p²) = 5/572`, largest `λ = 37/10296`, and then `δ ≥ γ₁/9` holds.
E3: the full `Λ` on a grid (`J ≤ 300`, 66 masses) is positive; its minimum `1.8·10⁻⁵` is at `J = 4`, `m = M`, as step 4 predicts.

**Theorem S₃ (`R³` alone).** With `C₃ = 1/∫ψ(1 − p²)` and `T₃ := [jet a=1] − [u-derivative rule]` (low-energy side `2πG|ĝ₃|²`):
`Λ₃⁺⁻ = C₃·∫ψ(1 − y)𝒫_k/z dp + z²(J(J+1) − 21)`, `Λ₃⁺⁺ = C₃·∫ψP_J/z dp + z²J(J+1)`, both `≥ 0`. It needs only that `v` and
`v/(1 − zp²)⁷` are in the hat cone (D1, D2), and `J = 4` at `m = M` fixes `C₃` exactly (E6b: the minimum there is 0).

## 4. Bounds

For every finite spectrum: `N₀·g₄ + λ·2πG|ĝ₃|² ≤ C·∫₀¹ψB dp` and `2πG|ĝ₃|² ≤ C₃·∫₀¹ψB dp`. Infinite towers: as in Phase 7 §6
(truncate; the rules of §1 are assumed to converge, which holds for tree-level towers and was checked on strings).
Under H_IR, `∫ψB ≤ ∫_μ¹ (1 − p)⁹ dp/p + μ⁻²∫₀^μ p(1 − p)⁹ dp = ln(1/μ) + 𝓅(μ)`, a polynomial `𝓅` with `𝓅(0) = ½ − H₉`, `𝓅(1) = 1/110`, increasing (E5).
`C/N₀ = 506/3`, `λ/N₀ = 37/78`, `C₃ = 572/5` give §0 (E6).

Better weights. `v = (1 − p)⁹(1 + p)`, `u₀ = (1 − p)¹⁰(1 + 2p)`, `C = 11/10` pass the same four certificates (D6) and give
`C/N₀ = 9438/85 ≈ 111.0`, `C₃ = 6006/61 ≈ 98.5`, `λ = 19/15015` (E7). **[N]** `v = (1 − p)⁹(1 + 3p)`, `u₀ = (1 − p)¹⁰(1 + 5p)`, `C = 8/7`
satisfy the cone inequalities and `Λ ≥ 0` on grids and would give `85.3` and `77`, but the simple one-sign certificate does not apply (E8).

Strings (G1, G2): type II and heterotic have non-negative coefficients in both channels and positive level sums (`n ≤ 30`); since they have
`B = 8πG/p²` exactly they violate H_IR and the bound is vacuous on them, as in Phase 7. The bosonic string (tachyon) is used only for the sum rules.

## 5. Obstructions

- **O1 (large spin, non-supersymmetric only) [E].** Subtract the `g_{a0}` tower with forward jets only (`δ = 0`, the usual "improved" rule
  `g₄ + 2πG|ĝ₃|²p² = ⟨z𝒫_k + zy/(1+y)⟩_{+−} + ⟨z(P_J − y)/(1 − y)⟩_{++}`). Then the `J`-independent part of `Λ⁺⁻` is `−z·∫ψ₀·y/(1+y) dp < 0`,
  while the smeared part tends to 0 as `J → ∞` at fixed `m`. So `Λ⁺⁻ < 0` at large spin for every `ψ₀ ≥ 0`, whatever `ψ` and `C` (F1: limit `−2.3·10⁻⁴`
  reached at `J = 240`). With supersymmetry the two channels share one density and the constants add up to `+2y²/(1 − y²)`; without it they do not.
  More generally the odd jets `g₅, g_{30}, …` are differences of the two channels and may not be subtracted by forward rules; `δ > 0` replaces the `g₅`
  subtraction by a `J²`-growing positive term.
- **O2 (carrier).** The scalar atom against `d⁵_{4,4}` gives `−17/4095`; with the carrier it gives `+65536/7436429` (F2). The scalar wavepacket `p·h(p)`
  is not admissible in `(+−)`: at `m = M` its pole kernel is negative already at `J = 5` (F3). Within the hat cone the zero of order 9 at `p = M` is necessary
  (`v/(1 − p²)⁷` must vanish twice at `p = 1`).
- **O3 (IR).** `d^J_{4,4} → J₀(bp)` and `P_J → J₀(bp)` in the flat limit (B4), so Theorem N of Phase 7 applies verbatim: no weight supported away from `p = 0`,
  and `∫ψ/p² = ∞` for any admissible one. Dispersing at fixed `t` instead would give `d^J_{4,−4} → J₈(bp)`; that route is not used.

## 6. Lean-ready statements

1. `jacobi_lower (n β) : ((1+X)/2)·(2n+β+1)·P^{(0,β)}_n X = (n+β)·P^{(0,β−1)}_n X + (n+1)·P^{(0,β−1)}_{n+1} X`.
2. `carrier_pos (k) : ∃ e : Fin 9 → ℝ, (∀ i, 0 < e i) ∧ ∀ y, (1 − y)⁸·P^{(0,8)}_k(1 − 2y) = Σ_i e i · P_{k+i}(1 − 2y)` (from 1, eight times).
3. `hat_mixture : W 1 = 0 → W′ 1 = 0 → W p = (W″ 1/3)·h p + ∫_p¹ h(p/t)·(t/3)(W″ t − t·W‴ t) dt`.
4. `hat_cone_legendre : 0 ≤ W″ 1 → (∀ p, 0 ≤ W″ p − p·W‴ p) → 0 ≤ ∫₀¹ p·W p·P_L(1 − 2zp²) dp` (3 + `ball4D_atom_nonneg`).
5. `cert_pp`, `cert_pm`, `cert_pole`: the three polynomial inequalities of D2–D4, by the substitution `p = 1/(1+α)`, `z = 1/(1+β)` and `positivity`.
6. `spin4_kernel_nonneg (J ≥ 4) (z ∈ (0,1]) : 0 ≤ Λ⁺⁻ z J` and `scalar_kernel_nonneg (J) (z) : 0 ≤ Λ⁺⁺ z J`, with the explicit formulas of §3
   and `v = (1−p)⁹`, `u₀ = (1−p)¹⁰`, `C = 23/18`, `λ = 37/10296`.
7. `g4_g3_bound (finite spectrum) : g₄/132 + (37/10296)·c₃ ≤ (23/18)·∫₀¹ p(1−p)⁹·B` and `c₃ ≤ (572/5)·∫₀¹ p(1−p)⁹·B`, `c₃ = 2πG|ĝ₃|²`.
8. `forward_improved_fails : δ = 0 → ∀ z, ∃ J₀, ∀ J ≥ J₀, Λ⁺⁻ z J < 0` (O1; needs decay of the smeared part, e.g. by Riemann–Lebesgue).

## 7. Assumptions, not verified, open

- Assumed, as in Phase 7: tree-level dispersion at fixed `u < 0` with `f = o(s⁻²)`; heavy spectrum above `M` in both channels with non-negative
  weights; convergence of the forward rules of §1 (jets at `u = 0`); H_IR for the smeared pole rule. None of this is derived for 4D with graviton loops.
- Lemma H is taken from the Lean development; here it is only re-checked (exact rationals to `L = 80`, and the Gram identity numerically).
- The constants are far from optimal. The order-9 zero is forced by this particular cone, not shown to be necessary in general.
- Not attempted: `g₅`, `g₆`, `g₆′`, `|ĝ₄|` (the `h` and `g` amplitudes), `β_φ²` (a smeared version of the `φ = 1` rule should work the same way), 4D one-loop matter.
- **The Weak-Gravity `Δ(Q/M)` coefficient cross-check was not done.**
