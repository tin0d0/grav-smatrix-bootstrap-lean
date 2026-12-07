# Phase 7 — D = 4, all spins: what an IR-smeared bound on g₀ can and cannot be

Check: `theory/verify/verify_uncond_4d.py` (41 checks, exit 0, about 25 s). Labels `U…`/`L…` below refer to it.
Status tags: **[P]** proved here on paper and checked numerically, **[E]** proved with elementary means only
(polynomial identities, one-variable calculus), **[C]** classical fact used and spot-checked, **[N]** numerical only.

## 0. Verdict

1. **The target as literally stated is false.** There is no weight supported on `[m_IR, M]` with `m_IR > 0`
   whose smeared functional is non-negative for all spins and all masses `m ≥ M` (Theorem N, §3). A weight on
   `[0, M]` that works must have `∫ψ(p)/p² dp = ∞`. So with an exactly massless graviton pole, `B(p) = 8πG/p²`
   all the way to `p = 0`, every such bound reads `g₀ ≤ ∞`. An extra hypothesis on the sum rule below `m_IR`
   cannot be avoided; it is stated explicitly in §6 (H_IR).
2. **Given that hypothesis, the logarithmic bound holds for all J ≥ 0 and all m ≥ M, with no spin cap** (Theorem L, §5):

   `0 ≤ g₀ ≤ (8πG/M⁶)·(315/2)·[ ln(M/m_IR) − 19/12 + (8/3)μ − (3/2)μ² + (8/15)μ³ − μ⁴/12 ] ≤ (8πG/M⁶)·[ (315/2)·ln(M/m_IR) + 21/4 ]`, `μ = m_IR/M`.

   So `A = 315/2`, `B = 21/4`. The proof is on paper and complete, but **one lemma in it (Lemma A) is not elementary**:
   it uses Fourier analysis on R³ and a Bessel addition theorem. Everything else is elementary.
3. **A fully elementary bound also holds, but it is a power law** (Theorem P, §4):
   `0 ≤ g₀ ≤ (8πG/M⁶)·[ (15/2)·M/m_IR − 15/2 + (5/2)·m_IR/M ]`. It needs only the Clausen identity `P_J(c)² = Q_J(1−c²)`.
4. **Neither positivity lemma extends to the spin-4 channel** `d^J_{4,4}` (§7): explicit negative values at `J = 5`.
5. Not done: an elementary proof of Lemma A; any check against 4D one-loop matter; the sharper constant `A = 20`,
   which survives numerics up to `J = 400` but is unproved (§5.4).

## 1. Setting

Units `8πG = M = 1`. For a state of mass `m ≥ 1` and spin `J`: `z = 1/m² ∈ (0,1]`, momentum transfer `p ∈ [0,1]`,
`x = p²`, `y = z·p²`, `X = 1 − 2y`. In D = 4 the partial waves are Legendre polynomials `P_J(X)`.
`⟨·⟩` is the positive spectral average over `(m, J)`.

| rule | kernel | low-energy side |
| --- | --- | --- |
| graviton pole | `k₂ = (2m² − p²)·P_J(1 − 2p²/m²) = (2 − y)·P_J(X)/z` | `B(p) := ⟨k₂⟩`, equal to `1/p²` for a massless tree-level pole |
| improved B₀ | `k₀ = z·[ (2 − y)/(1 − y)·P_J(X) − 2y²/(1 − y²) ]` | `g₀ = ⟨k₀⟩` for every `p`; at `p = 0`: `g₀ = ⟨2/m²⟩ ≥ 0` |

A functional is a pair of weights `ψ, ψ₀` on `[0,1]` and a constant `C`:

`Λ(m, J) := C·∫₀¹ ψ·k₂ dp − ∫₀¹ ψ₀·k₀ dp`.

If `Λ(m,J) ≥ 0` for every `J ≥ 0` and every `m ≥ 1`, then `N₀·g₀ ≤ C·∫₀¹ ψ(p)·B(p) dp` with `N₀ = ∫₀¹ ψ₀ dp` (§6 for the exact meaning on infinite towers).

## 2. Legendre toolkit [E]

- **Explicit form.** `P_J(1 − 2y) = Σ_k (−1)^k C(J,k) C(J+k,k) y^k`.
- **Clausen / spherical-mean square** (U1, U2, U2b, U3, U3b). With `Q_J(y) := Σ_k (−1)^k C(J,k) C(J+k,k) C(2k,k) (y/4)^k`:

  `P_J(c)² = Q_J(1 − c²)`, and equivalently `(1/π)∫₀^π P_J(c² + (1 − c²)·cos φ) dφ = P_J(c)²`.

  In the variables of the sum rules (put `z·p² = (1 − c²)·sin²(φ/2)`, `z·a = 1 − c²`):

  `(2/π)·∫₀^{√a} P_J(1 − 2zp²) dp/√(a − p²) = Q_J(za) = P_J(√(1 − za))² ≥ 0` for `0 < za ≤ 1`.

  *Proof route for Lean, no special functions:* the left side is `Σ_k (−1)^k C(J,k)C(J+k,k)(za)^k·(2/π)∫₀^{π/2} sin^{2k}`,
  and the Wallis mean is `C(2k,k)/4^k`; that gives `Q_J(za)`. For `P_J² = Q_J(1 − c²)`: `w = P_J²` solves
  `(1 − c²)²w‴ − 6c(1 − c²)w″ + [6c² − 2 + 4λ(1 − c²)]w′ − 4λc·w = 0`, `λ = J(J+1)`; a polynomial in `1 − c²` solves it
  iff its coefficients obey `2(k+1)³a_{k+1} = −(J − k)(J + k + 1)(2k + 1)a_k`; `Q_J` does, and `a₀ = 1 = P_J(1)²`.
- **Boundedness** (U4). `P_J = Σ_k g_k g_{J−k} T_{|J−2k|}` with `g_k = C(2k,k)/4^k ≥ 0` and `Σ_k g_k g_{J−k} = 1`, so `|P_J| ≤ 1` on `[−1,1]`.
  It is used only for domination in §6, never for positivity.
- **The factor `2 − zp²`** (U5). `(2 − zp²)·P_J(X) = ((3 + X)/2)·P_J = (3/2)P_J + [(J+1)P_{J+1} + J·P_{J−1}]/(2(2J+1))`: a positive
  combination of `P_{J−1}, P_J, P_{J+1}` at the same argument. Any weight that is positive against every `P_J` stays positive
  after multiplication by `2 − zp²`.

## 3. The obstruction (Theorem N) [P]

**Theorem N.** Let `ψ, ψ₀ ∈ L¹[0,1]` and suppose `Λ(m, J) ≥ 0` for all `J ≥ 0`, `m ≥ 1`. Put `Ψ(b) := ∫₀¹ ψ(p)·J₀(bp) dp`.
(a) `Ψ(b) ≥ 0` for all `b ≥ 0`.
(b) If `ψ` vanishes on `[0, μ]` for some `μ > 0`, then `ψ = 0`.
(c) More generally, if `ψ(p) = o(p)` as `p → 0`, then `ψ = 0`. If `ψ(p)/p → c ∈ (0, ∞]`, then `∫₀¹ ψ/p² dp = ∞`.

*Proof.* (a) Fix `b`, let `m → ∞` with `J = ⌊bm/2⌋`. By Mehler–Heine `P_J(1 − 2p²/m²) → J₀(bp)` uniformly on `[0,1]` [C, U12],
so `∫ψ k₂ dp/(2m²) → Ψ(b)`, while `|k₀| ≤ 5/m²` for `m ≥ 2` kills the other term.
(b), (c) Weber's integral [C, U11] and Fubini give, for `ε > 0`,

`∫₀^∞ b·e^{−εb²}·Ψ(b) db = (1/2ε)·∫₀¹ ψ(p)·e^{−p²/4ε} dp`.

If `ψ = o(p)` the right side tends to 0 as `ε → 0`; the left side increases to `∫₀^∞ bΨ db` because `Ψ ≥ 0`. So `Ψ ≡ 0`,
then the right side vanishes for every `ε`, and uniqueness of the Laplace transform (in `p²`) gives `ψ = 0`.
If `ψ ~ c·p^s`, the right side behaves like `ε^{(s−1)/2}`: only `s ≤ 1` survives, and then `∫ψ/p²` diverges. ∎

Consequences. `ψ ~ p` is the slowest admissible vanishing (U14b: the Gaussian test tends to `ψ′(0) = 1` for `p(1−p)⁴`), which is why
a logarithm is the best possible IR behaviour and why the weights of §5 start linearly. Weights with `ψ(0) > 0` (§4) give a power.
Example (U13): `ψ = (p − 0.2)(1 − p)` on `[0.2, 1]` has `Ψ(6.08) = −0.016`, and its functional is negative at `m = 60`, `J = 182`.

## 4. Theorem P: the elementary all-spin functional (power law) [E]

Take an integer `k ≥ 1`, `ψ = (1 − x)^k`, `ψ₀ = (1 − x)^{k+1}`, `C = (k+1)/k`. Then

`Λ(m,J) = ∫₀¹ (2 − y)·P_J(X)·W_z(x) dp + 2z·∫₀¹ ψ₀·y²/(1 − y²) dp`,  `W_z(x) = (1 − x)^k·h(x)`,  `h = C/z − z(1 − x)/(1 − zx)`.

1. *Monotonicity* (U6, U6b). `−W_z′ = (1 − x)^{k−1}·[k·h − (1 − x)h′]` and
   `k·h − (1 − x)h′ = (k+1)/z − z(1 − x)[k(1 − zx) + (1 − z)]/(1 − zx)² ≥ (k+1)(1/z − z) ≥ 0`,
   because `(1 − x)/(1 − zx) ≤ 1` and `(1 − z)/(1 − zx) ≤ 1`. Also `W_z(1) = 0`.
2. *Abel inversion* (U7). A `C¹` function with `W(1) = 0`, `W′ ≤ 0` is a positive mixture of shells:
   `W(x) = (1/π)∫_x¹ ν(a) da/√(a − x)`, `ν(a) = ∫_a¹ (−W′(s)) ds/√(s − a) ≥ 0` (it uses only `∫_x^s da/√((a − x)(s − a)) = π`).
3. *Shell positivity* (U8). By §2, `∫₀¹ (2 − y)P_J W_z dp = ½·∫₀¹ ν_z(a)·𝒬_J(za) da` with
   `𝒬_J(y) = (3/2)Q_J(y) + [(J+1)Q_{J+1}(y) + J·Q_{J−1}(y)]/(2(2J+1))`, a positive combination of squares.

Hence `Λ(m,J) > 0` for **all** `J ≥ 0` and all `m ≥ 1` (U9: grid `J ≤ 300`, 82 masses, both `k = 1, 2`).
For `k = 1`: `N₀ = 8/15`, `C = 2`, so (U10)

`g₀ ≤ (15/4)·∫₀¹ (1 − p²)·B(p) dp`,  and under H_IR:  `g₀ ≤ 15/(2μ) − 15/2 + 5μ/2`.

`k = 2` lowers the leading constant to `105/16` (U10b).

## 5. Theorem L: the logarithmic all-spin functional [P]

`ψ = p(1 − p)⁴`,  `ψ₀ = p(1 − p)⁵`,  `C = 15/4`. Then

`Λ_L(m,J) = ∫₀¹ p·(2 − y)·P_J(X)·W_z(p) dp + 2z·∫₀¹ ψ₀·y²/(1 − y²) dp`,  `W_z(p) = (15/4z)(1 − p)⁴ − z(1 − p)⁵/(1 − zp²)`.

### 5.1 Lemma W: `W_z‴ ≤ 0` [E]

With `q = (1 − p)⁵/(1 − zp²)`: `W_z‴ = −(1/z)·[90(1 − p) + z²·q‴]`, and (L1, L1d)

`[90(1 − p) + z²q‴]·(1 − zp²)⁴ = 6(1 − p)·(−S(p,z))`,

```
S = −15p⁸z⁴ + p⁷z⁵ + p⁶z⁵ + 60p⁶z³ + p⁵z⁵ − 4p⁵z⁴ + p⁴z⁵ − 4p⁴z⁴ − 90p⁴z² − 4p³z⁵ − 14p³z⁴ + 5p³z³
    + 26p²z⁴ + 25p²z³ + 60p²z − 4pz⁴ − 35pz³ − 10pz² + 5z³ + 10z² − 15
```

`S ≤ 0` on `[0,1]²`: after `p = 1/(1+α)`, `z = 1/(1+β)` the polynomial `(1+α)⁸(1+β)⁵·S` has 43 coefficients, all `≤ 0` (from −6640 to −15).
That is a certificate Lean can check by `norm_num`/`positivity`. The constant is sharp: `S(0,1) = 0`, and the certificate fails for `C = 7/2` (L1c).
The same certificate works for `(ψ, ψ₀, C) = (p(1−p)⁵, p(1−p)⁶, 13/5)` and `(p(1−p)³, p(1−p)⁴, 8)` (L1b).

### 5.2 Taylor mixture [E]

`W_z(1) = W_z′(1) = W_z″(1) = 0` (fourth-order zero; at `z = 1`, `W₁ = (1 − p)⁴[15/4 − 1/(1+p)]`). Taylor's formula with integral remainder (L2):

`W_z(p) = ∫_p¹ ½(t − p)²·(−W_z‴(t)) dt`,

a positive mixture of the truncated squares `(t − p)²₊`. Substituting `p = t·q` and using §2 for the factor `2 − y` (L9):

`∫₀¹ p(2 − y)P_J W_z dp = ∫₀¹ ½(−W_z‴(t))·t⁴·[ (3/2)A_J(zt²) + ((J+1)A_{J+1}(zt²) + J·A_{J−1}(zt²))/(2(2J+1)) ] dt`.

### 5.3 Lemma A: the one non-elementary input [P, C]

`A_J(z) := ∫₀¹ q(1 − q)²·P_J(1 − 2zq²) dq ≥ 0` for every `J ≥ 0` and every `z ∈ (0,1]`.

Exact series for Lean: `A_J(z) = ½·Σ_{k=0}^{J} (−1)^k C(J,k) C(J+k,k) z^k / ((k+1)(k+2)(2k+3))` (L3: positive in exact rationals for `J ≤ 80`, 12 values of `z`).
At `z = 1` it is closed-form and elementary (L3b): `A₀ = 1/12`, `A₁ = 1/20`, `A_J = −(−½)_J/(3/2)_{J+1} > 0` for `J ≥ 2`.

*Proof for general z.* On the sphere of radius `m`, `p = (m/2)·|n − n′|` is half the chord, so a function of `p` is a function of
Euclidean distance in R³ restricted to that sphere.
(i) Askey's function is a positive mixture of sinc's (L5, L6): `(1 − r)²₊ = ∫₀^∞ μ(k)·sinc(kr) dk`, `μ(k) = (4/π)[k(2 + cos k) − 3 sin k]/k³ ≥ 0`
(the bracket is `≥ k − 3 > 0` for `k > 3` and increasing from 0 on `[0, π]`).
(ii) Gegenbauer's addition theorem [C, L4]: `∫₀¹ sinc(2κ√y)·P_J(1 − 2y) dy = j_J(κ)²`.
(iii) Therefore (L7, agreement `6·10⁻¹⁰`): `A_J(z) = (1/2z)·∫₀^∞ μ(k)·j_J(k/(2√z))² dk ≥ 0`. ∎

Lemma A is a statement about Legendre polynomials only; it involves no spectral data and no spin cap. But formalising (i)–(ii) needs
Fourier inversion and spherical Bessel functions, which is heavy in Lean. I did not find an elementary proof for `z < 1`. Two routes
that fail: shells `dp/√(a − p²)` always give `ψ(0) > 0` (§3c), and the Mehler–Dirichlet/convexity criterion fails because the Abel
transform of `(1 − p)²` is not convex near 0.

### 5.4 The bound

Lemma W + Taylor + Lemma A ⇒ `Λ_L(m,J) > 0` for all `J ≥ 0`, `m ≥ 1` (L8: grid `J ≤ 400`, 68 masses, minimum `3.9·10⁻⁸` at `J = 400`, decaying like `J⁻³`).
`N₀ = ∫₀¹ p(1 − p)⁵ dp = 1/42`, `C/N₀ = 315/2`, so (L10)

`g₀ ≤ (315/2)·∫₀¹ p(1 − p)⁴·B(p) dp`,

and under H_IR, since `∫_μ¹ (1 − p)⁴ dp/p + μ⁻²∫₀^μ p(1 − p)⁴ dp = ln(1/μ) − 19/12 + (8/3)μ − (3/2)μ² + (8/15)μ³ − μ⁴/12` (the polynomial is
increasing and equals `1/30` at `μ = 1`), the bound of §0 follows, with `∫_μ¹ dp/p = ln(M/m_IR)` as its only growing term.

Constants. `(p(1−p)⁵, p(1−p)⁶, 13/5)` gives `A = 728/5`, the best of this family. **[N]** `ψ = p(1 − p)²`, `ψ₀ = p(1 − p)³`, `C = 1` is positive
for `J ≤ 400` on the same grid (L11) and would give `g₀ ≤ 20·[ln(1/μ) − 1 + 4μ/3 − μ²/4]`; its `W_z‴` has the wrong sign, so the proof above does not cover it.

## 6. Towers, convergence, and the IR hypothesis

- **What is unconditional.** For every *finite* spectrum (finitely many `(m_i, J_i)` with weights `c_i ≥ 0`): `N₀·g₀ ≤ C·∫₀¹ ψ·B dp`, where
  `g₀ = Σ c_i·2/m_i²` and `B(p) = Σ c_i·k₂(m_i, J_i; p)`. This is the Lean statement; it is a finite sum of `Λ ≥ 0`.
- **Infinite towers.** Truncate at `m ≤ N`. `g₀^{(N)}` increases to `g₀` (all terms `2c/m² ≥ 0`), so `g₀ ≤ (C/N₀)·liminf_N ∫₀¹ ψ·B_N dp`.
  No exchange of sum and integral is needed on the `k₂` side. On the `k₀` side `ψ₀·|k₀| ≤ 4z·ψ₀/(1 − p)` (uses `|P_J| ≤ 1` and
  `(1 − p)/(1 − y) ≤ 1`), integrable against the spectral measure exactly when `g₀ = ⟨2/m²⟩ < ∞`; that is what makes `⟨∫ψ₀k₀⟩ = N₀·g₀`.
- **H_IR (the hypothesis).** `liminf_N ∫₀¹ ψ(p)·B_N(p) dp ≤ ∫₀¹ ψ(p)·8πG/max(p, m_IR)² dp`. In words: the smeared pole sum rule is as for a
  massless graviton down to `p = m_IR` and no larger than its value at `m_IR` below. I do not derive this from 4D physics; it is where an IR
  regulator (finite resolution in impact parameter, a box, a curvature radius) has to enter. Theorem N says some such input is unavoidable.
- **Virasoro–Shapiro in 4D kinematics** (U16–U18b). Residues `R_n(u) = [(u+1)_{n−1}/n!]²` have non-negative Legendre coefficients (levels 1–8),
  the level sums of both functionals are positive (to `n = 40` and `n = 2560`), and they equal `Σ_J c_J·Λ` (levels 1–4). But VS has `B(p) = 1/p²`
  exactly, so it violates H_IR and the bounds are vacuous on it, as they must be: the level sums are not summable,
  `n√(ln n)·L_n` rises towards `√(2π)` for the power-law weight (partial sums `≈ 2√(2π ln N)`), and for the log weight `n·ln n·L_n` rises slowly (0.36 at `n = 10`, 0.73 at `n = 2560`) towards the `15/8` expected from `∫ψ/p²`, so the partial sums grow like `ln ln N`.
  VS therefore tests the ingredients, not the final inequality.

## 7. The spin-4 channel [E]

For non-supersymmetric gravitons the `(+−)` channel exchanges `d^J_{4,4}(X) = ((1+X)/2)⁴·P^{(0,8)}_{J−4}(X)`.
- The shell mean of `P^{(0,8)}_k(1 − 2y sin²φ)` is `Σ_j (−1)^j C(k,j) C(k+8+j,j) C(2j,j) (y/4)^j`: for `k = 1` it is `1 − 5y`, negative for `y > 1/5` (U19).
- Lemma A fails too: `∫₀¹ q(1 − q)²·d⁵_{4,4}(1 − 2q²) dq = −181/180180` (U19b).

So neither positive cone transfers verbatim; the `(++)` channel (`P_J`, even `J`) is covered by §2–§5. The spinning sum rules also have
`p`-dependent low-energy sides (`g₅`, `ĝ₃`, …), so they need their own improved rules before any of this applies.

## 8. Lean-ready statements

1. `legendre_shift (J) (y) : P_J(1 − 2y) = Σ_{k ≤ J} (−1)^k C(J,k) C(J+k,k) y^k`.
2. `clausen (J) (c) : P_J(c)² = Σ_{k ≤ J} (−1)^k C(J,k) C(J+k,k) C(2k,k) ((1 − c²)/4)^k` (via the ODE and the two-term recurrence of §2).
3. `shell_mean (J) (z a) (h : 0 < z·a ≤ 1) : (2/π)∫₀^{√a} P_J(1 − 2zp²)/√(a − p²) dp = P_J(√(1 − za))²`.
4. `legendre_abs_le_one`, and `two_sub_mul (J) : (3 + X)/2·P_J = (3/2)P_J + ((J+1)P_{J+1} + J·P_{J−1})/(2(2J+1))`.
5. `abel_mixture : W ∈ C¹[0,1], W 1 = 0, W′ ≤ 0 → W x = (1/π)∫_x¹ ν(a)/√(a − x) da ∧ ν ≥ 0`.
6. `powerlaw_functional_nonneg (k ≥ 1) (J) (z ∈ (0,1]) : 0 ≤ ((k+1)/k)·∫₀¹(1 − p²)^k k₂ − ∫₀¹(1 − p²)^{k+1} k₀`. Elementary from 1–5.
7. `lemma_W : ∀ p ∈ [0,1), z ∈ (0,1], 0 ≤ 90(1 − p) + z²·∂_p³[(1 − p)⁵/(1 − zp²)]`, by the one-sign certificate for `S`.
8. `lemma_A (J) (z ∈ (0,1]) : 0 ≤ Σ_{k ≤ J} (−1)^k C(J,k) C(J+k,k) z^k/((k+1)(k+2)(2k+3))`. **Not elementary** (§5.3); if it is taken as a
   hypothesis it should be named as a pure Legendre lemma, not as a positivity assumption on the spectrum.
9. `log_functional_nonneg (J) (z ∈ (0,1]) : 0 ≤ (15/4)·∫₀¹ p(1 − p)⁴ k₂ − ∫₀¹ p(1 − p)⁵ k₀`, from 4, 7, 8 and Taylor.
10. `g0_le_smeared_pole (finite spectrum) : g₀ ≤ (315/2)·∫₀¹ p(1 − p)⁴ B` and `g₀ ≤ (15/4)·∫₀¹ (1 − p²) B`; with H_IR the closed forms of §0.
11. `no_cut_weight : (∀ J m, 0 ≤ Λ) → ψ = 0 on [0, μ] → ψ = 0` (Theorem N; needs Mehler–Heine and Weber, both classical).

## 9. Not verified, open

- An elementary (Lean-friendly) proof of Lemma A for `z < 1`. Until then Theorem L is "elementary modulo one classical lemma".
- H_IR is assumed, not derived. No 4D loop amplitude was checked against it. **4D one-loop matter was not checked**: for the stripped
  supersymmetric amplitude a matter loop is a positive continuum above threshold, so it would only re-test `Λ ≥ 0`, and the real question
  (what replaces `1/p²` below `m_IR` once graviton loops are included) is not addressed here.
- The constant `A = 20` (§5.4) is numerical only. No optimisation over weights was done; `315/2` is far from optimal.
- Mehler–Heine, Weber, Gegenbauer's addition theorem and Fourier inversion for Askey's function are classical and only spot-checked numerically.
- Nothing here was compared with the published 4D numerical bounds; the statement that those carry a logarithm with an IR cutoff is from memory
  of the literature (Caron-Huot, Mazáč, Rastelli, Simmons-Duffin 2021) and was not re-derived.
