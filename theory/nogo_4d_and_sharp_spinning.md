# Phase 9 — the D = 4 hard-cutoff no-go without Bessel functions, and sharper certified spinning weights

Check: `theory/verify/verify_phase9_4d.py` (31 checks, exit 0, about 40 s). Labels `N…`, `S…` refer to it.
`--dump phase9_certificates.json` rewrites the integer certificate tables in `theory/verify/phase9_certificates.json`.
Status tags: **[E]** elementary and exact, **[H]** rests on the Lean hat lemma (`ball4D_atom_nonneg`), **[N]** numerical only.
Conventions: Phase 7 (`unconditional_4d_ir.md`) and Phase 8 (`unconditional_4d_spinning.md`). Units `8πG = M = 1`, `z = 1/m² ∈ (0,1]`,
`y = zp²`, `X = 1 − 2y`, and `N_J(z) := ∫₀¹ ψ(p)·P_J(1 − 2zp²) dp`.

## 0. Verdict

**(1) Theorem N has a proof that uses nothing but the three-term recurrence of Legendre polynomials**, and it is stronger than the
Bessel version: one mass is enough, and the spin where positivity fails is bounded explicitly.

> If `ψ ≥ 0` is supported on `[μ, 1]` with `∫ψ > 0`, then for **every** mass `m ≥ M` there is a spin `1 ≤ J ≤ ⌈2m⁴/μ⁴⌉` (in units of `M`)
> with `∫ψ(p)·P_J(1 − 2p²/m²) dp < 0`.

The whole proof: `(1 − y)ⁿ` is a positive combination of `P_0, …, P_n` whose `P_0` coefficient is `1/(n+1)`; so positivity for
`J ≤ n` forces `(n+1)·∫ψ(1 − zp²)ⁿ ≥ ∫ψ`; a cut-off weight makes the left side at most `(n+1)(1 − zμ²)ⁿ·∫ψ`, which is below `∫ψ`
once `n ≥ 2/(zμ²)²`. No Mehler–Heine limit, no Weber integral, no `m → ∞`.

**(2) Sharper weights, certified exactly in the same format as the Lean-proved ones.** The plain one-sign certificate does *not*
apply to the Phase 8 candidate `(1+3p, 1+5p, 8/7)`, but it does apply to a better family, `ν[v_d] = c_d·p^{d+1}(1 − p)⁶`:

| tier `d` | `g₄` coefficient `A` | `R³` coefficient `C₃` | previous (Lean-proved) |
| --- | --- | --- | --- |
| 1 (linear dressing, drop-in) | `91` | `12012/173 ≈ 69.43` | `9438/85 ≈ 111.0`, `6006/61 ≈ 98.5` |
| 2 | `273/4 = 68.25` | `1820/33 ≈ 55.15` | |
| 3 | `13000/227 ≈ 57.27` | `18200/393 ≈ 46.31` | |
| 4 | `1600/31 ≈ 51.61` | `71400/1769 ≈ 40.36` | |

Tier 2 already beats the uncertified `85.3` and `77` of Phase 8. Weights, constants and bounds are in §2.

Not proved here: optimality of any constant; the Phase 8 candidate `(1+3p, 1+5p, 8/7)` stays uncertified; the WGC `Δ(Q/M)` cross-check is still not done.

## 1. The no-go theorem

### 1.1 Four lemmas [E]

**A1 (ladder, N1).** From `(2J+1)·X·P_J = (J+1)·P_{J+1} + J·P_{J−1}` and `1 − y = (1+X)/2`:

`(1 − y)·P_J(1 − 2y) = [(J+1)·P_{J+1} + (2J+1)·P_J + J·P_{J−1}] / (2(2J+1))`,  all coefficients `≥ 0`.

**A2 (expansion, N2, N3).** For every `n ≥ 0`:

`(1 − y)ⁿ = Σ_{J=0}^{n} q_J·P_J(1 − 2y)`,  `q_J = (2J+1)·n!² / ((n−J)!·(n+J+1)!) > 0`,  `Σ_J q_J = 1`,  `q_0 = 1/(n+1)`.

Induction on `n` with A1; the induction step is `q^{n+1}_L = ½q^n_L + L·q^n_{L−1}/(2(2L−1)) + (L+1)·q^n_{L+1}/(2(2L+3))`, which for the
closed form is the rational identity `(n+1)²/((n+1−L)(n+L+2)) = ½ + L(n+L+1)/(2(2L+1)(n−L+1)) + (L+1)(n−L)/(2(2L+1)(n+L+2))` (N3).
If the closed form is not wanted: positivity follows from A1 alone, and `q_0 = ∫₀¹(1 − y)ⁿ dy = 1/(n+1)` from `∫₀¹ P_J(1 − 2y) dy = δ_{J0}` (N4).

**A3 (even spins, N5).** `X^{2n} = Σ_{J even ≤ 2n} e_J·P_J(X)`, `e_J > 0`, `e_0 = 1/(2n+1)`
(`e_J = (2J+1)(2n)! / (2^h·h!·(2n+J+1)!!)`, `h = n − J/2`). Same induction with `X·P_J`.

**A4 (arithmetic, N6).** If `0 < a ≤ 1` and `n ≥ 2/a²` then `(n+1)(1 − a)ⁿ < 1`; if `n ≥ 4/a²` then `(n+1)(1 − a)ⁿ ≤ ½`.
Proof: `(1 − a)ⁿ ≤ (1 + a)^{−n} ≤ 1/(1 + na + n(n−1)a²/2)` (three terms of the binomial theorem), and `n + 1 < 1 + na + n(n−1)a²/2`
is `1 − a < (n−1)a²/2`, true for `n ≥ 2/a²`. The second claim is the same computation with `2n + 2` on the left.

### 1.2 Theorem N [E]

**Theorem N.** Let `0 < μ ≤ 1`, `z ∈ (0,1]`, `a = zμ²`, and `ψ ∈ L¹[0,1]` with `ψ ≥ 0`, `ψ = 0` on `[0, μ)`, `∫ψ > 0`. Put `n = ⌈2/a²⌉`. Then

`Σ_{J=1}^{n} q_J·N_J(z) = ∫₀¹ ψ(p)·[(1 − zp²)ⁿ − 1/(n+1)] dp < 0`,

so `N_J(z) < 0` for some `1 ≤ J ≤ n`.

*Proof.* By A2, `Σ_{J=0}^n q_J N_J = ∫ψ(1 − zp²)ⁿ` and `q_0 N_0 = ∫ψ/(n+1)`. On the support `zp² ≥ a`, so the bracket is at most
`(1 − a)ⁿ − 1/(n+1) < 0` by A4. ∎

Checked in exact rationals on five cut-off weights (N7: e.g. `μ = 4/5`, `m = 2M`: `n = 79`, first negative spin `J = 3`) and numerically
for `μ = 0.2, 0.1` at `m = M` (N8). The bound `n` is crude (the first negative spin is far smaller), but explicit.

Remarks.
- The statement asked for ("no weight on `[μ,1]` is positive for all `J` and all `m ≥ M`") is the special case "all `J ≤ n` at one `m`".
- The pole kernels actually used carry positive factors: `(2 − y)P_J/z` (Phase 7), `P_J/z` (Phase 8, `(++)`). Apply Theorem N to `ψ·(2 − y)`.
- **Even spins only (`(++)` channel of gravitons), N9.** If `z ≤ ½` then `0 ≤ X ≤ 1 − 2a` on the support, and A3 + A4 give
  `Σ_{J even, 2 ≤ J ≤ 2n} e_J·N_J(z) = ∫ψ·[X^{2n} − 1/(2n+1)] dp < 0` for `n ≥ 1/(4a²)`. (At `m = M` with even spins only this argument
  does not apply: `P_J(−1) = +1`, so the region `p ≈ M` looks like a second forward direction. Not needed, since every `m ≥ √2·M` is covered.)

### 1.3 The complete functionals

Theorem N concerns the pole weight alone. The functionals contain a contact weight as well; the same test polynomial handles them.

**Theorem N⁺ (two-rule functional of Phase 7) [E], N10–N12.** `Λ(z,J) = ∫G_z(p)·P_J(1 − 2y) dp + c_z` with
`G_z = Cψ(2 − y)/z − ψ₀z(2 − y)/(1 − y)`, `c_z = 2z∫ψ₀y²/(1 − y²) dp`. Let `ψ` be as in Theorem N, `C > 0`, and `ψ₀` **any** bounded weight
on `[0,1]` (no cutoff, any sign). With `I = ∫ψ`, `K = ∫|ψ₀|`, `B₀ = sup|ψ₀|`:

`z < z* := min{ ½, (C·I·μ²/(108·B₀))², (C·I·μ⁴/(96·K))^{1/2} }`,  `n = ⌈4/(zμ²)²⌉`  ⟹  `Σ_{J=1}^{n} q_J·Λ(z,J) < 0`.

*Proof.* `Σ_{J=1}^n q_J Λ = ∫G_z·Q̃ dp + c_z·n/(n+1)`, `Q̃ = (1 − y)ⁿ − 1/(n+1)` (N10). By A4, `−1/(n+1) ≤ Q̃ ≤ −1/(2(n+1))` on `supp ψ`, so the pole part
is `≤ −C·I/(2z(n+1))`. The contact part is at most `3z·∫|ψ₀|·[(1 − zp²)ⁿ + 1/(n+1)] ≤ 3z^{3/2}B₀μ² + 3zK/(n+1)`, using
`(1 − x)ⁿ ≤ 1/(1 + nx)` and `∫₀¹ dp/(1 + nzp²) ≤ 2/√(nz)`. Finally `|c_z| ≤ (8/3)z³K`. With `n + 1 ≤ 9/(2z²μ⁴)` the pole part is `≤ −C·I·zμ⁴/18`
after absorbing `3zK/(n+1)`, and the two remaining terms are each below half of that when `z < z*`. ∎ (N11 checks the three bounds and the sign for
`C = 1, 10², 10⁴`; N12 shows an actual negative kernel at `m² = 50M²`, first at `J = 11`.)

**Theorem N_s (Phase 8 functional, `(++)` channel, with the `δ·J(J+1)` term) [E], N15–N17.**
`Λ⁺⁺(z,J) = ∫P_J·[Cψ/z − ψ₀z/(1 − y)] dp + z²[γ₁ + δJ(J+1)] + z∫ψ₀y²/(1 − y) dp`, `J` even. The term `δJ(J+1)` grows with spin, so the test polynomial
must not use more spins than necessary. Take `z ≤ ½`, `a = zμ² ≤ 1/5` and `n = ⌈ln(1/a)/(2a)⌉`; then `(2n+1)(1 − 2a)^{2n} ≤ ½`, and since
`Σ_J e_J·J(J+1) = 4n` (N15):

`Σ_{J even, 2 ≤ J ≤ 2n} e_J·Λ⁺⁺(z,J) ≤ −C·I/(2z(2n+1)) + 2z·[B₀/√(nz) + K/(2n+1)] + z²K + 2z³K + 4nδz²`.

The first term is `≈ −C·I·μ²/(2·ln(1/a))`; every other term is `O(z·ln(1/z))`. So the sum is negative for all sufficiently small `z`: **no choice of `ψ₀`, `C`, `δ`
rescues a pole weight with a hard cutoff.** (N16: identity and inequality on an example at `m² = 10³` and `10⁵`; N17: a negative kernel at `m² = 50`.)
An explicit `z*` is not written out here (it involves `ln`); the Lean statement is "for all sufficiently small `z`".

### 1.4 What every admissible pole weight must satisfy [E]

If `N_J(1) ≥ 0` for all `J` (true for all hat-cone weights of Phases 7–9), then A2 gives, for every `n`,

`(n+1)·∫₀¹ ψ(p)(1 − p²)ⁿ dp ≥ ∫₀¹ ψ dp`.  (✱)

- **K1 (a linear zero is the most that is allowed).** If `ψ ≤ κp` on some `[0, p₀]`, then `∫ψ ≤ κ/2`. Hence `ψ = o(p)` implies `ψ = 0`, and
  `lim ψ/p ≥ 2∫ψ` when the limit exists. (Split (✱) at `p₀`: the inner part is `≤ κ/2`, the outer part `→ 0`.)
- **K2 (the logarithm is forced).** Divide (✱) by `n + 1` and sum over `n < N`: `∫ψ·(1 − (1 − p²)^N)/p² ≥ H_N·∫ψ`. With
  `(1 − (1 − x)^N)/x ≤ min(1/x, N)` and `N = ⌊1/μ²⌋`: `∫ψ/max(p,μ)² dp ≥ H_{⌊1/μ²⌋}·∫ψ ≥ 2·ln(1/μ)·∫ψ`. So `∫ψ/p² = ∞`, and under H_IR no bound of this type can grow slower than `ln(M/m_IR)`.

N13 checks (✱), K1, K2 on five admissible weights; N14 the two elementary inequalities.

## 2. Sharper weights for non-supersymmetric gravitons

Setting, functional `Λ⁺⁻`, `Λ⁺⁺`, Lemmas H, M, C and the four cone inequalities are exactly those of Phase 8 §2–3. `ν[W] := W″ − pW‴`, `h(q) = (1 − q)²(1 + q/2)`.

### 2.1 The pole weights [E]

For `d ≥ 1` let `v_d(p) := ∫_p¹ h(p/t)·β_d(t) dt`, `β_d` the Beta(`d+3`, 7) density `∝ t^{d+2}(1 − t)⁶`. Then (S1)

- `v_d = (1 − p)⁹·a_d(p)`, `v_d(0) = 1`, `v_d` decreasing, and `ν[v_d] = c_d·p^{d+1}(1 − p)⁶` with `c_d = 3(d+9)!/((d+2)!·6!)`;
- `a_1 = 1 + 4p`, `a_2 = (8 + 39p + 63p²)/8`, `a_3 = (5 + 27p + 63p² + 70p³)/5`, `a_4 = (20 + 115p + 315p² + 518p³ + 462p⁴)/20`; `c_d = 2520, 6930, 16632, 36036`;
- `∫p·v_d = E[t²]/10` and `∫p·v_d(1 − p²) = E[t²]/10 − 3E[t⁴]/140`, `E[t²] = (d+3)(d+4)/((d+10)(d+11))`, `E[t⁴] = E[t²]·(d+5)(d+6)/((d+12)(d+13))`.

So the `(++)` pole certificate is a single monomial, and `v_d` is by construction a positive mixture of hats.
The `(+−)` pole inequality `ν[v_d/(1 − zp²)⁷] ≥ 0` has a one-sign certificate for `d = 1, 2, 3, 4` (S2: 25, 28, 31, 34 terms) and is **false** for `d ≥ 5` (S10).
Among all degree-`d` dressings admitting this certificate, `v_d` is the one that maximises `∫ψ(1 − p²)` for `d ≤ 4` [N] (S11, linear programming).

### 2.2 Theorem S′ [E + H]

With `ψ = p·v_d`, `ψ₀ = p·u₀`, `u₀ = (1 − p)¹⁰·w_d(p)`, and any `λ` with `(10/9)γ₁ ≤ λ ≤ λ_max := C·∫ψ(1 − p²) − N₀`:
`Λ⁺⁻(z,J) ≥ 0` for all `J ≥ 4` and `Λ⁺⁺(z,J) ≥ 0` for all `J ≥ 0`, for every `z ∈ (0,1]`.

| `d` | `w_d` | `C` | `N₀` | `λ_max` | `A = C/N₀` | `λ_max/N₀` | `A·∫ψ` | `C₃` | `C₃·∫ψ` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `1 + 10p` | `7/4` | `1/52` | `41/6864` | `91` | `41/132` | `91/66` | `12012/173` | `182/173` |
| 2 | `1 + 7p + 17p²` | `15/11` | `20/1001` | `19/4004` | `273/4` | `19/80` | `21/16` | `1820/33` | `35/33` |
| 3 | `1 + 7p + 19p² + 33p³` | `100/77` | `227/10010` | `188/35035` | `13000/227` | `376/1589` | `300/227` | `18200/393` | `140/131` |
| 4 | `1 + 7p + 24p² + 38p³ + 62p⁴` | `120/91` | `93/3640` | `617/86632` | `1600/31` | `3085/11067` | `128/93` | `71400/1769` | `1904/1769` |

*Proof.* Identical to Theorem S of Phase 8 once the inputs are replaced:
1. Cone inequalities (S3, S3b). For each tier the two polynomials
   `(1 − zp²)¹¹·[C·ν[v/(1 − zp²)⁷] − z²·ν[u₀/(1 − zp²)⁸]]/(1 − p)⁶` and `(1 − zp²)⁴·[C·ν[v] − z²·ν[u₀/(1 − zp²)]]/(1 − p)⁶`
   equal `Σ c[r][s]·p^{D_p−r}(1 − p)^r·z^{D_z−s}(1 − z)^s` with all `c[r][s] ≥ 0` (51/52, 56/56, 60/60, 65/62 non-zero terms; `(D_p, D_z) = (9+d, 5)`).
   The tables, as integers over a common denominator, are in `phase9_certificates.json`; S3b re-expands all twelve and compares.
2. Boundary conditions `W(1) = W′(1) = 0`, `W″(1) ≥ 0` (S5); `u₀ > 0`, so the two `J`-independent integrals are `≥ 0`.
3. `(+−)`, `J ≥ 5`: `δ = λ − γ₁ ≥ γ₁/9`. `(+−)`, `J = 4`: `Λ ≥ C·∫ψ(1 − p²) − N₀ − λ ≥ 0` (S6). ∎

`C` is the smallest value for which the certificate holds in tiers 3 and 4, and is rounded up from `463/265` and `1756/1289` in tiers 1 and 2 (S4).
Grid cross-check of the full functional for all four tiers: S8 (`J ≤ 160`, 66 masses, minimum at `J = 4`, `m = M` as predicted); `R³` alone: S9.

### 2.3 Bounds

Under H_IR (`B(p) ≤ 8πG/max(p, m_IR)²`, `μ = m_IR/M`), since `v_d` is decreasing, `∫ψB ≤ ln(1/μ) + 𝓅_d(μ) ≤ ln(1/μ) + ∫ψ` (S12). For every finite spectrum,
and for towers under the convergence assumption of Phase 8:

    (α₄ + α₄′)·M⁶ + (λ_max/N₀)·¼(α₃² + α̃₃²)·M⁸  ≤  A·ln(M/m_IR) + A·∫ψ
                              ¼(α₃² + α̃₃²)·M⁸  ≤  C₃·ln(M/m_IR) + C₃·∫ψ

Tier 1:  `(α₄+α₄′)M⁶ + (41/132)·¼(α₃²+α̃₃²)M⁸ ≤ 91·ln(M/m_IR) + 91/66`,   `¼(α₃²+α̃₃²)M⁸ ≤ (12012/173)·ln(M/m_IR) + 182/173`.
Tier 4:  `(α₄+α₄′)M⁶ + (3085/11067)·¼(α₃²+α̃₃²)M⁸ ≤ (1600/31)·ln(M/m_IR) + 128/93`,   `¼(α₃²+α̃₃²)M⁸ ≤ (71400/1769)·ln(M/m_IR) + 1904/1769`.

### 2.4 How far this method goes

- Within the hat cone, `∫ψ(1 − p²) ≤ (11/140)·v(0)` for any mixture, so `C₃ ≥ 140/11 ≈ 12.7` (S10). Tier 4 is a factor 3.2 above that floor; the floor is not
  attainable because `v/(1 − p²)⁷` must still vanish twice at `p = M`.
- With this certificate and the factor `(1 − p)⁹`, degrees 5 and 6 would give `C₃ ≈ 38.7` and `38.0` [N] (S11): little beyond tier 4.
- [N, exploratory, not in the verifier] Letting `w_d` float in the linear program gives `A ≈ 88.5, 66.8, 56.4, 50.9` for `d = 1…4`; the table uses nearby small integers.
- The Phase 8 candidate `v = (1−p)⁹(1+3p)`, `u₀ = (1−p)¹⁰(1+5p)`, `C = 8/7` satisfies the inequalities numerically, but neither the plain certificate nor the same
  certificate multiplied by `(1+α)^r(1+β)^s`, `r + s ≤ 6`, applies (exploratory). It is superseded by tier 2.

## 3. Lean-ready statements

No-go (needs only the three-term recurrence and `P_J(1) = 1`):
1. `legendre_ladder (J X) : (1+X)/2 · P_J X = ((J+1)·P_{J+1} X + (2J+1)·P_J X + J·P_{J−1} X)/(2(2J+1))`.
2. `one_sub_pow_expansion (n y) : (1−y)ⁿ = Σ_{J ≤ n} q n J · P_J(1−2y)`, `q n J = (2J+1)·n!²/((n−J)!·(n+J+1)!)`, with `q_pos`, `q_zero : q n 0 = 1/(n+1)`.
   Induction step = the rational identity of A2 (`field_simp; ring`), plus the boundary row `q (n+1) (n+1) = (n+1)/(2(2n+1))·q n n`.
3. `cutoff_arith (a ∈ (0,1]) (n : ℕ) (h : 2 ≤ n·a²) : (n+1)·(1−a)ⁿ < 1` and `(h : 4 ≤ n·a²) : (n+1)·(1−a)ⁿ ≤ 1/2`.
4. `hard_cutoff_nogo (μ z ∈ (0,1]) (ψ ≥ 0, ψ = 0 on [0,μ), 0 < ∫ψ) : ∃ J, 1 ≤ J ∧ J ≤ ⌈2/(zμ²)²⌉ ∧ ∫₀¹ ψ p · P_J(1 − 2zp²) dp < 0`.
5. `hard_cutoff_nogo_even (z ≤ 1/2) : ∃ J even, 2 ≤ J ≤ 2⌈1/(4(zμ²)²)⌉ ∧ … < 0` (with `X^{2n} = Σ e_J P_J`, `e_0 = 1/(2n+1)`).
6. `moment_necessary : (∀ J ≤ n, 0 ≤ N_J z) → ∫ψ ≤ (n+1)·∫ψ(1−zp²)ⁿ`; `linear_zero_max : ψ ≤ κp on [0,p₀] → ∫ψ ≤ κ/2`; `log_forced : 2·ln(1/μ)·∫ψ ≤ ∫ψ/max(p,μ)²`.
7. `nogo_full_scalar` (Theorem N⁺, explicit `z*` and `n`), `nogo_spinning_pp` (Theorem N_s, "∃ z₀ > 0, ∀ z < z₀").

Spinning tiers (same generic lemmas as `cert_sharp_*`, `smeared_pm_nonneg_of_open`, `smeared_pp_nonneg_of_open`, `pole_pm_nonneg_of_open`):
8. `vTier d`, `u0Tier d`, `C d` as in §2; derivative lemma `ν[vTier d] = c_d·p^{d+1}(1−p)⁶`.
9. `cert_tier_pole_pm d`, `cert_tier_ker_pm d`, `cert_tier_ker_pp d`: the Bernstein identities of `phase9_certificates.json` (non-negative integers `c[r][s]`, denominator `den`).
10. Moments: `∫ψ₀ = N₀`, `∫p²ψ₀ = γ₁`, `∫ψ(1−p²) = 1/C₃`, `∫ψ = E[t²]/10` (values in §2.2 and in the JSON).
11. `spin4_kernel_nonneg_tier d`, `scalar_kernel_nonneg_tier d`, and the bounds of §2.3.

## 4. Assumptions, not verified, open

- Physics assumptions are unchanged from Phases 7–8: tree-level dispersion at fixed `u < 0`, positivity of both heavy channels above `M`, convergence of the forward
  rules, and H_IR. None is derived for 4D with graviton loops.
- Lemma H (the scalar hat atom) is taken from the Lean development, as in Phase 8.
- Theorem N_s is proved here only in the form "for all sufficiently small `z`"; no explicit threshold is given. The `(+−)` channel is not needed and not treated.
- With even spins only, the single-mass statement is proved for `m ≥ √2·M`, not for `m = M`.
- No constant in §2 is claimed optimal. Items marked [N] are floating-point statements.
- **The Weak-Gravity `Δ(Q/M)` coefficient cross-check has still not been done.**
