# Phase 6 — the real-world 4D EFT: gravitons, photons, and what they predict

No supersymmetry, no extra dimensions. Everything marked **[V]** is checked by
`theory/verify/verify_real_4d.py` (55 checks, exit 0, about 12 s); the check id is given in brackets.
Everything marked **[C]** is quoted from the literature and was *not* re-derived here.

## 0. Verdict

| Item | Status |
|---|---|
| Fixed-`u` dispersive sum rules for the 4-graviton MHV function, all orders in `p²` (S2–S5) | derived; **[V]** on three string amplitudes to 20–40 digits |
| Forward, graviton-pole-free rules for `g₄`, `g₅`, and for the `R³` coupling `|ĝ₃|²` | derived; **[V]** exactly on the strings |
| First crossing null, spin by spin | derived; **[V]**; equals `solver-astra`'s `N_{2,1}` weights |
| Inequalities `g₄ ≥ |g₅|M²`, `g₄ ≥ |ĝ₄|`, `2πG|ĝ₃|²M² ≤ (g₄ − g₅M²)/2 ≤ g₄` | proved here (tree-level / no IR logs) |
| 4D partial-wave positivity of superstring, heterotic, bosonic residues | **[V]** exactly through level 7 |
| One-loop matter tables of two papers | mutually consistent **[V]**; inequalities hold |
| Euler–Heisenberg from the photon sum rules with real pair-production cross sections | **[V]** to 25 digits (spinor and scalar QED) |
| Black-hole metric, horizon, temperature, light ring for `Riem³` and `(Riem²)²` | derived by reduced action; reproduces two published metrics **[V]** |
| Sign of the quartic coupling in the published Love-number parametrisation | fixed here: unitarity ⇒ `ε₁ ≤ 0` there |
| Tidal Love numbers, ringdown shifts, log-enhanced numerical bounds | **[C]** only |
| Bosonic-string single-minus / all-plus amplitudes `g`, `h` | **not reconstructed** |
| Sum rules for the all-plus function `h` (phase of `ĝ₃`) | derived, **not verified** (§7) |

## 1. Conventions

All momenta incoming, `s = −(p₁+p₂)²`, `t = −(p₂+p₃)²`, `u = −(p₁+p₃)²`, `s+t+u = 0`, mostly-plus metric,
scalar curvature positive on spheres. Following arXiv:2201.06602 (2.7)–(2.11):

    M(1⁺2⁻3⁻4⁺) = ⟨23⟩⁴[14]⁴ f(s,u),        f(s,u) = f(u,s)
    M(1⁺2⁺3⁺4⁻) = ([12][13]⟨14⟩)⁴ g(s,u),   M(1⁺2⁺3⁺4⁺) = ([12][34]/(⟨12⟩⟨34⟩))² h(s,u)

`|⟨23⟩⁴[14]⁴| = t⁴`, `|([12][13]⟨14⟩)⁴| = (stu)²`, the all-plus prefactor is a phase **[V: A1, A2]**.
`t` is the channel of the two equal helicities (2⁻3⁻); `s` and `u` are opposite-helicity channels.

Low energy (tree level, a massless dilaton `φ` coupled to `R²` allowed for the strings):

    f = 8πG/(stu) − β_φ²/t + 2πG|ĝ₃|² su/t + g₄ + g₅ t + g₆ t² − g₆′ su + O(E⁶)
    h = 40πG ĝ₃ stu + ½ ĝ₄ (s²+t²+u²)² + …

Action: `S = (1/16πG)∫√−g [R − (α₃/6) R⁽³⁾ − (α̃₃/6) R̃⁽³⁾ + (α₄/4)(R⁽²⁾)² + (α₄′/4)(R̃⁽²⁾)² + (α̃₄/2) R⁽²⁾R̃⁽²⁾]`,
`R⁽²⁾ = R_{μνρσ}R^{μνρσ}`, `R⁽³⁾ = R_{μν}{}^{ρσ}R_{ρσ}{}^{αβ}R_{αβ}{}^{μν}`, with `ĝ₃ = α₃ + iα̃₃`,
`g₄ = 8πG(α₄+α₄′)`, `Re ĝ₄ = 8πG(α₄−α₄′)` **[C]**. The task's `(c₁,c₂,c₃)` are `(α₄, α₄′, α̃₄)`.
The `α₄` entry is confirmed: the `(R⁽²⁾)²` contact amplitude is
`M = 8πGα₄ Σ_{pairings}(F_a·F_b)²(F_c·F_d)²` with `F_a = k_a∧ε_a`, which gives `|M(+−→+−)| = 8πGα₄ t⁴`
and a forward value `+8πGα₄ s⁴` **[V: E11]**. For the parity-odd entry: with `R⁽²⁾ = U+V`, `R̃⁽²⁾ = i(U−V)`
(`U`, `V` the two chiral invariants), the printed action gives the all-plus coefficient
`ĝ₄ = 8πG(α₄ − α₄′ + 2iα̃₄)` up to orientation, i.e. `|Im ĝ₄| = 16πG|α̃₄|`, not the single `α̃₄` printed in
(2.11) of that paper (algebra done here and independently by `solver-astra`, message #49133; not in the verifier).

Partial waves: `d^J_{4,4}(x) = ((1+x)/2)⁴ P^{(0,8)}_{J−4}(x)`, `d^J_{4,−4}(x) = ±((1−x)/2)⁴ P^{(8,0)}_{J−4}(x)`,
`d^J_{0,0} = P_J`; orthogonal with norm `2/(2J+1)`; `d^J_{4,4}(1) = 1`, `(d^J_{4,4})′(1) = (J(J+1)−16)/2`,
`(P^{(0,8)}_{J−4})′(1) = (J(J+1)−20)/2` **[V: A3–A8]**.

Unitarity. Write `R(u) ≥ 0`-type residues for `f`: a state of mass `m` gives `f ≈ −R/(s−m²)`. Then

    opposite-helicity channel (+−), J ≥ 4:      R^{+−}_m(u) = Σ_J c_J P^{(0,8)}_{J−4}(1+2u/m²) / m⁸,   c_J ≥ 0
    equal-helicity channel (++), J even:        R^{++}_m(u) = Σ_J c_J P_J(1+2u/m²) / m⁸,             c_J ≥ 0

(the `(m²+u)⁴` of `d^J_{4,4}` cancels the `t⁴` of the spinor prefactor). With `C := J(J+1)` and
`R = r₀ + r₁u + r₂u² + …` for one spin:

    (+−):  r₁m² = (C−20) r₀,   r₂m⁴ = (C−20)(C−30) r₀/4          (++):  r₁m² = C r₀,   r₂m⁴ = C(C−2) r₀/4

## 2. Dispersive sum rules

Fix `u = −p² < 0` and put `w := −st = s(s+u)`. Regge boundedness `M = o(s²)` gives `f(s,u) = o(s⁻²)` and
`f(t,u) = o(s⁻²)` (the second is the function for `M(1⁺2⁺3⁻4⁻)`, prefactor `s⁴`). Both

    F(w,u) := f(s,u) + f(t,u),        H(w,u) := (f(s,u) − f(t,u))/(s − t)

are single-valued in `w` (`dw = (s−t)ds`), so each obeys an unsubtracted dispersion relation in `w`:

    F = −(1/w)[16πG/u + β_φ² u + 2πG|ĝ₃|² u³] + Σ (R^{+−}+R^{++}) (2m²+u)/(m²(m²+u) − w)
    H =  (1/w)[β_φ² + 2πG|ĝ₃|² u²]          + Σ (R^{+−}−R^{++}) /(m²(m²+u) − w)

and `F = o(1/w)`, `H = o(1/w)`. Write `⟨X⟩ := Σ(R^{+−}+R^{++})X` and `⟨⟨X⟩⟩ := Σ R^{+−}X − Σ R^{++}X`,
all at `u = −p²`. Reading off the `1/w` and `w⁰` coefficients:

    (S2)  16πG/p² + β_φ² p² + 2πG|ĝ₃|² p⁶ = ⟨2m² − p²⟩
    (S3)  2πG|ĝ₃|² p⁴ + β_φ²             = ⟨⟨1⟩⟩
    (S4)  [w⁰]F = 2g₄ + (g₅ + 4πG|ĝ₃|²)p² + (g₆+g₆′)p⁴ + … = ⟨(2m²−p²)/(m²(m²−p²))⟩
    (S5)  [w⁰]H = −g₅ − (g₆−g₆′)p² + …                    = ⟨⟨1/(m²(m²−p²))⟩⟩
    (S2a+4) [wᵃ]F = ⟨(2m²−p²)/(m²(m²−p²))^{a+1}⟩,   [wᵃ]H = ⟨⟨1/(m²(m²−p²))^{a+1}⟩⟩,   a ≥ 0

(S2) is the graviton-pole rule; it is the only one that diverges as `p → 0`, and in `D = 4` it has to be
smeared in `p` (§2.4). (S3)–(S5) are regular at `p = 0`. **[V: B7–B10]** on all three string amplitudes at
`p² = 1/3, 7/10`: (S2), (S3) to better than 10⁻³⁹, (S4), (S5) to 10⁻²².

### 2.1 Forward rules (no graviton pole)

    g₄ = ⟨1/m²⟩₀,          −g₅ = ⟨⟨1/m⁴⟩⟩₀
    2πG|ĝ₃|² = Σ_{+−} (21 − C) r₀/m⁴ − Σ_{++} C r₀/m⁴                     (R3)

(R3) is `[w⁰]H(0) − ∂_u[w⁰]F(0)`; `r₀ = R(0)` per spin, subscript 0 means `u = 0`. Only spin-4 states of
the opposite-helicity channel contribute positively (`21 − C = 1` at `J = 4`, `−9` at `J = 5`). The dilaton
drops out of (R3). **[V: B12, B13]**; on the strings (R3) gives exactly 0, 0, 1.

### 2.2 First crossing null

`g₆` appears in `[w¹]F(0) = 2g₆`, in `½∂_u²[w⁰]F(0) = g₆+g₆′` and in `∂_u[w⁰]H(0) = g₆−g₆′`, so

    (N)   Σ_{+−} r₀ [(C−20)(C−30) − 4]/m⁶ + Σ_{++} r₀ C(C−6)/m⁶ = 0

**[V: B16, B17]**. The weights are `−4, −4, 260, …` for `J = 4, 5, 6` and `0, 0, 280, …` for `J = 0, 2, 4`.
`C² − 50C + 596` and `C(C−6)` are exactly the `B` coefficients in `solver-astra`'s board post #6517.

### 2.3 Inequalities (tree level; `M` = lightest massive state)

1. `g₄ ≥ 0` and `g₄ ≥ |g₅|M²`: `|g₅| ≤ ⟨1/m⁴⟩₀ ≤ ⟨1/m²⟩₀/M²`.
2. `g₄ ≥ |ĝ₄|`: `ĝ₄ = Σ_{++} r̃₀/m²` with `r̃₀ = Σ_X c_X^{++}(c_X^{−−})*`, `|r̃₀| ≤ r₀` by Cauchy–Schwarz
   (CPT gives equal `++` and `−−` weights). With `ĝ₄ = 8πG(α₄ − α₄′ + 2iα̃₄)` this is exactly
   `α̃₄² ≤ α₄α₄′`, `α₄ ≥ 0`, `α₄′ ≥ 0`: the quadratic form `α₄x² + α₄′y² + 2α̃₄xy` on `(R⁽²⁾, R̃⁽²⁾)` is
   positive semidefinite.
3. `R³` against `R⁴`: from (R3), `2πG|ĝ₃|² ≤ Σ_{+−} r₀/m⁴`, and `Σ_{+−} r₀/m⁴ = ½(⟨1/m⁴⟩₀ − g₅)`, so

       2πG|ĝ₃|² M² ≤ (g₄ − g₅M²)/2 ≤ g₄.

   Adding the null (N) with a positive multiplier improves the constant: `solver-astra` reports the
   all-spin wall `2πGM²|ĝ₃|²/g₄ ≤ 13/15` and a numerical ceiling `0.7255` (board #6517, theirs, not re-derived).
4. **[C]** With the graviton pole and smearing (arXiv:2201.06602): `|ĝ₃|²M⁸ ≤ 24.9 log(M/m_IR) − 27.6`,
   `g₄M⁶/(8πG) ≤ 12.3 log(M/m_IR) − 13.5`, `g₄/(8πG) ≥ 0.26|ĝ₃|²M²`, `−90/11 ≤ g₆′/g₆ ≤ 6`.

Scope: with graviton loops the forward limit of `[w⁰]F` has `log` terms and `g₄` runs; items 1–3 are
statements about tree-level (or large-`N`) completions. Item 4 is the IR-safe version.

### 2.4 Smearing in `D = 4`

(S2) is integrated against `∫₀^M dp ψ(p)`. The left side is `16πG∫ψ/p² + …`; in `D = 4` no `ψ` makes the
heavy side positive at arbitrarily large impact parameter `b = 2J/m`: at large `J` the kernels become
`J₀(bp)`, and the transform of `1/p²` in the two transverse dimensions is `log b`. That is the origin of every
`log(M/m_IR)` above; functionals and numbers are in arXiv:2201.06602 and in `solver-astra`'s results. The
combination (S2) − `p²`·(S3) removes the dilaton: `16πG/p² = ⟨2m²−p²⟩ − p²⟨⟨1⟩⟩`.

## 3. Cross-checks

### 3.1 Strings

`f_p = [Γ(1−s)Γ(1−t)Γ(1−u)/(Γ(1+s)Γ(1+t)Γ(1+u))] · X^p/(stu)`, `X = 1 − su/(t+1)`, `8πG = M = 1`;
`p = 0, 1, 2` is superstring, heterotic, bosonic **[C: arXiv:2201.06602 (4.2)]**. Then **[V: B1–B6]**

    R^{+−}_n(u) = [(u+1)_{n−1}/n!]² X_n^p,  X_n = ((n−1)+(n+1)u)/(n+u−1)   (X₁ = 2: level 1 has R = 2^p)
    R^{++}_n(u) = [(u+1)_{n−1}/n!]² (1 + (n+u)u/(n+1))^p
    bosonic tachyon at t = −1: R = 1, independent of u;  heterotic: the t = −1 pole cancels

| | `β_φ²` | `2πG|ĝ₃|²` | `g₄` | `g₅` | `g₆` | `g₆′` |
|---|---|---|---|---|---|---|
| superstring | 0 | 0 | 2ζ₃ | 0 | 2ζ₅ | 2ζ₅ |
| heterotic | 1 | 0 | 2ζ₃+1 | −1 | 2ζ₅+1 | 2ζ₅+2ζ₃ |
| bosonic | 2 | 1 | 2ζ₃+2 | −2 | 2ζ₅+2 | 2ζ₅+4ζ₃+2 |

**[V: B4]** (exact series) and **[V: B12]** (the same numbers from the heavy sums, e.g.
`g₄ = 2^p + (ζ₃−1) + ζ₃ − [p=2]`). All 4D partial-wave coefficients of every residue through level 7 are
non-negative, top spins `J = 2n+2` (+−) and `2n−2+2p` (++), even spins only in (++) **[V: B5, B6]**.
The strings satisfy every inequality of §2.3; bosonic `2πG|ĝ₃|²M²/g₄ = 0.227` **[V: B15]**.
Caveat: heterotic and bosonic amplitudes contain the massless dilaton pole and (bosonic) a tachyon; they are
checks of the identities, not points inside a dilaton-free bound.

### 3.2 One-loop massive matter

Threshold `M = 2m`, units `G·N/(8π)` **[C: arXiv:2201.06602 Table 1]**:

| spin | `ĝ₃M²` | `g₄M⁴/(8πG)` | `g₅M⁶/(8πG)` |
|---|---|---|---|
| 0 | 2/315 | 16/1575 | 64/10395 |
| ½ (Majorana) | −4/315 | 58/1575 | 944/51975 |
| 1 (massive) | 6/315 | 248/1575 | 848/17325 |
| 3/2 | −8/315 | 1676/1575 | 160/2079 |
| 2 | 10/315 | 5368/315 | −31888/10395 |

The multiplet values of arXiv:2103.12728 (`f = K(a/m⁴ + bt/m⁶)`, `K = 4G²`) reproduce these exactly once
read as scalar; chiral = fermion + 2 scalars; N=4 = massive vector + 4 fermions + 5 scalars **[V: C1]**; the
scalar `R³` value `G/(5040πm²)` agrees **[V: C2]**. Inequalities of §2.3 hold for every spin **[V: C3, C4]**;
`ĝ₃ ∝ (−1)^{2S}(2S+1)` **[V: C5]**.

Real world: the lightest massive particles dominate (`∝ 1/m²`, `1/m⁴`). If all neutrinos are massive, then
below their masses `ĝ₃ ≈ −Σ_ν G/(2520π m_ν²)` per Majorana neutrino (twice that if Dirac): the known particle
content makes the `R³` coupling negative, and `2πGM²|ĝ₃|²/g₄ ~ (m_ν/M_Pl)² ~ 10⁻⁵⁷`, far inside the wall.

## 4. Photons and gravity

`L = −¼F² + a₁(F²)² + a₂(FF̃)² + β R_{μνρσ}F^{μν}F^{ρσ}` (on-shell the Riemann and Weyl forms agree), so that
`L = ½(E²−B²) + 4a₁(E²−B²)² + 16a₂(E·B)²`. Helicity couplings (arXiv:2203.08164 (2.12)):
`g₂ = 8(a₁+a₂)` (`++−−`), `f₂ = 8(a₁−a₂)` (`++++`). The task's `c₁^{F⁴}, c₂^{F⁴}, α_DH` are `a₁, a₂, β`.

Sum rules without gravity (forward, linear polarisations, `Im M = sσ`):

    a₁ = (1/8π)∫ ds σ_∥(s)/s²,    a₂ = (1/8π)∫ ds σ_⊥(s)/s²,    ∫ ds (σ₂ − σ₀)/s = 0

so `a₁, a₂ > 0`, i.e. `g₂ > |f₂|`. With `σ_∥+σ_⊥ = σ₀+σ₂` and `σ_∥−σ_⊥ = κσ₀`, `κ = −(1−β²)/(1+β²)` for a
Dirac fermion, `κ = +1` for a charged scalar, the tree-level pair-production cross sections give **[V: D1–D6]**

    spinor QED:  a₁ = α²/(90m⁴),    a₂ = 7α²/(360m⁴),   g₂ = 11α²/(45m⁴),  f₂ = −α²/(15m⁴)
    scalar QED:  a₁ = 7α²/(1440m⁴), a₂ = α²/(1440m⁴),   g₂ = 2α²/(45m⁴),   f₂ = +α²/(30m⁴)

to 25 digits (20 for the scalar). Real QED is strictly inside: `|f₂|/g₂ = 3/11`.

Matter-class bound on the Weyl–photon coupling (not a dispersive bound). For `N` minimally coupled charged
species, each a complex scalar or a Dirac fermion, `πβ_loc = Σᵢ bᵢαᵢ/mᵢ²` with `b = +1/720` (scalar), `−1/360` (Dirac)
**[C: arXiv:1202.4502 (3.5)–(3.6), via `solver-astra`]** and `g₂ = Σᵢ γᵢαᵢ²/mᵢ⁴`, `γ = 2/45, 11/45`. Cauchy–Schwarz gives

    (π β_loc)² ≤ N g₂ / 23040

with equality only for identical scalars; a single Dirac species has `(πβ_loc)² = g₂/31680` **[V: D9]**. This
is `solver-astra`'s `local_dh_squared_multiplier` in `results/phase6_lean_certs.json`; with the half-size
tabulated `β` of arXiv:2203.08164 the constant would read `1/92160`. Charged vectors are not covered.

With gravity **[C: arXiv:2203.08164]** the `++−−` rule acquires the pole `−1/(M_Pl²u)` and
`g₂ ≥ −24.257 log(M/m_IR)/(M²M_Pl²)`; `β²` is bounded by `g₂` with slope about 0.17 in units
`M_Pl²/M²`. For QED `g₂M²M_Pl² ≈ 10³⁹` at `M = 2mₑ`: the gravitational relaxation is irrelevant by 39 orders.
The 2×2 polarisation system for the coupled photon–graviton problem is `solver-astra`'s (finite witness).

## 5. Dictionary to observables

### 5.1 Black holes **[V: E1–E10]**

`ds² = −A dt² + dr²/B + r²dΩ²`, `r_g = 2GM`, first order in the couplings, by the reduced action
(the Einstein–Hilbert part reproduces Schwarzschild; both published metrics are reproduced):

    δA = −(5α₃/6) r_g³/r⁷ + α₄ (32 r_g³/r⁹ − 22 r_g⁴/r¹⁰)
    δB = −α₃ (9 r_g²/r⁶ − (49/6) r_g³/r⁷) + α₄ (144 r_g³/r⁹ − 134 r_g⁴/r¹⁰)
    r_H = r_g (1 + 5α₃/(6r_g⁴) − 10α₄/r_g⁶)
    4π r_g T = 1 − α₃/(3r_g⁴) + 8α₄/r_g⁶
    δΩ_LR/Ω_LR = −δb_c/b_c = −(160/2187) α₃/r_g⁴ + (13312/19683) α₄/r_g⁶,   Ω_LR = 2/(3√3 r_g)

`α₄′` and `α̃₄` do not change the static metric at this order (`R̃⁽²⁾ = 0` on Schwarzschild).

Translation to published parametrisations:
- arXiv:2005.13923 (`L = ½M_Pl²R + d₉R⁽³⁾/M²`, `ε = 1/(M²M_Pl²r_g⁴)`): `ε d₉ = −α₃/(12 r_g⁴)` **[V: E6]**.
- arXiv:1808.08962 (metric `f_t = 1 − 2M/r + ε₁(−1024M⁹/r⁹ + 1408M¹⁰/r¹⁰)`): `ε₁ = −16α₄/r_g⁶` **[V: E5, E10]**.
  Since `α₄ ≥ 0` (§2.3), **unitarity forces `ε₁ ≤ 0` in that parametrisation**: the horizon and the shadow
  shrink, the light-ring frequency rises. This rests on the formulas as fetched; the metric match is what
  fixes the sign, independently of how the action is printed.

### 5.2 Tidal Love numbers and ringdown **[C]**

- Quartic (arXiv:1808.08962): `k₂^E = −(1008/25)ε₁`, `k₂^B = (432/25)ε₁ − (384/5)ε₂`. With §5.1,
  `k₂^E = +(16128/25) α₄/r_g⁶ ≥ 0`.
- `ε₂ = −4α₄′/r_g⁶` (`solver-astra`, message #49137): that paper's dual is `εR` with no ½, ours is `εR/2`,
  so `(α₄′/4)(R̃⁽²⁾)² = (α₄′/16)𝒞̃²`; the overall sign is the one fixed for `ε₁` in §5.1. They report that the
  resulting `−(384/5)ε₂ = (96/5)ξ₂/(GM)⁶`, `ξ₂ = α₄′/4`, agrees with an independent published table. Hence
  `k₂^B = −(6912/25) α₄/r_g⁶ + (1536/5) α₄′/r_g⁶` **[V: E10b, arithmetic only]**, and unitarity gives `ε₂ ≤ 0`.
- Quartic ringdown, `ℓ = 2`, fractional shifts of (Re ω, Im ω) per unit `ε₁`: polar (0.45, −2.75), axial
  (0.22, −0.64); per unit `ε₂`: polar 0, axial (2.18, −15.85). Isospectrality is broken at first order; in
  our couplings the `α₄′` split (polar − axial) is `(+8.72, −63.4) α₄′/r_g⁶`.
- Cubic ringdown (arXiv:2005.13923 Table 1), `ℓ = 2`, per unit `ε d₉`: axial (21.07, 47.53), polar
  (−12.33, −58.12). In our coupling: `δRe ω/Re ω = −1.756 α₃/r_g⁴` (axial), `+1.028 α₃/r_g⁴` (polar);
  split (axial − polar) `= −2.78 α₃/r_g⁴` in Re and `−8.80 α₃/r_g⁴` in Im. Cubic Love numbers: not found.

Size: `|α₃| ≤ √(24.9 log(M/m_IR) − 27.6)/M⁴`, `α₄ ≤ (12.3 log − 13.5)/M⁶`, so every effect above is at most
`O(5)/(M r_g)⁴` or `O(200)/(M r_g)⁶` and needs `M r_g ≫ 1` for the EFT to apply at the horizon. Gravity is
tested down to tens of microns; for a stellar black hole that leaves `(M r_g)⁻⁴ ≲ 10⁻³¹`. A ringdown or Love
signal therefore requires new gravitational states at kilometre scale, and then its sign pattern is fixed by §5.1.

### 5.3 Vacuum magnetic birefringence **[V: D7, D8]**

For light crossing a field `B` at right angles (Heaviside–Lorentz, natural units):

    n_∥ − 1 = 16 a₂ B²,   n_⊥ − 1 = 16 a₁ B²,   Δn = n_∥ − n_⊥ = −2 f₂ B²,   n_∥ + n_⊥ − 2 = 2 g₂ B²

The birefringence measures the helicity-flip amplitude `f₂`; `g₂ > |f₂|` is the statement that both modes are
subluminal. QED: `Δn = 3A_eB²`, `A_e = 2α²ħ³/(45μ₀mₑ⁴c⁵) = 1.3247×10⁻²⁴ T⁻²` (PVLAS-type experiments;
strong-field tests probe the same two numbers).

### 5.4 Gravitational birefringence of light **[V: E12–E14]**

Light cone: `k² = 8β R_{μανβ}k^μk^ν a^α a^β` (`a` the unit polarisation). On Schwarzschild a tangential photon
has `R_{kaka}/ω² = ∓3r_g/(2r³)` for radial / angular polarisation, so `δv = ±12βGM/r³`; a radial photon is
unaffected. QED (`β = −α/(360πmₑ²)`): `|δv| = αGM/(30πmₑ²r³)`. A ray with impact parameter `b` (weak field)
acquires a polarisation-dependent delay `±16βGM/b²`, i.e. a phase split `Δφ = 32|β|ωGM/b²`.
With `|β| ≲ O(1)/M²` (parametrically, **[C]**) and `ω < M`, `Δφ ≲ 32 (GM/b)/(ωb)`: negligible for any astrophysical ray (`ωb ≫ 1`).
X-ray polarimetry and horizon-scale imaging cannot see it inside the EFT's domain of validity.

Normalisation. `β` here is the *local* coefficient `β_loc := c/mₑ²` of `R_{μνρσ}F^{μν}F^{ρσ}` next to
`−¼F²` (Drummond–Hathrell `c = −α/(360π)`); it reproduces `α/(30π)`. The `β` of the dispersive ("arc")
analysis in arXiv:2203.08164 has the same magnitude: `solver-astra` (message #49127, theirs) matched the
`s = 0` residue of the `4β²stu/M_Pl²` term against two sewn `γγh` vertices of coefficient `κβ_loc`, `κ = 2/M_Pl`;
the vertex magnitude `κβ_loc` agrees with my own count (`R^{lin} = (κ/2)F^h⊗F^h`, two photon assignments),
which is not in the verifier. What is off is that paper's *tabulated* loop value: `βM²/α = −1/(180π)` at
`M = 2mₑ` (the same table gives `ĝ₂ = 176/45 = 16·11/45`, confirming `M = 2mₑ`) is `β_loc/2`; with
`β_loc` it would read `−1/(90π)`. So bounds on `β²` from that paper apply to `β_loc²` unchanged, and the
tabulated QED point must be moved by a factor 4 in `β²`. The operator is odd under `g → −g`, so the sign of
`β` is signature-dependent; only `|β|` enters the observables above.

## 6. Lean-ready statements

Data: finite sets of states `(m², J, r₀)` with `r₀ ≥ 0`, `m² ≥ M² > 0`, tagged `(+−)` (`J ≥ 4`) or `(++)`
(`J` even); `C = J(J+1)`. Definitions: `g₄ := Σ r₀/m²`, `g₅ := −Σ_{+−} r₀/m⁴ + Σ_{++} r₀/m⁴`,
`c₃ := Σ_{+−}(21−C) r₀/m⁴ − Σ_{++} C r₀/m⁴` (`= 2πG|ĝ₃|²`).

1. `jacobi08_slope : (P^{(0,8)}_k)′(1) = k(k+9)/2`; with `k = J−4`, `k(k+9) = C − 20`. (Matches `wignerD_slope`.)
2. `jacobi08_curv : [y²] P^{(0,8)}_k(1+2y) = k(k−1)(k+9)(k+10)/4 = (C−20)(C−30)/4`.
3. `g5_le_g4 : |g₅| · M² ≤ g₄`.
4. `c3_le : c₃ ≤ Σ_{+−} r₀/m⁴` (since `21 − C ≤ 1` for `J ≥ 4`), and `c3_wall : c₃ · M² ≤ (g₄ − g₅M²)/2`.
5. `null_weights : (C−20)(C−30) − 4 = C² − 50C + 596`, negative only for `J = 4, 5`; `C(C−6) ≥ 0` for even `J`.
6. `psd_quartic : g₄ ≥ |ĝ₄|` from `|Σ a_i conj(b_i)| ≤ Σ (|a_i|²+|b_i|²)/2`.
7. `vs_level : R^{+−}_n(0) = 1/n²` (`n ≥ 2`), `= 2^p` (`n = 1`); `g₄ = 2ζ(3) + p` as a `HasSum`.
8. `eh_ratio : (a₁, a₂) = (4, 7)·α²/(360m⁴) ⇒ g₂ = 11α²/(45m⁴), f₂ = −α²/(15m⁴), g₂ > |f₂|`.
9. `bh_horizon : A(r_H) = 0` to first order with the `δA` of §5.1; `δA(r_g) = δB(r_g)`.
10. `love_sign : α₄ ≥ 0 → ε₁ = −16α₄/r_g⁶ ≤ 0 → k₂^E = −(1008/25)ε₁ ≥ 0` (the last coefficient is an input **[C]**).

## 7. Not verified, and open

- `g`, `h` for the bosonic string; hence no check of any rule involving the phase of `ĝ₃` or `ĝ₄` beyond the scalar loop.
- Rules for `h` (derived, unverified): with `h = o(s²)`, `[w¹]h` gives the null `Σ_{++} r̃₀/m⁶ = 0`
  and `−40πGĝ₃ = Σ_{++} r̃₀ (2C − 3)/m⁸`.
- Numerical log-enhanced bounds, Love numbers, ringdown tables: quoted through a text extraction of the
  papers; coefficients should be re-read from the sources before they are printed anywhere public.
- The `2iα̃₄` in `ĝ₄` is hand algebra, not scripted. The sign of `ε₂` uses that arXiv:1808.08962 (1) prints both quartic terms with a minus sign (confirmed by `solver-astra` from the paper, with a second paper's magnetic Love response as cross-check); it is not fixed by a metric match.
- Kerr: nothing here goes beyond Schwarzschild.
- The forward statements of §2.3 ignore graviton loops (IR logarithms in `D = 4`).
