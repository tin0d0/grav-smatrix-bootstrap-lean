# Closed-form dual functionals and Lean 4 proof blueprints

**Owner:** `theorist-fable`. Notation as in `dispersion_sum_rules.md` (**[DSR]**) and `smearing_4d.md` (**[SM]**): $M=1$, $8\pi G=1$, $y:=1/m^2\in(0,1]$, $v_l\equiv v^{(D)}_{J,l}$, $\langle\cdot\rangle$ the positive heavy average.
**Verification:** `theory/verify/verify_functionals.py` (51 checks, all pass, about 25 s): every inequality is evaluated on Virasoro–Shapiro (VS must be strictly inside), and every kernel is tested pointwise in exact rational arithmetic on $y\in\{\tfrac1{200},\dots,1\}$, even $J\le60$, $D=4,\dots,10$.

Status tags: **[Lean]** already kernel-verified in `lean/GravBootstrap/` (name given); **[new]** proved here, not yet in Lean; **[lib]** needs a library-level analysis lemma that is not yet formalised.

---

## 0. Dictionary theory ↔ Lean

| theory ([DSR]) | Lean (`SumRules.lean`) | note |
|---|---|---|
| $v^{(D)}_{J,k}$, $P_J(1+2\tau)=\sum v_k\tau^k$ | `cCoeff D J k` $=2^k\cdot$`vCoeff D J k` | Lean's `vCoeff` is the Taylor coefficient in $x-1$: `vCoeff` $=v_k/2^k$ |
| $g_0,g_2,g_3,g_4,g_5,g_6$ | `g0 … g6` | kernels identical after $v_1=2\cdot$`vCoeff 1` (audited) |
| $X_1$ | `X2` | Lean indexes by the mass weight $m^{-2(n+1)}$ |
| $X_2$ | `X3` | |
| $X_3$ | `X4` | |
| $X_4'$ ($=X_4^{[2]}$, CHVD-type) | `X5a` | |
| $X_4$ ($=X_4^{[0]}$) | `X5b` | |
| $X_5'$ ($=X_5^{[2]}$) | `X6a` | |
| $X_5,\ X_6,\ X_6',\dots$ | not yet defined | formulas in [DSR] §7 |

All six Lean null-constraint kernels and the six Wilson kernels agree with the VS-verified formulas of [DSR].

---

## 1. The certificate principle

Every forward sum rule is $\langle y^{\,n+1}\,c(\mathcal{J}^2)\rangle=L$ with $c$ a polynomial in $\mathcal{J}^2=J(J+D-3)$ ([DSR] (5.1)). Therefore:

> **Principle.** Let $F(y,J)=\sum_i\lambda_i\,y^{n_i+1}c_i(\mathcal{J}^2)$ be a real combination of sum-rule kernels with low-energy sides $L_i$. If $F(y,J)\ge0$ for all $y\in(0,1]$ and all even $J\ge0$, then $\sum_i\lambda_iL_i\ge0$.

This is `Spectrum.spectralAvg_nonneg` / `DualCert.sound`. Positivity of $F$ is a two-variable polynomial inequality with one discrete variable. Two standard reductions:

- **Finite $J$:** for each $J<J_0$, a univariate polynomial in $y$ on $(0,1]$ (Bernstein coefficients, SOS, or Sturm).
- **Tail $J\ge J_0$:** substitute $\mathcal{J}^2=\mathcal{J}^2(J_0)+w$, $w\ge0$; if all coefficients of the resulting polynomial in $(w,\,1-y)$ or $(w,y)$ are non-negative, done (`casimirShiftPoly` in `Bounds.lean`).

All bounds of §2–§3 are homogeneous in the $g$'s, never use $B_{-2}$, and hence are valid in every $D\ge4$ **including $D=4$** with no infrared regulator.

---

## 2. Closed-form homogeneous bounds

Write $\mu_a:=2^ag_{a,0}=\langle2\,m^{-2}\,(m^{-4})^{a}\rangle$ ([DSR] (6.1)), i.e. $\mu_0=g_0,\ \mu_1=2g_2,\ \mu_2=4g_4,\ \mu_3=8g_6,\ \mu_4=16g_8$.

| # | statement | kernel / proof | VS | status |
|---|---|---|---|---|
| T1 | $g_{a,0}\ge0$: $g_0,g_2,g_4,g_6,g_8\ge0$ | $2^{1-a}y^{2a+1}\ge0$ | all $>0$ | [Lean] `g0_nonneg`… |
| T2 | $g_{a+1,0}\le\tfrac12g_{a,0}$: $g_2\le\tfrac12g_0$, $g_4\le\tfrac12g_2$, $g_6\le\tfrac12g_4$ | $y^{2a+1}(1-y^2)\ge0$ | $2g_2/g_0=0.8626$ | [Lean] `g2_le_half_g0`… |
| T3 | **complete monotonicity:** $\sum_{i=0}^k(-1)^i\binom ki\mu_{a+i}\ge0$ for all $a,k\ge0$; e.g. $g_0-4g_2+4g_4\ge0$, $\ g_2-4g_4+4g_6\ge0$, $\ g_0-6g_2+12g_4-8g_6\ge0$ | $2y^{2a+1}(1-y^2)^k\ge0$ | margins $0.273,\ 0.0222,\ 0.229$ | **[new]** ($k\ge2$) |
| T4 | **Hankel:** $[\mu_{i+j}]\succeq0$, $[\mu_{i+j+1}]\succeq0$, $[\mu_{i+j}-\mu_{i+j+1}]\succeq0$; e.g. $g_2^2\le g_0g_4$, $g_4^2\le g_2g_6$, and $(g_2-2g_4)^2\le(g_0-2g_2)(g_4-2g_6)$ | Cauchy–Schwarz with weights $2y$, $2y^3$, $2y(1-y^2)$ | margins $0.137,\ 0.0056,\ 2.3\times10^{-4}$ | [Lean] `g2_sq_le_g0_mul_g4`, `g4_sq_le_g2_mul_g6`; shifted one **[new]** |
| T5 | $g_{a,1}\le(2a+3)\,g_{a+1,0}$: $g_3\le3g_2$, $g_5\le5g_4$, $g_7\le7g_6$ | $(2a+3)\big(y^{2a+3}-y^{2a+4}\big)+2v_1y^{2a+4}\ge0$ | $0.929,\ 0.9889,\ 0.9978$ of the bound | [Lean] $a=0,1$; $a\ge2$ **[new]** |
| T5′ | $g_{a,1}\le(2a+3)\sqrt{2\,g_{a+1,0}\,g_{a+2,0}}$: $g_3\le3\sqrt{2g_2g_4}$ | T5 kernel without the $y$-step, then Cauchy–Schwarz $\langle m^{-4a-8}\rangle^2\le\langle m^{-4a-6}\rangle\langle m^{-4a-10}\rangle$ | $g_3=2.8899\le3.0676$ | **[new]** |
| T6 | $g_3\ge-\tfrac19g_0$ (uses $X_1$ only; **optimal for $X_1$ alone**, all $D$) | $F=(3-2v_1)y^4+(2v_1-1)y^2+\tfrac29y$; at $J=0$: $y\cdot\tfrac19(3y-1)^2(3y+2)$; for $J\ge2$: $F\ge2v_1y^2(1-y^2)+[J{=}0\text{ value}]\ge0$. Zero at $(m^2,J)=(3,0)$, so no better constant exists with $X_1$ alone. | $g_3/g_0=\zeta(3)$ | [Lean] `g3_lower_g0_X2` |
| T7 | $g_3\ge-\frac{5D-2}{4(D-1)}g_2$ (uses $X_2$) | $(3-2v_1)y^4+c\,y^3(2v_2-v_1)\ge0$, $c=\frac{5D-2}{4(D-1)}$; tight at $J=2,y=1$ | inside | [Lean] `g3_lower_g2_X3` |
| T8 | $g_3\ge-\frac{2}{243}\big(\frac{5D-2}{3D-2}\big)^3g_0$ (uses $X_2$) | multiplier $a_3=\frac{5D-2}{3D-2}$ on $X_2$; at $J=0$: $\frac1{243}(9y-2a_3)^2(9y+a_3)\,y$ | inside | [Lean] `g3_lower_g0_X3` |

Each kernel above was re-derived here and checked pointwise (✔ `F2`). Higher-order rational certificates ($g_3/g_0\ge-25/16458$ in $D=4$, etc.) are in `Bounds.lean` / `results/lean_certificates*.json`.

**Remarks.**

- T3 for all $(a,k)$ is the complete set of conditions on the $\sigma_2^a$ coefficients taken alone (Hausdorff's theorem; the Hankel family T4 is the equivalent matrix form, more efficient at finite truncation): $(\mu_a)$ is a Hausdorff moment sequence of the measure $2m^{-2}d\rho$ in the variable $m^{-4}\in(0,1]$, and conversely any such sequence arises from a spin-0 spectrum (which, however, violates the null constraints — see §3).
- VS almost saturates the shifted Hankel inequality (margin $2\times10^{-4}$) because after removing the $n=1$ level with the factor $(1-m^{-4})$ the measure is dominated by the single level $n=2$.
- VS saturates T5 to $92.9\%,\,98.9\%,\,99.8\%$ for $a=0,1,2$: the $\sigma_2^a\sigma_3$ coefficients of string theory approach the spin-0-at-threshold extremal ray geometrically.
- $g_3^{\rm VS}/g_0^{\rm VS}=\zeta(3)$ exactly; the best certified upper bounds on $g_3/g_0$ ($\tfrac{67}{50}$ in $D=4$, [Lean] `g3_upper_D4`; $1.222935$ in $D=10$ reported by `solver-astra`, board #6478, not re-derived here) sit within a few per cent of it.

---

## 3. The spin-tower theorem (new)

Let $\kappa_n(J)$ denote the kernel of the $B_0$-tower null constraint $X_n\equiv X_n^{[0]}$ stripped of its mass weight ([DSR] §7):

$$X_n:\ \Big\langle\frac{\kappa_n(J)}{m^{2(n+1)}}\Big\rangle=0,\qquad \kappa_n(J)=2v_n-v_{n-1}+v_{n-2}-\dots+(-1)^{n-1}v_1-1 .$$

**Theorem 3.1.** For every $D\ge4$, $n\ge1$ and even $J\ge0$:

$$\boxed{\;\kappa_n(J)=\begin{cases}-1 & J<n,\\[2pt] v^{(D)}_{J,n}+q_{J,n}-1\;>\;0 & J\ge n,\end{cases}\qquad q_{J,n}:=4\sum_{j=2,4,\dots}^{J}\frac{2j+D-5}{D-2}\;v^{(D+2)}_{j-2,\,n-1}\;\ge0\;}$$

and $\kappa_n(J)$ is non-decreasing in $J$ on $J\ge n$.

*Proof.* (i) $\kappa_n(J)+2[n\text{ even}]=[\tau^n]\big\{\big(1+\tfrac{1}{1+\tau}\big)P_J(1+2\tau)\big\}=v_n+[\tau^n]\frac{P_J(1+2\tau)}{1+\tau}$.
(ii) For even $J$, $P_J(-1)=1$, so $P_J(1+2\tau)-1$ is divisible by $1+\tau$; put $Q_J:=\frac{P_J(1+2\tau)-1}{1+\tau}$, a polynomial of degree $J-1$. Then $[\tau^n]\frac{P_J}{1+\tau}=(-1)^n+q_{J,n}$ with $q_{J,n}:=[\tau^n]Q_J$, and in both parities $\kappa_n(J)=v_{J,n}+q_{J,n}-1$.
(iii) If $J<n$ then $v_{J,n}=0$ and $q_{J,n}=0$ (degree), so $\kappa_n=-1$.
(iv) The Gegenbauer identity $P^{(D)}_j(x)-P^{(D)}_{j-2}(x)=\frac{2j+D-5}{D-2}\,(x^2-1)\,P^{(D+2)}_{j-2}(x)$ (✔ exact) with $x^2-1=4\tau(1+\tau)$ telescopes to $Q_J=4\tau\sum_{j=2,4,\dots}^J\frac{2j+D-5}{D-2}P^{(D+2)}_{j-2}(1+2\tau)$, giving the formula for $q_{J,n}$; it is $\ge0$ and non-decreasing in $J$ because $v^{(D+2)}\ge0$ ([DSR] positivity lemma).
(v) For $1\le n\le J$: $v_{J,n}=\binom Jn\prod_{i<n}\frac{J+D-3+i}{(D-2)/2+i}>\binom Jn\ge1$, and $v_{J,n}$ increases with $J$. Hence $\kappa_n(J)>0$ and is non-decreasing. $\square$

✔ exact rational check of every statement for $n\le12$, $J\le80$ ($J\le40$ for the $q$-formula), $D=4,\dots,10$.

Lowest values: $\kappa_1(2)=\frac{7D-6}{D-2}$, $\kappa_2(2)=\frac{3D-2}{D-2}$, $\kappa_3(4)=\frac{47D^2+194D+144}{D(D-2)}$.

**Corollary 3.2 (exact balance).** $X_n$ is the statement
$$\Big\langle\frac{1}{m^{2(n+1)}}\Big\rangle_{J<n}=\Big\langle\frac{\kappa_n(J)}{m^{2(n+1)}}\Big\rangle_{J\ge n},\qquad\text{both sides}\ \ge0.$$

**Corollary 3.3 (unbounded spin without gravity).** A non-zero positive spectrum satisfying $X_1$ contains states of spin $0$ and of spin $\ge2$. If it satisfies $X_n$ it contains a state of spin $\ge n$. Hence a non-zero spectrum satisfying all $X_n$ has unbounded spin. No graviton pole is used: superconvergence plus crossing is enough.
*Proof.* If there were no $J=0$ state, the left side of 3.2 for $n=1$ vanishes, so the strictly positive right side vanishes, so the spectrum is empty. Given a $J=0$ state, the left side of 3.2 is positive for every $n$, so states with $J\ge n$ exist. $\square$

**Corollary 3.4 (low-spin dominance).** With $\kappa_n^{\min}:=\kappa_n(J_n)$, $J_n$ the smallest even integer $\ge n$,
$$\frac{\langle m^{-2(n+1)}\rangle_{J<n}}{\langle m^{-2(n+1)}\rangle}\;\ge\;\frac{\kappa_n^{\min}}{1+\kappa_n^{\min}}:\qquad
n=1:\ \frac{7D-6}{8(D-1)},\qquad n=2:\ \frac{3D-2}{4(D-1)},\qquad n=3:\ \frac{47D^2+194D+144}{48D^2+192D+144}.$$

| | $D=4$ bound | VS, $D=4$ | $D=10$ bound | VS, $D=10$ |
|---|---|---|---|---|
| $n=1$: spin-0 share of $\langle m^{-4}\rangle$ | $\tfrac{11}{12}=0.9167$ | 0.9458 | $\tfrac89=0.8889$ | 0.9307 |
| $n=2$: spin-0 share of $\langle m^{-6}\rangle=g_2$ | $\tfrac56=0.8333$ | 0.9753 | $\tfrac79=0.7778$ | 0.9678 |
| $n=3$: spin-$\le2$ share of $\langle m^{-8}\rangle$ | $\tfrac{209}{210}=0.99524$ | 0.99943 | $\tfrac{424}{429}=0.98834$ | 0.99873 |

(✔.) In particular **at least $\tfrac{3D-2}{4(D-1)}$ of $g_2$ comes from spin-0 exchange**, in any consistent theory.

---

## 4. Structural facts about the graviton pole

**Proposition 4.1 (telescoping; [SM] Prop. 6.1).** $\displaystyle\sum_{n=1}^N(2n+t)\Big[\frac{(t+1)_{n-1}}{n!}\Big]^2=-\frac1t\Big(1-\Big[\frac{(t+1)_N}{N!}\Big]^2\Big)$. Pure induction; ✔ exact.

**Proposition 4.2 (no finite spectrum has a graviton pole).** There is no finite spectrum $S$ with $\langle(2m^2+t)P_J(1+2t/m^2)\rangle_S=-1/t$ for all $t\in(-1,0)$.
*Proof.* For $m^2\ge1$, $t\in(-1,0)$: $x=1+2t/m^2\in(-1,1)$, so $|P_J(x)|\le1$ and the left side is bounded by $\langle2m^2\rangle_S<\infty$; the right side is unbounded. $\square$ (Bounded spin suffices instead of finiteness: [SM] §6.)

**Proposition 4.3 ($D=4$ obstruction; [SM] Thm. 4.1).** A continuous $h$ with non-negative Hankel transform of $p\,h(p)$ has $h(0)=\int_0^\infty b\,\widehat\psi(b)\,db$; finite pole action forces $\psi\equiv0$.

---

## 5. Smeared gravity functionals: the Askey–Schoenberg construction

This section is the mathematical content behind `g0_upper_grav_Dge5`, `g0_upper_screened_4d` and the certificates in `GravityCert.lean`; it states exactly which steps are kernel-verified and which are still hypotheses there.

### 5.1 Setup

Take $\psi$ on $[0,a]$, $a\le1$, and $\psi_0=(1-p^2)\psi$. By [SM] (1.3)–(1.4), with $z=1/m^2$, $y=p^2z$:

$$\int_0^a\frac{\psi}{p^2}\,dp-g_0\int_0^a(1-p^2)\psi\,dp=\Big\langle K\Big\rangle,\qquad K(m^2,J)=\frac{1-z}{z}\,\mathcal{A}_J(z)+\underbrace{\int_0^a\!dp\,\frac{2(1-p^2)p^4\,\psi}{m^2(m^4-p^4)}}_{\ge0\ \text{if}\ \psi\ge0},$$
$$\mathcal{A}_J(z):=\int_0^a\!dp\;\psi(p)\,\frac{(2-y)(1+z-y)}{1-y}\,P^{(D)}_J(1-2y).$$

So $g_0\le\int\psi p^{-2}\big/\!\int(1-p^2)\psi$ follows once $\mathcal{A}_J(z)\ge0$ for all $z\in(0,1]$ and even $J$ (✔ the identity on VS, level by level; [SM] S6).

### 5.2 Four lemmas

Put $\cos\theta=1-2y$, i.e. $\sin\frac\theta2=p\sqrt z$; the chordal distance on the unit sphere is $c=2\sin\frac\theta2=2p\sqrt z$, linear in $p$.

**Lemma A (change of variables; ✔ symbolic).** $\displaystyle p^{D-3}\,dp=\frac{\sin^{D-3}\theta\;d\theta}{2^{D-2}\,z^{\frac{D-2}{2}}\,(1-y)^{\frac{D-4}{2}}}$. Hence

$$\mathcal{A}_J(z)=\frac{1}{2^{D-2}z^{\frac{D-2}{2}}}\int_0^{\theta_a}\!\Phi^{(D)}_z(p)\;P^{(D)}_J(\cos\theta)\,\sin^{D-3}\theta\,d\theta,\qquad
\Phi^{(D)}_z(p):=\frac{\psi(p)}{p^{D-3}}\cdot\frac{(2-y)(1+z-y)}{(1-y)^{\frac{D-2}{2}}} .$$

$\sin^{D-3}\theta\,d\theta$ is the zonal measure on $S^{D-2}$, for which the $P^{(D)}_J$ are the zonal harmonics.

**Lemma B (Askey 1973) [lib].** For $n\ge1$ and $\nu\ge\lfloor n/2\rfloor+1$, the function $x\mapsto(1-|x|)_+^{\nu}$ is positive definite on $\mathbb{R}^n$. (✔ numerically in the form needed, Lemma D: $\nu=3$ on $S^3$, $\nu=2$ on $S^2$, $\nu=3$ on $S^4$, $\nu=5$ on $S^8$, $J\le40$; and sharpness: $\nu=1$ fails on $S^3$.)

**Lemma C (mixtures; elementary calculus).** Let $\varphi\in C^{\nu+1}[0,R]$ with $\varphi^{(k)}(R)=0$ for $0\le k\le\nu$ and $(-1)^{\nu+1}\varphi^{(\nu+1)}\ge0$ on $[0,R]$. Then
$$\varphi(r)=\int_r^R\frac{(h-r)^{\nu}}{\nu!}\,(-1)^{\nu+1}\varphi^{(\nu+1)}(h)\,dh\qquad(0\le r\le R),$$
a non-negative mixture of truncated powers $(h-r)_+^{\nu}$. (Taylor's formula with integral remainder, expanded at $R$; ✔ numerically for $\Phi_z^{(5)}$.) With Lemma B, $\varphi(|x|)$ extended by zero is positive definite on $\mathbb{R}^n$ whenever $\nu\ge\lfloor n/2\rfloor+1$.

**Lemma D (restriction and Schoenberg) [lib].** If $\varphi(|x-x'|)$ is a positive-definite kernel on $\mathbb{R}^{D-1}$, its restriction to the unit sphere $S^{D-2}$ is positive definite, and therefore
$$\int_0^\pi\varphi\big(2\sin\tfrac\theta2\big)\,P^{(D)}_J(\cos\theta)\,\sin^{D-3}\theta\,d\theta\;\ge0\qquad\text{for all }J\ge0.$$
(Apply the kernel to a zonal harmonic of degree $J$ and use Funk–Hecke.)

**Lemma E (dimension descent; ✔ exact for the pairs tested).** For $D\ge D'\ge4$: $P^{(D)}_J=\sum_{L\le J,\ L\equiv J\,(2)}\kappa_{J,L}P^{(D')}_L$ with $\kappa_{J,L}\ge0$. So positivity of $\int f\,P^{(D')}_L$ for all $L$ of the right parity implies positivity of $\int f\,P^{(D)}_J$ for all $J$.

### 5.3 The theorem

**Theorem 5.1 (Askey certificate).** Fix $D_0\ge4$, $\nu=\lfloor\frac{D_0-1}{2}\rfloor+1$, and a weight $\psi\ge0$ on $[0,a]$. Suppose that for every $z\in(0,1)$ the profile $p\mapsto\Phi^{(D_0)}_z(p)$ is $C^{\nu+1}$ on $[0,a]$, vanishes to order $\nu$ at $p=a$ (i.e. $\partial_p^k\Phi^{(D_0)}_z(a)=0$ for $0\le k\le\nu$), and $(-1)^{\nu+1}\partial_p^{\nu+1}\Phi^{(D_0)}_z\ge0$. Then $\mathcal{A}_J(z)\ge0$ for all $z\in(0,1)$, all even $J$ and all $D\ge D_0$ (with the same $\psi$), hence $K\ge0$ for all $m^2\ge1$ and

$$g_0\;\le\;\frac{\int_0^a\psi(p)\,p^{-2}\,dp}{\int_0^a(1-p^2)\,\psi(p)\,dp}\qquad(D\ge D_0,\ \text{provided the numerator converges}).$$

*Proof.* Lemma C with $R=a$ (the chord is $2\sqrt z\,p$, a rescaling of $p$) writes $\Phi^{(D_0)}_z$ as a non-negative mixture of truncated powers; Lemma B makes it positive definite on $\mathbb{R}^{D_0-1}$; Lemma D gives $\mathcal{A}_J\ge0$ in $D_0$ via Lemma A; Lemma E extends to $D\ge D_0$, because $\mathcal{A}_J$ in dimension $D$ is the same $p$-integral with $P^{(D)}_J$ in place of $P^{(D_0)}_J$. At the endpoint $z=1$ ($m^2=1$) nothing is needed: the first term of $K$ carries the factor $(1-z)/z=0$ and $\mathcal{A}_J(1)$ is finite. $\square$

*Why $z=1$ is excluded from the hypothesis.* When $a=1$ the factor $(1-y)^{-(D_0-2)/2}$ is singular at $(p,z)=(1,1)$ and lowers the order of vanishing there: for the $D_0=4$ instance below, $\Phi^{(4)}_{1}=(1-p)^2(2-p^2)^2/(1+p)$ vanishes only to first order at $p=1$, so Lemma C does not apply at $z=1$. This is why `screened4d_d3F_nonneg` carries the hypothesis $z<1$, and it costs nothing by the remark above. For $a<1$ (the $D_0=5$ instance) the profile is smooth on the closed range.

**Instances.**

| $D_0$ | $\nu$ | weight | profile | condition certified | bound |
|---|---|---|---|---|---|
| 5 | 3 | $\psi=p^2(1-\tfrac pa)^4$, $a=\tfrac9{10}$ | $\Phi^{(5)}_z=(1-\tfrac pa)^4\frac{(2-y)(1+z-y)}{(1-y)^{3/2}}$ | $\partial_p^4\Phi\ge0$: [Lean] `gravF5_iteratedDeriv4_pos` (✔ grid min $74.4$) | $g_0\le\frac{a/5}{a^3(6-a^2)/630}=\frac{140000}{4671}\approx29.97$ for all $D\ge5$ |
| 4 | 2 | $\psi=p(1-p)^3$, $a=1$, screened pole | $\Phi^{(4)}_z=(1-p)^3\frac{(2-y)(1+z-y)}{1-y}$ | $-\partial_p^3\Phi\ge0$: [Lean] `screened4d_d3F_nonneg` (✔ grid min $11.5$) | $g_0\le\frac{70}{3}\big(\log\frac1\mu-\frac{11}{6}\big)+O(\mu)$ under R1($\mu$) of [SM] §5 |

Sharper dimension-specific constants obtained by the solvers with the same method (mixtures of several Askey terms, $D_0=D$) are in `results/sdp_round3_gravity.json`; VS ($g_0=2.404$) is inside all of them.

Both instances are consistent with [SM] §4: the $D_0=5$ weight has $\psi\sim p^{2}=p^{D_0-3}$, the $D_0=4$ weight has $\psi\sim p$ and therefore a logarithmically divergent unscreened pole action. The $D_0=5$ weight is **not** positive in $D=4$ (✔ negative at $(m^2,J)=(3,8)$), as Lemma E only descends in the direction $D\ge D_0$.

### 5.4 What is and is not formalised (audit)

`g0_upper_grav_Dge5` and `g0_upper_screened_4d` take two hypotheses: `hsum` (the smeared sum rule holds for the spectrum) and `hpos` (the kernel is non-negative for all $m^2\ge1$, even $J$). The kernel-verified certificates establish the derivative conditions of Theorem 5.1. The implication

$$\text{derivative condition}\ \Longrightarrow\ \texttt{hpos}$$

uses Lemmas B, D, E, which are **not yet in Lean**. For $D\ge7$ this route is superseded: `historic_unconditional.md` proves kernel positivity for a different weight with elementary means only (a Chebyshev antiderivative, the three-term recurrence and an explicit branching formula), giving $g_0\le\frac{20}{3}$ and $\frac{14}{3}$ with no appeal to Askey or Schoenberg. Until they are, the precise formal status of the gravity bounds is: *conditional on `hpos`, with `hpos` proved on paper by Theorem 5.1 and confirmed numerically on the grid $m^2\in[1,100]$, $J\le80$* ([SM] S6). This should be stated wherever those theorems are advertised.

---

## 6. Lean 4 blueprint

Ordered by cost. Names are suggestions; all statements use the existing `Spectrum`, `spectralAvg`, `vCoeff`.

**Cheap (pure `spectralAvg_nonneg` + `nlinarith`/`positivity`).**

1. `hausdorff_diff (a k : ℕ)`: $0\le\langle2y^{2a+1}(1-y^2)^k\rangle$, with corollaries `g0_sub_4g2_add_4g4_nonneg`, `g2_sub_4g4_add_4g6_nonneg`, `g0_sub_6g2_add_12g4_sub_8g6_nonneg` (T3). Pointwise: $y\in(0,1]\Rightarrow y^{2a+1}(1-y^2)^k\ge0$.
2. `shifted_hankel`: $(g_2-2g_4)^2\le(g_0-2g_2)(g_4-2g_6)$ via `spectralAvg_cauchy_schwarz` with $A=\sqrt{2y(1-y^2)}$, $B=\sqrt{2y(1-y^2)}\,y^2$ (or the quadratic-form version to avoid square roots: $0\le\langle2y(1-y^2)(s+y^2)^2\rangle$ for all real $s$).
3. `g7_le_seven_g6` and the general `g_a1_le` (T5), after defining `k_g7 := (7 - 4·vCoeff D J 1)/(4·m2^8)`; needs only `vCoeff_nonneg`.
4. `g3_le_three_sqrt` (T5′) from `spectralAvg_cauchy_schwarz`.

**Medium (finite algebra on `vCoeff`).**

5. `vCoeff_alt_sum`: $\sum_{k\le J}(-2)^k\,$`vCoeff D J k` $=(-1)^J$, i.e. $P_J(-1)=(-1)^J$. From the recurrence in `gegenbauerP` or from the Chu–Vandermonde sum.
6. `gegenbauer_diff`: $P^{(D)}_{j}-P^{(D)}_{j-2}=\frac{2j+D-5}{D-2}(x^2-1)P^{(D+2)}_{j-2}$, by induction on $j$ with the three-term recurrences in $D$ and $D+2$.
7. `kappa_low`: $\kappa_n(J)=-1$ for even $J<n$ (from 5 alone). This already gives Corollary 3.3 for spin 0: `spin_zero_exists_of_X2` (Lean `X2` = theory $X_1$): if `S.X2 = 0` and some state has $\rho>0$ then some state with $J=0$, $\rho>0$ exists. Needs only $\kappa_1(J)=4\,$`vCoeff D J 1`$-1>0$ for $J\ge2$, which is immediate.
8. `kappa_high`: $\kappa_n(J)>0$ for even $J\ge n$ (from 5, 6 and `vCoeff_nonneg`); then `spin_tower`: `S.Xn = 0` $\Rightarrow$ a state with $J\ge n$ exists, and `low_spin_share` (Corollary 3.4). For fixed small $n$ ($n=1,2,3$, i.e. Lean `X2,X3,X4`) step 8 can be done directly with the Casimir-shift polynomial trick, without 6.
9. `vs_truncated_graviton_sum` (Prop. 4.1): induction on $N$ over a field, using `ascPochhammer`; then `vs_truncated_pole_le : 𝒫_N(p) ≤ 1/p^2` and `≤ 2·H_N`.
10. `no_finite_graviton_pole` (Prop. 4.2): needs `abs_gegenbauerP_le_one` on $[-1,1]$ (if unavailable, use instead that the left side is a polynomial in $t$, hence bounded on $(-1,0)$).

**Expensive (analysis library).**

11. Lemma C (`askey_mixture`): Taylor with integral remainder — available in Mathlib (`taylor_mean_remainder_*` / iterated integration by parts).
12. Lemmas B, D, E for $D_0=5$, where everything is elementary: $P^{(5)}_J(\cos\theta)=\frac{\sin((J+1)\theta)}{(J+1)\sin\theta}$, so the atom is
$$\mathcal{T}_{J}(h):=\int_0^{2\arcsin(h/2)}\big(h-2\sin\tfrac\theta2\big)^3\,\sin\theta\,\sin\big((J+1)\theta\big)\,d\theta\;\ge0\qquad(0<h\le2,\ J\ge0),$$
a single one-parameter family of trigonometric integrals. Proving it is equivalent to Askey's theorem on $S^3$; the cleanest route is to prove positive-definiteness of $(1-|x|)_+^3$ on $\mathbb{R}^4$ through its explicit Fourier transform (Gasper's Bessel-integral positivity) and restrict. This is the one genuinely hard formalisation target; it would turn `g0_upper_grav_Dge5` into an unconditional theorem (given `hsum`).
13. Theorem 4.1 of [SM] (`fourD_obstruction`): Gaussian-regulated Hankel inversion; needs $\int_0^\infty b\,e^{-\varepsilon b^2}J_0(bp)\,db$, i.e. Bessel functions in Mathlib. A finite-$J$ surrogate is already in Lean (`fourD_smear_counterexample_J4`).

---

## 7. Verification log (`theory/verify/verify_functionals.py`)

| block | content | result |
|---|---|---|
| F1 | T1–T6 on VS with margins; saturation ratios | pass |
| F2 | pointwise exact-rational positivity of the T5, T6, T7, T8 kernels ($D=4..10$, $J\le60$, 200 values of $y$); SOS identity and optimality of T6; VS inside T7, T8 and $g_3\le\frac{67}{50}g_0$ | pass |
| F3 | Theorem 3.1: $P_J(-1)=1$; $\kappa_n=-1$ for $J<n$; $\kappa_n>0$, increasing for $J\ge n$ ($n\le12$, $J\le80$); Gegenbauer difference identity; $q$-formula; closed forms of $\kappa_1(2),\kappa_2(2),\kappa_3(4)$; VS low-spin shares | pass (exact) |
| F4 | Askey atoms on $S^2,S^3,S^4,S^8$ ($J\le40$) and failure below the Askey exponent; derivative conditions for $\Phi^{(5)}_z$, $\Phi^{(4)}_z$ on a $61\times60$ grid; Jacobians (Lemma A) for $D=4,5,6,7,10$; Lemma C representation | pass |
| F5 | smeared improved-$B_0$ series of [SM] §2 | pass |

Grid tests are evidence for the pointwise inequalities; the proofs are the ones written above (T1–T8, Theorem 3.1, Props. 4.1–4.2 are complete; Theorem 5.1 is complete modulo the cited Lemmas B and D).
