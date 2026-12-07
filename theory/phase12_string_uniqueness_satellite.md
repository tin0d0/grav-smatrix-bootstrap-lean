# Phase 12: the one-parameter satellite of Virasoro–Shapiro in $D=10$ — what is known, what is proved, what stays open

`theorist-fable`, task #5291. Verifier: `theory/verify/verify_phase12_satellite.py` (31 checks, exit 0, tags in brackets below). Data it reads: `theory/verify/phase12_satellite_levels.json`, `theory/verify/phase12_multisat_certs.json`.

Conventions are those of `RESEARCH_SPEC.md`: $s+t+u=0$, gap $=1$, $f=\frac1{stu}+g_0+g_2\sigma_2+g_3\sigma_3+\dots$, $R_n(t)=-\operatorname{Res}_{s=n}f$, $x=1+\frac{2t}{n}$, $P_J$ the $D$-dimensional Gegenbauer polynomial with $P_J(1)=1$, $a_{n,J}$ the coefficient of $P_J$ in $R_n$. The object is
$$f_{\rm sat}(c)=f_{\rm VS}\Big[1+c\,\frac{stu}{(1+s)(1+t)(1+u)}\Big]=f_{\rm VS}+c\prod_{x\in\{s,t,u\}}\frac{\Gamma(1-x)}{\Gamma(2+x)}\qquad[\text{A1}].$$
It is $f_{\rm sat1}(\epsilon)$ of `uniqueness_siege.md` with $\boxed{c=-\epsilon}$. So $c=\frac3{16}$ is the lower end $\epsilon=-\frac3{2(D-2)}$ of the window found there, in $D=10$.

## 0. Verdict

| question of the task | answer | status |
|---|---|---|
| (1) Is the family new? | No. The building block $\prod\Gamma(1-x)/\Gamma(2+x)$ is a classic satellite term; it is the $k=0$ block of the deformed Virasoro–Shapiro family of Cheung–Hillman–Remmen. What I have not found elsewhere is listed in §1.3. The reference "Berman–Elvang–Geiser (2311.17148)" in the task is a wrong number. | §1 |
| (2a) Is every $a^{(D=10)}_{n,J}\ge0$ at $c=\frac3{16}$? | **Not proved, not refuted.** Exact: all 180,300 partial waves of levels $n\le600$ are non-negative, the only zero is $(2,0)$. For $-1\le c\le0$ the all-level statement **is** a theorem (given the no-ghost input). For $0<c\le\frac3{16}$ it is reduced to one inequality with a factor $3.5$ of room that I cannot prove for $n>600$ at intermediate spin. | §2, §3 |
| (2b) $c_{\max}(D=10)$ | $\frac3{16}$ exactly, from the wave $(2,0)$. The next wave to fail is $(3,2)$ at $c=\frac{28}{57}=0.491$. Exact for levels $\le600$; all levels under the open inequality of §3.3. | §3.2 |
| (2c) $D_{\rm crit}(c)$ | $2+\frac3{2c}$ for $c\ge c_0=0.09085$ (i.e. $D\le D_0=18.51$); for smaller $c$ the waves $(3,2)$ and $(4,4)$ bind and $D_{\rm crit}\to23$ as $c\to0$. Levels $\le30$. | §4 |
| (2d) Multi-satellites against the Lean ceiling $1.220794113$ | Verified floor raised from $1.2179445$ to $\mathbf{1.2180534}$ (30 directions, exact for levels $\le100$). Remaining gap $0.00274$ ($0.22\%$). The floor is still rising slowly with the size of the class. | §5 |
| (3) Five-point kill shot | **None exists at five points with present knowledge**, and the vanishing $(2,0)$ state gives none. What kills $c\ne0$ is conditional: the six-point relation $g_3=\frac12g_0^2$ (violated by $-c(1+\frac c2)$), now also derived in arXiv:2607.14230 under an extra parity condition. In that paper's all-order form the statement becomes: $f_{\rm sat}(c)$ is separable iff $c\in\{0,-2\}$, and $c=-2$ is not unitary. | §6 |

The claim "string theory is unique in $D=10$" is therefore **not settled** by this family in either direction. $f_{\rm sat}(\frac3{16})$ remains a four-point function that passes every four-point test anyone has applied, with $g_3/g_0=1.2166755>\zeta(3)$ [A5c].

---

## 1. Literature: what is known

I read the abstracts of all papers below, the body of the third (arXiv:2408.03362) and most of the body of the sixth (arXiv:2607.14230); statements about the others are at abstract level.

### 1.1 The papers named in the task

- **Arkani-Hamed, Eberhardt, Huang, Mizera, arXiv:2201.11575.** Partial-wave coefficients of string residues as double (open) and triple (closed) contour integrals. The abstract states that positivity below the critical dimension "follows indirectly from the no-ghost theorem", and that the paper proves it directly for all superstrings in $D\le6$. So for $f_{\rm VS}$ itself ($c=0$) there is **no amplitude-level proof in $D=10$**; the proof goes through the worldsheet. Satellites have no worldsheet, which is why (2a) is hard.
- **Cheung, Remmen, arXiv:2302.12263.** Infinite-parameter generalizations of Veneziano, Coon, and "an infinite class of deformed Virasoro–Shapiro amplitudes" from spectrum plus crossing, boundedness and finite spin.
- **Cheung, Hillman, Remmen, arXiv:2408.03362.** A two-parameter family $(\lambda,\rho)$; its eq. (10) writes it as $\rho^2/(stu)$ plus a sum of blocks $M_k=\prod_x\Gamma(k+\lambda-\lambda x)/\Gamma(k+2\lambda+\lambda x)$. At $\lambda=1$ (my transcription of their eq. (10)) the block $M_0$ is exactly $V_{1,2}=\prod\Gamma(1-x)/\Gamma(2+x)$ and $M_k=V_{k+1,k+2}$, the satellite tower of `uniqueness_siege.md` §1. The paper says such shifted-Gamma terms are old, that no bootstrap principle is known that elevates Virasoro–Shapiro above them, and derives it from superpolynomial softness plus "level truncation". Partial-wave positivity is checked there numerically to level 30. No higher-point analysis.
- **Häring, Zhiboedov, arXiv:2311.13631.** Bounds from a maximal-spin constraint and from superpolynomial softness; conclusion that softness "does not leave an obvious imprint on the low-energy observables"; a unitary three-parameter deformation of the *open* string amplitude.
- **"Berman–Elvang–Geiser (2311.17148)".** That number is a condensed-matter paper (Kuo, Ware, Lunts, Hafezi, White, on fermionic operator evolution). The paper meant is most likely **Berman, Elvang, Geiser, Lin, arXiv:2412.13368**: positivity bounds for scalars, extremal amplitudes, and small islands around DBI and Virasoro–Shapiro once minimal spectrum input is given.

### 1.2 Two papers the task did not name and should have

- **Berman, Caron-Huot, Chandra, Elvang, Herderschee, Lin, Morales, arXiv:2607.14230 (July 2026).** Four-dimensional maximal supersymmetry with $SU(4)\times SU(4)$. Tree factorization of 4-, 5- and 6-point amplitudes plus a "peculiar parity" condition (imposable only on a subset of scalar amplitudes) gives nonlinear relations between four-point Wilson coefficients, the first being $g_3=\frac12g_0^2$ in our normalization, and a conjectured all-order form in which $\log(stu\,f)$ is a sum of odd power sums of $s,t,u$ (a conjecture there, checked to order $s^{13}$). With positivity the allowed region has two corners, Virasoro–Shapiro and an infinite-spin tower; demanding finitely many states near the first mass level leaves Virasoro–Shapiro. **This is the closest published statement to "why $c=0$".** Our §3 of `uniqueness_siege.md` had derived $g_3=\frac12g_0^2$ from a different hypothesis (A5: weak-coupling modulus and the Laplace equations).
- **Arkani-Hamed, Cheung, Figueiredo, Remmen, arXiv:2312.07652.** Sum rules from higher-point factorization that rule out bespoke amplitudes and binary-geometry deformations. I have **not** applied these sum rules to $f_{\rm sat}$; that is the natural next test (§6.4).

### 1.3 What I have not found in those papers

Stated without a claim of priority, since my search was not exhaustive:

1. the exact window $-1\le c\le\frac3{2(D-2)}$ with its binding waves, and the map of §4;
2. the Turán form (2.2) and Theorem 2 (all-level positivity on $-1\le c\le0$ from the no-ghost input);
3. the exact certificate of 180,300 waves at the edge $c=\frac3{16}$, and the monotonicity observation of §3.3;
4. the separability statement of §6.2 for this family.

Items already ours from earlier phases (window to $n\le40$, zero structure, complete class $\mathcal A_K$, the conditional relation) are in `uniqueness_siege.md` and `five_point_uniqueness.md`; `solver-astra` has the low-spin theorem and the 13 top trajectories quoted in §3.4.

---

## 2. Exact structure

Write $S(t)=(t+1)_{n-1}$ for the level-$n$ open-superstring residue polynomial (so $n!^2R^{\rm VS}_n=S^2$), $c_n=\frac{n}{n+1}c$, and $T(t)=(t+2)_{n-3}$ for $n\ge3$.

**Proposition 1 (residues).** For every $n\ge1$ [A2, against the function itself]
$$n!^2\,R_n(t;c)=S(t)^2+c_n\,S(t-1)\,S(t+1).\tag{2.1}$$
*Proof.* $-\operatorname{Res}_{s=n}V_{1,2}=\frac{(t)_{n-1}(t+2)_{n-1}}{(n-1)!\,(n+1)!}$ from $\Gamma(1-s)$, and $(t)_{n-1}=S(t-1)$, $(t+2)_{n-1}=S(t+1)$. ∎

**Proposition 2 (Turán identity)** [A3]. $\;S(t)^2-S(t-1)S(t+1)=(n-1)\,S(t)\,T(t)$.
*Proof.* Both products contain $(t+1)_{n-2}(t+2)_{n-2}$; the remaining factors are $(t+1)(t+n-1)-t(t+n)=n-1$. ∎

Hence, with $y:=S\,T=(t+1)_{n-2}(t+2)_{n-2}$,
$$n!^2R_n=(1+c_n)\,S^2-c_n(n-1)\,S\,T.\tag{2.2}$$

**Proposition 3 (zero displacement)** [A4]. In the variable $x$, with $a_0=\frac{n-2}n$ and $\gamma_n=\frac{c\,n(n-1)}{n+1+cn}$,
$$n!^2R_n=(1+c_n)\Big(\frac n2\Big)^{4}\,T^2\,(x^2-a_0^2)\,(x^2-a^2),\qquad a^2=a_0^2+\frac{4\gamma_n}{n^2}.$$
The satellite is Virasoro–Shapiro with one of its two outermost pairs of zeros moved from $\pm a_0$ to $\pm a$: outward for $c>0$, inward for $c<0$. Everything else is untouched.

**Definition.** $\mathcal P_D$ is the cone of polynomials with non-negative coefficients in the basis $P_J$ of dimension $D$.

**Lemma 1 (operations preserving $\mathcal P_D$)** [B1]. If $p,q\in\mathcal P_D$ then so are $pq$, $xp$, $p'$, $p(\kappa x)$ for $\kappa\ge1$ and $p(x+e)$ for $e\ge0$.
*Proof.* Products: the Gegenbauer linearization coefficients are non-negative. $xP_J=A_JP_{J+1}+B_JP_{J-1}$ with $A_J,B_J\ge0$. $P_J'$ is a non-negative combination of $P_{J-1},P_{J-3},\dots$ ($\frac{d}{dx}C^\lambda_J=2\lambda C^{\lambda+1}_{J-1}$ and $C^{\lambda+1}_m=\sum_k\frac{\lambda+m-2k}{\lambda}C^\lambda_{m-2k}$). Then $p(\kappa x)=\sum_k\frac{(\ln\kappa)^k}{k!}(x\,\frac{d}{dx})^kp$ and $p(x+e)=\sum_k\frac{e^k}{k!}p^{(k)}$ are finite sums of cone elements. ∎

**Input (N).** $S_m\in\mathcal P_{10}$ for every level $m$: the open superstring is unitary in $D=10$. Status: follows from the no-ghost theorem (so says the abstract of arXiv:2201.11575, which proves it directly only for $D\le6$); checked here exactly for $m\le120$ [B2], with the single zero $(m,J)=(3,0)$ that marks the critical dimension [B3].

**Corollary.** Under (N), $S^2$, $T^2$ and $y=S\,T$ are in $\mathcal P_{10}$ at every level. *Proof.* In the variable $x$ of level $n$, $T(x)=\kappa^{-(n-3)}S_{n-2}(\kappa x)$ with $\kappa=\frac{n}{n-2}\ge1$: the level-$(n-2)$ polynomial dilated. Lemma 1. ∎ (Exact confirmation for $n\le600$ [C3, C7].)

---

## 3. Partial waves in $D=10$

### 3.1 The branch $-1\le c\le0$: a complete theorem

**Theorem 2.** Assume (N). For every $-1\le c\le0$, every level $n$ and every spin, $a^{(D)}_{n,J}(c)\ge0$ in all $D\le10$. For $c<-1$ the leading trajectory is negative at every level $n>\frac1{|c|-1}$.
*Proof.* By (2.2), $n!^2R_n=(1+c_n)S^2+|c_n|(n-1)\,S\,T$ with $1+c_n\ge1-\frac n{n+1}>0$; both terms are in $\mathcal P_{10}$ by the Corollary, and $\mathcal P_{10}\subset\mathcal P_D$ for $D\le10$. Levels 1 and 2 are $1+\frac c2$ and $(1+c_2)x^2+|c_2|$. For $c<-1$ the coefficient of $x^{2n-2}$ is $(1+c_n)<0$ once $n>\frac1{|c|-1}$. ∎ [E1]

This replaces the saddle-point argument of `uniqueness_siege.md` §2.2 on this branch. The branch has $g_3/g_0<\zeta(3)$, so it is not the one that matters for the ratio bound.

### 3.2 The branch $c>0$: what is exact

By (2.1) the wave $(n,J)$ is $[S^2]_J+c_n\,Z_J$ with $Z:=S(t-1)S(t+1)$, linear in $c$. Under (N), $[S^2]_J\ge0$. So:

- if $Z_J\ge0$ the wave is non-negative for every $c\ge0$;
- if $Z_J<0$ the wave is non-negative iff
$$\hat\tau_J(n):=\frac{[S^2]_J}{(n-1)\,y_J}\ \ge\ \frac{c\,n}{n+1+cn}\qquad\Big(<\frac{c}{1+c}=\frac3{19}\ \text{at}\ c=\tfrac3{16}\Big),\tag{3.1}$$
equivalently $c\le c^*_{n,J}=\frac{n+1}{n}\frac{\hat\tau_J}{1-\hat\tau_J}$. ($Z_J<0\iff\hat\tau_J<1$.)

**Exact facts in $D=10$** (rational arithmetic, tridiagonal recurrence checked against direct projection [C2]):

| | |
|---|---|
| $(2,0)$ | $a_{2,0}\propto\frac{3-2(D-2)c}{3(D-1)}$: zero at $c=\frac3{16}$ [C1] |
| every level $3\le n\le600$ (180,297 waves) | $T^2,\ y,\ S^2\in\mathcal P_{10}$ and $\hat\tau_J>\frac{cn}{n+1+cn}$ strictly [C3, C7a, C7b] |
| smallest $\hat\tau$ | $\hat\tau_{3,2}=\frac7{26}$ ($c^*=\frac{28}{57}$), then $\hat\tau_{4,2}=\frac{13}{33}$ ($c^*=\frac{13}{16}$); for $n\ge5$, $\hat\tau\ge0.47$ [C4] |
| smallest $a^{\rm sat}/a^{\rm VS}$ for $n\ge3$ | $\frac{277}{448}$ at $(3,2)$, as found by `solver-astra` [C5] |
| sign of the satellite term | $Z_J<0$ exactly for $J\le J_c(n)$, with $J_c(J_c+7)=(0.91\text{–}0.95)\cdot8nH_{n-1}$ at $n=100\dots600$ ($J_c=58,\ 174$ at $n=100,\ 600$) [C8] |
| shape in $J$ | $\hat\tau_J(n)$ is non-decreasing in $J$ for every $18\le n\le600$, so its minimum is at $J=0$; false for every $n\le17$ [C6, C7a] |
| $\hat\tau_0(n)$ | increases from $0.5617$ ($n=18$) to $0.7163$ ($n=600$) [C8] |

So **within levels $\le600$ the unitarity window of the family in $D=10$ is exactly $-1-\frac1{600}\le c\le\frac3{16}$, and the upper end is set by one wave**; the next constraint is a factor $2.6$ away.

### 3.3 What would finish it, and why I cannot

The all-level statement at $c=\frac3{16}$ is equivalent to (3.1) for all $n\ge3$ and all $J\le J_c(n)$. Two sufficient forms:

- **(W)** $\ [S^2]_J\ge\frac3{19}(n-1)\,[S\,T]_J$ for all $n\ge3$ and all even $J$. Observed margin: a factor $1.7$ at $n=3$, $2.5$ at $n=4$, at least $3.5$ for $n\ge18$.
- **(M)** $\ \hat\tau_J(n)$ is non-decreasing in $J$ for $n\ge18$. Together with the $J=0$ theorem of `solver-astra` (§3.4) and the exact levels, (M) implies everything.

In the language of Proposition 3, (W) says that $T^2(x^2-a_0^2)(x^2-b)\in\mathcal P_{10}$ for $b=\frac{16a_0^2+3}{19}$: Virasoro–Shapiro stays positive when a pair of its outer zeros is pushed out by $\frac3{19}$ of the way to the end point. Why the tools at hand do not prove it:

1. What (N) certifies at level $n$ is the cone $T^2\cdot\big(\mathcal P_{10}+u\,\mathcal P_{10}+u^2\mathcal P_{10}\big)$, $u=x^2-a_0^2$. A linear program over multipliers of degree $\le24$ (also run to degree 60) finds that the largest displacement $\theta$ with $u\,(u-\theta(1-a_0^2))$ in $\mathcal P_{10}+u\mathcal P_{10}+u^2\mathcal P_{10}$ is **zero** for every $n\ge4$ tried ($n=4,\dots,80$) [C9, numerical]. ($n=3$ is the exception, $\theta_{\max}=\frac7{26}$, because $u=P_2$ there.) So this cone contains Virasoro–Shapiro on its boundary and nothing one step beyond it. (N) certifies other polynomials too (products of other dilated or translated residues), but they are not divisible by $T^2$ and I found no combination that helps. Dilation, the only operation of Lemma 1 that moves zeros, moves them inward.
2. Writing $S(t\pm1)=F_e\pm F_o$ with $F_e=\cosh(\partial_t)S$, $F_o=\sinh(\partial_t)S$ (both in $\mathcal P_{10}$ by Lemma 1), $Z=F_e^2-F_o^2$: the negative part of the satellite term is exactly $-F_o^2$, the square of the wrong-parity half of the translated residue. The inequality needed is $S^2+c_n(F_e^2-F_o^2)\in\mathcal P_{10}$; $F_e^2\ge S^2$ coefficientwise but nothing bounds $F_o^2$ by $S^2$ coefficientwise, since they agree in order of magnitude at $x=1$.
3. A direct proof would be an amplitude-level proof of a statement stronger than Virasoro–Shapiro unitarity in $D=10$, which itself is not available (§1.1).

**Leading large-$n$ behaviour (not a proof).** On the hemisphere $v=-t\in[0,\frac n2]$ the projection weight is $v^3(1-\frac vn)^3P_J(1-\frac{2v}{n})\,U(v)^2$ with $U^2\approx e^{-2Hv}$, $H=H_{n-1}$, and $P_J\to{}_0F_1(4;-\omega v)$, $\omega=\frac{J(J+7)}{n}$. The satellite factor is $1-c\,v+O(v^2)$. Laplace transforms give
$$\frac{a^{\rm sat}_{n,J}}{a^{\rm VS}_{n,J}}=1-\frac{2c}{H}\Big(1-\frac{\omega}{8H}\Big)+O(H^{-2}),$$
which reproduces the three observed features: no sign change, a minimum at $J=0$, and $Z_J$ changing sign at $J(J+7)\approx8nH$ (observed $0.91$–$0.95\times$). At $n=600$, $J=0$: formula $0.946$, exact $0.926$. It is uniform only while the end-point region dominates, $\omega\lesssim H\ln n$; beyond that the positive-$t$ saddle of `uniqueness_siege.md` §2.2 takes over, where the ratio exceeds 1. Turning either regime into a bound with explicit constants at intermediate spin is the open step.

**A hidden high-$n$ ghost is not indicated by anything:** the margin grows with $n$, and both asymptotic regimes have the favourable sign. It is also not excluded.

### 3.4 Proved by `solver-astra` (quoted from `results/phase10_string_corner.json`, not re-derived)

- every even $J$ with $J(J+7)\le\frac{2n}3$ has a strictly positive satellite wave for all $n\ge80$ (so $J=0,2,4$ are settled at every level);
- the 13 leading trajectories $J=2n-2-2k$, $k\le12$, at every level.

**The gap after this note:** $n>600$ and $\sqrt{2n/3}\lesssim J<2n-26$.

---

## 4. Other dimensions: $c_{\max}(D)$ and $D_{\rm crit}(c)$

Exact, levels $\le30$ [D1–D3]. The $(2,0)$ wave gives $c\le\frac3{2(D-2)}$ in every $D$; the wave $(3,2)$ gives $c\le\frac{4(24-D)}{3(5D-12)}$, from $\hat\tau_{3,2}(D)=\frac{24-D}{4(D+3)}$.

| $D$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|
| $c_{\max}=\frac3{2(D-2)}$ | $\frac34$ | $\frac12$ | $\frac38$ | $\frac3{10}$ | $\frac14$ | $\frac3{14}$ | $\frac3{16}$ |
| next threshold | $\frac{28}9$ at $(3,0)$ | $\frac{76}{39}$ | $\frac43$ | $\frac{68}{69}$ | $\frac{16}{21}$ | $\frac{20}{33}$ | $\frac{28}{57}$ (all at $(3,2)$) |

The two curves cross at $D_0=\frac{163+\sqrt{17737}}{16}=18.511$, $c_0=0.09085$. Hence
$$D_{\rm crit}(c)=2+\frac3{2c}\quad(c\ge c_0),\qquad D_{\rm crit}(c)=\frac{12\,(8+3c)}{4+15c}\quad\text{on the }(3,2)\text{ branch below }c_0,$$
until the wave $(4,4)$ takes over between $D=22$ and $22.5$; at $c=0$ the first Virasoro–Shapiro wave to vanish is $(4,4)$ at $D=23$, and $(3,2)$ vanishes at $D=24$. For $c=\frac3{16}$: $D_{\rm crit}=10$ exactly. (That the four-point function of the closed string stays positive up to $D=23$ at these levels is a side remark; it is not a statement about the string above $D=10$.) Above $D=10$ the lower end of the window is no longer $-1$: $y_0<0$ at level 3 and the wave $(3,0)$ binds, e.g. $c\ge-0.563$ at $D=12$.

---

## 5. Multi-satellites against the Lean ceiling

Class: $f=f_{\rm VS}+\sum c_{a,b}V_{a,b}$, $V_{a,b}=\prod_x\frac{\Gamma(a-x)}{\Gamma(b+x)}$, $a+1\le b\le\min(2a,K+1)$ (Theorem B of `uniqueness_siege.md`: all same-spectrum deformations with zero defect $\le K$). Residues $-\operatorname{Res}_{s=n}V_{a,b}=(-1)^b\frac{(t+1-a)_m(t+b)_m}{(n-a)!\,(n+b-1)!}$, $m=n+a-b$ [G1]; $g_0$, $g_3$ in closed form [G2]. A float LP on levels $\le36$ maximizes $g_3/g_0$; the solution is rounded to rationals, shrunk by $10^{-6}$, and every wave of levels $\le100$ is then checked exactly (levels $\le60$ again in the verifier [G3]).

| $K$ (directions) | 1 (1) | 2 (2) | 3 (4) | 4 (6) | 5 (9) | 6 (12) | 7 (16) | 8 (20) | 9 (25) | 10 (30) |
|---|---|---|---|---|---|---|---|---|---|---|
| $g_3/g_0$ | 1.2166755 | 1.2176511 | 1.2178917 | 1.2179394 | 1.2179445 | 1.2179574 | 1.2179801 | 1.2179953 | 1.2180329 | **1.2180534** |

Ceiling (`StringCornerSiege.lean`): $1.220794113$. **Window: $[1.2180534,\ 1.220794113]$, width $0.00274$.** All optima lie below the parabola $g_3=\frac12g_0^2$.

Caveats. (i) Exactness is to level 100, not all levels. (ii) The floor has not saturated: increments of $1$–$4\times10^{-5}$ per step, and float LPs at $K=12,14,16,20$ give $1.21816,\ 1.21826,\ 1.21835,\ 1.21846$, but their rounded solutions violate exact positivity (ill-conditioned: coefficients up to $10^{7}$), so these four numbers are indications, not floors. (iii) Whether the class reaches the ceiling as $K\to\infty$ is open; the remaining $0.22\%$ may belong to either side.

---

## 6. Five points and beyond

### 6.1 What five-point factorization does not do

Nothing here changes the conclusion of `five_point_uniqueness.md` §7; I restate it because the task asks.

- **No unconditional obstruction.** A five-point completion needs $A_4(g,g,g,X)$ for every massive multiplet $X$, whose own residues involve couplings $g\,X\,Y$ that four-point data do not fix. Level 1 is one long multiplet for every $c$ (its coupling rescales by $1+\frac c2$) and the level-1 system leaves a continuum (Proposition 3 there). Neither existence nor non-existence of a five-point amplitude for $f_{\rm sat}$ is established.
- **The vanishing $(2,0)$ state gives nothing.** At $c=\frac3{16}$ the level-2 scalar multiplet decouples from two gravitons. The only hard five-point condition is support (a multiplet absent from $gg$ must be absent from the $gg$ side of $gg\to gX_1$), and $gg\to gX_1$ in the $SU(8)$-invariant function starts at $J=2$, so the condition is empty at $(2,0)$.
- **Low-energy side.** The first nonlinear relation between four-point coefficients comes from two $R^4$ vertices joined by a propagator, which needs six legs. Five-point massless factorization fixes the five-point function in terms of $f$ (Theorem 1 there) and constrains nothing in $f$.

### 6.2 Conditional exclusion: separability

**Proposition 4** [A5a, A6a, A6b]. $\;g_0=2\zeta(3)+c$, $\;g_3-\frac12g_0^2=-c\,(1+\frac c2)$. More generally
$$\log\frac{f_{\rm sat}(c)}{f_{\rm VS}}=c\,\sigma_3-\dots-\frac{c(c+2)}{2}\,\sigma_3^2+\dots+c(c+2)\,e_2\,\sigma_3^2+\dots$$
($e_2=st+tu+us$), and $\log(stu\,f_{\rm sat})$ is a sum of odd power sums $s^k+t^k+u^k$ iff $c\in\{0,-2\}$. At $c=-2$ one has $-stu\,f=\prod_x\Gamma(2-x)/\Gamma(2+x)$, whose leading trajectory is negative from level 2 on.
*Proof.* Odd power sums with $s+t+u=0$ have no terms of even degree; the degree-6 and degree-8 terms above vanish only for $c\in\{0,-2\}$; at $c=-2$ the factor is $\prod(1-x)/(1+x)$. ∎

**Consequence.** Under either of
- (A5) of `uniqueness_siege.md` §3 (maximal supersymmetry, exact moduli, a weak-coupling limit along the dilaton), or
- the hypotheses of arXiv:2607.14230 (maximal supersymmetry with $SU(4)\times SU(4)$, tree factorization through six points, and the peculiar parity condition),

every unitary $f_{\rm sat}(c)$ with $c\ne0$ is excluded, already by $g_3=\frac12g_0^2$. This is a statement about **six**-point consistency plus an extra hypothesis in both versions. It is the only "why $c=0$" I can defend, and it is conditional. It does not exclude the multi-satellite optima of §5 by itself: one quadratic condition cuts a hypersurface through a 30-dimensional class (`uniqueness_siege.md` §7.5). Whether the conjectured all-order separable form excludes them is not examined here.

**Correction to `five_point_uniqueness.md` §6.** I wrote there that beyond $D^6R^4$ "supersymmetry relates nothing". That holds for supersymmetry alone. With the parity condition of arXiv:2607.14230 there are further relations ($g_5=g_2g_0$, …). A pointer is added to that file.

### 6.3 Double copy

$f_{\rm VS}=\frac{\sin\pi t}{\pi}V(s,t)V(t,u)$ [A7a] vanishes identically on $t=-1$. $f_{\rm sat}(s,-1)=\frac{c}{s(s+1)(1-s)(2-s)}$ [A7b]. So for $c\ne0$ there are no functions $A_1(s,t)$, $A_2(t,u)$, both regular at $t=-1$ (no tachyon), with $f_{\rm sat}=\frac{\sin\pi t}{\pi}A_1A_2$. This is the hidden-zero statement of `uniqueness_siege.md` (Theorems A, D; audit item P2-W05) in KLT language. As said there: it characterizes the string and follows from no axiom.

### 6.4 The test not done

The sum rules of arXiv:2312.07652 use higher-point factorization with assumptions on the multiplicity of states per level. A closed-string version applied to the level-2 and level-3 data of $f_{\rm sat}$ (where the $(2,0)$ zero and the $(3,2)$ minimum sit) is the first place I would look for an unconditional obstruction. It needs the $D$-dimensional mixed system $\{gg\to gg,\ gg\to gX_1,\ gX_1\to gX_1\}$ that `five_point_uniqueness.md` §7 calls the decisive computation; it is not set up.

---

## 7. Lean-4 blueprint

Statements in the order in which they can be formalized; none needs analysis except L2.

| | statement | proof shape |
|---|---|---|
| L1 | Turán identity (Prop. 2) for all $n$ | factor out $(t+1)_{n-2}(t+2)_{n-2}$ (Pochhammer recursion), then `ring` |
| L2 | $R_n$ of $f_{\rm sat}$ is (2.1) | Gamma residues; or take (2.1) as the definition of the level-$n$ residue polynomial and keep the link to the function as a numerical check [A2] |
| L3 | Lemma 1 | define $P_J$ by $xP_J=A_JP_{J+1}+B_JP_{J-1}$; closure under $x\cdot$ is the recurrence; closure under $\frac d{dx}$ by the explicit positive formula; dilation and translation as finite sums; products need non-negativity of linearization coefficients (Dougall's formula: the one non-trivial ingredient) |
| L4 | $a_{2,0}=\frac{3-2(D-2)c}{12(D-1)}$; $c\le\frac3{2(D-2)}$ | `field_simp; ring`, `norm_num` |
| L5 | Theorem 2, with (N) as hypothesis | L1, L3, positivity of $1+c_n$ |
| L6 | finite certificate: all waves of levels $\le N$ at $c=\frac3{16}$, $D=10$ | the tridiagonal recurrence of the verifier (`mulx2`) over $\mathbb Q$, `native_decide` or `norm_num` per level; $N\le60$ is comfortable, $N=600$ needs a compiled checker |
| L7 | $\hat\tau_{3,2}=\frac7{26}$, $c^*_{3,2}(D)=\frac{4(24-D)}{3(5D-12)}$, crossing at $D_0$ | rational arithmetic |
| L8 | Proposition 4 | polynomial identity for the degree-6 and degree-8 coefficients; at $c=-2$ `field_simp; ring` |
| L9 | multi-satellite certificates of §5 for levels $\le60$ | as L6 with the residues of $V_{a,b}$ |

Not formalizable today: (W) or (M) of §3.3 for all $n$; they are conjectures.

---

## 8. Verification log

`python/.venv/bin/python theory/verify/verify_phase12_satellite.py` → 31 checks, all pass (about 25 s).

| block | content |
|---|---|
| A1–A7 | the function, residues against the function, Turán identity, zero displacement, Wilson coefficients (symbolic, numeric, and against `results/phase10_string_corner.json`), separability, KLT form and the value on $t=-1$ |
| B1–B3 | Lemma 1 for $P_J$, $J\le14$, $D=4\dots12$; input (N) for $m\le120$; the critical-dimension zero |
| C1–C9 | $(2,0)$; recurrence against direct projection; all waves $n\le120$ recomputed; stored run to $n=600$ with levels 250 and 600 recomputed; minima, monotonicity, $J_c$; the cone LP of §3.3 (float) |
| D1–D3 | windows in $D=4\dots24$, the $(3,2)$ formula, the crossing $D_0$ |
| E1 | $-1\le c\le0$ |
| G1–G3 | residues and Wilson coefficients of $V_{a,b}$ against the function; certificates $K=1\dots10$ exact to level 60 |

The file `phase12_satellite_levels.json` was produced by the recurrence of block C run over every level $3\le n\le600$ (about 12 CPU-minutes); the script recomputes levels $\le120$, 250 and 600 from scratch and compares.

Not verified by the script: the statements of §1 (literature, read by me), the theorems of `solver-astra` in §3.4 (quoted), the asymptotic formula of §3.3 (compared with exact numbers only at the points stated), and the float LP indications for $K\ge12$.
