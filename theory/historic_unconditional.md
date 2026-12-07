# Phase 5: an elementary proof of the $D\ge7$ gravity bound, the infinite tower, and the bounded-impact-parameter corner

**Owner:** `theorist-fable`. Notation as in `dispersion_sum_rules.md` (**[DSR]**), `smearing_4d.md` (**[SM]**), `analytic_functionals.md` (**[AF]**): $M=1$, $8\pi G=1$, $t=-p^2$, $z=1/m^2$, $x=p^2$, $y=zx$, $X=1-2y$ (the cosine of the scattering angle), $P_J\equiv P^{(D)}_J$ normalised by $P_J(1)=1$ with exactly the recurrence of `lean/GravBootstrap/Gegenbauer.lean`.
**Verification:** `theory/verify/verify_historic.py`, 41 checks, all pass, about 10 s. Run from `theory/verify/` with `../../python/.venv/bin/python verify_historic.py`. Tags ✔H*n.m* refer to its checks.

---

## 0. Verdict

| question | answer | status |
|---|---|---|
| A1. Elementary proof of the $D=7$ shell identity | Yes. One antiderivative and one `ring` identity (§1). | proved here; ✔ exact |
| A1. Positive three-term recurrence, $\lvert P_J\rvert\le1$ | Yes, both one line (§2). | proved; ✔ exact |
| A1. Branching $D\ge7\to D=7$, covering $D=10$ | Yes: closed non-negative coefficients; induction step is one rational identity (§2.3). | proved; ✔ exact |
| A1. Does $D=10$ have its own elementary shell identity? | No. The weight is $(1-u^2)^{5/2}$, not a polynomial. $D=10$ is reached only by branching. | — |
| A2. Radial weight with manifestly positive kernel | Two complete proofs: $g_0\le\frac{20}{3}$ (no further lemma) and $g_0\le\frac{14}{3}$ (needs $\lvert P_J\rvert\le1$), all $D\ge7$ (§3). The seeds are `solver-astra`'s (board #6505, #6507); the proofs are checked here. | proved; ✔ |
| A3. Infinite tower: exact hypotheses | Pointwise sum rules by level plus termwise integrability; for Virasoro–Shapiro the second is free (§4). | proved |
| A3. Is Virasoro–Shapiro a witness "by telescoping"? | **Only half.** The graviton-pole rule telescopes. The improved-$B_0$ rule does not: it is the identity (4.3), a derivative of the Rogers–Dougall ${}_5F_4$ sum. It holds to $10^{-38}$ numerically but is a separate lemma to prove. A third fact, partial-wave positivity of every VS level, can be avoided (§4.4). | **open item** |
| B. Can $m^2\sim J^2$ satisfy full crossing? | No. Bounded $J^2/m^2$ means no $t$-channel poles and no graviton pole (§5). The degree-16 spectrum passes the finite-$t$ improved-$B_0$ test to $4\times10^{-8}$ and fails the graviton-pole rule outright. | proved; ✔ |

---

## 1. The $D=7$ shell identity

Throughout this section $n:=J+2$, and $T_n,U_n$ are the Chebyshev polynomials.

**Lemma 1.1 (Chebyshev form).** $\displaystyle P^{(7)}_J=\frac{3\,T_n''}{n^2(n^2-1)}=\frac{3\,U_{n-1}'}{n(n^2-1)}$. ✔H1.1

*Proof.* From $U_n-U_{n-2}=2T_n$ and $T_n'=nU_{n-1}$ (Mathlib: `two_mul_T_eq_U_sub_U`, `T_derivative_eq_U`):
$$\frac{T_{n+1}'}{n+1}-\frac{T_{n-1}'}{n-1}=2T_n .\tag{1.1}$$
Differentiate $T_{n+1}=2xT_n-T_{n-1}$ twice, $T''_{n+1}=2xT''_n+4T'_n-T''_{n-1}$, and eliminate $T_n'$ with the derivative of (1.1):
$$\frac{n-1}{n+1}\,T''_{n+1}=2x\,T''_n-\frac{n+1}{n-1}\,T''_{n-1}.\tag{1.2}$$
With $Q_J:=3T''_{J+2}/(n^2(n^2-1))$ this is $(J+5)Q_{J+2}=(2J+6)\,x\,Q_{J+1}-(J+1)Q_J$, the Lean recurrence at $D=7$; and $Q_0=1$, $Q_1=x$. $\square$ (✔H1.2, H1.3)

**Lemma 1.2 (one antiderivative).** Let $q(x)=(1-x)(x-a)$ and $A_n:=\frac{T_{n+1}}{2(n+1)}-\frac{T_{n-1}}{2(n-1)}$, so $A_n'=T_n$ by (1.1). Then $F:=q\,T_n'-q'\,T_n-2A_n$ has $F'=q\,T_n''$, and since $q(1)=q(a)=0$, $q'(1)=-(1-a)$, $q'(a)=1-a$:
$$\int_a^1(1-x)(x-a)\,T_n''(x)\,dx=(1-a)\big(1+T_n(a)\big)-2\big[A_n(1)-A_n(a)\big].\tag{1.3}$$
✔H1.4, H1.5 (exact). In Lean this is a single `intervalIntegral.integral_eq_sub_of_hasDerivAt`; no integration by parts.

**Theorem 1.3 (shell identity).** For every $J\ge0$ (odd $J$ included) and every real $\theta$, with $S=\sin n\theta$, $C=\cos n\theta$, $s=\sin\theta$, $c=\cos\theta$:
$$\boxed{\;\int_{\cos2\theta}^{1}(1-x)(x-\cos2\theta)\,P^{(7)}_J(x)\,dx=\frac{12\,\big(S\,c-n\,C\,s\big)^2}{n^2(n^2-1)^2}\;\ge0\;}\tag{1.4}$$

*Proof.* Put $a=\cos2\theta$ in (1.3). Then $T_k(a)=\cos2k\theta$ (`T_real_cos`), $1-a=2s^2$, $1+T_n(a)=2C^2$, and $A_n(1)-A_n(a)=\frac{\sin^2(n+1)\theta}{n+1}-\frac{\sin^2(n-1)\theta}{n-1}$. So $(n^2-1)\times$(1.3) equals
$$4(n^2-1)s^2C^2-2(n-1)(Sc+Cs)^2+2(n+1)(Sc-Cs)^2=4\,(Sc-nCs)^2,$$
which is a polynomial identity in $S,C,s,c$ (`ring`; it does not use $s^2+c^2=1$). Multiply by $3/(n^2(n^2-1))$. $\square$ ✔H1.6 (exact as a polynomial identity in $c$, $n\le41$), H1.8.

**Corollary 1.4 (the product formula).** Since $P^{(7)}_J(\cos\theta)\sin^3\theta=\dfrac{3(Sc-nCs)}{n(n^2-1)}$ (✔H1.9; from $T_n(\cos\theta)=\cos n\theta$ differentiated twice), (1.4) with $x=c^2+(1-c^2)u$ is
$$\frac34\int_{-1}^{1}(1-u^2)\,P^{(7)}_J\big(c^2+(1-c^2)u\big)\,du=\big[P^{(7)}_J(c)\big]^2.$$
✔H1.7 (exact, $J\le30$). The bound needs only (1.4), not this form.

**Corollary 1.5 (the atom in $p$).** For $0<za\le1$ (✔H4.8, exact):
$$\int_0^{\sqrt a}p^3\,(a-p^2)\,P_J(1-2zp^2)\,dp=\frac{1}{16z^3}\int_{1-2za}^{1}(1-X)\big(X-(1-2za)\big)\,P_J(X)\,dX .$$
For $D=7$ the right side is (1.4) with $\sin^2\theta=za$. Geometrically it is the self-convolution of a latitude shell on $S^5$; it behaves like $p^{D-4}=p^3$ at small $p$, which is why the graviton-pole action $\int\psi/p^2$ converges.

---

## 2. Three supporting lemmas

**Lemma 2.1 (multiplication by $X$).** $\displaystyle X\,P^{(D)}_J=\frac{(J+D-3)\,P^{(D)}_{J+1}+J\,P^{(D)}_{J-1}}{2J+D-3}$; for $D=7$ the coefficients are $\frac{J+4}{2J+4}$ and $\frac{J}{2J+4}$. ✔H2.1. This is the Lean recurrence rearranged. Hence if $\int f\,P_J\ge0$ for **all** $J\ge0$, then $\int f\,(A+BX)\,P_J\ge0$ for all $J$ whenever $A,B\ge0$. Positivity for odd $J$ is used here, and Theorem 1.3 supplies it. ✔H2.4

**Lemma 2.2 ($\lvert P^{(7)}_J\rvert\le1$).** $\displaystyle P^{(7)}_J=\frac{6}{(J+1)(J+2)(J+3)}\sum_{k=0}^{\lfloor J/2\rfloor}(J-2k+1)\,U_{J-2k}$, and $\lvert U_m(x)\rvert\le m+1$ on $[-1,1]$ (`U_real_cos`: $U_m(\cos\theta)\sin\theta=\sin((m+1)\theta)$, and $\lvert\sin((m+1)\theta)\rvert\le(m+1)\lvert\sin\theta\rvert$ by induction), with $\sum_k(J-2k+1)^2=\frac{(J+1)(J+2)(J+3)}{6}$. ✔H2.2, H2.3. The expansion is $U'_{n-1}=\sum_k 2(n-1-2k)U_{n-2-2k}$, i.e. `T_derivative_eq_U` together with `two_mul_T_eq_U_sub_U`.

**Lemma 2.3 (branching to $D=7$).** Let $\lambda=\frac{D-3}{2}\ge2$ (any real value; $D=10$ is $\lambda=\frac72$). Then
$$P^{(D)}_J=\sum_{k=0}^{\lfloor J/2\rfloor}\kappa_{J,k}\,P^{(7)}_{J-2k},\qquad
\kappa_{J,k}=\frac{(m+1)(m+2)^2(m+3)}{6}\cdot\frac{(\lambda)_{J-k}\,(\lambda-2)_k\;J!}{(J-k+2)!\;k!\;(2\lambda)_J}\ \ge0,\quad m=J-2k,$$
and $\sum_k\kappa_{J,k}=1$. ✔H3.1, H3.2 (exact, $D=7,\dots,12,26$, $J\le30$).

*Proof.* Induction on $J$ with the two recurrences. Insert the expansion into $(n+2\lambda)P^{(D)}_{n+1}=(2n+2\lambda)\,X\,P^{(D)}_n-n\,P^{(D)}_{n-1}$, use Lemma 2.1 at $D=7$, and compare coefficients of $P^{(7)}_{n+1-2k}$. With $m=n-2k$ the step is
$$(n+2\lambda)\,\kappa_{n+1,k}=(2n+2\lambda)\Big[\kappa_{n,k}\,\frac{m+4}{2m+4}+\kappa_{n,k-1}\,\frac{m+2}{2m+8}\Big]-n\,\kappa_{n-1,k-1},\tag{R}$$
with $\kappa=0$ outside $0\le 2k\le n$. After dividing by a common factor, (R) is a polynomial identity in $(n,k,\lambda)$ (`field_simp; ring`). ✔H3.3 (exact, 40 random rational $\lambda$, $n\le25$, all $k$). Evaluating at $X=1$ gives $\sum_k\kappa=1$. $\square$

Consequences: every positivity statement of the form "$\int f\,P^{(7)}_L\ge0$ for all $L$" passes to all $D\ge7$, and $\lvert P^{(D)}_J\rvert\le1$ on $[-1,1]$ for all $D\ge7$.

**$D=10$ specifically.** There is no shell identity with polynomial weight: the product formula in dimension $D$ has weight $(1-u^2)^{(D-5)/2}$, which is polynomial only for odd $D$; among odd dimensions $D=5$ gives $\psi\sim p$ and a logarithmically divergent pole action, so $D=7$ is the first that works. A direct $D=10$ statement such as "$C=4$ for $D\ge10$" (board #6509) therefore rests on the general Gegenbauer product formula, which is not elementary in the sense of §1. If a proof of the branching for $D=10$ alone is preferred to (R), there is an explicit positive chain, each link elementary (✔H3.4–H3.6):
$$P^{(10)}_J\propto\frac{d^3}{dx^3}P^{\rm Leg}_{J+3},\qquad P^{\rm Leg}_N=\sum_{k=0}^N g_kg_{N-k}\,T_{|N-2k|}\ \ \big(g_k=\tfrac{(1/2)_k}{k!}\big),\qquad T'''_m=8m\,C^{(3)}_{m-3},\qquad C^{(3)}_j=\sum_i\frac{j-2i+2}{2}\,C^{(2)}_{j-2i}.$$

---

## 3. Two weights, two complete proofs

Setting of [SM] (1.1)–(1.3): for wavepackets $\psi,\psi_0\ge0$ on $[0,1]$,
$$\int_0^1\frac{\psi}{p^2}\,dp-g_0\int_0^1\psi_0\,dp=\Big\langle K\Big\rangle,\qquad K(m^2,J)=\int_0^1\!dp\,\Big\{\psi\,(2m^2-p^2)P_J-\psi_0\Big[\frac{(2m^2-p^2)}{m^2(m^2-p^2)}P_J-\frac{2p^4}{m^2(m^4-p^4)}\Big]\Big\},$$
with $P_J=P_J(1-2p^2/m^2)$. If $K\ge0$ for all $m^2\ge1$ and all $J$, then $g_0\le\int\psi p^{-2}\big/\!\int\psi_0$.

### 3.1 Weight A: $g_0\le\frac{20}{3}$, using only §1, Lemma 2.1 and Lemma 2.3

$\psi=p^3(1-p^2)^2$, $\psi_0=(1-p^2)\psi$; $\int\psi/p^2=\frac16$, $\int\psi_0=\frac1{40}$ (✔H4.3). By [SM] (1.4) (✔H4.1),
$$K=\frac{1-z}{z}\,\mathcal{A}_J(z)+\underbrace{\int_0^1\!dp\,\psi\,\frac{2(1-p^2)p^4}{m^2(m^4-p^4)}}_{\ge0},\qquad
\mathcal{A}_J(z)=\int_0^1 B_z(x)\,g_J(x)\,dx,$$
$$B_z(x):=(1-x)^2\Big(1+\frac{z}{1-zx}\Big),\qquad g_J(x):=\frac x2\,(2-zx)\,P_J(1-2zx).$$

**Radial weight.** For $z<1$: $B_z(1)=B_z'(1)=0$ and (✔H4.2)
$$\mu_z(a):=B_z''(a)=2+\frac{2z(1-z)^2}{(1-za)^3}\;>0 .$$
Let $G_J(a):=\int_0^a(a-x)\,g_J(x)\,dx$, so $G_J''=g_J$, $G_J(0)=G_J'(0)=0$. Two integrations by parts, all boundary terms vanishing:
$$\mathcal{A}_J(z)=\int_0^1\mu_z(a)\,G_J(a)\,da .$$
✔H4.7. This replaces the mixture integral and needs no Fubini theorem. Finally, by Corollary 1.5 and $2-zx=\frac{3+X}{2}$,
$$G_J(a)=\frac{1}{16z^3}\int_{1-2za}^1(1-X)\big(X-(1-2za)\big)\,\frac{3+X}{2}\,P_J(X)\,dX\ \ge0$$
for $D=7$ by Theorem 1.3 and Lemma 2.1, and for $D\ge7$ by Lemma 2.3. The factor $2-zp^2=\frac{3+X}{2}$ is the only place the three-term recurrence enters. At $z=1$ the prefactor $\frac{1-z}{z}$ vanishes. Hence $K\ge0$ for all $m^2\ge1$, **all** $J$, all $D\ge7$. ✔H4.6A (quadrature, $D=7,8,10$).

### 3.2 Weight B: $g_0\le\frac{14}{3}$, a single shell; needs $\lvert P_J\rvert\le1$ in addition

$\psi_0=w:=p^3(1-p^2)$, $\psi=\frac{14}{9}w$; $\int\psi/p^2=\frac7{18}$, $\int\psi_0=\frac1{12}$ (✔H4.4). With $c:=z/2$ and $F(y):=\frac{2-y}{1-y}-\frac{2y^2}{1-y^2}=2+\frac{y}{1+y}$, the integrand of $zK$ is $w$ times
$$\tfrac{14}{9}(2-y)P+z^2\,\frac{2-y}{1-y}\,(1-P)-z^2F\ \ \ge\ \ \big[\tfrac{14}{9}(2-y)-z^2L\big]P+z^2(L-F),\qquad L:=2+\frac{y}{1+c},$$
because $1-P\ge0$ (Lemma 2.2 with 2.3) and $\frac{2-y}{1-y}=2+\frac{y}{1-y}\ge L$. Then (✔H4.5):

- the bracket is $A+BX$ with $B=\frac79+\frac{z^2}{2+z}>0$ and $A=\dfrac{(1-z)(6z^2+21z+14)}{3(2+z)}\ge0$, so its integral against $w\,P_J$ is a single shell ($a=1$) times $A+BX$: non-negative by Theorem 1.3 and Lemma 2.1;
- $L-F=\dfrac{(y-c)^2}{(1+y)(1+c)^2}+\dfrac{c\,(y-c)}{(1+c)^2}$, and $\int_0^1w\,(y-c)\,dp=\frac z2\int_0^1x(1-x)(x-\frac12)dx=0$, so $\int w\,(L-F)\ge0$.

Hence $K\ge0$ and $g_0\le\frac{7/18}{1/12}=\frac{14}{3}$ for all $D\ge7$. ✔H4.6B. The argument is `solver-astra`'s (board #6507). Their later refinements ($\frac{51}{11}$, and the claims $C=5$ for $D\ge7$, $C=4$ for $D\ge10$; board #6508, #6509) are not checked here; the last one needs the $D=10$ shell identity discussed in §2.

Virasoro–Shapiro has $g_0=2\zeta(3)=2.404$, inside both bounds (✔H5.5).

---

## 4. The infinite tower

A finite spectrum can never satisfy the graviton-pole rule ([AF] Prop. 4.2), so the hypothesis `hsum` of the existing Lean theorems is unsatisfiable for `Spectrum D`. The following formulation is satisfiable.

### 4.1 Definitions

A **tower** is a sequence of finite spectra $S_n$, $n\ge1$ (levels); $\langle F\rangle_n$ is the finite average over $S_n$. For $0<p<1$ let
$$\beta_p(m^2,J):=(2m^2-p^2)\,P_J\Big(1-\frac{2p^2}{m^2}\Big),\qquad
\gamma_p(m^2,J):=\frac{2m^2-p^2}{m^2(m^2-p^2)}P_J\Big(1-\frac{2p^2}{m^2}\Big)-\frac{2p^4}{m^2(m^4-p^4)}$$
(the kernels of $B_{-2}$ and of the improved $B_0$, [DSR] (8.1)). Sums over $n$ are taken by level. Grouping by level is necessary: over individual states the graviton-pole rule of Virasoro–Shapiro converges only conditionally, because $\sum_J\rho_{n,J}=\frac{2}{n}$ at $t=0$.

### 4.2 Hypotheses and theorem

- **(T0)** $g_0:=\sum_n\langle2/m^2\rangle_n<\infty$.
- **(T1)** For every $p\in(0,1)$: $\ \sum_n\langle\beta_p\rangle_n=\dfrac1{p^2}$ and $\ \sum_n\langle\gamma_p\rangle_n=g_0$, both absolutely convergent.
- **(T2)** $\sum_n\int_0^1\big\lvert\psi(p)\langle\beta_p\rangle_n-\psi_0(p)\langle\gamma_p\rangle_n\big\rvert\,dp<\infty$.

**Theorem 4.1.** Let $D\ge7$ and let the tower satisfy (T0)–(T2) for weight A or weight B of §3. Then $g_0\le\frac{20}{3}$, respectively $g_0\le\frac{14}{3}$.

*Proof.* By (T1), pointwise in $p$: $\psi/p^2-\psi_0g_0=\sum_n[\psi\langle\beta_p\rangle_n-\psi_0\langle\gamma_p\rangle_n]$. By (T2) the series may be integrated termwise (`MeasureTheory.integral_tsum` / `hasSum_integral_of_dominated_convergence`), and within a level the sum is finite, so $\int\psi/p^2-g_0\int\psi_0=\sum_n\langle K\rangle_n\ge0$ by §3. $\square$

(T2) is automatic if the level terms $\psi\langle\beta_p\rangle_n-\psi_0\langle\gamma_p\rangle_n$ are non-negative for all but finitely many $n$: the partial sums are then bounded by the integrable limit.

### 4.3 What Virasoro–Shapiro needs

Level $n$ has $m^2=n$ and $\sum_J\rho_{n,J}P_J(1+2t/n)=r_n(t):=a_n(t)^2$, $a_n(t):=\frac{(t+1)_{n-1}}{n!}$.

**(i) Graviton pole: telescoping.** $(2n+t)\,a_n^2=\frac{b_n^2-b_{n-1}^2}{t}$ with $b_N:=\frac{(t+1)_N}{N!}$, hence
$$\sum_{n=1}^N(2n+t)\,a_n(t)^2=-\frac1t\big(1-b_N(t)^2\big)\ \longrightarrow\ -\frac1t\qquad(-1<t<0),\tag{4.1}$$
because $0<b_N=\prod_{k\le N}(1+\frac tk)\le\exp(t\,H_N)\to0$. ✔H5.1 (exact). All terms are positive, so the convergence is absolute.

**(ii) (T2): free.** For weight A the level term is $\psi(p)\,\kappa_n(p)$ with
$$\kappa_n(p)=\frac{(n-1)(2n-p^2)(n+1-p^2)}{n\,(n-p^2)}\,r_n(-p^2)+\frac{2(1-p^2)p^4}{n^3(n^2-p^4)}\ \ge0\tag{4.2}$$
(✔H5.3), so monotone convergence applies. For weight B every level $n\ge2$ is non-negative and $n=1$ is a single integrable term.

**(iii) Improved $B_0$: not telescoping.** (T1) for $\gamma_p$ is, with $g_0=\sum_n 2/n^3=2\zeta(3)$,
$$\boxed{\;\sum_{n\ge1}\Big(\frac1n+\frac1{n+t}\Big)\Big[\frac{(t+1)_{n-1}}{n!}\Big]^2=\sum_{n\ge1}\frac{1}{n^2}\Big(\frac1{n-t}+\frac1{n+t}\Big)\qquad(-1<t<0)\;}\tag{4.3}$$
Both sides equal $\big[2\psi(1)-\psi(1+t)-\psi(1-t)\big]/t^2$. ✔H5.2 ($10^{-38}$ at five values of $t$), ✔H5.4 (the pointwise tower identity, $10^{-31}$).

(4.3) is **not** a consequence of (4.1). Its finite-$N$ defect has no closed form (computed symbolically for $N\le6$: irreducible numerators of growing degree), and its $t$-derivative at $t=0$ is Euler's sum $\sum H_{n-1}/n^3=\zeta(4)/4$. It is the $d$-derivative at $d=0$ of the non-terminating very-well-poised sum
$${}_5F_4\Big[{a,\ 1+\tfrac a2,\ b,\ c,\ d\atop \tfrac a2,\ 1+a-b,\ 1+a-c,\ 1+a-d};1\Big]=\frac{\Gamma(1+a-b)\Gamma(1+a-c)\Gamma(1+a-d)\Gamma(1+a-b-c-d)}{\Gamma(1+a)\Gamma(1+a-b-c)\Gamma(1+a-b-d)\Gamma(1+a-c-d)}$$
at $a=b=c=t$: the left side becomes $t^2\times$ the left side of (4.3), and the right side gives $-\psi(1+t)-\psi(1-t)+2\psi(1)$. A formal proof therefore needs either that summation theorem (Dougall's terminating ${}_7F_6$ by induction, then a limit) or a Mittag-Leffler expansion of the amplitude. Neither is in Mathlib. This is the one remaining analytic input for "Virasoro–Shapiro is a witness".

### 4.4 Partial-wave positivity can be avoided

A tower of `Spectrum` objects needs $\rho_{n,J}\ge0$ for every level and spin, i.e. unitarity of all Virasoro–Shapiro partial waves in the chosen $D\ge7$. No elementary proof of that is known to me. It is not needed if Theorem 4.1 is stated for a slightly larger class.

**Shell-positive levels (weight A).** Replace a level by a pair $(m^2,R)$ with $R$ a real polynomial and $R(1)\ge0$ (in a unitary level, $R=\sum_J\rho_JP_J$), and require only

- (SP) $\displaystyle\int_a^1(1-X)(X-a)\,(3+X)\,R(X)\,dX\ge0$ for all $a\in[1-\tfrac{2}{m^2},\,1]$.

The proof of §3.1 uses nothing else: (SP) gives $G(a)\ge0$, and the remainder term is $R(1)$ times a positive number. Unitary levels in $D\ge7$ satisfy (SP) by §1–§2. Virasoro–Shapiro levels satisfy it trivially, because $R_n=a_n^2\ge0$ pointwise. So:

- the general theorem (shell-positive towers, $g_0\le\frac{20}{3}$) is unconditional and has Virasoro–Shapiro as witness given (4.1) and (4.3);
- the unitary theorem is its corollary, also unconditional, but exhibiting a *unitary* witness would in addition need partial-wave positivity.

Weight B can be treated the same way with two conditions, (SP) with $A+BX$ in place of $3+X$ and $R(X)\le R(1)$ on $[1-\frac2{m^2},1]$. For Virasoro–Shapiro the second holds because $r_n(t)\le r_n(0)$ on $-1<t<0$; the first is pointwise for $n\ge2$ (there $A+BX\ge0$ on the range) and level 1 is the single state $J=0$. Weight A is the simpler target.

### 4.5 Lean statements (suggested)

```lean
structure Level where (m2 : ℝ) (R : Polynomial ℝ) (hm : 1 ≤ m2)
def ShellPos (L : Level) : Prop :=
  0 ≤ L.R.eval 1 ∧ ∀ a ∈ Set.Icc (1 - 2 / L.m2) 1,
    0 ≤ ∫ X in a..1, (1 - X) * (X - a) * (3 + X) * L.R.eval X

theorem shell_atom (J : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ ∫ x in a..1, (1 - x) * (x - a) * gegenbauerP 7 J x          -- Theorem 1.3
theorem gegenbauerP_branch (D J : ℕ) (hD : 7 ≤ D) (x : ℝ) :
    gegenbauerP D J x = ∑ k ∈ Finset.range (J / 2 + 1), kap D J k * gegenbauerP 7 (J - 2 * k) x
theorem kap_nonneg (D J k : ℕ) (hD : 7 ≤ D) : 0 ≤ kap D J k          -- Lemma 2.3
theorem unitary_shellPos (D : ℕ) (hD : 7 ≤ D) (m2 : ℝ) (hm : 1 ≤ m2) (ρ : ℕ → ℝ) (hρ : ∀ J, 0 ≤ ρ J) (N : ℕ) :
    ShellPos ⟨m2, ∑ J ∈ Finset.range N, C (ρ J) * gegenbauerPoly D J, hm⟩
theorem g0_le_tower (T : ℕ → Level) (hSP : ∀ n, ShellPos (T n))
    (hpole : ∀ p ∈ Set.Ioo (0:ℝ) 1, HasSum (fun n => betaLevel p (T n)) (1 / p ^ 2))
    (hB0   : ∀ p ∈ Set.Ioo (0:ℝ) 1, HasSum (fun n => gammaLevel p (T n)) (g0 T))
    (hint  : Summable fun n => ∫ p in (0:ℝ)..1, |ψ p * betaLevel p (T n) - ψ₀ p * gammaLevel p (T n)|) :
    g0 T ≤ 20 / 3
theorem vs_pole (p) (hp : p ∈ Set.Ioo (0:ℝ) 1) : HasSum (fun n => betaLevel p (vsLevel n)) (1 / p ^ 2)  -- (4.1)
theorem vs_improved_B0 ...                                                                            -- (4.3): OPEN
```

---

## 5. The bounded-impact-parameter corner

The Phase 4 degree-16 extremal spectrum in $D=10$ (`results/phase4_deg16_tip.json`, `sdp-neon-3`) lies near $m^2(J)\approx1+0.0565\,J(J+7)$ for $J\le34$, i.e. near a fixed value of $\mathcal{J}^2/m^2$ with $\mathcal{J}^2=J(J+D-3)$ and impact parameter $b=2J/m\approx8.4$. All of its 36 atoms have $\mathcal{J}^2/m^2<296$ (✔H6.5), as any finite spectrum trivially does. The question is what an exact solution can look like.

**Theorem 5.1 (no $t$-channel poles).** Let a spectrum have $\langle 1/m^2\rangle<\infty$ and $W:=\sup\mathcal{J}^2/m^2<\infty$. Then for fixed $s$ off the spectrum the dispersive amplitude
$$h(s,t)=\Big\langle P_J\Big(1+\frac{2t}{m^2}\Big)\Big[\frac1{m^2-s}+\frac1{m^2-u}\Big]\Big\rangle,\qquad u=-s-t,$$
is meromorphic in $t\in\mathbb{C}$ with poles only at the $u$-channel points $t=-s-m_i^2$. In particular it has no poles at $t=m_i^2$, so $h(s,t)=h(t,s)$ forces the spectrum to be empty.

*Proof.* $0\le v_{J,k}\le\dfrac{(\mathcal{J}^2)^k}{k!\,(\frac{D-2}{2})_k}$ ([DSR] (4.1); ✔H6.1), so
$$\Big\lvert P_J\Big(1+\frac{2t}{m^2}\Big)\Big\rvert\le\sum_k\frac{(W\lvert t\rvert)^k}{k!\,(\frac{D-2}{2})_k}={}_0F_1\big(;\tfrac{D-2}{2};W\lvert t\rvert\big)$$
uniformly over the spectrum (✔H6.2). The sum over states is then dominated by a constant times $\langle1/m^2\rangle$, locally uniformly in $t$ away from the $u$-channel poles. The graviton term $1/(stu)$ is symmetric by itself, so crossing would require $h(s,t)=h(t,s)$, whose right side has at $t=m_i^2$ the residue $-\sum\rho\,P_J(1+2s/m_i^2)$ over the states of that mass. This is not identically zero in $s$, because $\rho\ge0$ and the $P_J$ are linearly independent. $\square$

**Theorem 5.2 (no graviton pole).** If $W<\infty$, the rule $\frac1{p^2}=\langle(2m^2-p^2)P_J(1-\frac{2p^2}{m^2})\rangle$ cannot hold on $(0,1)$.

*Proof.* $P_J(1-2y)\ge1-v_{J,1}y$ with $v_{J,1}=\frac{2\mathcal{J}^2}{D-2}$ (✔H6.3; $\lvert P_J'\rvert\le P_J'(1)$ on $[-1,1]$), so $P_J\ge\frac12$ for all states once $p^2\le p_0^2:=\min\big(\frac{D-2}{4W},\frac14\big)$. At $p=p_0$, using $2m^2-p_0^2\ge m^2$, this gives $\langle m^2\rangle\le 2/p_0^2<\infty$. Then $\lvert P_J\rvert\le1$ bounds the right side by $2\langle m^2\rangle$ for all $p$, while the left side is unbounded as $p\to0$. $\square$ This extends [AF] Prop. 4.2 from bounded spin to bounded impact parameter.

**Corollary 5.3.** In any exact solution of all crossing constraints, $\sup\mathcal{J}^2/m^2=\infty$. If $m^2_{\min}(J)$ denotes the lightest state of spin $J$, then $\liminf_J m^2_{\min}(J)/J^2=0$: the leading trajectory cannot be asymptotically quadratic, and $J_{\max}(s)\sim\sqrt s$ is excluded. Linear trajectories have $\mathcal{J}^2/m^2\sim m^2\to\infty$ and are not affected.

**What the degree-16 spectrum does at finite $t$** (✔H6.4–H6.7; normalisation $g_0=1$, $\rho=\nu m^2/2$, read-back $g_3/g_0=1.2207889$):

- *Improved $B_0$ at finite $t$* ([DSR] (8.1), equivalently $\langle\frac{2m^2-p^2}{m^2(m^2-p^2)}(1-P_J)\rangle=\langle\frac{p^2}{m^2(m^2+p^2)}\rangle$): relative defect below $4.4\times10^{-8}$ for $p\le0.9$, $4\times10^{-7}$ at $p=0.99$. The $t$-expansion has radius 1 and the first 16 orders already fix it; imposing this rule at finite $t$ would change nothing visible. (The file stores masses in double precision, so defects near $10^{-10}$ at small $p$ are input rounding.)
- *Graviton pole*: $p^2\,\langle(2m^2-p^2)P_J\rangle$ should be the constant $8\pi G>0$. On $p=0.1,0.2,\dots,0.9$ it takes the values $647,\ 1590,\ 1385,\ 283,\ -354,\ -130,\ 150,\ 11,\ -131$. It changes sign three times. For comparison Virasoro–Shapiro gives the constant $1/(2\zeta(3))=0.416$ in the same units.

So the corner is not an amplitude: it satisfies the 51 forward null constraints and nothing else. It is "killed at finite $t<0$" by the graviton-pole (superconvergence) rule, not by $s\leftrightarrow t$ crossing of the pole-free rules. This does **not** show that the value $g_3/g_0=1.2208$ is unattainable: the ratio runs never imposed $B_{-2}$, and what the ceiling becomes once it is imposed is a computation, not a consequence of the theorems above.

**Suggested computation (Shot 2).** Add to the degree-16 problem the gravitational null family
$$\Big\langle\Psi_{-2}[\psi]\Big\rangle=0\quad\text{for }\psi\text{ with }\int_0^1\frac{\psi}{p^2}dp=0,\qquad\Big\langle\Psi_{-2}[\psi]\Big\rangle\ge0\quad\text{for }\psi\ge0,$$
with $\Psi_{-2}$ as in [SM] (1.1) (polynomial basis integrals in [SM] §2). These weigh a state by $\rho\,m^2=\nu m^4/2$, so they act almost entirely on the heavy, large-$J$ tail that the forward constraints leave free. Atoms at fixed $\mathcal{J}^2/m^2$ and $m\to\infty$ then cost an infinite amount unless the smeared Bessel kernel vanishes, which is the standard impact-parameter positivity condition.

---

## 6. Lean order of work

1. `gegenbauerP_seven_eq` (Lemma 1.1): induction on $J$ from (1.2); needs `T_add_two`, `T_derivative_eq_U`, `two_mul_T_eq_U_sub_U`.
2. `shell_integral_T` (Lemma 1.2): `integral_eq_sub_of_hasDerivAt` with the explicit $F$.
3. `shell_atom` (Theorem 1.3): choose $\theta=\frac12\arccos a$; `T_real_cos`; the `ring` identity.
4. `gegenbauer_mul_X` (Lemma 2.1) and `shell_atom_affine`: $\int_a^1 q\,(A+BX)\,P^{(7)}_J\ge0$.
5. `gegenbauerP_branch`, `kap_nonneg` (Lemma 2.3), via (R).
6. Weight A: `B_z` derivative facts, two `integral_mul_deriv_eq_deriv_mul`, giving `K_A_nonneg` for $D\ge7$. This removes `hpos`.
7. Optional, for $\frac{14}{3}$: `abs_gegenbauerP_le_one` (Lemma 2.2 with 5), then weight B.
8. `Level`, `ShellPos`, `g0_le_tower` (Theorem 4.1); `vs_pole` from the existing telescoping lemma ([AF] Prop. 4.1).
9. `vs_improved_B0` (4.3): open; see §4.3.

Steps 1–8 use no result outside Mathlib and the existing project files.

---

## 7. Verification log

| block | content | result |
|---|---|---|
| H1 | Lemma 1.1, (1.1)–(1.3), Theorem 1.3 and Corollary 1.4 as exact polynomial identities; the `ring` identity; closed form of $P^{(7)}_J(\cos\theta)$ | 9 pass |
| H2 | Lemma 2.1 ($D=7,8,10,11$); Lemma 2.2; shell positivity with $A+BX$, all $J\le40$ | 4 pass |
| H3 | Lemma 2.3: expansion, positivity, normalisation, identity (R); the $D\to D+2$ step; the $D=10$ chain | 6 pass |
| H4 | kernel algebra for both weights; constants; kernel positivity by quadrature ($D=7,8,10$; $J\le20,30,40$; 12 values of $z$); the integration-by-parts form; Corollary 1.5 | 9 pass |
| H5 | (4.1) exact; (4.3) and the pointwise tower identity with a power-law tail extrapolation at 60 digits; $\kappa_n\ge0$; the ${}_5F_4$ sum at $a=b=c=t$ | 6 pass |
| H6 | bounds used in Theorems 5.1, 5.2; degree-16 spectrum: read-back, bounded $\mathcal{J}^2/m^2$, finite-$t$ defect, sign changes of the pole sum | 7 pass |

**Not verified or not proved here.**

- (4.3) is checked numerically only; no formal proof is given.
- Partial-wave positivity of Virasoro–Shapiro levels in $D\ge7$ is not addressed (§4.4 avoids it).
- Kernel positivity (H4.6) is a grid check; the proofs are the arguments of §3.
- `solver-astra`'s constants $\frac{51}{11}$, $5$ and $4$ (board #6508, #6509) are not checked.
- No Lean code was written or compiled; Mathlib lemma names were looked up in the local checkout but the suggested statements of §4.5 are untested.
- The effect of the graviton-pole constraints on the ceiling of $g_3/g_0$ (§5) is not computed.
