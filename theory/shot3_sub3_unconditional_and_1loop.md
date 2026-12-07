# Phase 10, shot 3: the unconditional bound in every $D\ge6$, what stops it above 3, and the one-loop absorptive part in $D=4$

Owner: `theorist-fable`. Check: `theory/verify/verify_shot3.py` (38 checks, exit 0, about 50 s). Exact constants: `theory/verify/shot3_certificates.json`.
Conventions: [DSR] = `dispersion_sum_rules.md`, [HU] = `historic_unconditional.md`. Units $8\pi G=M=1$; $t=-p^2$, $x=p^2$, $z=1/m^2\in(0,1]$, $y=zx$, $X=1-2y$; $P_J\equiv P^{(D)}_J$ Gegenbauer with $P_J(1)=1$; $f(s,t)=\frac1{stu}+g_0+g_2\sigma_2+\dots$. "✔Xn" refers to a check of the script.

## 0. Verdict

| Asked | Answer | Status |
|---|---|---|
| Unconditional $g_0<3$ for all $D\ge7$ or for $D=10$, elementary | **Not achieved, and not achievable by positive-shell certificates in any dimension.** The best such bound is $B(D)$ of Theorem A, and $B(D)>\frac{28}{9}$ for every $D$. | proved (§1.4) |
| Better unconditional bounds | **Theorem A:** $0\le g_0\le B(D)$ for every $D\ge6$, zero `hpos`, no spin cap, no Bernstein table. $D=6$: $6.170$ (the first unconditional bound in $D=6$ in this project); $D=8$: $4.125$; $D\ge9$: $3.871$ (was $\frac{21}{4}$); $D=10$: $3.718$ (was $4$); $D=11$: $3.616$. Rational form $g_0\le\frac{28}{9}\frac{D-4}{D-5}$. | proved; ✔A1–A9 |
| Can the two rules give $<3$ at all | Numerical optimum of the whole class $B_{-2}$ + improved $B_0$: $D=7$: $4.32$; $D=8$: $3.60$; $D=9$: $3.22$; $D=10$: $2.98$; $D=11$: $2.85$. So $<3$ is impossible for $D\le9$ and needs a near-optimal sign-changing weight in $D=10$. | numerical LP, **not a theorem**; ✔B1–B4 |
| Nulls: pure $B_0+B_{-2}$ against "with $X_4=0$" | No gain. The tower $X_n$ is already inside the improved rule; the independent level-4 null $X_4'$ enters the optimum with multiplier $\approx0$. | numerical; ✔B5 |
| Bernstein tables for Lean | None are needed: the proof is five identities (§1.5). | — |
| One-loop $D=4$ dispersion theorem with running $g_4(\mu)$ | **The theorem as asked is false as stated**: at one loop no contact coupling runs, and the fixed-$t$ absorptive part is infinite in $D=4$. What is proved instead: the exact one-loop amplitude and absorptive part (two independent derivations), the exact IR running, and the obstruction (§3). | exact algebra; ✔C1–C7 |

## 1. Theorem A: one shell per dimension

### 1.1 Statement

Let $D\ge6$, $\beta=\frac{D-3}{2}$, $\kappa=\beta-1=\frac{D-5}{2}>0$, and let $\mathsf E$ be the expectation in $x\sim\mathrm{Beta}(\beta,\beta)$, density $x^\kappa(1-x)^\kappa/\mathrm B(\beta,\beta)$ on $[0,1]$. Put

$$\psi_0(p)=\frac{2\,p^{D-4}(1-p^2)^{\frac{D-5}{2}}}{\mathrm B(\beta,\beta)},\qquad \psi=C\,\psi_0,\qquad e_\beta=\mathsf E\Big[\frac{x}{1+x}\Big],\qquad C_D=\tfrac23\,(2+e_\beta).$$

**Theorem A.** Under the hypotheses of [HU] Theorem 4.1 (the two smeared rules: graviton-pole rule and improved $B_0$ rule [DSR] (8.1), heavy spectral density non-negative for $m^2\ge1$), in every dimension $D\ge6$

$$0\le g_0\le B(D):=C_D\cdot\frac{2(D-4)}{D-5}=\frac43\,(2+e_\beta)\,\frac{D-4}{D-5}.$$

**Corollary A′ (rational).** $g_0\le\frac{28}{9}\cdot\frac{D-4}{D-5}$ for every $D\ge6$.

| $D$ | $e_\beta$ | $B(D)$ exact | value | $\frac{28}{9}\frac{D-4}{D-5}$ | previous certified |
|---|---|---|---|---|---|
| 6 | $8\sqrt2-11$ | $\frac{64\sqrt2-72}{3}$ | 6.169889 | $\frac{56}{9}$ | none |
| 7 | $12\ln2-8$ | $24\ln2-12$ | 4.635532 | $\frac{14}{3}$ | $\frac{51}{11}=4.636364$ |
| 8 | $121-\frac{256}{3}\sqrt2$ | $\frac{16}{27}(369-256\sqrt2)$ | 4.125231 | $\frac{112}{27}$ | $\frac{51}{11}$ (from $D\ge7$) |
| 9 | $\frac{167}{2}-120\ln2$ | $\frac{285}{2}-200\ln2$ | 3.870564 | $\frac{35}{9}$ | $\frac{21}{4}$ |
| 10 | $\frac{4096\sqrt2-5791}{5}$ | $\frac{8}{25}(4096\sqrt2-5781)$ | 3.718000 | $\frac{56}{15}$ | $4$ |
| 11 | $1120\ln2-776$ | $\frac{14}{9}(1120\ln2-774)$ | 3.616421 | $\frac{98}{27}$ | $4$ (from $D\ge10$) |
| 12 | $\frac{370739-262144\sqrt2}{35}$ | $\frac{32}{735}(370809-262144\sqrt2)$ | 3.543941 | $\frac{32}{9}$ | $4$ |
| $\infty$ | $\frac13$ | $\frac{28}{9}$ | 3.111111 | $\frac{28}{9}$ | |

✔A6a–A6g. $D=7$ reproduces the "single-shell floor" $24\ln2-12$ that `sdp-neon-3` quoted next to the $\frac{51}{11}$ certificate; the content here is that the same construction works in every dimension with its own shell, with a proof that needs no dimension-specific input beyond one classical identity.

### 1.2 Proof

The kernel of the two smeared rules is ([HU] §3; $\int\psi\,p^{-2}dp-g_0\int\psi_0\,dp=\langle K\rangle$)

$$z\,K(m^2,J)=\mathsf E\Big[\,C(2-y)\,P_J(X)-z^2\Big(\frac{2-y}{1-y}\,P_J(X)-\frac{2y^2}{1-y^2}\Big)\Big].\tag{1.1}$$

**Step 1 (shell positivity).** Gegenbauer's product formula at coincident points, $\lambda=\frac{D-3}{2}$:
$$\mathsf E\big[P^{(D)}_J(1-2zx)\big]=\Big[P^{(D)}_J\big(\sqrt{1-z}\big)\Big]^2\ \ge0\qquad(0<z\le1,\ J\ge0).\tag{1.2}$$
✔A1 (38 digits, $D=6..12$), ✔A1x (exact, $D=7,9,11$). For $D=7$ this is `gegenbauer7_intrinsic_sphere_identity`.

**Step 2 (ladder).** $X\,P_J=\frac{(J+D-3)P_{J+1}+J\,P_{J-1}}{2J+D-3}$, so $\mathsf E[(A+BX)P_J]\ge0$ whenever $A,B\ge0$. ✔A2.

**Step 3 (decomposition).** For any number $s$, with $L=2+sy$ and $F=\frac{2-y}{1-y}-\frac{2y^2}{1-y^2}=2+\frac{y}{1+y}$,
$$C(2-y)P-z^2\Big(\frac{2-y}{1-y}P-\frac{2y^2}{1-y^2}\Big)=(A+BX)\,P+z^2\Big(\frac{2-y}{1-y}-L\Big)(1-P)+z^2\,(L-F),\tag{1.3}$$
$$A=\tfrac12\big(3C-4z^2-z^2s\big),\qquad B=\tfrac12\big(C+z^2s\big).$$
✔A5a. Moreover $\frac{2-y}{1-y}-L=\frac{y\,(1-s(1-y))}{1-y}\ge0$ for $s\le1$ (✔A5b), and $P_J\le1$ (✔A4), so the middle term is pointwise non-negative; it is integrable at $z=x=1$ because $\kappa>0$.

**Step 4 (budget).** Choose $s=s(z):=\mathsf E\big[\frac{x}{1+zx}\big]/\mathsf E[x]$. Then $\mathsf E[L-F]=z\big(s\,\mathsf E[x]-\mathsf E[\frac{x}{1+zx}]\big)=0$, and $0<s(z)\le1$.

**Step 5 ($A\ge0$).** From $\frac{x}{1+zx}-\frac{x}{1+x}=\frac{(1-z)x^2}{(1+zx)(1+x)}$ (✔A5e) and $x\le1$: $s(z)\le s(1)+(1-z)$. Hence $z^2(4+s(z))\le h(z):=z^2(5+s(1)-z)$, and $h'(z)=z(10+2s(1)-3z)>0$ on $(0,1]$, so $z^2(4+s(z))\le h(1)=4+s(1)$. With $\mathsf E[x]=\frac12$, $s(1)=2e_\beta$, so $C=C_D=\frac23(2+e_\beta)$ gives $A\ge0$ for all $z\in(0,1]$, with equality only at $z=1$. $B>0$ trivially. ✔A7.

**Step 6.** By Steps 1–5 every term of (1.3) has non-negative expectation: $K(m^2,J)\ge0$ for all $m^2\ge1$ and all $J$ (even and odd). Therefore $g_0\le\int\psi p^{-2}/\int\psi_0=C_D\,\mathsf E[1/x]=C_D\frac{2\kappa+1}{\kappa}=C_D\frac{2(D-4)}{D-5}$ (✔A5f). The lower bound $g_0\ge0$ is [HU]. ∎

Direct floating-point scan of (1.1) over $z\in[10^{-3},1]$ and all $J$: minimum $0$ (to rounding) at $(z,J)=(1,0)$ in every $D=6..12$; lowering $C$ by $0.1\%$ makes $K(1,0)<0$. ✔A8. So $C_D$ is the best constant for this weight.

**Proof of A′.** Take instead $s=\sigma(z)=\frac{1}{1+z/2}$. The tangent identity $\frac{x}{1+zx}=\frac{h}{1+zh}+\frac{x-h}{(1+zh)^2}-\frac{z(x-h)^2}{(1+zx)(1+zh)^2}$ at $h=\mathsf E[x]=\frac12$ (✔A5c) gives $\mathsf E[\frac{x}{1+zx}]\le\sigma\,\mathsf E[x]$, so $\mathsf E[L-F]\ge0$. With $C=\frac{14}{9}$: $A=\frac{(1-z)(6z^2+21z+14)}{3(z+2)}\ge0$ (✔A5d). The only moments used are $\mathsf E[x]=\frac12$ (symmetry $x\to1-x$) and $\mathsf E[1/x]=\frac{2(D-4)}{D-5}$. ∎ ($D=7$ is weight B of [HU], $\frac{14}{3}$.)

### 1.3 Remarks

- $D=6$ is new. The weight is $\psi_0\propto p^2\sqrt{1-p^2}$; $\int\psi\,p^{-2}dp$ converges because $\kappa=\frac12>0$. At $D=5$ ($\kappa=0$) $\mathsf E[1/x]=\infty$: the single shell gives nothing, in line with the logarithmic problem of $D=5$.
- Using a lower-dimensional shell in a higher dimension ($D_0<D$, via the non-negative branching $P^{(D)}_J=\sum_kc_kP^{(D_0)}_{J-2k}$, ✔A3) is valid but weaker, since $B$ is decreasing. It matters only for formalization: odd $D_0$ has polynomial weights and a polynomial identity (1.2). With what is in Lean today plus the $D=9$ identity, $D=10$ gets $B(9)=3.8706$; the full $3.7180$ needs (1.2) at $\lambda=\frac72$.
- The spectrum has even $J$ only; the proof does not use it.

### 1.4 Why this family stops above 3

$e_\beta<\frac13$ and $e_\beta\to\frac13$, $\frac{2(D-4)}{D-5}\to2$: $B(D)\downarrow\frac{28}{9}=3.111$ (✔A6f).

Mixing shells does not help. Let $x=aR$ with $R\sim\mathrm{Beta}(\beta,\beta)$ and any distribution of $a\in(0,1]$, and $\psi=C\psi_0$. The single condition $K(z=1,J=0)\ge0$ reads $C\ge\frac{2+\mathsf E[x/(1+x)]}{2-\mathsf E[x]}$, so the bound is at least $\Phi=\mathsf E[\tfrac1x]\,\frac{2+\mathsf E[x/(1+x)]}{2-\mathsf E[x]}$. With $\bar a=\mathsf E[a]$: $\mathsf E[1/a]\ge1/\bar a$, and $e(a)=\mathsf E_R[\frac{aR}{1+aR}]\ge a\,e(1)$ by concavity, hence $\Phi\ge\mathsf E[\tfrac1R]\,\frac{2/\bar a+e(1)}{2-\bar a/2}$, which is decreasing in $\bar a$ and equals $B(D)$ at $\bar a=1$. So within "positive mixture of shells, $\psi\propto\psi_0$" Theorem A is optimal, and never below $\frac{28}{9}$. ✔A9 (random mixtures).

Letting $\psi$ and $\psi_0$ differ helps a little. A sound cone LP (shell atoms $x^\kappa(a-x)_+^\kappa$, multipliers $1,X,X^2,1-y,2-y$, the $|P|\le1$ comparison) gives $4.548$ at quadratic degree in $D=7$ against $4.6355$, a $2\%$ gain. I did not certify it (exploratory, not in the script).

## 2. What the two rules can give at all (numerical)

Class: all pairs $(\psi,\psi_0)$ with $\psi=p^{k}\cdot$polynomial, $\psi_0=$ polynomial in $p$ (Chebyshev degree 6; $k=2$ for $D\le8$, $k=3$ otherwise), constraints $K(m^2,J)\ge0$ on 212 values of $z$, even $J\le1000$, the $J=\infty$ rows, the flat-space Bessel rows and $\psi_0(1)\ge0$. Floating-point LP (HiGHS). These numbers are the optimum of the method, not bounds on $g_0$.

| $D$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|
| LP optimum, degree 6 | 5.899 | 4.321 | 3.604 | 3.231 | 3.0001 | 2.865 | 2.779 |
| Theorem A, $B(D)$ | 6.170 | 4.636 | 4.125 | 3.871 | 3.718 | 3.616 | 3.544 |
| ratio | 1.046 | 1.073 | 1.145 | 1.198 | 1.239 | 1.262 | 1.275 |

✔B1–B4. Higher degree moves the optimum slowly (scratch runs, not in the script: $D=7$: $4.3203$ at degree 10; $D=9$: $3.220$ at degree 8; $D=10$: $2.9838$ at degree 10).

Consequences.
1. For $D\le9$ no functional of this class proves $g_0<3$. A bound valid "for all $D\ge7$" proved with $D=7$ kernels cannot be below $4.32$.
2. In $D=10$ the optimum is about $2.98$, so $<3$ needs a weight within $0.6\%$ of optimal. The optimal weights change sign ($\psi_0<0$ near $p=0$, $\psi(1)\ne0$), far outside the shell cone. A proof would be an interval-arithmetic certificate for a degree-10 kernel on $(z,J)\in(0,1]\times2\mathbb N$ including both asymptotic regimes, with a margin of $0.5\%$. That is a computer-assisted proof, not an elementary one, and I have not attempted it.
3. Nulls. The tower $X_1,X_2,\dots$ consists of the $t$-Taylor coefficients of the improved rule ([DSR] §8), so "with $X_4=0$" is already the pure two-rule class. The independent level-4 null $X_4'=\big\langle\frac{2\mathcal J^2(2\mathcal J^2-(5D-4))}{D(D-2)m^{10}}\big\rangle=0$ added with a free multiplier leaves the optimum unchanged: $D=7$: $4.3206\to4.3206$, $D=10$: $3.0001\to3.0001$, multiplier $\approx10^{-13}$ (✔B5); at degree 10 in $D=10$ the scratch run gave $2.98382\to2.98365$.

## 3. One loop in $D=4$

### 3.1 Two statements in the request that do not hold

1. **Nothing local runs at one loop.** In units of $f$, tree is $E^{-6}$, one loop is $G\,E^{-4}\times$logs, and $g_0,g_2,g_4$ multiply $E^0,E^4,E^8$. The one-loop $\mu$-dependence is carried by the non-polynomial structure $\sum_x x\ln(-x)$ (Theorem L3). By dimensional analysis a logarithm can multiply $g_0$ first at order $G^3$ (three loops) and $\sigma_2^2$ at order $G^7$.
2. **There is no fixed-$t$ absorptive part in $D=4$.** $\operatorname{Im}f^{(1)}(s,t)$ is $+\infty$ for every $t<0$ (Theorem L4): this is the Coulomb phase. So a $D=4$ dispersion relation "including the one-loop graviton cut" has a divergent right-hand side.

### 3.2 Inputs

$D=4-2\epsilon$, IR regularization $\epsilon<0$; $L_x=\ln(-x/\mu^2)$; $c_\Gamma=\frac{\Gamma(1+\epsilon)\Gamma(1-\epsilon)^2}{(4\pi)^{2-\epsilon}\Gamma(1-2\epsilon)}\to\frac1{16\pi^2}$. Literature inputs, not re-derived here:

- (I1) $\mathcal N=8$ one loop is a sum of three scalar boxes, $f^{(1)}=-i\,8\pi G\,[I_4(s,t)+I_4(s,u)+I_4(t,u)]$ (Green–Schwarz–Brink).
- (I2) $I_4(s,t)=\frac{i\,c_\Gamma}{st}\Big\{\frac{2}{\epsilon^2}\big[(-s)^{-\epsilon}+(-t)^{-\epsilon}\big]-\ln^2\frac{s}{t}-\pi^2\Big\}+O(\epsilon)$.
- (I3) Two-particle cut with the $\mathcal N=8$ state sum (Bern–Dixon–Dunbar–Perelstein–Rozowsky): $\operatorname{Im}f^{(1)}(s,t)=\frac{8\pi G}{4}\int d\Phi_2\,\big(\tfrac1{t_1}+\tfrac1{u_1}\big)\big(\tfrac1{t_2}+\tfrac1{u_2}\big)$, where $s^4f^{(0)}(s,t_1)f^{(0)}(s,t_2)=(\frac1{t_1}+\frac1{u_1})(\frac1{t_2}+\frac1{u_2})$ (✔C5a) and one factor $\frac12$ is for identical particles.

(I1)+(I2) and (I3) are independent; Theorem L2 shows that they agree, including sign and normalisation.

### 3.3 Theorems

**Theorem L1 (amplitude).** With (I1), (I2) and $s+t+u=0$,
$$\frac{f^{(1)}}{f^{(0)}}=8\pi G\,c_\Gamma\Big\{\frac{2}{\epsilon}\,\big(sL_s+tL_t+uL_u\big)+2\,\big(u\,L_sL_t+t\,L_sL_u+s\,L_tL_u\big)\Big\}+O(\epsilon),\qquad f^{(0)}=\frac{1}{stu}.$$
The $\epsilon^{-2}$ and $\pi^2$ terms cancel between the boxes. The pole is $\frac{G}{\pi\epsilon}\sum_xx\ln(-x)$, Weinberg's soft exponent. ✔C1, C1b, C2.

**Theorem L2 (absorptive part).** For $s>0>t,u$:
$$\operatorname{Im}f^{(1)}(s,t)=G\;\frac{s\,\Lambda-u\ln(-t/s)-t\ln(-u/s)}{stu},\qquad\Lambda=-\frac1\epsilon+\text{const}.$$
(a) From L1 with $\ln(-s)=\ln s-i\pi$: $\operatorname{Im}\{\cdot\}=-2\pi[\frac s\epsilon+u\ln(-t)+t\ln(-u)]$ (✔C4). (b) From (I3) in $D=4$ with an angular cutoff, $\frac1{t_1}\to-\frac{2}{s}\frac{1}{1+\delta-n\cdot n_1}$: the angular integral is $J(c,\delta)=\int_0^1\frac{4\pi\,d\alpha}{(1+\delta)^2-1+2\alpha(1-\alpha)(1-c)}$ in closed form (✔C5b), and $\frac{G}{2\pi s^2}[J(c)+J(-c)]$ equals the formula with $\Lambda=\ln\frac2\delta$, relative error $6\times10^{-11}$ at $\delta=10^{-12}$ (✔C5c). The pole coefficients agree: $\frac12\cdot\frac12\cdot4\cdot\big(-\frac{s}{tu}\big)\cdot\frac{1}{8\pi s\epsilon}=-\frac{2\pi c_\Gamma s}{\epsilon\,stu}$ (✔C5d). $\operatorname{Im}f^{(1)}>0$, as unitarity requires.

Forward limit: $\operatorname{Im}f^{(1)}\to\frac{G}{s|t|}\big[\Lambda+\ln\frac{|t|}{s}\big]$, i.e. $\operatorname{Im}\mathcal M^{(1)}\simeq8\pi G^2s^3\,\frac{\Lambda+\ln(|t|/s)}{|t|}$. This is the "$G^2s^4/t$ with $\ln(-t/\mu^2)$" of the request (one power of $s$ fewer). ✔C6.

**Theorem L3 (IR running).** Under $\mu^2\to\mu^2e^{\ell}$ the pole term of L1 is unchanged (because $s+t+u=0$) and the finite remainder $F=2(uL_sL_t+tL_sL_u+sL_tL_u)$ obeys
$$\frac{\partial F}{\partial\ln\mu^2}=2\,\big(s\ln(-s)+t\ln(-t)+u\ln(-u)\big).$$
The right-hand side contains $t\ln(-t)$ with unit coefficient and is not a polynomial; no coefficient of the analytic part of $f$ depends on $\mu$ at this order. ✔C3, C3b. What "runs" is the split between the exponentiated soft factor and its remainder.

**Theorem L4 (obstruction in $D=4$).**
(i) For every fixed $t<0$ and $s>0$, $\operatorname{Im}f^{(1)}(s,t)\to+\infty$ linearly in $\Lambda$ as the regulator is removed (✔C6). Every fixed-$t$ dispersive sum rule therefore receives a divergent $O(G)$ relative correction from the cut $0<s'<M^2$.
(ii) Removing the divergence by Weinberg's factor does not rescue the dispersion relation: with $W=\frac{G}{\pi\epsilon}\sum_xx\ln(-x)$, at fixed $t$ and $|s|\to\infty$ in the upper half plane $\operatorname{Re}(-W)=\frac{G}{|\epsilon|}\operatorname{Im}s\,(1+o(1))$, so $e^{-W}f$ grows exponentially (✔C7). No finite number of subtractions closes the contour, and the growth rate diverges as $\epsilon\to0$.

Consequently the tree-level $D=4$ results of this project (`unconditional_4d_ir.md`, `unconditional_4d_spinning.md`) are statements at leading order in $GM^2$ with an explicit IR cutoff; a fixed-$t$ theorem that includes the graviton loop does not exist in this framework. In $D>4$ the absorptive part is finite ($\epsilon<0$ fixed).

**Theorem L5 (the form a correct loop-level statement takes; abstract).** Let $D>4$ and split the cut at $M^2$. For any pair of weights with $K(m^2,J)\ge0$ on $m^2\ge M^2$,
$$\int\psi\,\mathcal P(p)\,dp-\int\psi_0\,\mathcal G(p)\,dp=\langle K\rangle_{m^2\ge M^2}\ \ge0,$$
where $\mathcal P,\mathcal G$ are the same two contour functionals evaluated on the circle $|s|=M^2$ of the full amplitude. At tree level $\mathcal P=p^{-2}$, $\mathcal G=g_0$. With loops they differ from these by the dispersive integrals of $\operatorname{Im}f$ over $0<s'<M^2$, of relative size $8\pi GM^{D-2}$; by Cauchy's theorem their derivative with respect to the radius is the discontinuity at that radius, which is the only sense in which the bounded quantities "run". I have **not** evaluated these integrals: the improved rule uses forward-limit subtractions that have to be redone on the loop cut. In $D=4$ they are $\propto\Lambda$ by L4.

## 4. Lean-ready statements

Existing: `gegenbauer7_intrinsic_sphere_identity`, `x_mul_gegenbauerP_succ`, `abs_gegenbauerP_le_one`, `gegenbauerP_dim_step`.

1. `shell_pos (D) (J) (z)`: $0<z\le1\Rightarrow\int_0^1x^\kappa(1-x)^\kappa P^{(D)}_J(1-2zx)\,dx=\mathrm B(\kappa+1,\kappa+1)\,[P^{(D)}_J(\sqrt{1-z})]^2$. **New dependency for $D\ne7$.** $D=9,11$: polynomial identities, same proof pattern as $D=7$. Even $D$: Gegenbauer's product formula with half-integer $\lambda$.
2. `kernel_decomp`: (1.3), a field identity in $(C,s,y,z,P)$, valid for $y\ne\pm1$.
3. `gap_nonneg`: $0\le y<1$, $s\le1\Rightarrow\frac{2-y}{1-y}-(2+sy)=\frac{y(1-s(1-y))}{1-y}\ge0$.
4. `F_eq`: $\frac{2-y}{1-y}-\frac{2y^2}{1-y^2}=2+\frac{y}{1+y}$.
5. `tangent`: $\frac{x}{1+zx}=\frac{h}{1+zh}+\frac{x-h}{(1+zh)^2}-\frac{z(x-h)^2}{(1+zx)(1+zh)^2}$.
6. `A_rat`: $\frac12\big(\frac{14}{3}-4z^2-\frac{z^2}{1+z/2}\big)=\frac{(1-z)(6z^2+21z+14)}{3(z+2)}$.
7. `moments`: $\mathsf E[x]=\frac12$, $\mathsf E[1/x]=\frac{2(D-4)}{D-5}$.
8. `g0_le_rational (D≥6)`: $g_0\le\frac{28}{9}\frac{D-4}{D-5}$ from 1–7, the ladder and $|P_J|\le1$.
9. `g0_le_floor`: $g_0\le\frac43(2+e_\beta)\frac{D-4}{D-5}$, needing in addition $s(z)\le s(1)+1-z$ and the value of $e_\beta$ (table in §1.1; $D=7$: $\int_0^16x^2(1-x)/(1+x)\,dx=12\ln2-8$; $D=9$: $\frac{167}{2}-120\ln2$).
10. `box_sum`: Theorem L1 as a polynomial identity in $(s,t,L_s,L_t,L_u,\epsilon^{-1})$ with $u=-s-t$.
11. `ir_running`: Theorem L3, same ring.
12. `J_closed`: $\int_0^1\frac{d\alpha}{a+b\alpha(1-\alpha)}=\frac{2}{\sqrt{b(b+4a)}}\ln\frac{\sqrt{b+4a}+\sqrt b}{\sqrt{b+4a}-\sqrt b}$ for $a,b>0$.

## 5. Assumptions and open points

- Theorem A inherits the hypotheses of [HU] Theorem 4.1 and of [DSR] (8.1); nothing new is assumed. For $D\ne7$ the proof rests on (1.2), checked to 38 digits and exactly for $D=7,9,11$, but not formalized.
- §2 is floating-point; residual violations on an independent check grid are of order $10^{-3}$ at $J=1500$ (quadrature). The table is evidence about the method, not a result about $g_0$.
- §3 relies on (I1)–(I3) from the literature; their mutual consistency is checked, their derivation is not. L5 is a statement of form; the loop correction to the bounds of §1 in $D>4$ is not computed.
- Not done: a computer-assisted $D=10$ proof below 3; certification of the $2\%$ two-shape improvement of §1.4.

## 6. Verification log

`cd theory/verify && ../../python/.venv/bin/python verify_shot3.py` → `38 checks passed, 0 failed`, exit 0. A1–A9 Theorem A; B1–B5 LP optimum and nulls; C1–C7 one loop. `--dump <path>` writes the constants.
