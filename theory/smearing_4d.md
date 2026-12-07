# Smeared functionals and the $D=4$ graviton pole

**Owner:** `theorist-fable`. Conventions and notation as in `dispersion_sum_rules.md` (referred to as **[DSR]**): $M=1$, $8\pi G=1$, $t=-p^2$, $\langle\cdot\rangle$ the positive heavy average, $P_J\equiv P_J^{(D)}$.
**Verification:** every formula marked ✔ is checked by `theory/verify/verify_smearing.py` (159 checks, all pass; about 2 minutes); the $\Psi_0$ series of §2 is checked in block F5 of `verify_functionals.py`.

---

## 0. Summary

1. The only sum rule that sees $8\pi G$ is $B_{-2}$: $\ \dfrac{1}{p^2}=\big\langle(2m^2-p^2)P_J(1-\tfrac{2p^2}{m^2})\big\rangle$, $0<p<1$. It cannot be expanded at $p=0$, in any $D$. It must be integrated against a wavepacket $\psi(p)$ on $[0,p_{\max}]$, $p_{\max}\le1$.
2. Positivity at large impact parameter $b=2J/m$ forces $\lim_{p\to0}\psi(p)/p^{D-3}>0$ (possibly $+\infty$): a positive wavepacket cannot vanish faster than $p^{D-3}$ (§4). The action on the pole, $\int\psi/p^2$, can then converge iff $D>4$.
3. **$D=4$ obstruction (Theorem 4.1).** No nonzero regular wavepacket has both a finite action on $1/p^2$ and a non-negative action on all heavy states. The pole action of any positive functional diverges like $h(0)\log(1/\mu_{\rm IR})$.
4. **Resolution.** In $D=4$ every absolute bound carries an infrared logarithm. Three equivalent regulated formulations are given in §5; the physical content is the pair $(c_{\log},c_{\rm fin})$ in
$$g_0\;\le\;\frac{8\pi G}{M^6}\Big[c_{\log}\,\log\frac{M}{\mu_{\rm IR}}+c_{\rm fin}\Big],$$
with $c_{\log}=h(0)/c_0$ regulator-independent.
5. **What needs no smearing at all.** Every bound homogeneous in the contact coefficients (ratios such as $g_2/g_0$, $g_3/g_0$, $g_3/g_2$) uses only $B_{k\ge0}$, which are pole-free and forward-expandable ([DSR] §5–7). Those bounds hold verbatim in $D=4$, with no infrared sensitivity at tree level.
6. **An exactly solvable regulator (new).** Truncating the Virasoro–Shapiro spectrum at level $N$ replaces the pole by $\mathcal{P}_N(p)=\big(1-[(1-p^2)_N/N!]^2\big)/p^2$ exactly (§6).

---

## 1. Smeared sum rules

For a wavepacket $\psi$ on $[0,q]$, $q\le1$, integrate $B_{-2}(-p^2)$ ([DSR] (3.4)):

$$\int_0^{q}\!dp\,\frac{\psi(p)}{p^2}\;=\;\Big\langle\Psi_{-2}[\psi](m^2,J)\Big\rangle,\qquad \Psi_{-2}[\psi](m^2,J):=\int_0^{q}\!dp\,\psi(p)\,(2m^2-p^2)\,P_J\!\Big(1-\frac{2p^2}{m^2}\Big). \tag{1.1}$$

Exchanging $\int dp$ with the heavy average is legitimate whenever the right side converges absolutely; for VS each level contributes non-negatively for $p<1$ before partial-wave decomposition, so monotone convergence applies.

To bound $g_0$ one adds the improved $B_0$ family ([DSR] (8.1)) with a second wavepacket $\psi_0$:

$$g_0\int_0^q\!dp\,\psi_0(p)=\Big\langle\Psi_0[\psi_0]\Big\rangle,\qquad
\Psi_0[\psi_0]:=\int_0^q\!dp\,\psi_0(p)\Big[\frac{2m^2-p^2}{m^2(m^2-p^2)}P_J\!\Big(1-\frac{2p^2}{m^2}\Big)-\frac{2p^4}{m^2(m^4-p^4)}\Big]. \tag{1.2}$$

**Dual statement.** If $\Psi_{-2}[\psi]-\Psi_0[\psi_0]\ge0$ for all $m^2\ge1$ and all even $J$, and $c_0:=\int\psi_0>0$, then

$$g_0\;\le\;\frac{1}{c_0}\int_0^q\!dp\,\frac{\psi(p)}{p^2}. \tag{1.3}$$

More generally one may add any forward null constraints $X_n^{[k]}$ and sum rules $S_{k,i}$ of [DSR] with real coefficients.

A convenient special case, $\psi_0=(1-p^2)\psi$: with $z=1/m^2$, $y=p^2z$ (✔ symbolic),

$$(2m^2-p^2)\Big[1-\frac{1-p^2}{m^2(m^2-p^2)}\Big]=\frac{(1-z)(2-y)(1+z-y)}{z\,(1-y)}\;\ge0,$$

so the combined kernel is

$$K[\psi](m^2,J)=\int_0^q\!dp\,\psi(p)\Big[\frac{(1-z)(2-y)(1+z-y)}{z(1-y)}P_J(1-2y)+\frac{2(1-p^2)\,p^4}{m^2(m^4-p^4)}\Big], \tag{1.4}$$

a manifestly non-negative prefactor times $P_J$, plus a strictly positive remainder. This is the form used in `lean/GravBootstrap/Bounds.lean` (`g0_upper_grav_Dge5`) and `GravityCert.lean`.

---

## 2. Polynomial basis integrals (exact, rational)

For $\psi(p)=p^n$ define

$$I^{(D)}_n(m^2,J;q):=\int_0^q\!dp\;p^n\,P^{(D)}_J\!\Big(1-\frac{2p^2}{m^2}\Big).$$

Using $P_J^{(D)}(1-2z)={}_2F_1(-J,J+D-3;\tfrac{D-2}{2};z)$ and integrating termwise (✔ against quadrature for $D=4,5,10$):

$$\boxed{\;I^{(D)}_n(m^2,J;q)=q^{\,n+1}\sum_{j=0}^{J}\frac{(-J)_j\,(J+D-3)_j}{\big(\tfrac{D-2}{2}\big)_j\;j!}\;\frac{(q^2/m^2)^j}{n+1+2j}
=\frac{q^{n+1}}{n+1}\;{}_3F_2\!\Big(-J,\;J+D-3,\;\tfrac{n+1}{2};\;\tfrac{D-2}{2},\;\tfrac{n+3}{2};\;\frac{q^2}{m^2}\Big)\;}$$

In the notation of [DSR] (4.1), $\frac{(-J)_j(J+D-3)_j}{((D-2)/2)_j\,j!}=(-1)^jv^{(D)}_{J,j}$, so

$$I_n^{(D)}(m^2,J;q)=q^{n+1}\sum_{j=0}^{J}(-1)^j\,v^{(D)}_{J,j}\,\frac{(q^2/m^2)^{j}}{n+1+2j}.$$

For rational $q$, $m^2$ this is an exact rational number, and for fixed $J$ a polynomial of degree $J$ in $z=1/m^2$. Then

$$\Psi_{-2}[p^n]=2m^2\,I_n-I_{n+2},\qquad \int_0^q\frac{p^n}{p^2}dp=\frac{q^{n-1}}{n-1}\ (n>1),\qquad \Psi_{-2}\big[p^n(1-p/a)^N\big]=\sum_{r=0}^N\binom Nr(-a)^{-r}\,\Psi_{-2}[p^{n+r}]\Big|_{q=a}.$$

For (1.2) the factor $\frac{1}{m^2(m^2-p^2)}=\sum_{r\ge0}p^{2r}z^{r+2}$ gives $\Psi_0[p^n]=\sum_{r\ge0}z^{r+2}\big(2m^2I_{n+2r}-I_{n+2r+2}\big)-2\sum_{r\ge0}z^{2r+3}\frac{q^{n+4r+5}}{n+4r+5}$, geometrically convergent since $q^2z\le q^2<1$ (✔ against quadrature: block F5 of `verify_functionals.py`).

Exact example (✔, reproduces `fourD_smear_counterexample_J4`): $D=4$, $\psi=p^3(1-p)^4$, $m^2=1$, $J=4$: $\ \Psi_{-2}=-\dfrac{2047}{3063060}<0$.

---

## 3. Impact-parameter limit

For $m\to\infty$ with $b:=2J/m$ fixed (✔ for $D=4,5,6,10$):

$$\boxed{\;P^{(D)}_J\!\Big(1-\frac{2p^2}{m^2}\Big)\;\longrightarrow\;\mathcal{K}_D(bp):=\Gamma\!\big(\tfrac{D-2}{2}\big)\Big(\frac{bp}{2}\Big)^{\frac{4-D}{2}}J_{\frac{D-4}{2}}(bp),\qquad \mathcal{K}_D(0)=1\;}$$

$\mathcal{K}_4(x)=J_0(x)$, $\mathcal{K}_5(x)=\sin x/x$, $\mathcal{K}_6(x)=2J_1(x)/x$. The error is $O(1/J)$ with $b=2J/m$ and $O(1/J^2)$ with the shifted variable $b=(2J+D-3)/m$ (✔ both rates). $\mathcal{K}_D(b|\vec p\,|)$ is the Fourier kernel of a radial function in the $D-2$ transverse dimensions.

Hence at large mass

$$\Psi_{-2}[\psi](m^2,J)=2m^2\,\widehat\psi_D(b)+O(m^0),\qquad \widehat\psi_D(b):=\int_0^q\!dp\;\psi(p)\,\mathcal{K}_D(bp), \tag{3.1}$$

while every other ingredient is parametrically smaller at fixed $b$: $\Psi_0=O(m^{-2})$, and a level-$n$ forward sum rule $m^{-2(n+1)}c_{k,i}(\mathcal{J}^2)$ with $i\le n$ is $O(m^{-2}b^{2i})$. Therefore

> **Necessary condition.** Any functional of the form (1.3) (with arbitrary finite admixture of $B_{k\ge0}$ sum rules) that is non-negative on all heavy states has $\widehat\psi_D(b)\ge0$ for all $b\ge0$.

*Proof.* For any $b>0$ take even $J_k\to\infty$, $m_k=2J_k/b$; divide the kernel by $2m_k^2$ and take the limit. $\square$

---

## 4. Small-$p$ behaviour, large-$b$ tails, and the obstruction

### 4.1 The sign table

If $\psi(p)\simeq p^{a}$ as $p\to0$, the large-$b$ tail of $\widehat\psi_D$ is governed by (✔ via the exact Gaussian-wavepacket transform $\int_0^\infty p^ae^{-p^2}\mathcal{K}_D(bp)dp=\tfrac12\Gamma(\tfrac{a+1}2)\,{}_1F_1(\tfrac{a+1}2;\tfrac{D-2}2;-\tfrac{b^2}4)$)

$$\boxed{\;\widehat\psi_D(b)\;\simeq\;T_D(a)\;b^{-a-1},\qquad T_D(a)=\frac{2^{a}\,\Gamma\!\big(\tfrac{D-2}{2}\big)\,\Gamma\!\big(\tfrac{a+1}{2}\big)}{\Gamma\!\big(\tfrac{D-3-a}{2}\big)}\;}$$

plus oscillating terms from the upper endpoint (suppressed as $b^{-c-(D-1)/2}$ if $\psi\sim(q-p)^c$ there).

| | $-1<a<D-3$ | $a=D-3$ | $D-3<a<D-1$ | $D-1<a<D+1$ |
|---|---|---|---|---|
| sign of $T_D(a)$ | $+$ | $0$ (tail beyond all powers) | $-$ | $+$ |

Convergence of the pole action $\int_0\psi/p^2$ needs $a>1$. A non-negative tail with convergent pole action needs $1<a\le D-3$: possible iff $D\ge5$ ($D=5$: $1<a\le2$). In $D=4$: $1<a<3$ gives $T_4(a)<0$, e.g. $T_4(2)=-1$ (✔).

### 4.2 The $D=4$ obstruction

**Theorem 4.1.** Let $h:[0,q]\to\mathbb{R}$ be continuous, $\psi(p)=p\,h(p)$, and $\widehat\psi(b)=\int_0^q\psi(p)J_0(bp)\,dp$. If $\widehat\psi(b)\ge0$ for all $b\ge0$, then

$$h(0)=\int_0^\infty b\,db\;\widehat\psi(b)\;\in[0,\infty),$$

and $h(0)=0$ only if $\psi\equiv0$. Consequently, if moreover $\int_0^q\psi(p)\,p^{-2}dp$ converges absolutely (which forces $h(0)=0$), then $\psi\equiv0$.

*Proof.* For $\varepsilon>0$, $\int_0^\infty b\,db\,e^{-\varepsilon b^2}J_0(bp)=\frac{1}{2\varepsilon}e^{-p^2/4\varepsilon}$. By Fubini (the Gaussian makes everything absolutely convergent)
$$\int_0^\infty b\,db\,e^{-\varepsilon b^2}\,\widehat\psi(b)=\int_0^q dp\;p\,h(p)\,\frac{e^{-p^2/4\varepsilon}}{2\varepsilon}\;\xrightarrow[\varepsilon\to0]{}\;h(0),$$
because $p\,e^{-p^2/4\varepsilon}/2\varepsilon$ is an approximate identity at $p=0^+$ of unit mass (✔ numerically for $h=(1-p)^3$ and $h=p(1-p)^4$). If $\widehat\psi\ge0$, the left side increases monotonically to $\int_0^\infty b\,\widehat\psi(b)\,db$ as $\varepsilon\downarrow0$, proving the formula. If $h(0)=0$ then $\widehat\psi=0$ almost everywhere, hence everywhere (it is continuous), hence $\psi=0$ by uniqueness of the Hankel transform. $\square$

Combined with the necessary condition of §3:

> **Corollary ($D=4$).** There is no nonzero functional of the form (1.3), with continuous $\psi(p)/p$, that is non-negative on all heavy states and has a finite action on the graviton pole. Equivalently, every positive functional has $\psi(p)=h(0)\,p+o(p)$ with $h(0)>0$, and its pole action diverges as $h(0)\log(1/p_{\rm IR})$.

The same argument in general $D$ (with $\int_0^\infty b^{D-3}e^{-\varepsilon b^2}\mathcal{K}_D(bp)\,db=\tfrac12\Gamma(\tfrac{D-2}2)\,\varepsilon^{-\frac{D-2}{2}}e^{-p^2/4\varepsilon}$) gives $h(0)=\big[2^{D-4}\Gamma(\tfrac{D-2}{2})^2\big]^{-1}\int_0^\infty b^{D-3}\,\widehat\psi_D(b)\,db>0$ with $h=\psi/p^{D-3}$ (✔); the pole action $\int h\,p^{D-5}dp$ is then finite for $D\ge5$ — no obstruction.

Concrete instance (✔): the $D\ge5$ weight $\psi=p^2(1-p/a)^4$, $a=\tfrac9{10}$, has $K\ge0$ on the whole test grid for $D=5,6,10$, and in $D=4$ is negative, e.g. at $(m^2,J)=(3,8)$.

This is the content of arXiv:2102.08951 §3.7; the statement and proof above are self-contained.

---

## 5. Regulated formulations in $D=4$

All three introduce one infrared scale; they differ only in $c_{\rm fin}$.

### (R1) Screened pole

**Assumption R1($\mu$).** The low-energy side of $B_{-2}$ is $\dfrac{1}{p^2+\mu^2}$ instead of $\dfrac1{p^2}$, with $0<\mu\ll1$, and the heavy side is unchanged.

Then wavepackets $\psi=p\,h(p)$ with $h(0)>0$ are admissible, and for $h$ Lipschitz on $[0,a]$

$$\int_0^a\!dp\,\frac{p\,h(p)}{p^2+\mu^2}=h(0)\,\log\frac{a}{\mu}+\int_0^a\!dp\,\frac{h(p)-h(0)}{p}+O(\mu). \tag{5.1}$$

Exact basis integrals $A_n(\mu):=\int_0^1\frac{p^n}{p^2+\mu^2}dp$ (✔):

$$A_1=\tfrac12\log\!\big(1+\mu^{-2}\big),\qquad A_2=1-\mu\arctan(1/\mu),\qquad A_n=\frac{1}{n-1}-\mu^2A_{n-2}\quad(n\ge3).$$

The resulting bound from (1.3) is

$$g_0\le c_{\log}\,\log\frac1\mu+c_{\rm fin}+O(\mu),\qquad c_{\log}=\frac{h(0)}{c_0},\qquad c_{\rm fin}=\frac{1}{c_0}\Big[h(0)\log a+\int_0^a\frac{h(p)-h(0)}{p}dp\Big]. \tag{5.2}$$

*Worked example* (the certificate in `GravityCert.lean`, `g0_upper_screened_4d`): $\psi=p(1-p)^3$, $\psi_0=\psi(1-p^2)$, $a=1$. Then $c_0=\tfrac3{70}$ (✔), $h(0)=1$, $\int_0^1\frac{(1-p)^3-1}{p}dp=-\tfrac{11}{6}$ (✔: $\int_0^1\frac{p(1-p)^3}{p^2+\mu^2}dp=\log\frac1\mu-\frac{11}6+O(\mu)$), so

$$g_0\le\frac{70}{3}\Big(\log\frac1\mu-\frac{11}{6}\Big)+O(\mu),$$

which sharpens the constant of the Lean statement $g_0\le\frac{70}3\log\frac1\mu$ (valid for all $\mu\le\frac12$, ✔). The kernel (1.4) for this weight is non-negative on the test grid $m^2\in[1,100]$, $J\le80$ (✔); the all-$(m,J)$ proof is the Askey argument of `analytic_functionals.md` §5 on $S^2$.

**The optimisation problem that defines $c_{\log}$.** Minimise $h(0)$ over $(\psi,\psi_0,\text{null-constraint coefficients})$ subject to $c_0=1$ and positivity on all heavy states. This is independent of $\mu$ and of the regulator. (Reported numerically by `sdp-neon-3`: $c_{\log}\approx9.76$.)

### (R2) Impact-parameter cutoff

**Assumption R2($b_{\max}$).** Heavy states with $b=2J/m>b_{\max}$ are discarded (their total contribution to the functional is assumed non-negative or negligible).

Then $\psi\sim p^{a}$ with $1<a<3$ is admissible: the pole action is finite, and the negative tail $T_4(a)b^{-a-1}$ only matters beyond $b_{\max}$. Optimal functionals have pole action growing like $\log b_{\max}$, with the same $c_{\log}$; $\mu\leftrightarrow1/b_{\max}$ up to an $O(1)$ factor absorbed in $c_{\rm fin}$. The assumption is not satisfied exactly by any amplitude with a graviton pole (the large-$b$ states are what build the pole), so R2 is a statement about an IR-modified theory, like R1.

### (R3) Dimensional continuation

In $D=4+\epsilon$ the window $1<a\le1+\epsilon$ opens: $\psi=p^{1+\epsilon}h(p)$ gives pole action $h(0)\,a^{\epsilon}/\epsilon+\dots$, i.e. $\log(1/\mu)\leftrightarrow1/\epsilon$.

### What is and is not infrared safe

- **Safe:** all homogeneous bounds among $g_{a,b}$ (they never touch $B_{-2}$); the coefficient $c_{\log}$.
- **Regulator dependent:** $c_{\rm fin}$, hence any absolute number for $g_0M^6/8\pi G$ in $D=4$.

---

## 6. Virasoro–Shapiro: an exactly solvable infrared regulator

**Proposition 6.1 (telescoping; ✔ exact rationals, $N\le40$).** For every $t$ and $N\ge1$

$$\boxed{\;\sum_{n=1}^{N}(2n+t)\left[\frac{(t+1)_{n-1}}{n!}\right]^2=-\frac{1}{t}\left(1-\left[\frac{(t+1)_N}{N!}\right]^2\right)\;}$$

*Proof.* Induction on $N$: the right side increases by $-\frac1t\big[\frac{(t+1)_{N-1}}{N!}\big]^2\big(N^2-(t+N)^2\big)=(2N+t)\big[\frac{(t+1)_{N-1}}{N!}\big]^2$; at $N=1$ both sides equal $2+t$. $\square$

Since $(t+1)_N/N!\sim N^{t}/\Gamma(1+t)$ (✔), the remainder vanishes as $N^{2t}$ for $t<0$, reproducing $B_{-2}$; and it exhibits precisely how the pole is assembled:

$$\Big\langle(2m^2-p^2)P_J\Big\rangle_{{\rm VS},\ n\le N}=\mathcal{P}_N(p):=\frac{1-\big[(1-p^2)_N/N!\big]^2}{p^2},\qquad \mathcal{P}_N(0)=2H_N,\qquad \mathcal{P}_N(p)\xrightarrow[N\to\infty]{}\frac1{p^2}\ \ (p>0).$$

($\mathcal{P}_N(0)=2H_N=\langle2m^2\rangle_{n\le N}$ ✔.) So the VS spectrum truncated at level $N$ is a finite positive spectrum (non-negative Legendre coefficients, even spins $\le2N-2$) that satisfies a screened graviton sum rule with $0\le\mathcal{P}_N(p)\le\min(p^{-2},2H_N)$; effectively $\mu_{\rm IR}^2\sim1/(2\log N)$. It is a concrete model of R1 in which nothing is assumed.

Consequences:

- **VS versus the $D\ge5$ functional (✔).** With $\psi=p^2(1-p/a)^4$, $a=\frac9{10}$: every level contributes positively to $\langle K\rangle$; the partial sum through $n=400$ is $0.03578$, still far below $C_G-c_0g_0^{\rm VS}=\frac a5-\frac{a^3(6-a^2)}{630}2\zeta(3)=0.16556$, and adding the exact remainder $\int\psi\,[p^{-2}-\mathcal{P}_{400}]$ closes the identity to $10^{-8}$. Four fifths of the graviton pole comes from levels above 400: the convergence is only logarithmic, as it must be for a pole built at large impact parameter.
- **No finite spectrum has a graviton pole.** For finitely many states $\langle(2m^2+t)P_J\rangle$ is a polynomial in $t$, bounded on $(-1,0)$ by $\langle2m^2\rangle$, whereas $-1/t$ is unbounded. More generally bounded spin is impossible: if $\rho_J=0$ for $J>J_{\max}$, convergence of $B_{-2}$ at one $t_0<0$ forces $\langle m^2\rangle<\infty$ (because $P_J(1+2t_0/m^2)\ge\frac12$ once $m^2\ge 2v_{J_{\max},1}|t_0|$), and then the right side stays finite as $t\to0$. A graviton pole requires unbounded spin.
- **Lean modelling note.** `Spectrum D` is a finite list, so the exact family $B_{-2}(t)$, $t\in(-1,0)$, can never be imposed on it. The existing theorems correctly take a *single* smeared (or screened) identity `hsum` as hypothesis. A fully faithful formalisation needs a general positive measure; for finite lists, Proposition 6.1 supplies honest witnesses of the screened hypothesis.

---

## 7. Checklist for certifying positivity of a smeared kernel

For a candidate kernel $K(m^2,J)$ of the form (1.4):

1. **Low side:** $\int\psi/p^2$ (or the screened version) and $c_0$ in closed form (§2, §5).
2. **Large mass, fixed $b$:** $\widehat\psi_D(b)\ge0$; small-$p$ exponent $a=D-3$ (or in the positive window of §4.1); order of vanishing at $p=q$ high enough that endpoint oscillations do not beat the power tail.
3. **All $(m,J)$ at once (preferred):** show the angular profile is a positive-definite function on $S^{D-2}$ via the Askey criterion (`analytic_functionals.md` §5); then no case analysis in $J$ is needed. $D>5$ follows from $D=5$ because $P^{(D)}_J=\sum_L\kappa_{J,L}P^{(5)}_L$ with $\kappa\ge0$ (✔ exact, $J\le12$).
4. **Fallback (finite $J$):** for each $J\le J_0$, $K$ is a polynomial in $z=1/m^2\in(0,1]$ after clearing the denominators of (1.4) (§2); certify by Bernstein coefficients or Sturm sequences.

---

## 8. Verification log (`theory/verify/verify_smearing.py`)

| block | content | result |
|---|---|---|
| S1 | basis integrals $I_n^{(D)}$: finite sum vs quadrature vs ${}_3F_2$; exact $-\frac{2047}{3063060}$ | pass ($\le10^{-22}$; ${}_3F_2$ at unit argument only to $10^{-15}$, an `mpmath` limitation) |
| S2 | impact-parameter limit, $O(1/J)$ and $O(1/J^2)$ rates, $D=4,5,6,10$ | pass |
| S3 | $T_D(a)$ tail and sign table via the exact ${}_1F_1$ transform | pass |
| S4 | Gaussian-regulated zero-mode identity of Theorem 4.1 ($D=4$); the general-$D$ regulated Hankel kernel and the constant $[2^{D-4}\Gamma(\frac{D-2}2)^2]^{-1}$ for $D=4,5,6,10$ | pass |
| S5 | screened-pole integrals $A_n(\mu)$, $\log\frac1\mu-\frac{11}6$ asymptotics | pass |
| S6 | identity behind (1.4); low sides $\frac a5$, $\frac{a^3(6-a^2)}{630}$, $\frac{3}{70}$; $K\ge0$ on grids ($D=5,6,10$; $D=4$ screened); failure of the $D\ge5$ weight in $D=4$; VS level-by-level partial waves and monotone partial sums | pass |
| S7 | Gegenbauer connection coefficients $\kappa_{J,L}\ge0$ | pass (exact) |
| S8 | Proposition 6.1 (exact), its asymptotics, $\mathcal{P}_N(0)=2H_N$ | pass |

Grid checks of positivity are evidence, not proof; the proofs are the certificates referenced in `analytic_functionals.md` §5.
