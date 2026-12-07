# $gX_1\to gX_1$: the string's amplitude $k_{\rm VS}$, its partial waves, and its dispersion relation

**Owner:** `theorist-fable`. Conventions of `RESEARCH_SPEC.md` ($8\pi G=1$, $M=1$); notation of `mixed_system.md` (**[MS]**), `five_point_uniqueness.md` (**[5U]**), `uniqueness_siege.md` (**[US]**).
**Verification:** `theory/verify/verify_mixed_k.py`, 87 checks, all pass. ✔ marks a statement checked there. **[lit]** is taken from the literature, **[arg]** is argued here and not tested beyond the string.
**Status:** $k_{\rm VS}$ is derived (§2) and confirmed by three independent universal residues and by rank one on the whole leading trajectory (§3). `verifier-neon-2` reports an independent derivation agreeing to $10^{-46}$ (board #6500). §4 gives the sum rules; §5 the specification for the semidefinite problem; §6 a first consequence.

**Two statements of [MS] §6 are wrong and are corrected here.** $k$ is *not* symmetric under $s\leftrightarrow u$, and the pole with residue $\lambda_1^2$ sits at $u=0$, not at $s=0$ (§1). [MS] §1 also assumed $SU(8)$; the string has only $SU(4)\times SU(4)$, which changes what the $u$-channel contains but not the $2\times2$ system (§1.3).

---

## 0. Verdict

| question | answer | status |
|---|---|---|
| What is $k_{\rm VS}$? | $k_{\rm VS}=(2-s-st)^2\,\dfrac{\Gamma(1-s)\Gamma(-t)\Gamma(-u)}{\Gamma(s)\Gamma(1+t)\Gamma(1+u)}$ on $s+t+u=2$ | §2 ✔ |
| Is $\sigma_{n,2n-2}=1$? | Yes, exactly for $n=2..25$ and proved for all $n$. | §3 ✔ |
| Is $0<\sigma\le1$ below the leading trajectory? | Yes, $0<\sigma<1$ for every even $J<2n-2$, $n\le25$; largest $0.9754$ at $(25,46)$. | §3 ✔ |
| Is $k$ crossing symmetric? | No. The $s$-channel ($h^+\varphi$) carries the densities tied to $f$ and $\hat h$; the $u$-channel ($h^+\bar\varphi$) carries the graviton pole and separate non-negative densities. There are no null constraints. | §1 |
| What bounds $\rho^k$ from above? | $\sum_{n\ge2}(n-1+t)\rho_n(t)+\sum_{m\ge2}(m-1)\tilde\rho_m(t)=\lambda_1^2-\dfrac1t$, all weights non-negative for $-1<t<0$. | §4 ✔ |
| Does the $2\times2$ system exclude the $K=3$ survivor? | In its four-dimensional form, not in $D=10$: the whole $D=10$ window passes with the string's own $k$ and an explicit $\hat h$ ($n\le20$). | §6 ✔ |

---

## 1. The amplitude

### 1.1 Definition

$\varphi$ is the bottom state of the long multiplet $X_1$ (annihilated by all sixteen $Q^I_\alpha$), $\bar\varphi$ its top state. With all momenta incoming,
$$M(h^{+}_1,\varphi_2,h^{-}_3,\bar\varphi_4)=\langle3|p_2|1]^4\;k(s,t,u),\qquad s=(p_1+p_2)^2,\ t=(p_1+p_3)^2,\ u=(p_1+p_4)^2,\quad s+t+u=2,$$
$$\langle3|p_2|1]\langle1|p_2|3]=su-1.$$
Read in the $s$-channel this is $h^+\varphi\to h^+\varphi$. The state $|h^+\varphi\rangle$ is annihilated by every $Q$, so it is a superposition of *bottom* states of the exchanged long multiplets, with helicity $2$ along the collision axis. $|h^+h^+\rangle$ is the same kind of state in $g\otimes g$, with helicity $0$. Hence the three functions $f$, $\hat h$, $k$ are the entries of one Gram matrix over the multiplets $Y$ at $(n,J)$, and [MS] (1.1) holds. This uses the supersymmetry algebra only, no R-symmetry.

Read in the $u$-channel the same function is $h^+\bar\varphi\to h^+\bar\varphi$. It is diagonal, so its residues are non-negative, but $|h^+\bar\varphi\rangle$ is not $Q$-closed: it overlaps with descendants, and its densities $\tilde\rho$ are not the $\rho^k$ of the $s$-channel.

Exchanging the two gravitons maps $k$ to the amplitude with $\varphi\leftrightarrow\bar\varphi$, i.e. to itself with $s\leftrightarrow u$ *and* the roles of the channels exchanged. That is a relabelling, not a constraint. **$k$ has no crossing equation of its own.**

### 1.2 Poles

The three-point amplitude of two gravitons and $X_1$ is $\lambda_1\delta^{16}(Q)/\langle12\rangle^4$, unique; its components are $(h^-,h^-,\varphi)$ and $(h^+,h^+,\bar\varphi)$ at the two ends.

| pole | residue of $k$ (as $\rho/(\text{mass}^2-\text{channel})$) | reason |
|---|---|---|
| $s=0$ | none ✔ | $(h^+,\varphi,P)$ has Grassmann degree $\le8<16$ |
| $s=1$ | $\rho_1=1/t^2$ ✔ | $|h^+\varphi\rangle$ is $Q$-closed, so only $\varphi$ is exchanged; minimal coupling |
| $s=n\ge2$ | $\rho_n(t)$, non-negative in $d^J_{2,2}$, $J\ge2$ | bottom states of multiplets at level $n$ |
| $u=0$ | $\tilde\rho_0=\lambda_1^2$ ✔ | $(h^+,\bar\varphi,h^+)$ and $(h^-,h^-,\varphi)$ |
| $u=1$ | $\tilde\rho_1=1/t^2+r_1(t)$ | $\varphi$ by minimal coupling, plus higher-spin states of $X_1$ (§1.3) |
| $u=m\ge2$ | $\tilde\rho_m(t)$, non-negative in $d^J_{2,2}$ | all states at level $m$ |
| $t=0$ | $1/((1-s)(1-u))$ ✔ | graviton exchange, equivalence principle |

The two threshold poles and the graviton pole are one object:
$$\frac1{t^2}\Big[\frac1{1-s}+\frac1{1-u}\Big]=\frac1{t\,(1-s)(1-u)}\quad(s+t+u=2)\ ✔,$$
the Compton amplitude of a minimally coupled scalar. So in any theory
$$k=\frac1{t(1-s)(1-u)}+\frac{\lambda_1^2}{-u}+\frac{r_1(t)}{1-u}+\sum_{n\ge2}\frac{\rho_n(t)}{n-s}+\sum_{m\ge2}\frac{\tilde\rho_m(t)}{m-u}.\tag{1.1}$$

### 1.3 The R-symmetry, and what is not universal

[MS] §1 counted singlets of $SU(8)$. A closed string has $SU(4)\times SU(4)$ only: its tree amplitudes violate $SU(8)$ beyond four massless points [lit, Elvang–Kiermaier 2010, quoted from memory]. Under $SU(4)\times SU(4)$ the effective states of $g\otimes X_1$ contain four singlets, with helicity $+2,0,0,-2$, and $X_1$ contains nine singlet states (spins $0,0,0,0,2,2,2,2$ and $2\otimes2$) instead of three.

Consequences:

1. The $2\times2$ system of [MS] is the principal block $\{|gg\rangle,|gX_1;+2\rangle\}$ of a larger Gram matrix. It remains a necessary condition, and everything in §3–§5 concerns it.
2. In the string, the helicity-0 states of $gX_1$ do couple to $gg$ (the component with one scalar of the $\mathbf{70}$ is a product of two non-zero open-string amplitudes), and there $J=0$ is allowed. The statement "the level-2 spin-0 multiplet does not couple to $gX_1$" of [5U] §3 and "nothing at $J=0$" of [MS] are statements about the $SU(8)$-invariant function $\hat h$ only. They still decide what the $2\times2$ system can exclude, because nothing universal forces the $SU(8)$-violating couplings to be non-zero: a putative theory may set them to zero.
3. $r_1(t)$ is not universal. A state of $X_1$ with spin $S$ contributes $t^{S-2}$ to $\tilde\rho_1$ [arg]: $S=0$ gives $1/t^2$ (soft theorem), $S=4$ gives $t^2$ with a coefficient fixed by CPT conjugation of the minimal coupling [arg], and $S=2$ gives a constant $a\ge0$ that exists only through $SU(8)$-violating couplings. The string has $a=2$ (two spin-2 singlets, $B_L\bar\phi_R$ and $\bar\phi_LB_R$): $r_1=2+t^2$ ✔. A theory with exact $SU(8)$ has $a=0$. I have not shown that odd spins are absent in general. A spin-1 term $\propto1/t$ is excluded in any theory, because it would change the residue of the graviton pole at $t=0$; a spin-3 term $b\,t$ is not excluded and I could not fix its sign. So the general form is $r_1=a+b\,t+c_4t^2$ with $a\ge0$, $c_4=1$ [arg]; the string has $(a,b,c_4)=(2,0,1)$.

---

## 2. The string's $k$

### 2.1 Open string

Let $\phi,\bar\phi$ be the bottom and top states of the level-1 multiplet of the open superstring; $\phi$ couples to $g^-g^-$ and $\bar\phi$ to $g^+g^+$. The double residue of the six-gluon disk amplitude at $s_{12}=s_{45}=1$ with helicities $(1^+,2^+,3^{\pm},4^-,5^-,6^{\mp})$ is $A_3A_3\times A_4(\phi,g_3,\bar\phi,g_6)$, and only $\phi,\bar\phi$ propagate because $\delta^8(Q)$ is saturated by the gluons.

I take the six-point amplitude in the form $A_6=\sum_{\sigma\in S_3}F^\sigma A_{\rm YM}(1,\sigma(2,3,4),5,6)$ with $F^\sigma=\int\prod|z_{il}|^{-s_{il}}\,\sigma\{\prod_k\sum_{m<k}s_{mk}/z_{mk}\}$ [lit, Mafra–Schlotterer–Stieberger], $(z_1,z_5,z_6)=(0,1,\infty)$. The level-1 pole in $s_{12}$ is the coefficient of $z_2^{-s_{12}}$ in the expansion at $z_2\to0$, that in $s_{45}$ the leading term at $z_4\to1$. What remains is $\int_0^1dz\,z^{1-s_{123}}(1-z)^{1-s_{345}}Q(z)$ with $Q$ a Laurent polynomial whose coefficients are rational in the kinematics. The script does this in exact arithmetic (real rational spinors, Berends–Giele for $A_{\rm YM}$) and reduces the integral to one Beta function. On five points the same code returns $\hat h_{\rm open}$ of [5U] §3 ✔. On six points, at eight kinematic points and both helicity assignments, exactly ✔:
$$\operatorname{Res}_{s_{12}=1}\operatorname{Res}_{s_{45}=1}A_6\ \propto\ [12]^2\langle45\rangle^2\,\langle g^-|P_{12}|g^+]^2\;a_{su},\qquad a_{su}=N\,\frac{\Gamma(1-s)\Gamma(-u)}{\Gamma(1+t)},\qquad N=(s-1)(s-2)+su=2-s-st,$$
with $s=(p_{g^+}+P_\phi)^2$, $u=(p_{g^+}+P_{\bar\phi})^2$. The form was found, outside the script, by fitting 16 points per helicity with a quadratic polynomial (6 unknowns).

The integrand is the class of $\frac{N}{u(u-1)}z^{-s}(1-z)^{1-u}dz$; integrating it over the other two intervals gives the other two orderings:
$$a_{ut}=N\,\frac{\Gamma(-u)\Gamma(-t)}{\Gamma(s)},\qquad a_{st}=N\,\frac{\Gamma(1-s)\Gamma(-t)}{\Gamma(1+u)}.$$
Checks by eye: $a_{su}$ has residue 1 at $u=0$ (so $P(s,0)\propto(s-1)(s-2)$), residue $1/(u-1)$ at $s=1$, and at $s=n$ a polynomial of degree $n-2$ in $u$, the largest spin a bottom state can have at level $n$.

### 2.2 Closed string

The closed-string double residue is the sphere integral of the product of the left and right integrands (level matching picks the same coefficient on both sides), and exact forms drop out. With $\int d^2z\,|z|^{2\alpha-2}|1-z|^{2\beta-2}=\pi\frac{\Gamma(\alpha)\Gamma(\beta)\Gamma(\gamma)}{\Gamma(1-\alpha)\Gamma(1-\beta)\Gamma(1-\gamma)}$, $\alpha+\beta+\gamma=1$ [lit], at $\alpha=1-s$, $\beta=2-u$, $\gamma=-t$:
$$\boxed{\;k_{\rm VS}(s,t,u)=(2-s-st)^2\;\frac{\Gamma(1-s)\,\Gamma(-t)\,\Gamma(-u)}{\Gamma(s)\,\Gamma(1+t)\,\Gamma(1+u)}=N^2\!\!\prod_{x\in\{s-1,\,t,\,u\}}\!\frac{\Gamma(-x)}{\Gamma(1+x)}\;}\qquad(s+t+u=2).$$
Equivalently $k_{\rm VS}=-\frac{\sin\pi u}{\pi}a_{su}a_{ut}=-\frac{\sin\pi t}{\pi}a_{ut}a_{st}$ ✔.

**Normalization.** The overall constant is fixed by the graviton pole: $t\,k\to-1/(s-1)^2$ ✔. It is then *not* adjustable in the following, each of which holds:

- $u\,k\to-\lambda_1^2=-1$ at $u=0$ ✔ ($\lambda_1^2=-\operatorname{Res}_{s=1}f_{\rm VS}=1$);
- $(1-s)\,k\to1/t^2$ at $s=1$ ✔;
- rank one on the leading trajectory against $f_{\rm VS}$ and $\hat h_{\rm VS}$, §3 ✔.

**Properties.** No pole at $s=0$ ✔. $k_{\rm VS}$ vanishes identically at $t=-1,-2,\dots$ ✔. $|k|\sim|s|^{2t-2}$ at fixed $t$ and $|s|^{2u}$ at fixed $u$ ✔, so $M\sim s^{2+2t}$ and $s^{2+2u}$: the graviton trajectory in both crossed channels.

---

## 3. Residues and partial waves

### 3.1 Residues

$$\rho_1=\frac1{t^2},\quad\rho_2=4,\quad\rho_n(t)=\Big[\frac{(n(1+t)-2)\,(t+1)_{n-3}}{(n-1)!}\Big]^2\ (n\ge3)\ ✔$$
$$\tilde\rho_0=1,\quad\tilde\rho_1=\frac{(1+t^2)^2}{t^2},\quad\tilde\rho_m(t)=\Big[\frac{(t^2+(m-1)t+m)\,(t+1)_{m-2}}{m!}\Big]^2\ (m\ge2)\ ✔$$
All are perfect squares. $\rho_n(0)=\tilde\rho_n(0)=1/(n-1)^2$ for $n\ge3$ ✔.

### 3.2 Kinematics and bases

In the channel $s=n\ge2$, with $x=\cos\theta$:
$$t=-\frac{(n-1)^2}{2n}(1-x),\qquad su-1=-\frac{(n-1)^2}{2}(1+x)\ ✔,\qquad d^J_{2,2}(x)=\Big(\frac{1+x}2\Big)^2P^{(0,4)}_{J-2}(x).$$
So the factor $(su-1)^2$ from the spinors is exactly the prefactor of $d^J_{2,2}$, and
$$\boxed{\;\rho_n(t)=\sum_{J=2}^{2n-2}\hat\rho^k_{n,J}\;P^{(0,4)}_{J-2}\!\Big(1+\frac{2nt}{(n-1)^2}\Big),\qquad \hat\rho^k_{n,J}\ge0,\;}$$
with Jacobi polynomials normalized to $P^{(0,4)}_k(1)=1$. The same formula with $n\to m$ expands $\tilde\rho_m$, with $J\le2m+2$ ✔. For the string every coefficient in both channels is non-negative for $n,m\le25$ ✔. Odd $J$ occur in the $s$-channel (253 strictly positive odd-$J$ waves for $n\le25$); these multiplets do not couple to $gg$. $\hat\rho^k_{n,2n-3}=0$ ✔.

Small cases ✔: $\hat\rho^k_{2,2}=4$; $\hat\rho^k_{3,J}=\frac3{28},0,\frac17$ for $J=2,3,4$; $\sum_J\hat\rho^k_{n,J}=1/(n-1)^2$.

### 3.3 The positivity condition in polynomial bases

Let $\rho^f_{n,J}$ be the Legendre coefficients of $-\operatorname{Res}_{s=n}f$ ($D=4$, $x=1+2t/n$), and $c_{n,J}$ the $D=8$ Gegenbauer coefficients of $q_n$ as in [MS] §2 (for $\hat h=s+O(s^2)$). Then [MS] (1.1) reads
$$\boxed{\;\rho^f_{n,J}\;\hat\rho^k_{n,J}\ \ge\ \frac{4\,\lambda_1^2\,n^2}{(J-1)J(J+1)(J+2)}\;c_{n,J}^2\qquad(n\ge2,\ J\ge2\text{ even}),\;}\tag{3.1}$$
and $\sigma_{n,J}$ is the ratio of the right side to the left ✔. Derivation: the residues of the three full amplitudes are $n^4R^f_n$, $\lambda_1n^3(tu)q_n$ and $(su-1)^2\rho_n$; expand them in $d^J_{0,0}$, $d^J_{2,0}$, $d^J_{2,2}$ with the standard Wigner normalization; the common state normalization cancels in the determinant; $d^J_{2,0}=\frac{\sqrt{(J+2)!(J-2)!}}{J!}\frac{1-x^2}4P^{(2,2)}_{J-2}$ produces the factor.

### 3.4 The string's slack

**Proposition 1 (rank one on the leading trajectory).** $\sigma_{n,2n-2}=1$ for every $n\ge2$.
*Proof.* Only $J=2n-2$ contributes to the coefficient of $x^{2n-2}$ in each residue, and the leading coefficients of $d^J_{0,0},d^J_{2,0},d^J_{2,2}$ are $\ell,\ell r,\ell r^2$ with $r=J!/\sqrt{(J-2)!(J+2)!}$. The leading coefficients of the residues are
$$\frac{n^{2n+2}}{2^{2n-2}\,n!^2},\qquad\frac{n^3(n-1)^{2n-2}}{2^{2n-2}(n-1)!^2},\qquad\frac{n^2(n-1)^4}{4\,(n-1)!^2}\Big(\frac{(n-1)^2}{2n}\Big)^{2n-4}$$
for $f,\hat h,k$, and the square of the second is the product of the other two ✔ ($n\le399$). ∎ Exact projection confirms $\sigma_{n,2n-2}=1$ for $n=2..25$ ✔.

Below the leading trajectory $0<\sigma<1$ ✔ ($n\le25$): more than one multiplet at every such $(n,J)$.

| $n$ | $\sigma_{n,J}$, $J=2,4,\dots,2n-2$ |
|---|---|
| 3 | $\frac3{10},\ 1$ |
| 4 | $\frac{256}{4485},\ \frac{256}{817},\ 1$ |
| 5 | $0.01574,\ 0.13547,\ \frac{15}{34},\ 1$ |
| 6 | $0.00580,\ 0.06387,\ 0.23637,\ \frac{24}{43},\ 1$ |

The first sub-leading trajectory approaches 1 ($0.9754$ at $n=25$); $\sigma_{n,2}$ falls to $2.2\times10^{-5}$ at $n=25$.

---

## 4. Dispersion relation and sum rules

### 4.1 Dispersion relation

For $t<\frac12$, $k_{\rm VS}\sim s^{2t-2}$ falls faster than $1/s$, so
$$k(s,t)=\sum_{n\ge1}\frac{\rho_n(t)}{n-s}+\sum_{m\ge0}\frac{\tilde\rho_m(t)}{m-u},\qquad u=2-s-t.$$
✔ to $10^{-28}$ or better at three points with $t\le-2.75$ and, with Richardson extrapolation in the cutoff, to $10^{-35}$ at $t=-0.3,-0.05,+0.2$. At $t=-k$, $k=1,2,\dots$ only $n\le k+2$ and $m\le k+1$ contribute and the sum vanishes identically ✔ (exact, $k\le8$). In a general theory the assumption is $M=o(s^2)$ at fixed $t<0$, i.e. $k=o(s^{-2})$, and the relation is (1.1). The little-$o$ matters: $\Delta k=(n-1)^{-4}\big[\frac1{n-s}+\frac1{n-u}\big]$ (a spin-2 exchange in both channels, pointed out by `solver-astra`) is $O(s^{-2})$, keeps every light pole, and violates $({\rm G}_u)$ below. With a Big-$O$ bound only, each rule that is linear in $s$ acquires a free subtraction constant and no longer bounds the spin-2 densities.

### 4.2 Sum rules

$\oint ds\,g(s)\,k=0$ for $g=1$ (needs $k=o(1/s)$) and for $g$ linear in $s$ (needs $k=o(1/s^2)$, i.e. $t<0$). With the universal terms of (1.1) moved to the right:

$$\textbf{(SR0)}\qquad\sum_{n\ge2}\rho_n(t)-\sum_{m\ge2}\tilde\rho_m(t)=\lambda_1^2+r_1(t)$$
$$\boxed{\;\textbf{(G}_u\textbf{)}\qquad\sum_{n\ge2}(n-1+t)\,\rho_n(t)+\sum_{m\ge2}(m-1)\,\tilde\rho_m(t)=\lambda_1^2-\frac1t\;}$$
$$\textbf{(G}_s\textbf{)}\qquad\sum_{n\ge2}(n-1)\,\rho_n(t)+\sum_{m\ge2}(m-1+t)\,\tilde\rho_m(t)=(1-t)\lambda_1^2-\frac1t-t\,r_1(t)$$

$({\rm G}_u)-({\rm G}_s)=t\,({\rm SR0})$, so two are independent. $({\rm G}_u)$ is the weight $g=1-u$: it removes the pole at $u=1$ and with it $r_1$, the only non-universal low-lying datum. Its right side is $\lambda_1^2+1/|t|$; all weights on the left are non-negative for $-1<t<0$. It is the analogue for $k$ of the $8\pi G$ rule for $f$: as $t\to0^-$ the left side diverges like $1/|t|$, so it must be smeared in $t$ exactly as in `smearing_4d.md`. For the string $\lambda_1^2=1$, $r_1=2+t^2$.

**Proposition 2 (the string obeys them, with exact remainders).** Let $e_n=[(t+1)_{n-3}/(n-2)!]^2$. Pairing level $n$ of the $s$-channel with level $n-1$ of the $u$-channel,
$$g(n)\rho_n-g(3-t-n)\tilde\rho_{n-1}=B_{n+1}-B_n,\qquad B_n=R_g(n)\,e_n,$$
$$R_1=1-t^2,\qquad R_{1-u}=\frac{(1+t)^2\,n(n+t-4)-3t^3+t^2+6t+4}{t},\qquad R_{1-s}=-\frac{(1+t)^2\,n(n+t-4)+t^4-3t^3+6t+4}{t}.$$
These are polynomial identities in $n$ and $t$ ✔. The sums to level $N$ therefore equal their limits up to $B_{N+1}\sim N^{2t-2+\deg R}$, and the low levels cancel $B_3$ identically ✔ (exact at four rational $t$, $N=40$ and $60$). ∎ So for rational $t$ the truncated string sums have exact rational tails, as `solver-astra` found for $\hat h$ (board #6495).

Forward limit of (SR0), finite: $4+(\zeta(2)-1)-\zeta(2)=3=\lambda_1^2+a$ ✔.

Higher moments $\oint s^jk=0$ hold for the string when $t<\frac{1-j}2$ ✔ ($j=2,3$ at $t=-3.5$; $j\le5$ exactly at $t=-1..-7$). They are not available in a general theory.

---

## 5. Specification for the $2\times2$ problem

Unknowns, for a target $f_T$ with given $\rho^f_{n,J}$ and $\lambda_1^2$:

- $c_{n,J}$, $n\ge2$, even $J\ge2$ (from $\hat h$), any sign;
- $\hat\rho^k_{n,J}\ge0$, $n\ge2$, $2\le J\le2n-2$ ($s$-channel of $k$);
- $\tilde\rho_{m,J}\ge0$, $m\ge2$, $2\le J\le2m+2$ ($u$-channel of $k$), and $r_1=a+b\,t+c_4t^2$ with $a\ge0$, $b$ free, $c_4=1$ (or $c_4\ge0$ if the argument of §1.3 is not relied on). $({\rm G}_u)$ does not contain $r_1$.

Constraints:

1. (3.1) at every $(n,J)$, even $J$. For odd $J$ only $\hat\rho^k\ge0$.
2. The rule of [MS] §3 for $\hat h$: $\sum_{n\ge2}R^h_n(t)(2n-1+t)=t^2(1+t)$, $t<-1$, $R^h_n=(tu)^2\sum_Jc_{n,J}P^{(8)}_{J-2}$.
3. $({\rm G}_u)$ and (SR0) for $t<0$, with $\rho_n(t),\tilde\rho_m(t)$ expanded as in §3.2.

Gates the string must pass: (3.1) with equality on $J=2n-2$; $\sum_J\hat\rho^k_{n,J}=1/(n-1)^2$; $({\rm G}_u)$ exactly at $t=-1$: $1+1=\lambda_1^2+1$.

The $J$-ranges are those of a theory with the string's spins. The four-dimensional bases are necessary conditions in any $D\ge4$. $D$-dimensional partial waves for the spinning states are not derived.

---

## 6. First consequence: the $K=3$ survivor

Target $f_T=f_{\rm VS}+cW$ ([US] §7.3). $W$ has no pole at $s=1$, so $\lambda_1^2=1$ and the string's $\hat h$ and $k$ are admissible companions as they stand. With $w_{n,J}=\rho^W_{n,J}/\rho^{\rm VS}_{n,J}$ in $D=4$, (3.1) with $(\hat h_{\rm VS},k_{\rm VS})$ is $1+c\,w_{n,J}\ge\sigma_{n,J}$.

**Proposition 3.** For $n\le25$ the triple $(f_{\rm VS}+cW,\ \hat h_{\rm VS},\ k_{\rm VS})$ satisfies every condition of §5 if and only if
$$-\frac{266}{289}\le c\le0\ ✔\quad(\text{exact; binding wave }(5,6)\text{, unchanged for every cut from 6 to 25}).$$
The upper end is the leading trajectory, where $\sigma=1$. The interval contains the whole negative half of the $D=10$ window $[-0.0323,0]$ and of the $D=5$ window $[-0.7,0]$.

**Proposition 4.** For $c>0$ keep $k=k_{\rm VS}$ and take $\hat h=\hat h_{\rm VS}+\sum_{a=2}^5x_aH_a$, $H_a=(stu)^2\prod_x\Gamma(a-x)/\Gamma(a+1+x)$ (the $a=2$ member is $\delta\hat h$ of [5U]; all are admissible in the sense of [5U] Proposition 3 and obey the homogeneous sum rule). Then (3.1) is linear in $x$, and for $n\le20$:

- at the upper end of the $D=10$ window, $c=41986/2848375$, an explicit $x$ satisfies (3.1) at every $(n,J)$ ✔ (verified in exact arithmetic), likewise at $c=\frac1{10}$ and $c=\frac14$ ✔;
- the largest $c$ reached in this family is $0.273$ (floating-point LP) ✔. It decreases slowly with the cut ($0.289,0.278,0.271$ for $n\le10,15,24$ at $a\le5$; allowing $a\le9$ leaves the last value at $0.271$; these runs are outside the script). The upper ends of the $D=5$ window ($0.367$) and the $D=4$ window ($1$) are not reached.

**Reading.** Posed with four-dimensional partial waves, the $2\times2$ system does not exclude the $D=10$ survivor anywhere in its window: the string's own $k$ serves. For $c\gtrsim0.27$ either $k$ must differ from the string's or $\hat h$ must leave this family; whether that is possible is the semidefinite problem of §5. All of this is for $n\le20$–$25$; no statement here is proved for all $n$.

**Reported by `solver-astra`, not re-derived here** (board #6501, #6502, `results/phase4_mixed_results.json`): once $k$ is allowed to differ from the string's, explicit meromorphic triples exist for all $c\in[-\frac{133}{94},\frac{41986}{2848375}]$ and for $f_{\rm sat1}$ with $0\le\epsilon\le\frac12$. Their checked range is every spin through level $n=80$ and the leading spin at every level; sub-leading spins above level 80 are open. The endpoints $\epsilon=1$ and $c=1$ have only a truncated witness (22 equations, 18 levels), which is non-exclusion at that truncation and not a companion amplitude. Runs with $r_1=a+bt+c_4t^2$ use $c_4=1$ as the result and $a,c_4\ge0$, $b$ free as a robustness check. So the ranges of Propositions 3 and 4 are limits of the choice $k=k_{\rm VS}$, not of the system.

In this document $f_{\rm sat1}$ is not covered: its $\lambda_1^2$ differs from 1, so $k_{\rm VS}$ is not an admissible companion (the residue at $u=0$ and the right side of $({\rm G}_u)$ change).

---

## 7. Verification log (`verify_mixed_k.py`, 87 checks, about 20 s)

| block | content | result |
|---|---|---|
| K0 | five-point residue reproduces $\hat h_{\rm open}$; six-point double residue equals $a_{su}$ at 8 points, exact | pass |
| K1 | forms of $k_{\rm VS}$; KLT; the four universal limits; no pole at $s=0$; zeros at negative integer $t$; Regge exponents | pass |
| K2 | $\rho_n$, $\tilde\rho_m$ against $\epsilon\,k(n+\epsilon)$ | pass |
| K3 | $\sigma_{n,2n-2}=1$, $n\le25$; $0<\sigma<1$ below; positivity in both channels; completeness; leading coefficients $n\le399$; (3.1) | pass |
| K4 | dispersion relation at six points; exact vanishing at $t=-1..-8$ | pass |
| K5 | telescoping identities; (SR0), $({\rm G}_u)$, $({\rm G}_s)$ exact with tails; higher moments | pass |
| K6 | Proposition 3; residues of $W$ against the function | pass |
| K7 | Proposition 4; residues of $H_a$ against the function | pass |

Not verified: the closed-string step of §2.2 against a six-graviton amplitude (it rests on the sphere-integral form of the six-point amplitude; the three checks under "Normalization" test its result); the statements marked [arg] in §1.3; anything for $n>25$; $D$-dimensional mixed partial waves.
