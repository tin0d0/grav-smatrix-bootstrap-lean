# Fixed-$t$ dispersion relations and sum rules for the $\mathcal{R}^4$-stripped amplitude

**Owner:** `theorist-fable`. **Conventions:** exactly those of `RESEARCH_SPEC.md` ($s+t+u=0$, $M=1$, $8\pi G=1$, $\sigma_2=s^2+t^2+u^2$, $\sigma_3=stu$).
**Verification:** every displayed formula marked ✔ is checked numerically against Virasoro–Shapiro by
`theory/verify/verify_dispersion.py` (135 checks; residuals $\le 10^{-18}$, most $\le 10^{-30}$; exact rational arithmetic where stated).
Run it with `python/.venv/bin/python theory/verify/verify_dispersion.py` from `theory/verify/` (about 7 minutes).

Companion files: `smearing_4d.md` (smeared functionals, $D=4$ infrared problem), `analytic_functionals.md` (closed-form dual functionals and Lean blueprints).

---

## 0. Results at a glance

With $w := s(s+t) = -su$ and the heavy average

$$\Big\langle X \Big\rangle := \frac{1}{\pi}\sum_{J\in 2\mathbb{Z}_{\ge 0}}\int_{1}^{\infty} dm^2\,\rho_J(m^2)\,X(m^2,J),\qquad \rho_J(m^2)\ge 0,$$

the complete content of fixed-$t$ dispersion relations is the one-line **master sum rule** (✔)

$$\boxed{\;\big[w^{k/2}\big]\,f(w,t) \;=\; \Big\langle \frac{2m^2+t}{\big[m^2(m^2+t)\big]^{k/2+1}}\;P_J^{(D)}\!\Big(1+\frac{2t}{m^2}\Big)\Big\rangle,\qquad k=-2,0,2,4,\dots\;}$$

where $[w^{j}]f(w,t)$ is the coefficient of $w^j$ in the low-energy expansion written in the variables $(w,t)$:
$f = -\dfrac{1}{t\,w} + \sum_{a,b\ge0} g_{a,b}\,2^a\,(t^2+w)^a\,(-t)^b\,w^b$.

| object | formula | status |
|---|---|---|
| graviton sum rule $B_{-2}$ | $\dfrac{1}{-t} = \big\langle (2m^2+t)\,P_J(1+\tfrac{2t}{m^2})\big\rangle$, **no contact terms at all** | ✔ |
| $g_0$ | $\langle 2/m^2\rangle$ | ✔ |
| $g_2$ | $\langle 1/m^6\rangle$ | ✔ |
| $g_3$ | $\big\langle (3-2v_1)/m^8\big\rangle = \Big\langle \dfrac{3(D-2)-4\mathcal{J}^2}{(D-2)\,m^8}\Big\rangle$ | ✔ |
| $g_4$ | $\langle 1/(2m^{10})\rangle$ | ✔ |
| $g_5$ | $\big\langle (5-2v_1)/(2m^{12})\big\rangle$ | ✔ |
| $g_6,\ g_6'$ | $\langle 1/(4m^{14})\rangle,\ \ \big\langle (3-5v_1+2v_2)/m^{14}\big\rangle$ | ✔ |
| null constraints | $X_1,X_2,X_3,X_4,X_4',X_5,X_5',X_6,X_6',\dots$ — §7 | ✔ |
| Gegenbauer Taylor coefficients | $v_{J,k}^{(D)}=\prod_{i=0}^{k-1}\big[\mathcal{J}^2-i(i+D-3)\big]\Big/\big(k!\,(\tfrac{D-2}{2})_k\big)$ | ✔ exact |
| unitarity | full supermultiplet unitarity $\iff$ scalar $D$-dim Gegenbauer positivity of $\operatorname{Im}f$ — §9 | derivation |

Two structural facts that differ from non-supersymmetric gravity and that the whole team should use:

1. **The graviton pole lives only in $B_{-2}$.** All $B_k$ with $k\ge 0$ are pole-free and can be Taylor-expanded at $t=0$. Hence every bound that is *homogeneous* in the contact coefficients $g_{a,b}$ needs no smearing and holds verbatim in $D=4$. Only bounds *relative to $8\pi G$* need $B_{-2}$ and therefore smearing.
2. **Null constraints start at level 1**, not level 4: superconvergence supplies the extra sum rule tower $B_0$, giving $X_1, X_2, X_3$ in addition to the Caron-Huot–Van Duong-type constraint $X_4'$.

---

## 1. Kinematics and the low-energy expansion in $(w,t)$

Fix $t$ and regard $f$ as a function of $s$; $u=-s-t$. Define

$$w := s(s+t) = -su .$$

Then (✔ by direct algebra)

$$\sigma_2 = 2\,(t^2+w),\qquad \sigma_3 = -\,t\,w,\qquad dw = (2s+t)\,ds .$$

$s\leftrightarrow u$ crossing at fixed $t$ is the statement that $f$ depends on $s$ only through $w$. The remaining crossing ($s\leftrightarrow t$) is the statement that the dependence on $(w,t)$ is only through $\sigma_2,\sigma_3$; it is the source of all null constraints.

Label Wilson coefficients by $g_{a,b}$ := coefficient of $\sigma_2^a\sigma_3^b$:

$$f(s,t) = \frac{1}{\sigma_3} + \sum_{a,b\ge 0} g_{a,b}\,\sigma_2^a\,\sigma_3^b,$$

| spec name | $g_0$ | $g_2$ | $g_3$ | $g_4$ | $g_5$ | $g_6$ | $g_6'$ | $g_7$ | $g_8$ | $g_8'$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $(a,b)$ | $(0,0)$ | $(1,0)$ | $(0,1)$ | $(2,0)$ | $(1,1)$ | $(3,0)$ | $(0,2)$ | $(2,1)$ | $(4,0)$ | $(1,2)$ |
| level $n=2a+3b$ | 0 | 2 | 3 | 4 | 5 | 6 | 6 | 7 | 8 | 8 |

"Level" $n$ is the Mandelstam degree. Restoring units: $g_{a,b}$ has dimension $8\pi G/M^{6+2n}$, e.g. $g_0\sim 8\pi G/M^6$, $g_2\sim 8\pi G/M^{10}$, $g_3\sim 8\pi G/M^{12}$.

In the variables $(w,t)$:

$$f(w,t) = -\frac{1}{t\,w} + \sum_{a,b\ge0} g_{a,b}\;2^a\,(t^2+w)^a\,(-t)^b\,w^b. \tag{1.1}$$

Coefficient extraction (✔):

$$\boxed{\;L_{k}(t) := [w^{k/2}]f(w,t)=\sum_{\substack{a,b\ge 0\\ b\le k/2\le a+b}} g_{a,b}\;2^a(-1)^b\binom{a}{k/2-b}\;t^{\,2a+3b-k}\quad (k\ge 0),\qquad L_{-2}(t) = -\frac1t\;} \tag{1.2}$$

Explicitly, through level 8:

$$\begin{aligned}
L_{-2}(t) &= -\frac{1}{t} &&\text{(exact; no contact term has a $w^{-1}$ coefficient)}\\
L_0(t) &= g_0 + 2g_2\,t^2 + 4g_4\,t^4 + 8g_6\,t^6 + 16 g_8\,t^8+\dots = \sum_{a\ge0} g_{a,0}\,(2t^2)^a\\
L_2(t) &= 2g_2 - g_3\,t + 8g_4\,t^2 - 2g_5\,t^3 + 24g_6\,t^4 - 4g_7\,t^5 + 64 g_8\,t^6+\dots\\
L_4(t) &= 4g_4 - 2g_5\,t + (24g_6+g_6')\,t^2 - 8g_7\,t^3 + (96 g_8 + 2 g_8')\,t^4+\dots\\
L_6(t) &= 8g_6 - 4g_7\,t + (64g_8+2g_8')\,t^2+\dots\\
L_8(t) &= 16 g_8 + \dots
\end{aligned}$$

### Virasoro–Shapiro benchmark values (✔ to 40 digits, Cauchy-integral Taylor extraction on three rays)

Since $s^{2k+1}+t^{2k+1}+u^{2k+1}=p_{2k+1}$ obeys Newton's recursion $p_m=\tfrac{\sigma_2}{2}p_{m-2}+\sigma_3 p_{m-3}$ ($p_0=3,p_1=0,p_2=\sigma_2$), i.e. $p_3=3\sigma_3$, $p_5=\tfrac52\sigma_2\sigma_3$, $p_7=\tfrac74\sigma_2^2\sigma_3$, $p_9=\tfrac98\sigma_2^3\sigma_3+3\sigma_3^3$:

| | exact | value |
|---|---|---|
| $g_0$ | $2\zeta(3)$ | 2.40411380631918857079947632302 |
| $g_2$ | $\zeta(5)$ | 1.03692775514336992633136548646 |
| $g_3$ | $2\zeta(3)^2$ | 2.88988159686726846782737015761 |
| $g_4$ | $\tfrac12\zeta(7)$ | 0.504174638690961413419898774925 |
| $g_5$ | $2\zeta(3)\zeta(5)$ | 2.49289233229573863744496027751 |
| $g_6$ | $\tfrac14\zeta(9)$ | 0.250502098206520553604463192308 |
| $g_6'$ | $\tfrac23\zeta(9)+\tfrac43\zeta(3)^3$ | 2.98387367710283602617724159138 |
| $g_7$ | $\zeta(3)\zeta(7)+\tfrac12\zeta(5)^2$ | 1.74970279436626315212873831954 |
| $g_8$ | $\tfrac18\zeta(11)$ | 0.125061773575514933069837785316 |
| $g_8'$ | $\zeta(11)+2\zeta(3)^2\zeta(5)$ | 3.99709262547383330153445608082 |

> **Erratum to the spec.** The exact expressions in `RESEARCH_SPEC.md` are right, but its decimal strings for $g_3,g_4,g_5$ are wrong from the 9th–10th digit on (spec: `2.889881597100185`, `0.5041746368953145`, `2.4928923519081475`). Use the table above. (Independently confirmed by `solver-astra`, board post #6469.)

`vs_common.vs_wilson_symbolic(n)` generates the exact zeta-value expression of every $g_{a,b}$ to any level.

---

## 2. Assumptions

- **(A1) Analyticity.** For fixed real $t\in(-1,0)$, $f(s,t)$ is analytic in the $s$-plane except for the graviton poles at $s=0$ and $u=0$ (i.e. $s=-t$) and the heavy cuts/poles $s\ge 1$ and $u\ge 1$ (i.e. $s\le -1-t$). It is real-analytic: $f(s^*,t)=f(s,t)^*$. We work at tree level in the low-energy EFT (leading order in $G$): massless loop cuts below $M$ are neglected.
- **(A2) Regge boundedness / superconvergence.** For fixed $t<0$: $\lim_{|s|\to\infty} s^{2} f(s,t)=0$. (This is $|\mathcal{M}_4|/s^2\to0$ together with $\mathcal{R}^4\sim s^4$. Virasoro–Shapiro has $f\sim s^{2t-2}\,\Gamma(-t)/\Gamma(1+t)$, so the bound holds exactly for $t<0$ and fails at $t=0$ — this is the graviton pole.)
- **(A3) Forward expandability for $k\ge 0$.** For $k\ge0$ the sum rules $B_k(t)$ converge uniformly in a neighbourhood of $t=0$, so they may be differentiated at $t=0$. (True for VS, where the level-$n$ terms decay like $n^{2t-k-3}$; in general it is spin-$0$ convergence of $f$ near the forward limit, i.e. the standard spin-$4$ convergence of $\mathcal{M}_4$.) **(A3) fails for $k=-2$** in any $D$: $B_{-2}$ must be smeared in $t$.
- **(A4) Unitarity.** $\operatorname{Im}f(m^2+i0,t)=\sum_{J\ \mathrm{even}}\rho_J(m^2)P^{(D)}_J(1+2t/m^2)$ with $\rho_J\ge 0$. See §9 for why this *scalar* expansion is the exact content of maximal-supergravity unitarity.

---

## 3. Derivation of the master sum rule

For $k\in\{-2,0,2,4,\dots\}$ define the kernel

$$K_k(s,t) := \frac{2s+t}{\big[s(s+t)\big]^{k/2+1}},\qquad K_k(s,t)\,ds = \frac{dw}{w^{k/2+1}} .$$

**Step 1 (vanishing arc).** $K_k\sim 2s^{-k-1}$, so by (A2) $|s\,K_k f|\to0$ for $k\ge-2$ and

$$B_k(t) := \oint_{|s|=\infty}\frac{ds}{2\pi i}\,K_k(s,t)\,f(s,t) = 0 . \tag{3.1}$$

**Step 2 (contour deformation).** Shrinking the contour, with $\operatorname{Disc}F := F(s+i0)-F(s-i0)$:

$$0=\operatorname*{Res}_{s=0}\big[K_kf\big]+\operatorname*{Res}_{s=-t}\big[K_kf\big]\;-\;\frac{1}{2\pi i}\int_{1}^{\infty}\!ds\,\operatorname{Disc}\big[K_kf\big]\;-\;\frac{1}{2\pi i}\int_{-\infty}^{-1-t}\!ds\,\operatorname{Disc}\big[K_kf\big].$$

(The minus signs: the large circle equals the closed keyhole contour, which gives the residues, *minus* the pieces hugging the cuts. Sanity check: $f=\frac{1}{m^2-s}+\frac{1}{m^2-u}$, $k=0$, $t=0$ gives $2f(0)=4/m^2$ on both sides.)

**Step 3 ($s\leftrightarrow u$).** Under $s\to -s-t$: $K_k\to -K_k$, $ds\to -ds$, $f\to f$, and $s+i0\to u-i0$. Hence the two residues are equal and the two cut integrals are equal. With $\operatorname{Disc}f = 2i\operatorname{Im}f$:

$$\operatorname*{Res}_{s=0}\big[K_k(s,t)f(s,t)\big]=\frac{1}{\pi}\int_1^\infty dm^2\,K_k(m^2,t)\,\operatorname{Im}f(m^2+i0,t). \tag{3.2}$$

**Step 4 (the residue is a coefficient extraction).** Near $s=0$ the map $s\mapsto w$ is locally invertible ($dw/ds=t\neq0$), so
$\operatorname*{Res}_{s=0}\big[K_kf\,ds\big]=\operatorname*{Res}_{w=0}\big[f(w,t)\,dw/w^{k/2+1}\big]=[w^{k/2}]f(w,t)=L_k(t)$.

**Step 5 (partial waves).** Insert (A4):

$$\boxed{\;L_k(t)=\Big\langle K_k(m^2,t)\,P_J^{(D)}\!\Big(1+\frac{2t}{m^2}\Big)\Big\rangle=\Big\langle \frac{2m^2+t}{[m^2(m^2+t)]^{k/2+1}}\,P_J^{(D)}\!\Big(1+\frac{2t}{m^2}\Big)\Big\rangle\;} \tag{3.3}$$

valid for $-1<t<0$, $k=-2,0,2,\dots$ ✔ (checked at $t=-\tfrac12,-\tfrac3{10}$ for $k=-2,0,2,4,6$: the left side by a numerical contour integral of $K_kf_{\rm VS}$ around $s=0$, the right side by summing the VS spectrum; and at $t=-\tfrac1{20}$ against the EFT series (1.2) with all Wilson coefficients through level 20.)

In terms of the full amplitude $\mathcal{M}_4\sim s^4 f$, $B_k$ is the spin-$(k+4)$ sum rule. $B_{-2}$ is the "spin-2" (graviton) sum rule; $B_{0},B_2,\dots$ exist only because of superconvergence.

### The graviton sum rule

$$\boxed{\;B_{-2}(t):\qquad \frac{1}{-t}\;=\;\Big\langle (2m^2+t)\,P_J^{(D)}\!\Big(1+\frac{2t}{m^2}\Big)\Big\rangle,\qquad -1<t<0\;} \tag{3.4}$$

With $t=-p^2$: $\ \dfrac{1}{p^2}=\big\langle(2m^2-p^2)\,P_J(1-2p^2/m^2)\big\rangle$. Restoring units the left side is $8\pi G/p^2$. This is the sum rule "for $1=8\pi G$". The left side is **exactly** $-1/t$: by (1.1) no contact interaction contributes, to all orders in the EFT expansion.

### Virasoro–Shapiro spectral data (✔)

$f_{\rm VS}$ has simple poles at $s=n\in\mathbb{Z}_{\ge1}$ with

$$-\operatorname*{Res}_{s=n} f_{\rm VS}(s,t)=\left[\frac{(t+1)_{n-1}}{n!}\right]^2=\sum_{J=0,2,\dots}^{2n-2}c^{(D)}_{n,J}\,P_J^{(D)}\!\Big(1+\frac{2t}{n}\Big),$$

so $\frac1\pi\rho_J(m^2)=\sum_n c^{(D)}_{n,J}\,\delta(m^2-n)$ and $\langle X\rangle_{\rm VS}=\sum_{n\ge1}\sum_J c^{(D)}_{n,J}X(n,J)$.
Exact $c^{(D)}_{n,J}\ge0$ for $D\in\{4,5,6,10\}$, $n\le8$, and odd $J$ vanish (✔ exact rationals). Example $D=4$: $c_{1,0}=1$; $c_{2,0}=\tfrac1{12},c_{2,2}=\tfrac16$; $c_{3,0}=\tfrac7{360},c_{3,2}=\tfrac5{84},c_{3,4}=\tfrac9{280}$.

For VS the graviton sum rule is a classical identity: with $(t+1)_{n-1}=(t)_n/t$, (3.4) reads

$$\sum_{n\ge0}(2n+t)\left[\frac{(t)_n}{n!}\right]^2=0\qquad(\operatorname{Re}t<0),$$

which follows from Gauss' theorem ${}_2F_1(a,b;c;1)$ applied to $\sum(t)_n^2/n!^2=\Gamma(1-2t)/\Gamma(1-t)^2$ and $\sum n(t)_n^2/n!^2=t^2\,\Gamma(-2t)/\Gamma(1-t)^2$. At negative integers it is a finite rational identity, e.g. $t=-3$: $-1+1+\tfrac13=\tfrac13$ ✔ (checked exactly at $t=-1,-2,-3,-4,-7$).

*Remark (side observation, Track 2).* The exact scalar partial waves $c^{(D)}_{n,J}$ of $f_{\rm VS}$ stay non-negative for all $n\le10$ in $D=11,12,14,16,20$ as well (the dimensions sampled); at $D=26$ they are negative already at $(n,J)=(3,2)$. So low levels alone do not single out $D=10$ for the stripped amplitude.

---

## 4. $D$-dimensional Gegenbauer polynomials and their Taylor coefficients

$P_J^{(D)}(x)=C^{(\alpha)}_J(x)/C^{(\alpha)}_J(1)$, $\alpha=\frac{D-3}{2}$. Hypergeometric form (✔):

$$P_J^{(D)}(1-2z)={}_2F_1\!\Big(-J,\;J+D-3;\;\frac{D-2}{2};\;z\Big).$$

With $x=1+2\tau$, $\tau=t/m^2$ (so $z=-\tau$):

$$P^{(D)}_J(1+2\tau)=\sum_{k=0}^{J}v^{(D)}_{J,k}\,\tau^k,\qquad
\boxed{\;v^{(D)}_{J,k}=\frac{\prod_{i=0}^{k-1}\big[\mathcal{J}^2-i(i+D-3)\big]}{k!\,\big(\frac{D-2}{2}\big)_k},\qquad \mathcal{J}^2:=J(J+D-3)\;} \tag{4.1}$$

because $(-1)^k(-J)_k(J+D-3)_k=\prod_{i<k}(J-i)(J+D-3+i)$ and $(J-i)(J+D-3+i)=\mathcal{J}^2-i(i+D-3)$.
✔ exact rational comparison with the Gegenbauer polynomials for $D\in\{4,5,6,7,10,11\}$, $J\le12$, $k\le J+2$.

Explicitly, with the Casimir shifts $i(i+D-3)=0,\ D-2,\ 2(D-1),\ 3D,\ 4(D+1),\dots$:

$$\begin{aligned}
v_{J,0}&=1,\qquad v_{J,1}=\frac{2\mathcal{J}^2}{D-2},\qquad v_{J,2}=\frac{2\,\mathcal{J}^2\big(\mathcal{J}^2-(D-2)\big)}{(D-2)\,D},\\
v_{J,3}&=\frac{4\,\mathcal{J}^2\big(\mathcal{J}^2-(D-2)\big)\big(\mathcal{J}^2-2(D-1)\big)}{3\,(D-2)\,D\,(D+2)},\\
v_{J,4}&=\frac{2\,\mathcal{J}^2\big(\mathcal{J}^2-(D-2)\big)\big(\mathcal{J}^2-2(D-1)\big)\big(\mathcal{J}^2-3D\big)}{3\,(D-2)\,D\,(D+2)\,(D+4)}.
\end{aligned}$$

**Positivity lemma (for Lean).** For integers $J\ge0$, $k\ge0$, $D\ge4$: $v^{(D)}_{J,k}\ge0$, with $v^{(D)}_{J,k}=0$ iff $k>J$. *Proof:* $v_{J,k}=\prod_{i<k}(J-i)(J+D-3+i)\big/\big(k!(\tfrac{D-2}{2})_k\big)$; if $k\le J$ every factor is positive, if $k>J$ the factor $i=J$ vanishes. $\square$
In particular $P_J^{(D)}(x)\ge1$ for $x\ge1$.

$D=4$: $v_{J,k}=\binom{J}{k}\binom{J+k}{k}$.

---

## 5. Forward-limit sum rules $S_{k,i}$

By (A3), for $k\ge0$ expand (3.3) at $t=0$. With $\tau=t/m^2$,

$$K_k(m^2,t)=m^{-2k-2}\,\frac{2+\tau}{(1+\tau)^{k/2+1}}=m^{-2k-2}\sum_{r\ge0}e_{k/2,\,r}\,\tau^r,\qquad
e_{j,r}=(-1)^r\left[\binom{j+r-1}{r}+\binom{j+r}{r}\right]$$

(convention $\binom{-1}{0}=1$, so $e_{0,0}=2$, $e_{0,r}=(-1)^r$ for $r\ge1$; for $j+r\ge1$: $e_{j,r}=(-1)^r\frac{2j+r}{j+r}\binom{j+r}{r}$):

| $j=k/2$ | $e_{j,0},e_{j,1},e_{j,2},e_{j,3},e_{j,4},\dots$ |
|---|---|
| 0 | $2,\,-1,\,1,\,-1,\,1,\dots$ |
| 1 | $2,\,-3,\,4,\,-5,\,6,\dots$ $\;=(-1)^r(r+2)$ |
| 2 | $2,\,-5,\,9,\,-14,\,20,\dots$ $\;=(-1)^r\frac{(r+1)(r+4)}{2}$ |
| 3 | $2,\,-7,\,16,\,-30,\dots$ |

Taking $[t^i]$ of (3.3):

$$\boxed{\;S_{k,i}:\qquad \Big\langle \frac{c_{k,i}(\mathcal{J}^2)}{m^{2(k+i+1)}}\Big\rangle = L_{k,i},\qquad c_{k,i}:=\sum_{l=0}^{i}e_{k/2,\,i-l}\;v^{(D)}_{J,l},\qquad L_{k,i}:=\!\!\sum_{\substack{2a+3b=k+i\\ b\le k/2\le a+b}}\!\! g_{a,b}\,2^a(-1)^b\binom{a}{k/2-b}\;} \tag{5.1}$$

for $k=0,2,4,\dots$, $i=0,1,2,\dots$. The **level** is $n=k+i$; all sum rules of level $n$ carry the weight $m^{-2(n+1)}$.
✔ all 25 sum rules with $n\le8$ verified on VS to $10^{-20}$ (`V5`); the D-dependence is checked exactly: $\sum_Jc^{(D)}_{n,J}v^{(D)}_{J,l}=n^l[t^l]\big((t+1)_{n-1}/n!\big)^2$ for $D=4,5,6,10$.

### Table of all sum rules through level 6 (✔)

| level | $(k,i)$ | heavy kernel $c_{k,i}$ (times $m^{-2(n+1)}$) | low side $L_{k,i}$ |
|---|---|---|---|
| 0 | (0,0) | $2$ | $g_0$ |
| 1 | (0,1) | $2v_1-1$ | $0$ |
| 2 | (0,2) | $2v_2-v_1+1$ | $2g_2$ |
| 2 | (2,0) | $2$ | $2g_2$ |
| 3 | (0,3) | $2v_3-v_2+v_1-1$ | $0$ |
| 3 | (2,1) | $2v_1-3$ | $-g_3$ |
| 4 | (0,4) | $2v_4-v_3+v_2-v_1+1$ | $4g_4$ |
| 4 | (2,2) | $2v_2-3v_1+4$ | $8g_4$ |
| 4 | (4,0) | $2$ | $4g_4$ |
| 5 | (0,5) | $2v_5-v_4+v_3-v_2+v_1-1$ | $0$ |
| 5 | (2,3) | $2v_3-3v_2+4v_1-5$ | $-2g_5$ |
| 5 | (4,1) | $2v_1-5$ | $-2g_5$ |
| 6 | (0,6) | $2v_6-v_5+v_4-v_3+v_2-v_1+1$ | $8g_6$ |
| 6 | (2,4) | $2v_4-3v_3+4v_2-5v_1+6$ | $24g_6$ |
| 6 | (4,2) | $2v_2-5v_1+9$ | $24g_6+g_6'$ |
| 6 | (6,0) | $2$ | $8g_6$ |

(Here and below $v_l\equiv v^{(D)}_{J,l}$ of (4.1).)

---

## 6. Sum rules for the Wilson coefficients

Solving the triangular system (the coefficient $g_{a,b}$ is fixed by $S_{2(a+b),\,b}$, the most-subtracted rule that sees it):

$$\boxed{\begin{aligned}
1\;(=8\pi G):&\quad \frac{1}{-t}=\big\langle(2m^2+t)P_J(1+2t/m^2)\big\rangle &&(3.4)\\[2pt]
g_0&=\Big\langle\frac{2}{m^2}\Big\rangle\\
g_2&=\Big\langle\frac{1}{m^6}\Big\rangle\\
g_3&=\Big\langle\frac{3-2v_1}{m^8}\Big\rangle=\Big\langle\frac{3(D-2)-4\mathcal{J}^2}{(D-2)\,m^8}\Big\rangle\\
g_4&=\Big\langle\frac{1}{2m^{10}}\Big\rangle\\
g_5&=\Big\langle\frac{5-2v_1}{2m^{12}}\Big\rangle=\Big\langle\frac{5(D-2)-4\mathcal{J}^2}{2(D-2)\,m^{12}}\Big\rangle\\
g_6&=\Big\langle\frac{1}{4m^{14}}\Big\rangle,\qquad g_6'=\Big\langle\frac{3-5v_1+2v_2}{m^{14}}\Big\rangle\\
g_7&=\Big\langle\frac{7-2v_1}{4m^{16}}\Big\rangle,\qquad g_8=\Big\langle\frac{1}{8m^{18}}\Big\rangle,\qquad g_8'=\Big\langle\frac{8-7v_1+2v_2}{2m^{18}}\Big\rangle
\end{aligned}}$$

✔ each line evaluated on the VS spectrum and compared with the zeta values of §1 to $10^{-20}$ (`V6`).
E.g. $g_0^{\rm VS}=\sum_n\frac{2}{n}\cdot\frac{1}{n^2}=2\zeta(3)$, $g_2^{\rm VS}=\sum_n n^{-5}=\zeta(5)$, $g_4^{\rm VS}=\tfrac12\zeta(7)$ (since $\sum_Jc_{n,J}=1/n^2$).

Two infinite towers in closed form (✔ for $a\le4$ and $a\le2$ respectively):

$$g_{a,0}=2^{\,1-a}\,\Big\langle m^{-4a-2}\Big\rangle,\qquad g_{a,1}=2^{-a}\,\Big\langle\big(2a+3-2v_1\big)\,m^{-4a-8}\Big\rangle. \tag{6.1}$$

Consequences used later: the $\sigma_2^a$ coefficients are a **Hausdorff moment sequence** in $y=m^{-4}\in(0,1]$: $\;2^{a}g_{a,0}=\langle 2\,m^{-2}\,y^{a}\rangle$ with the positive weight $2m^{-2}$.
$g_3$ is not sign-definite term by term: spin $0$ contributes $+3/m^8$, every $J\ge2$ contributes negatively (since $4\mathcal{J}^2\ge 8(D-1)>3(D-2)$ in any $D$).

---

## 7. Crossing null constraints

At level $n$ there are $\lfloor n/2\rfloor+1$ sum rules $S_{k,n-k}$ and $p(n):=\#\{(a,b):2a+3b=n\}$ Wilson coefficients, hence

$$\#\{\text{null constraints at level }n\}=\Big\lfloor\frac n2\Big\rfloor+1-p(n)=0,1,1,1,2,2,2,3,3,3,4,\dots\quad(n=0,1,2,\dots).$$

The top $p(n)$ values of $k$ define the Wilson coefficients; each lower $k$ gives one null constraint, which we name $X_n^{[k]}$ ("level $n$, from the $B_k$ tower"). Short names: $X_n:=X_n^{[0]}$, $X_n':=X_n^{[2]}$, $X_n'':=X_n^{[4]}$.

$$\boxed{\begin{aligned}
X_1&:&\Big\langle\frac{2v_1-1}{m^{4}}\Big\rangle&=0 &&[S_{0,1}]\\
X_2&:&\Big\langle\frac{2v_2-v_1-1}{m^{6}}\Big\rangle&=0 &&[S_{0,2}-S_{2,0}]\\
X_3&:&\Big\langle\frac{2v_3-v_2+v_1-1}{m^{8}}\Big\rangle&=0 &&[S_{0,3}]\\
X_4&:&\Big\langle\frac{2v_4-v_3+v_2-v_1-1}{m^{10}}\Big\rangle&=0 &&[S_{0,4}-S_{4,0}]\\
X_4'&:&\Big\langle\frac{2v_2-3v_1}{m^{10}}\Big\rangle&=0 &&[S_{2,2}-2S_{4,0}]\\
X_5&:&\Big\langle\frac{2v_5-v_4+v_3-v_2+v_1-1}{m^{12}}\Big\rangle&=0 &&[S_{0,5}]\\
X_5'&:&\Big\langle\frac{2v_3-3v_2+2v_1}{m^{12}}\Big\rangle&=0 &&[S_{2,3}-S_{4,1}]\\
X_6&:&\Big\langle\frac{2v_6-v_5+v_4-v_3+v_2-v_1-1}{m^{14}}\Big\rangle&=0 &&[S_{0,6}-S_{6,0}]\\
X_6'&:&\Big\langle\frac{2v_4-3v_3+4v_2-5v_1}{m^{14}}\Big\rangle&=0 &&[S_{2,4}-3S_{6,0}]\\
X_7,\,X_7',\,X_7''&:& S_{0,7}=0,\quad S_{2,5}-S_{6,1}&=0,\quad S_{4,3}-2S_{6,1}=0\\
X_8,\,X_8',\,X_8''&:& S_{0,8}-S_{8,0}=0,\quad S_{2,6}-4S_{8,0}&=0,\quad S_{4,4}-S_{6,2}-2S_{8,0}=0
\end{aligned}}$$

✔ all 15 vanish on VS to $10^{-20}$ (`V7`). Example: $X_1^{\rm VS}=\sum_n\frac{1}{n^2}\big(\frac{4H_{n-1}}{n}-\frac{1}{n^2}\big)=4\cdot\tfrac{\zeta(4)}{4}-\zeta(4)=0$.

In terms of the Casimir (✔ symbolic):

$$\begin{aligned}
X_1&:\ \Big\langle\frac{4\mathcal{J}^2-(D-2)}{(D-2)\,m^4}\Big\rangle=0, \\
X_2&:\ \Big\langle\frac{4\mathcal{J}^4-(6D-8)\mathcal{J}^2-D(D-2)}{D(D-2)\,m^6}\Big\rangle=0,\\
X_4'&:\ \Big\langle\frac{2\,\mathcal{J}^2\big(2\mathcal{J}^2-(5D-4)\big)}{D(D-2)\,m^{10}}\Big\rangle=0 .
\end{aligned}$$

$X_4'$ is literally the first Caron-Huot–Van Duong null constraint $\langle\mathcal{J}^2(2\mathcal{J}^2-(5D-4))/m^{10}\rangle=0$ of non-gravitational scalar EFTs: the $B_2$ tower of $f$ has the same structure as a twice-subtracted scalar dispersion relation. The whole $B_0$ tower ($X_1,X_2,X_3,X_4,\dots$) has no scalar-EFT analogue; it exists because of superconvergence.

**General algorithm.** For level $n$: form the $(\lfloor n/2\rfloor+1)\times p(n)$ integer matrix $\Lambda_{k,(a,b)}=2^a(-1)^b\binom{a}{k/2-b}$ of (5.1); every left null vector $\lambda$ gives $\langle m^{-2(n+1)}\sum_k\lambda_kc_{k,n-k}\rangle=0$. Code: `vs_common.low_coeff`, `vs_common.heavy_poly`.

**Sign pattern used in proofs.** At $J=0$ all $v_{l\ge1}$ vanish, so the $X_n^{[0]}$ kernel of a spin-0 state is exactly $-1/m^{2(n+1)}$ for every $n$ (odd $n$: $e_{0,n}=-1$; even $n$: $e_{0,n}-2=-1$), while its large-spin behaviour is $+2v_n\sim+\mathcal{J}^{2n}$. A spin-0 state can never satisfy the null constraints by itself: it must be balanced by higher spins.

---

## 8. Improved sum rules at finite $t$

Every Wilson coefficient has a forward formula (§6), so the infinitely many contact terms in $L_k(t)$ can be moved to the heavy side, leaving one-parameter families (in $t$) of sum rules with finitely many unknowns. These are what must be smeared together with $B_{-2}$ to bound $g$'s against $8\pi G$.

**$B_{-2}$** needs no improvement: (3.4).

**$B_0^{\rm imp}$.** $L_0(t)-g_0=\sum_{a\ge1}g_{a,0}(2t^2)^a=\big\langle\frac{2}{m^2}\frac{t^2/m^4}{1-t^2/m^4}\big\rangle$ by (6.1), so

$$\boxed{\;g_0=\Big\langle\frac{2m^2+t}{m^2(m^2+t)}\,P_J\!\Big(1+\frac{2t}{m^2}\Big)-\frac{2\,t^2}{m^2\,(m^4-t^2)}\Big\rangle\qquad\forall\,t\in(-1,0]\;} \tag{8.1}$$

✔ at $t=-0.2,-0.5,-0.8$ (`V8`).

**$B_2^{\rm imp}$.** With $z:=t^2/m^4$ and (6.1) for $g_{a\ge2,0}$ and $g_{a\ge1,1}$:

$$\boxed{\;2g_2-g_3\,t=\Big\langle\frac{2m^2+t}{[m^2(m^2+t)]^2}\,P_J\!\Big(1+\frac{2t}{m^2}\Big)-\frac{2}{m^6}\Big[\frac{1}{(1-z)^2}-1\Big]+\frac{t}{m^8}\Big[\frac{(3-2v_1)\,z}{1-z}+\frac{2z}{(1-z)^2}\Big]\Big\rangle\;} \tag{8.2}$$

✔ at $t=-0.2,-0.5,-0.8$. (Moving $g_3t$ to the heavy side as well gives a family for $g_2$ alone.)

The $t$-Taylor coefficients of (8.1), (8.2) at $t=0$ reproduce exactly $S_{0,0}$, the tower $X_n^{[0]}$, and $S_{2,0},S_{2,1}$, the tower $X_n^{[2]}$. For rational certificates the forward-expanded form (§5–7) is preferable: every kernel is then a polynomial in $y=1/m^2$ and $\mathcal{J}^2$.

---

## 9. Scalar versus supermultiplet partial-wave unitarity

**Claim.** For maximal supergravity in $D\le10$, unitarity of the *entire* $2\to2$ S-matrix of the massless supermultiplet is equivalent to unitarity of the single scalar-like function $s^4f(s,t)$ with $D$-dimensional *scalar* Gegenbauer partial waves. At tree level (the setting of this project) it is exactly (A4): $\operatorname{Im}f(m^2,t)=\sum_{J\ \rm even}\rho_J(m^2)P^{(D)}_J(1+2t/m^2)$, $\rho_J\ge0$.

### 9.1 Component statement (sufficient for everything we do)

The four-point superamplitude is $\mathcal{M}_4=8\pi G\,\delta^{16}(Q)\,f(s,t)$, with $\delta^{16}(Q)$ the supersymmetrisation of $\mathcal{R}^4$. For $D\le10$ the massless multiplet contains a complex scalar $\phi$ at the top of the Grassmann expansion (IIB axio-dilaton in $D=10$ and its reductions; $\phi^{1234}$ in $D=4$, $\mathcal{N}=8$), for which $\delta^{16}(Q)\to s_{12}^4$ when particles 1,2 are $\phi$ and 3,4 are $\bar\phi$ (all incoming):

$$\mathcal{M}(\phi\phi\to\phi\phi)=8\pi G\;s^4\,f(s,t). \tag{9.1}$$

Checks: the $t$-channel pole is $8\pi G\,s^4/(stu)\to 8\pi G\,s^2/(-t)$, the universal attractive graviton exchange; and the process is elastic scattering of identical scalars, so in the $s$-channel ($s=m^2>0$)

$$\operatorname{Im}\mathcal{M}(\phi\phi\to\phi\phi)=8\pi G\,m^8\,\operatorname{Im}f(m^2,t)=\sum_{J\ \rm even}(\text{non-negative})\,P^{(D)}_J(\cos\theta),$$

with *scalar* Gegenbauers of the actual spacetime dimension because the external states are scalars, and even $J$ because $\phi\phi$ is a state of identical bosons ($f(s,t)=f(s,u)$). Since $m^8>0$ this is (A4).

The crossed process $\phi\bar\phi\to\phi\bar\phi$ has amplitude $8\pi G\,u^4f(s,t)$ (or $t^4f$). Its absorptive part is $m^8\big(\tfrac{1+x}{2}\big)^4\sum_J\rho_JP_J(x)$, which is automatically a non-negative Gegenbauer sum, because $\tfrac{1+x}{2}=\tfrac12(P_0+P_1)$ and products of Gegenbauer polynomials have non-negative linearisation coefficients (✔ exact check for $D=4,5,6,10$, $J\le6$). So this channel gives nothing new: (A4) from $\phi\phi\to\phi\phi$ is the strongest component condition.

### 9.2 Why nothing stronger hides in the other $2^{16}$ component amplitudes

Let $G=SO(D-1)$ be the massive little group and $H=SO(D-2)$ the stabiliser of the collision axis.

1. A massless state has 16 active supercharges forming a Clifford algebra with irreducible module of dimension $2^8=256$ (the supermultiplet). A two-particle state in its rest frame is annihilated by none of the 32 supercharges; particle 1 carries the 16 of one $\gamma^{0z}$-chirality and particle 2 the other 16. Hence, as $H$-representations, $\mathbf{256}\otimes\mathbf{256}\cong\operatorname{Res}^G_H\,\mathbf{2^{16}}$, where $\mathbf{2^{16}}$ is the irreducible module of the 32-supercharge rest-frame Clifford algebra (the smallest massive long multiplet).
2. The two-particle Hilbert space at fixed total momentum is $\operatorname{Ind}_H^G(\mathbf{256}\otimes\mathbf{256})$. By the tensor identity $\operatorname{Ind}_H^G(\operatorname{Res}V)\cong V\otimes\operatorname{Ind}_H^G\mathbf{1}$,
$$\mathcal{H}_{2}\;\cong\;\mathbf{2^{16}}\otimes L^2(S^{D-2})=\mathbf{2^{16}}\otimes\bigoplus_{J\ge0}[J],$$
with $[J]$ the spin-$J$ traceless symmetric tensor of $SO(D-1)$; Bose/Fermi statistics keeps $J$ even.
3. The S-matrix commutes with the 32 supercharges, which act irreducibly on the first factor, so by Schur $S=\mathbf{1}_{2^{16}}\otimes S'$; and it commutes with $G$, whose generators act on the first factor through supercharge bilinears, so $S'$ is $G$-invariant on $\bigoplus_J[J]$: $S'=\bigoplus_Js_J(s)\,\mathbf 1_{[J]}$.

Therefore the whole supermultiplet S-matrix is one function $s_J(s)$ per even $J$, exactly as for a single scalar in $D$ dimensions; each $s$-channel exchange is a long multiplet $\mathbf{2^{16}}\otimes[J]$ whose contribution to the superamplitude is $\delta^{16}(Q)\,P^{(D)}_J(\cos\theta)$ times a non-negative number ($\delta^{16}(Q)$ is the kernel of the identity on the $\mathbf{2^{16}}$ factor). Unitarity of every component, including all spinning-graviton helicity amplitudes, is equivalent to $|s_J|\le1$, and the component (9.1) reads off $s_J$ directly.

**Normalisation (non-perturbative form).** With $S_J=1+ia_J$ and identical-particle phase space,

$$8\pi G\,s^4f(s,t)=s^{\frac{4-D}{2}}\sum_{J\ \rm even}n^{(D)}_J\,a_J(s)\,P^{(D)}_J\Big(1+\frac{2t}{s}\Big),\qquad n^{(D)}_J=\frac{(4\pi)^{D/2}(D+2J-3)\,\Gamma(D+J-3)}{\pi\,\Gamma(\frac{D-2}{2})\,\Gamma(J+1)},$$

and $|S_J|\le1\iff 2\operatorname{Im}a_J\ge|a_J|^2$, so $0\le\operatorname{Im}a_J\le2$. Therefore

$$\rho_J(m^2)=\frac{n^{(D)}_J\,\operatorname{Im}a_J(m^2)}{8\pi G\;m^{D+4}},\qquad 0\le\rho_J(m^2)\le\frac{2\,n^{(D)}_J}{8\pi G\,m^{D+4}} .$$

✔ $n^{(D)}_J=2^D(2\pi)^{D-2}\dim[J]/\mathrm{Vol}(S^{D-2})$ follows from massless two-body phase space $\int d\Pi_2=\frac{s^{(D-4)/2}}{2^{D-1}(2\pi)^{D-2}}\int d\Omega_{D-2}$ and $\int d\Omega'\,P_J(n\!\cdot\!n')P_{J'}(n'\!\cdot\!n'')=\delta_{JJ'}\frac{\mathrm{Vol}(S^{D-2})}{\dim[J]}P_J(n\!\cdot\!n'')$; $n^{(4)}_J=16\pi(2J+1)$. At tree level only $\rho_J\ge0$ is used: the upper bound is $O(1/G)$ and invisible at leading order.

### 9.3 Scope and caveats

- $D=11$: there is no scalar in the multiplet, so §9.1 has no literal component; §9.2 still applies abstractly, but identifying the abstract orbital function with $P^{(11)}_J$ of the physical angle needs a separate argument. Not needed for the spec's $D=4,5,6,10$.
- $D<10$ for strings: tree-level VS on a torus with zero external Kaluza–Klein/winding charge is the same function $f_{\rm VS}$, and $SO(9)\to SO(D-1)$ branching of $[J]$ is a non-negative sum of $[J']$, so $D=10$ positivity implies positivity for all $D\le10$ (the "dimension-restriction" property; ✔ exact for $D=4,5,6$, $n\le8$).
- Less supersymmetry: for half-maximal or non-supersymmetric gravity the stripped function does not exist and spinning partial waves are a genuine matrix problem. Everything here is specific to 32 supercharges.

---

## 10. Verification log

`theory/verify/verify_dispersion.py` (helpers in `theory/verify/vs_common.py`), 50/34/30-digit `mpmath` + exact `sympy`/`Fraction` arithmetic:

| block | what is checked | result |
|---|---|---|
| V1 | Taylor coefficients of $stu\,f_{\rm VS}$ on rays $(1,1),(1,2),(2,-1)$ through degree 9 vs $g_0,\dots,g_6'$ | pass, $\le10^{-40}$ |
| V2 | VS residues $=[(t+1)_{n-1}/n!]^2$; exact $c^{(D)}_{n,J}\ge0$, odd $J$ absent ($D=4,5,6,10$, $n\le8$) | pass |
| V3 | $v^{(D)}_{J,k}$ closed form (4.1); ${}_2F_1$ form | pass, exact |
| V4 | master sum rule (3.3) for $k=-2,0,2,4,6$ at $t=-\frac12,-\frac3{10}$ (contour residue vs spectrum sum); $B_{-2}$ exact at $t=-1,-2,-3,-4,-7$; (1.2) vs spectrum at $t=-\frac1{20}$ with Wilson coefficients through level 20 | pass, $\le10^{-18}$ ($10^{-15}$ for the level-20 series, limited by tail summation precision) |
| V5 | all $S_{k,i}$, $k+i\le8$ (25 sum rules); exact $D$-independence of spin moments | pass, $\le10^{-20}$ |
| V6 | sum rules for $g_0,\dots,g_8'$ and the towers (6.1) | pass, $\le10^{-20}$ |
| V7 | null constraints $X_1,\dots,X_8''$ (15 constraints) and their $\mathcal{J}^2$ forms | pass, $\le10^{-20}$ |
| V8 | improved sum rules (8.1), (8.2) at $t=-0.2,-0.5,-0.8$ | pass, $\le10^{-18}$ |
| V9 | $n^{(D)}_J$ phase-space identity; positivity of $(\frac{1+x}{2})^4P_J$ | pass |

Not numerically checkable against VS (conceptual): the representation-theoretic argument of §9.2 and the non-perturbative upper bound on $\rho_J$.
