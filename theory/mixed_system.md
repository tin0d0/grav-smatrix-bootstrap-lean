# The mixed $(g,X_1)$ system: what positivity between $gg\to gg$, $gg\to gX_1$ and $gX_1\to gX_1$ can decide

**Owner:** `theorist-fable`. Conventions of `RESEARCH_SPEC.md`; notation of `uniqueness_siege.md` (**[US]**), `five_point.md` (**[FP]**) and `five_point_uniqueness.md` (**[5U]**).
**Verification:** `theory/verify/verify_mixed.py` — 27 checks, all pass. ✔ marks a statement checked there; **[lit]** marks a statement taken from the literature.
**Corrections (Phase 4, see `mixed_k_dispersion.md` §1):** (i) $k$ is not symmetric under $s\leftrightarrow u$, and its pole with residue $\lambda_1^2$ is at $u=0$, not $s=0$; the two bullets on $k$ in §6 are superseded. (ii) The singlet counting of §1 assumes $SU(8)$; the string has $SU(4)\times SU(4)$, so $g\otimes X_1$ also has two helicity-0 singlets. The $2\times2$ system below is a principal block of the larger Gram matrix and stays a necessary condition. (iii) The string's $k$ is now derived there, with $\sigma_{n,J}$.
**Status:** §1–§5 are derived here. The string's $gX_1\to gX_1$ amplitude is **not** derived; every statement below is written so that it does not need it. No target is excluded. §6 states what a real exclusion requires.

---

## 0. Verdict

| question | answer | status |
|---|---|---|
| What is the positivity condition? | At each level $n$ and spin $J\ge2$: $c_{n,J}^2\le\rho^{f}_{n,J}\,\rho^{k}_{n,J}$, with $c$ from $gg\to gX_1$ and $\rho^k$ from $gX_1\to gX_1$. Nothing at $J=0$. | §1 |
| What are the partial waves of $gg\to gX_1$? | In four dimensions, the $D=8$ Gegenbauer coefficients of $q_n(t)=-\mathrm{Res}_{s=n}\hat h/(tu)^2$. For the string they all have one sign. | §2 ✔ |
| Is there a sum rule tying the mixed couplings to gravity? | Yes: $\sum_{n\ge2}R^h_n(t)\,(2n-1+t)=t^2(1+t)$ for $t<-1$. The right-hand side is the equivalence principle. | §3 ✔ |
| Does any deformation pass with the string's own $\hat h$ and $k$? | It would have to raise every $J\ge2$ density. No member of the class does (defect $\le5$, $n\le24$, numerical LP). | §5 ✔ |
| Does the system exclude the extreme points? | **Not by anything proved here.** The lower end of $f_{\rm sat1}$ is invisible ($J=0$). At the upper ends the leading trajectory forces $\hat h$ or $k$ to differ from the string's by a factor growing like $n$, and for the survivor an explicit admissible $\hat h$ does it. | §5 ✔ |
| What would exclude something? | The sum rules of $gX_1\to gX_1$ acting through the positive matrix: a numerical problem with one unknown function more. | §6 |

---

## 1. The system

**States.** Decompose two-particle states into long multiplets of the massive $\mathcal N=8$ algebra. $g\otimes g$ contains $2^8\cdot2^8/2^{16}=1$ effective state per spin: an $SU(8)$ singlet with helicity $0$. $g\otimes X_1$ contains $2^8$; the singlets among them are the two with helicity $\pm2$ (the ends of the graviton multiplet), exchanged by parity.

**Couplings.** A multiplet $Y$ at level $n$ with singlet superprimary of spin $J$ has

- one coupling to $gg$: $C^{Y}_{gg}$, any even $J\ge0$;
- one coupling to $gX_1$ (up to parity): $C^{Y}_{gX}$, **only if $J\ge2$**, or if $Y=X_1$ ([5U] §3).

**Three functions.** $f$ ($gg\to gg$), $\hat h$ ($gg\to gX_1$, [5U] §3), and the helicity-preserving $gX_1\to gX_1$ amplitude, which I call $k$. In the channel where $Y$ is exchanged,
$$\rho^f_{n,J}=\sum_Y (C^Y_{gg})^2,\qquad c_{n,J}=\sum_Y C^Y_{gg}C^Y_{gX},\qquad \rho^k_{n,J}=\sum_Y (C^Y_{gX})^2,$$
the sums running over the multiplets degenerate at $(n,J)$. Hence
$$\boxed{\;c_{n,J}^2\le\rho^f_{n,J}\,\rho^k_{n,J}\qquad(n\ge2,\ J\ge2),\;}\tag{1.1}$$
with equality when $(n,J)$ holds a single multiplet. Levels 0 and 1 are rank one and universal up to $\lambda_1^2=\rho^f_{1,0}$.

**What the three functions do not contain.** $k$ also has the channel $gg\to X_1\bar X_1$, whose residues $\sum C_{gg}C_{XX}$ have no sign; positivity there needs $X_1X_1\to X_1X_1$. That channel does couple to $J=0$. It is outside the system as posed.

**Normalization.** (1.1) is invariant under rescaling the states, so I use it only in ratio to the string:
$$\Big(\frac{c^T_{n,J}}{c^{\rm VS}_{n,J}}\Big)^2\le\ \sigma_{n,J}^{-1}\ \frac{\rho^T_{n,J}}{\rho^{\rm VS}_{n,J}}\ \frac{\rho^{k,T}_{n,J}}{\rho^{k,\rm VS}_{n,J}},\qquad \sigma_{n,J}:=\frac{(c^{\rm VS}_{n,J})^2}{\rho^{\rm VS}_{n,J}\,\rho^{k,\rm VS}_{n,J}}\in(0,1].\tag{1.2}$$
On the leading trajectory $J=2n-2$ the string has one multiplet [lit], so $\sigma=1$ there. Elsewhere $\sigma$ needs the string's $k$.

---

## 2. Partial waves of $gg\to gX_1$

In the channel $s=n\ge2$: $t=-\frac{n-1}2(1-x)$, $u=-\frac{n-1}2(1+x)$, $x=\cos\theta$. By [5U] §3 the residue is
$$-\operatorname{Res}_{s=n}\hat h=(tu)^2\,q_n(t),$$
one factor $tu$ from the stripped spinors and one from $d^J_{0,2}\propto(1-x^2)P^{(2,2)}_{J-2}(x)$. Since $P^{(2,2)}_k$ is the Gegenbauer polynomial of $D=8$ ✔,
$$q_n(t(x))=\sum_{J=2}^{2n-2}c_{n,J}\,P^{(8)}_{J-2}(x):$$
**the mixed partial waves in four dimensions are the eight-dimensional scalar partial waves of $q_n$.**

For the string, $q_n=-\big[(t+1)_{n-2}/(n-1)!\big]^2$ ✔, so $q_2=-1$, $q_3=-\frac14(t+1)^2$. Only even $J$ appear, $J_{\max}=2n-2$, and **all $c^{\rm VS}_{n,J}$ have the same sign** for $2\le n\le24$ ✔. This is not required by (1.1); it says the angle between the vectors $C_{gg}$ and $C_{gX}$ never passes $90°$ in the string.

Four-dimensional conditions are necessary in any $D\ge4$ (restrict the momenta to four dimensions), so this basis can be used for a $D=10$ target as it stands. The $D$-dimensional basis is not derived here.

---

## 3. The sum rule

$\hat h$ is symmetric, behaves as $s^{2t}$ at fixed $t$, and its residue at $s=n$ is $-R^h_n(t)$. For $t<-1$ the contour integral of $(s-u)\,\hat h$ at fixed $t$ vanishes, giving
$$\sum_{n\ge1}R^h_n(t)\,(2n-1+t)=0.$$
The $n=1$ term is universal, $R^h_1=tu|_{s=1}=-t^2$ (minimal coupling of the graviton to $X_1$). So in any theory
$$\boxed{\;\sum_{n\ge2}R^h_n(t)\,(2n-1+t)=t^2(1+t)\qquad(t<-1),\;}\qquad R^h_n=(tu)^2\sum_Jc_{n,J}P^{(8)}_{J-2}.$$
✔ for the string at $t=-1.6,\,-2.35,\,-3.1$; the deformation $\delta\hat h$ of [5U] Proposition 3 obeys the homogeneous rule ✔; for $t>-1$ the sum diverges ✔.

Reading: the $J\ge2$ states that couple to both $gg$ and $gX_1$ cannot be removed. Their weighted sum is fixed by the gravitational coupling of $X_1$, in units where $\hat h=s+\dots$. The zeroth-moment rule is empty for a symmetric function; this is the first one.

---

## 4. The leading trajectory

There (1.2) has $\sigma=1$:
$$\Big(\frac{c^T_{\rm lead}}{c^{\rm VS}_{\rm lead}}\Big)^2\le\frac{\rho^T_{\rm lead}}{\rho^{\rm VS}_{\rm lead}}\cdot\frac{\rho^{k,T}_{\rm lead}}{\rho^{k,\rm VS}_{\rm lead}}.\tag{4.1}$$
The targets have, in every dimension ✔,
$$f_{\rm sat1}:\ \frac{\rho^T_{\rm lead}}{\rho^{\rm VS}_{\rm lead}}=1-\epsilon\frac n{n+1},\qquad f_{\rm VS}+cW:\ 1-c\,\frac{n(n-1)}{(n+2)(n+3)},$$
and the deformation of [5U] Proposition 3 has $\ c_{\rm lead}[\delta\hat h]/c^{\rm VS}_{\rm lead}=-\frac{n(n-1)}{(n+1)(n+2)}$ ✔.

---

## 5. What the system does to the targets

**(a) $J=0$ is invisible.** The lower end of the $f_{\rm sat1}$ window is $\rho_{2,0}=0$; in $D=5$ and $D=10$ both ends of the survivor's window are $J=0$ waves ([5U] §7). (1.1) does not see them.

**(b) Nothing passes for free.** If $T$ has the string's levels 0 and 1 and $\rho^T_{n,J}\ge\rho^{\rm VS}_{n,J}$ for all $J\ge2$, then $(f_T,\hat h_{\rm VS},k_{\rm VS})$ satisfies (1.1) everywhere, because the string does. I looked for such $T$ in the classified class: over all $V_{a,b}$ with $a\ge2$ and defect $\le5$ (8 directions), $n\le24$, $D=4$ and $10$, the cone $\{\delta\rho_{n,J}\ge0\ \forall J\ge2\}$ intersected with unitarity at $J=0$ is $\{0\}$: every coefficient is pinned to zero ✔ (floating-point LP). A run outside the script with defect $\le6$ (11 directions), $n\le30$, $D=4,5,10$ found no direction that changes $g_0$. The partial waves of $W$ have both signs at every level $n\ge3$ ✔. So every such deformation lowers some $J\ge2$ density, and wherever the string is rank one there, $\hat h$ or $k$ must move with it. This is evidence for rigidity of the triple, not a proof: away from the leading trajectory the string's slack $\sigma_{n,J}$ is unknown.

**(c) The upper extreme points, on the leading trajectory.** With $\hat h=\hat h_{\rm VS}$ and $k=k_{\rm VS}$, (4.1) fails at every level for $\epsilon>0$ and for $c>0$ ✔. At the ends $\epsilon=1$ and $c=1$ the ratio $\rho^T_{\rm lead}/\rho^{\rm VS}_{\rm lead}$ is $\frac1{n+1}$ and $\frac{6(n+1)}{(n+2)(n+3)}$: either the $gX_1$ couplings of the leading trajectory grow by a factor of order $n$ relative to the string's, or those in $\hat h$ fall by one.

- *Survivor.* $\hat h=\hat h_{\rm VS}+c\,\delta\hat h$ with $k=k_{\rm VS}$ satisfies (4.1) at every level for every $0<c\le1$. Proof: with $r'=\frac{n(n-1)}{(n+1)(n+2)}\le1$ and $r=\frac{n(n-1)}{(n+2)(n+3)}\le r'$, $(1-cr')^2\le1-cr\iff 2r'-cr'^2\ge r$, and $2r'-cr'^2\ge r'\ge r$. ✔ ($n\le4000$). Half that coefficient is not enough at large $n$ ✔. So the leading trajectory does not exclude the survivor, including its $D=4$ end $c=1$.
- *$f_{\rm sat1}$ at $\epsilon=1$.* No single multiple of $\delta\hat h$ works: $n=2$ needs a coefficient $\ge2.54$, large $n$ needs it to tend to 1 ✔. That rules out one one-parameter family and nothing more; [5U] Proposition 3 is one member of an infinite set of admissible deformations, and $k$ is free as well. For $f_{\rm sat1}$ the level-1 residue also changes, which changes the massless pole of $k$ in the $gX_1$ channel (its residue is $\lambda_1^2$).

**(d) Sub-leading trajectories.** Not analysed: they need $\sigma_{n,J}$, hence the string's $k$.

So the answer to "what does it exclude for the extreme points" is: nothing that I can prove. The conditions are non-trivial (b, c) and visibly satisfiable where I can test them (c).

---

## 6. What a real exclusion requires

An exclusion must show that no pair $(\hat h,k)$ exists for the target. The unknowns and their constraints:

- $\hat h$: symmetric on $s+t+u=1$; $\hat h=s+O(s^2)$; residue $-tu$ at $s=1$; residues $(tu)^2q_n$ with $\deg q_n\le2n-4$; the sum rule of §3 and its higher moments.
- $k$: the helicity-preserving $gX_1\to gX_1$ function on $s+t+u=2$. *Superseded:* it is **not** symmetric under $s\leftrightarrow u$. Poles at $s=1$ ($X_1$, universal) and $s=n\ge2$ with $\rho^k_{n,J}\ge0$ in $d^J_{2,2}\propto(1+x)^2P^{(0,4)}_{J-2}$; in the $u$-channel at $u=0$ (graviton, residue $\lambda_1^2$), $u=1$ and $u=m\ge2$ with separate non-negative densities; a universal graviton pole at $t=0$; Regge behaviour bounded by spin 2. See `mixed_k_dispersion.md`.
- the matrix $\begin{pmatrix}\rho^T&c\\c&\rho^k\end{pmatrix}\succeq0$ at each $(n,J\ge2)$, with $\rho^T$ given.

The mechanism: the graviton pole of $k$ at $t=0$ gives a sum rule that bounds $\rho^k$ from above (as the $8\pi G$ rule does for $f$, and with the same need for smearing in $D=4$); §3 keeps the $c_{n,J}$ from vanishing; (1.1) links the two through $\rho^T$. Where $\rho^T$ is small at $J\ge2$ the three pull against each other. Whether they conflict is a semidefinite problem. I have not derived the dispersion relation of $k$ with its spinning partial waves, nor the string's $k$ (it sits in a six-point double residue, or in the literature on massive string amplitudes), which the problem needs as its feasibility check.

Two cautions for whoever runs it. First, feasibility of the string point must be reproduced before any exclusion is believed; that needs $k_{\rm VS}$. Second, by [FP] Theorem 1 mixtures of rescaled strings are consistent at all multiplicities, so the mixed system can at best cut the same-spectrum class; it cannot return $\{f_{\rm VS}\}$ among all amplitudes.

---

## 7. Verification log (`theory/verify/verify_mixed.py`, 27 checks)

| block | content | result |
|---|---|---|
| M1 | $P^{(8)}_k=P^{(2,2)}_k$ normalized; $-\mathrm{Res}\,\hat h_{\rm VS}=(tu)^2q_n$; even $J$, $J_{\max}=2n-2$, single sign ($n\le24$, exact); leading ratio of $\delta\hat h$ | pass |
| M2 | sum rule of §3 at three values of $t$ for $\hat h_{\rm VS}$ and $\delta\hat h$; divergence for $t>-1$ | pass ($t=-1.6$ to $3\times10^{-6}$ only: terms fall as $n^{2t+1}$) |
| M3 | leading-trajectory ratios of $f_{\rm sat1}$ and $f_{\rm VS}+cW$ (exact, $n\le19$) | pass |
| M4 | the leading-trajectory statements of §5(c) | pass |
| M5 | the cone of §5(b) is $\{0\}$ (LP, floating point); sign pattern of $W$ | pass |

Not verified: the uniqueness of the leading-trajectory multiplet in the string [lit]; the counting of couplings in §1, which is representation theory checked only through its consequences in [5U] (residues divisible by $(tu)^2$, $J=0$ absent); the $d^J_{2,2}$ basis and pole structure of $k$ in §6, which are stated from kinematics and not tested against any amplitude.
