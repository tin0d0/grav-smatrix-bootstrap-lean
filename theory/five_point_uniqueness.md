# Five-point uniqueness: the exact five-point amplitude, its factorization laws, and what they decide

**Owner:** `theorist-fable`. Conventions of `RESEARCH_SPEC.md`; notation of `uniqueness_siege.md` (**[US]**) and `five_point.md` (**[FP]**).
**Verification:** `theory/verify/verify_5pt.py` — 54 checks, all pass. ✔ marks a statement checked there; **[lit]** marks a statement taken from the literature; **[V]** marks a result of `verifier-neon-2` (`results/audit_phase3_5pt.md`) that I quote and did not re-derive.
**Status:** Theorems 1 and 2 and Propositions 3–5 are proved here. The question "does a five-point amplitude exist that factorizes onto $f_{\rm sat1}$ or onto the $K=3$ survivor" is **not decided**; §7 says exactly what is missing.

---

## 0. Verdict

| question | answer | status |
|---|---|---|
| Can a deformed four-point amplitude be lifted by dressing the string five-point amplitude with a function of the Mandelstams, $M_5^T=Q\,M_5^{\rm VS}$? | **No, for any target and any $Q$.** Two theories whose five-point amplitudes are proportional have the same four-point amplitude. | Theorem 2 ✔ |
| What does massless factorization fix at five points? | One combination $A-B/e_{45}$ on each channel, and **both** functions $A$, $B$ in closed form on every adjacent double locus $s_{34}=s_{45}=0$. | Theorem 1 ✔ |
| Can a non-supergravity theory have a parity-even stripped amplitude ($B=0$)? | **No.** $B\neq0$ already at order $g_0$. | Corollary 1.1 ✔ |
| What is the level-1 factorization datum $M_4(g,g,g,X_1)$ of the string? | $\hat h_{\rm VS}=\prod_x\Gamma(1-x)/\Gamma(x)$ on $s+t+u=1$, stripped of $(\langle12\rangle\langle23\rangle\langle31\rangle)^{-2}$. Only spins $J\ge2$ are exchanged between $gg$ and $gX_1$ above level 1. | §3 ✔ |
| Do the level-1 and double-residue equations constrain the deformation? | **No.** The $(1,1)$ double residue is universal, and $\hat h$ admits deformations that respect everything a four-point function with one massive leg must respect. | Proposition 3 ✔ |
| Does the $K=3$ survivor obey the six-point relation $g_3=\frac12g_0^2$? | **No:** $g_3-\frac12g_0^2=-\frac{c(c+502)}{93312}$, non-zero on the whole unitarity window; $c>0$ lies below the parabola. | §6 ✔ (also [V]) |
| Do further supersymmetric six-point relations close the window $[2.4359,\,2.4430]$? | **No such relation exists** beyond $D^6R^4$ [lit]. | §6 |
| Is there a five-point amplitude for $f_{\rm sat1}$ or the $K=3$ survivor? | **Open.** No such amplitude is constructed here and no obstruction is proved outside the classes listed in §5. | §7 |

One correction to earlier work of mine is recorded in §6: the unitarity windows of the $K=3$ survivor in [US] §7.3 were too wide (a missing factor in my script, found by `verifier-neon-2`).

---

## 1. Setup

**What is assumed.** The function $f(s,t)$ is by definition the four-graviton amplitude stripped of the maximally supersymmetric prefactor, so supersymmetric kinematics is part of the question and I keep it. Nothing else is assumed: no worldsheet, no double copy, no left-right symmetry. Five momenta span four dimensions, and with maximal supersymmetry a five-point amplitude has only the MHV sector and its conjugate, so the four-dimensional $\mathcal N=8$ formalism loses nothing at five points [lit].

**Two functions.** Write $s_{ij}=\langle ij\rangle[ij]$ and
$$M_5=\delta^{16}(Q)\,m_5,\qquad N(5)=\prod_{i<j}\langle ij\rangle,\qquad \varepsilon=[12]\langle23\rangle[34]\langle41\rangle-\langle12\rangle[23]\langle34\rangle[41],$$
$$\varepsilon^2=T^2-4s_{12}s_{23}s_{34}s_{41},\qquad T=s_{12}s_{34}-s_{13}s_{24}+s_{14}s_{23}\ ✔.$$
$m_5$ has weight $-4$ in every $\lambda_i$, as $1/N(5)$ has; $\varepsilon$ has weight zero and is odd under parity. So
$$\boxed{\;X:=-m_5\,N(5)=\varepsilon\,A(s_{ij})+B(s_{ij})\;}$$
with two functions of the five independent Mandelstams, uniquely. Under $S_5$, $N(5)$ and $\varepsilon$ are alternating, so **$A$ is symmetric and $B$ is alternating** ✔.

- Supergravity: $A=1$, $B=0$ (KLT with field-theory kernel gives $m_5=-\varepsilon/N(5)$ ✔).
- Type II string (built in the script from the open-string functions $F_1,F_2$ as ${}_3F_2(1)$ and the KLT kernel): $A-1=O(s^3)$, $B=O(s^5)$, both at order $\zeta(3)$ ✔; at the reference point $(s_{12},s_{23},s_{34},s_{45},s_{51})=(-0.23,-0.31,-0.37,-0.41,-0.19)$: $A=1.08683207562463$, $B=-0.0267263454159368$ ✔.

The five-point problem for a target $f_T$ is therefore: **find a symmetric $A$ and an alternating $B$** with the pole structure, Regge behaviour and factorization of the next sections. A dressing $Q\,M_5^{\rm VS}$ moves $A$ and $B$ together; the general problem has two independent unknowns.

---

## 2. Massless factorization

Let $F(s,t):=stu\,f(s,t)$, so $F\equiv1$ in supergravity and $F(0,t)=1$ always.

**Lemma 2.1 (the Gram determinant is a square on a massless channel).** On $s_{45}=0$,
$$\varepsilon^2=e_{45}^2,\qquad e_{45}:=s_{12}(s_{51}-s_{23})+s_{23}s_{34}.$$
*Proof.* There $s_{13}=-s_{12}-s_{23}$, $s_{24}=s_{51}-s_{23}-s_{34}$, $s_{14}=s_{23}-s_{51}$. With $a=s_{12}(s_{51}-s_{23})$, $b=s_{23}s_{34}$ one finds $T=a-b$ and $4s_{12}s_{23}s_{34}s_{41}=-4ab$, so $\varepsilon^2=(a+b)^2$. ∎ The two signs are the two branches: $\varepsilon=-e_{45}$ on $\langle45\rangle=0$ and $\varepsilon=+e_{45}$ on $[45]=0$ (in the conventions of the script ✔).

**Single channel.** The MHV superamplitude has a pole only on the branch $\langle45\rangle=0$ (the three-point factor must be anti-MHV for the Grassmann degrees to add up to 16). Factorization there reads $X/\varepsilon\to F(s_{12},s_{23})$, the normalization being fixed by supergravity. As an identity between functions of the Mandelstams,
$$\boxed{\;A-\frac{B}{e_{45}}=F(s_{12},s_{23})\qquad\text{on } s_{45}=0,\;}\tag{2.1}$$
for all $s_{34}$, $s_{51}$, and the same with relabelled legs on the other nine channels. The right-hand side does not depend on $s_{34},s_{51}$; $A$ and $B$ do. For the string: $X/\varepsilon\to F_{\rm VS}(s_{12},s_{23})$ on $\langle45\rangle\to0$ to $10^{-11}$, while the other branch gives a different number ($1.0618$ against $1.1219$) ✔.

**Theorem 1 (adjacent double channel).** On $s_{34}=s_{45}=0$, for every theory,
$$A=\tfrac12\big[F(s_{12},s_{23})+F(s_{12},s_{51})\big],\qquad B=-\tfrac12\,s_{12}(s_{51}-s_{23})\big[F(s_{12},s_{23})-F(s_{12},s_{51})\big].$$
*Proof.* The reflection $3\leftrightarrow5$, $1\leftrightarrow2$ is an even permutation, so it fixes $A$, $B$ and $\varepsilon$; it maps the channel $(45)$ to $(34)$ and $e_{45}$ to $e_{34}=s_{12}(s_{23}-s_{51})+s_{51}s_{45}$. Hence $A-B/e_{34}=F(s_{12},s_{51})$ on $s_{34}=0$. On the double locus $e_{45}=-e_{34}=s_{12}(s_{51}-s_{23})=:e$, so
$$A-\frac Be=F(s_{12},s_{23}),\qquad A+\frac Be=F(s_{12},s_{51}).\ ∎$$
The relative sign is the content. In spinors: $\langle34\rangle=\langle45\rangle=0$ makes $\lambda_3,\lambda_4,\lambda_5$ parallel, which forces $s_{12}=0$; for $s_{12}\ne0$ the double locus is reached only with $\langle34\rangle=0$ and $[45]=0$ (or the conjugate), and the two channels see opposite signs of $\varepsilon$. On a disjoint pair such as $s_{12}=s_{45}=0$ both channels sit on the same branch and give the single condition $A+B/\varepsilon=1$ ✔.

Checked on the string at $s_{34}=s_{45}=10^{-8}$: $A$ to $6\times10^{-9}$, $B$ to $10^{-10}$, with the sign as written ✔. The values are consistent with the $S_5$ properties on every such locus for any crossing-symmetric $F$ (the transposition $(35)$ maps the locus to itself, leaves the formula for $A$ invariant and flips that for $B$), so massless factorization alone obstructs nothing.

**Corollary 1.1 ($B$ is forced).** If $B\equiv0$ then $F(s_{12},s_{23})=F(s_{12},s_{51})$ for independent arguments, so $F$ is constant and the theory is supergravity. Quantitatively, on the double locus
$$A-1=\tfrac{g_0}2\big[\sigma_3(s_{12},s_{23})+\sigma_3(s_{12},s_{51})\big]+\dots,\qquad B=-\tfrac{g_0}2\,s_{12}^2\,(s_{51}-s_{23})^2\,(s_{12}+s_{23}+s_{51})+\dots\ ✔$$
with $\sigma_3(s,t)=-st(s+t)$: the parity-even part of $X$ starts at the order of $R^4$ with coefficient $g_0$.

**Theorem 2 (no proportional pair).** Let $T$, $T'$ be two theories and suppose $M_5^T=Q\,M_5^{T'}$ with $Q$ a meromorphic function of the Mandelstams that is not identically singular on $s_{34}=s_{45}=0$. Then $f_T=f_{T'}$.

*Proof.* $Q$ is parity-even, so $A_T=QA_{T'}$ and $B_T=QB_{T'}$. By Theorem 1, on the double locus $F_T(s_{12},s_{23})=Q\,F_{T'}(s_{12},s_{23})$ and $F_T(s_{12},s_{51})=Q\,F_{T'}(s_{12},s_{51})$ with the same $Q(s_{12},s_{23},0,0,s_{51})$. So $r:=F_T/F_{T'}$ satisfies $r(s_{12},s_{23})=r(s_{12},s_{51})$ for independent arguments: $r$ does not depend on its second argument. It is symmetric, hence constant, and $r(0,t)=1$. ∎

Theorem 2 does not use the symmetry of $Q$, the spectrum, unitarity or Regge behaviour. It disposes of every multiplicative ansatz at once, including $Q_5\,M_5^{\rm VS}$ for $f_{\rm sat1}$ (for which $r=1-\epsilon\,stu/\prod(1+x)$ visibly depends on $t$ ✔) and for every member of the class $\mathcal A_K$ of [US] §7. A lift, if it exists, must move $A$ and $B$ differently.

---

## 3. Level 1: the amplitude of three gravitons and one massive multiplet

**Result.** For the string, the residue of $m_5$ at $s_{45}=1$, multiplied by $\langle45\rangle^4(\langle12\rangle\langle23\rangle\langle31\rangle)^2$, depends only on $s=s_{12}$, $t=s_{23}$, is the same on both parity branches and for all $s_{34},s_{51}$, and equals
$$\boxed{\;\hat h_{\rm VS}(s,t)=\prod_{x\in\{s,t,u\}}\frac{\Gamma(1-x)}{\Gamma(x)},\qquad s+t+u=1\;}\ ✔\ (\text{four points, }10^{-14}).$$
So level 1 is one long multiplet $X_1$ with a scalar bottom state, and
$$M_4(g,g,g,X_1)=\lambda_1\,\delta^{16}(Q)\,\frac{\hat h(s,t)}{(\langle12\rangle\langle23\rangle\langle31\rangle)^2},\qquad \lambda_1^2=-\operatorname{Res}_{s=1}f.$$
The open string gives $\hat h_{\rm open}=\Gamma(1-s)\Gamma(1-t)/\Gamma(u)$ after stripping $\langle45\rangle^2\langle12\rangle\langle23\rangle\langle31\rangle$ ✔, and the two are related by KLT at level 1: $\hat h_{\rm VS}=\frac{\sin\pi t}{\pi}\hat h_{\rm open}(s,t)\,\hat h_{\rm open}(t,u)$ ✔.

**Agreement and disagreement with [V].** `verifier-neon-2` extracted the same residue independently, as a rank-one matrix times $stu\prod\Gamma(1-x)/\Gamma(1+x)$, which is $\hat h_{\rm VS}$. The audit then calls $h=-(st+tu+us)\prod\Gamma(-x)/\Gamma(1+x)$ the stripped amplitude; that is $\hat h_{\rm VS}\,(st+tu+us)/(stu)^2$. The two differ by what is stripped, and it matters for partial waves: the factor $st+tu+us$ is not part of the superamplitude ✔ (the ratio of the measured residue to that form varies from point to point), and the scalar Gegenbauer expansion applied to $h$ in the audit is not the partial-wave expansion of $gg\to gX_1$. The next paragraph gives the correct one.

**Selection rule.** Strip $\delta^{16}(Q)$ from a three-point amplitude of a graviton, $X_1$ and a level-$n$ multiplet $Y$ with superprimary spin $J$: what remains has weight $-4$ in $\lambda_3$ and is the amplitude of a helicity-$2$ massless particle with the bottom state of $X_1$ (a scalar) and the top state of $Y$ (spin $J$). For unequal masses this exists only if $J\ge2$, and is then unique; for equal masses ($Y=X_1$) the minimal coupling exists at $J=0$. On the other side, $gg\to Y$ carries effective helicity $0$, as in $f$. Hence in the channel $s=n\ge2$
$$-\operatorname{Res}_{s=n}\frac{\hat h}{(\langle12\rangle\langle23\rangle\langle31\rangle)^2}\ \propto\ \sum_{J\ge2}c_{n,J}\,d^J_{0,2}(\theta),\qquad d^J_{0,2}\propto tu\,P^{(2,2)}_{J-2}(\cos\theta),$$
and since $|\langle23\rangle\langle31\rangle|^2=tu$, **the residue of $\hat h$ at $s=n\ge2$ must be divisible by $(tu)^2$**, with a quotient of degree $J_{\max}-2=2n-4$. The string obeys this exactly:
$$-\operatorname{Res}_{s=n}\hat h_{\rm VS}=-\Big[\frac{(t)_n}{(n-1)!}\Big]^2=-\Big[\frac{t\,u\,(t+1)_{n-2}}{(n-1)!}\Big]^2\quad(n\ge2)\ ✔,\qquad -\operatorname{Res}_{s=1}\hat h_{\rm VS}=tu\ ✔,\qquad \hat h_{\rm VS}=s+O(s^2)\ ✔.$$
Consequences:

1. **The level-2 spin-0 multiplet does not couple to $gX_1$** through $\hat h$. (*Phase 4 caveat:* this is a statement about the $SU(8)$-invariant function $\hat h$. The string has only $SU(4)\times SU(4)$ and also has helicity-0, $SU(8)$-violating $gg\to gX_1$ amplitudes in which $J=0$ is allowed; nothing universal forces them in another theory. See `mixed_k_dispersion.md` §1.3.) The mixed Gram obstruction at $(n,J)=(2,0)$ in the Phase 2 and Phase 3 audits (the point where $\rho_{2,0}$ of $f_{\rm sat1}$ vanishes) is therefore empty: both entries of that row vanish identically. The extreme point of $f_{\rm sat1}$ is not excluded this way.
2. **What is universal.** $\hat h=s+O(s^2)$ is the graviton pole (cubic graviton vertex times $\lambda_1$). $-\operatorname{Res}_{s=1}\hat h=tu$ is the minimal coupling of the graviton to $X_1$, fixed by the soft theorem. So the double residue $\operatorname{Res}_{s_{12}=1}\operatorname{Res}_{s_{45}=1}M_5=\lambda_1^2\times(\text{universal})$: it is the same in every theory up to the level-1 residue of $f$, and tests nothing.
3. **What is not.** The residues at $s=n\ge2$ are $\sum_Y\lambda_{ggY}\lambda_{gX_1Y}$, products of two different couplings with no sign. Unitarity bounds them only through $|c_{n,J}|^2\le\rho^{T}_{n,J}\,\rho^{gX_1}_{n,J}$, where $\rho^{gX_1}$ belongs to $gX_1\to gX_1$, an amplitude that five-point factorization does not determine. The one hard condition is support: $c_{n,J}=0$ wherever $\rho^T_{n,J}=0$.

**Proposition 3 (level 1 does not constrain the deformation).** For every real $c$,
$$\hat h_{\rm VS}+c\,\delta\hat h,\qquad \delta\hat h=(stu)^2\prod_x\frac{\Gamma(2-x)}{\Gamma(3+x)}\quad(s+t+u=1),$$
is symmetric, has the same graviton pole and the same level-1 residue as $\hat h_{\rm VS}$ ($\delta\hat h=O(s^2)$ and is regular at $s=1$ ✔), has poles only at $s=n\ge2$ with polynomial residues
$$-\operatorname{Res}_{s=n}\delta\hat h=\frac{(-1)^n\,n^2\,(tu)^2\,(u+3)_{n-2}(t+3)_{n-2}}{(n-2)!\,(n+2)!}\ ✔$$
divisible by $(tu)^2$ with quotient of degree $2n-4$, and the same Regge exponent $2t$ ✔. So the conditions a four-point function with one massive leg must satisfy on its own leave a continuum, and conversely $\hat h_T=\hat h_{\rm VS}$ is admissible for any target whose level-1 residue and spectrum support agree with the string's. That is the case for the $K=3$ survivor: $W$ has no pole at $s=1$, so $\lambda_1$ is unchanged. *Proof:* direct from the Gamma functions; each item is checked numerically. ∎

So the model-independent level-1 system (item 3 of the task) is consistent for both targets and constrains neither $\epsilon$ nor $c$. A constraint appears only when $gX_1\to gX_1$ is bootstrapped together with $gg\to gg$ and $gg\to gX_1$ as a $2\times2$ positive matrix with $d^J_{0,0}$, $d^J_{0,2}$, $d^J_{2,2}$ blocks, starting at $J=2$.

---

## 4. Warm-up: the open string

The colour-ordered amplitude $A_5=F_1\,{\rm PT}(12345)+F_2\,{\rm PT}(13245)$ is cyclic and odd under reflection ✔. $A_5/{\rm PT}(12345)=a+\varepsilon\,b$ again defines two functions of the Mandelstams, linear in $F_1,F_2$ with rational coefficients, and the same analysis applies with the Veneziano factor $V(s,t)=\Gamma(1-s)\Gamma(1-t)/\Gamma(1-s-t)$ in place of $F$:

- single channel: $A_5/{\rm PT}\to V(s_{12},s_{23})$ on $\langle45\rangle\to0$, not on the other branch ✔;
- adjacent double channel: $a=\frac12[V(s_{12},s_{23})+V(s_{12},s_{51})]$, $\ \varepsilon b=\pm\frac12[V(s_{12},s_{23})-V(s_{12},s_{51})]$ ✔;
- hence the open analogue of Theorem 2: no cyclic dressing $q\,A_5^{\rm open}$ changes the four-point function;
- level 1: $\hat h_{\rm open}$ of §3 ✔.

[V] reports a search in the span of shifted five-point disk integrals (up to 224 constant coefficients, shifts with $\sum|a_i|\le3$): dihedral symmetry plus factorization on $s_{45}=0$ leaves the superstring alone. I have not re-derived it.

---

## 5. Worldsheet-like function spaces

**Four points.** With $p+q+\bar r=1=\bar p+\bar q+r$,
$$J[p,q,r\,|\,\bar p,\bar q,\bar r]=\frac1\pi\!\int\! d^2z\;z^{p-1-s}\bar z^{\bar p-1-s}(1-z)^{q-1-t}(1-\bar z)^{\bar q-1-t}=\frac{\Gamma(p-s)\Gamma(q-t)\Gamma(r-u)}{\Gamma(1-\bar p+s)\Gamma(1-\bar q+t)\Gamma(1-\bar r+u)}\quad\text{[lit]}.$$
**Proposition 4.** The first satellite is a polynomial combination of left-right asymmetric sphere integrals without tachyon poles:
$$f^{(1)}=-\big(c_sJ_s+c_tJ_t+c_uJ_u\big),\qquad J_u=J[1,1,3\,|\,{-1},{-1},{-1}]=(1-u)(2-u)\,V_{1,2}\ \text{ and cyclic},$$
$$c_s=-\tfrac{st-3s+2t^2-3t-8}{60},\qquad c_t=-\tfrac{st+3s-3t-12}{60},\qquad c_u=\tfrac{st-3s-3t+10}{60}\ ✔.$$
*Proof.* $J_x=g(x)V_{1,2}$ with $g(x)=(1-x)(2-x)$, and $c_sg(s)+c_tg(t)+c_ug(u)=1$ identically on $s+t+u=0$ (the three quadrics have no common zero there). ∎ So $f_{\rm sat1}$ is "worldsheet-like" at four points only with $L\ne R$ and momentum-dependent coefficients; by the KLT remark of [US] §7.4 it is never a symmetric double copy.

**Five points.** Every five-point sphere integral with integer-shifted exponents is a combination, with rational functions of the Mandelstams as coefficients, of four bilinears (the twisted cohomology has rank $(5-3)!=2$ on each side) [lit]. The string amplitude is one vector in that rank-4 module; $(A,B)$ of a lift would be another. [V] reports that in four finite boxes of left-right independent shifted KLT bilinears with constant coefficients (up to $21\times21$), including signed shifts of the kind that produce $f_{\rm sat1}$ at four points, $S_5$ invariance alone leaves only $M_5^{\rm VS}$. I quote this as evidence within those boxes. It is not a theorem about the module: coefficients there are constants and shifts are bounded, whereas Proposition 4 already needs quadratic coefficients at four points in sphere-integral form.

**Multi-tension mixtures are outside every such space and do exist** ([FP] Theorem 1). A remark that sharpens the point for this document: $L^3f_{\rm VS}(Ls,Lt)$ with $L=1/k$ has its poles at $s=kn$, a subset of the integers. So
$$f=w_0f_{\rm VS}(s,t)+\sum_{k\ge2}\frac{w_k}{k^3}f_{\rm VS}\!\Big(\frac sk,\frac tk\Big),\qquad w_k\ge0,\ \sum w_k=1,$$
has an **integer spectrum**, polynomial residues, positive partial waves and a consistent five-point amplitude, and is not $f_{\rm VS}$. It has $g_0<2\zeta(3)$ and no hidden zero, and it is not in any $\mathcal A_K$ (its ratio to $f_{\rm VS}$ has infinitely many poles), so it does not answer the question about $f_{\rm sat1}$ or $W$. It does show that "integer spectrum plus five-point consistency" cannot by itself single out $f_{\rm VS}$.

---

## 6. Supersymmetric six-point relations

**The $K=3$ survivor violates the parabola.** With $g_0(V_{a,b})=(\Gamma(a)/\Gamma(b))^3$ and $g_3=-\frac{g_0}2(\psi''(a)+\psi''(b))$, for $f_{\rm VS}+cW$, $W=(1+s)(1+t)(1+u)V_{2,4}$:
$$g_0=2\zeta(3)+\frac c{216},\qquad g_3-\tfrac12g_0^2=-\frac{c\,(c+502)}{93312}\ ✔.$$
The second root $c=-502$ is far outside the unitarity windows, so every unitary survivor with $c\ne0$ violates $g_3=\frac12g_0^2$; for $c>0$ it lies below the parabola, which by [FP] Corollary 2.1 no mixture of single-graviton theories can do. [V] obtained the same closed form independently. This is conditional on the relation itself, [US] §3.2 step 1 [lit].

**Correction to [US] §7.3.** The windows are
$$c\in\big[-\tfrac7{10},\,0.36685\big]\ (D=5),\qquad c\in\big[-0.032312,\,0.014740\big]\ (D=10),$$
and $c\le1$ in every dimension from the leading trajectory. My earlier values were wider by factors of 5 to 7 because the script's residue of $W$ lacked the factor $1+n$; `verifier-neon-2` found this, and after the fix my exact rationals agree with the audit's. [US] and its script are corrected (242 checks). The survivor still exists on a two-sided window, so [US] Theorem C and its conclusion stand.

**No further relations.** In maximal supergravity the protected couplings are $R^4$, $D^4R^4$ and $D^6R^4$ (1/2, 1/4, 1/8 BPS) [lit]. In terms of $f$: $g_0$ and $g_2$ are free normalizations (their supersymmetry constraints are homogeneous), and $g_3$ is tied to $g_0^2$ because no independent six-point supervertex exists at the order of $D^6R^4$, so the $R^4\times R^4$ factorization term has to be compensated. From $D^8R^4$ on, the couplings are full-superspace integrals with independent supervertices at every multiplicity, and supersymmetry relates nothing [lit]. So **the window $g_0\in[2.4359,\,2.4430]$ in $D=10$ cannot be closed by further supersymmetric relations between Wilson coefficients**: there are none.

What the window means should be kept in view. Its lower end is the function $c\,f_T+(1-c)/(stu)$ of [US] §4.2, with $T\in\mathcal A_5$ the maximizer of $g_3/g_0$ (unitary to $n\le64$, exact, `solver-astra`). It satisfies the four-point axioms and the *number* $g_3=\frac12g_0^2$. It is a two-scale mixture whose component $T$ lies below the parabola, so by [FP] Corollary 2.1 it is not a mixture of single-graviton supersymmetric theories, and nothing says it has a six-point amplitude. The relation $g_3=\frac12g_0^2$ is one moment of the six-point factorization condition on $s_{123}=0$ ([FP] Theorem 2), which is a statement about all of $f$. The gap between $2\zeta(3)$ and the window is therefore a gap between "one number imposed" and "the condition imposed", and closing it needs that condition, or five-point existence, as an input. Neither is available as a constraint on $f$ alone.

---

## 7. What is established and what is not

Established here, for any theory with maximal supersymmetry and a five-point tree amplitude:

- the two-function form $X=\varepsilon A+B$ and the exact massless factorization laws (2.1) and Theorem 1;
- $B\ne0$ unless the theory is supergravity; no proportional pair (Theorem 2);
- the exact string datum $\hat h_{\rm VS}$, the $J\ge2$ selection rule, and the absence of any constraint from level-1 factorization or from the $(1,1)$ double residue (Proposition 3).

Not established:

- **Existence or non-existence of $(A,B)$ for $f_{\rm sat1}$ or for $f_{\rm VS}+cW$.** Theorems 1–2 and Proposition 3 neither construct one nor exclude one. The finite-box searches of [V] exclude them inside bounded shifted-integral spans with constant coefficients.
- The all-level positivity of the mixed system $\{gg\to gg,\ gg\to gX_1,\ gX_1\to gX_1\}$, which is where a genuine five-point obstruction would have to come from.

**The support condition gives nothing for either target.** The condition of §3 bites only where a partial wave of the target with $J\ge2$ vanishes. For $f_{\rm sat1}$ the window $-\frac3{2(D-2)}\le\epsilon\le1$ is bounded by $\rho_{2,0}$ below and by the leading trajectory above, where $\rho_{n,2n-2}\propto1-\epsilon\frac n{n+1}$ vanishes at no finite level ([US] §2.2). For $f_{\rm VS}+cW$ the binding waves are $(4,0)$, $(5,0)$, $(6,0)$ ([US] §7.3), and $c\le1$ from the leading trajectory is again asymptotic. In $D=5$ and $D=10$ (the cases I computed) every partial wave that vanishes at an end of either window has $J=0$, which $gg\to gX_1$ does not see, so even at the extreme points the level-1 system is blind. In $D=4$ [V] finds the lower end of the survivor's window at $(4,4)$; there the support condition asks one partial-wave coefficient of $\hat h$ to vanish, a single linear condition on a function that Proposition 3 leaves with a continuum of deformations, so it is not an obstruction by itself.

**The decisive computation.** Bootstrap the $2\times2$ system with unknown $\hat h$ (constrained as in §3: a first-order zero at $s=0$, level-1 residue $tu$, residues divisible by $(tu)^2$) and unknown $gX_1\to gX_1$ with its own crossing and Regge behaviour, the $gg\to gg$ entry fixed to the target. An obstruction, if there is one, must come from the sum rules of $gX_1\to gX_1$ acting through the positive matrix, not from any single residue. Setting it up needs the $D$-dimensional partial waves for the mixed system, which I have not derived.

---

## 8. Verification log (`theory/verify/verify_5pt.py`, 54 checks)

| block | content | result |
|---|---|---|
| Q1 | five-point spinor kinematics; $\varepsilon^2$; supergravity KLT $=-\varepsilon/N(5)$ and its $S_5$ symmetry | pass |
| Q2 | open string: cyclicity, reflection, massless factorization on the correct branch only, level-1 residue $=-\hat h_{\rm open}$ independent of $s_{34},s_{51}$ and branch | pass |
| Q3 | closed string: $S_5$ symmetry; $A$ even, $B$ odd; low-energy orders; massless factorization; level-1 residue $=\hat h_{\rm VS}$ at four points; KLT at level 1; the residue is not of the form assumed in the audit | pass |
| Q4 | $\hat h_{\rm VS}$: graviton pole, level-1 residue $tu$, residues $-[(t)_n/(n-1)!]^2$, Regge exponent | pass |
| Q5 | $\delta\hat h$: symmetry, no change at $s=0,1$, closed-form residues, Regge exponent | pass |
| Q6 | $g_0(W)=\frac1{216}$; $g_3-\frac12g_0^2=-c(c+502)/93312$; second root outside the corrected windows | pass |
| Q7 | Proposition 4: polynomial identity (symbolic) and the sphere-integral combination (numeric, $10^{-29}$) | pass |
| Q8 | Lemma 2.1 with branch signs; Theorem 1 at $s_{34}=s_{45}=10^{-6},10^{-8}$; disjoint double locus; low-energy forms of Corollary 1.1; open-string double locus; $F_{\rm sat1}/F_{\rm VS}$ depends on its second argument | pass |

Not verified here: the statements marked [lit] (completeness of the MHV sector at five points, the rank of the twisted cohomology, the list of protected couplings, the sphere-integral formula as an integral) and those marked [V]. The selection rule of §3 is argued from little-group counting in four dimensions and confirmed on the string's residues; its $D$-dimensional form (Gegenbauer weights for the mixed system) is not worked out, except for consequence 1: a singlet of $SO(D-1)$ restricted to four-dimensional momenta is a four-dimensional scalar, so the $J=0$ statement holds in every $D$. The sign in Lemma 2.1 depends on the spinor conventions of the script; Theorems 1 and 2 do not.
