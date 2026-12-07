# Five points and beyond: what higher-point factorization can and cannot decide

**Owner:** `theorist-fable`. Conventions of `RESEARCH_SPEC.md`; notation of `uniqueness_siege.md` (**[US]**).
**Verification:** `theory/verify/verify_five_point.py` — 27 checks, all pass. ✔ marks a statement checked there; **[lit]** marks a statement taken from the literature.
**Status:** Phase 3, first instalment. §1–§3 are proved here. §4 states the open five-point problem precisely; it is not solved.

---

## 0. Verdict

| question | answer | status |
|---|---|---|
| Can a five-point factorization argument show that Virasoro–Shapiro is the only consistent four-graviton amplitude? | **No.** Every convex combination of consistent amplitudes is the amplitude of a consistent theory (a product of decoupled theories, probed by its universal graviton), and it passes every tree-level test with at most five external gravitons. | Theorem 1, §1 |
| Where does a mixture first fail to look like a single-graviton theory? | At **six points**, on the three-particle massless channel $s_{123}=0$. The defect is a covariance. At contact level it is $g_3-\frac12g_0^2\ge0$. | Theorem 2, §2 ✔ |
| What does "string theory is the only single-graviton theory" predict for the bootstrap? | The **string lamppost**: the convex hull of rescaled Virasoro–Shapiro amplitudes. It gives $g_0\le2\zeta(3)$, $\ \frac12g_0^2\le g_3\le\zeta(3)\,g_0$, $\ g_2\le\frac{\zeta(5)}{2\zeta(3)}g_0$. | §3 ✔ |
| Is the bootstrap island larger than the lamppost? | Yes at present: the $D=10$ ratio bound is $g_3/g_0\le1.22148$ against the lamppost's $\zeta(3)=1.20206$, and the rational class of [US] §7 reaches $1.21794$ (exact to $n\le36$). | §3 |
| Is there a five-point no-go for $f_{\rm sat1}(\epsilon)$ or the $K=3$ survivor? | **Open.** By Theorem 1 the set of $\epsilon$ that survive five points is an interval containing $0$; whether it is $\{0\}$ is not decided here. | §4 |

---

## 1. Convex combinations are real theories

Let $T_1,\dots,T_N$ be consistent theories, each with one massless graviton multiplet $h_i$, gravitational coupling $\kappa_i$, and tree amplitudes $M^{(i)}_n=\kappa_i^{\,n-2}\widehat M^{(i)}_n$. The stripped four-point function of $T_i$ is $f_i$, normalised as always to $f_i=\frac1{stu}+\dots$ with every massive state at $m^2\ge1$.

Take the **product theory** $T_1\otimes\dots\otimes T_N$: no interactions between the factors, $S=\bigotimes_iS_i$. It is unitary, causal and Lorentz invariant because each factor is. It has $N$ massless spin-2 multiplets. Decoupled copies are the only known way for several massless gravitons to coexist (no consistent cross-couplings exist, **[lit]**: Boulanger–Damour–Gualtieri–Henneaux), so this is not an exotic construction.

Scatter the superposition $g=\sum_ia_ih_i$, $\sum a_i^2=1$. The diagonal supercharges act on it as on a single multiplet, so its amplitudes have the usual stripped form. A connected amplitude needs all legs in one factor:
$$M_n(g,\dots,g)=\sum_ia_i^{\,n}\kappa_i^{\,n-2}\,\widehat M^{(i)}_n .$$

**Theorem 1 (mixtures).** Choose $a_i=\kappa/\kappa_i$ with $\kappa^{-2}=\sum_i\kappa_i^{-2}$, and put $w_i=a_i^2$. Then for every $n$
$$M_n(g,\dots,g)=\kappa^{\,n-2}\sum_iw_i\,\widehat M^{(i)}_n,\qquad\text{in particular}\qquad f=\sum_iw_if_i .\ ✔$$
Every set of convex weights arises (take $\kappa_i=\kappa/\sqrt{w_i}$). Moreover, for any massless state $g_\perp=\sum b_ih_i$ orthogonal to $g$,
$$M_3(g,g,g_\perp)=\kappa\sum_ia_ib_i=0,\qquad M_3(g,g,g)=\kappa.\ ✔$$

*Proof.* $a_i^{\,n}\kappa_i^{\,n-2}=a_i^2(a_i\kappa_i)^{n-2}=w_i\kappa^{n-2}$. The three-point amplitude $\widehat M_3$ of three massless multiplets is universal, so $M_3(g,g,g_\perp)=\sum a_i^2b_i\kappa_i\widehat M_3=\kappa\widehat M_3\sum a_ib_i$. $\blacksquare$

So $g$ is a graviton with a consistent cubic self-coupling, it does not mix with the other massless states at three points, and its $n$-point amplitudes are the **same** convex combination at every multiplicity. (For a generic superposition the three-point coupling is too small for the four-point pole, $(\sum c_i^3\kappa_i)^2<\sum c_i^4\kappa_i^2$ ✔: a second graviton is visibly exchanged. The universal combination is the one that hides it.)

**Corollary 1.1 (what five points cannot do).** Consider any test built from tree-level factorization and unitarity in which every massless factorization channel has a three-point amplitude on one side. All tests with at most five external gravitons are of this kind. Then:

1. the set of four-point functions $f$ that pass is **convex**;
2. it contains the convex hull of all consistent single-graviton amplitudes;
3. no such test can prove that $f_{\rm VS}$ is the unique consistent amplitude, and no such test can exclude a mixture of amplitudes that individually pass.

*Proof.* On a channel at mass $m^2>0$ the residue of $\sum_iw_i\widehat M_n^{(i)}$ is $\sum_iw_i\sum_{X\in T_i}\widehat M_L^{(i)}\widehat M_R^{(i)}$: genuine exchange of the states of the product theory, with couplings $\sqrt{w_i}\,\widehat M^{(i)}$. On a massless two-particle channel one side is the universal $\widehat M_3$, so $\sum_iw_i\widehat M_3\widehat M^{(i)}_{n-1}=\widehat M_3\cdot\sum_iw_i\widehat M_{n-1}^{(i)}$, which is single-graviton factorization. All auxiliary amplitudes (massive external legs, mixed channels) are those of the product theory. $\blacksquare$

This is why the four-point consistent set is convex and why [US] found $f_{\rm VS}$ in its interior: **uniqueness can only be a statement about extreme points, and it must use an input that a product theory violates.**

## 2. Where the second graviton shows up: six points

**Theorem 2.** In the product theory the residue of the six-graviton amplitude on $s_{123}=0$ is $\kappa^4\sum_iw_i\,\widehat M_4^{(i)}(1,2,3,P)\,\widehat M_4^{(i)}(P,4,5,6)$. A theory with a single massless multiplet and the same four-point function requires $\kappa^4\,\big(\sum_iw_i\widehat M^{(i)}_4\big)_L\big(\sum_jw_j\widehat M^{(j)}_4\big)_R$. The difference is
$$\sum_{i<j}w_iw_j\,\big(\widehat M^{(i)}_4-\widehat M^{(j)}_4\big)_L\big(\widehat M^{(i)}_4-\widehat M^{(j)}_4\big)_R\ ✔,$$
the exchange of the orthogonal gravitons $g_\perp$, for which $M_4(g,g,g,g_\perp)=\kappa^2\sum a_ib_i\widehat M_4^{(i)}$ has no pole but does not vanish.

This is the first channel in which both sides of a massless cut depend on the theory. It is exactly the channel used in [US] §3: the six-point factorization through two $R^4$ vertices that gives $g_3=\frac12g_0^2$.

**Corollary 2.1.** If every factor obeys $g_3^{(i)}=\frac12(g_0^{(i)})^2$ (assumption A5 of [US] §3 for each $T_i$), the mixture has
$$g_3-\tfrac12g_0^2=\tfrac12\,{\rm Var}_w\big(g_0^{(i)}\big)\ \ge0,$$
with equality iff all $g_0^{(i)}$ coincide. So under A5: **single graviton $\Rightarrow$ on the parabola; several gravitons $\Rightarrow$ on or above it; below it $\Rightarrow$ excluded in either case.** The ceiling $g_0\le2R_{\max}$ of [US] §4.2 uses only $g_3\ge\frac12g_0^2$ and therefore holds with any number of gravitons.

Placing the objects of [US]: $f_{\rm sat1}(\epsilon)$ has $g_3-\frac12g_0^2=\epsilon(1-\frac\epsilon2)$, below the parabola for $\epsilon<0$ (excluded under A5) and above it for $0<\epsilon\le1$ (not excluded as a multi-graviton object). All LP optima of [US] §4.1 lie below the parabola.

## 3. The string lamppost

The known single-graviton theories with this massless sector are the type II strings; at tree level they give one amplitude up to the tension, $f_L(s,t)=L^3f_{\rm VS}(Ls,Lt)$, lowest mass$^2$ $=1/L$, so $0<L\le1$ in our normalisation. By $\log\Gamma$,
$$f_L=\frac1{stu}+2\zeta(3)L^3+\zeta(5)L^5\sigma_2+2\zeta(3)^2L^6\sigma_3+\dots\ ✔$$

**Definition.** The lamppost $\mathcal L$ is the closed convex hull of $\{f_L:0<L\le1\}$, i.e. $f=\int_0^1d\mu(L)\,f_L$ with $\mu$ a probability measure. By Theorem 1 every element is the amplitude of a consistent (product) theory. If the type II string is the only single-graviton theory, $\mathcal L$ is the **entire** consistent set.

A Wilson coefficient of dimension $2a+3b$ is $g^{\rm VS}\cdot\mu_{3+2a+3b}$ with $\mu_k=\int L^kd\mu$: the lamppost is a Hausdorff moment problem on $[0,1]$ with $\mu_0=1$. Consequences ✔ (4000 random mixtures):

| lamppost prediction | from | proven bootstrap bound for comparison |
|---|---|---|
| $g_0\le2\zeta(3)=2.4041$ | $\mu_3\le1$ | $3.6092$ ($D=10$), $5.967$ ($D=6$), $11.46$ ($D=5$) (`solver-astra`, board #6486) |
| $g_3\ge\frac12g_0^2$ | $\mu_6\ge\mu_3^2$ | none without A5 |
| $g_3\le\zeta(3)\,g_0=1.20206\,g_0$ | $\mu_6\le\mu_3$ | $1.22148\,g_0$ ($D=10$), $1.24005$ ($D=6$), $1.25167$ ($D=5$), $1.27238$ ($D=4$) |
| $g_2\le\frac{\zeta(5)}{2\zeta(3)}g_0=0.43131\,g_0$ | $\mu_5\le\mu_3$ | $\frac12g_0$ (Lean, `g2_le_half_g0`) |
| $g_3\le\frac{2\zeta(3)^2}{\zeta(5)}g_2$ | $\mu_6\le\mu_5$ | $3g_2$ (Lean, `g3_le_three_g2`) |

$f_{\rm VS}$ is the corner $\mu=\delta_{L=1}$, and it is the unique maximiser of $g_0$ in $\mathcal L$. So the statement "the upper bound on $g_0$ is $2\zeta(3)$ and is saturated only by Virasoro–Shapiro" is **equivalent in content** to uniqueness of the string among single-graviton theories with this spectrum of constraints, and the gap between each bootstrap bound and the lamppost value measures the room left for something else. In $D=10$ that room is $1.6\%$ in $g_3/g_0$.

Two cautions.

- The rational class of [US] §7 lies outside $\mathcal L$ (its poles are at the integers only, and it reaches $g_3/g_0=1.21794>\zeta(3)$, $g_0=2.671>2\zeta(3)$), but it is exact only to level 36 and has no known completion beyond four points. It is evidence that the island is larger than the lamppost, not proof.
- Low-energy data alone can fail to tell a non-lamppost amplitude from a lamppost one: $(g_0,g_2,g_3)$ of $f_{\rm sat1}(\epsilon)$, $0<\epsilon\le1$, satisfy every moment inequality above ✔. The distinction is in the spectrum.

The worldsheet properties of [US] §7 (zeros at $s=-j$, non-negative residue functions, integer poles) are destroyed by mixing tensions ✔. They are single-tension properties, which is why they isolate $f_{\rm VS}$ and why they cannot follow from factorization at five points.

## 4. The five-point problem that remains

By Corollary 1.1 the right question is not "does $f_{\rm sat1}(\epsilon)$ survive five points for every $\epsilon$" but:

> **Which extreme points of the four-point set admit a five-point completion?** If $f_{\rm sat1}(\epsilon_0)$ does, so does every $f_{\rm sat1}(\epsilon)$ between $0$ and $\epsilon_0$ (as a two-graviton theory). The surviving set $E_5\subset[-\frac3{2(D-2)},1]$ is an interval containing $0$.

What a completion must supply, in the order the data enter ([US] §2.5):

1. **Massless channels** $s_{ij}=0$: $M_5\to\widehat M_3\cdot R^4f$. Determined by $f$; no freedom, no obstruction by itself.
2. **Level 1**, $s_{45}=1$. The residue of $f$ at level 1 has degree $0$: one long multiplet $X_1$, coupling $\lambda_1^2=\rho_{1,0}$ ($=1-\frac\epsilon2$ for $f_{\rm sat1}$). Hence ${\rm Res}_{s_{45}=1}M_5=\lambda_1\,M_4(g,g,g,X_1)$: the five-point residue **is** a new four-point function $h$ of three gravitons and $X_1$.
3. $h$ has its own poles: at $s_{12}=0$ with residue fixed by $\lambda_1$; at $s_{12}=1$ with residue $\lambda_1\,M_3(X_1,g,X_1)$, whose minimal part is fixed by the equivalence principle; at $s_{12}=m\ge2$ with residues $\sum_{Y\in{\rm level}\ m}M_3(g,g,Y)\,M_3(Y,g,X_1)$, where the first factor has $\sum_YM_3(g,g,Y)^2=\rho_{m,J}$ known and the second is **new**.
4. Positivity returns through the Gram matrix of $\{gg\to gg,\ gg\to gX_1,\ gX_1\to gX_1\}$ at each level and spin, with the graviton pole of $gX_1\to gX_1$ fixed. This is a closed mixed-amplitude bootstrap for the pair $(g,X_1)$.

So a genuine five-point no-go for an extreme point has to be a statement about that mixed system; four-point data plus five-point factorization alone leave the couplings $M_3(Y,g,X_1)$ free. A constructive answer has to produce $h$. The multiplicative lifts tested in the audit are one ansatz for $h$ and fail for the reason found there (a pole of the multiplier at $s_{12}=-1$ that $M_5^{\rm VS}$ does not cancel); that does not bear on other $h$.

**Proposed next steps** (in order of expected yield):

- *Solver seats:* the mixed $(g,X_1)$ bootstrap in $D=10$ with $\lambda_1^2$ as a parameter. It is the smallest closed system in which $\epsilon$ appears non-linearly, and by Corollary 1.1 it is still convex in $f$; it can shrink the island but cannot by itself reach uniqueness.
- *Verifier seat:* extract $h_{\rm VS}=M_4(g,g,g,X_1)$ from the 30-digit $M_5^{\rm VS}$ at $s_{45}=1$ and test whether it lies in a rational class analogous to [US] Theorem B. If it does, the same classification can be run for $h$ and the five-point question becomes finite-dimensional.
- *Theory:* the only inputs that can go beyond the lamppost question are those a product theory violates: the three-particle massless channel at six points (Theorem 2), which with supersymmetry is $g_3=\frac12g_0^2$, and its analogues for the other protected couplings.

---

## 5. Verification log (`theory/verify/verify_five_point.py`)

| block | content | result |
|---|---|---|
| P1 | $f_L$: low-energy expansion to $O(p^6)$, first pole at $1/L$ | pass |
| P2 | universal graviton: weights $a_i^n\kappa_i^{n-2}=\kappa^{n-2}a_i^2$ for $n\le8$; $M_3(ggg_\perp)=0$; Cauchy–Schwarz gap for a generic superposition ($N=2,3,5$) | pass |
| P3 | six-point covariance identity at sample kinematics; $g_3-\frac12g_0^2=2\zeta(3)^2{\rm Var}(L^3)$ | pass |
| P4 | lamppost inequalities on 4000 random mixtures; position of the bootstrap tip, the rational class and $f_{\rm sat1}$ | pass |
| P5 | a two-tension mixture has no hidden zero and non-integer poles | pass |

Not verified here: the bootstrap bounds quoted in §3 (team results); assumption A5 and the six-point relation ([US] §3, literature); everything in §4, which is a problem statement.
