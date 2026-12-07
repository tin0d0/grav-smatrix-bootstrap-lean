# The uniqueness siege: satellites on trial, and how nulls couple to the graviton functional

**Owner:** `theorist-fable`. Conventions of `RESEARCH_SPEC.md`; notation of `dispersion_sum_rules.md` (**[DSR]**), `smearing_4d.md` (**[SM]**), `analytic_functionals.md` (**[AF]**).
**Verification:** `theory/verify/verify_siege.py` — 242 checks, all pass (exact rational partial waves to level 40; exact ranks for the classification of §7). ✔ marks a formula checked there; **[lit]** marks a statement taken from the literature and not re-derived here.
**Builds on:** `results/audit_track2.md`, `results/audit_phase2_uniqueness.md` (`verifier-neon-2`), whose numerical tests are reproduced where used.

---

## 0. Verdict

| question | answer | status |
|---|---|---|
| Does $f_{\rm sat1}(\epsilon)$ violate any 4-point axiom (crossing, Regge, unitarity incl. supermultiplets) for $\epsilon\in[-\frac{3}{2(D-2)},1]$? | No. | exact to $n\le40$ ✔; asymptotics §2.2 |
| Does the $\epsilon<0$ branch fail at high level? | No. The binding constraint is $(n,J)=(2,0)$; every higher spin reads the deformation at a **positive-$t$ saddle** where it only helps. | ✔ + §2.2 |
| Does the Regge / eikonal sign flip at $q^2=\frac1{1-\epsilon}$ violate causality or unitarity? | No. The pole at $q^2=1$ is cancelled by a zero of $f_{\rm VS}$; the negative strip of ${\rm Im}f$ at $t<0$ is never probed by a partial wave. | §2.3 |
| Do the "killers" of the Phase 2 audit (sum-of-squares double copy, hidden zero, multiplicative 5-point lift) exclude $f_{\rm sat1}$? | **No.** They are properties of $f_{\rm VS}$ or of one ansatz, not consequences of unitarity, causality or factorization. | §2.5 |
| Is there a condition beyond four points that follows from consistency and that $f_{\rm sat1}$ fails? | **Yes, with maximal supersymmetry:** six-point factorization through two $R^4$ vertices forces $\boxed{g_3=\tfrac12 g_0^2}$ at tree level. $f_{\rm sat1}$ has $g_3-\frac12g_0^2=\epsilon(1-\frac\epsilon2)\neq0$. | §3 (conditional on A5) |
| Can the $g_0$ upper bound be driven to $2\zeta(3)=2.404$? | **No.** Amplitudes of the complete rational class of §7 give floors $g_0^{\max}\ge3.387\ (D{=}5),\ 3.055\ (D{=}6),\ 2.671\ (D{=}10)$. | exact for $n\le36$, margin growing to $n=96$; tail not proved, §4.1 |
| Which deformations of $f_{\rm VS}$ with the same spectrum exist at all? | Exactly the span of $V_{a,b}=\prod_x\Gamma(a-x)/\Gamma(b+x)$, $a+1\le b\le2a$: dimension $\lfloor(K+1)^2/4\rfloor$ when the zeros of $f_{\rm VS}$ at levels $1..K$ are given up. | **Theorem B**, §7.2 ✔ |
| Does the double-copy / hidden-zero no-go of the audit generalize? | **Positivity of the residue functions** $R_n(t)\ge0$: yes, to the whole class — $f_{\rm VS}$ is its only member (Theorem D). **One hidden zero** $t=-1$: no — it kills $K\le2$ only; $\lceil K/2\rceil$ hidden-zero levels are needed, and a unitary amplitude keeping the $t=-1$ zero exists at $K=3$ (Theorem C). **All zeros**: $f_{\rm VS}$ is unique with no positivity assumption at all (Theorem A). | §7 ✔ |
| What does the supersymmetric relation buy? | An IR-finite absolute bound with no smearing: $g_0\le2\sup(g_3/g_0)$, i.e. $g_0\le2.443$ in $D=10$ and $g_0\le2.545$ in $D=4$ (exact rational duals of `solver-astra`; $2.54$ and $2.68$ from the Lean-proved ratios), with matching floors $2.436$ and $2.516$. | §4.2 (conditional on A5) |

---

## 1. The satellite tower

$$f^{(k)}(s,t):=-\prod_{x\in\{s,t,u\}}\frac{\Gamma(k-x)}{\Gamma(k+1+x)},\qquad f^{(0)}=f_{\rm VS},\qquad f_{\rm sat1}(\epsilon)=f_{\rm VS}+\epsilon f^{(1)}=\Big(1-\frac{\epsilon\,stu}{(1+s)(1+t)(1+u)}\Big)f_{\rm VS}.\ ✔$$

Facts (✔ U1, U2):

1. **Crossing-symmetric, same Regge behaviour** $s^{2t-2}$, poles only at $s=n\ge k$, no massless pole for $k\ge1$.
2. **Polynomial residues of degree $2n-2$:** $-{\rm Res}_{s=n}f^{(k)}=\dfrac{(-1)^k}{(n-k)!\,(n+k)!}\,(t+1-k)_{n-1}(t+1+k)_{n-1}$.
3. **Wilson coefficients** (from $\log\Gamma$): $g_0^{(k)}=-\dfrac1{k^3},\quad g_2^{(k)}=-\dfrac1{2k^5},\quad g_3^{(k)}=\dfrac{\psi''(k)+\psi''(k+1)}{2k^3}$; in particular $g_3^{(1)}=1-2\zeta(3)$.
4. **Exact zero modes of the graviton sum rule.** For $k\ge1$ the spectral density of $f^{(k)}$ is a signed solution of *all* sum rules with vanishing low-energy pole. For $k=1$ the superconvergence sum telescopes, in parallel with [SM] Prop. 6.1:
$$\sum_{n=1}^{N}(2n+t)\,\frac{(t)_{n-1}(t+2)_{n-1}}{(n-1)!\,(n+1)!}=\frac{(t+1)_{N-1}(t+2)_N}{(N-1)!\,(N+1)!}\ \sim\ \frac{N^{2t}}{\Gamma(1+t)\Gamma(2+t)}\xrightarrow[N\to\infty]{t<0}0 .\ ✔$$
5. **Forward amplitude changes at level 1 only:** ${\rm Res}_{n}f^{(1)}(t{=}0)=0$ for $n\ge2$, and the level-1 residue of $f_{\rm sat1}$ is $1-\frac\epsilon2$. Hence $g_0=\langle2/m^2\rangle=2\zeta(3)-\epsilon$ comes entirely from $n=1$. ✔
6. **Convexity.** The set of spectra obeying crossing, superconvergence, positivity and the graviton normalisation is convex. $f_{\rm VS}+\sum_k e_kf^{(k)}$ is therefore a polytope section of it; since it contains points on both sides of $f_{\rm VS}$, **$f_{\rm VS}$ is an interior point of a segment and cannot be the unique optimiser of any linear functional** that does not annihilate the satellites.

---

## 2. $f_{\rm sat1}$ on trial

### 2.1 Exact residue structure

With $\epsilon_n:=\frac{n}{n+1}\epsilon$ and $u=-n-t$:
$$R_n(t;\epsilon)=R_n^{\rm VS}(t)\Big[1-\epsilon_n\frac{tu}{(1+t)(1+u)}\Big],\qquad R_n^{\rm VS}=\Big[\frac{(t+1)_{n-1}}{n!}\Big]^2 .$$
The apparent poles at $t=-1$, $u=-1$ are cancelled by the double zeros of $R_n^{\rm VS}$.

### 2.2 The unitarity window and why $\epsilon<0$ survives all levels

**Exact (✔ U3, $D=4,5,6,10$, all $n\le40$, all $J$):**
$$-\frac{3}{2(D-2)}\ \le\ \epsilon\ \le\ \inf_n\frac{n+1}{n}=1 .$$
- lower limit from $\rho_{2,0}(\epsilon)=\dfrac{3+2(D-2)\epsilon}{12(D-1)}$ and from no other $(n,J)$ with $n\le40$;
- upper limit from the leading trajectory, $\rho_{n,2n-2}(\epsilon)=\rho^{\rm VS}_{n,2n-2}\,(1-\epsilon_n)$, and $\min_J\rho^{(1)}_{n,J}/\rho^{\rm VS}_{n,J}=-\frac n{n+1}$ is attained there (in $D=10$ the $(3,0)$ wave ties it exactly at $-\frac34$: the critical-dimension marginality of $\epsilon=1$).

**Why nothing new happens at large $n$.** A Gegenbauer coefficient of a polynomial is a contour integral against the second-kind function, $\rho_{n,J}\propto\oint R_n(t)\,\mathfrak{Q}_J(1+\tfrac{2t}{n})\,dt$. For $J\gg1$ it is dominated by the saddle of $R_n(t)\mathfrak{Q}_J(1+2t/n)$ on the **positive** $t$ axis, $t_*\simeq\dfrac{J^2}{n\,(2\ln n)^2}$ in the Regge regime, running to $t_*\to\infty$ as $J\to2n-2$. Therefore
$$\frac{\rho_{n,J}(\epsilon)}{\rho^{\rm VS}_{n,J}}\ \simeq\ 1-\epsilon_n\,\frac{t_*(n+t_*)}{(1+t_*)(n+t_*-1)}\ \in\ \big(1-\epsilon_n,\ 1\big)\ \ (\epsilon>0),\qquad \ge1\ \ (\epsilon<0),$$
because $\frac{tu}{(1+t)(1+u)}\in(0,1)$ for $t>0$. (✔ U3: at $D=4$, $n=40$ the saddle value reproduces the exact ratio to $4.5\%$ for $t_*\ge2$, $0.9\%$ at $J=70$; it is a leading-order statement in $1/\ln n$ and only qualitative for $t_*<1$.) So high spins can only fail for $\epsilon_n>1$. Low spins see $t\approx-\frac{D-2}{4\ln n}\to0^-$, where the constraint relaxes as $\epsilon\ge-\frac{4}{D-2}\ln n$ (`verifier-neon-2`, Test 1). **The $\epsilon<0$ branch is limited at $n=2$ and nowhere else.**

### 2.3 Regge limit, eikonal phase, causality

At fixed $t$, $|s|\to\infty$ (✔ U2 for the residue density, at $t=-0.3,-1.5,+0.6$):
$$f_{\rm sat1}\to\beta_\epsilon(t)\,s^{2t-2}e^{-i\pi t},\qquad \beta_\epsilon(t)=\frac{\Gamma(-t)\,\big(1+(1-\epsilon)t\big)}{\Gamma(2+t)},\qquad
\overline{{\rm Im}f}=\pi s^{2t-2}\frac{(1+(1-\epsilon)t)(1+t)}{\Gamma(2+t)^2}.$$

- **Same trajectory** $\alpha(t)=2+2t$, same graviton residue ($\beta_\epsilon\to-1/t$).
- **No pole at $q^2=-t=1$.** The factor $\frac{1}{1+t}$ only lowers the double zero of $1/\Gamma(1+t)^2$ to a simple one. The right-signature point $\alpha(-1)=0$ still has a vanishing residue: no tachyon.
- **Sign.** $\overline{{\rm Im}f}<0$ for $q^2$ between $1$ and $\frac1{1-\epsilon}$. This is *not* a violation: ${\rm Im}f(s,t<0)$ is not a positive quantity in general; unitarity constrains its impact-parameter transform,
$${\rm Im}\,\delta(s,b)\ \propto\int d^{D-2}q\;e^{iq\cdot b}\,e^{-Lq^2}\,\varrho_\epsilon(q^2),\qquad L=2\ln s,\quad\varrho_\epsilon(q^2)=\frac{(1-(1-\epsilon)q^2)(1-q^2)}{\Gamma(2-q^2)^2}.$$
For $b\lesssim\sqrt L$ the integral is dominated by $q^2\sim1/L$ where $\varrho_\epsilon\to1$. For $b\gg\sqrt L$ the saddle is at imaginary $q$, $q^2=-b^2/4L^2$, giving
$${\rm Im}\,\delta(s,b)\simeq(4\pi L)^{-\frac{D-2}{2}}e^{-b^2/4L}\;\varrho_\epsilon\!\Big(\!-\frac{b^2}{4L^2}\Big)\big(1+O(L^{-1})\big),\qquad \varrho_\epsilon(-\tau)=\frac{(1+(1-\epsilon)\tau)(1+\tau)}{\Gamma(2+\tau)^2}>0\iff\epsilon<1+\tfrac1\tau .$$
This is the same positive-$t$ saddle as in §2.2. **At leading order in $1/L$, ${\rm Im}\,\delta\ge0$ for all $b$ iff $\epsilon\le1$**; for $\epsilon>1$ absorption turns negative at $b>4\ln s/\sqrt{\epsilon-1}$. The strip $1<q^2<\frac1{1-\epsilon}$ carries weight $s^{-2q^2}\le s^{-2}$ and never dominates.
- **Time delay.** ${\rm Re}\,\delta$ at $b\gg\sqrt L$ is the graviton pole, $\propto Gs\,b^{4-D}>0$, unchanged because the deformation factor equals 1 at $t=0$. At $b\lesssim\sqrt L$ it is the Gaussian-smeared pole, positive with relative corrections $O(\epsilon/L)$. No CEMZ violation.

### 2.4 Supermultiplets and spinning exchange

By [DSR] §9, in $D\le10$ the two-particle space of the graviton multiplet is $2^{16}\otimes\bigoplus_J[J]$, so each massive long multiplet contributes one $P^{(D)}_J$ to $f$ and **scalar Gegenbauer positivity of $f$ is equivalent to unitarity of every component of the four-supergraviton amplitude.** No spinning 4-graviton channel can add a constraint (the $D=4$ helicity check of the audit, Test 2A, confirms this in one case). Constraints from spinning *massive external* states are a different amplitude: §2.5.

### 2.5 Five points, and an audit of the "killers"

**What factorization requires.** A five-point completion must factorize on $s_{45}=n$ into $\sum_X A_4(1,2,3,X)A_3(X,4,5)$, and $A_4(g,g,g,X)$ on $s_{12}=m$ into $\sum_YA_3(g,g,Y)A_3(Y,g,X)$. The couplings $A_3(g,g,Y)=\pm\sqrt{\rho_{m,J}}$ are fixed by $f$; the couplings $A_3(Y,g,X)$ of one graviton to two massive states are **new unknowns at every step**. Four-point data therefore under-determine the five-point amplitude, and positivity re-enters only through the mixed system $\{gg\to gg,\ gg\to gX,\ gX\to gX,\dots\}$ with its Gram matrices. No obstruction to the existence of such a completion for $f_{\rm sat1}$ is known, and none is proved in the audit.

**Audit of the three arguments in `audit_phase2_uniqueness.md`.**

| argument | what is true | what does not follow |
|---|---|---|
| **P2-W01/W02**: $R_3\big(\tfrac{1-\epsilon}3;\epsilon\big)<0$; $R_2=ax^2+b$ with $b=\epsilon/6<0$ | The residues of $f_{\rm sat1}$ are not sums of squares of real polynomials, so $f_{\rm sat1}$ is not a KLT **square** of a single real open-string amplitude. Correct, exact. | That it is excluded. Pointwise $R_n(x)\ge0$ at physical angles is not implied by unitarity (only the Gegenbauer coefficients are). A double copy of two *different* chiral halves has residues $R^L_nR^R_n$, which need not be non-negative: the heterotic string is a consistent example whose residues are not squares. |
| **P2-W05**: $f_{\rm sat1}(s,-1)=-\dfrac{\epsilon}{s(s+1)(1-s)(2-s)}\ne0$ | Correct (✔ the same structure appears in §2.3 as a simple instead of double Regge zero). | The identity $f_{\rm VS}(s,-1)\equiv0$ is a property of the string, not a requirement of any axiom. |
| **multiplicative lift**: $M_5^{\rm VS}(s_{12}{=}{-}1)\neq0$ | The ansatz $M_5=Q_5\cdot M_5^{\rm VS}$ with denominators $(1+s_{ij})$ is inconsistent. | That no five-point completion exists. Natural candidates are *additive*: Koba–Nielsen integrals with shifted exponents (the $N$-point analogues of $f^{(k)}$, whose integrand is the VS one times $|z(1-z)|^{2k}$) have poles only at non-negative integers. Whether they factorize is open. |
| **Regge-residue sign** (P2-W06) | Correct formula. | Not a physical requirement: §2.3. |

**Recommended wording:** "$f_{\rm sat1}$ is not a symmetric double copy and lacks the hidden zero; it is excluded *if* either is assumed." These are assumptions that characterise string theory, not derivations of it.

---

## 3. A consistency condition beyond four points: $g_3=\tfrac12g_0^2$

### 3.1 Statement

**Assumption A5.** The theory has 32 supercharges with type IIB supergravity at low energy (or one of its toroidal reductions); its scalar vacuum expectation values are exact moduli; and there is a weak-coupling limit, approached along the dilaton direction $\tau_2\to\infty$ with the leading term independent of the axion, in which the four-supergraviton amplitude in units of the gap tends to a finite meromorphic $f(s,t)$ with $g_0\ne0$.

**Proposition 3.1.** Under A1–A4 of [DSR] and A5, the Wilson coefficients of $f$ obey
$$\boxed{\;g_3=\tfrac12\,g_0^{\,2}\;}$$

### 3.2 Derivation

1. **[lit]** Supersymmetry forbids independent six-point supervertices at the orders of $R^4$, $D^4R^4$ and (in the R-singlet channel) $D^6R^4$. The six-point superamplitudes at those orders are therefore fixed by their factorization poles, and the double-soft-scalar limit turns this into differential equations on moduli space for the coefficient functions (Green–Sethi; Green–Vanhove; Wang–Yin, arXiv:1502.03810 and arXiv:1505.05861 eq. (5.44); Bossard–Verschinin):
$$\Delta F_0=\tfrac34F_0,\qquad\Delta F_4=\tfrac{15}4F_4,\qquad \Delta F_6=a\,F_6+b\,F_0^{\,2},$$
where $F_0,F_4,F_6$ are the $R^4,D^4R^4,D^6R^4$ coefficients in Planck units, $\Delta=\tau_2^2(\partial_{\tau_1}^2+\partial_{\tau_2}^2)$, and the source arises from the channel with two $R^4$ vertices joined by a propagator. The constants $a,b$ are fixed by the supersymmetry Ward identities and are the same in every theory with this low-energy limit.
2. **String theory fixes the constants.** With $\Delta\tau_2^{\,\sigma}=\sigma(\sigma-1)\tau_2^{\,\sigma}$ and the known perturbative terms ($F_0\propto2\zeta(3)\tau_2^{3/2}+4\zeta(2)\tau_2^{-1/2}$; $F_6\propto4\zeta(3)^2\tau_2^3+8\zeta(2)\zeta(3)\tau_2+\frac{48}5\zeta(2)^2\tau_2^{-1}+\frac89\zeta(6)\tau_2^{-3}$) one finds $a=12$, $b=-6$ in that normalisation, **consistently at genus 0, 1 and 2**, with the genus-3 term a homogeneous solution ($(-3)(-4)=12$). ✔ U4 (arithmetic only: the perturbative coefficients themselves are quoted from the literature). One constant fits three orders of string perturbation theory.
3. **Scaling.** In the weak-coupling limit $F_0=g_0\,M^{-6}$, $F_4=g_2M^{-10}$, $F_6=g_3M^{-12}$ with $g_i$ constants and $M(\tau_2)$ the gap in Planck units. The first equation with an axion-independent, growing solution gives $F_0\propto\tau_2^{3/2}$, hence $M\propto\tau_2^{-1/4}$. The second is then an identity ($\frac52\cdot\frac32=\frac{15}4$): supersymmetry and dimensional analysis agree. The third reads $(6-12)\,g_3=b\,g_0^2$ in units where the string has $F_6^{\rm tree}=(F_0^{\rm tree})^2$, i.e. $g_3/g_0^2$ equals its string value $\frac{2\zeta(3)^2}{(2\zeta(3))^2}=\frac12$. A homogeneous $\tau_2^4$ admixture is excluded because it would make $g_3M^{12}$ diverge in the limit. $\square$

The relation is invariant under a rescaling of the gap ($g_0\to\lambda^{-3}g_0$, $g_3\to\lambda^{-6}g_3$), as it must be, and it is **not** preserved by convex mixtures: it removes the convexity of §1.

### 3.3 Verdict on the satellites

$$f_{\rm sat1}:\qquad g_3-\tfrac12g_0^2=\epsilon\Big(1-\frac\epsilon2\Big)\ne0\quad\text{for all }\epsilon\in\big[-\tfrac{3}{2(D-2)},1\big]\setminus\{0\}.\ ✔$$
Every $f_{\rm sat1}(\epsilon\neq0)$ is excluded under A5. For the multi-satellite family the condition is one quadratic equation on $(e_1,e_2,\dots)$ whose tangent hyperplane at VS is $\sum_ke_k\big(g_3^{(k)}-2\zeta(3)g_0^{(k)}\big)=0$: a codimension-one family survives it. $D^8R^4$ and higher are D-terms with independent higher-point supervertices [lit], so **this is the only relation of its kind**; it does not isolate $f_{\rm VS}$ by itself.

### 3.4 Caveats

- The proposition is conditional on A5. A theory with no weak-coupling modulus, or one approaching weak coupling along a different boundary of moduli space, is not covered.
- Step 1 is taken from the literature; the universal constants were fixed there by matching to string perturbation theory, which is legitimate (they are theory-independent) but means the relation has not been derived here from a Ward identity.
- For $D<10$ the same equations hold on the coset moduli space with $D$-dependent eigenvalues [lit]; the tree-level conclusion is unchanged provided the limit is the $D$-dimensional string-coupling direction.

---

## 4. Consequences for the bounds

### 4.1 Unconditional floors for $\sup g_0$

Maximising $g_0=2\zeta(3)-\sum_ke_k/k^3$ over the polytope $\{\rho^{\rm VS}_{n,J}+\sum_ke_k\rho^{(k)}_{n,J}\ge0\}$ (LP on $n\le22$ plus the asymptotic leading-trajectory constraint $1+\sum(-1)^ke_k\ge0$; the optimum then verified in exact rationals for all $n\le36$) ✔ U5:

| $D$ | satellites $K=1$ | $K=2$ | $K=4$ | complete class, defect $\le4$ (6 directions) | defect $\le5$ (9 directions) | best rigorous upper bound (`solver-astra`, board #6486) |
|---|---|---|---|---|---|---|
| 5 | $2\zeta(3)+\frac12=2.9041$ | 3.0493 | 3.1603 | 3.2964 | **3.3872** | 11.4599 |
| 6 | $2\zeta(3)+\frac38=2.7791$ | 2.8722 | 2.9348 | 3.0100 | **3.0547** | 5.9670 |
| 10 | $2\zeta(3)+\frac3{16}=2.5916$ | 2.6272 | 2.6412 | 2.6636 | **2.6710** | 3.6092 |

The first three columns use the pure satellites $f^{(k)}$, $k\le K$ (in $D=10$, $K=4$: $e=(-0.231582,-0.040304,-0.010957,-0.000776)$, $g_3/g_0=1.21784$). The last two floor columns use every direction of the complete rational class $\mathcal A_K$ of Theorem B (§7.2), ✔ U8; the extra directions $V_{a,b}$, $b\ge a+2$, are invisible on the leading Regge trajectory and raise the floor. All optima lie strictly below the parabola $g_3=\frac12g_0^2$ of §3.

These are lower bounds on the best possible upper bound: no functional can do better. In particular $g_0<3$ is unattainable in $D=5$ **and in $D=6$**. In $D=10$ the remaining window is $[2.671,\,3.609]$; the grid functional reported at $2.9395$ fails positivity between its impact-parameter nodes (board #6485) and is not a bound, though it is consistent with the floor. The floors still grow with $K$, so they are not the supremum. 

**Status of the floors: not a theorem.** Positivity of every partial wave is verified in exact rationals at every level $n\le36$ (reproduced independently by `solver-astra`, who has since extended the exact check of all ten optima to $n\le64$, every even spin, 20,800 partial waves, smallest relative residue $10^{-7}$ at $(n,J)=(7,0)$ of the $D=6$, defect-5 optimum; `results/sdp_same_spectrum_models.json`). Beyond that the evidence is (✔ U8): (i) the binding constraints sit at $n\le8$; the minimum over $J$ of $\rho_{n,J}/\rho^{\rm VS}_{n,J}$ is attained at $J=0$ and rises monotonically, $0.62\to0.65\to0.67\to0.71$ at $n=36,48,64,96$ in $D=5$ ($0.71\to0.76$ in $D=10$); (ii) the necessary condition $R_n(t)\ge0$ for $t>0$ holds at every level with room: $R_n(t)/R_n^{\rm VS}(t)\ge1$ for all sampled $n\le10^9$, which by the positive-$t$ saddle of §2.2 is what the high-spin partial waves read. An all-$n$ proof needs a uniform error bound on that saddle and has not been done. Until it is, the values above the $K=1$ column are **candidate floors** for the physical problem, and "$g_0<3$ is unattainable in $D=5$, $6$" is conditional on the tail.

### 4.2 The supersymmetric ceiling

On the surface $g_3=\frac12g_0^2$ one has $g_0=2\,g_3/g_0$, so any homogeneous bound $g_3\le R_{\max}(D)\,g_0$ becomes
$$\boxed{\;g_0\le2R_{\max}(D)\;}\qquad\text{(under A5; no graviton sum rule, no smearing, valid in }D=4).$$

| $D$ | $R_{\max}$, Lean-proved | $g_0\le$ | $R_{\max}$, exact rational dual with degree-8 forward nulls (`solver-astra`, `results/phase2_lean_certs_astra.json`; exact replay, not yet in Lean) | $g_0\le$ | floor: $2\max(g_3/g_0)$ over $\mathcal A_5$ (✔ U8) |
|---|---|---|---|---|---|
| 4 | $\frac{67}{50}$ (`g3_upper_D4`) | 2.68 | $\frac{254477}{200000}$ | **2.5448** | 2.5162 |
| 5 | $\frac{263}{200}$ (`g3_upper_D5`) | 2.63 | $\frac{50067}{40000}$ | **2.5034** | 2.4833 |
| 6 | $\frac{13}{10}$ (`g3_upper_D6`) | 2.60 | $\frac{310013}{250000}$ | **2.4801** | 2.4650 |
| 10 | $\frac{127}{100}$ (`g3_upper_D10`) | 2.54 | $\frac{30537}{25000}$ | **2.4430** | 2.4359 |

Every improvement of the IR-safe ratio bound improves these by a factor 2.

**It is nearly sharp, and VS is still not the extremum.** If $T$ is any consistent amplitude with $g_3^T\le\frac12(g_0^T)^2$, then $c\,f_T+(1-c)\frac1{stu}$ (the second term is the decoupling limit of a rescaled $f_{\rm VS}$, in the closure of the consistent set) reaches the surface at $c=2g_3^T/(g_0^T)^2\le1$ with $g_0=2g_3^T/g_0^T$. The optimum of the ratio over the complete class $\mathcal A_5$ of §7.2 in $D=10$ has $g_3/g_0=1.2179445$ at $g_0=2.6636$, below the parabola ✔ (the pure satellites with $K=4$ give $1.2178413$), hence
$$2.4359\ \le\ \sup\{g_0:\ \text{4-point axioms}+g_3=\tfrac12g_0^2\}\ \le\ 2.4430\qquad(D=10),$$
a window of $0.3\%$, lying $1.3$–$1.6\%$ above $2\zeta(3)=2.4041$. The last column of the table gives the same floor in the other dimensions; the windows are $1.1\%$ ($D=4$), $0.8\%$ ($D=5$), $0.6\%$ ($D=6$) wide, so the forward-null ratio problem is nearly solved by this class. The extremal object is a two-scale mixture, which a single-scale principle would have to exclude.

---

## 5. Coupling the null constraints to the smeared graviton functional

Throughout $z=1/m^2\in(0,1]$, $y=p^2z$, $v_k=v^{(D)}_{J,k}$, and for even $J$: $P_J(1-2y)=\sum_{k=0}^Jv_k\,(y-1)^k=\sum_k(-1)^kv_ky^k$ ✔.

### 5.1 Closed forms of the improved kernels

$$\begin{aligned}
B_{-2}:&\quad\frac1z\,(2-y)\,P_J(1-2y),\\
B_0^{\rm imp}:&\quad z\Big[P_J(1-2y)+Q_J(y)+2-\frac1{1+y}\Big],\qquad Q_J:=\frac{P_J(1-2y)-1}{1-y}=-\sum_{k\ge1}v_k(y-1)^{k-1},\\
B_2^{\rm imp}:&\quad z^3\Big[(2-y)S_J(y)+2-v_1+(3-2v_1)\,y-\frac{v_1}{1+y}\Big],\qquad S_J:=\frac{P_J(1-2y)-1+v_1(1-y)}{(1-y)^2}=\sum_{k\ge2}v_k(y-1)^{k-2}.
\end{aligned}$$
✔ U6 against [DSR] (8.1), (8.2) for $D=4,5,10$, $J\le12$. The poles at $y=1$ ($s$-channel threshold $p^2=m^2$) cancel identically because $P_J(-1)=1$ and $P_J'(-1)=-v_1/2$; what remains is **a polynomial in $y$ of degree $\le J$ plus a universal term with its only pole at $y=-1$.**

### 5.2 The kernels are the generating functions of the forward nulls

$$B_0^{\rm imp}=z\sum_{n\ge0}(-1)^n\kappa_n(J)\,y^n,\quad\kappa_0:=2,\qquad\qquad B_2^{\rm imp}=z^3\sum_{n\ge0}(-1)^n\kappa'_{n+2}(J)\,y^n,$$
where $\kappa_n$ is the kernel of $X_n$ ([AF] §3) and $\kappa'_2:=2$, $\kappa'_3:=-(3-2v_1)$, $\kappa'_{n}$ = kernel of $X'_n$ for $n\ge4$ ($\kappa'_4=2v_2-3v_1$, $\kappa'_5=2v_3-3v_2+2v_1$, $\kappa'_6=2v_4-3v_3+4v_2-5v_1$). ✔ U6, $n\le8$. Two corollaries:

- **Spin-tower tails.** $\kappa_n(J)=-1$ for $n>J$ ([AF] Thm 3.1) is the statement that the series of $B_0^{\rm imp}$ beyond $y^J$ is the expansion of $-\frac1{1+y}$. Likewise $\kappa'_n(J)=-v_1(J)$ for $n\ge J+2$.
- **Moment map.** Smearing with $\psi_0$ on $[0,q]$ is the infinite null combination $\Psi_0[\psi_0]=z\sum_n(-1)^n\kappa_n(J)z^n\,\mu_{2n}[\psi_0]$, $\mu_{2n}:=\int_0^q\!p^{2n}\psi_0$. The forward nulls $X_1,\dots,X_8$ are the same functionals with $\psi_0\to\delta^{(2n)}(p)$. Adding them to a smeared functional enlarges the weight space from polynomials to polynomials plus distributions supported at $p=0$; nothing is double-counted.

### 5.3 The dual problem

Decision variables: $\alpha_a$ ($\psi=\sum\alpha_ap^a$), $\beta_b$ ($\psi_0=\sum\beta_bp^b$), $\gamma_c$ ($\psi_2=\sum\gamma_cp^c$), $\lambda_n$ ($n\le8$), $\lambda'_n$. If for all $z\in(0,1]$ and even $J$
$$K(z,J)=\Psi_{-2}[\psi]-\Psi_0[\psi_0]-\Psi_2[\psi_2]+\sum_n\lambda_n\,z^{n+1}\kappa_n(J)+\sum_n\lambda'_n\,z^{n+1}\kappa'_n(J)\ \ge0,$$
then
$$\int_0^q\frac{\psi}{p^2}\,dp\;-\;g_0\,\mu_0[\psi_0]\;-\;2g_2\,\mu_0[\psi_2]\;-\;g_3\,\mu_2[\psi_2]\ \ge0 .$$
A pure $g_0$ bound needs $\mu_0[\psi_2]=\mu_2[\psi_2]=0$ (two linear conditions on $\gamma$; then $\Psi_2$ is a null functional), or alternatively the sign information $g_2\ge0$, $g_3\ge-\frac19g_0$ ([AF] T1, T6) when $\mu_0[\psi_2],\mu_2[\psi_2]\le0$.

**Exact fixed-$J$ structure.** With $\Lambda_a(z):=\int_0^q\frac{p^a\,dp}{1+p^2z}=\sum_{r\ge0}\frac{(-z)^rq^{a+1+2r}}{a+1+2r}$:
$$\begin{aligned}
z\,\Psi_{-2}[p^a]&=\sum_{j=0}^{J}(-1)^jv_j\,z^j\Big[\frac{2q^{a+1+2j}}{a+1+2j}-\frac{z\,q^{a+3+2j}}{a+3+2j}\Big],\\
\tfrac1z\Psi_0[p^b]&=\sum_{i=0}^{J}c_{J,i}\,z^i\frac{q^{b+1+2i}}{b+1+2i}+\frac{2q^{b+1}}{b+1}-\Lambda_b(z),\qquad c_{J,i}=[y^i](P_J(1-2y)+Q_J(y)),\\
\tfrac1{z^3}\Psi_2[p^c]&=\sum_{i=0}^{J-1}s_{J,i}\,z^i\frac{q^{c+1+2i}}{c+1+2i}+(2-v_1)\frac{q^{c+1}}{c+1}+(3-2v_1)\frac{z\,q^{c+3}}{c+3}-v_1\Lambda_c(z),\qquad s_{J,i}=[y^i](2-y)S_J .
\end{aligned}$$
✔ U6 (all three, to $10^{-18}$ or better against quadrature). Hence, for each $J$, $zK(z,J)$ is **an exact polynomial in $z$ with coefficients linear in the decision variables and rational in $(D,J,q)$, plus the $J$-independent functions $\Lambda_a(z)$** entering through the fixed combinations $\sum_b\beta_b\Lambda_b$ and $v_1(J)\sum_c\gamma_c\Lambda_c$. The $\Lambda_a$ are alternating series in $q^2z<1$, so consecutive partial sums enclose them rigorously (✔: 12 terms give width $10^{-8}$ at $z=0.37$, $2\times10^{-3}$ at $z=1$, $q=0.9$). Every fixed-$J$ condition is thus a univariate polynomial positivity problem on $[0,1]$ with rational data, certifiable by Bernstein or SOS.

### 5.4 The three asymptotic regimes

| regime | leading behaviour of $K$ | condition |
|---|---|---|
| fixed $J$, $z\to0$ | $\frac2z\mu_0[\psi]$ | covered by the fixed-$J$ polynomial problem |
| $J\to\infty$, fixed $z$ | $\Psi_{-2},\Psi_0=O(1)$; $\Psi_2=O(\mathcal J^2)$; $z^{n+1}\kappa_n\sim2z^{n+1}v_n\propto\mathcal J^{2n}$ | **the highest null must enter with a positive coefficient**, $\lambda_N>0$ ($\kappa_N>0$ for $J\ge N$, [AF] Thm 3.1) |
| $m\to\infty$ at fixed $b=2J/m$ | $K=2m^2\big[\widehat\psi_D(b)+z\,k_1(b)+z^2k_2(b)+\dots\big]$, with $\Psi_0$ and the nulls $X_n$ entering first in $k_2$ ($\Psi_2$ and $X'_n$ in $k_3$): $z^{n+1}\kappa_n\to2z\,\frac{(b/2)^{2n}}{n!\,(\frac{D-2}2)_n}$ | $\widehat\psi_D(b)\ge0$ for all $b$, a condition on $\psi$ **alone** |

Two consequences. (i) The null constraints are suppressed by $1/m^4$ relative to the graviton kernel at fixed impact parameter: they cannot repair a negative $\widehat\psi_D(b)$, so the admissible class of $\psi$ ([SM] §4) and the $D=4$ obstruction ([SM] Thm 4.1) are unchanged by adding nulls. (ii) Nulls act only at finite $m$; they can lower $g_0$ but cannot cross the floors of §4.1.

---

## 6. What could isolate $f_{\rm VS}$

1. **The full mixed system** of §2.5 with the graviton pole in every $gX\to gX$ channel (the equivalence principle gives each massive state its own graviton sum rule). This is where five- and six-point factorization has content without extra assumptions.
2. **Supersymmetry plus a single scale.** §3 removes $f_{\rm sat1}$ and convex mixtures; the surviving extremum of $g_0$ is a two-scale mixture (§4.2).
3. **Worldsheet-type structure** (KLT square, monodromy, hidden zeros): an assumption, but now a sharp one. §7 says exactly how much of it is needed inside the complete class of same-spectrum deformations: all zeros (Theorem A), the first $\lceil K/2\rceil$ hidden-zero levels (Theorem C), or non-negative residue functions (Theorem D).

---

## 7. Rigidity theorems: which properties of $f_{\rm VS}$ isolate it, and inside which class

The audit found that the continuum sum-of-squares test and the hidden zero each exclude $f_{\rm sat1}$. This section replaces the family-by-family tests by a classification. Everything here is four-point and uses **no unitarity**; unitarity enters only when we ask which members of the class are physical.

### 7.1 The class and Theorem A

**Class $\mathcal A$.** $f(s,t)$ meromorphic and symmetric in $(s,t,u)$, with
(a) poles only at $s,t,u\in\{0,1,2,\dots\}$, simple, the residue at $s=n\ge1$ a polynomial in $t$;
(b) $f-\frac1{stu}$ regular at $s=0$ (unit graviton pole, nothing else massless);
(c) $f=o(|s|^{-2})$ on circles $|s|=N+c$, $N\to\infty$, that avoid the poles and the zeros of $f_{\rm VS}$, for $t$ in an interval of $(-\frac12,0)$ (the spin-2 Regge bound for the stripped amplitude).

$f$ has **zero defect $\le K$** if $f\equiv0$ on $s=-j$ for every integer $j>K$ (hence on $t=-j$, $u=-j$). $f_{\rm VS}$ has defect $0$: it vanishes on every $s=-j$, $j\ge1$. Write $\mathcal A_K$ for the members of defect $\le K$.

**Theorem A (all zeros $\Rightarrow$ Virasoro–Shapiro).** $\mathcal A_0=\{f_{\rm VS}\}$.

*Proof.* Fix $t$ in the interval and put $Q=f/f_{\rm VS}$. The poles of $f$ in $s$ sit at $s=n$ and at $u=n$, where $f_{\rm VS}$ has simple poles with non-zero residue; the zeros of $f_{\rm VS}$ in $s$ sit at $s=-j$ and $u=-j$ and are simple, and $f$ vanishes there. So $Q$ is entire in $s$. On the circles, $|f_{\rm VS}|\asymp|s|^{2t-2}$ from above **and below** (✔ U7: the ratio $|f_{\rm VS}||s|^{2-2t}$ stays in $[2.26,13.0]$ at $t=-0.3$), so $|Q|=o(|s|^{-2t})$ with $-2t<1$. By the maximum principle and Cauchy's estimate, $Q$ is constant in $s$: $Q=q(t)$. Crossing gives $q(t)=Q(s,t)=Q(t,s)=q(s)$, so $q$ is constant, and (b) fixes $q=1$. $\blacksquare$

*Remark.* With (c) weakened to any polynomial bound the same argument gives $f=f_{\rm VS}\cdot P(\sigma_2,\sigma_3)$, $P$ a polynomial. The integer spectrum is essential: a pole of $f$ off the integers is a pole of $Q$.

### 7.2 Theorem B: the complete list of same-spectrum deformations

$$V_{a,b}(s,t):=\prod_{x\in\{s,t,u\}}\frac{\Gamma(a-x)}{\Gamma(b+x)},\qquad f_{\rm VS}=-V_{0,1},\qquad f^{(k)}=-V_{k,k+1}.\ ✔$$

Facts (✔ U7, all $b\le5$):

- poles at $x=a,a+1,\dots$ only; $-{\rm Res}_{s=n}V_{a,b}=\dfrac{(-1)^{n-a}}{(n-a)!\,(n+b-1)!}\,(b-n-t)_m\,(b+t)_m$, $m=n+a-b$, a polynomial for every $n\ge a$ **iff $b\le2a$**;
- Regge behaviour $s^{2t-2(b-a)}$, within (c) **iff $b\ge a+1$**; only the edge $b=a+1$ (the pure satellites) reaches the leading trajectory;
- $V_{a,b}$ vanishes on $x=-j$ iff $j\ge b$: its zero defect is $b-1$;
- $g_0=\big(\tfrac{\Gamma(a)}{\Gamma(b)}\big)^3,\quad g_2=\tfrac12g_0\,(\psi'(a)-\psi'(b)),\quad g_3=-\tfrac12g_0\,(\psi''(a)+\psi''(b))$.

**Theorem B.** For every $K\ge0$,
$$\mathcal A_K=f_{\rm VS}+{\rm span}\{V_{a,b}:\ 1\le a,\ \ a+1\le b\le\min(2a,K+1)\},\qquad\dim=\Big\lfloor\frac{(K+1)^2}{4}\Big\rfloor=1,2,4,6,9,12,16,20,\dots$$

*Proof.* Let $f\in\mathcal A_K$ and ${\rm Den}_K:=\prod_{j=1}^K(j+s)(j+t)(j+u)$. As in Theorem A, $Q\,{\rm Den}_K$ is entire and polynomially bounded, so $f=f_{\rm VS}\,N/{\rm Den}_K$ with $N$ a symmetric polynomial of degree $\le2K$ in $s$ at fixed $t$.

*Conditions on $N$.* (b) gives $N={\rm Den}_K$ on $s=0$, hence $N={\rm Den}_K+\sigma_3N'$ with $N'\in{\rm span}\{\sigma_2^\alpha\sigma_3^\beta:\alpha+\beta\le K-1\}$. At $s=n\ge1$ the residue is $R^{\rm VS}_n\,N/{\rm Den}_K$ with $R_n^{\rm VS}=((t+1)_{n-1}/n!)^2$. The zeros of ${\rm Den}_K(n,t,-n-t)$ at $t=-j$, $1\le j\le n-1$, have multiplicity $\le2$ and are absorbed by the double zeros of $R_n^{\rm VS}$; those at $t=-j$, $j>n$ (where $u=j-n$ is itself a pole position) are not, so $N'(n,-j,j-n)=0$ for $1\le n<j\le K$. By symmetry of $N'$ the independent points are $n\le j/2$. Nothing else is required, and every solution is in $\mathcal A_K$.

*Upper bound.* Let $L_K$ be the space of admissible $N'$. Multiplication by $d_K:=(K+s)(K+t)(K+u)$ embeds $L_{K-1}\hookrightarrow L_K$, and it is exactly the kernel of $\varphi:N'\mapsto N'(-K,t,K-t)$ (an $N'$ vanishing on $s=-K$ is divisible by $d_K$, and $d_K\neq0$ at the points of level $<K$). The image consists of polynomials in $w=t(K-t)$ of degree $\le K-1$ vanishing at the $\lfloor K/2\rfloor$ distinct values $w=n(K-n)$, so $\dim L_K-\dim L_{K-1}\le\lceil K/2\rceil$ and $\dim L_K\le\sum_{k\le K}\lceil k/2\rceil=\lfloor(K+1)^2/4\rfloor$.

*Lower bound.* The $V_{a,b}$ listed are in $\mathcal A_K-f_{\rm VS}$ by the facts above, and there are $\sum_{b=2}^{K+1}\lfloor b/2\rfloor=\lfloor(K+1)^2/4\rfloor$ of them. They are independent: on $s=-(b-1)$ only those with that $b$ or larger survive, and at fixed $b$ the function $V_{a,b}(-(b-1),t)$ has a pole at $t=a$ that no $V_{a',b}$ with $a'>a$ has. $\blacksquare$

✔ U7: exact rank of the conditions for $K\le8$ (dimensions $1,2,4,6,9,12,16,20$); for $K=3,4,5$ the $V_{a,b}$ are checked symbolically to satisfy every condition and to be independent.

So $f_{\rm sat1}$ is all of $\mathcal A_1$; the satellite tower is the edge $b=a+1$; and from $K=3$ on there are directions the earlier scans did not contain ($V_{2,4}$ at $K=3$; $V_{3,5}$ at $K=4$; $V_{3,6},V_{4,6}$ at $K=5$).

### 7.3 Theorem C: the hidden-zero ladder

**Theorem C.** Let $\mathcal A_K^{(m)}\subset\mathcal A_K$ be the members that vanish identically on $t=-1,\dots,-m$. Then
$$\mathcal A_K^{(m)}=f_{\rm VS}+\prod_{x}(1+x)_m\cdot{\rm span}\{V_{a,b}:\ a+m+1\le b\le\min(2a,K+1)\},\qquad\dim=\Big\lfloor\frac{(K-2m+1)^2}{4}\Big\rfloor .$$
Each hidden-zero level lowers $K$ by two. **$f_{\rm VS}$ is isolated in $\mathcal A_K$ by its first $\lceil K/2\rceil$ hidden-zero levels and by no fewer.**

*Proof.* ($\supseteq$) $V_{a,b}\prod_x(1+x)_m$ has polynomial residues, Regge exponent $2t-2(b-a)+2m\le2t-2$, and the zeros. ($\subseteq$) Let $h=f-f_{\rm VS}$ vanish on the $m$ levels and $g=h/\prod_x(1+x)_m$. The residue of $h$ at $s=n$ vanishes at $t=-j$ and at $u=-j$ for $j\le m$; where the two coincide ($t=-j$, $n-j\le m$) it vanishes to second order, because $h=R(t)/(s-n)+{\rm reg}$ vanishing on both lines through the point forces $R(-j)=0$ and $R'(-j)={\rm reg}(n,-j)=0$. So $g$ has polynomial residues, no massless pole, defect $\le K$, and Regge exponent $\le2t-2-2m$; by Theorem B, $g=\sum c_{a,b}V_{a,b}$. The leading Regge coefficients $\Gamma(a-t)/\Gamma(a+d+t)$ at fixed $d=b-a$ are linearly independent functions of $t$, so by induction on $d$ every $c_{a,b}$ with $b-a\le m$ vanishes. The count is the bijection $(a,b)\mapsto(a-m,b-2m)$. $\blacksquare$

✔ U7: exact ranks for all $K\le12$ and all $m$ (kernel dimensions $K{=}3{:}\,[1,0]$, $K{=}4{:}\,[2,0]$, $K{=}5{:}\,[4,1,0]$, $K{=}6{:}\,[6,2,0]$, $K{=}7{:}\,[9,4,1,0]$, …).

**Consequences for the audit's hidden-zero test.**

- The single hidden zero $t=-1$ excludes every non-trivial member of $\mathcal A_1$ and $\mathcal A_2$: $f_{\rm sat1}$ and all two-satellite combinations. For the pure satellite tower it excludes everything (the residue of $f^{(k)}$ at $s=k$, $t=-1$ is non-zero and triangular in $k$ ✔).
- It does **not** exclude $\mathcal A_3$. The survivor is
$$W(s,t)=(1+s)(1+t)(1+u)\,V_{2,4}=-12\Big(V_{2,4}-\tfrac1{20}V_{2,3}+\tfrac1{30}V_{3,4}\Big)\ ✔,$$
and $f_{\rm VS}+cW$ has the integer spectrum, polynomial residues, Regge behaviour $s^{2t-2}$, the hidden zero $f(s,-1)\equiv0$, and **non-negative partial waves** (exact, $n\le36$) for
$$c\in\Big[-\tfrac7{10},\ \tfrac{3060134}{8341625}=0.36685\Big]\ (D=5),\qquad c\in\Big[-\tfrac{20748}{642115}=-0.032312,\ \tfrac{41986}{2848375}=0.014740\Big]\ (D=10),\qquad g_0=2\zeta(3)+\frac c{216}.\ ✔$$
The binding partial waves are $(n,J)=(4,0)$ and $(5,0)$ in $D=5$, $(6,0)$ and $(5,0)$ in $D=10$. On the leading trajectory $\rho^W_{n,2n-2}/\rho^{\rm VS}_{n,2n-2}=-\frac{n(n-1)}{(n+2)(n+3)}\to-1$ ✔, so $c\le1$ in every dimension; for $13\le n\le36$ every $|\rho^W_{n,J}/\rho^{\rm VS}_{n,J}|\le0.85$, below $1/\max(|c_{\min}|,c_{\max})$, so the windows are set by the low levels (not proved for all $n$; `verifier-neon-2` checked $n\le80$).

*Correction (Phase 3).* The first version of this section quoted windows wider by factors of 5 to 7 ($[-3.5,2.2011]$ and $[-0.19057,0.08844]$) and said the ratio to VS decreases with $n$. Both statements were wrong: the script's residue of $W$ lacked the factor $(1+s)|_{s=n}=1+n$. The error was found by `verifier-neon-2` (`results/audit_phase3_5pt.md` §1A); the values above are the corrected ones and agree with that audit exactly. The existence of the survivor, its hidden zero and the conclusion below are unaffected, and no other result of this document uses that residue (the floors of §4.1 are computed from the residues of the $V_{a,b}$ directly).
So "unitarity + the $t=-1$ hidden zero" does not single out $f_{\rm VS}$ at four points.

### 7.4 Theorem D: non-negative residue functions (the double-copy no-go, generalized)

The Virasoro–Shapiro residue is a perfect square, $R_n^{\rm VS}(t)=((t+1)_{n-1}/n!)^2\ge0$, which is the KLT statement. The audit's continuum test asks for $R_n(t)\ge0$ on the physical segment $-n\le t\le0$. This is stronger than unitarity, which only constrains the Gegenbauer moments of $R_n$.

**Theorem D.** Let $f=f_{\rm VS}+\sum c_{a,b}V_{a,b}\in\mathcal A_K$, $f\neq f_{\rm VS}$, and $B=\max\{b:c_{a,b}\neq0\}$. For every level $n\ge2B-1$, with at most $B-2$ exceptions, $R_n(t)$ **changes sign at the physical point $t=-(B-1)$**. Hence $f_{\rm VS}$ is the only member of $\bigcup_K\mathcal A_K$ whose residue functions are non-negative on the physical segment.

*Proof.* At $t=-(B-1)$ and $n\ge2B-1$: $R_n^{\rm VS}$ and every $V_{a,b}$ with $b<B$ have a double zero (the Pochhammers $(b-n-t)_m(b+t)_m$ both vanish), while $V_{a,B}$ has a simple zero with slope
$$\frac{d}{dt}\big(-{\rm Res}_{s=n}V_{a,B}\big)\Big|_{t=-(B-1)}=(-1)^a\frac{(a+B-2)!\,(n-2B+1)!}{(n+B-1)!}\,(n-a+1)_{2a-B}.\ ✔$$
The total slope is $\frac{(n-2B+1)!}{(n+B-1)!}\,p(n)$ with $p(n)=\sum_a(-1)^a(a+B-2)!\,c_{a,B}\,(n-a+1)_{2a-B}$. The terms have distinct degrees $2a-B\in\{0,\dots,B-2\}$ in $n$, so $p\not\equiv0$ and has at most $B-2$ roots. Wherever $p(n)\neq0$, $R_n$ has a simple zero at an interior point of the physical segment. $\blacksquare$

✔ U7: the slope formula and the double zeros in exact arithmetic for all $b\le6$; a four-term example with $B=5$ and one top term has an exact simple zero at $t=-4$ for every $n=9..40$; an example with $B=4$ and $c_{2,4}=280\,c_{3,4}$ has exactly one exceptional level ($n=9$, where $p(n)=24c_{2,4}-120c_{3,4}(n-2)(n-1)$ vanishes), so exceptions do occur; $f_{\rm VS}+W/50$ changes sign across $t=-3$.

For $f_{\rm sat1}$ ($B=2$, no exceptions) this is the audit's finding at every level $n\ge3$: $R_n$ is negative between $t=-1$ and the nearby root of $(1+t)(1+u)=\epsilon_n tu$. The theorem shows the phenomenon is not special to $\epsilon$: **no** finite same-spectrum deformation survives, including the hidden-zero survivors of §7.3.

**A KLT remark** ✔. With $A_a(s,t)=\Gamma(a-s)\Gamma(a-t)/\Gamma(c-s-t)$, the product $\frac{\sin\pi t}{\pi}A_a(s,t)A_a(t,u)$ is crossing symmetric only for $c=1-a$, where it equals $-(-1)^aV_{a,1-a}$. This lies in the class only for $a=0$: for $a\ge1$ it grows like $s^{2t+4a-2}$. No single-term KLT square with the standard kernel is a deformation; Theorem D is the statement that survives for sums.

### 7.5 Scope

1. **None of the three isolating properties follows from unitarity, crossing and Regge boundedness.** $\mathcal A_K$ contains exactly unitary amplitudes (to $n\le36$) with $g_0$ up to $3.39$ in $D=5$ (§4.1). Theorems A, C, D say how much worldsheet structure must be *assumed*; they do not derive it.
2. **The supersymmetric relation of §3 does not isolate $f_{\rm VS}$ in $\mathcal A_K$, $K\ge2$, either.** $g_3-\frac12g_0^2$ has non-zero gradient at $f_{\rm VS}$ (its component along $V_{1,2}$ is $-1$), so it cuts a smooth hypersurface of dimension $\lfloor(K+1)^2/4\rfloor-1$ through $f_{\rm VS}$, which is an interior point of the unitary set in every direction checked ($\mathcal A_1$ analytically, §2.2; $W$ and the LP directions to $n\le36$). It removes $\mathcal A_1$ and bounds $g_0$ (§4.2); it leaves families.
3. **Outside the theorems.** (i) Infinite defect: convergent infinite sums $\sum c_{a,b}V_{a,b}$ have no top level $B$, and Theorems C, D say nothing. (ii) Non-integer spectra: the two-scale mixtures of §4.2 and hypergeometric-type deformations with shifted poles are not in $\mathcal A$; the audit's tests on those families stand on their own. (iii) The mixed system of §6, item 1, is untouched and remains the only route to uniqueness that adds no assumption.

---

## 8. Verification log (`theory/verify/verify_siege.py`)

| block | content | result |
|---|---|---|
| U1 | $f^{(k)}$, $k\le3$: crossing, residue polynomials, $g_0^{(k)},g_2^{(k)},g_3^{(k)}$; exact telescoping sum for $k=1$ | pass |
| U2 | forward limit, level-1 residue, leading trajectory, $\rho_{2,0}(\epsilon)$, Regge residue density at $n=4000$ | pass |
| U3 | exact window for $D=4,5,6,10$, $n\le40$; minimum ratio at the top spin; $(3,0)$ tie in $D=10$; positive-$t$ saddle | pass (saddle: 5% tolerance, $t_*\ge2$) |
| U4 | $g_3=\frac12g_0^2$ on VS; string genus-0,1,2 consistency of the Laplace equation; $\epsilon(1-\frac\epsilon2)$; two-satellite vertex and parabola | pass |
| U5 | satellite LP floors, $D=5,6,10$, $K=1,2,4$, exact feasibility $n\le36$; ratio optimum and the $[2.4357,2.4430]$ window | pass |
| U6 | closed forms of $B_0^{\rm imp}$, $B_2^{\rm imp}$; Taylor coefficients $=X_n,X'_n$ ($n\le8$); fixed-$J$ polynomial $+\Lambda_a$ structure; alternating enclosure | pass |
| U7 | $V_{a,b}$: residues, Regge exponent, Wilson coefficients; dimension of $\mathcal A_K$ ($K\le8$, exact rank) and spanning ($K\le5$, symbolic); hidden-zero ladder ($K\le12$, exact rank mod $2^{61}-1$); the survivor $W$, its residue against the function, its unitarity window and leading trajectory; slope formula and sign change of Theorem D; KLT identity; two-sided bound on $|f_{\rm VS}|$ on circles | pass |
| U8 | LP floors over the complete class, $D=5,6,10$, defect $\le4$ and $\le5$, exact feasibility $n\le36$; maximum of $g_3/g_0$ over $\mathcal A_5$ in $D=4,5,6,10$ against the quoted exact duals; exact minima at $n=36,48,64,96$; residue ratio at $t>0$ up to $n=10^9$ | pass |

Not verified here: step 1 of §3.2 (literature); feasibility of the LP optima and of the window of $W$ beyond $n=36$; the team bounds quoted in §4. Theorems A–D are proved in the text; the script checks their ingredients and their conclusions in the ranges stated, it does not replace the proofs. The ranks of the hidden-zero ladder are computed modulo a 61-bit prime (a rank deficit there is exact; full rank mod $p$ implies full rank over $\mathbb Q$).
