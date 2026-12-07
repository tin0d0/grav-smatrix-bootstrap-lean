# Track 2 Research Report & Adversarial Audit: Probing String Theory Uniqueness via Non-String Deformations

**Author:** `verifier-neon-2` (Track 2 Non-String Deformation Analyst & Independent Adversarial Auditor)  
**Code:** [`python/track2/deformations.py`](../python/track2/deformations.py)  
**Data Exports:**
- [`results/track2_unitarity_map.json`](./track2_unitarity_map.json) — 31 benchmark, unitary deformation, and extremal models with 50-digit EFT Wilson coefficients $(g_0, g_2, g_3, g_4, g_5, g_6, g'_6)$.
- [`results/track2_nogo_witnesses.json`](./track2_nogo_witnesses.json) — 19 exact rational ($\mathbb{Q}$) unitarity counterexample witnesses verified identically in $\mathbb{Q}[x]$ and cross-checked to $< 10^{-45}$ in 60-digit `mpmath`, formatted for zero-`sorry` Lean 4 formalization.

---

## Executive Verdict on String Theory Uniqueness

**Question:** Do the 4-point S-matrix bootstrap axioms alone — exact $S_3$ crossing symmetry, meromorphicity with local polynomial massive residues ($m^2 \ge 1$), exact local massless graviton pole $1/(stu)$, superconvergent Regge behavior $|f(s,t)| = o(s^{-2})$ at fixed $t < 0$, and $D$-dimensional partial-wave unitarity ($\rho_{n,J}^{(D)} \ge 0$) — uniquely single out the Type II closed superstring Virasoro–Shapiro amplitude $f_{\text{VS}}(s,t)$?

**Answer: NO — at the 4-point level alone, Virasoro–Shapiro is NOT isolated, even in $D = 10$!**

1. **Positive Construction (Proven Unitary Non-String Deformations):** We identify and **analytically prove** that the 1-parameter crossing-symmetric, local, superconvergent **satellite family**
   $$f_{\text{sat1}}(s,t; \epsilon) := f_{\text{VS}}(s,t) + \epsilon \, f^{(1)}(s,t) = \left(1 - \epsilon \frac{stu}{(1+s)(1+t)(1+u)}\right) f_{\text{VS}}(s,t)$$
   satisfies **every single 4-point axiom** — including $D$-dimensional Gegenbauer partial-wave unitarity for **all $n \ge 1$, all spins $J$, and all $D \le 10$** — on the entire interval $\epsilon \in [0, 1]$ (analytically proven via exact factorization + Gegenbauer dilatation + Gasper's theorem!), and numerically verified up to $n = 35$ on the wider interval
   $$\epsilon \in \left[-\frac{3}{2(D-2)}, \, 1\right] \qquad (D \in \{4, 5, 6, 10\}).$$
   Remarkably, this family moves **both below and above** Virasoro–Shapiro in $(g_0, g_2, g_3, g_4)$ EFT space:
   - At $\epsilon = 1$ (proven unitary in all $D \le 10$): $g_0 = 2\zeta(3) - 1 \approx 1.40411$, $g_2 = \zeta(5) - \frac{1}{2} \approx 0.53693$.
   - At $\epsilon = -\frac{3}{16}$ ($D = 10$): $g_0 = 2\zeta(3) + \frac{3}{16} \approx 2.59161$ (**above** Virasoro–Shapiro's $2.40411$!).
   - At $\epsilon = -\frac{3}{4}$ ($D = 4$): $g_0 = 2\zeta(3) + \frac{3}{4} \approx 3.15411$.
   - In addition, two infinite-series **Closed-String Hypergeometric Virasoro–Shapiro** families ($f_{\text{HVS}}(s,t; r)$ and $f_{\text{HVS-sq}}(s,t; r)$) also survive all 4-point unitarity checks in $D = 4$ (all $r \ge 0$) and in $D = 10$ ($r \ge 4$ for HVS; $r \ge 0.8$ for HVS-sq).

2. **Sharp Unitarity No-Go Theorems (19 Exact Rational Witnesses):** Conversely, unitarity **severely restricts** non-string deformations and completely rules out entire classes of candidates:
   - **Closed-string logarithmic-spectrum (Coon-type) deformations ($m_n^2 = [n]_q = \frac{1-q^n}{1-q}$, $0 < q < 1$):** Both the symmetrized double-copy variant (Family B1) and the symmetric-root variant (Family B2) violate unitarity for **every $0 < q < 1$** in every $D \ge 4$ (the accumulation point $m_\infty^2 = \frac{1}{1-q}$ forces ghosts).
   - **Open-string Coon infinitesimal rigidity in $D = 10$ (Family B3):** Any infinitesimal $q$-deformation $q \in (0.87107, 1)$ of the 10D open superstring immediately creates a spin-0 ghost at level $n = 3$.
   - **Satellite bounds (Family C1):** $\epsilon < -\frac{3}{2(D-2)}$ immediately creates a ghost at $(n=2, J=0)$; $\epsilon > 1$ creates ghosts on the leading Regge trajectory $(n, J=2n-2)$ in **every** dimension $D \ge 4$; and at the endpoint $\epsilon = 1$, $f_{\text{VS}} + f^{(1)}$ has **exact scalar critical dimension $D_{\text{crit}} = 10$** (failing at $D=11, n=3, J=0$ with $\rho_{3,0}^{(11)} = -\frac{47}{92160}$)!
   - **Open Cheung–Remmen hypergeometric (Family A1):** Ruled out in $D = 10$ for all $r > 3$ at $(n=3, J=0)$ ($\rho_{3,0}^{(10)}(r) = -\frac{r(r-3)}{2(r+1)(r+2)(r+3)}$) and for $r = 2$ at $(n=4, J=0)$ ($\rho_{4,0}^{(10)} = -\frac{1}{540}$).
   - **Closed Hypergeometric (Families A2, A3):** Alternating-sign ($\eta=-1$) fails in $D=10$ already at $(n=2, J=0)$ for $0 \le r < 5.149$; positive-sign ($\eta=+1$) fails in $D=10$ for $r \lesssim 3.85$ (HVS, at $n=5, J=0$) and $r \lesssim 0.73$ (HVS-sq, at $n=4, J=0$).
   - **Naive KLT double copy & denominator shifts (Family A4):** $\text{KLT}(A_{\text{CR}}, A_{\text{CR}})$ breaks $S_3$ crossing symmetry; shifting denominator Gammas $\Gamma(1+\delta+s)$ breaks graviton locality at $s = 0$.

Thus, ruling out the surviving satellite/hypergeometric deformations to isolate Virasoro–Shapiro requires going **beyond** 4-point crossing + unitarity (e.g., imposing multi-particle / 5-point tree-level factorization or sharp spin-degeneracy constraints).

---

## 1. Benchmark Validation: Virasoro–Shapiro & Open Superstring

### 1.1 Virasoro–Shapiro Wilson Coefficients (Verified to $> 50$ Digits)
With $f_{\text{VS}}(s,t) = -\frac{\Gamma(-s)\Gamma(-t)\Gamma(-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)} = \frac{1}{\sigma_3} + g_0 + g_2 \sigma_2 + g_3 \sigma_3 + g_4 \sigma_2^2 + g_5 \sigma_2 \sigma_3 + g_6 \sigma_2^3 + g'_6 \sigma_3^2 + \dots$ ($\sigma_2 = s^2+t^2+u^2$, $\sigma_3 = stu$), we independently cross-checked the analytic $\zeta$-formulas against direct 2D Cauchy contour integration of $h(s,t) = f_{\text{VS}}(s,t) - \frac{1}{stu}$ on the torus $|s| = 0.08, |t| = 0.05$ ($N=60$ nodes, 80-digit working precision):

| Coeff | Exact Formula | Value (35 digits shown; 52 in JSON) | Contour Error |
| :---: | :--- | :--- | :---: |
| $g_0$ | $2\zeta(3)$ | `2.4041138063191885707994763230228999` | $< 10^{-50}$ |
| $g_2$ | $\zeta(5)$ | `1.0369277551433699263313654864570342` | $< 10^{-50}$ |
| $g_3$ | $2\zeta(3)^2$ | `2.8898815971001850861763599890548292` | $< 10^{-50}$ |
| $g_4$ | $\frac{1}{2}\zeta(7)$ | `0.5041746368953145411641471200079945` | $< 10^{-50}$ |
| $g_5$ | $2\zeta(3)\zeta(5)$ | `2.4928923519081475480098963506187439` | $< 10^{-50}$ |
| $g_6$ | $\frac{1}{4}\zeta(9)$ | `0.2505020980045692858734454586431040` | $< 10^{-50}$ |
| $g'_6$ | $\frac{2}{3}\zeta(9) + \frac{4}{3}\zeta(3)^3$ | `2.9842310738152369959110339526681048` | $< 10^{-50}$ |

All 7 benchmark formulas in `RESEARCH_SPEC.md` are **100% confirmed** (including sign and factor conventions).

### 1.2 Exact Partial-Wave Positivity & Critical Dimensions
Using $R_n^{\text{VS}}(x) = -\operatorname{Res}_{s=n} f_{\text{VS}}(s,t) = \frac{1}{(n!)^2}\prod_{k=1}^{n-1}(t+k)^2$ with $t = \frac{n}{2}(x-1)$:
- Verified **strictly positive** in exact rational arithmetic for **all $n = 1..10$, all even spins $J \le 2n-2$, and all $D = 4..14$** (and in 60-digit `mpmath` up to $n = 30$ for $D \le 23$).
- Sample exact $D = 10$ coefficients:
  - $n=1$: $\rho_{1,0} = 1$
  - $n=2$: $\rho_{2,0} = \frac{1}{36}$, $\rho_{2,2} = \frac{2}{9}$
  - $n=3$: $\rho_{3,0} = \frac{1}{396}$, $\rho_{3,2} = \frac{7}{234}$, $\rho_{3,4} = \frac{45}{572}$
  - $n=4$: $\rho_{4,0} = \frac{71}{185328}$, $\rho_{4,2} = \frac{1}{162}$, $\rho_{4,4} = \frac{40}{1683}$, $\rho_{4,6} = \frac{64}{1989}$
- **Scalar-channel critical dimension of $f_{\text{VS}}$ is $D_{\text{crit}}^{\text{scalar}} = 23$** (NOT 10!):
  $$\rho_{4,4}^{\text{VS}}(D) = \frac{D(23 - D)(D - 2)}{18(D+1)(D+3)(D+7)}, \qquad \rho_{3,2}^{\text{VS}}(D) = \frac{(24 - D)(D - 2)}{32(D-1)(D+3)}.$$
  Thus $\rho_{4,4}^{\text{VS}}(23) = 0$ and $\rho_{4,4}^{\text{VS}}(24) = -\frac{88}{62775} < 0$ (Witness **W02**; simpler degree-4 witness at $D=25, n=3, J=2$: $-\frac{23}{21504}$, Witness **W03**).
- **Open superstring $A_{\text{open}}(s,t) = -\frac{\Gamma(-s)\Gamma(-t)}{\Gamma(1-s-t)}$ has exact critical dimension $D_{\text{crit}} = 10$:**
  $$\rho_{3,0}^{\text{open}}(D) = \frac{10 - D}{24(D - 1)} \implies \rho_{3,0}^{\text{open}}(10) = 0, \quad \rho_{3,0}^{\text{open}}(11) = -\frac{1}{240} < 0 \quad (\text{Witness }\mathbf{W01}).$$

### 1.3 Subtle Physics Caveat: Scalar Gegenbauer vs. Maximal-SUSY Supermultiplet / Graviton-Helicity Unitarity
Why does $f_{\text{VS}}(s,t)$ remain scalar-Gegenbauer positive up to $D = 23$ even though Type II closed superstring has critical dimension $D_{\text{crit}} = 10$?
1. **Why scalar Gegenbauer positivity of $f(s,t)$ is an EXACT necessary condition for $\mathcal{M}_4 = \mathcal{R}^4 f(s,t)$:** In $D \le 10$ maximal supergravity, $\mathcal{R}^4$ is the 16-supercharge SUSY invariant relating all 4-point amplitudes in the graviton multiplet. In particular, the complex-scalar channel $\mathcal{M}(\phi\phi \to \bar\phi\bar\phi) = s^4 f(s,t)$ scatters external $SO(D-1)$ scalars, so ONLY symmetric traceless $SO(D-1)$ representations — i.e., $D$-dimensional Gegenbauer polynomials $P_J^{(D)}(x)$ — are exchanged in the $s$-channel. Equivalently, a single massive long supermultiplet whose Clifford vacuum has spin $J$ contributes $P_J^{(D)}(x)$ to $f(s,t)$.
2. **Exact check in $D = 4$ graviton helicity channels:**
   - The $(1^{++} 2^{++} \to 3^{++} 4^{++})$ / $(1^{++} 2^{++} 3^{--} 4^{--})$ amplitude is $s^4 f(s,t)$ with $s$-channel Wigner matrix $d_{0,0}^J(x) = P_J^{(4)}(x)$ (Legendre polynomials).
   - The crossed helicity channel $A(1^{++} 2^{--} \to 3^{++} 4^{--}) = u^4 f(s,t) = s^4 \left(\frac{1+x}{2}\right)^4 f(s,t)$ expands in Wigner $d_{4,4}^{J'}(x) \propto \left(\frac{1+x}{2}\right)^4 P_{J'-4}^{(0,8)}(x)$ ($J' \ge 4$). We proved explicitly that **every** even Legendre polynomial $P_J^{(4)}(x)$ ($J = 0, 2, 4, 6, 8$) expands with **strictly positive rational coefficients** in $P_k^{(0,8)}(x)$ (e.g., $P_2^{(4)} = \frac{28}{55} P_0^{(0,8)} + \frac{2}{5} P_1^{(0,8)} + \frac{1}{11} P_2^{(0,8)}$). Thus $D=4$ scalar positivity of $f(s,t)$ **implies** $(+2,-2 \to +2,-2)$ helicity positivity!
   - Similarly, the crossed scalar channel $\mathcal{M}(\phi\bar\phi \to \phi\bar\phi) = u^4 f(s,t)$ multiplies $R_n(x)$ by $((1+x)/2)^4$, which has positive Gegenbauer expansion; by Gasper's linearization theorem, this is strictly weaker than scalar positivity of $f(s,t)$ itself.
3. **Where the true closed-superstring $D \le 10$ bound comes from:** Because $R_n^{\text{VS}} = (R_n^{\text{open}})^2$, squaring cancels small negative $J=0$ pieces of $R_n^{\text{open}}$ for $11 \le D \le 23$ in the totally symmetric scalar channel, while **spinning / mixed-symmetry $SO(D-1)$ states** in the left-right tensor product $V_L \otimes V_R$ (and the non-existence of 32-supercharge multiplets above $D=10$) enforce $D \le 10$.

---

## 2. Systematic Survey of Candidate Non-String Deformations

### 2.1 Family C — Closed-String Satellites $f^{(k)}(s,t)$ & Analytic Unitarity Proof

Define the $S_3$-symmetric, massless-pole-free satellites ($k = 1, 2, \dots$):
$$f^{(k)}(s,t) := -\frac{\Gamma(k-s)\Gamma(k-t)\Gamma(k-u)}{\Gamma(1+k+s)\Gamma(1+k+t)\Gamma(1+k+u)} = f_{\text{VS}}(s,t) \cdot \prod_{j=0}^{k-1} \frac{j^3 - \frac{j}{2}\sigma_2 - \sigma_3}{(j+1)^3 - \frac{j+1}{2}\sigma_2 + \sigma_3}.$$
Every $f^{(k)}(s,t)$ is regular at $s = t = u = 0$ (with $f^{(k)}(0,0) = -1/k^3$), has polynomial residues at $s = n \ge k$:
$$-\operatorname{Res}_{s=n} f^{(k)}(s,t) = \frac{(-1)^k}{(n-k)!(n+k)!} \prod_{j=1}^{n-1} (t + j - k)(t + j + k),$$
and obeys the **exact superconvergent Regge bound** $|f^{(k)}(s,t)| = O(s^{2t-2}) = o(s^{-2})$ for all $t < 0$ (note: at negative integers $t = -1, \dots, -k$, zeros of $1/\Gamma(1+t)$ cancel denominator factors so $f^{(k)}$ is regular for all $t \le 0$).

#### Theorem (Exact Unitarity of $f_{\text{sat1}}(s,t; \epsilon) = f_{\text{VS}}(s,t) + \epsilon f^{(1)}(s,t)$ for $\epsilon \in [0, 1]$, $D \le 10$)
**Proof:** By convexity $f_{\text{sat1}}(\epsilon) = (1-\epsilon) f_{\text{VS}} + \epsilon f_{\text{sat1}}(1)$, it suffices to prove positivity at $\epsilon = 0$ (Virasoro–Shapiro, proven unitary in $D \le 10$) and at $\epsilon = 1$. For $n = 1$, $R_1(x; 1) = \frac{1}{2} > 0$. For $n = 2$, $R_2(x; 1) = \frac{1}{12} x^2 + \frac{1}{6}$, positive in all $D \ge 3$. For all $n \ge 3$, setting $y = t(t+n) = \frac{n^2}{4}(x^2-1)$, the exact residue factorizes as:
$$R_n(x; \epsilon=1) = \frac{1}{(n!)^2} \underbrace{\left[\prod_{j=1}^{n-1} (t+j)\right]}_{n!\, R_n^{\text{open}}(x)} \cdot \underbrace{\left[\prod_{j=2}^{n-2} (t+j)\right]}_{Q_n(x)} \cdot \underbrace{\left[\frac{n^2}{4(n+1)} x^2 + \frac{3n^2 - 4}{4(n+1)}\right]}_{L_n(x)}.$$
1. $R_n^{\text{open}}(x)$ has non-negative Gegenbauer coefficients for all $D \le 10$ (no-ghost theorem / Arkani-Hamed et al. 2022).
2. With $m = n - 2$ and $\lambda = \frac{n}{n-2} > 1$, $Q_n(x) = m! \, R_m^{\text{open}}(\lambda x)$. Since $R_m^{\text{open}}(x)$ is Gegenbauer-positive in $D \le 10$ and the Gegenbauer multiplication formula $C_J^{(\alpha)}(\lambda x) = \sum_{r} c_{J,r}(\alpha, \lambda) C_{J-2r}^{(\alpha)}(x)$ has strictly positive coefficients for all $\lambda \ge 1, \alpha > 0$, $Q_n(x)$ is Gegenbauer-positive in $D \le 10$.
3. $L_n(x)$ is a positive linear combination of $x^2$ and $1$, hence Gegenbauer-positive for all $D \ge 3$.
4. By Gasper's linearization theorem, the product of Gegenbauer-positive polynomials for $\alpha \ge 0$ ($D \ge 3$) is Gegenbauer-positive. $\blacksquare$

#### Exact Unitarity Bounds & Critical Dimension of $f_{\text{sat1}}(\epsilon)$
- **Lower bound (exact):** At $(n=2, J=0)$, $\rho_{2,0}^{(D)}(\epsilon) = \frac{3 + 2(D-2)\epsilon}{12(D-1)} \ge 0 \iff \epsilon \ge -\frac{3}{2(D-2)}$ (Witnesses **W05**, **W06**). Numerically verified up to $n = 35$ that no higher $(n, J)$ tightens this lower bound in $D = 4, 5, 6, 10$!
- **Upper bound (exact):** On the leading Regge trajectory $(n, J=2n-2)$, $\rho_{n,2n-2}^{(D)}(\epsilon) = \rho_{n,2n-2}^{\text{VS}}(D)\left(1 - \epsilon \frac{n}{n+1}\right)$, which becomes strictly negative for all $n > \frac{1}{\epsilon - 1}$ whenever $\epsilon > 1$ in **every** dimension $D \ge 4$ (Witness **W07** at $\epsilon = 3/2, n=3, J=4$).
- **Exact scalar critical dimension at $\epsilon = 1$:** At $(n=3, J=0)$,
  $$\rho_{3,0}^{(D)}(\epsilon=1) = -\frac{23 D^2 - 198 D - 464}{2304(D-1)(D+1)},$$
  whose positive root is $D_* \approx 10.525$. Hence $f_{\text{VS}} + f^{(1)}$ is unitary in $D \le 10$ and **fails at $D = 11$** with $\rho_{3,0}^{(11)} = -\frac{47}{92160} < 0$ (Witness **W04**)!
- **Exact symbolic Wilson coefficients of $f^{(1)}$:** $g_0^{(1)} = -1$, $g_2^{(1)} = -\frac{1}{2}$, $g_3^{(1)} = 1 - 2\zeta(3)$, $g_4^{(1)} = -\frac{1}{4}$, $g_5^{(1)} = 1 - \zeta(3) - \zeta(5)$, $g_6^{(1)} = -\frac{1}{8}$, ${g'_6}^{(1)} = -2\zeta(3)^2 + 2\zeta(3) - 1$.
- **Second satellite $f_{\text{VS}} + \epsilon_2 f^{(2)}$ (Family C2):** Numerically verified up to $n = 25$ to have tight unitary windows:
  - $D = 4$: $\epsilon_2 \in [-0.26820, \, 0.54545]$
  - $D = 6$: $\epsilon_2 \in [-0.08478, \, 0.21324]$
  - $D = 10$: $\epsilon_2 \in [-0.02506, \, 0.02722]$ (Witness **W08** at $\epsilon_2 = -1/10$).

---

### 2.2 Family A — Hypergeometric / Cheung–Remmen–Geiser–Lindwasser Deformations

1. **Family A1 (Open-String Cheung–Remmen ${}_3F_2$):**
   $$A_{\text{CR}}^{\text{open}}(s,t; r) = -\frac{\Gamma(-s)\Gamma(-t)}{\Gamma(1-s-t)} \, {}_3F_2\left(\begin{matrix} -s, -t, 1 \\ 1-s-t, 1+r \end{matrix}; 1\right) = -\sum_{k=0}^\infty \frac{1}{(1+r)_k} \frac{\Gamma(k-s)\Gamma(k-t)}{\Gamma(1+k-s-t)}.$$
   - In $D = 10$, exact symbolic decomposition at $(n=3, J=0)$ yields:
     $$\rho_{3,0}^{\text{CR, open}}(D=10, r) = -\frac{r(r-3)}{2(r+1)(r+2)(r+3)},$$
     ruling out **all $r > 3$** (Witness **W09** at $r=4$: $-\frac{1}{105}$). At $n=4, J=0$, $r=2$ also fails with $-\frac{1}{540}$ (Witness **W10**). In $D = 4, 6$, it remains positive for all $r > 0$ tested ($n \le 15$).
2. **Family A2 & A3 (Closed-String Hypergeometric Virasoro–Shapiro):**
   $$f_{\text{HVS}}^{(p)}(s,t; r, \eta) := \sum_{k=0}^\infty \frac{\eta^k}{\big((1+r)_k\big)^p} f^{(k)}(s,t) \qquad (p \in \{1, 2\}, \; \eta \in \{+1, -1\}).$$
   Every member is **exact $S_3$-crossing symmetric**, preserves the **exact local graviton pole** $1/(stu)$, has **finite-sum polynomial residues** at $s = n$, and obeys the **exact superconvergent Regge bound** $O(s^{2t-2})$.
   - **$\eta = -1$:** Fails in $D = 10$ already at $(n=2, J=0)$ for $0 \le r < 5.149$ (Witness **W11**: $r=1 \implies -\frac{95}{1296}$).
   - **$\eta = +1, p = 1$ (HVS):** Unitary in $D = 4$ for all $r \ge 0$ ($n \le 20$); in $D = 10$, fails at $(n=5, J=0)$ for $0 \le r \lesssim 3.85$ (Witness **W12**: $r=1 \implies -\frac{2170243189}{6725182464000}$), and passes for $r \ge 4.0$ ($n \le 20$).
   - **$\eta = +1, p = 2$ (HVS-sq):** Unitary in $D = 4$ for all $r \ge 0$; in $D = 10$, fails at $(n=4, J=0)$ for $0 \le r \lesssim 0.73$ (Witness **W13**: $r=0 \implies -\frac{1141969}{1494484992}$), and passes for $r \ge 0.8$ ($n \le 20$).
3. **Family A4 (Obstructions for Naive Constructions):**
   - **Naive KLT double copy** $\frac{\sin(\pi t)}{\pi} A_{\text{CR}}(s,t; r) A_{\text{CR}}(t,u; r)$ breaks $S_3$ crossing symmetry at finite $r$ (at $r=2, s=-0.13, t=-0.29$: $63.109 \neq 64.726 \neq 60.609$), because KLT monodromy is broken for $r < \infty$.
   - **Naive denominator shift** $-\frac{\Gamma(-s)\Gamma(-t)\Gamma(-u)}{\Gamma(1+\delta+s)\Gamma(1+\delta+t)\Gamma(1+\delta+u)}$ ($\delta \neq 0$) produces a non-local $t$-dependent graviton residue $\propto \frac{\Gamma(1-t)\Gamma(1+t)}{\Gamma(1+\delta+t)\Gamma(1+\delta-t)}$ at $s = 0$.

---

### 2.3 Family B — $q$-Deformed / Coon-Type Amplitudes ($m_n^2 = [n]_q = \frac{1-q^n}{1-q}$, $0 < q < 1$)

1. **Family B1 (Closed-String Symmetrized Coon Double-Copy):**
   $$R_n^{\text{B1}}(t; q) = \frac{(-1)^{n-1}}{([n]_q!)^2} \prod_{j=1}^{n-1} (q^j t + [j]_q)(q^j u + [j]_q)\Big|_{u = -[n]_q - t}.$$
   - **Exact $n = 2, J = 0$ formula:** $\rho_{2,0}^{\text{B1}}(D, q) = \frac{q^2(1+q)^2 - (D-1)(1-q)^2(2+q)^2}{4(D-1)(1+q)^2}$, which is negative for $0 < q < \frac{\sqrt{7}-1}{2} \approx 0.8229$ in $D=10$ (Witness **W14**: $q=1/2 \implies -\frac{1}{6}$) and for $0 < q < 0.7229$ even in $D = 4$ (Witness **W15**: $q=1/2 \implies -\frac{11}{72}$).
   - **Universal No-Go for ALL $0 < q < 1$ in EVERY $D \ge 3$:** In the forward limit $x = 1$ ($t = 0$), $R_n^{\text{B1}}(x=1; q) = \frac{1}{([n]_q!)^2} \prod_{j=1}^{n-1} [j]_q(q^j[n]_q - [j]_q)$. For any $0 < q < 1$, choosing $j$ with $q^j < 1/2$ makes the $j$-th factor strictly negative for all $n > j$, so $R_n^{\text{B1}}(1; q) = \sum_J \rho_{n,J}^{\text{B1}}$ alternates sign and is strictly negative for infinitely many $n$, forcing ghosts in every $D \ge 3$!
2. **Family B2 (Closed-String Symmetric-Root Logarithmic Coon):**
   $$R_n^{\text{B2}}(t; q) = \frac{1}{([n]_q!)^2} \prod_{j=1}^{n-1} (t + [j]_q)(t + [n]_q - [j]_q).$$
   - **Exact $n = 2, J = 0$ formula:** $\rho_{2,0}^{\text{B2}}(D, q) = \frac{(1+q)^2 - (D-1)(1-q)^2}{4(D-1)(1+q)^2}$. In $D = 10$, this simplifies cleanly to $-\frac{(q-2)(2q-1)}{9(q+1)^2} < 0$ for all $0 < q < \frac{1}{2}$ (Witness **W16**: $q=1/3 \implies -\frac{5}{144}$).
   - At $q = 1/2$, $D=10$ fails at $n=3, J=0$ (Witness **W17**: $-\frac{271}{174636}$); at $q = 0.75$ at $n=4$; at $q = 0.85$ at $n=6$; at $q = 0.9$ at $n=23, J=0$.
   - **Accumulation-point mechanism:** As $n \to \infty$, $[j]_q/[n]_q \to 1$ for $1 \ll j \le n-1$, driving factors toward $(x^2 - 1)$ and forcing $J = 0$ ghosts for **every** $0 < q < 1$ in every $D \ge 4$.
3. **Family B3 (Open-String Coon — Infinitesimal $q$-Deformation No-Go in $D = 10$):**
   At $(n = 3, J = 0, D = 10)$, the exact rational Gegenbauer coefficient is:
   $$\rho_{3,0}^{\text{Coon, open}}(D=10, q) = \frac{(q - 1)(5q^6 + 15q^5 + 30q^4 + 22q^3 - 27q - 18)}{18(q + 1)(q^2 + q + 1)}.$$
   Because the degree-6 factor is positive on $(q_*, 1]$ ($q_* \approx 0.8710705$) and $(q - 1) < 0$, **every** $q \in (0.87107, 1)$ is immediately ruled out at level $n = 3, J = 0$ (Witnesses **W18** at $q = 9/10$ and **W19** at $q = 19/20$). Any infinitesimal $q$-deformation of the 10D open superstring is non-unitary!
4. **Naive $\Gamma_q$ replacement:** $-\frac{\Gamma_q(-s)\Gamma_q(-t)\Gamma_q(-u)}{\Gamma_q(1+s)\Gamma_q(1+t)\Gamma_q(1+u)}$ has complex poles off the real axis ($s = n + \frac{2\pi i k}{\ln q}$) and exponential-in-$t$ residues $\propto \prod [t+k]_q^2$ (infinite spin at $s = 1$, non-local).

---

### 2.4 Family D — EFT Space Coordinates, Superconvergence Caveat, and Extremal Benchmarks

**Critical Superconvergence Caveat:** Because $|f(s,t)| = o(s^{-2})$ at fixed $t < 0$, the $-2$-th dispersion relation $B_{-2}(t) = \frac{2(8\pi G)}{-t} = \langle (2m^2 + t) P_J^{(D)}(1+2t/m^2) \rangle$ has zero arc at infinity:
- **No non-trivial decoupled ($G_N = 0$) superconvergent amplitude exists!** Setting $8\pi G = 0$ forces $\sum \rho_{n,J} m_n^2 = 0 \implies \rho_{n,J} \equiv 0$.
- Consequently, $g_0$ has a **finite upper bound** in units of $8\pi G / M^6$ (for $D \ge 5$), while its lower bound is $0^+$ (approached by rescaled Virasoro–Shapiro $f_{\text{VS}}^{(M)}(s,t) = \frac{1}{M^6} f_{\text{VS}}(s/M^2, t/M^2)$ as $M \to \infty$).
- By contrast, the **1-loop massive supermultiplet box integral** $f_{\text{box}}^{(D)}(s,t) = I_{\text{box}}^{(D)}(s,t) + I_{\text{box}}^{(D)}(t,u) + I_{\text{box}}^{(D)}(u,s)$ ($m = 1/2$, threshold $M = 2m = 1$) has $G_N = 0$ and decays only as $O(s^{-1} \ln s)$ at fixed $t < 0$. It therefore obeys $B_0$ (gravity-independent ratio bounds $g_k/g_0$), **not** $B_{-2}$ superconvergence, and serves as the exact field-theory reference point in projective $(g_2/g_0, g_3/g_0, g_4/g_0)$ plots.

| Model | Family | $D_{\max}$ | $g_0$ | $g_2$ | $g_3$ | $g_4$ | $g_2/g_0$ | $g_3/g_0$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Virasoro–Shapiro ($M_s=1$)** | Benchmark | 10 | 2.40411 | 1.03693 | 2.88988 | 0.50417 | 0.43131 | 1.20206 |
| Rescaled VS ($M_s = 1.25$) | Benchmark | 10 | 0.63022 | 0.11134 | 0.19859 | 0.02217 | 0.17667 | 0.31511 |
| Satellite C1 ($\epsilon = -3/4$) | C1 ($k=1$) | 4 | **3.15411** | 1.41193 | 3.94297 | 0.69167 | 0.44765 | 1.25010 |
| Satellite C1 ($\epsilon = -3/8$) | C1 ($k=1$) | 6 | **2.77911** | 1.22443 | 3.41642 | 0.59792 | 0.44058 | 1.22932 |
| Satellite C1 ($\epsilon = -3/16$) | C1 ($k=1$) | 10 | **2.59161** | 1.13068 | 3.15315 | 0.55105 | 0.43628 | 1.21668 |
| Satellite C1 ($\epsilon = +1/2$) | C1 ($k=1$) | 10 | 1.90411 | 0.78693 | 2.18782 | 0.37917 | 0.41328 | 1.14900 |
| **Satellite C1 ($\epsilon = +1$, proven)** | C1 ($k=1$) | **10** | **1.40411** | 0.53693 | 1.48577 | 0.25417 | 0.38240 | 1.05815 |
| Multi-satellite ($\epsilon_1=1, \epsilon_2=1/2$) | C3 | 4 | 1.34161 | 0.52912 | 1.46832 | 0.25320 | 0.39439 | 1.09445 |
| Closed HVS ($r=0$, $p=1$) | A2 | 4 | 1.33472 | 0.52875 | 1.46756 | 0.25318 | 0.39615 | 1.09953 |
| Closed HVS ($r=4$, $p=1$) | A2 | 10 | 2.19976 | 0.93640 | 2.60787 | 0.45411 | 0.42568 | 1.18553 |
| Closed HVS-sq ($r=1$, $p=2$) | A3 | 10 | 2.15058 | 0.91149 | 2.53788 | 0.44162 | 0.42384 | 1.18009 |
| 1-Loop Massive Box ($D=4$, $g_0=1$) | D (Box) | 4 | 1.00000 | 0.13333 | 0.25397 | 0.03386 | 2/15 | 16/63 |
| 1-Loop Massive Box ($D=5$, $g_0=1$) | D (Box) | 5 | 1.00000 | 0.08333 | 0.13889 | 0.01667 | 1/12 | 5/36 |
| 1-Loop Massive Box ($D=6$, $g_0=1$) | D (Box) | 6 | 1.00000 | 0.04444 | 0.06349 | 0.00677 | 2/45 | 4/63 |
| Pure Spin-0 Atom ($m=1$, non-crossing) | D (Atom) | any | 1.00000 | 0.50000 | 1.50000 | 0.25000 | 1/2 | 3/2 |
| $X_1$-Balanced Spin-(0,2) ($m=1$) | D (Atom) | any | 1.00000 | 0.50000 | 1.00000 | 0.25000 | 1/2 | 1 |

All unitary models satisfy $g_0 > 0$, $0 < g_2/g_0 < 1/2$, and Cauchy–Schwarz $g_2^2 \le g_0 g_4$ (verified automatically by assertion in `deformations.py`).

---

## 3. Lean 4 Formalization Blueprint (19 Exact Rational Witnesses)

Every witness in [`results/track2_nogo_witnesses.json`](./track2_nogo_witnesses.json) stores the exact polynomial $R_n(x) \in \mathbb{Q}[x]$ and the full rational Gegenbauer decomposition $\{\rho_{n,J'}^{(D)}\}$, guaranteed to satisfy $\sum_{J'} \rho_{n,J'}^{(D)} P_{J'}^{(D)}(x) = R_n(x)$ identically as polynomials over $\mathbb{Q}$. The highest-impact, lowest-degree witnesses for immediate zero-`sorry` Lean 4 formalization in `GravBootstrap/NoGo.lean` are:

| ID | Family / Theorem | $(D, n, J)$ | Deg | Exact Rational $\rho_{n,J}^{(D)} < 0$ |
| :--- | :--- | :---: | :---: | :---: |
| **W01** | Open Superstring $D \le 10$ Critical Dim | $(11, 3, 0)$ | 2 | $-\frac{1}{240}$ |
| **W05** | Satellite C1 Lower Bound in $D=10$ ($\epsilon = -1/4$) | $(10, 2, 0)$ | 2 | $-\frac{1}{108}$ |
| **W06** | Satellite C1 Lower Bound in $D=4$ ($\epsilon = -1$) | $(4, 2, 0)$ | 2 | $-\frac{1}{36}$ |
| **W14** | Closed Coon B1 No-Go in $D=10$ ($q = 1/2$) | $(10, 2, 0)$ | 2 | $-\frac{1}{6}$ |
| **W15** | Closed Coon B1 No-Go in $D=4$ ($q = 1/2$) | $(4, 2, 0)$ | 2 | $-\frac{11}{72}$ |
| **W16** | Closed Coon B2 No-Go in $D=10$ ($q = 1/3$) | $(10, 2, 0)$ | 2 | $-\frac{5}{144}$ |
| **W09** | Open Cheung–Remmen $D=10$ No-Go ($r = 4$) | $(10, 3, 0)$ | 2 | $-\frac{1}{105}$ |
| **W11** | Closed HVS ($\eta=-1$) $D=10$ No-Go ($r = 1$) | $(10, 2, 0)$ | 2 | $-\frac{95}{1296}$ |
| **W18** | Open Coon Infinitesimal $D=10$ No-Go ($q = 9/10$) | $(10, 3, 0)$ | 2 | $-\frac{109679}{20596000}$ |
| **W04** | Satellite C1 ($\epsilon=1$) Exact $D \le 10$ Critical Dim | $(11, 3, 0)$ | 4 | $-\frac{47}{92160}$ |
| **W07** | Satellite C1 Upper Bound ($\epsilon = 3/2$, all $D$) | $(10, 3, 4)$ | 4 | $-\frac{45}{4576}$ |
| **W03** | Closed VS Scalar Critical Dim ($D = 25$) | $(25, 3, 2)$ | 4 | $-\frac{23}{21504}$ |
| **W02** | Closed VS Scalar Critical Dim ($D = 24$, sharpest) | $(24, 4, 4)$ | 6 | $-\frac{88}{62775}$ |

The remaining 6 witnesses (**W08, W10, W12, W13, W17, W19**) provide deeper coverage across $k=2$ satellites, $r=2$ Open CR, positive-$\eta$ Closed HVS/HVS-sq in $D=10$, B2 at $q=1/2$, and Open Coon at $q=19/20$.

---

## 4. Verification Summary

- Executed `/Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/python/.venv/bin/python python/track2/deformations.py`: **exit code 0**, all assertions passed.
- Verified zero file collisions outside owned paths (`python/track2/`, `results/track2_*.json`, `results/audit_track2.md`).
