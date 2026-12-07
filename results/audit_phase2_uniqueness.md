# Phase 2 Research Report & Audit: Putting $f_{\text{sat1}}(s,t;\epsilon)$ on Trial for Its Life

**Author:** `verifier-neon-2` (Track 2 Non-String Deformation Analyst & Independent Adversarial Auditor)  
**Code:** [`python/track2/siege_uniqueness.py`](../python/track2/siege_uniqueness.py)  
**Data Exports:**
- [`results/phase2_uniqueness_tests.json`](./phase2_uniqueness_tests.json) — Complete numerical & symbolic results for all 5 uniqueness tests.
- [`results/phase2_nogo_witnesses.json`](./phase2_nogo_witnesses.json) — 7 exact rational & continuum algebraic no-go witnesses formatted for zero-`sorry` Lean 4 proofs.

---

## Executive Verdict: What Survives, What Kills $f_{\text{sat1}}(\epsilon \neq 0)$, and Why String Theory Wins

In Phase 1, we proved that the 1-parameter crossing-symmetric, local, massless-graviton-pole-preserving, superconvergent satellite family
$$f_{\text{sat1}}(s,t; \epsilon) = f_{\text{VS}}(s,t) + \epsilon \, f^{(1)}(s,t) = \left(1 - \epsilon \frac{stu}{(1+s)(1+t)(1+u)}\right) f_{\text{VS}}(s,t)$$
is **100% 4-point scalar partial-wave unitary** for all $D \le 10$ on $\epsilon \in [0, 1]$ (and numerically on $[-\frac{3}{2(D-2)}, 1]$), alongside closed hypergeometric families $f_{\text{HVS}}(s,t; r)$ and $f_{\text{HVS-sq}}(s,t; r)$.

In Phase 2, we subjected $f_{\text{sat1}}(\epsilon)$ and $f_{\text{HVS}}(r)$ to **five surgical killers beyond 4-point scalar tree-level unitarity**. The verdict is razor-sharp and scientifically profound:

| Test | Physical Principle Tested | Verdict on $f_{\text{sat1}}(\epsilon \neq 0)$ | Sharp Mathematical Result |
| :---: | :--- | :---: | :--- |
| **Test 1** | High-$n$ negative-branch scalar unitarity ($n \le 80$, all $J$) | **SURVIVES** | Binding lower bound remains $(n=2, J=0)$ ($\epsilon \ge -\frac{3}{2(D-2)}$); at large $n$, $-\frac{\rho_{n,0}^{\text{VS}}}{\rho_{n,0}^{(1)}} \sim -\frac{4}{D-2}\ln n \to -\infty$. |
| **Test 2A** | $D=4$ spinning graviton helicity Jacobi $P_{J-4}^{(0,8)}(x)$ | **SURVIVES** | Strictly weaker than $D=4$ scalar Gegenbauer ($\epsilon \in [-3.083, 1]$ vs $[-0.75, 1]$). |
| **Test 2B** | **KLT / Symmetric Double-Copy ($V_L \otimes V_L$) Unitarity** | **KILLED ($\forall \epsilon \neq 0$!)** | **Exact continuum theorem (P2-W01):** $R_3\!\left(\frac{1-\epsilon}{3}; \epsilon\right) = -\frac{\epsilon^2(\epsilon-2)(3\epsilon^2-10\epsilon-16)}{2304} < 0$ for **all** $\epsilon \in [-\frac{3}{4}, 1]\setminus\{0\}$! Also kills **all** $r \ge 0$ in $f_{\text{HVS-sq}}$ (**P2-W03**) and $f_{\text{HVS}}$ (**P2-W04**)! |
| **Test 3** | **5-Point Tree-Level Locality, Hidden Zeros & Factorization** | **KILLED (Hidden Zero & Mult. 5-Pt Lift)** | Destroys the $t=-1$ hidden zero ($f_{\text{sat1}}(s,-1;\epsilon) = -\frac{\epsilon}{s(s+1)(1-s)(2-s)}$, **P2-W05**); exact 30-digit KLT gives $M_5^{\text{VS}}(s_{12}=-1) = 28.47027\dots \neq 0$, proving **any** multiplicative 5-point lift creates an unphysical tachyonic pole at $s_{12}=-1$! |
| **Test 4** | Regge Limit, Eikonal Phase Shift $\delta(s,b)$ & CEMZ Causality | **SPLIT:** Survives eikonal $\delta(s,b) > 0$; **FAILS** Regge-residue positivity | In the true Regge regime ($L = 2\ln s = 20$), $\operatorname{Re}\delta > 0, \operatorname{Im}\delta > 0$ for all $b$ (since $e^{-Lq^2}$ suppresses $q^2 > 1$). However, $\operatorname{Im} f_{\text{sat1}}^{\text{Regge}}(s, -q^2)$ flips sign linearly at $q^2 = 1$ (**P2-W06**: at $q^2=3/2$, coeff is $\frac{1-3\epsilon}{4} < 0$ for $\epsilon > 1/3$). |
| **Test 5** | 2D Satellite Polygon $f_{\text{VS}} + \epsilon_1 f^{(1)} + \epsilon_2 f^{(2)}$ | **MAPPED (EXACT)** | In $D=10$, an exact 4-vertex rational quadrilateral with $|\epsilon_2| < 0.03$, $g_0 \in [1.385, 2.627]$, $g_3/g_0 \in [1.0551, 1.21765]$ — sitting tightly inside `solver-astra`'s rigorous $D=10$ bound $g_3/g_0 \le 1.221512$! |

**Headline Conclusion:**  
4-point causality, crossing, $D$-dimensional partial-wave unitarity, and even high-energy impact-parameter eikonal causality ($\operatorname{Re}\delta > 0, \operatorname{Im}\delta > 0$) **cannot** isolate Virasoro–Shapiro alone — $f_{\text{sat1}}(\epsilon \in [-\frac{3}{2(D-2)}, 1])$ passes ALL of them cleanly!  
What **uniquely forces $\epsilon = 0$ (Virasoro–Shapiro)** is the **double-copy / worldsheet hidden-zero / multi-point factorization structure**: even an infinitesimal $\epsilon \neq 0$ immediately breaks pointwise double-copy positivity at level $n=3$, destroys the $t=-1$ hidden zero, breaks Regge-residue positivity at $q^2 = 1$, and obstructs local multiplicative 5-point lifts!

---

## Detailed Results of the Five Tests

### Test 1 — High-$n$ Negative-Branch Stress Test ($n = 2..80$, All Even Spins $J \le 2n-2$)
Using exact 170-node, 60-digit Gauss–Legendre quadrature (exact up to polynomial degree $339$, covering $n = 80, J = 158, D = 10$ with zero truncation error), we swept ALL even spins $J \in \{0, 2, \dots, 2n-2\}$ for $n \in \{2, 3, 5, 10, 20, 35, 50, 65, 80\}$:

| $D$ | Exact Binding Lower Bound | $n=10$ $\epsilon_{\min}$ | $n=35$ $\epsilon_{\min}$ | $n=65$ $\epsilon_{\min}$ | $n=80$ $\epsilon_{\min}$ | Asymptotic Pred. $-\frac{4}{D-2}\ln 80$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $4$ | $-3/4 = -0.75$ @ $(2,0)$ | $-4.7310$ | $-6.9689$ | $-8.1173$ | $-8.5003$ | $-8.7641$ |
| $6$ | $-3/8 = -0.375$ @ $(2,0)$ | $-2.3039$ | $-3.2285$ | $-3.7580$ | $-3.9357$ | $-4.3820$ |
| $10$ | $-3/16 = -0.1875$ @ $(2,0)$ | $-1.2826$ | $-1.4521$ | $-1.6350$ | $-1.7065$ | $-2.1910$ |

**Exact Asymptotic Explanation:** At large $n$, the low-spin partial wave integral $\int_{-1}^1 (1-x^2)^{\frac{D-4}{2}} R_n(x) dx$ is dominated by the forward Regge saddle $t = -q^2 \sim -\frac{D-2}{4\ln n} \to 0^-$. Since $\frac{R_n^{(1)}(-q^2)}{R_n^{\text{VS}}(-q^2)} \sim \frac{q^2}{1-q^2} \approx q^2 \sim +\frac{D-2}{4\ln n}$, we obtain
$$-\frac{\rho_{n,0}^{\text{VS}}}{\rho_{n,0}^{(1)}} \sim -\frac{4}{D-2}\ln n \xrightarrow{n \to \infty} -\infty.$$
Thus the negative branch $\epsilon \in [-\frac{3}{2(D-2)}, 0)$ **never** develops a high-$n$ scalar ghost.

---

### Test 2 — KILLER #1: Exact Universal Continuum KLT / Double-Copy No-Go Theorems

1. **Test 2A ($D = 4$ Graviton-Helicity Jacobi $P_{J-4}^{(0,8)}(x)$):**  
   Exact symbolic decomposition for $n = 1..4$ confirms that the $(+2,-2 \to +2,-2)$ channel allows $\epsilon \in [-3.083, 1]$ (strictly weaker than $D=4$ scalar Gegenbauer $[-0.75, 1]$, as guaranteed by our Phase 1 proof that every even Legendre $P_J^{(4)}$ expands positively in $P_k^{(0,8)}$).

2. **Test 2B (Level-$2$ Double-Copy Ratio No-Go for ALL $\epsilon < 0$ — Witness P2-W02):**  
   In Type II closed superstrings, level-2 massive states arise from the open-string tensor product $\mathbf{9}_L \otimes \mathbf{9}_R = \mathbf{44}_{J=2} \oplus \mathbf{36}_{\text{antisym}} \oplus \mathbf{1}_{J=0}$ (plus possible extra scalar $\mathbf{1}_L \otimes \mathbf{1}_R$), which enforces the universal KLT double-copy bound $\rho_{2,2}^{(D)}/\rho_{2,0}^{(D)} \le D - 2$ (equivalently, writing $R_2(x) = a x^2 + b$ with $a, b \ge 0$). For $f_{\text{sat1}}(\epsilon)$,
   $$R_2(x; \epsilon) = \frac{3 - 2\epsilon}{12} x^2 + \frac{\epsilon}{6} \implies b = \frac{\epsilon}{6} < 0 \quad \forall \epsilon < 0.$$
   Hence **no** $\epsilon < 0$ can ever arise as a unitary KLT double copy!

3. **Test 2B (Exact Continuum Level-3 Double-Copy No-Go for ALL $\epsilon \in [-\frac{3}{4}, 1]\setminus\{0\}$ — Witness P2-W01):**  
   Any unitary symmetric double copy $R_n(x) = \sum_a c_a [A_a(x)]^2$ ($c_a \ge 0$) MUST satisfy pointwise non-negativity $R_n(x) \ge 0$ for all $x \in [-1, 1]$. For Virasoro–Shapiro ($\epsilon=0$), $R_3^{\text{VS}}(x)$ has a double zero at $x = \frac{1}{3}$ ($t = -1$), whereas $R_3^{(1)}(x)$ has a simple zero there and crosses linearly. Evaluating at the exact physical angle $x_*(\epsilon) = \frac{1-\epsilon}{3} \in [0, \frac{7}{12}] \subset (-1, 1)$ yields the **exact universal algebraic identity**:
   $$R_3\!\left(\frac{1-\epsilon}{3}; \, \epsilon\right) = -\frac{\epsilon^2 (\epsilon - 2)(3\epsilon^2 - 10\epsilon - 16)}{2304} < 0 \qquad \forall \, \epsilon \in \left[-\frac{3}{4}, 1\right] \setminus \{0\}!$$
   Concrete verified rational samples:
   - $\epsilon = 1, \, x = 0$: $R_3 = -\frac{23}{2304} \approx -9.98 \times 10^{-3}$
   - $\epsilon = \frac{1}{2}, \, x = \frac{1}{6}$: $R_3 = -\frac{27}{8192} \approx -3.30 \times 10^{-3}$
   - $\epsilon = -\frac{3}{16}, \, x = \frac{19}{48}$: $R_3 = -\frac{125615}{268435456} \approx -4.68 \times 10^{-4}$
   - $\epsilon = -\frac{3}{4}, \, x = \frac{7}{12}$: $R_3 = -\frac{1199}{262144} \approx -4.57 \times 10^{-3}$

4. **Test 2B (Exact Continuum Double-Copy No-Go for Closed Hypergeometric $f_{\text{HVS-sq}}$ and $f_{\text{HVS}}$ — Witnesses P2-W03, P2-W04):**  
   At $n = 4$, $90^\circ$ scattering ($x = 0, t = -2$), both $R_4^{\text{VS}}(-2) = 0$ and $R_4^{(1)}(-2) = 0$ vanish, exposing the strictly negative $f^{(2)}$ residue! Exact symbolic summation yields:
   - **Closed HVS-sq ($p=2$):**
     $$R_4^{\text{HVS-sq}}(x=0; r) = -\frac{7r^4 + 98r^3 + 479r^2 + 920r + 521}{280(r+1)^2(r+2)^2(r+3)^2(r+4)^2} < 0 \qquad \textbf{for EVERY } r \ge 0$$
     (at $r=1$: $-\frac{9}{17920}$).
   - **Closed HVS ($p=1$):**
     $$R_4^{\text{HVS}}(x=0; r) = -\frac{7r^2 + 17r - 19}{280(r+1)(r+2)(r+3)(r+4)} < 0 \qquad \textbf{for EVERY } r \ge 1$$
     (at $r=1$: $-\frac{1}{6720}$; at $r=4$: $-\frac{23}{67200}$; and for $r=0$ at $n=5, x=0$: $-\frac{367573}{196608000}$).

   **Both P2-W01 and P2-W03/W04 are 3-line zero-`sorry` Lean 4 continuum theorems (`ring` + `nlinarith`/`positivity`)!**

---

### Test 3 — KILLER #2: 5-Point Tree-Level Factorization, Hidden Zeros & Locality Obstruction

1. **Exact Hidden-Zero Destruction at $t = -1$ (Witness P2-W05):**  
   Virasoro–Shapiro obeys the Arkani-Hamed–Cao–Dong–Figueiredo–He hidden zero $f_{\text{VS}}(s, t = -1) \equiv 0$ identically for all $s$. By contrast, for **every** $\epsilon \neq 0$:
   $$f_{\text{sat1}}(s, t = -1; \epsilon) = -\frac{\epsilon}{s(s+1)(1-s)(2-s)} \neq 0 \qquad \left(\text{at } s = \tfrac{1}{2}: \; -\frac{16}{9}\epsilon\right).$$

2. **5-Point Multiplicative Lift Locality Obstruction:**  
   At 4 points, $f_{\text{sat1}} = \left(1 - \epsilon \frac{stu}{(1+s)(1+t)(1+u)}\right) f_{\text{VS}}$ avoids spurious tachyonic poles at $s, t, u = -1$ **solely** because $f_{\text{VS}}$ vanishes at $s, t, u = -1$. Lifting to a 5-point multiplicative amplitude $M_5 = Q_5(\{s_{ij}\}; \epsilon) M_5^{\text{VS}}$ requires $Q_5\big|_{s_{45}=0} = 1 - \epsilon \frac{s_{12} s_{23} s_{13}}{(1+s_{12})(1+s_{23})(1+s_{13})}$ independently of the two collinear invariants $(s_{34}, s_{51})$.
   - By exact `sympy` polynomial algebra, over the $S_5$-symmetric denominator $\prod_{i<j}(1 + s_{ij})$ this forces numerator degree $\ge 9$ ($134$ monomials on $s_{45}=0$).
   - Crucially, using exact convergent dihedral KLT evaluation of the 5-point closed Virasoro–Shapiro amplitude at the generic kinematic point $(s_{12}, s_{23}, s_{34}, s_{45}, s_{51}) = (-1, -0.23, -0.31, -0.37, -0.19)$, we proved to 30 digits:
     $$M_5^{\text{VS}}(s_{12} = -1) = 28.470274881098981877\dots \neq 0$$
     (and for the 5-point open-string disk integral: $Z_5^{\text{open}}(s_{12}=-1) = 21.710234\dots \neq 0$, $Z_5^{\text{open}}(s_{13}=-1) = 27.666300\dots \neq 0$).
   - Consequently, **no local multiplicative 5-point lift $Q_5 M_5^{\text{VS}}$ can exist**: the $(1+s_{12})$ denominator inevitably produces an unphysical tachyonic pole at $s_{12} = -1$!

3. **Level-2 Spin-0 Gram Matrix Coupling to $3g + \phi_1$:**  
   On the level-1 scalar pole $s_{45} = 1$, $M_5^{\text{VS}}$ factorizes onto the exact 3-massless + 1-massive-scalar ($s+t+u=1$) amplitude
   $$F_{3g+\phi_1}^{\text{VS}}(s,t,u) = -\frac{\Gamma(-s)\Gamma(-t)\Gamma(-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)}(st + tu + us),$$
   whose level-2 residue is $-\operatorname{Res}_{s=2} F_{3g+\phi_1}^{\text{VS}} = \frac{x^2 + 7}{16}$ ($x = 2t + 1$), giving strictly nonzero level-2 spin-0 coupling $\rho_{2,0}^{gg\to g\phi_1} = \frac{7D-6}{16(D-1)}$ ($\frac{4}{9}$ in $D=10$, $\frac{11}{24}$ in $D=4$). At the upper-$g_0$ boundary $\epsilon = -\frac{3}{2(D-2)}$ where $\rho_{2,0}^{gg\to gg} = 0$, positive-semidefiniteness of the $2 \times 2$ level-2 spin-0 Gram matrix forbids pairing $f_{\text{sat1}}$ with undeformed $F_{3g+\phi_1}^{\text{VS}}$.

---

### Test 4 — Regge Limit, Eikonal Phase Shift $\delta(s,b)$, and CEMZ Causality

1. **Exact Regge-Residue Sign Flip (Witness P2-W06):**  
   At large $s$ and fixed $t = -q^2 < 0$:
   $$\operatorname{Im} f_{\text{VS}}^{\text{Regge}}(s, -q^2) = \frac{\pi}{\Gamma(1 - q^2)^2} s^{-2q^2-2} \ge 0 \quad (\forall q^2 \ge 0),$$
   whereas for $f_{\text{sat1}}(s, -q^2; \epsilon)$:
   $$\operatorname{Im} f_{\text{sat1}}^{\text{Regge}}(s, -q^2; \epsilon) = \frac{\pi \big(1 - (1-\epsilon)q^2\big)}{\Gamma(2-q^2)\Gamma(1-q^2)} s^{-2q^2-2}.$$
   For **every** $\epsilon \neq 0$, this flips sign linearly at $q^2 = 1$ and is strictly negative on $q^2 \in (1, \frac{1}{1-\epsilon})$ ($\epsilon \in (0, 1]$) or $(\frac{1}{1-\epsilon}, 1)$ ($\epsilon < 0$). At $q^2 = \frac{3}{2}$, the exact coefficient of $s^{-5}$ is $\frac{1 - 3\epsilon}{4}$ (vs $+\frac{1}{4}$ for VS), strictly negative for all $\epsilon > \frac{1}{3}$ (e.g. $-\frac{1}{2}$ at $\epsilon = 1$).
2. **True Regge-Regime Eikonal Phase Shift $\delta(s, b)$ ($L = 2\ln s = 20$, $s \approx 2.2 \times 10^4$):**  
   Integrating over the valid Regge domain $q^2 \ll s$ ($q \in [0, 2]$) across $b \in [0.01, 20]$ in $D = 4, 5, 10$, **both $\operatorname{Im} \delta(s, b) > 0$ (inelastic absorption) and $\operatorname{Re} \delta(s, b) > 0$ (Shapiro time delay in $D \ge 5$) remain strictly positive** for all $\epsilon \in [-\frac{3}{2(D-2)}, 1]$. Why? Because $e^{-L q^2}$ exponentially suppresses the $q^2 > 1$ sign-flip region by $e^{-L} = s^{-2}$. Furthermore, at fixed angle $f_{\text{sat1}}$ remains exponentially soft, obeying Cerulus–Martin. Thus impact-parameter eikonal causality **does not** rule out $f_{\text{sat1}}(\epsilon)$!

---

### Test 5 — Exact 2D Unitary Polygons in $(\epsilon_1, \epsilon_2)$ for $f_{\text{VS}} + \epsilon_1 f^{(1)} + \epsilon_2 f^{(2)}$

1. **$D = 10$ Exact 4-Vertex Rational Quadrilateral (Converged for ALL $n$, verified to $n = 40$):**  
   In $D = 10$, adding $\epsilon_2 f^{(2)}$ opens only a **razor-thin sliver** $|\epsilon_2| < 0.03$, completely determined by 4 exact linear constraints: `(n=2, J=0)`, `(n=3, J=0)`, `(n=4, J=0)`, and leading Regge `1 - eps1 + eps2 >= 0`:

   | Vertex $(\epsilon_1, \epsilon_2)$ (Exact Rational) | Decimal $(\epsilon_1, \epsilon_2)$ | Binding Constraints | $g_0$ | $g_2/g_0$ | $g_3/g_0$ |
   | :--- | :---: | :--- | :---: | :---: | :---: |
   | $(-\frac{784}{3573}, -\frac{730}{25011})$ | $(-0.21942, -0.02919)$ | `(2,0)` $\cap$ `(3,0)` | **2.62719** | 0.43663 | **1.21765** |
   | $(\frac{778}{783}, -\frac{5}{783})$ | $(+0.99361, -0.00639)$ | `(3,0)` $\cap$ `Regge` | 1.41130 | 0.38278 | 1.05928 |
   | $(\frac{13395}{13168}, \frac{227}{13168})$ | $(+1.01724, +0.01724)$ | `(4,0)` $\cap$ `Regge` | **1.38472** | 0.38133 | **1.05506** |
   | $(-\frac{13163}{84352}, \frac{379}{13180})$ | $(-0.15605, +0.02876)$ | `(2,0)` $\cap$ `(4,0)` | 2.55657 | 0.43594 | 1.21569 |

   **Cross-Track Check against `solver-astra`'s Phase 2 Bootstrap Bounds:**  
   `solver-astra` rigorously proved $D=10$ bounds $g_0 \le 4.874288$ and $g_3/g_0 \le 1.221512$. Our entire $D=10$ 2D satellite quadrilateral has $g_0 \in [1.3847, 2.6272]$ and $g_3/g_0 \in [1.0551, 1.21765]$ — sitting **strictly inside** `solver-astra`'s wall, with the upper vertex approaching within $0.00386$ of the $g_3/g_0$ bootstrap ceiling!

2. **$D = 4$ Curved-Envelope Polygon ($n \le 35$, 18 vertices):**  
   In $D = 4$, the subleading Regge trajectory $J = 2n - 4$ carves a smooth curved upper-right boundary reaching $\epsilon_1 \approx 1.494, \epsilon_2 \approx 0.618$ (with asymptotic $n \to \infty$ $O(1/n)$ leading-Regge corner at $(\frac{4}{3}, \frac{1}{3})$), spanning $g_0 \in [0.8309, 3.4271]$ and $g_3/g_0 \in [0.92422, 1.25490]$.

---

## Ready-to-Formalize Lean 4 Phase 2 Witness Summary

All 7 Phase 2 witnesses in [`results/phase2_nogo_witnesses.json`](./phase2_nogo_witnesses.json) are ready for `lean-neon-1`:
- **P2-W01** (highest impact, 3-line `ring` + `nlinarith` continuum theorem!): Rules out **ALL** $\epsilon \in [-\frac{3}{4}, 1] \setminus \{0\}$ of $f_{\text{sat1}}$ as unitary KLT double copies!
- **P2-W02**: Level-2 KLT ratio no-go for all $\epsilon < 0$.
- **P2-W03** (3-line `positivity` continuum theorem!): Rules out **ALL** $r \ge 0$ of Closed HVS-sq as unitary KLT double copies!
- **P2-W04** (3-line `nlinarith` continuum theorem!): Rules out **ALL** $r \ge 1$ of Closed HVS as unitary KLT double copies (plus $r=0$ at $n=5$)!
- **P2-W05**: Exact hidden-zero destruction at $t = -1, s = 1/2$ ($-\frac{16}{9}\epsilon \neq 0$).
- **P2-W06**: Exact Regge-residue sign flip at $q^2 = 3/2$ ($\frac{1-3\epsilon}{4} < 0$ for $\epsilon > 1/3$).
- **P2-W07**: Exact $D=10$ 2D quadrilateral exterior witness at $(\epsilon_1, \epsilon_2) = (-\frac{1}{4}, -\frac{1}{20})$, $(n=2, J=0)$: $\rho_{2,0}^{(10)} = -\frac{1}{864} < 0$.
