# Phase 3 Audit Report — 5-Point Uniqueness Siege, $K=3$ Survivor Attack & $h_{\rm VS} = M_4(g,g,g,X_1)$

**Owner:** `verifier-neon-2`
**Verification script:** [phase3_5pt_siege.py](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/python/track2/phase3_5pt_siege.py) (exit code `0`, all assertions pass in `64.8s`)
**Data outputs:**
- [phase3_5pt_results.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase3_5pt_results.json)
- [phase3_lean_witnesses.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase3_lean_witnesses.json) (5 exact rational witnesses for `lean-neon-1`)

---

## Executive Summary

| Siege Target | Key Finding | Exact Status |
|---|---|---|
| **Audit Catch on `verify_siege.py:594`** | `W_residue(n)` omitted the factor $(1+n) = (1+s)|_{s=n}$, inflating Fable's $c$-windows in `uniqueness_siege.md` §7.3 by **$5\times$–$7\times$** and hiding the true leading-trajectory bound $c \le 1$. | **VERIFIED BUG CATCH** ($\text{err} < 10^{-21}$ against numerical residues at $n=2..6$) |
| **$f_{K3}(s,t;c)$ High-$n$ Unitarity ($n \le 80$)** | True all-$n$ windows: $D=4$: $[-\frac{133}{94}, 1]$ (asymptotic leading trajectory $c \le 1$ beats $(5,0)$ starting at $n=377$!); $D=5$: $[-\frac{7}{10}, \frac{3060134}{8341625}]$; $D=6$: $[-\frac{203}{680}, \frac{6902}{43825}]$; $D=10$: $[-\frac{20748}{642115}, \frac{41986}{2848375}]$. | **EXACT** (`Fraction` $n \le 18$ + exact 60-digit GL/Chebyshev-U $n \le 80$) |
| **$f_{K3}$ Smallest-$n$ Double-Copy Sign Change** | Strictly smallest level is **$n = 3$** (sharpening Theorem D's general bound $2B-1 = 7$!). Universal probe $x = \frac{1-c}{3}$ gives $R_3^{K3}(\frac{1-c}{3}; c) = -\frac{c^2(c-2)(c^2-7c-14)}{2880} < 0$ for all $c \in [-\frac{3}{2}, 1] \setminus \{0\}$. Plus fixed-angle kills at $n=4, x=0$ ($\frac{c}{56}$) and $n=5, x=\frac{1}{5}$ ($-\frac{c}{140}$). | **EXACT LEAN WITNESSES** (`P3_W01`, `P3_W02`) |
| **$f_{K3}$ & $K=2, 3$ Maximal-SUSY 6-pt Parabola** | All $\zeta(3)$ cancels identically: $g_3(f_{K3}) - \frac{1}{2}g_0(f_{K3})^2 = -\frac{c(c+502)}{93312}$. Kills **all** unitary $f_{K3}(c \ne 0)$ (and $c > 0$ lies strictly below the parabola $\Rightarrow$ excluded even as a multi-graviton mixture!). Conversely, **all 6 two-parameter pairs** in $K=2, 3$ possess 1D unitary curves strictly **on** $g_3 = \frac{1}{2}g_0^2$ passing through $f_{\rm VS}$. | **EXACT LEAN WITNESS** (`P3_W03`) + exact 6-pair table |
| **5-pt Open Superstring Siege (MSS Basis)** | Derived & verified all 5 exact rational $2\times 2$ shift matrices $\mathbf{T}_1 \dots \mathbf{T}_5 \in GL_2(\mathbb{Q}(s))$ to $< 10^{-40}$. Across all 4 shifted disk-integral boxes (up to 224 parameters, incl. signed shifts with $a_4 \ge 0$), $D_5$ symmetry + $s_{45}=0$ factorization collapses to **$\dim = 1$** (pure open superstring ONLY). | **EXACT $\mathbb{F}_p/\mathbb{Q}$ OBSTRUCTION** |
| **5-pt Scalar Veneziano $u$-Var Satellite** | Constructed explicit cyclic, local, Regge-bounded 5-pt deformation $Z_5 + \epsilon I[P_{\rm sat}]$ ($P_{\rm sat} = \sum_{\rm cyc} u_i u_{i+1} - 1$) with polynomial double residues at all $(m,n) \le 3$ lifting $B(-s,-t) + \epsilon B(1-s,1-t)$. Proved exact level-$(1,1)$ Cauchy–Schwarz obstruction at the extreme point $\epsilon = -\frac{1}{2}$ ($g_0^2 = 0$ vs scalar-scalar residue $= -2 \ne 0$). | **EXACT CONSTRUCTION + OBSTRUCTION** (`P3_W04`) |
| **5-pt Closed-String KLT Bilinear Siege ($L \ne R$)** | Proved the Universal KLT Shift Theorem across all 4 KLT orderings to $< 10^{-39}$. Across **all 4 non-symmetric, non-PSD KLT boxes** (up to $21 \times 21 = 441$ parameters, including signed shifts $a_i \in \{-1,0,1\}$ where $f_{\rm sat1}$ lives at 4 points!), **$S_5$ permutation symmetry ALONE** collapses every box to **$\dim = 1$** (pure $\mathcal{M}_5^{\rm VS}$ ONLY). | **EXACT $\mathbb{F}_p/\mathbb{Q}$ OBSTRUCTION** (fixed-tension KLT cohomology; consistent with `five_point.md` Thm 1!) |
| **$h_{\rm VS} = M_4(g,g,g,X_1)$ Extraction (`five_point.md` §4)** | Extracted $\operatorname{Res}_{s_{45}=1}\mathbf{G}^{\rm VS}(s)$ to $< 10^{-17}$: exact Rank-1 factorization onto $h_{\rm VS}(s,t,u) = -(st+tu+us)\frac{\Gamma(-s)\Gamma(-t)\Gamma(-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)}$ ($s+t+u=1$). Proved exact Theorem-B classification $\dim \mathcal{A}_K^{(h)} = \lfloor(K+2)^2/4\rfloor = 1,2,4,6,9,12,16$ ($K=0..6$). Computed exact level-2 mixed Gram couplings. | **EXACT EXTRACTION & CLASSIFICATION** (`P3_W05`) |

---

## Mission 1: Independent Siege on Fable's $K=3$ Hidden-Zero Survivor $f_{K3}(s,t; c)$

Recall from [uniqueness_siege.md](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/theory/uniqueness_siege.md) §7.3:
$$f_{K3}(s,t; c) = f_{\rm VS}(s,t) + c\, W(s,t),\qquad W(s,t) := (1+s)(1+t)(1+u)\, V_{2,4}(s,t) = -12\!\left(V_{2,4} - \frac{1}{20}V_{2,3} + \frac{1}{30}V_{3,4}\right),$$
where $V_{a,b}(s,t) = \prod_{x\in\{s,t,u\}}\frac{\Gamma(a-x)}{\Gamma(b+x)}$.

### 1A. Critical Audit Catch on `theory/verify/verify_siege.py:594`

Evaluating $W(s,t)$ at the pole $s = n \ge 2$ gives:
$$-\operatorname{Res}_{s=n} W(s,t) = \mathbf{(1 + n)}(1 + t)(1 - n - t)\, \frac{(-1)^{n-2}}{(n-2)!(n+3)!}\prod_{i=0}^{n-3}(4 - n - t + i)(4 + t + i).$$
In [verify_siege.py](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/theory/verify/verify_siege.py#L591-L595), `W_residue(n)` multiplied `residue_ab(2, 4, n)` only by $(1+t)(1+u)$ and **omitted the prefactor $(1+n)$**. We verified the true residue formula (including $(1+n)$) against direct 60-digit numerical limits $-\epsilon W(n+\epsilon, -0.37)$ for $n = 2, 3, 4, 5, 6$ with relative errors $< 3.6 \times 10^{-22}$.

Consequences of the omitted $(1+n)$ factor:
1. The claimed $c$-windows in `uniqueness_siege.md` §7.3 (`[-3.5, 2.2011]` in $D=5$, `[-0.19057, 0.08844]` in $D=10$) are **too wide by factors of $5\times$ to $7\times$** (exactly $1+n$ at the binding levels $n=4, 5, 6$, and in $D=10$ the lower-bound argmax shifts to $(n=6, J=0)$!).
2. Without $(1+n)$, the leading-trajectory ratio appeared to decay as $O(1/n)$, whereas the **true leading-trajectory ratio** is:
   $$\frac{\rho_{n, 2n-2}^W}{\rho_{n, 2n-2}^{\rm VS}} = -\frac{n(n-1)}{(n+2)(n+3)} \xrightarrow{n \to \infty} -1 \qquad\Longrightarrow\qquad \mathbf{c \le 1}\text{ in every dimension } D \ge 4!$$
   (In particular, Fable's $D=5$ upper endpoint $c = 2.2011$ actually turns the leading Regge trajectory negative!)

### 1B. Exact 50-Digit Wilson Coefficients of $W$ and $f_{K3}$

Cross-checked independently via $(1 - \frac{1}{2}\sigma_2 + \sigma_3)V_{2,4}$ and $-12(V_{2,4} - \frac{1}{20}V_{2,3} + \frac{1}{30}V_{3,4})$ (agreement $< 10^{-55}$):

| Coeff | Exact Closed Form for $W$ | 50-Digit Value of $W$ |
|---|---|---|
| $g_0^W$ | $\dfrac{1}{216}$ | `0.0046296296296296296296296296296296296296296296296296` |
| $g_2^W$ | $-\dfrac{23}{15552}$ | `-0.0014789094650205761316872427983539094650205761316872` |
| $g_3^W$ | $\dfrac{\zeta(3)}{108} - \dfrac{251}{46656}$ | `0.0057503554133432941377890707684530691874672942020554` |
| $g_4^W$ | $-\dfrac{335}{1119744}$ | `-0.00029917552583447645176040237768632830361225422953818` |
| $g_5^W$ | $\dfrac{\zeta(5)}{216} - \dfrac{23}{7776}\zeta(3) - \dfrac{1139}{1679616}$ | `0.00056699360395351088420615118949867954144959879502176` |

### 1C. True High-$n$ Unitarity Windows ($n = 1 \dots 80$, ALL Even Spins $J \le 2n-2$)

Computed via exact `Fraction` Gegenbauer projection ($n \le 18$) and exact 60-digit polynomial quadrature ($n \le 80$: 170-node Gauss–Legendre for even $D=4, 6, 10$; 170-node exact Gauss–Chebyshev-U for odd $D=5$, matching exact rationals to $< 10^{-50}$):

| $D$ | True Exact $c_{\min}$ (binding $(n,J)$) | True Exact $c_{\max}$ ($n \le 80$, binding) | True All-$n$ $c_{\max}$ | Fable Claimed (`uniqueness_siege.md`) | High-$n$ Ghost Above $n=36$? |
|---|---|---|---|---|---|
| **4** | $-\frac{133}{94} \approx -1.41489362$ at $(4,4)$ | $\frac{41657}{41000} \approx 1.01602439$ at $(5,0)$ | **$1$** (leading traj $J=2n-2$ beats $(5,0)$ at **$n \ge 377$**!) | *(not quoted)* | **YES** ($c \in (1, 1.016024]$ killed at $n \ge 377$!) |
| **5** | $-\frac{7}{10} = -0.70000000$ at $(4,0)$ | $\frac{3060134}{8341625} \approx 0.36685106$ at $(5,0)$ | $\frac{3060134}{8341625} \approx 0.36685106$ | $[-3.5,\ 2.2011]$ *(off by $5\times, 6\times$)* | No ($|\rho^W/\rho^{\rm VS}| \to 1 < 1.429$) |
| **6** | $-\frac{203}{680} \approx -0.29852941$ at $(4,0)$ | $\frac{6902}{43825} \approx 0.15749002$ at $(5,0)$ | $\frac{6902}{43825} \approx 0.15749002$ | *(not quoted)* | No |
| **10** | $-\frac{20748}{642115} \approx -0.03231197$ at $(6,0)$ | $\frac{41986}{2848375} \approx 0.01474033$ at $(5,0)$ | $\frac{41986}{2848375} \approx 0.01474033$ | $[-0.19057,\ 0.08844]$ *(off by $6\times$–$7\times$)* | No |

So $f_{K3}$ **does** remain a genuine two-sided 4-point unitary deformation with the $t=-1$ hidden zero, on the corrected windows above — and in $D=4$ the leading trajectory strictly sharpens $c_{\max}$ from $\frac{41657}{41000}$ down to $1$ starting at level $n = 377$.

### 1D. Smallest-$n$ Double-Copy Sign Change (Theorem D Sharpened from $n=7$ to $n=3$!)

- At $n=2$: $R_2^{K3}(x; c) = \frac{10-c}{40}x^2 \ge 0$ for all $c \le 10$ (**no** sign change).
- At **$n=3$** (the **strictly smallest** level, sharpening Theorem D's general $2B-1 = 7$ bound!):
  $$R_3^{K3}(t; c) = \frac{(t+1)(t+2)}{180}\Big[5(t+1)(t+2) - c(t-1)(t+4)\Big], \qquad t = \frac{3(x-1)}{2}.$$
  Evaluating at the **universal physical probe** $x = \frac{1-c}{3} \in (-1, 1)$ (identical in form to `P2_W01` for $f_{\rm sat1}$!) gives the exact identity (`P3_W01`):
  $$R_3^{K3}\!\left(\frac{1-c}{3};\, c\right) = -\frac{c^2(c-2)(c^2 - 7c - 14)}{2880} < 0 \qquad \forall\, c \in \left[-\frac{3}{2}, 1\right] \setminus \{0\}.$$
- **Parameter-free fixed-angle witnesses** (`P3_W02`, ruling out **all** real $c \ne 0$ without any interval bound!):
  - Level $n=4$, $x=0$ ($t=-2$): $R_4^{K3}(0; c) = \frac{c}{56} < 0$ for all $c < 0$.
  - Level $n=5$, $x=\frac{1}{5}$ ($t=-2$): $R_5^{K3}(\frac{1}{5}; c) = -\frac{c}{140} < 0$ for all $c > 0$.
  - Level $n=7$, $x=\frac{1}{7}$ ($t=-3$, Theorem D boundary): $R_7^W(-3) = 0$ with exact slope $\frac{dR_7^W}{dt}\big|_{t=-3} = \frac{1}{3150}$.

### 1E. Maximal-SUSY 6-Point Parabola Test ($g_3 = \frac{1}{2}g_0^2$) on $f_{K3}$ and $K=2, 3$

Because every $V_{a,b}$ satisfies $g_3(V_{a,b}) - 2\zeta(3)g_0(V_{a,b}) = -g_0(V_{a,b})(H_{a-1}^{(3)} + H_{b-1}^{(3)}) \in \mathbb{Q}$, **all $\zeta(3)$ dependence cancels identically** from $g_3 - \frac{1}{2}g_0^2$ across the entire rational class $\mathcal{A}_K$:
- **For $f_{K3}$ (`P3_W03`):**
  $$g_3(f_{K3}) - \frac{1}{2}g_0(f_{K3})^2 = -\frac{c(c + 502)}{93312}.$$
  Its unique nonzero root $c_* = -502$ lies far outside every unitarity window, strictly killing all unitary $f_{K3}(c \ne 0)$. Moreover, for $c > 0$, $g_3 - \frac{1}{2}g_0^2 < 0$ lies strictly **below** the parabola — excluded even as a multi-graviton mixture by `five_point.md` Corollary 2.1!
- **All 6 two-parameter pairs inside $K=2$ ($\dim 2$) and $K=3$ ($\dim 4$):**
  Every pair $(V_{a_1,b_1}, V_{a_2,b_2})$ cuts a smooth 1D curve on $g_3 = \frac{1}{2}g_0^2$ passing through the interior point $f_{\rm VS}$ and remains unitary on **both** sides ($g_0 < 2\zeta(3)$ and $g_0 > 2\zeta(3)$):

| Pair $(V_{a_1,b_1}, V_{a_2,b_2})$ | Tangent $\frac{dc_2}{dc_1}$ | Tangent $\frac{dg_0}{dc_1}$ | Unitary $g_0$ Range on Parabola ($D=4$) | Unitary $g_0$ Range on Parabola ($D=10$) |
|---|---|---|---|---|
| $(V_{1,2}, V_{2,3})$ *(all of $K=2$)* | $-64/17$ | $9/17$ | $[2.364729,\ 2.466614]$ | $[2.400601,\ 2.407945]$ |
| $(V_{1,2}, V_{2,4})$ | $-46656/467$ | $251/467$ | $[2.390210,\ 2.421346]$ | $[2.403172,\ 2.404790]$ |
| $(V_{1,2}, V_{3,4})$ | $-2916/247$ | $139/247$ | $[2.399002,\ 2.414474]$ | $[2.403922,\ 2.404253]$ |
| $(V_{2,3}, V_{2,4})$ | $-12393/467$ | $1/467$ | $[2.403794,\ 2.404399]$ | $[2.404100,\ 2.404126]$ |
| $(V_{2,3}, V_{3,4})$ | $-12393/3952$ | $35/3952$ | $[2.403978,\ 2.404244]$ | $[2.404103,\ 2.404122]$ |
| $(V_{2,4}, V_{3,4})$ | $-467/3952$ | $1/3952$ | $[2.403935,\ 2.404386]$ | $[2.404107,\ 2.404119]$ |

---

## Mission 2: Computational 5-Point Factorization Siege & $h_{\rm VS} = M_4(g,g,g,X_1)$

### Exact 5-Point Twisted-Cohomology Shift Group $\langle \mathbf{T}_1^{\pm 1}, \dots, \mathbf{T}_5^{\pm 1} \rangle$

In the Mafra–Schlotterer–Stieberger (MSS) 2-element BCJ basis $A_5^{\rm open}(12345) = F_1(s) A_{\rm SYM}(12345) + F_2(s) A_{\rm SYM}(13245)$, we derived from exact 2D IBP on $(0,1)^2$ the exact rational $2 \times 2$ shift matrices $\mathbf{T}_k(s) \in GL_2(\mathbb{Q}(s_{12},s_{23},s_{34},s_{45},s_{51}))$ satisfying $\mathbf{F}(s - e_k) = \mathbf{T}_k(s)\mathbf{F}(s)$ ($k=1\dots 5$). All five matrices were verified against 40-digit `mpmath` ${}_3F_2(1)$ evaluations with max error $\le 3.5 \times 10^{-41}$.

Furthermore, we verified across **all 4 KLT orderings** to error $< 1.9 \times 10^{-40}$ the **Universal KLT Shift Theorem**:
$$\mathbf{V}_\sigma(s - e_1) = \varepsilon_\sigma \, \mathbf{T}_1(s)\, \mathbf{V}_\sigma(s), \qquad \varepsilon_{(12345)} = \varepsilon_{(13245)} = +1,\quad \varepsilon_{(21435)} = \varepsilon_{(31425)} = -1.$$
Hence **every** shifted 5-point KLT bilinear (for arbitrary integer shifts $\vec{a}_L, \vec{a}_R \in \mathbb{Z}^5$, positive or negative, symmetric or non-symmetric $L \ne R$) acts on the 3D symmetric closed-superstring matrix $\mathbf{G}^{\rm VS}(s)$ via the exact rational map $\mathbf{G}^{(\vec{a}_L, \vec{a}_R)}(s) = \pm \mathbf{T}_{\vec{a}_L}(s)\,\mathbf{G}^{\rm VS}(s)\,\mathbf{T}_{\vec{a}_R}(s)^T$.

### Part A — 5-Point Open-String Exact Linear Algebra Siege

1. **Open Superstring (MSS Shifted Disk Integrals, exact over $\mathbb{F}_{2^{61}-1}$):**

   | Shift Box | # Shifts | Total Params | Distinct $D_5$-Inv. Amplitudes | Distinct After $s_{45}=0$ Factorization | Verdict |
   |---|---:|---:|---:|---:|---|
   | $a_i \ge 0,\ \sum a_i \le 1$ | 6 | 24 | 1 | **1** | Pure open superstring ONLY |
   | $a_i \ge 0,\ \sum a_i \le 2$ | 21 | 84 | 3 | **1** | Pure open superstring ONLY |
   | $a_i \ge 0,\ \sum a_i \le 3$ | 56 | 224 | 9 | **1** | Pure open superstring ONLY |
   | $a_i \in \{-1,0,1\},\ a_4 \ge 0,\ \sum |a_i| \le 2$ | 42 | 168 | 4 | **1** | Pure open superstring ONLY |

   Even though $D_5$-invariant combinations proliferate (3 at $\sum a_i \le 2$, 9 at $\sum a_i \le 3$), **every single non-string combination is killed the instant $s_{45}=0$ massless factorization** (cancellation of $F_2$ + independence of $s_{34}, s_{51}$) is imposed! (In polynomial dressings, the first non-scalar $D_5$-intertwiner appears at degree 2: the Schlotterer–Stieberger $\zeta(2)$ matrix $P_2(s)$ with $s_{45}=0$ eigenvalue $s_{12}s_{23}$, which violates the Regge bound by $+2$ powers.)

2. **Scalar Veneziano $u$-Variable 5-Point Satellite ($Z_5 + \epsilon I[P_{\rm sat}]$, `P3_W04`):**
   Unlike the superstring, in scalar $\phi^3$ Veneziano $Z_5$, inserting the $D_5$-invariant $u$-polynomial $P_{\rm sat}(u) = u_{12}u_{23} + u_{23}u_{34} + u_{34}u_{45} + u_{45}u_{51} + u_{51}u_{12} - 1$ yields a **genuinely cyclic, local (zero tachyons), Regge-bounded 5-point amplitude** whose double residues at all $(m, n) \le 3$ are exact polynomials of degree $m+n-1 < m+n$ and whose $s_{45}=0$ residue is $B(-s_{12},-s_{23}) + \epsilon B(1-s_{12}, 1-s_{23})$.
   However, decomposing its exact $(m=1, n=1)$ double residue in the transverse Lorentz invariants $(a, b, c) = (s_{23}, s_{34}, s_{51} + \frac{1-s_{23}-s_{34}}{2})$ gives:
   $$-\operatorname{Res}_{s_{45}=1}\!\big(-\operatorname{Res}_{s_{12}=1}(Z_5 + \epsilon I[P_{\rm sat}])\big) = ab + c + \left(\frac{1}{2}+\epsilon\right)(a+b) + \left(\frac{1}{2}+5\epsilon\right).$$
   At the extreme point $\epsilon = -\frac{1}{2}$, the 4-point level-1 scalar coupling vanishes ($g_0^2 = \frac{1}{2}+\epsilon = 0$), yet the $(J_1=0, J_2=0)$ scalar-scalar double residue equals **$-2 \ne 0$** — an exact 5-point Cauchy–Schwarz factorization obstruction!

### Part B — 5-Point Closed-String KLT Bilinear Siege (INCLUDING Non-Symmetric $L \ne R$ & Negative Shifts!)

Remember that at **4 points**, $f_{\rm sat1} = f_{\rm VS} + \epsilon f^{(1)}$ IS realized as a **non-symmetric ($L \ne R$, indefinite)** KLT bilinear of shifted 4-point disk integrals with $a_L = +1, a_R = -1$ (the tachyon pole of $a_R=-1$ cancels against $\sin(\pi s)$). At **5 points**, testing completely arbitrary non-symmetric, non-PSD matrices $C_{\alpha\beta}$ across 4 shift boxes (including signed shifts $a_i \in \{-1, 0, 1\}$!):

| Non-Symmetric KLT Box ($L \times R$) | Total Free $C_{\alpha\beta}$ Params | Distinct $S_5$-Invariant Closed Amplitudes | Verdict |
|---|---:|---:|---|
| `pos1 x pos1` ($\sum a_i \le 1$) | 36 | **1** | Pure $\mathcal{M}_5^{\rm VS}$ ONLY (**by $S_5$ alone!**) |
| `pm1 x pm1` ($a_i \in \{-1,0,1\}, \sum|a_i|\le 1$, incl. $L \ne R$ & neg shifts!) | 121 | **1** | Pure $\mathcal{M}_5^{\rm VS}$ ONLY (**by $S_5$ alone!**) |
| `pos2 x pm1` (asymmetric $21 \times 11$) | 231 | **1** | Pure $\mathcal{M}_5^{\rm VS}$ ONLY (**by $S_5$ alone!**) |
| `pos2 x pos2` ($\sum a_i \le 2$, non-sym $21 \times 21$) | 441 | **1** | Pure $\mathcal{M}_5^{\rm VS}$ ONLY (**by $S_5$ alone!**) |

Additionally, the exact space of $S_5$-intertwiners on the 3D symmetric closed-string basis $\operatorname{Sym}^2(\mathbb{C}^2)$ at polynomial degrees $0, 1, 2, 3$ has non-scalar dimensions **`0, 0, 0, 1`** (the unique degree-3 non-scalar intertwiner is the $\zeta(3)$ $R^4$ matrix, which violates the Regge bound by $+3$ powers!).

**Exact Scope & Reconciliation with `theory/five_point.md`:**
- This is a **100% rigorous algebraic obstruction** against lifting ANY single-tension same-spectrum deformation (`f_sat1`, `f_K3`, etc.) inside the **finite-dimensional shifted 5-point KLT bilinear / fixed-tension worldsheet twisted-cohomology class**, even when $L \ne R$, $C_{\alpha\beta}$ is non-PSD, and negative shifts are included.
- In full harmony with `theorist-fable`'s [five_point.md](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/theory/five_point.md) Theorem 1, **multi-tension convex mixtures** $\sum_i w_i \mathcal{M}_5^{\rm VS}(L_i s)$ lie *outside* fixed-tension Koba–Nielsen cohomology (each $L_i$ has a distinct exponent scaling $|\text{KN}_5|^{L_i}$) and consistently pass all $\le 5$-point tree tests!

### Part C — Extraction & Theorem-B Classification of $h_{\rm VS} = M_4(g, g, g, X_1)$ (`five_point.md` §4)

Extracting $\operatorname{Res}_{s_{45}=1} \mathbf{G}^{\rm VS}(s)$ from our 40-digit exact 5-point closed superstring KLT evaluator at two independent $(s_{34}, s_{51})$ points confirms:
1. **Exact Rank-1 Factorization** ($\det R / (R_{00}R_{11}) < 9 \times 10^{-18}$), matching to relative error $< 1.1 \times 10^{-17}$:
   $$\operatorname{Res}_{s_{45}=1} \mathbf{G}^{\rm VS}(s) = \begin{pmatrix} s_{34} \\ -s_{24} \end{pmatrix}\begin{pmatrix} s_{34} & -s_{24} \end{pmatrix} \cdot s t u\, \frac{\Gamma(1-s)\Gamma(1-t)\Gamma(1-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)} \qquad (s + t + u = 1).$$
2. **Exact Stripped 3-Graviton + $X_1$ Amplitude** ($s+t+u = 1$, $x = 1 + \frac{2t}{m-1}$ for $m \ge 2$):
   $$h_{\rm VS}(s, t, u) = -(st + tu + us)\,\frac{\Gamma(-s)\Gamma(-t)\Gamma(-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)}$$
   with massless pole $\frac{1}{stu}$, unit level-1 $X_1$-exchange residue $-\operatorname{Res}_{s=1} h_{\rm VS} = 1$, exact polynomial residues of degree $2m-2$ ($m=2$: $\frac{x^2+7}{16}$; $m=3$: $\frac{x^2(x^2+5)}{36}$; $m=4$: $\frac{(3x-1)^2(3x+1)^2(3x^2+13)}{12288}$), Regge behavior $s^{2t-2}$, and zero defect $K=0$.
3. **Exact Theorem-B Classification of $\mathcal{A}_K^{(h)}$ (for $s+t+u=1$, $K = 0 \dots 6$):**
   $$\mathcal{A}_K^{(h)} = h_{\rm VS} + \operatorname{span}\!\Big\{ W_{a,b}^{(1)} := \prod_{x\in\{s,t,u\}}\frac{\Gamma(a-x)}{\Gamma(b+x)}\Big|_{s+t+u=1} \;:\; 1 \le a \le b \le \min(2a-1, K+1)\Big\},$$
   $$\dim \mathcal{A}_K^{(h)} = \left\lfloor \frac{(K+2)^2}{4}\right\rfloor = 1, 2, 4, 6, 9, 12, 16 \qquad (K = 0 \dots 6).$$
   Unlike $f_{\rm VS}$ ($\dim \mathcal{A}_0^{(f)} = 0$), $\mathcal{A}_0^{(h)}$ is **1-dimensional**, spanned by $W_{1,1}^{(1)}$ (which shifts the $s=1$ coupling $M_3(X_1, g, X_1)$ while preserving all hidden zeros); fixing the minimal equivalence-principle $s=1$ coupling leaves $h_{\rm VS}$ unique at $K=0$ and 1-dimensional ($W_{2,2}^{(1)}$) at $K=1$.
4. **Exact Mixed $\{gg \to gg, gg \to gX_1\}$ Level-2 Spin-0 Gram Matrix (`P3_W05`):**
   - $\rho_{2,0}^{h_{\rm VS}} = \frac{7D-6}{16(D-1)} > 0$ ($\frac{4}{9}$ in $D=10$, $\frac{11}{24}$ in $D=4$): strictly incompatible with the extreme point $\epsilon = -\frac{3}{2(D-2)}$ of $f_{\rm sat1}$ where $\rho_{2,0}^{gg\to gg} = 0$.
   - Adding $\alpha W_{1,1}^{(1)}$ (with $\rho_{2,0}^{W_{1,1}} = -\frac{D-2}{8(D-1)}$) cancels $\rho_{2,0}^{gg\to gX_1}$ at $\alpha_* = \frac{7D-6}{2(D-2)}$ ($4$ in $D=10$, $\frac{11}{2}$ in $D=4$).
   - Adding $\beta W_{2,2}^{(1)}$ (which has **zero $s=1$ pole**, preserving minimal gravitational coupling of $X_1$!, with $\rho_{2,0}^{W_{2,2}} = \frac{9D-10}{24(D-1)}$) cancels $\rho_{2,0}^{gg\to gX_1}$ at $\beta_* = -\frac{3(7D-6)}{2(9D-10)}$ ($-\frac{6}{5}$ in $D=10$, $-\frac{33}{26}$ in $D=4$). Thus the finite-dimensional class $\mathcal{A}_K^{(h)}$ directly parameterizes the mixed $(g, X_1)$ bootstrap space proposed in `five_point.md` §4!
