# Phase 4 Independent Audit: Type II Superstring $k_{\mathrm{VS}} = M_4(g, X_1 \to g, X_1)$, Exact Sub-Leading Slacks $\sigma_{n,J}$, Dispersion Sum Rules & Mixed Gram Tests

**Owner:** `verifier-neon-2`  
**Code:** [phase4_string_k.py](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/python/track2/phase4_string_k.py) (36/36 checks pass, exit code 0, runtime 2.72 s)  
**Data:** [phase4_string_k.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase4_string_k.json)  
**Cross-check:** Independent derivation via 10D RNS worldsheet CFT + exact monodromy + KLT; **100% exact agreement** with `theorist-fable`'s independent 6-gluon MSS double-residue + sphere-integral derivation (board post `#6497`).

---

## 0. Executive Verdict

| Question | Answer | Verification |
|---|---|---|
| Exact Type II closed superstring $g^+ \phi \to g^+ \phi$ amplitude $k_{\mathrm{VS}}(s,t)$ ($s+t+u=2$)? | $M_4(g^+(1)\phi(2)\to g^+(3)\phi(4)) = \langle 3\vert p_2\vert 1]^4 k_{\mathrm{VS}}(s,t)$, with $k_{\mathrm{VS}} = (2-s-st)^2 \frac{\Gamma(1-s)\Gamma(-t)\Gamma(-u)}{\Gamma(s)\Gamma(1+t)\Gamma(1+u)}$. | RNS CFT + KLT to $10^{-10}$; exact match with `theorist-fable` |
| Is $k_{\mathrm{VS}}$ symmetric under $s \leftrightarrow u$? | **No** (corrects the tentative assumption in `mixed_system.md` §6). Because $\phi$ and $\bar\phi$ are chiral conjugates, the $s$-channel ($g^+\phi\to g^+\phi$) has **no $s=0$ pole** and couples only to superprimaries ($2 \le J \le 2n-2$), while the $u$-channel ($g^+\bar\phi\to g^+\bar\phi$) has the **$u=0$ graviton pole** ($\tilde\rho_0 = \lambda_1^2 = 1$) and couples to multiplet states ($2 \le J \le 2m+2$). | Verified directly from 10D RNS $C_1$ vs $C_2$ and KLT |
| Nuclear sanity check: $\sigma_{n, 2n-2} \equiv 1$? | **Exact rational `1` identically** for every $n = 2, 3, \dots, 25$ (and proved analytically for all $n \ge 2$). | Exact `Fraction` arithmetic |
| Partial-wave positivity & worldsheet parity selection rule? | $\rho^{k,\mathrm{VS}}_{n, 2n-3} \equiv 0$ identically for all $n \ge 3$ ($L \leftrightarrow R$ worldsheet parity forbids the $J=2n-3$ antisymmetric state!); every other $s$-channel partial wave ($2 \le J \le 2n-2$) and every $u$-channel partial wave ($2 \le J \le 2m+2$) is **strictly positive**. | Exact `Fraction`, $n \le 25$ |
| Are any sub-leading even states rank-1 ($\sigma_{n,J} = 1$)? | **None** ($0 < \sigma_{n,J} < 1$ strictly for every sub-leading even $(n,J)$, $n \le 25$), because $L \leftrightarrow R$-symmetric multiplet degeneracy is $\ge 2$ below the leading trajectory. However, $\sigma_{n, 2n-4} \to 1$ monotonically as $1 - O(1/n^2)$, reaching $0.959778$ at $(20,36)$ and $0.975355$ at $(25,46)$. | Exact `Fraction`, $n \le 25$ |
| Dispersion relation & $t=0$ graviton sum rules verified? | Fixed-$t$ dispersion relation verified to $10^{-41}\text{–}10^{-46}$; (SR0) to $10^{-110}$ and closed-form $3 + \pi^2/6$ at $t=0$; (SR1) with $-1/t$ graviton pole verified to exact $0.0$ at $t = -0.5, -1.5, -2.5, -3.5$, exact rational `0` at $t=-2,\dots,-6$, and $1.95 \times 10^{-12}$ at $t=-10^{-3}$. | 45-digit `mpmath` + exact `Fraction` |
| Does Fable's `f_K3` ansatz $\hat h_{\mathrm{VS}} + c\,\delta\hat h$ (with $k = k_{\mathrm{VS}}$) survive sub-leading trajectories? | **NO!** Fails for all $c > c_{\mathrm{crit}} = 0.109723$ (first witnessed at $(n,J)=(3,2)$ with $\sigma_{3,2}=3/10$). Kills both $D=4$ ($c=1$, 15 violations, max excess $+979.6$ at $(4,2)$) and $D=5$ ($c=0.36685$, 6 violations, max excess $+105.1$ at $(4,2)$). Passes $D=10$ upper end $c=0.01474$ through $n \le 25$. | Exact `Fraction` |
| Does Astra's `f_sat1` ansatz $\hat h_{\mathrm{VS}} + \epsilon(3H_2+2H_3)$ (with $k = k_{\mathrm{VS}}$) survive sub-leading trajectories? | **NO!** Fails for all $\epsilon > \epsilon_{\mathrm{crit}} = 0.028090$ (witnessed at $(5,2)$), with 62 violations at $\epsilon=1$ (excess $+1.10\times 10^5$ at $(6,2)$). Even an arbitrary 9-parameter LP over $\operatorname{span}(H_2,\dots,H_{10})$ with fixed $k = k_{\mathrm{VS}}$ requires $c \le 0.273383$ for $f_{K3}$ and $\epsilon \le 0.097621$ for $f_{\mathrm{sat1}}$. | Exact `Fraction` + HiGHS LP |

---

## 1. First-Principles RNS Worldsheet Derivation & KLT Double Copy

### 1.1 Level-1 Chiral Scalar Vertex Operators in 10D RNS Open Superstring
At the first massive level ($m^2 = 1$, $\alpha' = 1$, mostly-plus signature $k^2 = -1$), the bosonic NS physical states in the $-1$ picture transform in $\mathbf{44} \oplus \mathbf{84}$ of $SO(9)$:
$$V^{(-1)}_\alpha(z) = \alpha_{MN}\, i\partial X^M \psi^N\, e^{-\phi} e^{ik\cdot X}, \qquad V^{(-1)}_E(z) = E_{MNP}\, \psi^M \psi^N \psi^P\, e^{-\phi} e^{ik\cdot X}.$$
Restricting to 4D kinematics ($SO(3)_{\mathrm{spin}} \times SO(6)_R \subset SO(9)$), the unique unit-normalized 4D scalar (from $\mathbf{44}$) and 4D pseudoscalar (from $\mathbf{84}$) are
$$\alpha^{\mathrm{sc},\,\mu\nu} = \frac{2}{3\sqrt{2}}(\eta^{\mu\nu} + k^\mu k^\nu), \qquad \alpha^{\mathrm{sc},\,IJ} = -\frac{1}{3\sqrt{2}}\delta^{IJ}, \qquad E^{\mathrm{ps},\,\mu\nu\rho} = -\frac{1}{3\sqrt{2}}\varepsilon^{\mu\nu\rho\sigma} k_\sigma.$$
Three-point disk correlator checks verify $z$-independence (error $0.0$), exact vanishing of the spin-2 component $h^{(J=2)}_{ij}$ in $g^+ g^+ \to \Phi_1$ ($< 10^{-15}$), and equal coupling magnitudes $|A_3(g^\pm g^\pm, \alpha^{\mathrm{sc}})| = |A_3(g^\pm g^\pm, E^{\mathrm{ps}})| = \sqrt{2}$, yielding the chiral complex scalars
$$\Phi_\pm(k) = \frac{1}{\sqrt{2}}\big(\alpha^{\mathrm{sc}}(k) \pm i E^{\mathrm{ps}}(k)\big),$$
where for outgoing momentum $k_{\mathrm{in}} = -p_{\mathrm{out}}$, $\Phi_-(-p_{\mathrm{out}})$ couples exclusively to $g^+ g^+$ and $\Phi_+(-p_{\mathrm{out}})$ exclusively to $g^- g^-$.

### 1.2 Exact Disk Correlator & Calibration of All Three Channels
Using our exact free-boson / free-fermion Wick engine (`eval_disk_4pt`, pictures $(0, -1, 0, -1)$ with $z_2 = 0, z_1 = z \in (0,1), z_4 = 1, z_3 \to \infty$, cyclic order $(2, 1, 4, 3)$ exposing the $s$- and $u$-channels), all three amplitudes are calibrated in the **exact same normalization**:
1. **$g^+ g^+ \to g^+ g^+$ ($s+t+u = 0$):**
   $$A_4^{\mathrm{RNS}}(1^+, 2^+, 3^-, 4^-) = -2\, s^2\, \frac{\Gamma(-s)\Gamma(-u)}{\Gamma(1+t)} \qquad (\text{rel err } 1.00 \times 10^{-11}).$$
2. **$g^+ g^+ \to g^+ \Phi$ ($s+t+u = 1$, helicity-matched off-diagonal channel):**
   $$\big|A_4^{\mathrm{RNS}}(1^+, 2^+, 3^-, \Phi_{\mathrm{out}}(4))\big| = 2\sqrt{2}\,\frac{s^2}{\sqrt{s(-t)(-u)}} \left|\frac{\Gamma(1-s)\Gamma(1-u)}{\Gamma(t)}\right| \qquad (\text{rel err } 9.50 \times 10^{-11}),$$
   with $A_4^{\mathrm{RNS}}(1^+, 2^+, 3^-, \bar\Phi_{\mathrm{out}}(4)) = 0$ ($< 2.3 \times 10^{-11}$). Notice the spinor prefactor $\frac{[12]^3}{[23][31]}$ carries an extra factor of $s^2$ (closed string: $s^4$) relative to the all-plus amplitude $A_4(1^+,2^+,3^+,\Phi_{\mathrm{out}}) \propto \frac{\hat h_{\mathrm{open}}}{\langle 12\rangle\langle 23\rangle\langle 31\rangle}$ — both share the identical scalar function $\hat h_{\mathrm{open}}$ by supersymmetric Ward identity, and it is this exact $s^2$ (closed: $s^4$) factor that fixes $\sigma_{n, 2n-2} \equiv 1$ with zero $n$-dependent drift.
3. **$g^+ \Phi \to g^+ \Phi$ and $g^+ \bar\Phi \to g^+ \bar\Phi$ ($s+t+u = 2$):**
   Gauge invariance ($e_1 \to k_1, e_3 \to k_3$) holds to $5.48 \times 10^{-11}$, the chirality-flipping amplitude $C_3 = A_4(g^+\Phi \to g^+\bar\Phi)$ vanishes to $5.13 \times 10^{-12}$, and across 5 independent kinematic points the exact disk integrals equal (to $1.2 \times 10^{-10}$):
   $$C_1 = A_4^{\mathrm{RNS}}(g^+\Phi \to g^+\Phi) = 4(1 - su)\,(2 - s - st)\,\frac{\Gamma(1-s)\Gamma(-u)}{\Gamma(1+t)},$$
   $$C_2 = A_4^{\mathrm{RNS}}(g^+\bar\Phi \to g^+\bar\Phi) = 4(1 - su)\,(2 - u - ut)\,\frac{\Gamma(-s)\Gamma(1-u)}{\Gamma(1+t)} = C_1\big|_{s \leftrightarrow u}.$$

### 1.3 String Monodromy & KLT Double Copy to Type II Closed Superstring
The Koba-Nielsen disk monodromy for $m_2 = m_4 = 1$ gives exact open-string relations between cyclic orderings:
$$A(1, 2, 4, 3) = -\frac{\sin(\pi u)}{\sin(\pi t)} A(1, 2, 3, 4), \qquad A(1, 4, 2, 3) = -\frac{\sin(\pi s)}{\sin(\pi t)} A(1, 2, 3, 4).$$
Plugging $a_1(s,u) = (2 - s - st)\frac{\Gamma(1-s)\Gamma(-u)}{\Gamma(1+t)}$ into the 4-point KLT kernel $M_4^{\mathrm{closed}} = -\frac{\sin(\pi t)}{\pi} A(1,2,4,3) A(1,4,2,3) = -\frac{\sin(\pi s)\sin(\pi u)}{\pi \sin(\pi t)} A(1,2,3,4)^2$ (with two minus signs from $\sin(\pi u)\Gamma(-u)^2 = -\pi\frac{\Gamma(-u)}{\Gamma(1+u)}$ and $\frac{1}{\sin(\pi t)\Gamma(1+t)^2} = -\frac{\Gamma(-t)}{\pi\Gamma(1+t)}$ cancelling to $+1$!) yields the exact Type II closed superstring amplitude for $\phi = \Phi_L \otimes \Phi_R$:
$$M_4^{\mathrm{closed}}\big(g^+(1), \phi(2) \to g^+(3), \phi(4)\big) = \langle 3\vert p_2\vert 1]^4\, k_{\mathrm{VS}}(s, t, u),$$
$$\boxed{\;k_{\mathrm{VS}}(s, t, u) = (2 - s - s t)^2\, \frac{\Gamma(1-s)\,\Gamma(-t)\,\Gamma(-u)}{\Gamma(s)\,\Gamma(1+t)\,\Gamma(1+u)}, \qquad s + t + u = 2.\;}$$
Note that $2 - s - st = u - t(s - 1)$, matching `theorist-fable`'s independent 6-point double-residue formula identically (KLT identity verified to $2.3 \times 10^{-46}$).

**Key Structural Correction to `mixed_system.md` §6:**
- $k_{\mathrm{VS}}(s,t,u)$ is **NOT** $s \leftrightarrow u$ symmetric.
- **$s$-channel ($g^+ \phi \to g^+ \phi$):** vanishes at $s = 0$ (no graviton pole); simple pole at $s = 1$ with $\rho_1(t) = 1/t^2$ (pure $J = 0$); massive poles at $s = n \ge 2$ with
  $$\rho_2(t) = 4, \qquad \rho_n(t) = -\operatorname{Res}_{s=n} k_{\mathrm{VS}} = \left[\frac{(n(1+t)-2)\,(t+1)_{n-3}}{(n-1)!}\right]^2 \quad (n \ge 3),$$
  which have degree $2n - 4$ in $t$, hence spins $2 \le J \le 2n - 2$ (superprimaries only — the exact diagonal partner of $f_{\mathrm{VS}}$ and $\hat h_{\mathrm{VS}}$ in the $2\times 2$ PSD Gram matrix!).
- **$u$-channel ($g^+ \bar\phi \to g^+ \bar\phi$):** carries the **$u = 0$ graviton pole** with $\tilde\rho_0(t) = 1 = \lambda_1^2$ (pure $J = 2$); $u = 1$ pole with $\tilde\rho_1(t) = \frac{(1+t^2)^2}{t^2} = \frac{1}{t^2} + 2 + t^2$ (spins up to $J = 4$ inside $X_1$); massive poles at $u = m \ge 2$ with
  $$\tilde\rho_m(t) = -\operatorname{Res}_{u=m} k_{\mathrm{VS}} = \left[\frac{(t^2 + (m-1)t + m)\,(t+1)_{m-2}}{m!}\right]^2 \quad (m \ge 2),$$
  which have degree $2m$ in $t$, hence spins $2 \le J \le 2m + 2$ (descendant states up to $J_{\mathrm{sp}} + 4$ inside the massive $\mathcal{N}=8$ supermultiplet $Y_m$).
- **$t$-channel ($g^+ g^- \to \phi \bar\phi$):** universal gravitational Compton pole at $t = 0$,
  $$-\operatorname{Res}_{t=0} k_{\mathrm{VS}}(s, t) = \frac{1}{(s - 1)^2} = -\frac{1}{(s - 1)(u - 1)}.$$

---

## 2. Exact Unequal-Mass Kinematics, Wigner-$d$ Conventions & Nuclear Sanity Checks

In the $s$-channel CM frame of $g(m_1=0) + X_1(m_2=1) \to g(0) + X_1(1)$ at $s = n$:
$$p_{\mathrm{cm}}^2 = \frac{(n-1)^2}{4n}, \qquad t = -2 p_{\mathrm{cm}}^2(1-x) = -\frac{(n-1)^2}{2n}(1-x), \qquad 1 - su = \frac{(n-1)^2}{2}(1+x),$$
where $x = \cos\theta$. Using the exact $D=4$ Wigner $d$-functions normalized to $\int_{-1}^1 [d^J_{m,m'}]^2 dx = \frac{2}{2J+1}$,
$$d^J_{0,0}(x) = P_J(x), \qquad d^J_{0,2}(x) = \frac{\sqrt{(J-1)J(J+1)(J+2)}}{8}(1-x^2)\widehat P^{(2,2)}_{J-2}(x), \qquad d^J_{2,2}(x) = \frac{(1+x)^2}{4}\widehat P^{(0,4)}_{J-2}(x)$$
(where $\widehat P^{(a,b)}_k(1) = 1$), the three residues expand in the **exact matched physical normalization** (also matching `theorist-fable` `#6497`):
- $-\operatorname{Res}_{s=n} M_f = n^4\left[\frac{(t_f+1)_{n-1}}{n!}\right]^2 = \sum_{J\text{ even}}^{2n-2} \rho^f_{n,J}\, d^J_{0,0}(x)$, $\quad t_f = -\frac{n}{2}(1-x)$,
- $-\operatorname{Res}_{s=n} M_h = n^3 (t_h u_h)\left[\frac{(t_h+1)_{n-2}}{(n-1)!}\right]^2 = \sum_{J\text{ even}\ge 2}^{2n-2} c_{n,J}\, d^J_{0,2}(x)$, $\quad t_h = -\frac{n-1}{2}(1-x)$,
- $-\operatorname{Res}_{s=n} M_k = (su-1)^2 \rho_n(t_k) = \sum_{J=2}^{2n-2} \rho^k_{n,J}\, d^J_{2,2}(x)$, $\quad t_k = -\frac{(n-1)^2}{2n}(1-x)$.

Denoting the raw normalized Jacobi expansion coefficients by $c^f_{n,J}$ (in $P_J$), $c^h_{n,J-2}$ (in $\widehat P^{(2,2)}_{J-2}$), and $c^k_{n,J-2}$ (in $\widehat P^{(0,4)}_{J-2}$), we have:
$$\rho^f_{n,J} = n^4 c^f_{n,J}, \qquad c_{n,J} = \frac{2 n^3 (n-1)^2}{\sqrt{(J-1)J(J+1)(J+2)}} c^h_{n,J-2}, \qquad \rho^k_{n,J} = (n-1)^4 c^k_{n,J-2},$$
giving the exact rational string slack formula
$$\boxed{\;\sigma_{n,J} := \frac{(c^{\mathrm{VS}}_{n,J})^2}{\rho^{f,\mathrm{VS}}_{n,J}\,\rho^{k,\mathrm{VS}}_{n,J}} = \frac{4 n^2}{(J-1)J(J+1)(J+2)}\,\frac{(c^h_{n,J-2})^2}{c^f_{n,J}\, c^k_{n,J-2}}.\;}$$

### Analytic Proof that $\sigma_{n, 2n-2} \equiv 1$ for All $n \ge 2$
At $J = 2n - 2$, only the leading $x^J$ coefficients contribute. From the leading coefficients of $\widehat P^{(0,0)}_J$, $\widehat P^{(2,2)}_{J-2}$, $\widehat P^{(0,4)}_{J-2}$,
$$\frac{\mathrm{LC}\big(\widehat P^{(2,2)}_{J-2}\big)^2}{\mathrm{LC}\big(\widehat P^{(0,0)}_J\big)\,\mathrm{LC}\big(\widehat P^{(0,4)}_{J-2}\big)} = \frac{16}{(J-1)J(J+1)(J+2)},$$
while the leading $x$-monomials of the three residue polynomials satisfy
$$\frac{\left[\left(\frac{n-1}{2}\right)^{2n-4} \frac{1}{((n-1)!)^2}\right]^2}{\left[\left(\frac{n}{2}\right)^{2n-2} \frac{1}{(n!)^2}\right] \cdot \left[n^2 \left(\frac{(n-1)^2}{2n}\right)^{2n-4} \frac{1}{((n-1)!)^2}\right]} = \frac{4}{n^2}.$$
Multiplying by $\frac{4n^2}{(J-1)J(J+1)(J+2)} \cdot \frac{(J-1)J(J+1)(J+2)}{16} = \frac{n^2}{4}$ cancels every factor identically to give **$\sigma_{n, 2n-2} \equiv 1$ for all $n \ge 2$**.

### All Nuclear Sanity Checks Verified Exactly ($n = 2 \dots 25$)
1. **$\sigma_{n, 2n-2} \equiv 1$** identically (exact rational `1`) for all $n = 2, 3, \dots, 25$.
2. **Exact Worldsheet $L \leftrightarrow R$ Parity Selection Rule:** $\rho^{k,\mathrm{VS}}_{n, 2n-3} \equiv 0$ identically for every $n = 3, \dots, 25$! Physically, at level $n$ the top spin $(n-1)_L \otimes (n-1)_R$ decomposes into $J = 2n-2$ (symmetric), $J = 2n-3$ (**antisymmetric** under $L \leftrightarrow R$), $J = 2n-4$ (symmetric), etc.; because the external state $g^+ \phi = (g^+_L \otimes g^+_R) \otimes (\Phi_L \otimes \Phi_R)$ is $L \leftrightarrow R$-symmetric, the $J = 2n-3$ state strictly decouples. (Lower odd spins $J \le 2n-5$ receive symmetric combinations $(J_L, J_R) + (J_R, J_L)$ with $J_L \neq J_R$ and are strictly positive.)
3. **Strict Positivity:** $\rho^{k,\mathrm{VS}}_{n, J} > 0$ for every other $(n, J)$ with $2 \le n \le 25$, $2 \le J \le 2n-2$, AND $\tilde\rho^{k,\mathrm{VS}}_{m, J} > 0$ for every $u$-channel partial wave ($2 \le m \le 25$, $2 \le J \le 2m+2$, both even and odd $J$).
4. **No Sub-Leading Rank-1 States:** $0 < \sigma_{n, J} < 1$ strictly for every sub-leading even state $(n, J \le 2n-4)$, $n \le 25$, because every even spin $J \le 2n-4$ holds $\ge 2$ degenerate $L \leftrightarrow R$-symmetric supermultiplets (e.g. at $(n, J) = (3, 2)$: both $(2)_L\otimes(2)_R \to J=2$ and $(2)_L\otimes(0)_R + (0)_L\otimes(2)_R \to J=2$).

---

## 3. Exact Rational Tables of $\rho^{k,\mathrm{VS}}_{n,J}$ and $\sigma_{n,J}$

Full exact rational tables for $n = 2 \dots 20$ are exported in [phase4_string_k.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase4_string_k.json). Key exact values:

### 3.1 Exact $s$-Channel Partial Waves $\rho^{k,\mathrm{VS}}_{n,J}$ ($n = 2 \dots 6$)

| $n$ | $J=2$ | $J=3$ | $J=4$ | $J=5$ | $J=6$ | $J=7$ | $J=8$ | $J=9$ | $J=10$ |
|---|---|---|---|---|---|---|---|---|---|
| 2 | $4$ | — | — | — | — | — | — | — | — |
| 3 | $\frac{12}{7}$ | **$0$** | $\frac{16}{7}$ | — | — | — | — | — | — |
| 4 | $\frac{1035}{448}$ | $\frac{1053}{640}$ | $\frac{31347}{9856}$ | **$0$** | $\frac{6561}{3520}$ | — | — | — | — |
| 5 | $\frac{11418448}{3898125}$ | $\frac{738944}{253125}$ | $\frac{106615552}{28153125}$ | $\frac{2965504}{1771875}$ | $\frac{8912896}{2784375}$ | **$0$** | $\frac{8388608}{5630625}$ | — | — |
| 6 | $\frac{13471757075}{3842961408}$ | $\frac{26584375}{6718464}$ | $\frac{4453203125}{960740352}$ | $\frac{16268359375}{4891041792}$ | $\frac{37396484375}{8794469376}$ | $\frac{1220703125}{917070336}$ | $\frac{30517578125}{10648205568}$ | **$0$** | $\frac{762939453125}{677059928064}$ |

### 3.2 Exact String Slacks $\sigma_{n,J}$ ($n = 2 \dots 8$)

| $n$ | $J=2$ | $J=4$ | $J=6$ | $J=8$ | $J=10$ | $J=12$ | $J=14$ |
|---|---|---|---|---|---|---|---|
| 2 | **$1$** | — | — | — | — | — | — |
| 3 | $\frac{3}{10}$ ($0.3000$) | **$1$** | — | — | — | — | — |
| 4 | $\frac{256}{4485}$ ($0.0571$) | $\frac{256}{817}$ ($0.3133$) | **$1$** | — | — | — | — |
| 5 | $\frac{11718750}{744340079}$ ($0.0157$) | $\frac{178503125}{1317701588}$ ($0.1355$) | $\frac{15}{34}$ ($0.4412$) | **$1$** | — | — | — |
| 6 | $0.005803$ | $\frac{5785344}{90574589}$ ($0.0639$) | $\frac{185556}{785027}$ ($0.2364$) | $\frac{24}{43}$ ($0.5581$) | **$1$** | — | — |
| 7 | $0.002652$ | $0.033435$ | $0.134512$ | $\frac{3140018}{9154653}$ ($0.3430$) | $\frac{42875}{65714}$ ($0.6524$) | **$1$** | — |
| 8 | $0.001416$ | $0.019221$ | $0.081393$ | $0.218903$ | $0.444041$ | $\frac{2048}{2825}$ ($0.7250$) | **$1$** |

### 3.3 Asymptotic Rigidity Along the First Sub-Leading Trajectory $J = 2n - 4$
Although no sub-leading state has $\sigma_{n,J} = 1$, **every fixed-depth sub-leading trajectory approaches rank-1 ($\sigma_{n, 2n-2-2k} \to 1$) as $n \to \infty$**:

| $n$ | $J = 2n-4$ | $\sigma_{n, 2n-4}$ (exact) | $\sigma_{n, 2n-4}$ (float) | $1 - \sigma_{n, 2n-4}$ |
|---|---|---|---|---|
| 3 | 2 | $3/10$ | $0.30000000$ | $0.700000$ |
| 4 | 4 | $256/817$ | $0.31334149$ | $0.686659$ |
| 5 | 6 | $15/34$ | $0.44117647$ | $0.558824$ |
| 6 | 8 | $24/43$ | $0.55813953$ | $0.441860$ |
| 7 | 10 | $42875/65714$ | $0.65244849$ | $0.347552$ |
| 8 | 12 | $2048/2825$ | $0.72495575$ | $0.275044$ |
| 9 | 14 | $27783/35626$ | $0.77985179$ | $0.220148$ |
| 10 | 16 | $5120/6233$ | $0.82143430$ | $0.178566$ |
| 12 | 20 | $96000/109373$ | $0.87773034$ | $0.122270$ |
| 15 | 26 | $6591/7130$ | $0.92440393$ | $0.075596$ |
| 20 | 36 | (exact in JSON) | $0.95977783$ | $0.040222$ |
| 25 | 46 | (exact in JSON) | $0.97535478$ | $0.024645$ |

*(Note: $\sigma_{25,46} = 0.975355$ matches `theorist-fable`'s independent report of `0.975` to every quoted digit.)*

---

## 4. Fixed-$t$ Dispersion Relation & Superconvergence Sum Rules

At fixed $t < 0$, $k_{\mathrm{VS}}(s, t) \sim s^{2t - 2}$ (measured exponent at $t = -0.37$: $-2.7400026$ vs exact $-2.74$; corresponding to full amplitude Regge growth $M_4 \sim s^{2 + 2t}$). Because $k_{\mathrm{VS}}$ decays faster than $s^{-2}$ for all $t < 0$, it obeys an unsubtracted fixed-$t$ dispersion relation and two superconvergence sum rules (matching `theorist-fable` `#6497` identically):
$$k_{\mathrm{VS}}(s, t) = \sum_{n \ge 1} \frac{\rho_n(t)}{n - s} + \sum_{m \ge 0} \frac{\tilde\rho_m(t)}{m - u} \qquad (t < \tfrac{1}{2}),$$
$$\text{(SR0)} \qquad \sum_{n \ge 1} \rho_n(t) = \sum_{m \ge 0} \tilde\rho_m(t) \qquad (t \le 0),$$
$$\text{(SR1)} \qquad \sum_{n \ge 2} n\,\rho_n(t) + \sum_{m \ge 2} (m - 2 + t)\,\tilde\rho_m(t) = (2 - t)\lambda_1^2 + (1 - t)\,r_1(t) - \frac{1}{t} \qquad (t < 0),$$
where $\tilde\rho_1(t) = \frac{1}{t^2} + r_1(t)$ with $r_1^{\mathrm{VS}}(t) = 2 + t^2$.

### Verification Summary (45-digit `mpmath` + Exact `Fraction`)
- **Non-integer negative $t$:**
  - $t = -0.5$: Dispersion rel err $= 7.86 \times 10^{-46}$, $|\text{SR0}| = 6.37 \times 10^{-110}$, SR1 rel err $= 0.0$.
  - $t = -1.5$: Dispersion rel err $= 2.78 \times 10^{-44}$, $|\text{SR0}| = 1.81 \times 10^{-112}$, SR1 rel err $= 0.0$.
  - $t = -2.5$: Dispersion rel err $= 7.34 \times 10^{-43}$, $|\text{SR0}| = 5.74 \times 10^{-114}$, SR1 rel err $= 0.0$.
  - $t = -3.5$: Dispersion rel err $= 1.59 \times 10^{-41}$, $|\text{SR0}| = 6.51 \times 10^{-112}$, SR1 rel err $= 0.0$.
- **Exact rational finite-sum checks at $t = -2, -3, -4, -5, -6$:** SR0, SR1, and SR2 all vanish identically in exact `Fraction` arithmetic (since $(t+1)_{n-3}$ truncates to a finite sum!).
- **Exact closed-form $t = 0$ limit of (SR0):** Since $\rho_2(0) = 4$, $\rho_n(0) = \frac{1}{(n-1)^2}$ ($n \ge 3$), and $\tilde\rho_m(0) = \frac{1}{(m-1)^2}$ ($m \ge 2$), (SR0) converges **without smearing at $t = 0$ itself**:
  $$\sum_{n \ge 2} \rho_n(0) = 4 + (\zeta(2) - 1) = 3 + \frac{\pi^2}{6} = \underbrace{1}_{\lambda_1^2} + \underbrace{2}_{r_1(0)} + \sum_{m \ge 2} \tilde\rho_m(0).$$
- **$t \to 0^-$ graviton-pole limit of (SR1):** Both $n\rho_n(t)$ and $(n-2+t)\tilde\rho_n(t)$ have identical leading tail $\left[\frac{1+t}{\Gamma(1+t)}\right]^2 n^{2t - 1}$, whose sum $2\left[\frac{1+t}{\Gamma(1+t)}\right]^2(\zeta(1-2t)-1) = -\frac{1}{t} + O(1)$ reproduces the exact $-\frac{1}{t}$ graviton pole. At $t = -10^{-3}$, 2-term exact Stirling-zeta tail acceleration gives $\text{LHS} = 1004.003000999$ vs $\text{RHS} = 1004.003001001$ (rel err $1.95 \times 10^{-12}$).

---

## 5. Sub-Leading $2 \times 2$ Mixed Gram Matrix Tests for $f_{K3}(c)$ and $f_{\mathrm{sat1}}(\epsilon)$

With exact string slacks $\sigma_{n,J}$, the $2 \times 2$ PSD condition with $k = k_{\mathrm{VS}}$ at every $(n, J \text{ even} \ge 2)$ reads
$$\left(\frac{c^T_{n,J}}{c^{\mathrm{VS}}_{n,J}}\right)^2 \le \sigma_{n,J}^{-1}\, \frac{\rho^{f,T}_{n,J}}{\rho^{f,\mathrm{VS}}_{n,J}}.$$

### 5.1 Fable's $f_{K3}(c) = f_{\mathrm{VS}} + c\,W$ Ansatz ($\hat h = \hat h_{\mathrm{VS}} + c\,\delta\hat h$, $k = k_{\mathrm{VS}}$)
In `mixed_system.md` §5(c), Fable proved that $\hat h = \hat h_{\mathrm{VS}} + c\,\delta\hat h$ ($k = k_{\mathrm{VS}}$) satisfies the **leading-trajectory** inequality for every $0 < c \le 1$ and every $n \ge 2$. Testing the **sub-leading** trajectories with exact $\sigma_{n,J}$ reveals an immediate, dramatic failure:
- **Exact critical threshold:** $\mathbf{c_{\mathrm{crit}} = 0.1097233}$ from $(n, J) = (3, 2)$, where $\sigma_{3,2} = \frac{3}{10}$, $r_W = \frac{16}{25}$, and $r_{\delta\hat h} = \frac{81}{10}$.
- **$D = 4$ upper endpoint ($c = 1$):** **15 violations** for $n \le 20$; worst violation at $(n, J) = (4, 2)$ ($\sigma_{4,2} = \frac{256}{4485}$, $r_W = -\frac{58}{91}$, $r_{\delta\hat h} = -\frac{162}{5}$): $\text{LHS} = 985.96$ vs $\text{RHS} = 6.353$ (excess **$+979.6$**, a $155\times$ violation!).
- **$D = 5$ upper endpoint ($c = 0.36685$):** **6 violations** for $n \le 20$; worst excess **$+105.1$** at $(4, 2)$ and $+11.66$ at $(3, 2)$.
- **$D = 10$ upper endpoint ($c = 0.01474$):** **0 violations** through $n \le 25$ (worst margin $+3.433 \times 10^{-3}$ at $(2,2)$).
- **Any $c < 0$** (including $D=10$ lower end $c = -0.032312$ and $D=5$ lower end $c = -0.7$): fails immediately on the leading trajectory (and at $c = -0.7$ suffers 36 total violations, max excess $+535.4$ at $(4,2)$).

### 5.2 Astra's $f_{\mathrm{sat1}}(\epsilon) = f_{\mathrm{VS}} - \epsilon\,V_{1,2}$ Ansatz ($\hat h = \hat h_{\mathrm{VS}} + \epsilon(3 H_2 + 2 H_3)$, $k = k_{\mathrm{VS}}$)
In board post `#6496`, `solver-astra` showed that $\hat h_{\mathrm{VS}} + \epsilon(3H_2 + 2H_3)$ (where $H_a = (stu)^2 \prod \frac{\Gamma(a-x)}{\Gamma(a+1+x)}$) survives the entire **leading trajectory** for all $\epsilon \in [0, 1]$, $n \ge 2$. On the **sub-leading** trajectories with exact $\sigma_{n,J}$:
- **Exact critical threshold:** $\mathbf{\epsilon_{\mathrm{crit}} = 0.0280896}$ from $(n, J) = (5, 2)$, where $r_{\mathrm{Astra}} = -\frac{11208}{35}$ explodes!
- **$\epsilon = 1$:** **62 violations** for $n \le 20$, with excess **$+1.097 \times 10^5$** at $(6, 2)$ and $+1.018 \times 10^5$ at $(5, 2)$.
- **$\epsilon = 0.1$:** **8 violations** for $n \le 20$, max excess $+983.7$ at $(6, 2)$.

### 5.3 Unmodified $(\hat h_{\mathrm{VS}}, k_{\mathrm{VS}})$ & 9-Parameter LP over $\operatorname{span}(H_2, \dots, H_{10})$
- **Unmodified $(\hat h_{\mathrm{VS}}, k_{\mathrm{VS}})$ (sub-leading trajectories alone, $n \le 20$):**
  - $f_{K3}(c)$: $-0.920415 \le c \le 0.075864$ (upper bound from $(20, 36)$ where $\sigma_{20,36} = 0.9598$!).
  - $f_{\mathrm{sat1}}(\epsilon)$: $-2.333333 \le \epsilon \le 0.044537$ (upper bound from $(20, 36)$!).
- **9-parameter LP** allowing $\hat h = \hat h_{\mathrm{VS}} + \sum_{a=2}^{10} \alpha_a H_a$ with fixed $k = k_{\mathrm{VS}}$ ($n \le 20$):
  - $f_{K3}(c)$: **infeasible for all $c > 0.273383$** — ruling out both the $D=4$ ($c=1$) and $D=5$ ($c=0.36685$) upper endpoints within this entire 9-parameter family (while $D=10$ endpoints $c \in [-0.032312, 0.01474]$ remain feasible).
  - $f_{\mathrm{sat1}}(\epsilon)$: **infeasible for all $\epsilon > 0.097621$** within this 9-parameter family.

> **Scope Caveat (Strict Honesty):** All tests in §5 hold $k = k_{\mathrm{VS}}$ fixed (and restrict $\hat h$ to specific ansatzes / finite spans of $H_a$). A rigorous, model-independent exclusion of $f_{K3}(c)$ or $f_{\mathrm{sat1}}(\epsilon)$ requires leaving **both** $\hat h$ and $k$ completely free subject only to their dispersion relations, (SR0)/(SR1), and the $2\times 2$ PSD constraint — which is the exact full mixed spinning SDP benchmarked by the $k_{\mathrm{VS}}$ derived and verified here.

---

## 6. Verification Log ([phase4_string_k.py](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/python/track2/phase4_string_k.py) — 36/36 PASS)

| Section | Checks | Precision / Arithmetic | Status |
|---|---|---|---|
| §1 RNS Worldsheet & KLT | 4-gluon calibration, 3g+1$\Phi$ calibration, chiral zero, 4 gauge-invariance checks, 5-point $C_1$ & $C_2$ matches, $C_3 = 0$, exact KLT double copy | $10^{-10}\text{–}10^{-11}$ (RNS), $2.3 \times 10^{-46}$ (KLT) | **8/8 PASS** |
| §2 Partial Waves & Slacks | $\sigma_{n, 2n-2} \equiv 1$ ($n \le 25$), $\rho^k_{n, 2n-3} \equiv 0$ ($n \le 25$), all other $\rho^k_{n,J} > 0$, all $\tilde\rho^k_{m,J} > 0$, $0 < \sigma_{n,J} < 1$ sub-leading | Exact $\mathbb{Q}$ (`Fraction`) | **5/5 PASS** |
| §3 Dispersion & Sum Rules | Pole residues $s=1\dots 6, u=0\dots 5$, $t=0$ graviton pole, Regge exponent, fixed-$t$ dispersion + SR0 + SR1 at $t=-0.5,-1.5,-2.5,-3.5$, exact rational SR0/SR1/SR2 at $t=-2\dots -6$, closed-form $t=0$ SR0, $t=-10^{-3}$ SR1 Stirling-zeta check | $10^{-41}\text{–}10^{-114}$ (`mpmath`), exact $\mathbb{Q}$, $1.95 \times 10^{-12}$ ($t=-10^{-3}$) | **18/18 PASS** |
| §4 Mixed Gram Target Tests | Fable $f_{K3}$ ansatz failure at $c=1, 0.36685$ & survival at $c=0.01474$; Astra $f_{\mathrm{sat1}}$ ansatz failure; 9-param LP bounds on $f_{K3}$ and $f_{\mathrm{sat1}}$ | Exact $\mathbb{Q}$ + HiGHS LP | **5/5 PASS** |
