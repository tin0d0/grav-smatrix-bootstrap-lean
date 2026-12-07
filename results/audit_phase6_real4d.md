# Phase 6 Audit — Real-World 4D Standard Model + String Benchmarks & Concrete Experimental Falsifiability Protocol

**Owner:** `verifier-neon-2`  
**Code:** [phase6_sm_benchmarks.py](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/python/track2/phase6_sm_benchmarks.py) (**139/139 checks PASS**, exit code `0`, runtime `0.60 s`, `mp.dps = 100` + exact `SymPy` rationals)  
**Data:** [phase6_sm_and_experiments.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase6_sm_and_experiments.json)  
**Cross-checked against:** [phase6_real_4d_bounds.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase6_real_4d_bounds.json) and [phase6_lean_certs.json](file:///Users/tino/.local/share/voodoo/worktrees/paralx-487c3e/2/paralx/research/grav-smatrix-bootstrap/results/phase6_lean_certs.json) (`solver-astra`, exact agreement to $< 10^{-50}$–$10^{-67}$ across all overlapping benchmarks)

---

## 0. Executive Verdict & Key Audit Catches

| Domain | Core Result | Exact Verified Numbers |
|---|---|---|
| **4D Tree-Level Strings** (`2201.06602` / `2103.12728`) | Type II, Heterotic, and (tachyon-subtracted) Bosonic strings ALL satisfy every 4D spinning bound (`gravity_polarization`, `gravity_moment`, `gravity_cubic`, Lean-ready `r <= 13/15`, deg-4 `0.807899`, deg-6 `0.725529`, and `-90/11 <= g6'/g6 <= 6`). | **Type II:** $\alpha_3=0$, $g_4/(8\pi G) = 2\zeta(3) \approx 2.40411$, $\hat g_4 = 0$. **Heterotic:** $\alpha_3=0$, $g_4/(8\pi G) = 1+2\zeta(3) \approx 3.40411$, $\hat g_4 = 0$ (dilaton + axion cancel in $++++$). **Bosonic:** $\alpha_3 M^4 = 2$, $g_4/(8\pi G) = 3+2\zeta(3) \approx 5.40411$, $\hat g_4/(8\pi G) = +1$ (fully tachyon-subtracted per `2103.12728` Eq. 6.7; unsubtracted $= 0$), $|\hat g_4|/g_4 = r = 0.185044 \ll 0.725529$. |
| **4D 1-Loop Matter Gravity** (`2103.12728`) | All 8 minimally coupled massive species ($s = 0, \tfrac12, 1, \tfrac32, 2$) satisfy $g_4 > 0$, $|\hat g_4| \le g_4$, $\alpha_4 > 0$, $\alpha_4' > 0$. | $\hat g_4 / g_4 = +5/6$ ($s=0$), $-40/87$ ($s=1/2$), $+10/87$ (2-dof $s=1$), $+5/31$ (Proca $s=1$); SM 1-loop pure-gravity scale is $\ell_{\rm cEFT}(\nu, 0.05\text{ eV}) \approx 2.8 \times 10^{-11}\text{ m}$ (honestly unobservable in GW detectors). |
| **Our Universe: 4D QED + GR** (`2203.08164` / `1407.7865`) | Real-world QED below $m_e = 0.511\text{ MeV}$ satisfies **every** 4D Einstein–Maxwell positivity, WGC, Cauchy–Schwarz, and screened Drummond–Hathrell bound with **21–49 orders of magnitude** of margin. | $\alpha_1^{\rm QED} = \frac{\alpha^2}{90 m_e^4}$, $\alpha_2^{\rm QED} = \frac{7\alpha^2}{360 m_e^4}$ ($\alpha_2/\alpha_1 = 7/4$, vs scalar QED $1/7$); $\beta_{\rm HMRV}^{\rm QED} = -\frac{\alpha}{720\pi m_e^2} = \frac{1}{2} c_{\rm DH}$; $z_e = 2.04 \times 10^{21} \gg 2$; $\Delta n_{\rm QED}/B^2 = 3.974 \times 10^{-24}\text{ T}^{-2}$. |
| **Arena A: GW Ringdown & Love Numbers** | Pure-even $R^4$ causality ($\xi_1, \xi_2 \ge 0$) forbids **81.84%** of $(\text{Re}\,\delta\omega^+, \text{Re}\,\delta\omega^-)$, **77.62%** of $(\delta\Gamma^+, \delta\Gamma^-)$, **68.56%** of $(k_2^+, k_2^-)$, and enforces the exact 3D parity-violating cone **$(k_2^{\rm mix})^2 \le \frac{40}{147} k_2^+(7 k_2^- + 3 k_2^+)$**. Any detected $R^3$ forces a correlated $R^4$ shift & sharp upper bound $M_{\rm new} \le \frac{2\sqrt{r_{\max}}}{3} \ell_{\rm qEFT}^3 / \ell_{\rm cEFT}^4$. | GWTC-3: $\ell_{\rm cEFT} \le 38.2\text{ km}$, $\ell_{\rm qEFT} \le 51.3\text{ km}$. LIGO O5: $\sim 12\text{–}18\text{ km}$. ET/CE single $10\,M_\odot$ BBH: $\sim 3.1\text{ km}$ ($R^3$) / $5.2\text{ km}$ ($R^4$). ET+CE 100-event light BBH stack: **$\sim 1.4\text{ km}$** ($R^3$) / **$2.7\text{ km}$** ($R^4$). LISA: weaker in absolute $\ell$ ($\sim 1.6\times 10^5\text{ km}$), unique for $\sigma_{k_2}\sim 0.02$ EMRIs & 5-decade mass scaling. |
| **Arena B: Photon–Graviton & VMB** | Exact mapping $\bar n - 1 = g_2 B^2$, $\Delta n = -2 f_2 B^2$ translates causality $|f_2| \le g_2$ directly to **$n_\parallel \ge 1$ AND $n_\perp \ge 1$** (forbidding **75.0%** of the refractive-index plane, sharp to $10^{-36}$ even with 4D gravity!). | PVLAS (2020): $6.8\times$ QED ($\sigma = 2.72 \times 10^{-23}\text{ T}^{-2}$). VMB@CERN: SNR $\sim 10$ on QED. HiBEF: SNR $\sim 4$ on QED. ATLAS/CMS pp: $\Lambda_{\rm BSM} \gtrsim 1.8\text{ TeV}$ (Run 2), $\sim 3.5\text{ TeV}$ (HL-LHC). IXPE magnetar 4U 0142+61: weak-field valid at $r_{\rm pl} \sim 300\text{ km}$ ($\Delta\phi_{\rm QED} \sim 1.7\times 10^4\text{ rad}$), while QED gravitational DH birefringence is $2.8\times 10^{-38}$ (NS) / $9.3\times 10^{-57}$ (M87*) — honestly unobservable for QED, making any observed BSM split a sharp causality test! |

### Five Subtle Literature & Convention Catches Resolved Exactly
1. **Cardoso et al. (`1808.08962`) vs. Cano et al. (`2110.11378`) vs. Caron-Huot et al. (`2201.06602`) Quartic Sign Catch (SymPy Euler–Lagrange Proof):** In mostly-plus signature $(-,+,+,+)$, integrating out a heavy scalar or axion produces $S = \frac{1}{16\pi G}\int\sqrt{-g}\,[R + \xi_1 \mathcal{C}^2 + \xi_2 \tilde{\mathcal{C}}^2 + \xi_3 \mathcal{C}\tilde{\mathcal{C}}]$ with **$\xi_1 = \frac{1}{4}\alpha_4 \ge 0$ and $\xi_2 = \frac{1}{4}\alpha_4' \ge 0$**. Our exact SymPy Euler–Lagrange variation on Schwarzschild proves this matches Cano et al. (`2110.11378`, `2502.20185`) with sign $+1$, and has the **exact opposite sign** to Cardoso et al. (`1808.08962`), who wrote $R - \mathcal{C}^2/\Lambda^6$: $\epsilon_1^{\rm CKMS} = -\xi_1/R_g^6 \le 0$ and $\epsilon_2^{\rm CKMS} = -\xi_2/(4 R_g^6) \le 0$ (accounting also for $\tilde R_{\rm CKMS} = 2\tilde R_{\rm Cano}$). Failing to invert this sign flips the entire causal Love-number and QNM quadrant!
2. **Self-Dual Decomposition Factor-of-2 Catch on $\mathcal{C}\tilde{\mathcal{C}}$ (`2201.06602` Eq. 2.11 vs. 2.13):** In Lorentzian signature $(-,+,+,+)$, $\star^2 = -1$, so $\mathcal{C} = W_+^2 + W_-^2$ and $\tilde{\mathcal{C}} = i(W_+^2 - W_-^2)$. Expanding $\xi_1 \mathcal{C}^2 + \xi_2 \tilde{\mathcal{C}}^2 + \xi_3 \mathcal{C}\tilde{\mathcal{C}} = (\xi_1 - \xi_2 + i\xi_3)W_+^4 + (\xi_1 - \xi_2 - i\xi_3)W_-^4 + 2(\xi_1+\xi_2)W_+^2 W_-^2$ proves $|\hat g_4|^2 \le g_4^2 \iff \xi_3^2 \le 4 \xi_1 \xi_2$ (fixing the stray factor of $2$ in `2201.06602` Eq. 2.11's $2\tilde\alpha_4$ relative to Eq. 2.13's $+i\tilde\alpha_4$, and tightening our exact 3D Love-number cone from $160/147$ to **$40/147$**!).
3. **Bosonic String All-Plus Tachyon Subtraction (`2103.12728` Eq. 6.7 — Cross-Audit Catch with `solver-astra`):** While the *unsubtracted* bosonic all-plus amplitude $h^{(\rm bs)}(s,u)$ has zero $O((s^2+t^2+u^2)^2)$ contact ($\hat g_4^{\rm unsub} = 0$), it possesses simple crossed tachyon poles at $s,t,u = -1$ with exact residue $\operatorname{Res}_{s=-1} h^{(\rm bs)}/(8\pi G) = -1$ (verified both symbolically and numerically to $10^{-19}$!). Subtracting these tachyons consistently with the MHV tachyon subtraction ($\delta h^{(\rm bs)} = h^{(\rm bs)} + 8\pi G\sum_{x=s,t,u} \frac{x^4}{1+x}$) shifts the quartic contact by $8\pi G(s^4+t^4+u^4) = \frac{1}{2}(8\pi G)(s^2+t^2+u^2)^2$, giving **$\hat g_4^{(\rm bs, tach.\ sub.)}/(8\pi G) = +1$** (so $\alpha_4 = 2+\zeta(3) \ne \alpha_4' = 1+\zeta(3)$, with $|\hat g_4|/g_4 = \frac{1}{3+2\zeta(3)} \approx 0.185044 < 1$). Both conventions are now explicitly recorded!
4. **Type II Superstring Eikonal vs. Finite-$\ell=2$ Isospectrality:** At $\xi_1 = \xi_2$ ($\alpha_4 = \alpha_4'$, $\hat g_4 = 0$), the $\ell^2$-growing eikonal birefringence cancels **identically** ($1152\,\epsilon_1^{\rm CKMS} = 4608\,\epsilon_2^{\rm CKMS} \iff \xi_1 = \xi_2$), preserving **eikonal isospectrality** ($\ell \to \infty$, as seen in `2110.11378` Tables 3–4 at $\ell=3,4,5$). At finite $\ell=2$, however, a sub-eikonal split persists ($\delta\omega^+ = -0.172 - 0.245i$ vs. $\delta\omega^- = -0.286 - 0.408i$, and $k_2^-/k_2^+ = 1/21$).
5. **Scalar QED Euler–Heisenberg Ratio & Birefringence Sign:** In the $(F^2)^2, (F\tilde F)^2$ basis, $\alpha_1^{\rm sQED} = \frac{7\alpha^2}{1440 m^4}$ and $\alpha_2^{\rm sQED} = \frac{\alpha^2}{1440 m^4}$, so **$\alpha_2^{\rm sQED}/\alpha_1^{\rm sQED} = 1/7$** (and in $(\vec E^2 - \vec B^2)^2, (\vec E\cdot\vec B)^2$ Weisskopf form, $C_{EB,2}/C_{EB,1} = 4/7$), compared to Spinor QED's $\alpha_2/\alpha_1 = 7/4$ ($C_{EB,2}/C_{EB,1} = 7$). Consequently, scalar QED predicts **opposite-sign vacuum magnetic birefringence** ($\Delta n^{\rm sQED} = -\frac{1}{2}\Delta n^{\rm QED}$, $n_\perp > n_\parallel$)!

---

## 1. Exact Tree-Level String Benchmarks in 4D Non-SUSY Gravity

In the canonical conventions of Caron-Huot–Li–Parra-Martínez–Simmons-Duffin ([arXiv:2201.06602](https://arxiv.org/abs/2201.06602) Eqs. 2.7–2.11, reconciled to factor $1$ with Bern–Kosmopoulos–Zhiboedov [arXiv:2103.12728](https://arxiv.org/abs/2103.12728) Appendix B, setting first spin-4 mass $M = 1$ and $8\pi G = 1$, $\alpha' = 4/M^2$):
$$f^{(p)}(s,u) = \frac{8\pi G}{stu}\,\frac{\Gamma(1-s)\Gamma(1-t)\Gamma(1-u)}{\Gamma(1+s)\Gamma(1+t)\Gamma(1+u)}\left(1 - \frac{su}{t+1}\right)^p, \qquad p \in \{0\text{ (Type II)},\; 1\text{ (Heterotic)},\; 2\text{ (Bosonic)}\}.$$
Subtracting the massless (and, for bosonic string, tachyon $-\frac{8\pi G}{t+1}$) poles per `2103.12728` Eq. (B.3) and matching $f_{\rm low} = \frac{8\pi G}{stu} + \frac{2\pi G su}{t}|\hat g_3|^2 + g_4 + g_5 t + g_6 t^2 - g_6' s u + \dots$:

| String Model ($M=1,\ 8\pi G=1$) | $\alpha_3$ ($\hat g_3$) | $g_4 / (8\pi G)$ | $\hat g_4 / (8\pi G)$ | $g_5 / (8\pi G)$ | $g_6 / (8\pi G)$ | $g_6' / (8\pi G)$ | $x = \frac{M^2 g_5}{g_4}$ | $y = \frac{M^4 g_6}{g_4}$ | $r = \frac{2\pi G M^2 |\hat g_3|^2}{g_4}$ | $g_6' / g_6$ | All 4D Bounds? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| **Type II Superstring** ($p=0$) | $0$ | $2\zeta(3) = 2.4041138063\dots$ | $0$ | $0$ | $2\zeta(5) = 2.0738555103\dots$ | $2\zeta(5)$ | $0$ | $0.8626278443\dots$ | $0$ | $1.000000$ | **PASS** |
| **Heterotic String** ($p=1$) | $0$ | $1+2\zeta(3) = 3.4041138063\dots$ | $0$ | $-1$ | $1+2\zeta(5) = 3.0738555103\dots$ | $2\zeta(3)+2\zeta(5)$ | $-0.2937622115\dots$ | $0.9029825926\dots$ | $0$ | $1.456792$ | **PASS** |
| **Bosonic String** ($p=2$, tach. sub.) | $2$ | $3+2\zeta(3) = 5.4041138063\dots$ | $+1$ (unsub. $0$) | $-3$ | $3+2\zeta(5) = 5.0738555103\dots$ | $2+4\zeta(3)+2\zeta(5)$ | $-0.5551326466\dots$ | $0.9388876127\dots$ | $0.1850442155\dots$ | $1.750559$ | **PASS** |

- **Exact 100-digit Gamma-function checks:** Direct numerical evaluation of $\delta f^{(p)}(s,u)$ at $|s|,|t| \sim 10^{-12}$ matches the symbolic Taylor polynomial to $\le 1.6 \times 10^{-35}$, and matches `solver-astra`'s `phase6_real_4d_bounds.json` to **$3.2 \times 10^{-67}$**.
- **Helicity & isospectrality anatomy:**
  - **Type II:** $g = h = 0$ identically (SUSY Ward identity); $\alpha_4 = \alpha_4' = \zeta(3)/M^6$.
  - **Heterotic:** Right-moving superstring KLT factor enforces $g^{(\rm hs)} = h^{(\rm hs)} = 0$ identically at tree level ($\alpha_3 = 0$, $\hat g_4 = 0$, $\alpha_4 = \alpha_4' = \frac{1+2\zeta(3)}{2M^6}$). The massless pole $-\frac{8\pi G}{t}$ in $f^{(\rm hs)}$ comes from **both** dilaton ($\phi R^2$) and axion ($a R\tilde R$), which **add** in $f^{(\rm hs)}$ and **cancel identically** in $h^{(\rm hs)} = 0$.
  - **Bosonic:** ALL THREE helicity amplitudes are nonzero! $g^{(\rm bs)} = \frac{8\pi G}{stu}\text{VS}_{\rm core} \implies \hat g_3 = \alpha_3 = 2/M^4$ ($\frac{1}{8}\alpha'^2$), matching both the $R^3$-squared pole $+\frac{8\pi G su}{t}$ in $f^{(\rm bs)}$ and the $O(stu)$ coefficient in $h^{(\rm bs)} = 32\pi G\,stu + \dots = \underbrace{80\pi G\,stu}_{R^3} \underbrace{- 48\pi G\,stu}_{\text{scalar dilaton}}$. For the quartic flip coupling $\hat g_4$: the *unsubtracted* all-plus amplitude has zero $O((s^2+t^2+u^2)^2)$ term ($\hat g_4^{\rm unsub} = 0$, $\alpha_4 = \alpha_4'$), **whereas** subtracting the crossed all-plus tachyon poles $-8\pi G\sum_{x=s,t,u} x^4/(1+x)$ (exact residue $-1$ at $s=-1$, per `2103.12728` Eq. 6.7) to match the MHV tachyon subtraction adds $+\frac{1}{2}(8\pi G)(s^2+t^2+u^2)^2$, yielding **$\hat g_4^{(\rm bs, tach.\ sub.)}/(8\pi G) = +1$** ($\alpha_4 M^6 = 2+\zeta(3) \approx 3.2021$, $\alpha_4' M^6 = 1+\zeta(3) \approx 2.2021$, $|\hat g_4|/g_4 = 0.185044 < 1$). Its cubic ratio $r = \frac{1}{3+2\zeta(3)} \approx 0.185044$ sits comfortably inside all 4D cubic walls: elementary $r \le 1$, Lean-ready 2-null $r \le 13/15 \approx 0.8667$, degree-4 continuum $r \le 0.807899$, and degree-6 $r \le 0.725529$.

---

## 2. Exact 1-Loop Massive Matter Benchmarks in 4D Gravity & Standard Model Census

Using the exact supersymmetric decomposition of Bern–Kosmopoulos–Zhiboedov (`2103.12728` Eqs. 2.21, 3.24–3.25) converted identically to `2201.06602` ($\alpha_3 = \frac{G}{\pi m^2} c_{\beta_{R^3}}$, $g_4 = \frac{4 G^2}{m^4} c_{g_4}$, $\hat g_4 = \frac{4 G^2}{m^4} c_{\hat g_4}$, $\alpha_4 = \frac{G}{4\pi m^4}(c_{g_4}+c_{\hat g_4})$, $\alpha_4' = \frac{G}{4\pi m^4}(c_{g_4}-c_{\hat g_4})$, threshold mass $M = 2m$):

| Massive Particle Species (mass $m$) | dof | $\frac{\pi m^2}{G}\alpha_3$ | $\frac{m^4}{G^2} g_4$ | $\frac{m^4}{G^2} \hat g_4$ | $\frac{M^4}{G^2} g_4$ ($M=2m$) | $\frac{\pi m^4}{G}\alpha_4$ | $\frac{\pi m^4}{G}\alpha_4'$ | $\hat g_4 / g_4$ | $\alpha_4 / \alpha_4'$ | $|\hat g_4| \le g_4$? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| **Real scalar** ($s=0$) | 1 | $+\frac{1}{5040}$ | $\frac{1}{1575}$ | $+\frac{1}{1890}$ | $\frac{16}{1575}$ | $\frac{11}{151200}$ | $\frac{1}{151200}$ | $+\frac{5}{6}$ ($+0.8333$) | $11$ | **PASS** |
| **Complex scalar** ($s=0$) | 2 | $+\frac{1}{2520}$ | $\frac{2}{1575}$ | $+\frac{1}{945}$ | $\frac{32}{1575}$ | $\frac{11}{75600}$ | $\frac{1}{75600}$ | $+\frac{5}{6}$ ($+0.8333$) | $11$ | **PASS** |
| **Weyl / Majorana fermion** ($s=\tfrac12$) | 2 | $-\frac{1}{2520}$ | $\frac{29}{12600}$ | $-\frac{1}{945}$ | $\frac{58}{1575}$ | $\frac{47}{604800}$ | $\frac{127}{604800}$ | $-\frac{40}{87}$ ($-0.4598$) | $\frac{47}{127}$ | **PASS** |
| **Dirac fermion** ($s=\tfrac12$, e.g. $e^-$) | 4 | $-\frac{1}{1260}$ | $\frac{29}{6300}$ | $-\frac{2}{945}$ | $\frac{116}{1575}$ | $\frac{47}{302400}$ | $\frac{127}{302400}$ | $-\frac{40}{87}$ ($-0.4598$) | $\frac{47}{127}$ | **PASS** |
| **2-dof Vector** ($s=1$, IR-mass $\gamma, g$) | 2 | $+\frac{1}{2520}$ | $\frac{29}{3150}$ | $+\frac{1}{945}$ | $\frac{232}{1575}$ | $\frac{97}{151200}$ | $\frac{11}{21600}$ | $+\frac{10}{87}$ ($+0.1149$) | $\frac{97}{77}$ | **PASS** |
| **Massive Proca Vector** ($s=1$, $Z^0$) | 3 | $+\frac{1}{1680}$ | $\frac{31}{3150}$ | $+\frac{1}{630}$ | $\frac{248}{1575}$ | $\frac{1}{1400}$ | $\frac{13}{25200}$ | $+\frac{5}{31}$ ($+0.1613$) | $\frac{18}{13}$ | **PASS** |
| **Massive Gravitino** ($s=\tfrac32$) | 4 | $-\frac{1}{1260}$ | $\frac{419}{6300}$ | $-\frac{2}{945}$ | $\frac{1676}{1575}$ | $\frac{5021}{302400}$ | $\frac{5035}{302400}$ | $-\frac{40}{1257}$ ($-0.0318$) | $\frac{5021}{5035}$ | **PASS** |
| **Massive Spin-2** ($s=2$) | 5 | $+\frac{1}{1008}$ | $\frac{5399}{3150}$ | $+\frac{1}{378}$ | $\frac{43192}{1575}$ | $\frac{64799}{151200}$ | $\frac{64777}{151200}$ | $+\frac{25}{16197}$ ($+0.0015$) | $\frac{64799}{64777}$ | **PASS** |

- **Honest Standard Model Pure-Gravity Scale Check:** Converting $\ell_{\rm cEFT} = (|\alpha_3|/6)^{1/4}$ and $\ell_{\rm qEFT} = ((\alpha_4+\alpha_4')/4)^{1/6}$ into meters:
  - **Electron ($m_e = 0.511\text{ MeV}$, Dirac):** $\ell_{\rm cEFT} = 8.80 \times 10^{-15}\text{ m}$, $\ell_{\rm qEFT} = 5.45 \times 10^{-17}\text{ m}$.
  - **Neutrino ($m_\nu = 0.05\text{ eV}$, Dirac / Majorana):** $\ell_{\rm cEFT} = 2.81 \times 10^{-11}\text{ m}$ ($2.37 \times 10^{-11}\text{ m}$ Majorana), $\ell_{\rm qEFT} = 1.18 \times 10^{-12}\text{ m}$.
  - **Physical takeaway (ZERO Sci-Fi BS):** Even the lightest Standard Model neutrino generates $\ell_{\rm cEFT} \sim 10^{-14}\text{ km}$, **14 orders of magnitude below** 3G gravitational-wave sensitivity ($\sim 1\text{–}3\text{ km}$). Any detection of $R^3$ or $R^4$ in gravitational waves is therefore **unambiguously Beyond-the-Standard-Model strong-field physics** — and our causal bounds sharply test whether such new physics can arise from any local, causal, unitary 4D UV completion!

---

## 3. Exact 4D Einstein–Maxwell Benchmarks (Our Actual Universe: QED + GR below $m_e = 0.511\text{ MeV}$)

### 3.1 Clean Reconciliation of All Euler–Heisenberg & Drummond–Hathrell Conventions
In the canonical HMRV action ([arXiv:2203.08164](https://arxiv.org/abs/2203.08164) Eq. 1.1, mostly-plus, Heaviside–Lorentz units):
$$\mathcal{L}_{\rm EM} = \sqrt{-g}\left[\frac{M_{\rm Pl}^2}{2} R - \frac{1}{4} F_{\mu\nu} F^{\mu\nu} + \alpha_1 (F_{\mu\nu} F^{\mu\nu})^2 + \alpha_2 (F_{\mu\nu} \tilde F^{\mu\nu})^2 + \beta W_{\mu\nu\rho\sigma} F^{\mu\nu} F^{\rho\sigma} + \dots\right],$$
with $16\alpha_1 = g_2 + f_2$, $16\alpha_2 = g_2 - f_2$, $h_2 = \beta / M_{\rm Pl}^2$. Because $F^2 = 2(\vec B^2 - \vec E^2)$ and $F\tilde F = -4\vec E\cdot\vec B$:
- **Convention A (`2203.08164` / `1407.7865`):** $\alpha_1 (F^2)^2 + \alpha_2 (F\tilde F)^2$.
- **Convention B ($\frac{1}{4}$ normalization):** $\frac{c_1}{4}(F^2)^2 + \frac{c_2}{4}(F\tilde F)^2 \implies c_1 = 4\alpha_1,\ c_2 = 4\alpha_2,\ c_2/c_1 = \alpha_2/\alpha_1$.
- **Convention C (Heisenberg–Euler 1936 in $\vec E, \vec B$):** $C_{EB,1}(\vec E^2 - \vec B^2)^2 + C_{EB,2}(\vec E\cdot\vec B)^2 \implies C_{EB,1} = 4\alpha_1,\ C_{EB,2} = 16\alpha_2$.
- **Drummond–Hathrell (1980) local curvature-photon action:** $\mathcal{L}_{\rm DH} = a\, R F^2 + b\, R_{\mu\nu} F^{\mu\rho} F^\nu{}_\rho + c\, R_{\mu\nu\rho\sigma} F^{\mu\nu} F^{\rho\sigma}$ with common scale $\xi_{\rm DH}^2 \equiv \frac{\alpha}{90\pi m_e^2}$, related to HMRV's amplitude coupling by **$\beta_{\rm HMRV} = \frac{1}{2} c$** and shifting $g_2$ via Einstein's equations by $\Delta g_2 = 16(-\frac{b}{4}-\frac{c}{2})/M_{\rm Pl}^2$.

| 1-Loop Charged Species | $\alpha_1 / \frac{\alpha^2}{m^4}$ | $\alpha_2 / \frac{\alpha^2}{m^4}$ | $c_1, c_2$ (Conv. B) | $\alpha_2/\alpha_1$ | $g_2 / \frac{\alpha^2}{m^4}$ | $f_2 / \frac{\alpha^2}{m^4}$ | $f_2 / g_2$ | DH $(a, b, c) / \frac{\alpha}{\pi m^2}$ | $\beta_{\rm HMRV} / \frac{\alpha}{\pi m^2}$ | $\frac{(\pi\beta)^2}{\frac{1}{92160} g_2}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Spinor QED ($e^-$)** | $\frac{1}{90}$ | $\frac{7}{360}$ | $\frac{2}{45},\ \frac{7}{90}$ | $\frac{7}{4}$ | $\frac{11}{45}$ ($\hat g_2 = \frac{176}{45}$) | $-\frac{1}{15}$ ($\hat f_2 = -\frac{16}{15}$) | $-\frac{3}{11}$ | $\left(-\frac{1}{144}, +\frac{13}{360}, -\frac{1}{360}\right)$ | $-\frac{1}{720}$ ($\hat\beta = -\frac{1}{180\pi}$) | $\frac{8}{11} < 1$ |
| **Scalar QED** | $\frac{7}{1440}$ | $\frac{1}{1440}$ | $\frac{7}{360},\ \frac{1}{360}$ | $\frac{1}{7}$ | $\frac{2}{45}$ ($\hat g_2 = \frac{32}{45}$) | $+\frac{1}{30}$ ($\hat f_2 = +\frac{8}{15}$) | $+\frac{3}{4}$ | $\left(+\frac{1}{288}, +\frac{1}{360}, +\frac{1}{720}\right)$ | $+\frac{1}{1440}$ ($\hat\beta = +\frac{1}{360\pi}$) | **$1$ (SAT!)** |
| **SM $W^\pm$ boson** | $\frac{29}{160}$ | $\frac{27}{160}$ | $\frac{29}{40},\ \frac{27}{40}$ | $\frac{27}{29}$ | $\frac{14}{5}$ | $+\frac{1}{10}$ | $+\frac{1}{28}$ | — | — | — |

### 3.2 Explicit Verification That Real-World QED + GR Satisfies Every 4D Bound
Using CODATA 2022 ($\alpha = 7.2973525643 \times 10^{-3}$, $m_e = 0.51099895000\text{ MeV}$, $M = 2 m_e = 1.0219979\text{ MeV}$, $M_{\rm Pl} = 2.435364 \times 10^{21}\text{ MeV}$, $H_0 = 1.44 \times 10^{-39}\text{ MeV}$, $\log(M/H_0) = 89.46$):
1. **Elastic positivity & HMRV gravitational floor (`2203.08164` Eq. 5.1):**
   $$g_2^{\rm QED} = 1.90911 \times 10^{-4}\text{ MeV}^{-4} \;\gg\; g_{2,\min}^{\rm HMRV} = -\frac{24.2571}{M^2 M_{\rm Pl}^2}\log\frac{M}{H_0} = -3.503 \times 10^{-40}\text{ MeV}^{-4}$$
   (The gravitational weakening is **$5.4 \times 10^{35}\times$ smaller** than QED!)
2. **Helicity / polarization cone:** $|f_2^{\rm QED}|/g_2^{\rm QED} = 3/11 = 0.27273 < 1$ ($\alpha_1^{\rm QED} = 8.6778 \times 10^{-6}\text{ MeV}^{-4} > 0$, $\alpha_2^{\rm QED} = 1.5186 \times 10^{-5}\text{ MeV}^{-4} > 0$).
3. **Black-hole Weak Gravity Conjecture (electric, magnetic, dyonic):**
   $4\alpha_1^{\rm QED} \pm \beta^{\rm QED}/M_{\rm Pl}^2 = 3.47111 \times 10^{-5}\text{ MeV}^{-4} (1 \mp 6.01 \times 10^{-44}) > 0$, $\alpha_2^{\rm QED} > 0$, and electron charge-to-mass ratio $z_e = \frac{\sqrt{2} e M_{\rm Pl}}{m_e} = 2.041 \times 10^{21} \gg 2$ (Cheung–Remmen) $\gg 1$ (WGC).
4. **Screened Drummond–Hathrell bound (`phase6_lean_certs.json` `em_screened_DH`):**
   $\frac{\beta^2 M^2 / M_{\rm Pl}^2}{g_2} = 1.408 \times 10^{-49} \ll \frac{44}{45} = 0.9778$ (49 orders of magnitude headroom!).
5. **Exact 1-loop gravity–photon cross-matching & Cauchy–Schwarz (`QED_GR_massive_matching`):**
   $$\frac{g_4^{\rm grav}}{G^2} = \frac{3}{140}\frac{g_2}{\alpha^2} + \frac{1}{105}\frac{f_2}{\alpha^2} = \frac{116}{1575 M^4} = \frac{29}{6300 m_e^4} = 0.06751145\text{ MeV}^{-4}, \qquad \frac{(\pi\beta)^2}{\frac{1}{92160} g_2} = \frac{8}{11} \le 1$$
   (Exact to 50+ digits against `solver-astra`'s `phase6_real_4d_bounds.json`!).

---

## 4. Arena A — Gravitational-Wave Black-Hole Ringdown & Tidal Love Numbers

### 4.1 Exact Causal-vs-Forbidden Observable Cones (Schwarzschild $\ell=2$, Pure Even $R^4$: $\alpha_3 = 0$)
Using our SymPy-verified sign dictionary ($\lambda_{\rm ev} = -\frac{1}{6}\alpha_3$, $\lambda_{\rm odd} = -\frac{1}{6}\tilde\alpha_3$, $\xi_1 = \frac{1}{4}\alpha_4 \ge 0$, $\xi_2 = \frac{1}{4}\alpha_4' \ge 0$, $\xi_3 = \frac{1}{4}\tilde\alpha_4$, $\xi_3^2 \le 4\xi_1\xi_2$), the published $\ell=2$ fundamental Schwarzschild QNM shifts of Cano et al. (`2110.11378`, cross-checked to 1–5% against Cardoso et al. `1808.08962` and de Rham et al. `2005.13923`) and exact static quadrupolar Love numbers of Cano & David (`2502.20185`, cross-checked against `1808.08962` and `2211.14325`) map our 4D causality cone directly into observable space ($R_g \equiv G M_{\rm BH}/c^2$):

| Observable Plane | Exact Map from $(\xi_1, \xi_2, \xi_3)$ | Exact Causal Cone ($\xi_1, \xi_2 \ge 0,\ \xi_3^2 \le 4\xi_1\xi_2$) | Forbidden Fraction of Plane |
|---|---|---|---|
| **QNM Real Frequency Shift** $(R_g\,\text{Re}\,\delta\omega_2^+, R_g\,\text{Re}\,\delta\omega_2^-)$ | $(-0.172\,\xi_1,\; -0.079\,\xi_1 - 0.207\,\xi_2)/R_g^6$ | $\text{Re}\,\delta\omega_2^+ \le 0$ AND $\text{Re}\,\delta\omega_2^- \le 0.4593\,\text{Re}\,\delta\omega_2^+ \le 0$ | **81.84%** ($294.6^\circ / 360^\circ$) |
| **QNM Damping Rate Shift** $(R_g\,\delta\Gamma_2^+, R_g\,\delta\Gamma_2^-)$ | $(+0.245\,\xi_1,\; +0.054\,\xi_1 + 0.354\,\xi_2)/R_g^6$ | $\delta\Gamma_2^+ \ge 0$ AND $\delta\Gamma_2^- \ge 0.2204\,\delta\Gamma_2^+ \ge 0$ | **77.62%** ($279.4^\circ / 360^\circ$) |
| **Static Quadrupole Love Numbers (2D)** $(k_2^+, k_2^-)$ | $\left(\frac{1008}{25}\xi_1,\; -\frac{432}{25}\xi_1 + \frac{96}{5}\xi_2\right)/R_g^6$ | **$k_2^+ \ge 0$ AND $7 k_2^- + 3 k_2^+ \ge 0$** (Type II: $k_2^-/k_2^+ = \frac{1}{21}$; universal $k_3^+/k_2^+ = \frac{275}{7}$) | **68.56%** ($246.8^\circ / 360^\circ$) |
| **3D Parity-Violating Love Cone** $(k_2^+, k_2^-, k_2^{\rm mix})$ | $k_2^{\rm mix} = -\frac{96}{5}\xi_3 / R_g^6$ | **$(k_2^{\rm mix})^2 \le \frac{40}{147}\, k_2^+\,(7 k_2^- + 3 k_2^+)$**, $k_2^+ \ge 0$, $7 k_2^- + 3 k_2^+ \ge 0$ | Entire exterior of 3D elliptic cone |

### 4.2 Falsifiable Correlated $R^3 \to R^4$ Prediction & Model-Independent $M_{\rm new}$ Upper Bound
From our Lean-ready 2-null cubic-quartic bound $r = \frac{2\pi G M^2 |\hat g_3|^2}{g_4} \le r_{\max}$ ($r_{\max} = \frac{13}{15} \approx 0.8667$; continuum deg-4 $0.807899$; deg-6 $0.725529$), writing $\ell_{\rm cEFT} = (\lambda_{\rm ev}^2 + \lambda_{\rm odd}^2)^{1/8}$ and $\ell_{\rm qEFT} = (\xi_1 + \xi_2)^{1/6}$:
$$\boxed{\;\ell_{\rm qEFT}^6 \;\ge\; \frac{9}{4 r_{\max}}\,\ell_{\rm cEFT}^8\, M_{\rm new}^2 \quad \Longleftrightarrow \quad M_{\rm new} \;\le\; \frac{2\sqrt{r_{\max}}}{3}\,\frac{\ell_{\rm qEFT}^3}{\ell_{\rm cEFT}^4}\;}$$
with prefactor $\frac{2\sqrt{r_{\max}}}{3} = 0.6206$ (Lean-ready $13/15$) or $0.5679$ (deg-6 $0.725529$).
- **Concrete ET/CE Falsification Protocol:**
  1. **Direct falsification:** Detecting a pure-$R^4$ ringdown shift or static Love number in the Lean-forbidden region ($k_2^+ < 0$, or $7 k_2^- + 3 k_2^+ < 0$, or $\text{Re}\,\delta\omega_2^+ > 0$ with $R_g^{-6}$ mass scaling, or $(k_2^{\rm mix})^2 > \frac{40}{147} k_2^+(7 k_2^- + 3 k_2^+)$) directly falsifies local, causal, unitary 4D quantum gravity!
  2. **Mandatory correlated prediction:** If ET/CE detects a cubic $R^3$ scale $\ell_{\rm cEFT} = 2.0\text{ km}$ (via $M_{\rm BH}^{-4}$ scaling and opposite-sign polar/axial split $\delta\omega^+_{\rm ev} = -0.137+0.161i$ vs. $\delta\omega^-_{\rm ev} = +0.244-0.130i$) and bounds $\ell_{\rm qEFT} \le 3.0\text{ km}$, our theorem **mandates** new higher-spin ($J \ge 4$) UV states below **$M_{\rm new} \le 1.05\text{ km}^{-1} = 2.07 \times 10^{-10}\text{ eV}$** ($\lambda_{\rm new} = M_{\rm new}^{-1} \ge 0.955\text{ km}$)!

### 4.3 Quantitative GW Detector Sensitivity Budget (Honest Physical Units)

| Observatory / Dataset | Target BH ($M_f,\ R_g$) | $f_{220}^{\rm Schw}$ / $\tau_{220}^{\rm Schw}$ | Ringdown SNR ($\sigma_{\delta f/f}^{90\%}$) | $\ell_{\rm cEFT}$ Reach ($R^3$) | $\ell_{\rm qEFT}$ Reach ($R^4$) | $M_{\rm new} = \hbar c/\ell_{\rm cEFT}$ | Inspiral Love Reach ($\sigma_{k_2} \to \ell_{\rm cEFT}, \ell_{\rm qEFT}$) |
|---|---|---:|---:|---:|---:|---:|---:|
| **GWTC-3** (Published, `2205.05132`) | $62\,M_\odot$ ($91.6\text{ km}$) | $195\text{ Hz}$ / $3.43\text{ ms}$ | $10$ ($5.5\%$) | **$38.2\text{ km}$** (model $39.5$) | **$51.3\text{ km}$** (model $52.0$) | $5.0 \times 10^{-12}\text{ eV}$ | — |
| **LIGO O5** (A+/A# golden BBH) | $25\,M_\odot$ ($36.9\text{ km}$) | $483\text{ Hz}$ / $1.38\text{ ms}$ | $25$ ($2.0\%$) | **$12.4\text{ km}$** (Schw $15.4$) | **$17.7\text{ km}$** (Schw $21.9$) | $1.6 \times 10^{-11}\text{ eV}$ | $\sigma_{k_2}\!\sim\!10 \to 28.5,\ 29.3\text{ km}$ |
| **ET / CE** (single golden $10\,M_\odot$) | $10\,M_\odot$ ($14.8\text{ km}$) | $1207\text{ Hz}$ / $0.55\text{ ms}$ | $150$ ($0.3\%$) | **$3.1\text{ km}$** (Schw $3.8$) | **$5.2\text{ km}$** (Schw $6.4$) | $6.4 \times 10^{-11}\text{ eV}$ | $\sigma_{k_2}\!\sim\!0.5 \to 5.4,\ 7.1\text{ km}$ |
| **ET + CE** (100-event light BBH stack) | $7\,M_\odot$ ($10.3\text{ km}$) | $1725\text{ Hz}$ / $0.39\text{ ms}$ | $400$ ($0.05\%$) | **$1.4\text{ km}$** (Schw $1.7$) | **$2.7\text{ km}$** (Schw $3.3$) | $1.4 \times 10^{-10}\text{ eV}$ | $\sigma_{k_2}\!\sim\!0.1 \to 2.5,\ 3.8\text{ km}$ |
| **LISA** (SMBH $10^6 M_\odot$ & EMRI) | $10^6\,M_\odot$ ($1.48\!\times\!10^6\text{ km}$) | $12.1\text{ mHz}$ / $55.4\text{ s}$ | $3000$ ($0.02\%$) | $1.56 \times 10^5\text{ km}$* | $3.29 \times 10^5\text{ km}$* | $1.3 \times 10^{-15}\text{ eV}$* | $\sigma_{k_2}\!\sim\!0.02$ (EMRI ECOs & 5-decade scaling!) |

*\*Honest scope note: Because curvature scales as $R_g^{-2}$, LISA's $10^6\,M_\odot$ SMBHs are weaker in absolute $\ell_{\rm EFT}$ than ET/CE's $10\,M_\odot$ BHs, but provide $\sigma_{k_2} \sim 0.02$ precision on EMRIs and a 5-order-of-magnitude mass lever arm to separate $R^3$ ($M^{-4}$), $R^4$ ($M^{-6}$), and horizon-scale ECOs ($M^0$).*

---

## 5. Arena B — Photon–Graviton / Vacuum Birefringence & Light-by-Light Scattering

### 5.1 Exact Mapping from $(g_2, f_2, \beta)$ to Laboratory & Astrophysical Observables
1. **Vacuum Magnetic Birefringence (weak transverse static $B_0$):**
   $$n_\parallel - 1 = 16\alpha_2 B_0^2 = (g_2 - f_2) B_0^2, \qquad n_\perp - 1 = 16\alpha_1 B_0^2 = (g_2 + f_2) B_0^2$$
   $$\bar n - 1 = \frac{n_\parallel + n_\perp}{2} - 1 = +g_2 B_0^2, \qquad \Delta n \equiv n_\parallel - n_\perp = 16(\alpha_2 - \alpha_1) B_0^2 = -2 f_2 B_0^2.$$
   - **QED exact values ($B_c = 4.414005 \times 10^9\text{ T}$):** $(n_\parallel - 1)/B^2 = 9.2727 \times 10^{-24}\text{ T}^{-2}$, $(n_\perp - 1)/B^2 = 5.2987 \times 10^{-24}\text{ T}^{-2}$, **$\Delta n_{\rm QED}/B^2 = \frac{\alpha}{30\pi B_c^2} = 3.9740 \times 10^{-24}\text{ T}^{-2}$** ($\approx 4.0 \times 10^{-24}\text{ T}^{-2}$), $(\bar n_{\rm QED} - 1)/B^2 = 7.2857 \times 10^{-24}\text{ T}^{-2}$.
   - **Exact Causal Cone:** $|f_2| \le g_2 \iff \bar n - 1 \ge \frac{1}{2}|\Delta n| \ge 0 \iff$ **$n_\parallel \ge 1$ AND $n_\perp \ge 1$** (forbids **75.0%** of the $(n_\parallel - 1, n_\perp - 1)$ plane; 4D gravity weakens this by at most $10^{-36}$ at the electron scale!).
2. **Low-Energy Light-by-Light Total Cross Section (Karplus–Neuman 1951 verified symbolically):**
   $$\sigma_{\rm tot}(s) = \frac{7}{320\pi}(g_2^2 + 2 f_2^2)\, s^3 = \frac{7}{5\pi}(3\alpha_1^2 - 2\alpha_1\alpha_2 + 3\alpha_2^2)\, s^3 \;\xrightarrow{\rm QED}\; \frac{973}{10125\pi}\,\frac{\alpha^4 \omega^6}{m_e^8}.$$
   For any measured $\sigma_{\rm tot}$, causality $|f_2| \le g_2$ pins $g_2^2 \in [\frac{1}{3}, 1]\cdot(g_2^2 + 2 f_2^2)$.
3. **Gravitational Polarization Birefringence (Drummond–Hathrell $c\, R_{\mu\nu\rho\sigma} F^{\mu\nu} F^{\rho\sigma}$):**
   For photons orbiting transversely at radius $r$ around mass $M$ ($R_g = G M/c^2$):
   $$\Delta v_{\rm grav} = v_{\rm tangential} - v_{\rm radial} = -24 c\,\frac{R_g}{r^3} \;\xrightarrow{\rm QED}\; +\frac{\alpha}{15\pi}\left(\frac{\lambda_e}{r}\right)^2\frac{R_g}{r}.$$

### 5.2 Quantitative Experimental Sensitivity Budget (Laboratory, Collider & Astrophysics)

| Experiment / Observatory | Regime & Apparatus | Sensitivity / Measured Value | QED Comparison / BSM Scale Reach | Causality Role |
|---|---|---|---|---|
| **PVLAS (2020 Final)** | $B = 2.5\text{ T}$, 1064 nm cavity | $\Delta n/B^2 = (1.92 \pm 2.72)\times 10^{-23}\text{ T}^{-2}$ | $6.8\times$ above QED; 95% CL $|\Delta n/B^2| < 7.25 \times 10^{-23}\text{ T}^{-2}$ ($M/\sqrt{g} \gtrsim 1.7\text{ GeV}$ tree-level) | Gold-standard optical bound on $|f_2^{\rm BSM}|$ |
| **VMB@CERN** (Proposed) | LHC $9\text{ T}$ dipole, $L=14.3\text{ m}$ | $\sigma_{\Delta n/B^2} \approx 4.0 \times 10^{-25}\text{ T}^{-2}$ | **SNR $\sim 10$ on QED** (~10% measurement of $\Delta n_{\rm QED}$) | First precision lab test of QED + sub-QED BSM sign |
| **HiBEF** (European XFEL) | $12.9\text{ keV}$ X-ray + 300 TW laser | $\sigma_{\Delta n/B^2} \approx 1.0 \times 10^{-24}\text{ T}^{-2}$ | **SNR $\sim 4$ on QED** ($3\text{–}5\sigma$ discovery target) | Independent high-frequency X-ray polarimetry test |
| **LUXE** (DESY / XFEL) | $16.5\text{ GeV}\ e^-$ + 40–350 TW laser | $\chi_e \sim 1\text{–}3$ (strong-field non-pert. QED) | Non-perturbative Breit–Wheeler + MeV–GeV ALP $\gamma\gamma$ | Probes $E \sim m_e$ threshold where EFT breaks down |
| **ATLAS / CMS** (Pb+Pb & pp) | Pb+Pb $5.02\text{ TeV}$ (`2008.05355`); pp $13\text{ TeV}$ | $\sigma_{\rm fid}^{\rm PbPb} = 120 \pm 17 \pm 13 \pm 4\text{ nb}$ (SM $80\pm 8$); pp $|\alpha_i| \lesssim 10^{-13}\text{ GeV}^{-4}$ | $M_{\rm BI} \gtrsim 100\text{ GeV}$ (Pb+Pb); **$\Lambda_{\rm BSM} \gtrsim 1.8\text{ TeV}$** (Run 2 pp), **$\sim 3.5\text{ TeV}$** (HL-LHC) | High-energy test of $g_2^2 + 2 f_2^2$ at TeV scale |
| **IXPE** (Magnetar 4U 0142+61) | $2\text{–}8\text{ keV}$ X-rays, $B_{\rm surf} \approx 1.3\times 10^{10}\text{ T} \approx 3 B_c$ | Weak-field valid at $r_{\rm pl} \sim 300\text{ km}$: $B/B_c \approx 1.9\times 10^{-4}$ | $\Delta n_{\rm QED}(300\text{ km}) \approx 2.75\times 10^{-12}$, **$\Delta\phi_{\rm QED} \approx 1.67 \times 10^4\text{ rad} \gg 1$** | Astrophysical confirmation of magnetic QED VMB |
| **IXPE / XRB** (Grav. DH) | $1.4\,M_\odot$ NS ($12\text{ km}$) / $10\,M_\odot$ BH ($3 R_g$), $4\text{ keV}$ | QED $\Delta n_{\rm DH} = 2.8\times 10^{-38}$ (NS) / $3.9\times 10^{-39}$ (BH) | BSM 1-rad phase shift: $\sqrt{|c|} \sim 0.38\text{–}0.52\text{ mm}$ ($M_{\rm BSM} \sim 4\text{–}5 \times 10^{-4}\text{ eV}$) | **Causality No-Go** if observed with SM-like $F^4$! |
| **EHT** (Sgr A* & M87*) | $230\text{ GHz}$ VLBI polarimetry at $r = 3 R_g$ | QED $\Delta n_{\rm DH} = 2.1\times 10^{-50}$ (Sgr A*) / $9.3\times 10^{-57}$ (M87*) | BSM 5% ring split: $\sqrt{|c|} \sim 1.5\times 10^6\text{ km}$ (Sgr A*) / $2.3\times 10^9\text{ km}$ (M87*) | **Causality No-Go** if observed with SM-like $F^4$! |

- **Honest Astrophysical No-Go Synthesis:** QED Drummond–Hathrell gravitational birefringence is $10^{-38}$–$10^{-57}$ (completely unobservable). By our Lean-certified Einstein–Maxwell causality bound (`em_screened_DH`: $|\beta| \lesssim O(1)/M_{\rm new}^2$), any BSM Weyl-photon coupling large enough to produce a 5% EHT photon-ring polarization split or a 1-rad IXPE gravitational phase shift requires an ultralight UV cutoff ($M_{\rm new} \lesssim 10^{-4}\text{ eV}$ for IXPE, $10^{-16}\text{–}10^{-19}\text{ eV}$ for EHT), already excluded by PVLAS/LHC unless decoupled from $F^4$ — so observing gravitational polarization splitting alongside SM-like $F^4$ would directly falsify local causal unitary 4D Einstein–Maxwell EFT!

---

## 6. Verification Ledger (`phase6_sm_benchmarks.py`)

- **Command:** `research/grav-smatrix-bootstrap/python/.venv/bin/python research/grav-smatrix-bootstrap/python/track2/phase6_sm_benchmarks.py`
- **Result:** **139 / 139 PASS**, exit code `0`, runtime `0.60 s`.
- **Coverage:**
  - Block 1 (Strings): 54/54 checks (symbolic Mandelstam/power-sum identities, 100-digit Gamma-function expansion vs. exact $\zeta(3), \zeta(5)$ formulas to $10^{-35}$, symbolic & 20-digit numerical $h^{(\rm bs)}$ tachyon-pole residue & subtraction giving $\hat g_4/(8\pi G) = +1$, all 4D bounds, $10^{-67}$ cross-check with `solver-astra`).
  - Block 2 (1-Loop Matter Gravity): 30/30 checks (exact `susyGR` assembly for all 8 species, positivity cone, exact match to `solver-astra` electron/complex-scalar values to $10^{-50}$, SM physical length scales).
  - Block 3 (4D Einstein–Maxwell / QED + GR): 33/33 checks (Spinor QED, Scalar QED, $W^\pm$, all 3 EH conventions, Drummond–Hathrell $(a,b,c)$ vs. HMRV $\beta$, Karplus–Neuman exact $\frac{973}{10125\pi}$, SI $\Delta n_{\rm QED}/B^2$, all 4D WGC/HMRV/Cauchy–Schwarz/screened-DH bounds).
  - Block 4 (Symbolic BH EFT Sign Proof): 7/7 checks (SymPy Euler–Lagrange variation of $R + c_3 R^3 + c_4 \mathcal{C}^2$ on Schwarzschild, Type II eikonal isospectrality, Lorentzian self-dual decomposition of $\mathcal{L}_{(8)}$).
  - Block 5 (Arena A — GW Ringdown & Love): 11/11 checks (Cano vs. Cardoso vs. de Rham QNM cross-checks, exact Love cones $7 k_2^- + 3 k_2^+ \ge 0$ and $(k_2^{\rm mix})^2 \le \frac{40}{147} k_2^+(7 k_2^- + 3 k_2^+)$, GWTC-3 reproduction, ET/CE reach).
  - Block 6 (Arena B — Photon–Graviton & VMB): 4/4 checks (SI $\leftrightarrow$ natural-unit $1\text{ T}^2$ conversion to $10^{-8}$, IXPE magnetar weak-field check at $r_{\rm pl} = 300\text{ km}$, NS & M87* QED DH ceilings).
