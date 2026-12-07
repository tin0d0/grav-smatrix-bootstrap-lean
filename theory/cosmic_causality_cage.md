# Phase 11: the causality cage for $F(\phi)R+K(\phi,X)$ dark energy

Owner: `theorist-fable`. Check: `theory/verify/verify_cosmic_cage.py` (41 checks, exit 0, 2 s). "✔Xn" refers to a check of the script.

## 0. Verdict

| Asked | Answer | Status |
|---|---|---|
| Exact identity linking a phantom interval to the Planck-mass drift, for every $F$, $K$ | **Theorem 1**: a linear second-order differential inequality for $D=F/F_*-1$ with the observed $3(1+w_{\rm eff})\Omega_{\rm DE}$ as source. It is also sufficient: every $F$ obeying it strictly is realised by a canonical theory. | exact; equations derived from the action ✔E1–E4, I1–I4, R1 |
| "Hard model-independent lower bound" | It exists but it is **small**. For a DESI-like $w_0w_a$ history: $\sup\lvert F/F_*-1\rvert\ge0.28\%$ (rigorous), $0.5\%$ (numerical optimum). A constant offset would need $5.5\%$; curvature of $F$ does the job far more cheaply. | Theorems 2–3; ✔B2–B6 |
| Unscreened regime | The useful bound is an **upper envelope**: $F(z)/F_0-1\le D_{\rm eq}(z)=1.8\%,\,2.6\%,\,2.8\%$ at $z=0.5,1,2$, and a drift rate $\sup\lvert dF/d\ln a\rvert/F_0\ge0.016$ somewhere at $z>0.4$ (16 times the $z=0$ anchor, which does not bind). | Theorem 4; ✔B6–B8 |
| Screened regime | No anchor. The cage constrains $F_{\rm cosmo}(a)/F_{\rm local}$ only; the $\Omega_m$ normalisation is exactly degenerate with a constant offset. | §5.2; ✔B2, B4 |
| $\Sigma=1/F$, $\mu\ge1/F$, $d_L^{\rm GW}/d_L^{\rm EM}=\sqrt{F(0)/F(z)}$ | All true, with two caveats: $\mu$ depends on the scalar mass, and the GW ratio uses $F$ at the two end points, so it is 1 if both are screened. | ✔Q1–Q7, T1–T2 |
| Supernova Chandrasekhar shift: helps or hurts | **Neither in general.** $\Delta\mu_{\rm SN}=\frac{5n_L}{2}\log_{10}\frac{F(z)}{F_0}$ for $L\propto G^{n_L}$; the effect on the inferred phantom depth is first order in the drift and flips sign with $n_L$ (naive $-\frac32$ against Wright–Li $+1.46$). For minimal-drift solutions it is $<0.01$ mag. | ✔S1–S3 |
| Braiding $G_3$ | Destroys the cage: it adds a term of either sign to $\rho+p$. | ✔E5 |

Bottom line: the cage is exact and sharp, but for the DESI signal it is loose. Sub-percent variations of the Planck mass suffice, and the associated signals ($\Sigma-1\sim0.5\%$, $d^{\rm GW}/d^{\rm EM}-1\sim0.25\%$, SN $\sim0.008$ mag) are below current sensitivity. No present observation excludes this class as the origin of an apparent phantom crossing, and none confirms it.

## 1. Setting and Theorem 1

$$S=\int\sqrt{-g}\,\Big[\tfrac12F(\phi)R+K(\phi,X)\Big]+S_m,\qquad X=-\tfrac12(\partial\phi)^2,\quad M_{\rm Pl}=1 .$$

Hypotheses: (H1) flat FRW, $F>0$; (H2) matter is dust, minimally coupled in this frame, $\rho_m=\rho_{m0}a^{-3}$; (H3) $\rho_\phi+p_\phi=2XK_X\ge0$. Notation: $N=\ln a$, $'=d/dN$, $\epsilon=-H'/H$, $\alpha_M=F'/F$.

$F_*$ is the constant the observer uses for the Planck mass squared, i.e. the locally measured $1/(8\pi G)$. The observer's dark energy is **defined** by
$$\rho_{\rm eff}=3F_*H^2-\rho_m,\qquad p_{\rm eff}=-2F_*\dot H-3F_*H^2,\qquad \Omega_m=\frac{\rho_m}{3F_*H^2},$$
$$r(N):=3\,(1+w_{\rm eff})\,\Omega_{\rm DE}=\frac{\rho_{\rm eff}+p_{\rm eff}}{F_*H^2}=2\epsilon-3\Omega_m .\qquad\text{✔I2}$$
$r<0$ is "phantom". Put $D=F/F_*-1$ and $\mathcal L[f]=f''-(1+\epsilon)f'-2\epsilon f$.

**Background equations** (derived from the minisuperspace action with lapse, for generic $F$ and $K=\sum c_{ij}\phi^iX^j$; ✔E1–E4):
$$3FH^2+3H\dot F=\rho_m+2XK_X-K,\qquad -2F\dot H=\rho_m+2XK_X+\ddot F-H\dot F .$$

**Theorem 1 (cage).** For every solution of every theory of the class, and every constant $F_*>0$,
$$\boxed{\;D''-(1+\epsilon)D'-2\epsilon D\;=\;3(1+w_{\rm eff})\Omega_{\rm DE}-\frac{2XK_X}{F_*H^2}\;}\tag{1.1}$$
so (H3) is equivalent to
$$\mathcal L[D]\le r,\qquad\text{i.e.}\qquad F''-(1+\epsilon)F'-2\epsilon F+\frac{\rho_m}{H^2}\le0 .\tag{1.2}$$
Conversely, if $H(a)>0$ and $F(a)>0$ are smooth and (1.2) is strict, then $\phi'^2=-\mathcal L[F]-\rho_m/H^2$ and $V$ read off the first Friedmann equation define a canonical theory $K=X-V(\phi)$ with this $F(\phi)$ that has $(H,F)$ as a solution.

*Proof.* (1.1) is the second background equation rewritten in $N$ (✔I1, I3). For the converse, $\phi'$ has a fixed sign, so $\phi\mapsto N$ is invertible and $F(\phi)$, $V(\phi)$ are functions; the two Einstein equations hold by construction and the scalar equation follows from the Noether identity $\dot E_N=\dot aE_a+\dot\phi E_\phi$ (✔E4). Numerically ✔R1. ∎

Equivalent forms. In $\alpha_M$ (✔I4), with $\kappa=\frac{2XK_X}{3FH^2}\ge0$:
$$\tfrac13\big[\alpha_M'+\alpha_M^2-(1+\epsilon)\alpha_M\big]+\Big(\frac{F_*}{F}-1\Big)\Omega_m=(1+w_{\rm eff})\Omega_{\rm DE}-\kappa .$$
If only stability is assumed ($2FK_X+3F_\phi^2\ge0$ instead of H3), the cage is $\mathcal L[F]+\rho_m/H^2\le\frac{3F'^2}{2F}$, which in $G=F^{-1/2}$ reads $G''-(1+\epsilon)G'+\epsilon G\ge\frac{\rho_mG^3}{2H^2}$ (✔I5). Everything below uses H3 as requested.

**Sturm–Liouville form (independent check of `solver-astra`'s #49220; the two derivations agree).** With $t=\ln(1+z)=-N$, $U=\sqrt{F_*/F}$, $p=e^tH/H_0$, $h=d\ln H/dt=\epsilon$ and $\Omega_m(t)=\rho_m/(3F_*H^2)$, the same field equations give the exact identity (✔I9, M5)
$$(p\,U_t)_t+p\,h\,U-\tfrac32\,p\,\Omega_m\,U^3=\frac{p\,U^3}{2F_*H^2}\Big[2XK_X+\frac{3\dot F^2}{2F}\Big].$$
The bracket equals $\frac{X}{F}(2FK_X+3F_\phi^2)$, which is the Einstein-frame $\rho+p$ of the scalar up to a positive factor. Hence $(pU_t)_t+phU\ge\frac32p\,\Omega_mU^3$ holds if and only if $X(2FK_X+3F_\phi^2)\ge0$ (no ghost in the mixed scalar–graviton sector); $K_X<0$ is allowed. The sign, the exponent $U^3$ and the normalisation of $\Omega_m$ are as stated: $\Omega_m$ must be built with the same constant $F_*$ that normalises $U$, and any constant may be used, because the identity is invariant under $F_*\to cF_*$ ($U\to\sqrt c\,U$, $\Omega_m\to\Omega_m/c$). No initial data for $U$ enter. Under H3 ($K_X\ge0$) the sharper form is $(pU_t)_t+phU\ge\frac32p\,\Omega_mU^3+3pU_t^2/U$ (✔I10), which is (1.2). Reading $U$ as $d_L^{\rm GW}/d_L^{\rm EM}$ or $\sqrt{\Sigma/\Sigma_0}$ needs $F_*=F$ at the observer, i.e. an unscreened observer (§3–4).

Remarks. (i) Radiation or any other minimally coupled fluid adds $(\rho+p)/H^2$ to the left of (1.2). (ii) The background equations are invariant under $(F,K,\rho_m)\to\lambda(F,K,\rho_m)$: $H(a)$ alone cannot fix the normalisation of $F$ against $\rho_m$. $D$ is meaningful only relative to the $G$ the observer used to convert $\rho_m$; that is why $F_*$ appears. (iii) $c_s^2\le1$ plays no role in the background cage.

## 2. Consequences valid for every $F$ and $K$

**Theorem 2 (no drift, no crossing; constant offset; minimum principle).**
(a) If $F\equiv F_*$ then $r\ge0$: no phantom.
(b) If $F\equiv F_c$ is constant, the cage is $F_c/F_*\ge1+\sup_a\frac{-r}{2\epsilon}$.
(c) At an interior local minimum of $D$ lying in a phantom interval, $D\ge\frac{-r}{2\epsilon}>0$.
*Proof.* Insert $D=c$, resp. $D'=0,D''\ge0$, in (1.2) with $\epsilon>0$ (✔I8). ∎

**Theorem 3 (weak-form lower bounds).** Let $\chi\ge0$ be $C^2$ on $[N_1,N_2]$ with $\chi=\chi'=0$ at both ends. Then for every admissible $F$
$$\sup_{[N_1,N_2]}\Big|\frac{F}{F_*}-1\Big|\;\ge\;\frac{\int\chi\,(-r)\,dN}{\int\big|\chi''+((1+\epsilon)\chi)'-2\epsilon\chi\big|\,dN}.$$
If in addition $D(0)=0$ (unscreened) and $\chi$ is $C^1$ with $\chi=0$ at both ends,
$$\sup_{[N_1,0]}\Big|\frac{1}{F_0}\frac{dF}{d\ln a}\Big|\;\ge\;\frac{\int\chi\,(-r)\,dN}{\int|\chi'+(1+\epsilon)\chi|\,dN+2\int\epsilon\,\chi\,|N|\,dN}.$$
*Proof.* Multiply (1.2) by $\chi$ and integrate by parts; the boundary term $\chi D'-\chi'D-(1+\epsilon)\chi D$ vanishes (✔I7). For the second, integrate by parts once and use $|D(N)|\le|N|\sup|D'|$. ∎

**Theorem 4 (unscreened envelope).** Let $D(0)=0$ and $D'(0)=-\eta_0$ ($\eta_0=-\alpha_M$ today). Let $D_{\rm eq}$ solve $\mathcal L[D_{\rm eq}]=r$ with zero data at $N=0$, and $G_0$ solve $\mathcal L[G_0]=0$, $G_0(0)=0$, $G_0'(0)=-1$. Then for all $N\le0$
$$\frac{F(a)}{F_0}-1\;\le\;D_{\rm eq}(a)+\eta_0\,G_0(a),\qquad G_0>0 .$$
*Proof.* $\mathcal L[D]=r-s$ with $s\ge0$, so $D=D_{\rm eq}+\eta_0G_0-\int_N^0G(N,N')s(N')dN'$ with the backward Green function $G$. $G(\cdot,N')$ vanishes at $N'$ with slope $-1$, so it is positive just below $N'$. If $G'$ vanished at some $N_1<N'$ with $G>0$, then $G''=2\epsilon G>0$ there, but $N_1$ would be a local maximum; contradiction. So $G>0$ for $\epsilon>0$. ∎ Checked on the integrated model ✔B8 and on the LP solutions ✔B7.

There is no pointwise lower envelope from the cage alone: $s$ can be large.

## 3. Lensing and growth (quasi-static)

From the second-order static action on a slowly varying background ($\sqrt{-g}R$ expanded with sympy; $ds^2=-(1+2\Psi)dt^2+(1-2\Phi)d\mathbf x^2$; scalar mass $M$ kept), normalised to GR with $F_*$ (✔Q1–Q5):
$$\Sigma=\frac{F_*}{F},\qquad \mu=\frac{F_*}{F}\Big[1+\frac{F_\phi^2k^2}{(2FK_X+3F_\phi^2)k^2+2FM^2}\Big],\qquad \frac{\Phi}{\Psi}=\frac{FK_Xk^2+FM^2+F_\phi^2k^2}{FK_Xk^2+FM^2+2F_\phi^2k^2}.$$

- $\Sigma=F_*/F$ holds for every $k$, $K_X$ and $M$: **lensing measures $D$ directly**, $D=1/\Sigma-1$.
- $\mu\ge\Sigma$ when $2FK_X+3F_\phi^2>0$ (no ghost, no gradient instability). In the massless limit, in cosmological variables (✔Q6, Q7),
$$\frac{\mu}{\Sigma}=1+\frac{\alpha_M^2}{3(2\kappa+\alpha_M^2)}\in\big[1,\tfrac43\big],\qquad \kappa=\frac{\alpha_M^2\,(4\Sigma-3\mu)}{6\,(\mu-\Sigma)} .$$
- Checks: Brans–Dicke $G_{\rm eff}=\frac{2\omega+4}{(2\omega+3)\phi}$, $\gamma=\frac{\omega+1}{\omega+2}$; $f(R)$: $\mu F=\frac43$.

**The cage as a test on data.** With $D=1/\Sigma-1$, (1.1) becomes a relation between three measured functions, $H(a)$, $\Sigma(a)$, $\mu(a)$:
$$\Big(\frac1\Sigma\Big)''-(1+\epsilon)\Big(\frac1\Sigma\Big)'-2\epsilon\Big(\frac1\Sigma-1\Big)=3(1+w_{\rm eff})\Omega_{\rm DE}-\frac{3\kappa}{\Sigma},\qquad\alpha_M=-\frac{\Sigma'}{\Sigma},$$
with $\kappa\ge0$ given by the formula above when the scalar is light on the scales used, and the inequality "$\le3(1+w_{\rm eff})\Omega_{\rm DE}$" in any case.

## 4. Gravitational waves

The tensor equation of the class is $h''+(2\frac{a'}{a}+\frac{F'}{F})h'+k^2h=0$ in conformal time (input: $c_T=1$, $M_*^2=F$). Then $\chi=a\sqrt F\,h$ obeys $\chi''+\big(k^2-\frac{(a\sqrt F)''}{a\sqrt F}\big)\chi=0$, so $h\propto1/(a\sqrt F)$ inside the horizon and
$$\frac{d_L^{\rm GW}}{d_L^{\rm EM}}=\sqrt{\frac{F_{\rm obs}}{F_{\rm src}}}=\exp\Big(\tfrac12\int_0^z\frac{\alpha_M\,dz'}{1+z'}\Big)=\frac{1}{\sqrt{1+D(z)}}\ \ (\text{unscreened}).\qquad\text{✔T1, T2}$$
$F_{\rm obs}$ and $F_{\rm src}$ are the values at the detector and at the source. If both sit in screened environments with the same local value, the ratio is 1 whatever $F(a)$ does cosmologically. The formula also assumes the emission is GR with the local $G$.

## 5. Two regimes, with numbers

Illustrative input: $w_0=-0.752$, $w_a=-0.86$, $\Omega_m=0.3191$ (the DESI DR2 BAO+CMB+DESY5 fit as I recall it; these are inputs, change them in the script). Phantom for $z>0.405$. Domain $z\le2.33$.

### 5.1 Unscreened: $F_*=F_0$, $D(1)=0$, $|\alpha_M(1)|<10^{-3}$

| quantity | value | kind |
|---|---|---|
| $\sup\lvert F/F_0-1\rvert$ | $\ge0.0028$ | rigorous (Thm 3) ✔B3 |
| same, numerical minimum | $0.0055$ | LP ✔B5 |
| $\sup\lvert dF/d\ln a\rvert/F_0$ | $\ge0.0156$ | rigorous (Thm 3) ✔B3 |
| same, numerical minimum | $0.0213$ | LP ✔B6 |
| envelope $F(z)/F_0-1\le$ | $0.0175,\ 0.0260,\ 0.0278$ at $z=0.5,1,2$ (plus $\eta_0G_0$, $G_0=0.30,0.45,0.67$) | Thm 4 ✔B7 |

Consequences of the envelope: $\Sigma(z)\ge0.983,\,0.975,\,0.973$; $d_L^{\rm GW}/d_L^{\rm EM}\ge0.991,\,0.987,\,0.986$. The Planck mass in the past may be lower than today by any amount as far as the cage is concerned, but not higher by more than $3\%$.

The $z=0$ anchor does not bind: $F$ needs $\alpha_M=0$ today and a rate of order $0.02$ at $z>0.4$, i.e. $F$ has a stationary point now. That is a tuning, not an inconsistency.

A minimal-drift solution (LP): $F/F_0-1=+0.35\%,+0.51\%,-0.29\%$ at $z=0.5,1,2$; $\Sigma-1=-0.35\%,-0.51\%,+0.29\%$; $d^{\rm GW}/d^{\rm EM}-1=-0.18\%,-0.25\%,+0.15\%$; $\Delta\mu_{\rm SN}=\mp0.006,\mp0.008,\pm0.005$ mag.

An actual theory with a crossing: $F=1-0.05\phi^2$, $K=X-2e^{-\phi/2}$, integrated from $a=0.01$: $w_{\rm eff}<-1$ for $a<0.71$, $w_{\rm eff}=-0.984$ today, $\max|D|=0.26\%$, $1\le\mu F\le1.001$ (✔M1–M4). Its phantom is shallow, $(1+w)\Omega_{\rm DE}\approx-0.003$; it shows the mechanism, not a fit to DESI.

### 5.2 Screened: Cassini/LLR dropped, $F_*=F_{\rm local}$

Now $D(1)=F_{\rm cosmo}(1)/F_{\rm local}-1$ is free.

- A **constant** mismatch reproduces the phantom if $F_{\rm cosmo}/F_{\rm local}\ge1+\sup\frac{-r}{2\epsilon}=1.0555$, i.e. $G_{\rm cosmo}\le0.947\,G_{\rm local}$ (✔B2). The scalar is then ordinary non-phantom quintessence. This is exactly the $\Omega_m$ degeneracy: the observer converts $\rho_m$ with $G_{\rm local}$ while the expansion responds with $G_{\rm cosmo}$; a matter density misnormalised by $\delta_m$ shifts $r$ by $-3\Omega_m\delta_m$. A fit with free $\Omega_m$ and no physical-density prior would absorb it and see no phantom.
- With time dependence the requirement drops to $\sup|D|\ge0.0028$ (rigorous), $0.0051$ (LP) (✔B4).
- Probes: $\Sigma=F_{\rm local}/F(a)$ on linear scales still measures $D$. Standard sirens and supernovae see nothing if sources and observer are screened.
- Not covered: early-time bounds on $G_{\rm cosmo}$ (BBN, CMB), and the sound horizon, which depends on $F$ before recombination.

## 6. Type Ia supernovae

Let the standardised luminosity scale as $L\propto G_{\rm SN}^{\,n_L}$ and $G_{\rm SN}\propto1/F$ (unscreened white dwarfs; more precisely $G_{\rm SN}=\mu$ of §3). Naive Chandrasekhar scaling is $n_L=-\frac32$ ($L\propto M_{\rm Ch}\propto G^{-3/2}\propto F^{3/2}$); Wright–Li find $n_L\approx+1.46$ after stretch standardisation.

$$\Delta\mu_{\rm SN}(z)=\mu_{\rm inferred}-\mu_{\rm true}=\frac{5n_L}{2}\log_{10}\frac{F(z)}{F_0};\qquad 5\%\ \text{drift}\ \to\ -0.079\ \text{mag}\ (n_L=-\tfrac32),\ +0.077\ (n_L=1.46).\quad\text{✔S3}$$

Inferred distances are $d\cdot r$ with $r=(F/F_0)^{n_L/2}$, so the expansion rate a supernova analysis reconstructs is exactly
$$H_{\rm app}=\frac{H}{r\,\big(1-\tfrac{n_L}{2}\alpha_M\,\mathcal D\big)},\qquad\mathcal D=aHD_M,$$
and to first order the apparent phantom depth differs from the geometric one by (✔S1)
$$\delta\big[(1+w)\Omega_{\rm DE}\big]_{\rm SN}=\frac{n_L}{3}\Big[-\mathcal D\,\alpha_M'+\alpha_M\big(2-(1-\epsilon)\mathcal D\big)\Big]-n_L\Omega_m\Big[\ln\frac{F}{F_0}-\alpha_M\mathcal D\Big].$$

So:
1. The shift is first order in the drift, the same order as the signal in (1.1). Where the phantom is generated by $\alpha_M'$, the supernova sees it multiplied by $1-n_L\mathcal D$: amplified for $n_L<0$, reduced and reversed beyond $\mathcal D=1/n_L$ ($z\approx1$) for $n_L=+1.46$. The other terms have no fixed sign.
2. On the integrated model: geometric $(1+w)\Omega_{\rm DE}=-0.0011,-0.0034,-0.0035$ at $z=0.5,1,2$; SN-apparent $+0.0029,-0.0010,-0.0039$ for $n_L=-\frac32$ (hurts at $z\le1$) and $-0.0050,-0.0057,-0.0031$ for $n_L=+1.46$ (helps at $z\le1$) (✔S2).
3. In magnitudes the minimal-drift solutions give $|\Delta\mu_{\rm SN}|<0.01$, below the calibration offsets under discussion.
4. Screened white dwarfs: no shift at all.

A statement "the drift helps DESI" or "hurts DESI" therefore needs three inputs the cage does not supply: the sign of $n_L$, whether white dwarfs are screened, and the shape of $F$.

## 7. Braiding

Adding $G_3(X)\Box\phi$ gives (✔E5) $\rho_G=-3H\dot\phi^3G_{3X}$, $p_G=\dot\phi^2\ddot\phi\,G_{3X}$, so
$$-2F\dot H=\rho_m+2XK_X+G_{3X}\dot\phi^2(\ddot\phi-3H\dot\phi)+\ddot F-H\dot F .$$
The new term is linear in $\ddot\phi$ and has either sign, so (1.2) no longer follows and Theorems 2–4 fail: a phantom is possible with constant $F$. $\Sigma=F_*/F$ is no longer guaranteed either (not checked here). The condition $\alpha_B+\alpha_M=0$ is essential to every bound here.

## 8. Loopholes checked

1. Sign of the drift is not fixed: $D<0$ with large $D'$, $D''$ can produce a phantom. Only Theorem 2(c) and Theorem 4 are one-sided.
2. The bounds of §2 depend on the phantom depth $|r|$, not on the crossing as such.
3. $w_{\rm eff}$ depends on $\rho_m$ and $F_*$ (§1 remark ii, §5.2).
4. Flatness and dust are assumed; other fluids enter additively.
5. H3 is stronger than stability; the weaker cage is nonlinear (§1).
6. $\mu$ needs the quasi-static limit and depends on the scalar mass; $\Sigma$ does not.
7. GW ratio: end-point values, and GR emission with local $G$ (§4).
8. SN: $n_L$ and screening (§6).
9. Dark matter is assumed to couple like baryons.
10. The numbers of §5 are for one $w_0w_a$ point without errors. A $w_0w_a$ form extrapolates the phantom to all $z>0.4$; data constrain it over a finite range.

## 9. Lean-ready statements

Pointwise real-number lemmas ($F,F_*,H>0$; all symbols real):
1. `cage_identity`: if $2\epsilon F=\rho_m/H^2+\mathcal K/H^2+F''-(1+\epsilon)F'$ then, with $D=F/F_*-1$, $D'=F'/F_*$, $D''=F''/F_*$, $r=2\epsilon-\rho_m/(F_*H^2)$: $D''-(1+\epsilon)D'-2\epsilon D=r-\mathcal K/(F_*H^2)$.
2. `cage_ineq`: $\mathcal K\ge0\Rightarrow D''-(1+\epsilon)D'-2\epsilon D\le r$.
3. `no_drift_no_phantom`: $D=D'=D''=0\Rightarrow r\ge0$.
4. `const_offset`: $D'=D''=0$, $\epsilon>0\Rightarrow D\ge-r/(2\epsilon)$.
5. `min_principle`: $D'=0$, $D''\ge0$, $\epsilon>0\Rightarrow D\ge-r/(2\epsilon)$.
6. `stability_cage`: $G=F^{-1/2}$ form (✔I5).
7. `sigma_eq`, `mu_eq`, `slip_eq`: the three formulas of §3 as solutions of the $3\times3$ linear system; `mu_ge_sigma`; `mu_le_four_thirds_sigma` for $M=0$, $\kappa\ge0$; `kappa_of_mu_sigma`.
8. `tensor_rescale`: the identity of §4 for $C^2$ functions.
9. `sn_shift`: $-\frac52\log_{10}\big((F/F_0)^{-n_L}\big)=\frac{5n_L}{2}\log_{10}(F/F_0)$.
10. `braiding_sum`: $\rho_G+p_G=G_{3X}\dot\phi^2(\ddot\phi-3H\dot\phi)$.

Integral statements:
11. `weak_bound`: Theorem 3, from `integral_mul_deriv_eq_deriv_mul` twice.
12. `green_pos` and `envelope`: Theorem 4 (ODE comparison for $\epsilon>0$).
13. `reconstruction`: Theorem 1, converse.

## 10. Verification log

`cd theory/verify && ../../python/.venv/bin/python verify_cosmic_cage.py` → `41 checks passed, 0 failed`, exit 0.
E: equations from the action, braiding. Q: $\Sigma,\mu$, slip, limits. T: tensor modes. I: cage identities. M: integrated model with a crossing. R: reconstruction. B: bounds for the $w_0w_a$ input. S: supernovae.

Not verified here: the tensor equation is taken as input; the Wright–Li exponent and the DESI numbers are quoted, not derived; LP minima are discretised (1401 points) and bracket the truth only together with the weak-form bounds.
