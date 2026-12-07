#!/usr/bin/env python3
"""Verification of theory/unconditional_4d_spinning.md  (Phase 8: D = 4 gravitons without supersymmetry).

Run:  ../../python/.venv/bin/python verify_uncond_4d_spinning.py      (from theory/verify/)

M(1+2-3-4+) = <23>^4 [14]^4 f(s,u),  f(s,u) = f(u,s),  t = equal-helicity channel.  Units 8 pi G = M = 1.
Fixed u = -p^2 = -q;  z = 1/m^2,  y = z p^2.  Heavy states (weight c z^4 >= 0):
   (+-)  s-channel, J >= 4 :  residue  P^(0,8)_{J-4}(1-2y)   =: Pk,  k = J-4        (d^J_{44} = (1-y)^4 Pk)
   (++)  t-channel, J even :  residue  P_J(1-2y)
Sum rules (phi = test function in s):
   pole    phi = -t   :  1/p^2 = <(1-y) Pk / z>_{+-} + <P_J / z>_{++}                               =: B(p)
   (A)     phi = 1/s  :  g4 + c3 q + sum_{a>=1} g_{a0} q^a = <z Pk>_{+-} + <z P_J/(1-y)>_{++},   c3 = 2 pi G |g3hat|^2
   jets at u = 0      :  (-1)^a g_{a0} = <z^(a+1)>_{+-} + (-1)^a <z^(a+1)>_{++}
                         -g5 - c3     = <z^2 k(k+9)>_{+-} + <z^2 (J(J+1) - 1)>_{++}     (first u-derivative of (A))
Functional:  psi = p v,  psi0 = p u0,  lam = gamma1 + delta,  gamma_a = int psi0 p^(2a):
   Lam(+-) = int Pk [C psi (1-y)/z - psi0 z] dp + z^2 [delta (J(J+1) - 21) - gamma1] + z int psi0 y^2/(1+y) dp
   Lam(++) = int P_J [C psi/z - psi0 z/(1-y)] dp + z^2 [gamma1 + delta J(J+1)]     + z int psi0 y^2/(1-y) dp
   Lam >= 0 in both channels  =>  N0 g4 + lam c3 <= C int psi B dp.
Every check prints PASS/FAIL; exit code 0 iff all pass.
"""
import sys
from fractions import Fraction as Fr
from math import comb

import numpy as np
import sympy as sp
from mpmath import mp, mpf, quad, legendre, besselj, sqrt, pi, cos, zeta, gamma, rgamma, rf, factorial, nsum, inf, harmonic
from mpmath import jacobi as mp_jacobi
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_jacobi, eval_legendre

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""))


# ----------------------------------------------------------------------------------------------
print("== A. the sum rules, tested on three string amplitudes f_p = Gamma-ratio * X^p/(stu) ==")
mp.dps = 50


def gam_ratio(s, t, u):
    return gamma(1 - s) * gamma(1 - t) * gamma(1 - u) * rgamma(1 + s) * rgamma(1 + t) * rgamma(1 + u)


def f_str(p, s, u):
    t = -s - u
    return gam_ratio(s, t, u) * (1 - s * u / (t + 1)) ** p / (s * t * u)


def R_pm(p, n, u):
    """-Res_{s=n} f_p(s,u): the (+-) channel."""
    if n == 1:
        return mpf(2) ** p
    return (rf(u + 1, n - 2) / factorial(n)) ** 2 * (u + n - 1) ** (2 - p) * ((n - 1) + (n + 1) * u) ** p


def R_pp(p, n, u):
    """-Res_{t=n} f_p at fixed u: the (++) channel."""
    return (rf(u + 1, n - 1) / factorial(n)) ** 2 * (1 + (n + u) * u / (n + 1)) ** p


def power_tail_sum(term, expo, K=16, N0=60, step=12):
    """sum_{n>=1} term(n) when the tail after N is N^expo (d_0 + d_1/N + ...), expo < 0."""
    Ns = [N0 + step * i for i in range(K + 1)]
    part, tot, n = {}, mpf(0), 0
    for N in Ns:
        while n < N:
            n += 1
            tot += term(n)
        part[N] = tot
    A = mp.matrix(K + 1, K + 1)
    b = mp.matrix(K + 1, 1)
    for i, N in enumerate(Ns):
        A[i, 0] = 1
        for k in range(K):
            A[i, k + 1] = -mpf(N) ** (expo - k)
        b[i] = part[N]
    return mp.lu_solve(A, b)[0]


eps = mpf(10) ** -25
worst = mpf(0)
for p_ in (0, 1, 2):
    for n in (1, 2, 4):
        for u in (mpf(-1) / 3, mpf("-0.7")):
            worst = max(worst, abs(-eps * f_str(p_, n + eps, u) - R_pm(p_, n, u)) / (1 + abs(R_pm(p_, n, u))))
            worst = max(worst, abs(-eps * f_str(p_, -n - eps - u, u) - R_pp(p_, n, u)) / (1 + abs(R_pp(p_, n, u))))
check("A0 residues: closed forms equal eps*f(pole+eps) in both channels (p = 0,1,2)", worst < mpf(10) ** -20, "worst rel %s" % mp.nstr(worst, 3))
wP = wA = mpf(0)
for p_ in (0, 1, 2):
    g4, c3, tach = 2 * zeta(3) + p_, comb(p_, 2), (1 if p_ == 2 else 0)        # tachyon: (++) state at m^2 = -1, residue 1
    for q in (mpf(1) / 3, mpf(7) / 10):
        u = -q
        heavy = power_tail_sum(lambda n: (n - q) * R_pm(p_, n, u) + n * R_pp(p_, n, u), -2 * q) + tach * (-1)
        wP = max(wP, abs(heavy - 1 / q))
        S1 = power_tail_sum(lambda n: R_pm(p_, n, u) / n + R_pp(p_, n, u) / (n - q), -2 * q - 2) + tach / (-1 - q)
        # minus the forward-subtracted tower: +- gives + z y/(1+y), ++ gives - z y/(1-y);  R(n,0) = 1/n^2 except R_pm(1,0) = 2^p
        S2 = (mpf(2) ** p_ - 1) * q / (1 + q) + nsum(lambda n: q / (n ** 3 * (n + q)) - q / (n ** 3 * (n - q)), [1, inf]) - tach * q / (1 + q)
        wA = max(wA, abs(S1 + S2 - (g4 + c3 * q)))
check("A1 pole rule (phi = -t): 1/p^2 = <(1-y)Pk/z>_{+-} + <P_J/z>_{++}; no beta_phi, no g3hat on the left", wP < mpf(10) ** -18, "worst %s" % mp.nstr(wP, 3))
check("A2 improved (A): g4 + c3 p^2 = <z Pk + z y/(1+y)>_{+-} + <z (P_J - y)/(1-y)>_{++}   (g4 = 2 zeta3 + p, c3 = C(p,2))", wA < mpf(10) ** -18,
      "worst %s" % mp.nstr(wA, 3))
w5 = w3 = mpf(0)
for p_ in (0, 1, 2):
    tach = 1 if p_ == 2 else 0
    # forward a = 1:  -g5 = <z^2>_{+-} - <z^2>_{++};  only n = 1 and the tachyon survive
    w5 = max(w5, abs((mpf(2) ** p_ - 1) - tach - p_))
    # first u-derivative of (A) at u = 0, level by level:  d/du [R_pm/n + R_pp/(n+u)]
    dA = lambda n: ((2 * harmonic(n - 2) + mpf(2 - p_) / (n - 1) + mpf(p_) * (n + 1) / (n - 1)) / n ** 3 if n >= 2 else mpf(0)) \
        + (2 * harmonic(n - 1) + mpf(p_) * n / (n + 1)) / n ** 3 - mpf(1) / n ** 4
    N = 4000
    part = sum(dA(n) for n in range(1, N + 1))
    # tail: dA ~ (4 ln n + 4 gamma_E + 2p)/n^3 + O(ln n/n^4);  integrate the leading term
    tail = (4 * mp.log(N) + 2 + 4 * mp.euler + 2 * p_) / (2 * mpf(N) ** 2)
    J01 = part + tail + tach * (-1)                                              # tachyon: d/du [1/(-1+u)] = -1
    w3 = max(w3, abs(J01 - (p_ - comb(p_, 2))))                                # heavy side = -g5 - c3 = p - C(p,2)
check("A3 forward jet a = 1: -g5 = <z^2>_{+-} - <z^2>_{++}  (g5 = -p)", w5 == 0)
check("A4 first u-derivative of (A): -g5 - c3 = <z^2 k(k+9)>_{+-} + <z^2 (J(J+1)-1)>_{++}, summed by level (N = 4000 + tail)", w3 < mpf(10) ** -5,
      "worst %s" % mp.nstr(w3, 3))

# ----------------------------------------------------------------------------------------------
print("== B. Jacobi algebra: the spin-4 carrier ==")
X, yv = sp.symbols("X y")
ok = True
for be_ in range(1, 9):
    for n in range(0, 9):
        lhs = (1 + X) / 2 * (2 * n + be_ + 1) * sp.jacobi(n, 0, be_, X)
        rhs = (n + be_) * sp.jacobi(n, 0, be_ - 1, X) + (n + 1) * sp.jacobi(n + 1, 0, be_ - 1, X)
        ok &= sp.expand(lhs - rhs) == 0
check("B1 ((1+X)/2)(2n+b+1) P^(0,b)_n = (n+b) P^(0,b-1)_n + (n+1) P^(0,b-1)_{n+1}, b = 1..8: eight positive steps down to Legendre", ok)


def linearize(k):
    """e_{k,L} with ((1+X)/2)^8 P^(0,8)_k = sum_L e_{k,L} P_L."""
    px = sp.Poly(sp.expand(((1 + X) / 2) ** 8 * sp.jacobi(k, 0, 8, X)), X)
    out = {}
    while not px.is_zero:
        L = px.degree()
        bL = sp.Poly(sp.legendre(L, X), X)
        out[L] = px.LC() / bL.LC()
        px = px - out[L] * bL
    return out


lin = {k: linearize(k) for k in range(0, 25)}
check("B2 (1-y)^8 P^(0,8)_k(1-2y) = sum_{L=k}^{k+8} e_{k,L} P_L(1-2y) with all e_{k,L} > 0 and sum_L e = 1, k = 0..24",
      all(set(d) == set(range(k, k + 9)) and all(v > 0 for v in d.values()) and sum(d.values()) == 1 for k, d in lin.items()))
from sympy.physics.quantum.cg import CG
ok = all(sp.nsimplify(CG(4, 4, k + 4, -4, L, 0).doit() ** 2) == lin[k][L] for k in (0, 1, 3, 6) for L in range(k, k + 9))
check("B2b e_{k,L} = <4,4; J,-4 | L,0>^2 (J = k+4): it is the product d^4_{44} d^J_{44} = sum_L CG^2 P_L", ok)
check("B3 slopes at the forward point: 2 dP^(0,8)_k/dX(1) = k(k+9) = J(J+1) - 20,  2 dP_J/dX(1) = J(J+1)",
      all(2 * sp.diff(sp.jacobi(k, 0, 8, X), X).subs(X, 1) == k * (k + 9) and 2 * sp.diff(sp.legendre(k, X), X).subs(X, 1) == k * (k + 1) for k in range(0, 12)))
mp.dps = 20
errs0, errs8 = [], []
for m_ in (20, 80, 320):
    b_, p0 = mpf(5), mpf("0.6")
    J = int(round(b_ * m_ / 2))
    x_ = 1 - 2 * p0 ** 2 / mpf(m_) ** 2
    errs0.append(abs(((1 + x_) / 2) ** 4 * mp_jacobi(J - 4, 0, 8, x_) - besselj(0, 2 * mpf(J) / m_ * p0)))
    errs8.append(abs(((1 - x_) / 2) ** 4 * mp_jacobi(J - 4, 8, 0, x_) - besselj(8, 2 * mpf(J) / m_ * p0)))
check("B4 flat limit (J = b m/2, m -> infinity): d^J_{4,4} -> J_0(bp) (fixed u, used here);  d^J_{4,-4} -> J_8(bp) (fixed t, not used)",
      errs0[0] > errs0[1] > errs0[2] and errs8[0] > errs8[1] > errs8[2] and errs0[2] < 1e-3 and errs8[2] < 1e-3,
      "J0: %s  J8: %s" % (" ".join(mp.nstr(e, 2) for e in errs0), " ".join(mp.nstr(e, 2) for e in errs8)))

# ----------------------------------------------------------------------------------------------
print("== C. the scalar atom (Euclid's hat) and its mixtures ==")


def H_exact(L, z):
    """int_0^1 q h(q) P_L(1-2zq^2) dq,  h = (1-q)^2 (1+q/2) = 1 - 3q/2 + q^3/2, exact for rational z."""
    return sum(Fr((-1) ** k * comb(L, k) * comb(L + k, k)) * (Fr(1, 2 * k + 2) - Fr(3, 2 * (2 * k + 3)) + Fr(1, 2 * (2 * k + 5))) * z ** k for k in range(L + 1))


zlist = [Fr(1, 97), Fr(1, 10), Fr(1, 4), Fr(1, 3), Fr(1, 2), Fr(3, 5), Fr(7, 10), Fr(4, 5), Fr(9, 10), Fr(24, 25), Fr(99, 100), Fr(1)]
minH = min((H_exact(L, z), L, z) for L in range(0, 81) for z in zlist)
check("C1 Lemma H (exact rationals): int_0^1 q h(q) P_L(1-2zq^2) dq > 0, h = (1-q)^2(1+q/2), L = 0..80 (odd and even), 12 values of z", minH[0] > 0,
      "min %.3e at L=%d, z=%s" % (float(minH[0]), minH[1], minH[2]))
mp.dps = 20
worst = mpf(0)
for (L, R) in ((0, mpf("0.6")), (3, mpf(1)), (8, mpf("0.45"))):
    lhs = quad(lambda r: (2 * R - r) ** 2 * (4 * R + r) * r / 24 * legendre(L, 1 - r * r / 2), [0, R, 2 * R])
    inner = lambda rho: quad(lambda x_: legendre(L, x_), [(rho * rho + 1 - R * R) / (2 * rho), 1])
    rhs = quad(lambda rho: rho ** 2 * inner(rho) ** 2, mp.linspace(1 - R, 1 + R, 5))
    worst = max(worst, abs(lhs - rhs))
check("C2 ball identity (Gram form): int_0^{2R} (2R-r)^2(4R+r) r P_L(1-r^2/2) dr/24 = int_{1-R}^{1+R} rho^2 (int_{c(rho)}^1 P_L)^2 d rho", worst < mpf(10) ** -12,
      "worst %s" % mp.nstr(worst, 3))
pS, zS, alS, beS = sp.symbols("p z alpha beta", nonnegative=True)
nu = lambda W: sp.diff(W, pS, 2) - pS * sp.diff(W, pS, 3)
hat = lambda x_: (1 - x_) ** 2 * (1 + x_ / 2) if x_ < 1 else mpf(0)
aW, bW, CW = 9, 10, sp.Rational(23, 18)
v_, u0_ = (1 - pS) ** aW, (1 - pS) ** bW
Wpm = CW / zS * v_ / (1 - zS * pS ** 2) ** 7 - zS * u0_ / (1 - zS * pS ** 2) ** 8
Wpp = CW / zS * v_ - zS * u0_ / (1 - zS * pS ** 2)
worst = mpf(0)
for Wsym, z0, p0 in ((Wpm, mpf("0.8"), mpf("0.3")), (Wpm, mpf(1), mpf("0.55")), (Wpp, mpf("0.4"), mpf("0.1")), (Wpp, mpf(1), mpf("0.7"))):
    Wf = sp.lambdify(pS, Wsym.subs(zS, sp.Rational(str(z0))), "mpmath")
    nuf = sp.lambdify(pS, (pS / 3 * nu(Wsym)).subs(zS, sp.Rational(str(z0))), "mpmath")
    W2_1 = sp.limit(sp.diff(Wsym.subs(zS, sp.Rational(str(z0))), pS, 2), pS, 1)
    rec = mpf(W2_1) / 3 * hat(p0) + quad(lambda t: hat(p0 / t) * nuf(t), [p0, (1 + p0) / 2, 1])
    worst = max(worst, abs(rec - Wf(p0)) / abs(Wf(p0)))
check("C3 hat mixtures: W(1) = W'(1) = 0  =>  W(p) = (W''(1)/3) h(p) + int_p^1 h(p/t) (t/3)(W''(t) - t W'''(t)) dt", worst < mpf(10) ** -12,
      "worst rel %s" % mp.nstr(worst, 3))

# ----------------------------------------------------------------------------------------------
print("== D. cone certificates: W_z'' - p W_z''' >= 0 on the unit square, exact ==")


def one_sign(expr):
    """expr must be a polynomial in (p,z); True iff after p = 1/(1+a), z = 1/(1+b) all coefficients are >= 0."""
    N = sp.cancel(expr)
    num, den = sp.fraction(sp.together(N))
    if not (den.is_number and den > 0):
        return False, 0
    n2, d2 = sp.fraction(sp.together(num.subs({pS: 1 / (1 + alS), zS: 1 / (1 + beS)})))
    co = sp.Poly(sp.expand(n2), alS, beS).coeffs()
    cd = sp.Poly(sp.expand(d2), alS, beS).coeffs()
    return all(c >= 0 for c in co) and all(c > 0 for c in cd), len(co)


def certificates(v, u0, C, vdeg):
    V7, U8, U1 = v / (1 - zS * pS ** 2) ** 7, u0 / (1 - zS * pS ** 2) ** 8, u0 / (1 - zS * pS ** 2)
    c1 = one_sign(nu(V7) * (1 - zS * pS ** 2) ** 10 / (1 - pS) ** vdeg)
    c2 = one_sign((C * nu(V7) - zS ** 2 * nu(U8)) * (1 - zS * pS ** 2) ** 11 / (1 - pS) ** vdeg)
    c3 = one_sign((C * nu(v) - zS ** 2 * nu(U1)) * (1 - zS * pS ** 2) ** 4 / (1 - pS) ** vdeg)
    c0 = one_sign(nu(v) / (1 - pS) ** vdeg)
    return c0, c1, c2, c3


c0, c1, c2, c3 = certificates(v_, u0_, CW, 6)
check("D1 pole weight, (++): nu[(1-p)^9] = 72 (1-p)^6 (1+6p) >= 0", c0[0] and sp.expand(nu(v_) - 72 * (1 - pS) ** 6 * (1 + 6 * pS)) == 0)
check("D2 pole weight, (+-): nu[(1-p)^9/(1-zp^2)^7] >= 0  (one-sign certificate, %d coefficients)" % c1[1], c1[0])
check("D3 (+-): nu[(23/18z)(1-p)^9/(1-zp^2)^7 - z(1-p)^10/(1-zp^2)^8] >= 0  (%d coefficients)" % c2[1], c2[0])
check("D4 (++): nu[(23/18z)(1-p)^9 - z(1-p)^10/(1-zp^2)] >= 0  (%d coefficients); sharp: ratio = 23/18 at p = 0, z = 1" % c3[1],
      c3[0] and sp.simplify((zS ** 2 * nu(u0_ / (1 - zS * pS ** 2)) / nu(v_)).subs({pS: 0, zS: 1})) == sp.Rational(23, 18)
      and not certificates(v_, u0_, sp.Rational(5, 4), 6)[3][0])
okb = True
for Wsym in (Wpm, Wpp, v_ / (1 - zS * pS ** 2) ** 7):
    for zz in (1, sp.Rational(1, 2)):
        Wz = sp.cancel(Wsym.subs(zS, zz))
        okb &= sp.limit(Wz, pS, 1) == 0 and sp.limit(sp.diff(Wz, pS), pS, 1) == 0 and sp.limit(sp.diff(Wz, pS, 2), pS, 1) >= 0
check("D5 boundary: W(1) = W'(1) = 0 and W''(1) >= 0 for both channels and for the pole weight (z = 1 and z = 1/2)", okb)
vd, ud, Cd = (1 - pS) ** 9 * (1 + pS), (1 - pS) ** 10 * (1 + 2 * pS), sp.Rational(11, 10)
cd0, cd1, cd2, cd3 = certificates(vd, ud, Cd, 6)
check("D6 dressed weights v = (1-p)^9 (1+p), u0 = (1-p)^10 (1+2p), C = 11/10: all four certificates", cd0[0] and cd1[0] and cd2[0] and cd3[0],
      "coefficients: %d %d %d %d" % (cd0[1], cd1[1], cd2[1], cd3[1]))

# ----------------------------------------------------------------------------------------------
print("== E. the functional ==")
xq, wq = leggauss(1400)
pg, wg = (xq + 1) / 2, wq / 2
ZS = np.concatenate([np.geomspace(1e-5, 1e-2, 14), np.linspace(0.02, 1, 50), [0.999, 0.99999]])


def setup(vf, uf, C):
    psi, psi0 = pg * vf(pg), pg * uf(pg)
    N0, g1 = float(np.sum(wg * psi0)), float(np.sum(wg * psi0 * pg ** 2))
    I4 = float(np.sum(wg * psi * (1 - pg ** 2)))
    return psi, psi0, N0, g1, I4, C


def scan(vf, uf, C, lam, JM=300):
    psi, psi0, N0, g1, I4, C = setup(vf, uf, C)
    delta = lam - g1
    best_pm, best_pp = (1e9, None, None), (1e9, None, None)
    smear_pm = smear_pp = 1e9
    for z in ZS:
        y = z * pg * pg
        Xx = 1 - 2 * y
        # (+-): D_k = (1-y)^8 P^(0,8)_k stays bounded;  weight  p W_z^{+-} = [C psi (1-y)/z - psi0 z]/(1-y)^8
        wpm = wg * (C * psi * (1 - y) / z - psi0 * z) / (1 - y) ** 8
        cpm = z * np.sum(wg * psi0 * y * y / (1 + y))
        for J in range(4, JM + 1):
            k = J - 4
            s_ = float(np.sum(wpm * (1 - y) ** 8 * eval_jacobi(k, 0, 8, Xx)))
            if k >= 1:
                smear_pm = min(smear_pm, s_ * z)
            val = s_ + z * z * (delta * (J * (J + 1) - 21) - g1) + cpm
            if val < best_pm[0]:
                best_pm = (val, J, float(z))
        wpp = wg * (C * psi / z - psi0 * z / (1 - y))
        cpp = z * np.sum(wg * psi0 * y * y / (1 - y))
        for J in range(0, JM + 1):
            s_ = float(np.sum(wpp * eval_legendre(J, Xx)))
            smear_pp = min(smear_pp, s_ * z)
            val = s_ + z * z * (g1 + delta * J * (J + 1)) + cpp
            if val < best_pp[0]:
                best_pp = (val, J, float(z))
    return best_pm, best_pp, smear_pm, smear_pp


N0x, g1x, I4x = sp.Rational(1, 132), sp.Rational(1, 4004), sp.Rational(5, 572)
ps = sp.Symbol("p", positive=True)
check("E1 constants for psi = p(1-p)^9, psi0 = p(1-p)^10: N0 = 1/132, gamma1 = 1/4004, int psi (1-p^2) = 5/572, lam_max = C*5/572 - N0 = 37/10296",
      sp.integrate(ps * (1 - ps) ** 10, (ps, 0, 1)) == N0x and sp.integrate(ps ** 3 * (1 - ps) ** 10, (ps, 0, 1)) == g1x
      and sp.integrate(ps * (1 - ps) ** 9 * (1 - ps ** 2), (ps, 0, 1)) == I4x and CW * I4x - N0x == sp.Rational(37, 10296)
      and CW * I4x - N0x - g1x >= g1x / 9)
lam0 = float(sp.Rational(37, 10296))
bpm, bpp, spm, spp = scan(lambda p_: (1 - p_) ** 9, lambda p_: (1 - p_) ** 10, float(CW), lam0)
check("E2 smeared kernels alone (cross-check of the cone argument): >= 0 for J = 5..300 in (+-) and J = 0..300 in (++), 66 masses",
      spm > -1e-13 and spp > -1e-13, "min(+-) %.2e, min(++) %.2e (times z)" % (spm, spp))
check("E3 full functional Lam >= 0 in both channels, J = 4..300 (+-), 0..300 (++), with lam = 37/10296",
      bpm[0] > -1e-13 and bpp[0] > -1e-13, "min(+-) %.3e at J=%d z=%.3f; min(++) %.3e at J=%d z=%.3f" % (bpm + bpp))
# J = 4 analytically:  Lam(+-)(z,4) >= (C/z) int psi (1-p^2) - z N0 - z^2 lam >= C*5/572 - N0 - lam = 0 at z = 1
psi_, psi0_, N0f, g1f, I4f, _ = setup(lambda p_: (1 - p_) ** 9, lambda p_: (1 - p_) ** 10, float(CW))
J4 = [float(np.sum(wg * (float(CW) * psi_ * (1 - z * pg ** 2) / z - psi0_ * z))) - z * z * lam0 + z * float(np.sum(wg * psi0_ * (z * pg ** 2) ** 2 / (1 + z * pg ** 2)))
      for z in ZS]
check("E4 J = 4 (k = 0, P = 1): Lam(+-) >= (C/z) int psi(1-p^2) - z N0 - z^2 lam >= 0; smallest at the largest z (m = M), where only z int psi0 y^2/(1+y) is left",
      min(J4) > 0 and ZS[int(np.argmin(J4))] == ZS.max() and abs(float(CW) * I4f - N0f - lam0) < 1e-12, "min %.3e" % min(J4))
mu = sp.Symbol("mu", positive=True)
ir = sp.integrate((1 - ps) ** 9 / ps, (ps, mu, 1)) + sp.integrate(ps * (1 - ps) ** 9, (ps, 0, mu)) / mu ** 2
polyS = sp.expand(ir - sp.log(1 / mu))
check("E5 under B <= 1/max(p,mu)^2: int psi B <= ln(1/mu) + poly(mu), poly(0) = -H_9 + 1/2, poly(1) = 1/110, poly increasing",
      sp.simplify(sp.diff(polyS, mu, 20)) == 0 and polyS.subs(mu, 0) == -sp.harmonic(9) + sp.Rational(1, 2) and polyS.subs(mu, 1) == sp.Rational(1, 110)
      and all(sp.diff(polyS, mu).subs(mu, sp.Rational(i, 60)) > 0 for i in range(61)))
check("E6 hence g4 + (37/78) c3 <= (506/3)[ln(1/mu) + poly] <= (506/3) ln(1/mu) + 23/15, and c3 <= (572/5)[ln(1/mu) + poly] <= (572/5) ln(1/mu) + 26/25",
      CW / N0x == sp.Rational(506, 3) and sp.Rational(37, 10296) / N0x == sp.Rational(37, 78) and sp.Rational(506, 3) / 110 == sp.Rational(23, 15)
      and 1 / I4x == sp.Rational(572, 5) and sp.Rational(572, 5) / 110 == sp.Rational(26, 25))
C3f = 1 / I4f
m3pm = m3pp = 1e9
for z in ZS:
    y = z * pg * pg
    for J in list(range(4, 60)) + [100, 200, 300]:
        m3pm = min(m3pm, C3f * float(np.sum(wg * psi_ * (1 - y) / z * eval_jacobi(J - 4, 0, 8, 1 - 2 * y))) + z * z * (J * (J + 1) - 21))
    for J in list(range(0, 60)) + [100, 200, 300]:
        m3pp = min(m3pp, C3f * float(np.sum(wg * psi_ / z * eval_legendre(J, 1 - 2 * y))) + z * z * J * (J + 1))
check("E6b the R^3 functional alone: C3 int psi (pole kernel) + z^2 (J(J+1) - 21) >= 0 in (+-), + z^2 J(J+1) >= 0 in (++), C3 = 572/5",
      m3pm > -1e-12 and m3pp > -1e-12, "min(+-) %.2e (J = 4, m = M), min(++) %.2e" % (m3pm, m3pp))
N0d = sp.integrate(ps * (1 - ps) ** 10 * (1 + 2 * ps), (ps, 0, 1))
g1d = sp.integrate(ps ** 3 * (1 - ps) ** 10 * (1 + 2 * ps), (ps, 0, 1))
I4d = sp.integrate(ps * (1 - ps) ** 9 * (1 + ps) * (1 - ps ** 2), (ps, 0, 1))
lamd = Cd * I4d - N0d
bpm, bpp, spm, spp = scan(lambda p_: (1 - p_) ** 9 * (1 + p_), lambda p_: (1 - p_) ** 10 * (1 + 2 * p_), float(Cd), float(lamd), JM=200)
check("E7 dressed weights (certified in D6): N0 = 17/1716, lam = C I4 - N0 = 19/15015 admissible, Lam >= 0 on the grid; C/N0 = 9438/85 (111.0), 1/I4 = 6006/61 (98.5)",
      N0d == sp.Rational(17, 1716) and lamd == sp.Rational(19, 15015) and lamd - g1d >= g1d / 9 and bpm[0] > -1e-13 and bpp[0] > -1e-13
      and Cd / N0d == sp.Rational(9438, 85) and 1 / I4d == sp.Rational(6006, 61), "min(+-) %.3e, min(++) %.3e" % (bpm[0], bpp[0]))
# numerical only: stronger dressing; the cone inequalities hold on a grid but the simple one-sign certificate does not apply
vn, un, Cn = (1 - pS) ** 9 * (1 + 3 * pS), (1 - pS) ** 10 * (1 + 5 * pS), sp.Rational(8, 7)
Pg, Zg = np.meshgrid(np.linspace(1e-6, 1 - 1e-4, 500), np.concatenate([np.geomspace(1e-4, 1e-1, 16), np.linspace(0.1, 1, 160)]))
nu_pm = sp.lambdify((pS, zS), nu(Cn / zS * vn / (1 - zS * pS ** 2) ** 7 - zS * un / (1 - zS * pS ** 2) ** 8), "numpy")(Pg, Zg)
nu_pp = sp.lambdify((pS, zS), nu(Cn / zS * vn - zS * un / (1 - zS * pS ** 2)), "numpy")(Pg, Zg)
N0n = sp.integrate(ps * (1 - ps) ** 10 * (1 + 5 * ps), (ps, 0, 1))
I4n = sp.integrate(ps * (1 - ps) ** 9 * (1 + 3 * ps) * (1 - ps ** 2), (ps, 0, 1))
bpm, bpp, spm, spp = scan(lambda p_: (1 - p_) ** 9 * (1 + 3 * p_), lambda p_: (1 - p_) ** 10 * (1 + 5 * p_), float(Cn), float(Cn * I4n - N0n), JM=200)
check("E8 [numerical only, NOT certified] v = (1-p)^9 (1+3p), u0 = (1-p)^10 (1+5p), C = 8/7: cone inequalities and Lam >= 0 on grids; would give C/N0 = 13728/161 (85.3), 1/I4 = 77",
      nu_pm.min() >= 0 and nu_pp.min() >= 0 and bpm[0] > -1e-13 and bpp[0] > -1e-13 and Cn / N0n == sp.Rational(13728, 161) and 1 / I4n == 77,
      "min(+-) %.3e, min(++) %.3e" % (bpm[0], bpp[0]))

# ----------------------------------------------------------------------------------------------
print("== F. what fails, and why ==")
# F1: forward-only improvement (delta = 0): the J-independent part of Lam(+-) is -z int psi0 y/(1+y) < 0
z1 = 1.0
y1 = z1 * pg * pg
lim = -z1 * float(np.sum(wg * psi0_ * y1 / (1 + y1)))
vals = []
for J in (60, 120, 240):
    s_ = float(np.sum(wg * (float(CW) * psi_ * (1 - y1) / z1 - psi0_ * z1) * eval_jacobi(J - 4, 0, 8, 1 - 2 * y1)))
    vals.append(s_ - z1 * z1 * g1f + z1 * float(np.sum(wg * psi0_ * y1 * y1 / (1 + y1))))
check("F1 obstruction: with forward subtractions only (delta = 0) Lam(+-)(m = M, J) -> -z int psi0 y/(1+y) < 0 as J grows",
      all(v < 0 for v in vals) and abs(vals[-1] - lim) < 1e-6, "Lam = %.3e %.3e %.3e, limit %.3e" % (tuple(vals) + (lim,)))
qq = sp.Symbol("q")
bare = sp.integrate(qq * (1 - qq) ** 2 * (1 + qq / 2) * (1 - qq ** 2) ** 4 * (1 - 10 * qq ** 2), (qq, 0, 1))
dressed = sp.integrate(qq * (1 - qq) ** 2 * (1 + qq / 2) * (1 - qq ** 2) ** 8 * (1 - 10 * qq ** 2), (qq, 0, 1))
check("F2 the scalar atom against d^5_{44} itself is negative (%s); with the carrier (1-y)^4 d^5_{44} = (1-y)^8 P^(0,8)_1 it is positive (%s)" % (bare, dressed),
      bare < 0 and dressed > 0)
# F3: a pole weight that is fine for (++) but too flat at p = M fails for (+-) at m = M
vals = [float(np.sum(wg * pg * (1 - pg) ** 2 * (1 + pg / 2) * (1 - pg ** 2) * eval_jacobi(k, 0, 8, 1 - 2 * pg ** 2))) for k in range(1, 40)]
check("F3 the scalar wavepacket p h(p) is not admissible in (+-): int p h (1-y) P^(0,8)_k dp < 0 at m = M for some k (needs the zero of order 9 at p = M)",
      min(vals) < 0, "min %.3e at k=%d" % (min(vals), 1 + int(np.argmin(vals))))

# ----------------------------------------------------------------------------------------------
print("== G. strings: level sums of the functional ==")
mp.dps = 25
uu = sp.Symbol("u")


def R_pm_sym(p_, n):
    if n == 1:
        return sp.Integer(2) ** p_
    return sp.cancel((sp.rf(uu + 1, n - 2) / sp.factorial(n)) ** 2 * (uu + n - 1) ** (2 - p_) * ((n - 1) + (n + 1) * uu) ** p_)


R_pp_sym = lambda p_, n: sp.expand((sp.rf(uu + 1, n - 1) / sp.factorial(n)) ** 2 * (1 + (n + uu) * uu / (n + 1)) ** p_)


def expand_in(poly_u, n, kind):
    px = sp.Poly(sp.expand(poly_u.subs(uu, n * (X - 1) / 2)), X)
    out = {}
    while not px.is_zero:
        k = px.degree()
        bk = sp.Poly(sp.jacobi(k, 0, 8, X) if kind == "pm" else sp.legendre(k, X), X)
        out[k] = px.LC() / bk.LC()
        px = px - out[k] * bk
    return out


def Lam_state(kind, z, Jk):
    """Lam for one state: kind 'pm' with k = Jk (J = k+4), or 'pp' with J = Jk; baseline weights, lam = 37/10296."""
    y = z * pg * pg
    delta = lam0 - g1f
    if kind == "pm":
        J = Jk + 4
        return float(np.sum(wg * (float(CW) * psi_ * (1 - y) / z - psi0_ * z) * eval_jacobi(Jk, 0, 8, 1 - 2 * y))) \
            + z * z * (delta * (J * (J + 1) - 21) - g1f) + z * float(np.sum(wg * psi0_ * y * y / (1 + y)))
    return float(np.sum(wg * (float(CW) * psi_ / z - psi0_ * z / (1 - y)) * eval_legendre(Jk, 1 - 2 * y))) \
        + z * z * (g1f + delta * Jk * (Jk + 1)) + z * float(np.sum(wg * psi0_ * y * y / (1 - y)))


def level_sum(p_, n):
    """the same functional evaluated on the residue functions of level n (no partial-wave expansion)."""
    q = pg * pg
    Rm = np.array([float(R_pm(p_, n, -mpf(x_))) for x_ in q])
    Rp = np.array([float(R_pp(p_, n, -mpf(x_))) for x_ in q])
    Rm0, Rp0 = float(R_pm(p_, n, mpf(0))), float(R_pp(p_, n, mpf(0)))
    dRm = float(mp.diff(lambda u: R_pm(p_, n, u), 0)) if n >= 2 else 0.0
    dRp = float(mp.diff(lambda u: R_pp(p_, n, u), 0))
    jet01 = dRm / n + dRp / n - Rp0 / n ** 2                              # d/du [R_pm/n + R_pp/(n+u)] at 0
    y = q / n
    pole = float(np.sum(wg * psi_ * ((n - q) * Rm + n * Rp)))
    ruleA = float(np.sum(wg * psi0_ * (Rm / n + Rp / (n - q))))
    T = ruleA + lam0 * (Rm0 - Rp0) / n ** 2 + (g1f - lam0) * jet01 \
        - Rm0 / n * float(np.sum(wg * psi0_ * y * y / (1 + y))) - Rp0 / n * float(np.sum(wg * psi0_ * y * y / (1 - y)))
    return float(CW) * pole - T


ok, okc = True, True
for p_ in (0, 1):
    for n in (1, 2, 3):
        cm = expand_in(sp.sympify(R_pm_sym(p_, n)), n, "pm")
        cp = expand_in(R_pp_sym(p_, n), n, "pp")
        okc &= all(v >= 0 for v in cm.values()) and all(v >= 0 for v in cp.values()) and all(J % 2 == 0 for J, v in cp.items() if v != 0)
        tot = sum(float(c) * Lam_state("pm", 1.0 / n, k) for k, c in cm.items()) + sum(float(c) * Lam_state("pp", 1.0 / n, J) for J, c in cp.items())
        ok &= abs(tot - level_sum(p_, n)) < 1e-9 * (1 + abs(tot))
check("G1 type II (p=0) and heterotic (p=1), levels 1-3: non-negative Jacobi/Legendre coefficients, and sum_J c_J Lam(J) equals the level sum from residues",
      ok and okc)
Ls = {p_: [level_sum(p_, n) for n in range(1, 31)] for p_ in (0, 1)}
check("G2 level sums of the functional are positive for n = 1..30 on both unitary strings", min(min(v) for v in Ls.values()) > 0,
      "p=0: L_1 = %.4e, L_30 = %.3e; p=1: L_1 = %.4e, L_30 = %.3e" % (Ls[0][0], Ls[0][-1], Ls[1][0], Ls[1][-1]))

# ----------------------------------------------------------------------------------------------
bad = [n for n, ok in RESULTS if not ok]
print("\n%d checks, %d failed" % (len(RESULTS), len(bad)))
if bad:
    for n in bad:
        print("  FAILED:", n)
    sys.exit(1)
print("ALL CHECKS PASSED")
