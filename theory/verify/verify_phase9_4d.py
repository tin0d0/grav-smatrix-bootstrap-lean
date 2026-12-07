#!/usr/bin/env python3
"""Verification of theory/nogo_4d_and_sharp_spinning.md  (Phase 9).

Run:  ../../python/.venv/bin/python verify_phase9_4d.py [--dump phase9_certificates.json]      (from theory/verify/)

Part N.  Hard-cutoff no-go in D = 4 without Bessel functions.  z = 1/m^2 in (0,1], y = z p^2, X = 1 - 2y.
   ladder      (1-y) P_J(1-2y) = [(J+1) P_{J+1} + (2J+1) P_J + J P_{J-1}] / (2(2J+1))
   expansion   (1-y)^n = sum_{J<=n} q_J P_J(1-2y),  q_J = (2J+1) n!^2 / ((n-J)! (n+J+1)!) > 0,  q_0 = 1/(n+1)
   hence       N_J := int psi(p) P_J(1-2zp^2) dp >= 0 for J <= n   =>   (n+1) int psi (1-zp^2)^n dp >= int psi dp      (*)
   and         psi >= 0 supported in [mu,1], a = z mu^2, n >= 2/a^2   =>   (*) fails, so N_J < 0 for some 1 <= J <= n.
Part S.  Sharper certified weights for the non-supersymmetric graviton functional of Phase 8
   (theory/unconditional_4d_spinning.md, same Lam(+-), Lam(++), same four cone certificates):
   v_d = (1-p)^9 a_d(p) with  v_d'' - p v_d''' = c_d p^(d+1) (1-p)^6,  d = 1..4.
Every check prints PASS/FAIL; exit code 0 iff all pass.
"""
import json
import sys
from fractions import Fraction as Fr
from math import ceil, comb, factorial, gcd

import numpy as np
import sympy as sp
from mpmath import mp, mpf, quad, legendre, log, exp, log1p, sqrt
from numpy.polynomial.legendre import leggauss
from scipy.optimize import linprog
from scipy.special import eval_jacobi, eval_legendre

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""), flush=True)


# ==============================================================================================
print("== N. hard-cutoff no-go: Legendre ladders only ==")
X, ys, nS, LS = sp.symbols("X y n L")

ok = all(sp.expand((1 + X) / 2 * sp.legendre(J, X)
                   - ((J + 1) * sp.legendre(J + 1, X) + (2 * J + 1) * sp.legendre(J, X) + J * (sp.legendre(J - 1, X) if J else 0)) / (2 * (2 * J + 1))) == 0
         for J in range(0, 15))
check("N1 ladder: (1-y) P_J = [(J+1) P_{J+1} + (2J+1) P_J + J P_{J-1}]/(2(2J+1)), all coefficients >= 0  (J = 0..14; from the three-term recurrence)", ok)


def sleg(J):
    """coefficients in y of P_J(1-2y)"""
    return [Fr((-1) ** k * comb(J, k) * comb(J + k, k)) for k in range(J + 1)]


def qcoef(n, J):
    return Fr((2 * J + 1) * factorial(n) ** 2, factorial(n - J) * factorial(n + J + 1))


ok = True
for n in range(0, 41):
    acc = [Fr(0)] * (n + 1)
    for J in range(n + 1):
        for k, c in enumerate(sleg(J)):
            acc[k] += qcoef(n, J) * c
    ok &= acc == [Fr((-1) ** k * comb(n, k)) for k in range(n + 1)]
    ok &= all(qcoef(n, J) > 0 for J in range(n + 1)) and sum(qcoef(n, J) for J in range(n + 1)) == 1 and qcoef(n, 0) == Fr(1, n + 1)
check("N2 expansion: (1-y)^n = sum_{J=0}^n q_J P_J(1-2y), q_J = (2J+1) n!^2/((n-J)!(n+J+1)!) > 0, sum q_J = 1, q_0 = 1/(n+1)  (exact, n = 0..40)", ok)

lhs = (nS + 1) ** 2 / ((nS + 1 - LS) * (nS + LS + 2))
rhs = sp.Rational(1, 2) + LS / (2 * (2 * LS + 1)) * (nS + LS + 1) / (nS - LS + 1) + (LS + 1) / (2 * (2 * LS + 1)) * (nS - LS) / (nS + LS + 2)
ok = sp.simplify(lhs - rhs) == 0
# the same statement as a recursion on the closed form, boundary rows included
for n in range(0, 25):
    for L in range(0, n + 2):
        q = lambda m, j: qcoef(m, j) if 0 <= j <= m else Fr(0)
        rec = q(n, L) / 2 + (Fr(L, 2 * (2 * L - 1)) * q(n, L - 1) if L >= 1 else 0) + Fr(L + 1, 2 * (2 * L + 3)) * q(n, L + 1)
        ok &= rec == q(n + 1, L)
check("N3 induction step in closed form: q^{n+1}_L = q^n_L/2 + L q^n_{L-1}/(2(2L-1)) + (L+1) q^n_{L+1}/(2(2L+3)); "
      "as a rational identity (n+1)^2/((n+1-L)(n+L+2)) = 1/2 + ...  (symbolic, and n <= 24 with boundary rows)", ok)

ok = all(sum(c / (k + 1) for k, c in enumerate(sleg(J))) == (1 if J == 0 else 0) for J in range(0, 61))
check("N4 alternative route to q_0: int_0^1 P_J(1-2y) dy = delta_{J,0}  (exact, J = 0..60), so q_0 = int_0^1 (1-y)^n dy = 1/(n+1)", ok)


def ecoef(n, J):
    """coefficient of P_J in X^(2n), J even"""
    m, h = 2 * n, (2 * n - J) // 2
    dfact = 1
    for i in range(m + J + 1, 0, -2):
        dfact *= i
    return Fr((2 * J + 1) * factorial(m), 2 ** h * factorial(h) * dfact)


ok = True
for n in range(0, 16):
    tot = sum(ecoef(n, J) * sp.legendre(J, X) for J in range(0, 2 * n + 1, 2))
    ok &= sp.expand(tot - X ** (2 * n)) == 0 and all(ecoef(n, J) > 0 for J in range(0, 2 * n + 1, 2)) and ecoef(n, 0) == Fr(1, 2 * n + 1)
ok &= all(sp.expand(X * sp.legendre(J, X) - ((J + 1) * sp.legendre(J + 1, X) + J * sp.legendre(J - 1, X)) / (2 * J + 1)) == 0 for J in range(1, 15))
check("N5 even spins: X^(2n) = sum_{J even <= 2n} e_J P_J(X), e_J > 0, e_0 = 1/(2n+1)  (n = 0..15; from X P_J = [(J+1)P_{J+1} + J P_{J-1}]/(2J+1))", ok)

ok, worst = True, 0.0
for i in range(1, 201):
    a = Fr(i, 200)
    n = ceil(2 / a ** 2)
    for nn in (n, n + 1, n + 7, 2 * n, 10 * n):
        if nn <= 400:
            val = (nn + 1) * (1 - a) ** nn
            ok &= val < 1 and (1 - a) ** nn * (1 + nn * a + Fr(nn * (nn - 1), 2) * a ** 2) <= 1
        else:
            mp.dps = 30
            val = (nn + 1) * exp(nn * log1p(-mpf(a.numerator) / a.denominator))
            ok &= val < 1
        worst = max(worst, float(val))
    # the stronger form used for the full functional: n >= 4/a^2  =>  (n+1)(1-a)^n <= 1/2
    n4 = ceil(4 / a ** 2)
    v4 = (n4 + 1) * (1 - a) ** n4 if n4 <= 400 else (n4 + 1) * exp(n4 * log1p(-mpf(a.numerator) / a.denominator))
    ok &= 2 * v4 <= 1
check("N6 arithmetic: 0 < a <= 1, n >= 2/a^2  =>  (n+1)(1-a)^n <= (n+1)/(1 + na + n(n-1)a^2/2) < 1;  n >= 4/a^2 => (n+1)(1-a)^n <= 1/2  (a = i/200)", ok,
      "largest (n+1)(1-a)^n = %.4f" % worst)


def moments_cut(mu, kmax, sq=False):
    """m_k = int_mu^1 psi p^(2k) dp for psi = (p-mu)(1-p)  [or its square], exact"""
    t = sp.Symbol("t")
    psi = (t - sp.Rational(mu.numerator, mu.denominator)) * (1 - t)
    if sq:
        psi = psi ** 2
    co = sp.Poly(sp.expand(psi), t).all_coeffs()[::-1]
    co = [Fr(int(c.p), int(c.q)) for c in co]
    out = []
    for k in range(kmax + 1):
        out.append(sum(c * (1 - mu ** (j + 2 * k + 1)) / (j + 2 * k + 1) for j, c in enumerate(co)))
    return out


def NJ(mom, J, z):
    return sum(c * z ** k * mom[k] for k, c in enumerate(sleg(J)))


ok, det = True, []
for (mu, z, sq) in ((Fr(1, 2), Fr(1), False), (Fr(4, 5), Fr(1), False), (Fr(2, 3), Fr(1), True), (Fr(4, 5), Fr(1, 4), False), (Fr(1, 2), Fr(9, 10), True)):
    a = z * mu ** 2
    n = ceil(2 / a ** 2)
    mom = moments_cut(mu, n, sq)
    N = [NJ(mom, J, z) for J in range(n + 1)]
    star = sum(Fr((-1) ** k * comb(n, k)) * z ** k * mom[k] for k in range(n + 1))          # int psi (1-zp^2)^n
    ident = sum(qcoef(n, J) * N[J] for J in range(n + 1)) == star
    witness = sum(qcoef(n, J) * N[J] for J in range(1, n + 1))
    first = next(J for J in range(n + 1) if N[J] < 0)
    ok &= ident and (n + 1) * star < mom[0] and witness < 0 and witness == star - mom[0] / (n + 1) and N[0] > 0 and 1 <= first <= n
    det.append("mu=%s z=%s: n=%d, first negative J=%d" % (mu, z, n, first))
check("N7 Theorem N on cut-off weights (exact rationals): sum_J q_J N_J = int psi (1-zp^2)^n, (n+1) int psi (1-zp^2)^n < int psi, "
      "sum_{J=1}^n q_J N_J < 0, so some N_J < 0 with 1 <= J <= n = ceil(2/(z mu^2)^2)", ok, "; ".join(det))

mp.dps = 25
xq, wq = leggauss(1400)
pg, wg = (xq + 1) / 2, wq / 2
ok, det = True, []
for mu in (mpf("0.2"), mpf("0.1")):
    n = int(ceil(2 / mu ** 4))
    psi = lambda p_: (p_ - mu) * (1 - p_)
    tot = quad(psi, [mu, 1])
    star = quad(lambda p_: psi(p_) * exp(n * log1p(-p_ * p_)), [mu, mu + 5 / sqrt(n), 1])
    pm_ = float(mu) + (1 - float(mu)) * pg
    wm_ = (1 - float(mu)) * wg
    vals = [float(np.sum(wm_ * (pm_ - float(mu)) * (1 - pm_) * eval_legendre(J, 1 - 2 * pm_ ** 2))) for J in range(0, 80)]
    first = next(J for J, v_ in enumerate(vals) if v_ < -1e-12)
    ok &= (n + 1) * star < tot and first >= 1
    det.append("mu=%s: n=%d, (n+1) int psi (1-p^2)^n / int psi = %s, first negative J = %d" % (mp.nstr(mu, 2), n, mp.nstr((n + 1) * star / tot, 3), first))
check("N8 small cutoffs at m = M (psi = (p-mu)(1-p), numerical): (*) fails at n = ceil(2/mu^4); the first negative spin is far below n", ok, "; ".join(det))

ok, det = True, []
for (mu, z) in ((Fr(4, 5), Fr(1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(2, 3), Fr(1, 4))):
    a2 = 2 * z * mu ** 2
    n2 = ceil(1 / a2 ** 2)                                # 2n >= 2/(2a)^2
    mom = moments_cut(mu, 2 * n2)
    N = {J: NJ(mom, J, z) for J in range(0, 2 * n2 + 1, 2)}
    # int psi X^(2n) with X = 1 - 2 z p^2
    star = sum(Fr(comb(2 * n2, k) * (-2) ** k) * z ** k * mom[k] for k in range(2 * n2 + 1))
    ident = sum(ecoef(n2, J) * N[J] for J in N) == star
    witness = sum(ecoef(n2, J) * N[J] for J in N if J >= 2)
    ok &= ident and witness < 0 and (2 * n2 + 1) * star < mom[0]
    det.append("mu=%s z=%s: spins <= %d, first negative even J = %d" % (mu, z, 2 * n2, next(J for J in sorted(N) if N[J] < 0)))
check("N9 even spins only, z <= 1/2 (the (++) channel of gravitons): sum_{J even >= 2} e_J N_J = int psi [X^(2n) - 1/(2n+1)] < 0 for 2n >= 2/(2 z mu^2)^2", ok,
      "; ".join(det))

# ---- full two-rule functional of Phase 7:  Lam(z,J) = int G_z(p) P_J(1-2y) dp + c_z
mp.dps = 30


def full_terms(mu, C, z, n, psi, psi0):
    """the three terms of sum_{J=1}^n q_J Lam(z,J) = T1 + T2 + T3, in closed form (no Legendre functions)"""
    Qt = lambda p_: exp(n * log1p(-z * p_ * p_)) - mpf(1) / (n + 1)
    w = 1 / sqrt(mpf(n) * z)
    brk = sorted(set([mpf(0)] + [min(mpf(1), j * w) for j in (1, 3, 8, 20)] + [mpf(1)]))
    brk_mu = sorted(set([mu] + [min(mpf(1), mu + j * w) for j in (1, 3, 8, 20)] + [mpf(1)]))
    T1 = quad(lambda p_: C / z * psi(p_) * (2 - z * p_ * p_) * Qt(p_), brk_mu)
    T2 = -quad(lambda p_: psi0(p_) * z * (2 - z * p_ * p_) / (1 - z * p_ * p_) * Qt(p_), brk)
    c = 2 * z * quad(lambda p_: psi0(p_) * (z * p_ * p_) ** 2 / (1 - (z * p_ * p_) ** 2), [0, 1])
    return T1, T2, c * n / (n + 1), c


mu_, C_ = mpf("0.5"), mpf(1)
psi_f = lambda p_: (p_ - mu_) * (1 - p_)
psi0_f = lambda p_: p_ * (1 - p_)                       # no cutoff at all on the contact weight
I_, K_, B0_ = quad(psi_f, [mu_, 1]), quad(psi0_f, [0, 1]), mpf(1) / 4
# (i) the summation identity itself, small n, by direct Legendre integrals
z_, n_ = mpf("0.3"), 6
T1, T2, T3, c_ = full_terms(mu_, C_, z_, n_, psi_f, psi0_f)
direct = mpf(0)
for J in range(1, n_ + 1):
    G = lambda p_: (C_ / z_ * psi_f(p_) * (2 - z_ * p_ * p_) if p_ >= mu_ else 0) - psi0_f(p_) * z_ * (2 - z_ * p_ * p_) / (1 - z_ * p_ * p_)
    lamJ = quad(lambda p_: G(p_) * legendre(J, 1 - 2 * z_ * p_ * p_), [0, mu_, 1]) + c_
    direct += mpf(qcoef(n_, J).numerator) / qcoef(n_, J).denominator * lamJ
check("N10 full functional, identity: sum_{J=1}^n q_J Lam(z,J) = int G_z [(1-y)^n - 1/(n+1)] dp + c_z n/(n+1)  (n = 6, z = 0.3, mp)", abs(direct - (T1 + T2 + T3)) < mpf(10) ** -20,
      "difference %s" % mp.nstr(abs(direct - (T1 + T2 + T3)), 3))
# (ii) Theorem N+ : explicit threshold and the three bounds
ok, det = True, []
for Cx in (mpf(1), mpf(100), mpf(10) ** 4):
    zstar = min(mpf(1) / 2, (Cx * I_ * mu_ ** 2 / (108 * B0_)) ** 2, sqrt(Cx * I_ * mu_ ** 4 / (96 * K_)))
    for zz in (zstar * mpf("0.999"), zstar / 7):
        a = zz * mu_ ** 2
        n = int(ceil(4 / a ** 2))
        T1, T2, T3, c_ = full_terms(mu_, Cx, zz, n, psi_f, psi0_f)
        b1 = -Cx * I_ / (2 * zz * (n + 1))
        b2 = 3 * zz ** mpf("1.5") * B0_ * mu_ ** 2 + 3 * zz * K_ / (n + 1)
        b3 = mpf(8) / 3 * zz ** 3 * K_
        ok &= T1 <= b1 and abs(T2) <= b2 and 0 <= T3 <= b3 and T1 + T2 + T3 < 0 and b1 + b2 + b3 < 0
    det.append("C=%s: z* = %s" % (mp.nstr(Cx, 3), mp.nstr(zstar, 3)))
check("N11 Theorem N+ (pole weight cut off at mu, contact weight arbitrary bounded): for z < z* = min{1/2, (C I mu^2/(108 B0))^2, (C I mu^4/(96 K))^(1/2)} "
      "and n = ceil(4/(z mu^2)^2): T1 <= -C I/(2z(n+1)), |T2| <= 3 z^(3/2) B0 mu^2 + 3zK/(n+1), 0 <= T3 <= (8/3) z^3 K, sum < 0", ok, "; ".join(det))
# (iii) an actual negative kernel at a moderate mass
zz = 0.02
G = np.where(pg >= 0.5, 1 / zz * (pg - 0.5) * (1 - pg) * (2 - zz * pg ** 2), 0.0) - pg * (1 - pg) * zz * (2 - zz * pg ** 2) / (1 - zz * pg ** 2)
cz = 2 * zz * np.sum(wg * pg * (1 - pg) * (zz * pg ** 2) ** 2 / (1 - (zz * pg ** 2) ** 2))
lam = [float(np.sum(wg * G * eval_legendre(J, 1 - 2 * zz * pg ** 2)) + cz) for J in range(0, 200)]
Jneg = int(np.argmin(lam))
check("N12 the same example at m^2 = 50 M^2, C = 1: Lam(z,J) is negative at a moderate spin", min(lam) < -1e-3 and lam[0] > 0,
      "min %.3e at J = %d (first negative J = %d)" % (min(lam), Jneg, next(J for J, l in enumerate(lam) if l < 0)))

# ---- the spinning (++) functional of Phase 8 (even spins, with the J(J+1) term)
ok = all(sum(qcoef(n, J) * J * (J + 1) for J in range(n + 1)) == n for n in range(0, 41))
ok &= all(sum(ecoef(n, J) * J * (J + 1) for J in range(0, 2 * n + 1, 2)) == 4 * n for n in range(0, 16))
check("N15 mean Casimir of the test polynomials: sum_J q_J J(J+1) = n for (1-y)^n, sum_J e_J J(J+1) = 4n for X^(2n)  (= 2 f'(1), from the Legendre equation)", ok)

mp.dps = 30
gam1_ = quad(lambda p_: p_ ** 3 * (1 - p_) ** 10, [0, 1])
psi0s = lambda p_: p_ * (1 - p_) ** 10
Ks, B0s, dl_ = quad(psi0s, [0, 1]), mpf(1) / 11 * (mpf(10) / 11) ** 10, gam1_


def lam_pp(z, J):
    Gpp = lambda p_: (C_ / z * psi_f(p_) if p_ >= mu_ else 0) - psi0s(p_) * z / (1 - z * p_ * p_)
    return (quad(lambda p_: Gpp(p_) * legendre(J, 1 - 2 * z * p_ * p_), [0, mu_, 1]) + z * z * (gam1_ + dl_ * J * (J + 1))
            + z * quad(lambda p_: psi0s(p_) * (z * p_ * p_) ** 2 / (1 - z * p_ * p_), [0, 1]))


def spin_terms(z, n):
    Qe = lambda p_: exp(2 * n * log(1 - 2 * z * p_ * p_)) - mpf(1) / (2 * n + 1)
    w = 1 / sqrt(mpf(n) * z)
    brk = sorted(set([mpf(0)] + [min(mpf(1), j * w) for j in (1, 3, 8, 20)] + [mpf(1)]))
    pole = quad(lambda p_: C_ / z * psi_f(p_) * Qe(p_), [mu_, min(mpf(1), mu_ + 3 * w), 1])
    cont = -quad(lambda p_: psi0s(p_) * z / (1 - z * p_ * p_) * Qe(p_), brk)
    cprime = z * quad(lambda p_: psi0s(p_) * (z * p_ * p_) ** 2 / (1 - z * p_ * p_), [0, 1])
    rest = mpf(2 * n) / (2 * n + 1) * (z * z * gam1_ + cprime)
    return pole, cont, rest, 4 * n * dl_ * z * z


z_, n_ = mpf("0.3"), 3
direct = sum(mpf(ecoef(n_, J).numerator) / ecoef(n_, J).denominator * lam_pp(z_, J) for J in (2, 4, 6))
ok = abs(direct - sum(spin_terms(z_, n_))) < mpf(10) ** -20
det = []
for zz in (mpf("1e-3"), mpf("1e-5")):
    a = zz * mu_ ** 2
    n = int(ceil(log(1 / a) / (2 * a)))
    pole, cont, rest, cas = spin_terms(zz, n)
    ok &= (2 * n + 1) * exp(2 * n * log(1 - 2 * a)) <= mpf(1) / 2
    ok &= pole <= -C_ * I_ / (2 * zz * (2 * n + 1)) and abs(cont) <= 2 * zz * (B0s / sqrt(n * zz) + Ks / (2 * n + 1)) and 0 <= rest <= zz * zz * Ks + 2 * zz ** 3 * Ks
    ok &= pole + cont + rest + cas < 0
    det.append("z=%s: n=%d, pole %s, Casimir term %s, rest %s" % (mp.nstr(zz, 2), n, mp.nstr(pole, 3), mp.nstr(cas, 3), mp.nstr(cont + rest, 3)))
ok &= all((2 * ceil(log(1 / mpf(i) / 400) / (2 * mpf(i) / 400)) + 1) * (1 - 2 * mpf(i) / 400) ** (2 * ceil(log(1 / (mpf(i) / 400)) / (2 * mpf(i) / 400))) <= mpf(1) / 2 for i in range(1, 101))
check("N16 Theorem N_s (spinning (++) functional, even spins, delta > 0): sum_{J even >= 2} e_J Lam(++)(z,J) = pole + contact + rest + 4 n delta z^2 "
      "(identity at n = 3); with n = ceil(ln(1/a)/(2a)), a = z mu^2 <= 1/4: (2n+1)(1-2a)^(2n) <= 1/2 and the sum is < 0 for small z", ok, "; ".join(det))
zz = 0.02
Gpp = np.where(pg >= 0.5, 1 / zz * (pg - 0.5) * (1 - pg), 0.0) - pg * (1 - pg) ** 10 * zz / (1 - zz * pg ** 2)
lam = [float(np.sum(wg * Gpp * eval_legendre(J, 1 - 2 * zz * pg ** 2))) + zz * zz * float(gam1_) * (1 + J * (J + 1)) for J in range(0, 200, 2)]
check("N17 the same example at m^2 = 50 M^2: Lam(++)(z,J) is negative at an even spin although delta J(J+1) > 0", min(lam) < -1e-3 and lam[0] > 0,
      "min %.3e at J = %d" % (min(lam), 2 * int(np.argmin(lam))))

# ---- consequences of (*) for weights that ARE admissible
pS, zS, tS = sp.symbols("p z t", positive=True)
hat_s = lambda q: 1 - sp.Rational(3, 2) * q + q ** 3 / 2


def v_family(d):
    """v_d(p) = int_p^1 h(p/t) beta_d(t) dt, beta_d = Beta(d+3,7) density; returns (v, dressing coefficients a_0..a_d)"""
    dens = tS ** (d + 2) * (1 - tS) ** 6 * sp.Rational(factorial(d + 9), factorial(d + 2) * factorial(6))
    v = sp.expand(sp.integrate(sp.expand(hat_s(pS / tS) * dens), (tS, pS, 1)))
    quo, rem = sp.div(sp.Poly(v, pS), sp.Poly((1 - pS) ** 9, pS))
    assert rem.is_zero
    return v, quo.all_coeffs()[::-1]


mp.dps = 25
ok, det = True, []
weights = {"p(1-p)^2(1+p/2)": pS * hat_s(pS), "p(1-p)^4": pS * (1 - pS) ** 4, "p(1-p)^9": pS * (1 - pS) ** 9,
           "p v_1": pS * v_family(1)[0], "p v_4": pS * v_family(4)[0]}
for name, w in weights.items():
    wp = sp.Poly(sp.expand(w), pS)
    co = [Fr(int(c.p), int(c.q)) for c in wp.all_coeffs()[::-1]]
    tot = sum(c / (j + 1) for j, c in enumerate(co))
    slope = co[1]                                             # lim psi/p
    # int_0^1 p^j (1-p^2)^n dp = (1/2) B((j+1)/2, n+1): exact for the ratio via mp
    worst = min((n + 1) * sum(mpf(c.numerator) / c.denominator * mp.beta(mpf(j + 1) / 2, n + 1) / 2 for j, c in enumerate(co)) / (mpf(tot.numerator) / tot.denominator)
                for n in list(range(0, 60)) + [100, 300, 1000, 3000])
    f = sp.lambdify(pS, w, "mpmath")
    k2 = min(quad(lambda p_: f(p_) / max(p_, m_) ** 2, [0, m_, 1]) / (2 * log(1 / m_) * (mpf(tot.numerator) / tot.denominator)) for m_ in (mpf("0.5"), mpf("0.1"), mpf("0.01"), mpf("0.001")))
    ok &= worst >= 1 - mpf(10) ** -15 and tot <= slope / 2 and k2 >= 1
    det.append("%s: min ratio %s" % (name, mp.nstr(worst, 4)))
check("N13 necessary conditions on admissible pole weights (hat-cone weights of Phases 7-9): (n+1) int psi (1-p^2)^n >= int psi for all n; "
      "int psi <= (1/2) lim psi/p; int psi/max(p,mu)^2 >= 2 ln(1/mu) int psi", ok, "; ".join(det))
ok = True
for N_ in (1, 2, 5, 17, 100):
    for xx in (Fr(1, 1000), Fr(1, 10), Fr(1, 2), Fr(9, 10), Fr(1)):
        val = (1 - (1 - xx) ** N_) / xx
        ok &= val <= min(1 / xx, N_) and val == sum((1 - xx) ** j for j in range(N_))
mp.dps = 20
ok &= all(mp.harmonic(int(1 / m_ ** 2)) >= 2 * log(1 / m_) for m_ in (mpf("0.9"), mpf("0.5"), mpf("0.3"), mpf("0.01")))
check("N14 the two elementary facts behind the last inequality: sum_{j<N} (1-x)^j = (1-(1-x)^N)/x <= min(1/x, N);  H_{floor(1/mu^2)} >= 2 ln(1/mu)", ok)

# ==============================================================================================
print("== S. sharper certified weights for non-supersymmetric gravitons ==")
Pp, Pz = sp.symbols("p z")
Dp_ = sp.Poly(1 - Pz * Pp ** 2, Pp, Pz)
ONEMP6 = sp.Poly((1 - Pp) ** 6, Pp, Pz)
pP = sp.Poly(Pp, Pp, Pz)
zpP = sp.Poly(Pz * Pp, Pp, Pz)
z2P = sp.Poly(Pz ** 2, Pp, Pz)


def nu_num(Q, m):
    """Q polynomial in p.  Returns the polynomial (1-zp^2)^(m+3) * nu[Q/(1-zp^2)^m],  nu[W] = W'' - p W''';  for m = 0 simply nu[Q]."""
    Q = sp.Poly(Q, Pp, Pz)
    if m == 0:
        return Q.diff(Pp).diff(Pp) - pP * Q.diff(Pp).diff(Pp).diff(Pp)
    N1 = Q.diff(Pp) * Dp_ + 2 * m * zpP * Q
    N2 = N1.diff(Pp) * Dp_ + 2 * (m + 1) * zpP * N1
    N3 = N2.diff(Pp) * Dp_ + 2 * (m + 2) * zpP * N2
    return N2 * Dp_ - pP * N3


def clear6(P):
    quo, rem = sp.div(P, ONEMP6)
    assert rem.is_zero
    return quo


def bernstein(P):
    """P(p,z) = sum_{r,s} c[r][s] p^(Dp-r) (1-p)^r z^(Dz-s) (1-z)^s ;  returns (Dp, Dz, c) with exact Fractions.
    Same numbers as the coefficients of alpha^r beta^s after p = 1/(1+alpha), z = 1/(1+beta)."""
    Dp, Dz = P.degree(Pp), P.degree(Pz)
    c = [[Fr(0)] * (Dz + 1) for _ in range(Dp + 1)]
    for (i, j), co in P.terms():
        co = Fr(int(co.p), int(co.q))
        for r in range(Dp - i + 1):
            for s in range(Dz - j + 1):
                c[r][s] += co * comb(Dp - i, r) * comb(Dz - j, s)
    return Dp, Dz, c


def one_sign(P):
    Dp, Dz, c = bernstein(P)
    flat = [x for row in c for x in row]
    return min(flat) >= 0, sum(1 for x in flat if x != 0), (Dp, Dz, c)


def certificates(a, w, C):
    """a, w: dressing coefficients, v = (1-p)^9 sum a_i p^i, u0 = (1-p)^10 sum w_j p^j"""
    v = (1 - Pp) ** 9 * sum(sp.Rational(c) * Pp ** i for i, c in enumerate(a))
    u = (1 - Pp) ** 10 * sum(sp.Rational(c) * Pp ** j for j, c in enumerate(w))
    pole_pp = clear6(nu_num(v, 0))
    pole_pm = clear6(nu_num(v, 7))
    ker_pm = clear6(sp.Rational(C) * nu_num(v, 7) * Dp_ - z2P * nu_num(u, 8))
    ker_pp = clear6(sp.Rational(C) * nu_num(v, 0) * Dp_ ** 4 - z2P * nu_num(u, 1))
    return {"pole_pp": pole_pp, "pole_pm": pole_pm, "ker_pm": ker_pm, "ker_pp": ker_pp}


# the route used here against the definition, once
nu_def = lambda W: sp.diff(W, Pp, 2) - Pp * sp.diff(W, Pp, 3)
v1 = (1 - Pp) ** 9 * (1 + 4 * Pp)
u1 = (1 - Pp) ** 10 * (1 + 10 * Pp)
c1 = certificates([1, 4], [1, 10], sp.Rational(7, 4))
Dx = 1 - Pz * Pp ** 2
ok = sp.cancel(nu_def(v1 / Dx ** 7) * Dx ** 10 / (1 - Pp) ** 6 - c1["pole_pm"].as_expr()) == 0
ok &= sp.cancel((sp.Rational(7, 4) * nu_def(v1 / Dx ** 7) - Pz ** 2 * nu_def(u1 / Dx ** 8)) * Dx ** 11 / (1 - Pp) ** 6 - c1["ker_pm"].as_expr()) == 0
ok &= sp.cancel((sp.Rational(7, 4) * nu_def(v1) - Pz ** 2 * nu_def(u1 / Dx)) * Dx ** 4 / (1 - Pp) ** 6 - c1["ker_pp"].as_expr()) == 0
check("S0 certificate polynomials: closed derivative formula for (1-zp^2)^(m+3) nu[Q/(1-zp^2)^m] agrees with direct differentiation (three cases)", ok)

CD = {1: 2520, 2: 6930, 3: 16632, 4: 36036}
DRESS = {1: [1, 4], 2: [1, sp.Rational(39, 8), sp.Rational(63, 8)], 3: [1, sp.Rational(27, 5), sp.Rational(63, 5), 14],
         4: [1, sp.Rational(23, 4), sp.Rational(63, 4), sp.Rational(259, 10), sp.Rational(231, 10)]}
C3X = {1: sp.Rational(12012, 173), 2: sp.Rational(1820, 33), 3: sp.Rational(18200, 393), 4: sp.Rational(71400, 1769)}
ok, det = True, []
VD = {}
for d in (1, 2, 3, 4):
    v, a = v_family(d)
    VD[d] = v
    cd = sp.Rational(3 * factorial(d + 9), factorial(d + 2) * factorial(6))
    I4 = sp.integrate(pS * v * (1 - pS ** 2), (pS, 0, 1))
    I0 = sp.integrate(pS * v, (pS, 0, 1))
    Et2 = sp.Rational((d + 3) * (d + 4), (d + 10) * (d + 11))
    Et4 = Et2 * sp.Rational((d + 5) * (d + 6), (d + 12) * (d + 13))
    ok &= a == DRESS[d] and cd == CD[d] and sp.expand(sp.diff(v, pS, 2) - pS * sp.diff(v, pS, 3) - cd * pS ** (d + 1) * (1 - pS) ** 6) == 0
    ok &= v.subs(pS, 0) == 1 and I4 == Et2 / 10 - 3 * Et4 / 140 and 1 / I4 == C3X[d] and I0 == Et2 / 10
    ok &= all(sp.diff(v, pS).subs(pS, sp.Rational(i, 40)) <= 0 for i in range(41))
    det.append("d=%d: C3 = %s = %.3f" % (d, C3X[d], float(C3X[d])))
check("S1 pole weights v_d = int_p^1 h(p/t) Beta(d+3,7)(t) dt = (1-p)^9 a_d(p): a_1 = 1+4p, a_2 = (8+39p+63p^2)/8, a_3 = (5+27p+63p^2+70p^3)/5, "
      "a_4 = (20+115p+315p^2+518p^3+462p^4)/20;  nu[v_d] = c_d p^(d+1)(1-p)^6, c_d = 2520, 6930, 16632, 36036;  v_d(0) = 1, v_d decreasing; "
      "int p v_d (1-p^2) = E t^2/10 - 3 E t^4/140", ok, "; ".join(det))

TIERS = {
    1: dict(w=[1, 10], C=sp.Rational(7, 4), A=sp.Rational(91)),
    2: dict(w=[1, 7, 17], C=sp.Rational(15, 11), A=sp.Rational(273, 4)),
    3: dict(w=[1, 7, 19, 33], C=sp.Rational(100, 77), A=sp.Rational(13000, 227)),
    4: dict(w=[1, 7, 24, 38, 62], C=sp.Rational(120, 91), A=sp.Rational(1600, 31)),
}
CERTS, counts = {}, {}
ok_pole, ok_ker = True, True
for d, T in TIERS.items():
    cs = certificates(DRESS[d], T["w"], T["C"])
    CERTS[d] = {}
    for name, P in cs.items():
        good, nz, data = one_sign(P)
        CERTS[d][name] = (P, data)
        counts[(d, name)] = nz
        if name.startswith("pole"):
            ok_pole &= good
        else:
            ok_ker &= good
    ok_pole &= counts[(d, "pole_pp")] == 1 and sp.expand(cs["pole_pp"].as_expr() - CD[d] * Pp ** (d + 1)) == 0
check("S2 pole certificates, d = 1..4: nu[v_d]/(1-p)^6 = c_d p^(d+1) (one monomial), and (1-zp^2)^10 nu[v_d/(1-zp^2)^7]/(1-p)^6 has only "
      "non-negative coefficients in p^i (1-p)^j z^k (1-z)^l", ok_pole, "non-zero coefficients (+-): " + ", ".join(str(counts[(d, "pole_pm")]) for d in TIERS))
check("S3 kernel certificates, four tiers: (1-zp^2)^11 [C nu[v/(1-zp^2)^7] - z^2 nu[u0/(1-zp^2)^8]]/(1-p)^6 and (1-zp^2)^4 [C nu[v] - z^2 nu[u0/(1-zp^2)]]/(1-p)^6 "
      "have only non-negative coefficients in p^i (1-p)^j z^k (1-z)^l", ok_ker,
      "; ".join("d=%d: %d and %d terms" % (d, counts[(d, "ker_pm")], counts[(d, "ker_pp")]) for d in TIERS))

okr = True
for d in TIERS:
    for name in ("pole_pm", "ker_pm", "ker_pp"):
        P, (Dp, Dz, c) = CERTS[d][name]
        rebuilt = sum(sp.Rational(c[r][s].numerator, c[r][s].denominator) * Pp ** (Dp - r) * (1 - Pp) ** r * Pz ** (Dz - s) * (1 - Pz) ** s
                      for r in range(Dp + 1) for s in range(Dz + 1) if c[r][s] != 0)
        okr &= sp.expand(rebuilt - P.as_expr()) == 0
check("S3b the certificates as identities: each polynomial equals sum c[r][s] p^(Dp-r) (1-p)^r z^(Dz-s) (1-z)^s with the tabulated c[r][s] >= 0 (12 identities)", okr)

# sharpness of the rounded C, and failure just below
okf, det = True, []
CMIN = {1: sp.Rational(463, 265), 2: sp.Rational(1756, 1289), 3: sp.Rational(100, 77), 4: sp.Rational(120, 91)}
for d, T in TIERS.items():
    cs = certificates(DRESS[d], T["w"], CMIN[d])
    okf &= one_sign(cs["ker_pm"])[0] and one_sign(cs["ker_pp"])[0] and CMIN[d] <= T["C"]
    cs = certificates(DRESS[d], T["w"], CMIN[d] - sp.Rational(1, 10 ** 6))
    okf &= not (one_sign(cs["ker_pm"])[0] and one_sign(cs["ker_pp"])[0])
    det.append("d=%d: %s <= C = %s" % (d, CMIN[d], T["C"]))
check("S4 smallest C for which these one-sign certificates hold (exact), and failure 10^-6 below it", okf, "; ".join(det))

okb, okc, det = True, True, []
R_ = sp.Rational
EXACT = {1: (R_(1, 52), R_(41, 6864), R_(91, 66), R_(182, 173)), 2: (R_(20, 1001), R_(19, 4004), R_(21, 16), R_(35, 33)),
         3: (R_(227, 10010), R_(188, 35035), R_(300, 227), R_(140, 131)), 4: (R_(93, 3640), R_(617, 86632), R_(128, 93), R_(1904, 1769))}
CONST = {}
for d, T in TIERS.items():
    a, w, C = DRESS[d], T["w"], T["C"]
    v = (1 - pS) ** 9 * sum(c * pS ** i for i, c in enumerate(a))
    u = (1 - pS) ** 10 * sum(c * pS ** j for j, c in enumerate(w))
    N0 = sp.integrate(pS * u, (pS, 0, 1))
    g1 = sp.integrate(pS ** 3 * u, (pS, 0, 1))
    I4 = sp.integrate(pS * v * (1 - pS ** 2), (pS, 0, 1))
    I0 = sp.integrate(pS * v, (pS, 0, 1))
    lam = C * I4 - N0
    CONST[d] = dict(N0=N0, g1=g1, I4=I4, I0=I0, lam=lam, A=C / N0, C3=1 / I4)
    okc &= C / N0 == T["A"] and 1 / I4 == C3X[d] and lam - g1 >= g1 / 9 and lam > 0 and all(c > 0 for c in w)
    okc &= (N0, lam, C / N0 * I0, I0 / I4) == EXACT[d]
    # boundary: W(1) = W'(1) = 0 always (order >= 2 zero); W''(1) >= 0 at z = 1 in (+-)
    a1, w1 = sum(a), sum(w)
    okb &= C * a1 / 2 ** 7 - sp.Rational(w1, 2 ** 8) > 0
    for zz in (1, sp.Rational(1, 2)):
        Wpm = sp.cancel((C / zz * v / (1 - zz * pS ** 2) ** 7 - zz * u / (1 - zz * pS ** 2) ** 8))
        Wpp = sp.cancel((C / zz * v - zz * u / (1 - zz * pS ** 2)))
        for W in (Wpm, Wpp):
            okb &= sp.limit(W, pS, 1) == 0 and sp.limit(sp.diff(W, pS), pS, 1) == 0 and sp.limit(sp.diff(W, pS, 2), pS, 1) >= 0
    det.append("d=%d: N0=%s lam=%s lam/N0=%s A=%s (%.3f) A*I0=%.3f C3*I0=%.3f" % (d, N0, lam, lam / N0, C / N0, float(C / N0), float(C / N0 * I0), float(I0 / I4)))
check("S5 boundary conditions of the hat cone for all four tiers: W(1) = W'(1) = 0, W''(1) >= 0 (z = 1 and z = 1/2, both channels)", okb)
check("S6 constants: A = C/N0 = 91, 273/4, 13000/227, 1600/31;  C3 = 1/int psi(1-p^2) = 12012/173, 1820/33, 18200/393, 71400/1769;  "
      "lam = C int psi(1-p^2) - N0 = 41/6864, 19/4004, 188/35035, 617/86632 with lam - gamma1 >= gamma1/9;  u0 > 0;  "
      "additive constants A int psi = 91/66, 21/16, 300/227, 128/93 and C3 int psi = 182/173, 35/33, 140/131, 1904/1769", okc, "; ".join(det))
check("S7 all tiers beat the constants proved so far: 91 < 9438/85 and 12012/173 < 6006/61;  tier 2 already beats the uncertified 13728/161 and 77",
      TIERS[1]["A"] < sp.Rational(9438, 85) and C3X[1] < sp.Rational(6006, 61) and TIERS[2]["A"] < sp.Rational(13728, 161) and C3X[2] < 77
      and all(TIERS[d + 1]["A"] < TIERS[d]["A"] and C3X[d + 1] < C3X[d] for d in (1, 2, 3)))

# ---- the full functional on a grid (formulas of Phase 8, section 3)
ZS = np.concatenate([np.geomspace(1e-5, 1e-2, 14), np.linspace(0.02, 1, 50), [0.999, 0.99999]])
polyval = lambda co, x: sum(float(c) * x ** i for i, c in enumerate(co))


def scan(a, w, C, lam, JM=160):
    vf, uf = (1 - pg) ** 9 * polyval(a, pg), (1 - pg) ** 10 * polyval(w, pg)
    psi, psi0 = pg * vf, pg * uf
    g1 = float(np.sum(wg * psi0 * pg ** 2))
    delta = lam - g1
    C3 = 1 / float(np.sum(wg * psi * (1 - pg ** 2)))
    best_pm = best_pp = best3_pm = best3_pp = (1e9, None, None)
    for z in ZS:
        y = z * pg * pg
        Xx = 1 - 2 * y
        cpm = z * np.sum(wg * psi0 * y * y / (1 + y))
        cpp = z * np.sum(wg * psi0 * y * y / (1 - y))
        for J in range(4, JM + 1):
            Pk = eval_jacobi(J - 4, 0, 8, Xx)
            pole = float(np.sum(wg * psi * (1 - y) / z * Pk))
            val = C * pole - float(np.sum(wg * psi0 * z * Pk)) + z * z * (delta * (J * (J + 1) - 21) - g1) + cpm
            v3 = C3 * pole + z * z * (J * (J + 1) - 21)
            best_pm = min(best_pm, (val, J, float(z)))
            best3_pm = min(best3_pm, (v3, J, float(z)))
        for J in range(0, JM + 1):
            PJ = eval_legendre(J, Xx)
            pole = float(np.sum(wg * psi / z * PJ))
            val = C * pole - float(np.sum(wg * psi0 * z / (1 - y) * PJ)) + z * z * (g1 + delta * J * (J + 1)) + cpp
            v3 = C3 * pole + z * z * J * (J + 1)
            best_pp = min(best_pp, (val, J, float(z)))
            best3_pp = min(best3_pp, (v3, J, float(z)))
    return best_pm, best_pp, best3_pm, best3_pp


oks, ok3, det = True, True, []
for d, T in TIERS.items():
    bpm, bpp, b3pm, b3pp = scan(DRESS[d], T["w"], float(T["C"]), float(CONST[d]["lam"]))
    oks &= bpm[0] > -1e-12 and bpp[0] > -1e-12
    ok3 &= b3pm[0] > -1e-10 and b3pp[0] > -1e-10 and b3pm[1] == 4 and b3pm[2] > 0.9999
    det.append("d=%d: min(+-) %.2e at J=%d z=%.3f, min(++) %.2e at J=%d z=%.3f" % ((d,) + bpm + bpp))
check("S8 grid cross-check of the theorem: Lam(+-) >= 0 (J = 4..160) and Lam(++) >= 0 (J = 0..160) at 66 masses, lam = lam_max, all four tiers", oks, "; ".join(det))
check("S9 grid cross-check, R^3 functional alone: C3 int psi (pole kernel) + z^2 (J(J+1) - 21) >= 0 and + z^2 J(J+1) >= 0; the minimum 0 is at J = 4, m = M", ok3)

# ---- how far this goes
ok, det = True, []
Pg_, Zg_ = np.meshgrid(np.linspace(1e-6, 1 - 1e-6, 800), np.concatenate([np.linspace(0.5, 0.99, 50), np.linspace(0.99, 1, 40)]))
for d in (5, 6):
    v, a = v_family(d)
    P = clear6(nu_num(sp.expand(v).subs(pS, Pp), 7))
    good = one_sign(P)[0]
    val = sp.lambdify((Pp, Pz), P.as_expr(), "numpy")(Pg_, Zg_)
    ok &= (not good) and val.min() < 0
    det.append("d=%d: min %.2e" % (d, val.min()))
E2max = max(sp.Rational(i, 100) ** 2 / 10 - 3 * sp.Rational(i, 100) ** 4 / 140 for i in range(101))
ok &= E2max == sp.Rational(11, 140) and sp.integrate(pS * hat_s(pS) * (1 - pS ** 2), (pS, 0, 1)) == sp.Rational(11, 140)
ok &= sp.integrate(pS * hat_s(pS), (pS, 0, 1)) == sp.Rational(1, 10) and sp.integrate(pS ** 3 * hat_s(pS), (pS, 0, 1)) == sp.Rational(3, 140)
check("S10 limits of the method: the family leaves the cone at d = 5 (nu[v_5/(1-zp^2)^7] < 0 somewhere);  any hat mixture has "
      "int psi(1-p^2) <= 11/140 * v(0), so C3 >= 140/11 = 12.73 within the hat cone", ok, "; ".join(det))

# plain-certificate optimum by linear programming (floating point; information on how close the tiers are)
det, okl = [], True
for d in (1, 2, 3, 4, 5, 6):
    rows, I4s = [], []
    cols = []
    for i in range(d + 1):
        vb = (1 - Pp) ** 9 * Pp ** i
        cols.append((clear6(nu_num(vb, 0)), clear6(nu_num(vb, 7))))
        I4s.append(float(sp.integrate((pS * (1 - pS) ** 9 * pS ** i * (1 - pS ** 2)), (pS, 0, 1))))
    blocks = []
    for which in (0, 1):
        Dp = max(c[which].degree(Pp) for c in cols)
        Dz = max(c[which].degree(Pz) for c in cols)
        mat = np.zeros(((Dp + 1) * (Dz + 1), d + 1))
        for i, c in enumerate(cols):
            for (ii, jj), co in c[which].terms():
                for r in range(Dp - ii + 1):
                    for s in range(Dz - jj + 1):
                        mat[r * (Dz + 1) + s, i] += float(co) * comb(Dp - ii, r) * comb(Dz - jj, s)
        blocks.append(mat)
    Aub = -np.vstack(blocks)
    res = linprog(-np.array(I4s), A_ub=Aub, b_ub=np.zeros(len(Aub)), A_eq=[[1] + [0] * d], b_eq=[1], bounds=[(None, None)] * (d + 1), method="highs")
    c3lp = -1 / res.fun
    det.append("%d: %.3f" % (d, c3lp))
    if d <= 4:
        okl &= abs(c3lp - float(C3X[d])) < 1e-5 and np.allclose(res.x, [float(c) for c in DRESS[d]], atol=1e-5)
    else:
        okl &= 37 < c3lp < float(C3X[4])
check("S11 [numerical] among degree-d dressings with this one-sign certificate, v_d maximises int psi(1-p^2) for d = 1..4 (LP optimum = v_d); "
      "degrees 5, 6 gain little", okl, "LP optimum C3 by degree  " + ", ".join(det))

# ---- IR side
mu = sp.Symbol("mu", positive=True)
ok = True
for d in (1, 4):
    v = (1 - pS) ** 9 * sum(c * pS ** i for i, c in enumerate(DRESS[d]))
    ir = sp.integrate(sp.expand((v - 1) / pS), (pS, mu, 1)) + sp.integrate(pS * v, (pS, 0, mu)) / mu ** 2      # = int psi/max(p,mu)^2 - ln(1/mu)
    ir = sp.expand(ir)
    ok &= ir.subs(mu, 1) == CONST[d]["I0"] and all(sp.diff(ir, mu).subs(mu, sp.Rational(i, 50)) >= 0 for i in range(1, 51))
check("S12 under B <= 1/max(p,mu)^2: int psi B <= ln(1/mu) + poly(mu), poly increasing (v decreasing), poly(1) = int psi = E t^2/10  (d = 1 and 4)", ok)

if "--dump" in sys.argv:
    path = sys.argv[sys.argv.index("--dump") + 1]
    out = {"convention": "P(p,z) = sum_{r,s} c[r][s] * p^(Dp-r) * (1-p)^r * z^(Dz-s) * (1-z)^s / den, all c[r][s] non-negative integers; "
                         "pole_pm = (1-zp^2)^10 nu[v/(1-zp^2)^7]/(1-p)^6, ker_pm = (1-zp^2)^11 [C nu[v/(1-zp^2)^7] - z^2 nu[u0/(1-zp^2)^8]]/(1-p)^6, "
                         "ker_pp = (1-zp^2)^4 [C nu[v] - z^2 nu[u0/(1-zp^2)]]/(1-p)^6, nu[W] = W'' - p W'''",
           "tiers": {}}
    for d, T in TIERS.items():
        entry = {"v_dressing": [str(c) for c in DRESS[d]], "u0_dressing": [str(c) for c in T["w"]], "C": str(T["C"]),
                 "N0": str(CONST[d]["N0"]), "gamma1": str(CONST[d]["g1"]), "I4": str(CONST[d]["I4"]), "I0": str(CONST[d]["I0"]),
                 "lambda_max": str(CONST[d]["lam"]), "A": str(CONST[d]["A"]), "C3": str(CONST[d]["C3"]), "certificates": {}}
        for name in ("pole_pm", "ker_pm", "ker_pp"):
            P, (Dp, Dz, c) = CERTS[d][name]
            den = 1
            for row in c:
                for x in row:
                    den = den * x.denominator // gcd(den, x.denominator)
            entry["certificates"][name] = {"Dp": Dp, "Dz": Dz, "den": den, "c": [[int(x * den) for x in row] for row in c], "polynomial": str(P.as_expr())}
        out["tiers"][str(d)] = entry
    with open(path, "w") as fh:
        json.dump(out, fh, indent=1)
    print("certificates written to", path)

# ==============================================================================================
bad = [n for n, okk in RESULTS if not okk]
print("\n%d checks, %d passed, %d failed" % (len(RESULTS), len(RESULTS) - len(bad), len(bad)))
for n in bad:
    print("   FAILED:", n)
sys.exit(1 if bad else 0)
