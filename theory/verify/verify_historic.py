"""Checks for theory/historic_unconditional.md (Phase 5).

Run from theory/verify/:   ../../python/.venv/bin/python verify_historic.py
Exits 0 only if every check passes.

Blocks
  H1  D=7 Gegenbauer polynomials as Chebyshev second derivatives; the shell (atom) identity
  H2  three-term recurrence, multiplication by X, |P_J| <= 1
  H3  branching D >= 7 -> D = 7 (closed coefficients, induction identity, the D=10 chain)
  H4  the two smearing weights (20/3 and 14/3): algebra and kernel positivity
  H5  infinite tower: telescoping, Virasoro-Shapiro level sums, the improved-B0 identity
  H6  bounded impact parameter: no graviton pole, no t-channel poles; the degree-16 spectrum
"""
import json
import os
import random
import sys
from fractions import Fraction as Fr
from math import comb, factorial

import sympy as sp
from mpmath import mp, mpf, hyp2f1, hyp0f1, zeta, digamma, nsum, inf, quad, sin, cos, pi

mp.dps = 30
CHECKS = []


def check(name, ok, detail=""):
    CHECKS.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""))


# ----------------------------------------------------------------------------- polynomials
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pscale(c, a):
    return [c * x for x in a]


def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def pder(a):
    return [i * a[i] for i in range(1, len(a))] or [Fr(0)]


def pint(a):
    return [Fr(0)] + [a[i] / (i + 1) for i in range(len(a))]


def pval(a, x):
    tot = Fr(0)
    for c in reversed(a):
        tot = tot * x + c
    return tot


def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def peq(a, b):
    return ptrim(a) == ptrim(b)


X = [Fr(0), Fr(1)]


def gegenbauer(D, jmax):
    """Normalised P_J^{(D)} with exactly the recurrence of lean/GravBootstrap/Gegenbauer.lean."""
    D = Fr(D)
    P = [[Fr(1)], [Fr(0), Fr(1)]]
    for J in range(jmax - 1):
        num = padd(pscale(2 * (J + 1) + D - 3, pmul(X, P[J + 1])), pscale(-(J + 1), P[J]))
        P.append(pscale(1 / (J + 1 + D - 3), num))
    return P


def chebyshev(nmax):
    T = [[Fr(1)], [Fr(0), Fr(1)]]
    U = [[Fr(1)], [Fr(0), Fr(2)]]
    for n in range(1, nmax):
        T.append(padd(pscale(2, pmul(X, T[n])), pscale(-1, T[n - 1])))
        U.append(padd(pscale(2, pmul(X, U[n])), pscale(-1, U[n - 1])))
    return T, U


JMAX = 60
P7 = gegenbauer(7, JMAX + 2)
T, U = chebyshev(JMAX + 6)

# ============================================================================== H1
print("\n== H1  D=7 shell identity ==")
ok = all(peq(P7[J], pscale(Fr(3, (J + 2) ** 2 * ((J + 2) ** 2 - 1)), pder(pder(T[J + 2])))) for J in range(JMAX + 1))
check("H1.1 P_J^(7) = 3 T''_{J+2} / (n^2 (n^2-1)), n=J+2, J<=60 (Lean recurrence)", ok)

ok = all(peq(padd(pscale(Fr(1, n + 1), pder(T[n + 1])), pscale(-Fr(1, n - 1), pder(T[n - 1]))), pscale(2, T[n]))
         for n in range(2, JMAX + 4))
check("H1.2 T'_{n+1}/(n+1) - T'_{n-1}/(n-1) = 2 T_n, 2<=n<=63", ok)

ok = True
for n in range(2, JMAX + 4):
    d2 = lambda k: pder(pder(T[k]))
    lhs = pscale(Fr(n - 1, n + 1), d2(n + 1))
    rhs = padd(pscale(2, pmul(X, d2(n))), pscale(-Fr(n + 1, n - 1), d2(n - 1)))
    ok &= peq(lhs, rhs)
check("H1.3 (n-1)/(n+1) T''_{n+1} = 2x T''_n - (n+1)/(n-1) T''_{n-1}", ok)


def A_poly(n):  # antiderivative of T_n, n >= 2
    return padd(pscale(Fr(1, 2 * (n + 1)), T[n + 1]), pscale(-Fr(1, 2 * (n - 1)), T[n - 1]))


ok = all(peq(pder(A_poly(n)), T[n]) for n in range(2, JMAX + 4))
check("H1.4 d/dx [T_{n+1}/(2(n+1)) - T_{n-1}/(2(n-1))] = T_n", ok)

rng = random.Random(5)
ok = True
for n in range(2, 42):
    for _ in range(3):
        a = Fr(rng.randint(-99, 99), 100)
        q = pmul([Fr(1), Fr(-1)], [-a, Fr(1)])  # (1-x)(x-a)
        I = pint(pmul(q, pder(pder(T[n]))))
        direct = pval(I, Fr(1)) - pval(I, a)
        An = A_poly(n)
        closed = (1 - a) * (1 + pval(T[n], a)) - 2 * (pval(An, Fr(1)) - pval(An, a))
        ok &= direct == closed
check("H1.5 int_a^1 (1-x)(x-a) T''_n dx = (1-a)(1+T_n(a)) - 2[A_n(1)-A_n(a)], exact", ok)

# polynomial identity in c: (n^2-1) int_{2c^2-1}^1 (1-x)(x-2c^2+1) T''_n = 4 (1-c^2) (c U_{n-1} - n T_n)^2
ok = True
for n in range(2, 42):
    I = pint(pmul([Fr(1), Fr(-1)], pder(pder(T[n]))))       # int (1-x) T''
    I2 = pint(pmul(pmul([Fr(1), Fr(-1)], X), pder(pder(T[n]))))  # int (1-x) x T''
    for i in range(2 * n + 4):                               # degree in c is 2n+2: enough points
        c = Fr(i - n - 1, 2 * n + 5)
        a = 2 * c * c - 1
        lhs = (pval(I2, Fr(1)) - pval(I2, a)) - a * (pval(I, Fr(1)) - pval(I, a))
        rhs = 4 * (1 - c * c) * (c * pval(U[n - 1], c) - n * pval(T[n], c)) ** 2 / (n * n - 1)
        ok &= lhs == rhs
check("H1.6 shell identity: int_{cos2th}^1 (1-x)(x-cos2th) T''_n = 4 (sin nth cos th - n cos nth sin th)^2/(n^2-1)  [exact, n<=41]", ok)

ok = True
for J in range(0, 31):
    n = J + 2
    I = pint(pmul([Fr(1), Fr(-1)], P7[J]))
    I2 = pint(pmul(pmul([Fr(1), Fr(-1)], X), P7[J]))
    for i in range(2 * J + 8):
        c = Fr(i - J - 3, 2 * J + 9)
        a = 2 * c * c - 1
        shell = (pval(I2, Fr(1)) - pval(I2, a)) - a * (pval(I, Fr(1)) - pval(I, a))
        ok &= Fr(3, 4) * shell == (1 - c * c) ** 3 * pval(P7[J], c) ** 2
check("H1.7 (3/4) int_{-1}^1 (1-u^2) P_J(c^2+(1-c^2)u) du = P_J(c)^2  [exact, J<=30]", ok)

worst = mpf(0)
for _ in range(200):
    n = rng.randint(2, 60)
    th = mpf(rng.random()) * pi
    S, C, s, c = sin(n * th), cos(n * th), sin(th), cos(th)
    lhs = 2 * (n * n - 1) * s * s * C * C - (n - 1) * sin((n + 1) * th) ** 2 + (n + 1) * sin((n - 1) * th) ** 2
    worst = max(worst, abs(lhs - 2 * (S * c - n * C * s) ** 2))
check("H1.8 trig identity 2(n^2-1)s^2C^2 - (n-1)sin^2((n+1)th) + (n+1)sin^2((n-1)th) = 2(Sc-nCs)^2", worst < mpf(10) ** -24,
      "max err %s" % mp.nstr(worst, 3))

worst = mpf(0)
for _ in range(100):
    J = rng.randint(0, 40)
    n = J + 2
    th = mpf(rng.random()) * pi
    val = sum(mpf(cf.numerator) / cf.denominator * cos(th) ** i for i, cf in enumerate(P7[J]))
    closed = 3 * (sin(n * th) * cos(th) - n * cos(n * th) * sin(th)) / (n * (n * n - 1) * sin(th) ** 3)
    worst = max(worst, abs(val - closed) * sin(th) ** 3)
check("H1.9 P_J^(7)(cos th) sin^3 th = 3 (sin nth cos th - n cos nth sin th)/(n(n^2-1))", worst < mpf(10) ** -15,
      "max err %s" % mp.nstr(worst, 3))

# ============================================================================== H2
print("\n== H2  recurrence, |P| <= 1 ==")
ok = True
for D in (7, 8, 10, 11):
    P = gegenbauer(D, 32)
    for J in range(1, 31):
        rhs = pscale(Fr(1, 2 * J + D - 3), padd(pscale(J + D - 3, P[J + 1]), pscale(J, P[J - 1])))
        ok &= peq(pmul(X, P[J]), rhs)
check("H2.1 x P_J = [(J+D-3) P_{J+1} + J P_{J-1}]/(2J+D-3)  (D=7: (J+4), J, 2J+4)", ok)

ok = True
for J in range(0, 41):
    n3 = Fr(6, (J + 1) * (J + 2) * (J + 3))
    tot = [Fr(0)]
    for k in range(J // 2 + 1):
        tot = padd(tot, pscale(J - 2 * k + 1, U[J - 2 * k]))
    ok &= peq(P7[J], pscale(n3, tot))
    ok &= sum((J - 2 * k + 1) ** 2 for k in range(J // 2 + 1)) * n3 == 1
check("H2.2 P_J^(7) = 6/((J+1)(J+2)(J+3)) sum_k (J-2k+1) U_{J-2k}, weights (J-2k+1)^2 sum to 1", ok)

worst = Fr(0)
for J in range(0, 41):
    for i in range(201):
        worst = max(worst, abs(pval(P7[J], Fr(i - 100, 100))))
check("H2.3 |P_J^(7)(x)| <= 1 on [-1,1] (exact on a grid of 201 points, J<=40)", worst <= 1)


def shell_integral(Pj, a, A, B):
    """int_a^1 (1-x)(x-a)(A+Bx) P(x) dx, exact."""
    q = pmul(pmul([Fr(1), Fr(-1)], [-a, Fr(1)]), [A, B])
    I = pint(pmul(q, Pj))
    return pval(I, Fr(1)) - pval(I, a)


ok = True
mn = None
for J in range(0, 41):
    for i in range(0, 40):
        a = Fr(2 * i - 39, 40)
        for (A, B) in ((Fr(1), Fr(0)), (Fr(3), Fr(1)), (Fr(0), Fr(1)), (Fr(1, 7), Fr(5, 3))):
            v = shell_integral(P7[J], a, A, B)
            ok &= v >= 0
            mn = v if mn is None else min(mn, v)
check("H2.4 int_a^1 (1-x)(x-a)(A+Bx) P_J^(7) dx >= 0 for A,B >= 0, all J<=40 (odd J included)", ok)

# ============================================================================== H3
print("\n== H3  branching to D = 7 ==")


def poch(x, k):
    out = Fr(1)
    for i in range(k):
        out *= x + i
    return out


def kappa(lam, n, k, mu=Fr(2)):
    """P^lam_n = sum_k kappa(lam,n,k) P^mu_{n-2k}; normalised polynomials."""
    if k < 0 or 2 * k > n:
        return Fr(0)
    m = n - 2 * k
    c = (mu + m) / mu * poch(lam, n - k) * poch(lam - mu, k) / (poch(mu + 1, n - k) * factorial(k))
    return c * poch(2 * mu, m) / factorial(m) * factorial(n) / poch(2 * lam, n)


ok = True
okpos = True
oksum = True
for D in (7, 8, 9, 10, 11, 12, 26):
    lam = Fr(D - 3, 2)
    P = gegenbauer(D, 32)
    for n in range(0, 31):
        tot = [Fr(0)]
        ks = [kappa(lam, n, k) for k in range(n // 2 + 1)]
        for k, kv in enumerate(ks):
            tot = padd(tot, pscale(kv, P7[n - 2 * k]))
        ok &= peq(tot, P[n])
        okpos &= all(kv >= 0 for kv in ks)
        oksum &= sum(ks) == 1
check("H3.1 P_J^(D) = sum_k kappa_{J,k} P^(7)_{J-2k} with the closed kappa, D=7..12,26, J<=30", ok)
check("H3.2 kappa >= 0 and sum_k kappa = 1", okpos and oksum)

ok = True
for _ in range(40):
    lam = Fr(rng.randint(201, 900), 100)
    mu = Fr(2)
    for n in range(1, 26):
        for k in range(0, (n + 1) // 2 + 1):
            m = n - 2 * k
            lhs = (n + 2 * lam) * kappa(lam, n + 1, k)
            t1 = kappa(lam, n, k) * (m + 2 * mu) / (2 * m + 2 * mu) if m >= 0 else Fr(0)
            t2 = kappa(lam, n, k - 1) * (m + 2) / (2 * (m + 2) + 2 * mu)
            rhs = (2 * n + 2 * lam) * (t1 + t2) - n * kappa(lam, n - 1, k - 1)
            ok &= lhs == rhs
check("H3.3 induction identity (R) for kappa, 40 random rational lam in (2,9), n<=25, all k", ok)

ok = True
for D in (7, 9, 11):
    P = gegenbauer(D, 32)
    Q = gegenbauer(D + 2, 32)
    lam = Fr(D - 3, 2)
    for n in range(0, 31):
        tot = [Fr(0)]
        for k in range(n // 2 + 1):
            m = n - 2 * k
            w = (m + lam) / lam * poch(2 * lam, m) / factorial(m) * factorial(n) / poch(2 * lam + 2, n)
            tot = padd(tot, pscale(w, P[m]))
        ok &= peq(tot, Q[n])
check("H3.4 one step D -> D+2: C^{lam+1}_n = sum_k ((n-2k+lam)/lam) C^lam_{n-2k}", ok)

# D = 10 chain: Legendre -> Chebyshev T -> three derivatives -> C^(3) -> C^(2)
LEG = gegenbauer(4, 40)
P9 = gegenbauer(9, 40)
P10 = gegenbauer(10, 40)
g = lambda k: poch(Fr(1, 2), k) / factorial(k)
ok = True
for N in range(0, 36):
    tot = [Fr(0)]
    for k in range(N + 1):
        tot = padd(tot, pscale(g(k) * g(N - k), T[abs(N - 2 * k)]))
    ok &= peq(tot, LEG[N])
check("H3.5 Legendre P_N = sum_k g_k g_{N-k} T_{|N-2k|}, g_k = (1/2)_k/k! > 0", ok)
ok = True
for m in range(3, 36):
    c3 = poch(Fr(6), m - 3) / factorial(m - 3)        # C^(3)_{m-3}(1)
    ok &= peq(pder(pder(pder(T[m]))), pscale(8 * m * c3, P9[m - 3]))
for J in range(0, 33):
    d3 = pder(pder(pder(LEG[J + 3])))
    ok &= peq(d3, pscale(pval(d3, Fr(1)), P10[J]))
check("H3.6 T'''_m = 8 m C^(3)_{m-3} and P_J^(10) proportional to P'''_{J+3} (Legendre)", ok)

# ============================================================================== H4
print("\n== H4  weights and kernels ==")
z, x, y, p, m2 = sp.symbols("z x y p m2", positive=True)
lhs = (2 * m2 - p ** 2) * (1 - (1 - p ** 2) / (m2 * (m2 - p ** 2)))
rhs = ((1 - z) * (2 - y) * (1 + z - y) / (z * (1 - y))).subs({y: p ** 2 / m2, z: 1 / m2})
check("H4.1 (2m^2-p^2)[1-(1-p^2)/(m^2(m^2-p^2))] = (1-z)(2-y)(1+z-y)/(z(1-y))", sp.simplify(lhs - rhs) == 0)

Bz = (1 - x) ** 2 * (1 + z / (1 - z * x))
d2 = sp.simplify(sp.diff(Bz, x, 2) - (2 + 2 * z * (1 - z) ** 2 / (1 - z * x) ** 3))
check("H4.2 B_z = (1-x)^2 (1 + z/(1-zx)):  B_z'' = 2 + 2z(1-z)^2/(1-zx)^3,  B_z(1) = B_z'(1) = 0",
      d2 == 0 and Bz.subs(x, 1) == 0 and sp.simplify(sp.diff(Bz, x).subs(x, 1)) == 0)

cg = sp.integrate(p * (1 - p ** 2) ** 2, (p, 0, 1))
c0 = sp.integrate(p ** 3 * (1 - p ** 2) ** 3, (p, 0, 1))
check("H4.3 weight A: C_G = 1/6, c_0 = 1/40, bound 20/3", cg == sp.Rational(1, 6) and c0 == sp.Rational(1, 40) and cg / c0 == sp.Rational(20, 3))
cg = sp.Rational(14, 9) * sp.integrate(p * (1 - p ** 2), (p, 0, 1))
c0 = sp.integrate(p ** 3 * (1 - p ** 2), (p, 0, 1))
check("H4.4 weight B: C_G = 7/18, c_0 = 1/12, bound 14/3", cg == sp.Rational(7, 18) and c0 == sp.Rational(1, 12) and cg / c0 == sp.Rational(14, 3))

F = (2 - y) / (1 - y) - 2 * y ** 2 / (1 - y ** 2)
c = z / 2
L = 2 + y / (1 + c)
okB = sp.simplify(F - (2 + y / (1 + y))) == 0
ang = sp.Rational(14, 9) * (2 - y) - z ** 2 * L
Xs = sp.symbols("Xs")
angX = sp.expand(ang.subs(y, (1 - Xs) / 2))
A_ = sp.simplify(angX.coeff(Xs, 0))
B_ = sp.simplify(angX.coeff(Xs, 1))
okB &= sp.simplify(A_ + B_ - ang.subs(y, 0)) == 0
okB &= sp.simplify(A_ - B_ - ang.subs(y, 1)) == 0
okB &= sp.simplify(B_ - (sp.Rational(7, 9) + z ** 2 / (2 + z))) == 0
# A + B X with X in [-1,1]: nonnegative coefficients needed separately
A_closed = (1 - z) * (6 * z ** 2 + 21 * z + 14) / (3 * (2 + z))
okB &= sp.simplify(A_ - A_closed) == 0
resid = sp.simplify((L - F) - ((y - c) ** 2 / ((1 + y) * (1 + c) ** 2) + c * (y - c) / (1 + c) ** 2))
okB &= resid == 0
mean = sp.integrate(x * (1 - x) * x, (x, 0, 1)) / sp.integrate(x * (1 - x), (x, 0, 1))
okB &= mean == sp.Rational(1, 2)
check("H4.5 weight B algebra: F = 2+y/(1+y); angular factor A+BX with A=(1-z)(6z^2+21z+14)/(3(2+z)), B=7/9+z^2/(2+z); "
      "L-F = (y-c)^2/((1+y)(1+c)^2) + c(y-c)/(1+c)^2; E[x]=1/2", okB)


def Pnum(D, J, xx):
    return hyp2f1(-J, J + D - 3, mpf(D - 2) / 2, (1 - xx) / 2)


def kernel(D, J, zz, weight):
    """z * [Psi_{-2}[psi] - Psi_0[psi_0]] integrand integrated over p in (0,1)."""
    def integrand(pp):
        xx = pp * pp
        yy = zz * xx
        Pv = Pnum(D, J, 1 - 2 * yy)
        if weight == "A":      # psi = p^3 (1-x)^2, psi_0 = (1-x) psi
            ang = (1 - zz) * (2 - yy) * (1 + zz - yy) / (1 - yy) * Pv if zz < 1 else mpf(0)
            return pp ** 3 * (1 - xx) ** 2 * (ang + 2 * (1 - xx) * xx ** 2 * zz ** 3 / (1 - xx ** 2 * zz ** 2) * zz)
        w = pp ** 3 * (1 - xx)  # psi = (14/9) w, psi_0 = w
        return w * (mpf(14) / 9 * (2 - yy) * Pv - zz ** 2 * ((2 - yy) / (1 - yy) * Pv - 2 * yy ** 2 / (1 - yy ** 2)))
    return quad(integrand, [0, mpf(1) / 2, 1])


mp.dps = 18
zgrid = [mpf(i) / 12 for i in range(1, 13)]
for weight in ("A", "B"):
    mn = None
    for D in (7, 8, 10):
        for J in list(range(0, 21, 2)) + [30, 40]:
            for zz in zgrid:
                v = kernel(D, J, zz, weight)
                mn = v if mn is None else min(mn, v)
    check("H4.6%s weight %s: kernel >= 0 on D=7,8,10, even J<=20,30,40, 12 values of z (quadrature)" % (weight, weight),
          mn > -mpf(10) ** -12, "min %s" % mp.nstr(mn, 4))

# weight A: the mixture representation  int_0^1 B_z(x) g(x) dx = int_0^1 B_z''(a) G(a) da,  G(a) = int_0^a (a-x) g
worst = mpf(0)
for (J, zz) in ((0, mpf(1) / 3), (4, mpf(2) / 3), (9, mpf(1) / 2), (16, mpf(9) / 10)):
    gfun = lambda xx: xx / 2 * (2 - zz * xx) * Pnum(7, J, 1 - 2 * zz * xx)
    Bfun = lambda xx: (1 - xx) ** 2 * (1 + zz / (1 - zz * xx))
    B2 = lambda aa: 2 + 2 * zz * (1 - zz) ** 2 / (1 - zz * aa) ** 3
    Gfun = lambda aa: quad(lambda xx: (aa - xx) * gfun(xx), [0, aa])
    lhs = quad(lambda xx: Bfun(xx) * gfun(xx), [0, 1])
    rhs = quad(lambda aa: B2(aa) * Gfun(aa), [0, 1])
    worst = max(worst, abs(lhs - rhs))
check("H4.7 weight A: int B_z g = int B_z'' G (two integrations by parts)", worst < mpf(10) ** -12, "max err %s" % mp.nstr(worst, 3))
mp.dps = 30

# the atom in the variable p:  int_0^sqrt(a) p^3 (a-p^2) P_J(1-2zp^2) dp = N_J / (16 z^3)
ok = True
for J in range(0, 25):
    for (zz, aa) in ((Fr(1, 3), Fr(1)), (Fr(4, 5), Fr(1, 2)), (Fr(1), Fr(1)), (Fr(2, 7), Fr(3, 4))):
        # exact in x = p^2: (1/2) int_0^a x (a-x) P(1-2zx) dx
        comp = [Fr(0)]
        powr = [Fr(1)]
        lin = [Fr(1), -2 * zz]
        for cf in P7[J]:
            comp = padd(comp, pscale(cf, powr))
            powr = pmul(powr, lin)
        I = pint(pmul(pmul(X, [aa, Fr(-1)]), comp))
        lhs = pval(I, aa) / 2
        rhs = shell_integral(P7[J], 1 - 2 * zz * aa, Fr(1), Fr(0)) / (16 * zz ** 3)
        ok &= lhs == rhs
check("H4.8 int_0^sqrt(a) p^3 (a-p^2) P_J(1-2zp^2) dp = (1/(16 z^3)) int_{1-2za}^1 (1-X)(X-1+2za) P_J dX", ok)

# ============================================================================== H5
print("\n== H5  infinite tower, Virasoro-Shapiro ==")


def a_n(n, t):
    return poch(t + 1, n - 1) / factorial(n)


ok = True
for t in (Fr(-1, 2), Fr(-1, 7), Fr(-9, 10), Fr(-3, 4)):
    tot = Fr(0)
    for N in range(1, 61):
        tot += (2 * N + t) * a_n(N, t) ** 2
        bN = poch(t + 1, N) / factorial(N)
        ok &= tot == -(1 - bN ** 2) / t
check("H5.1 telescoping: sum_{n<=N} (2n+t) a_n^2 = -(1 - b_N^2)/t, a_n=(t+1)_{n-1}/n!, b_N=(t+1)_N/N!  (exact, N<=60)", ok)

def power_tail_sum(term, expo, K=16, N0=60, step=12):
    """sum_{n>=1} term(n) for a series whose tail after N is N^expo (d_0 + d_1/N + ...), expo < 0:
    partial sums at K+1 values of N, solved for the limit and d_0..d_{K-1}."""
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


mp.dps = 60
TS = (mpf("-0.05"), mpf("-0.2"), mpf("-0.5"), mpf("-0.8"), mpf("-0.95"))
vs_a2 = lambda n, t: (mp.rf(t + 1, n - 1) / mp.factorial(n)) ** 2
digamma_side = lambda t: (2 * digamma(1) - digamma(1 + t) - digamma(1 - t)) / t ** 2
worst = mpf(0)
for t in TS:
    S = power_tail_sum(lambda n: (1 / mpf(n) + 1 / (n + t)) * vs_a2(n, t), 2 * t - 2)
    R = nsum(lambda n: 2 / (n * (n * n - t * t)), [1, inf])
    worst = max(worst, abs(S - digamma_side(t)), abs(R - digamma_side(t)))
check("H5.2 VS improved-B0 identity: sum_n (1/n+1/(n+t)) a_n^2 = sum_n 2/(n(n^2-t^2)) = [2psi(1)-psi(1+t)-psi(1-t)]/t^2, "
      "i.e. improved B0 = 2 zeta(3), at t = -0.05,-0.2,-0.5,-0.8,-0.95", worst < mpf(10) ** -28, "max err %s" % mp.nstr(worst, 3))


def kappa_level(n, q):
    """Level-n Virasoro-Shapiro term of the combined kernel at p^2 = q (psi_0 = (1-p^2) psi)."""
    r = (mp.rf(1 - q, n - 1) / mp.factorial(n)) ** 2
    return (n - 1) * (2 * n - q) * (n + 1 - q) / (n * (n - q)) * r + 2 * (1 - q) * q * q / (n ** 3 * (n * n - q * q))


mn = min(kappa_level(n, mpf(i) / 50) for n in range(1, 80) for i in range(1, 50))
check("H5.3 every VS level term of the combined kernel is >= 0 on 0<p<1", mn >= 0, "min %s" % mp.nstr(mn, 3))

worst = mpf(0)
for t in TS:
    q = -t
    hyper = power_tail_sum(lambda n: (n - 1) * (2 * n - q) * (n + 1 - q) / (n * (n - q)) * vs_a2(n, t), -2 * q)
    rational = (1 - q) * (digamma_side(t) - 2 * zeta(3))     # sum_n 2(1-q)q^2/(n^3(n^2-q^2)), by H5.2
    worst = max(worst, abs(hyper + rational - (1 / q - (1 - q) * 2 * zeta(3))))
check("H5.4 pointwise tower identity for VS: sum_n kappa_n(p) = 1/p^2 - (1-p^2) 2 zeta(3)  (tail ~ N^(-2p^2) extrapolated)",
      worst < mpf(10) ** -25, "max err %s" % mp.nstr(worst, 3))
mp.dps = 30

# Rogers-Dougall very-well-poised 5F4 at a=b=c=t; its d-derivative at d=0 is t^2 x (4.3)
mp.dps = 60
worst = mpf(0)
for (t, dd) in ((mpf("-0.3"), mpf("0.1")), (mpf("-0.7"), mpf("-0.2")), (mpf("-0.5"), mpf("0.05"))):
    term = lambda k: (t + 2 * k) / t * mp.rf(t, k) ** 3 * mp.rf(dd, k) / (mp.factorial(k) ** 3 * mp.rf(1 + t - dd, k))
    lhs = 1 + power_tail_sum(term, 2 * t + 2 * dd - 2)
    rhs = mp.gamma(1 + t - dd) * mp.gamma(1 - t - dd) / (mp.gamma(1 + t) * mp.gamma(1 - t) * mp.gamma(1 - dd) ** 2)
    worst = max(worst, abs(lhs - rhs))
check("H5.6 5F4(t, 1+t/2, t, t, d; t/2, 1, 1, 1+t-d; 1) = G(1+t-d)G(1-t-d)/(G(1+t)G(1-t)G(1-d)^2)", worst < mpf(10) ** -25,
      "max err %s" % mp.nstr(worst, 3))
mp.dps = 30

check("H5.5 VS is strictly inside both bounds: 2 zeta(3) < 14/3 < 20/3", 2 * zeta(3) < mpf(14) / 3)

# ============================================================================== H6
print("\n== H6  bounded impact parameter ==")
ok = True
for D in (5, 7, 10):
    half = Fr(D - 2, 2)
    for J in range(0, 41, 2):
        cas = J * (J + D - 3)
        for k in range(0, J + 1):
            v = Fr(1)
            for i in range(k):
                v *= Fr(cas - i * (i + D - 3)) / (half + i)
            v /= factorial(k)
            ok &= 0 <= v <= Fr(cas) ** k / (factorial(k) * poch(half, k))
check("H6.1 0 <= v_{J,k} <= (J^2)^k / (k! ((D-2)/2)_k)   =>   |P_J(1+2tau)| <= 0F1(;(D-2)/2; J^2 |tau|)", ok)

ok = True
for D in (7, 10):
    for J in range(2, 60, 2):
        cas = J * (J + D - 3)
        for wv in (mpf(1), mpf(5), mpf(40)):
            for tau in (mpf("0.3"), mpf(2), mpf(-1), mpf(-7)):
                m2v = cas / wv
                val = Pnum(D, J, 1 + 2 * tau / m2v)
                ok &= abs(val) <= hyp0f1(mpf(D - 2) / 2, wv * abs(tau)) * (1 + mpf(10) ** -20)
check("H6.2 at J^2/m^2 = W: |P_J(1+2t/m^2)| <= 0F1(;(D-2)/2; W|t|), uniformly in J", ok)

ok = True
for D in (7, 10):
    for J in range(2, 80, 2):
        v1 = mpf(2 * J * (J + D - 3)) / (D - 2)
        for i in range(1, 40):
            yy = mpf(i) / 40 / v1
            ok &= Pnum(D, J, 1 - 2 * yy) >= 1 - v1 * yy - mpf(10) ** -25
check("H6.3 P_J(1-2y) >= 1 - v_1 y,  v_1 = 2 J^2/(D-2)  (so P_J >= 1/2 when y J^2 <= (D-2)/4)", ok)

path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "results", "phase4_deg16_tip.json")
if os.path.exists(path):
    data = json.load(open(path))
    spec = data["by_dimension"]["10"]["16"]["free_mass"]["primal"]["spectrum"]
    st = [(a["J"], mpf(a["m2"]), mpf(a["nu_30dps"])) for a in spec]
    D = 10
    v1 = lambda J: mpf(2 * J * (J + D - 3)) / (D - 2)
    ratio = sum(nu * m / 2 * (3 - 2 * v1(J)) / m ** 4 for J, m, nu in st)
    check("H6.4 read-back of the degree-16 D=10 spectrum (rho = nu m^2/2): g3/g0 = 1.22079", abs(ratio - mpf("1.2207889")) < mpf(10) ** -6,
          mp.nstr(ratio, 10))
    W = max(mpf(J * (J + D - 3)) / m for J, m, nu in st)
    check("H6.5 that spectrum has bounded J^2/m^2 (max below 300)", W < 300, "max %s" % mp.nstr(W, 6))
    defects, geff = [], []
    for pp in [mpf(i) / 10 for i in range(1, 10)]:
        q = pp * pp
        lhs = sum(nu * (2 * m - q) / (2 * (m - q)) * (1 - Pnum(D, J, 1 - 2 * q / m)) for J, m, nu in st)
        rhs = sum(nu * q / (2 * (m + q)) for J, m, nu in st)
        defects.append(abs(lhs - rhs) / rhs)
        geff.append(q * sum(nu * m / 2 * (2 * m - q) * Pnum(D, J, 1 - 2 * q / m) for J, m, nu in st))
    check("H6.6 its finite-t improved-B0 crossing defect is below 1e-6 for p <= 0.9", max(defects) < mpf(10) ** -6,
          "max rel defect %s" % mp.nstr(max(defects), 3))
    check("H6.7 its graviton-pole sum p^2 <(2m^2-p^2)P_J> changes sign on (0,1) (no constant Newton coupling)",
          min(geff) < 0 < max(geff), "values " + ", ".join(mp.nstr(gv, 4) for gv in geff))
else:
    print("SKIP  H6.4-H6.7 (results/phase4_deg16_tip.json not found)")

# ----------------------------------------------------------------------------- summary
bad = [n for n, ok in CHECKS if not ok]
print("\n" + "=" * 70)
print("%d checks, %d failed" % (len(CHECKS), len(bad)))
if bad:
    for n in bad:
        print("  FAILED:", n)
    sys.exit(1)
print("ALL CHECKS PASSED")
