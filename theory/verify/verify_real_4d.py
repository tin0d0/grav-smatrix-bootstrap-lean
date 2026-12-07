#!/usr/bin/env python3
"""Numerical / exact verification of theory/real_world_4d_eft.md  (Phase 6: 4D, no supersymmetry).

Run:  ../../python/.venv/bin/python verify_real_4d.py      (from theory/verify/)

Blocks
  A  helicity structures, Wigner d-functions (exact rationals)
  B  three closed-string 4-graviton amplitudes f_p (p = 0 superstring, 1 heterotic, 2 bosonic):
     residues, partial-wave positivity, low-energy coefficients, dispersive sum rules to 25+ digits
  C  one-loop massive matter: two published tables cross-checked, positivity inequalities
  D  photons: Euler-Heisenberg from the polarised pair-production cross sections (sum rules),
     magnetic birefringence indices, Drummond-Hathrell light cone on Schwarzschild
  E  black holes: metric corrections from Riem^3 and (Riem^2)^2 by the reduced action,
     horizon, temperature, light ring; sign of the quartic term from forward positivity

Units: 8 pi G = 1 in block B (so f = 1/(stu) + ...), string levels at integer s.
Every check prints PASS/FAIL; exit code 0 iff all pass.
"""
import sys
from fractions import Fraction as Fr
from math import comb

import sympy as sp
from mpmath import mp, mpf, mpc, gamma, rgamma, rf, factorial, zeta, quad, log, sqrt, pi, nsum, inf, diff

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""))


def small(x, tol):
    return abs(x) < tol


mp.dps = 40

# ----------------------------------------------------------------------------------------------
print("== A. helicity structures and Wigner d-functions ==")

ETA = [-1, 1, 1, 1]
dot = lambda a, b: sum(ETA[i] * a[i] * b[i] for i in range(4))


def spinors(p):
    """lambda, lambda-tilde of a real null momentum, either sign of energy."""
    sgn = 1 if p[0] > 0 else -1
    q = [sgn * c for c in p]
    a = sqrt(q[0] + q[3])
    lam = (a, mpc(q[1], q[2]) / a)
    return lam, tuple(sgn * c.conjugate() if isinstance(c, mpc) else sgn * c for c in lam)


ang = lambda a, b: a[0][0] * b[0][1] - a[0][1] * b[0][0]
sqr = lambda a, b: a[1][0] * b[1][1] - a[1][1] * b[1][0]

E, thv, phv = mpf(1.3), mpf(0.7), mpf(0.4)
n3 = [mp.sin(thv) * mp.cos(phv), mp.sin(thv) * mp.sin(phv), mp.cos(thv)]
n1 = [mpf(3) / 5, 0, mpf(4) / 5]
P = [[E] + [E * c for c in n1], [E] + [-E * c for c in n1], [-E] + [-E * c for c in n3], [-E] + [E * c for c in n3]]
S = [spinors(p) for p in P]
s_ = -dot([P[0][i] + P[1][i] for i in range(4)], [P[0][i] + P[1][i] for i in range(4)])
t_ = -dot([P[1][i] + P[2][i] for i in range(4)], [P[1][i] + P[2][i] for i in range(4)])
u_ = -dot([P[0][i] + P[2][i] for i in range(4)], [P[0][i] + P[2][i] for i in range(4)])
check("A1 s+t+u=0 and |<23>^4[14]^4| = t^4",
      small(s_ + t_ + u_, mpf(10) ** -30) and small(abs(ang(S[1], S[2]) ** 4 * sqr(S[0], S[3]) ** 4) - t_ ** 4, mpf(10) ** -28))
check("A2 |([12][13]<14>)^4| = (stu)^2 and |[12]^2[34]^2/(<12>^2<34>^2)| = 1",
      small(abs((sqr(S[0], S[1]) * sqr(S[0], S[2]) * ang(S[0], S[3])) ** 4) - (s_ * t_ * u_) ** 2, mpf(10) ** -27)
      and small(abs((sqr(S[0], S[1]) * sqr(S[2], S[3]) / (ang(S[0], S[1]) * ang(S[2], S[3]))) ** 2) - 1, mpf(10) ** -30))

X = sp.Symbol("x")


def wigner_sum(J, m1, m2):
    """Wigner small-d d^J_{m1,m2}(theta) from the explicit sum, as a polynomial in x = cos(theta).
    Only used for m1 - m2 even, m1 + m2 even, where it is a polynomial."""
    c2, s2 = (1 + X) / 2, (1 - X) / 2          # cos^2(theta/2), sin^2(theta/2)
    tot = 0
    for k in range(0, 2 * J + 1):
        den = [J + m2 - k, k, J - k - m1, k - m2 + m1]
        if min(den) < 0:
            continue
        pref = sp.sqrt(sp.factorial(J + m1) * sp.factorial(J - m1) * sp.factorial(J + m2) * sp.factorial(J - m2))
        pref = pref / sp.prod([sp.factorial(d) for d in den])
        ec, es = 2 * J - 2 * k + m2 - m1, 2 * k - m2 + m1
        tot += (-1) ** (k - m2 + m1) * pref * c2 ** sp.Rational(ec, 2) * s2 ** sp.Rational(es, 2)
    return sp.expand(sp.simplify(tot))


d44 = lambda J: sp.expand(((1 + X) / 2) ** 4 * sp.jacobi(J - 4, 0, 8, X))
d4m4 = lambda J: sp.expand(((1 - X) / 2) ** 4 * sp.jacobi(J - 4, 8, 0, X))
ok = all(sp.expand(wigner_sum(J, 4, 4) - d44(J)) == 0 for J in range(4, 9))
check("A3 d^J_{4,4}(x) = ((1+x)/2)^4 P^{(0,8)}_{J-4}(x), J = 4..8 (explicit Wigner sum)", ok)
ok = all(sp.expand(wigner_sum(J, 4, -4) ** 2 - d4m4(J) ** 2) == 0 for J in range(4, 9))
check("A4 d^J_{4,-4}(x) = +-((1-x)/2)^4 P^{(8,0)}_{J-4}(x), J = 4..8", ok)
ok = all(sp.expand(wigner_sum(J, 0, 0) - sp.legendre(J, X)) == 0 for J in range(0, 7))
check("A5 d^J_{0,0} = P_J, J = 0..6", ok)
ok = all(sp.integrate(d44(J) * d44(K), (X, -1, 1)) == (sp.Rational(2, 2 * J + 1) if J == K else 0)
         for J in range(4, 9) for K in range(4, 9))
check("A6 orthogonality: int d^J_{44} d^K_{44} dx = 2 delta_JK/(2J+1)", ok)
ok = all(d44(J).subs(X, 1) == 1 and sp.diff(d44(J), X).subs(X, 1) == sp.Rational(J * (J + 1) - 16, 2)
         and sp.diff(sp.jacobi(J - 4, 0, 8, X), X).subs(X, 1) == sp.Rational(J * (J + 1) - 20, 2) for J in range(4, 12))
check("A7 d^J_{44}(1) = 1, d'(1) = (J(J+1)-16)/2, [P^{(0,8)}_{J-4}]'(1) = (J(J+1)-20)/2", ok)
z1 = mpf(3) / 7
ok = all(small(((1 + z1) / 2) ** 4 * mp.hyp2f1(4 - J, J + 5, 1, (1 - z1) / 2) - mpf(sp.Rational(d44(J).subs(X, sp.Rational(3, 7))).p) /
               mpf(sp.Rational(d44(J).subs(X, sp.Rational(3, 7))).q), mpf(10) ** -30) for J in range(4, 10))
check("A8 hypergeometric form d^J_{44} = ((1+x)/2)^4 2F1(4-J, J+5; 1; (1-x)/2)", ok)

# ----------------------------------------------------------------------------------------------
print("== B. string amplitudes f_p = Gamma-ratio * X^p/(stu), X = 1 - su/(t+1) ==")
mp.dps = 60


def gam_ratio(s, t, u):
    return gamma(1 - s) * gamma(1 - t) * gamma(1 - u) * rgamma(1 + s) * rgamma(1 + t) * rgamma(1 + u)


def f_str(p, s, u):
    t = -s - u
    return gam_ratio(s, t, u) * (1 - s * u / (t + 1)) ** p / (s * t * u)


def R_pm(p, n, u):
    """-Res_{s=n} f_p(s,u): the (+-) channel.  Polynomial in u."""
    if n == 1:
        return mpf(2) ** p
    return (rf(u + 1, n - 2) / factorial(n)) ** 2 * (u + n - 1) ** (2 - p) * ((n - 1) + (n + 1) * u) ** p


def R_pp(p, n, u):
    """-Res_{t=n} f_p at fixed u: the (++) channel."""
    return (rf(u + 1, n - 1) / factorial(n)) ** 2 * (1 + (n + u) * u / (n + 1)) ** p


eps = mpf(10) ** -30
worst = mpf(0)
for p in (0, 1, 2):
    for n in (1, 2, 3, 5):
        for u in (mpf(-1) / 3, mpf("0.27"), mpf("-1.6")):
            worst = max(worst, abs(-eps * f_str(p, n + eps, u) - R_pm(p, n, u)) / (1 + abs(R_pm(p, n, u))))
            # t = n + eps at fixed u  <=>  s = -n - eps - u
            worst = max(worst, abs(-eps * f_str(p, -n - eps - u, u) - R_pp(p, n, u)) / (1 + abs(R_pp(p, n, u))))
check("B1 closed-form residues R^{+-}_n(u), R^{++}_n(u) equal eps*f(pole+eps) (p=0,1,2)", worst < mpf(10) ** -26,
      "worst rel %s" % mp.nstr(worst, 3))
worst = max(abs(-eps * f_str(2, 1 - eps - u, u) - 1) for u in (mpf(-1) / 3, mpf("0.27"), mpf("-1.6")))
worst = max(worst, max(abs(eps * f_str(1, 1 - eps - u, u)) for u in (mpf(-1) / 3, mpf("0.27"))))
check("B2 t = -1: bosonic tachyon residue R = 1 (u-independent), heterotic has no pole", worst < mpf(10) ** -26)

# zeta-exponential form and the exact low-energy coefficients
s0, u0 = mpf(1) / 7, mpf(-2) / 9
t0 = -s0 - u0
expo = 2 * nsum(lambda k: zeta(2 * k + 1) * (s0 ** (2 * k + 1) + t0 ** (2 * k + 1) + u0 ** (2 * k + 1)) / (2 * k + 1), [1, inf])
check("B3 Gamma-ratio = exp(2 sum zeta(2k+1) (s^{2k+1}+t^{2k+1}+u^{2k+1})/(2k+1))",
      small(mp.exp(expo) - gam_ratio(s0, t0, u0), mpf(10) ** -45))

ss, uu, z3, z5, lam = sp.symbols("s u zeta3 zeta5 lambda")
tt = -ss - uu
pw = lambda k: (lam * ss) ** k + (lam * tt) ** k + (lam * uu) ** k
series_gr = sp.series(sp.exp(2 * z3 * pw(3) / 3 + 2 * z5 * pw(5) / 5), lam, 0, 6).removeO()
LOW = {}
for p in (0, 1, 2):
    Xp = sp.series((1 - lam ** 2 * ss * uu / (1 + lam * tt)) ** p, lam, 0, 6).removeO()
    num = sp.expand(sp.series(series_gr * Xp, lam, 0, 6).removeO())          # = stu * f, graded by lam
    b2, c3 = p, comb(p, 2)
    # EFT ansatz  stu*f = 1 - b2*s*u + c3*s^2u^2 + stu*(g4 + g5 t + g6 t^2 - g6' s u) + O(E^6)
    g4, g5, g6, g6p = sp.symbols("g4 g5 g6 g6p")
    ans = 1 - b2 * lam ** 2 * ss * uu + c3 * lam ** 4 * ss ** 2 * uu ** 2 + lam ** 3 * ss * tt * uu * (
        g4 + g5 * lam * tt + g6 * lam ** 2 * tt ** 2 - g6p * lam ** 2 * ss * uu)
    resid = sp.expand(num - ans)
    eqs = [c for k in range(0, 6) for c in sp.Poly(resid.coeff(lam, k), ss, uu).coeffs()]
    sol = sp.solve(eqs, [g4, g5, g6, g6p], dict=True)
    LOW[p] = sol[0] if sol else None
expect = {0: (2 * z3, 0, 2 * z5, 2 * z5), 1: (2 * z3 + 1, -1, 2 * z5 + 1, 2 * z5 + 2 * z3),
          2: (2 * z3 + 2, -2, 2 * z5 + 2, 2 * z5 + 4 * z3 + 2)}
ok = all(LOW[p] is not None and tuple(sp.expand(LOW[p][g]) for g in (g4, g5, g6, g6p)) == tuple(sp.expand(sp.sympify(e)) for e in expect[p])
         for p in (0, 1, 2))
check("B4 EFT form through O(E^4): dilaton pole beta^2 = p, R^3 term |g3|^2/4 = C(p,2), (g4,g5,g6,g6') as tabulated", ok,
      "bosonic: g4=2z3+2, g5=-2, g6=2z5+2, g6'=2z5+4z3+2")


def expand_in(poly_u, n, kind):
    """Coefficients c_k of poly(u) = sum_k c_k B_k(1+2u/n); B_k = P^{(0,8)}_k (kind '+-') or P_k ('++')."""
    px = sp.Poly(sp.expand(poly_u.subs(uu, n * (X - 1) / 2)), X)
    out = {}
    while not px.is_zero:
        k = px.degree()
        bk = sp.Poly(sp.jacobi(k, 0, 8, X) if kind == "+-" else sp.legendre(k, X), X)
        c = px.LC() / bk.LC()
        out[k] = c
        px = px - c * bk
    return out


def R_pm_sym(p, n):
    if n == 1:
        return sp.Integer(2) ** p
    return (sp.rf(uu + 1, n - 2) / sp.factorial(n)) ** 2 * (uu + n - 1) ** (2 - p) * ((n - 1) + (n + 1) * uu) ** p


R_pp_sym = lambda p, n: (sp.rf(uu + 1, n - 1) / sp.factorial(n)) ** 2 * (1 + (n + uu) * uu / (n + 1)) ** p
NMAX = 7
neg, odd_bad, top_ok = [], [], True
for p in (0, 1, 2):
    for n in range(1, NMAX + 1):
        cpm = expand_in(R_pm_sym(p, n), n, "+-")          # spin J = k + 4
        cpp = expand_in(R_pp_sym(p, n), n, "++")          # spin J = k
        neg += [("+-", p, n, k + 4) for k, c in cpm.items() if c < 0]
        neg += [("++", p, n, k) for k, c in cpp.items() if c < 0]
        odd_bad += [(p, n, k) for k, c in cpp.items() if k % 2 == 1 and c != 0]
        top_ok &= max(cpm) + 4 == 2 * n + 2 and max(cpp) == 2 * n - 2 + 2 * p
check("B5 partial waves of all residues, levels 1..%d, are >= 0 (d^J_{44} and P_J), p = 0,1,2" % NMAX, not neg,
      "negative: %s" % neg[:4] if neg else "top spins J=2n+2 (+-), 2n-2+2p (++)")
check("B6 (++) channel has even spins only; top spins as stated", not odd_bad and top_ok)


def power_tail_sum(term, expo, K=18, N0=60, step=12):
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


w2 = w3 = w4 = w5 = mpf(0)
for p in (0, 1, 2):
    b2, c3, tach = p, comb(p, 2), (1 if p == 2 else 0)
    for q in (mpf(1) / 3, mpf(7) / 10):          # q = p^2 = -u
        u = -q
        # S2: superconvergence (graviton pole)   2/q + beta^2 q + c3 q^3 = <2m^2 - q>
        heavy = power_tail_sum(lambda n: (2 * n - q) * (R_pm(p, n, u) + R_pp(p, n, u)), -2 * q) + tach * (-2 - q)
        w2 = max(w2, abs(heavy - (2 / q + b2 * q + c3 * q ** 3)))
        # S3: odd superconvergence   c3 q^2 + beta^2 = <<1>>  (+- minus ++)
        heavy = power_tail_sum(lambda n: R_pm(p, n, u) - R_pp(p, n, u), -2 * q - 1) - tach
        w3 = max(w3, abs(heavy - (c3 * q ** 2 + b2)))
        # S4: F_0(u) = <(2m^2+u)/(m^2(m^2+u))>,  F_0 from the amplitude itself
        Fsym = lambda s: f_str(p, s, u) + f_str(p, -s - u, u)
        G = lambda s: s * (s + u) * Fsym(s)                                   # w F, w = s(s+u)
        F0 = diff(G, 0, h=mpf(10) ** -12) / u
        heavy = power_tail_sum(lambda n: (2 * n + u) / (n * (n + u)) * (R_pm(p, n, u) + R_pp(p, n, u)), -2 * q - 2) \
            + tach * (-2 + u) / ((-1) * (-1 + u))
        w4 = max(w4, abs(heavy - F0))
        # S5: H_0(u) = <<1/(m^2(m^2+u))>>,  H = (f(s,u) - f(t,u))/(s - t)
        Hw = lambda s: s * (s + u) * (f_str(p, s, u) - f_str(p, -s - u, u)) / (2 * s + u)
        H0 = diff(Hw, 0, h=mpf(10) ** -12) / u
        heavy = power_tail_sum(lambda n: (R_pm(p, n, u) - R_pp(p, n, u)) / (n * (n + u)), -2 * q - 3) \
            - tach / ((-1) * (-1 + u))
        w5 = max(w5, abs(heavy - H0))
check("B7 S2: 16piG/p^2 + beta^2 p^2 + 2piG|g3|^2 p^6 = <2m^2-p^2>, three strings, p^2 = 1/3, 7/10", w2 < mpf(10) ** -25,
      "worst %s" % mp.nstr(w2, 3))
check("B8 S3: 2piG|g3|^2 p^4 + beta^2 = sum(+-) R - sum(++) R  (bosonic: p^4 + 2)", w3 < mpf(10) ** -25, "worst %s" % mp.nstr(w3, 3))
check("B9 S4: [w^0](f(s,u)+f(t,u)) = <(2m^2+u)/(m^2(m^2+u))> at finite u", w4 < mpf(10) ** -20, "worst %s" % mp.nstr(w4, 3))
check("B10 S5: [w^0](f(s,u)-f(t,u))/(s-t) = <<1/(m^2(m^2+u))>> at finite u", w5 < mpf(10) ** -20, "worst %s" % mp.nstr(w5, 3))

# forward sum rules: g4, g5 and the IR-finite forward rule for the R^3 coupling
H1 = lambda n: mp.harmonic(n)
z31 = zeta(4) / 4                                        # sum_{n>=1} H_{n-1}/n^3
direct = sum(H1(n - 1) / mpf(n) ** 3 for n in range(1, 4001))
tail_est = (log(4000) + mp.euler) / (2 * mpf(4000) ** 2) + 1 / (4 * mpf(4000) ** 2)   # int_N^inf (ln x + gamma)/x^3
check("B11 sum H_{n-1}/n^3 = zeta(4)/4 (used below; direct sum + integral tail)", abs(direct + tail_est - z31) < mpf(10) ** -9)
wf = mpf(0)
for p in (0, 1, 2):
    tach = 1 if p == 2 else 0
    g4_h = mpf(2) ** p + (zeta(3) - 1) + zeta(3) - tach                    # sum R(0)/m^2, R_n(0) = 1/n^2 (n>=2), 2^p (n=1)
    g5_h = -((mpf(2) ** p + zeta(4) - 1) - zeta(4) - tach)                 # -g5 = sum(+-)R/m^4 - sum(++)R/m^4
    # R'(0): (+-) (2H_{n-1} + p n/(n-1))/n^2 for n>=2, 0 for n=1;  (++) (2H_{n-1} + p n/(n+1))/n^2
    r3_h = (mpf(2) ** p + zeta(4) - 1) - (2 * z31 + p * (2 - zeta(2))) - (2 * z31 + p * (zeta(2) - 1))
    wf = max(wf, abs(g4_h - (2 * zeta(3) + p)), abs(g5_h + p), abs(r3_h - comb(p, 2)))
check("B12 forward rules: g4 = <1/m^2>, -g5 = <<1/m^4>>, 2piG|g3|^2 = sum(+-)[R/m^4 - R'/m^2] - sum(++)R'/m^2", wf < mpf(10) ** -50)
# the same R^3 forward rule, spin by spin: weight (21 - J(J+1)) in (+-), -J(J+1) in (++), checked with exact partial waves
acc = {p: sp.Integer(0) for p in (0, 1, 2)}
NJ = 40
for p in (0, 1, 2):
    for n in range(1, NJ + 1):
        Rm, Rp = R_pm_sym(p, n), R_pp_sym(p, n)
        acc[p] += Rm.subs(uu, 0) / n ** 2 - sp.diff(Rm, uu).subs(uu, 0) / n - sp.diff(Rp, uu).subs(uu, 0) / n
lvl = {}
for p in (0, 1, 2):
    tot = sp.Integer(0)
    for n in range(1, 5):
        cpm, cpp = expand_in(R_pm_sym(p, n), n, "+-"), expand_in(R_pp_sym(p, n), n, "++")
        tot += sum(c * (21 - (k + 4) * (k + 5)) for k, c in cpm.items()) / n ** 2 - sum(c * k * (k + 1) for k, c in cpp.items()) / n ** 2
    part = sum(R_pm_sym(p, n).subs(uu, 0) / n ** 2 - sp.diff(R_pm_sym(p, n), uu).subs(uu, 0) / n
               - sp.diff(R_pp_sym(p, n), uu).subs(uu, 0) / n for n in range(1, 5))
    lvl[p] = sp.simplify(tot - part)
check("B13 level by level: R/m^4 - R'/m^2 = sum_J c_J (21 - J(J+1))/m^4 (+-),  -R'/m^2 = -sum_J c_J J(J+1)/m^4 (++)",
      all(v == 0 for v in lvl.values()))
check("B14 partial sums of the R^3 forward rule approach C(p,2) = 0, 0, 1 (40 levels, slowly)",
      all(abs(float(acc[p]) - comb(p, 2)) < 2e-2 for p in (0, 1, 2)), "bosonic partial sum %.5f" % float(acc[2]))

# first crossing null:  sum(+-) (r2 m^4 - r0)/m^6 + sum(++) (r2 m^4 - r1 m^2)/m^6 = 0,   R(u) = r0 + r1 u + r2 u^2 + ...
# spin by spin: r0 [ (C-20)(C-30) - 4 ]/4 in (+-), r0 C (C-6)/4 in (++), C = J(J+1)
nl = {}
for p in (0, 1, 2):
    tot = sp.Integer(0)
    for n in range(1, 5):
        Rm, Rp = R_pm_sym(p, n), R_pp_sym(p, n)
        lhs = (sp.diff(Rm, uu, 2).subs(uu, 0) / 2 * n ** 2 - Rm.subs(uu, 0)) + (sp.diff(Rp, uu, 2).subs(uu, 0) / 2 * n ** 2 - sp.diff(Rp, uu).subs(uu, 0) * n)
        cpm, cpp = expand_in(Rm, n, "+-"), expand_in(Rp, n, "++")
        rhs = sum(c * (((k + 4) * (k + 5) - 20) * ((k + 4) * (k + 5) - 30) - 4) for k, c in cpm.items()) / 4 \
            + sum(c * k * (k + 1) * (k * (k + 1) - 6) for k, c in cpp.items()) / 4
        tot += sp.simplify(lhs - rhs) ** 2
    nl[p] = tot
check("B16 null, spin by spin: weights ((C-20)(C-30)-4)/4 in (+-) and C(C-6)/4 in (++), C = J(J+1)", all(v == 0 for v in nl.values()))
mp.dps = 25
NN = 30000
wn = mpf(0)
for p in (0, 1, 2):
    tot = (-2 * mpf(2) ** p)                                    # n = 1 (+-): r0 = 2^p, r1 = r2 = 0;  (++) n = 1 handled below
    h1 = h2 = mpf(0)                                            # H_{n-1}, H^{(2)}_{n-1}
    for n in range(1, NN + 1):
        r0 = 1 / mpf(n) ** 2
        # (++): ln R = 2 ln (u+1)_{n-1} + p ln(1 + (n+u)u/(n+1))
        d1 = 2 * h1 + p * mpf(n) / (n + 1)
        d2 = -2 * h2 + p * (mpf(2) / (n + 1) - mpf(n) ** 2 / (n + 1) ** 2)
        tot += 2 * r0 * (d1 * d1 + d2) / 2 / n - 2 * r0 * d1 / n ** 2
        if n >= 2:
            # (+-): ln R = 2 ln (u+1)_{n-2} + (2-p) ln(u+n-1) + p ln((n-1)+(n+1)u)
            g1, g2 = h1 - mpf(1) / (n - 1), h2 - mpf(1) / (n - 1) ** 2          # H_{n-2}, H^{(2)}_{n-2}
            d1 = 2 * g1 + mpf(2 - p) / (n - 1) + p * mpf(n + 1) / (n - 1)
            d2 = -2 * g2 - mpf(2 - p) / (n - 1) ** 2 - p * mpf(n + 1) ** 2 / (n - 1) ** 2
            tot += 2 * r0 * (d1 * d1 + d2) / 2 / n - 2 * r0 / n ** 3
        h1 += mpf(1) / n
        h2 += mpf(1) / n ** 2
    wn = max(wn, abs(tot))                                      # tachyon (p = 2): r1 = r2 = 0 in (++), contributes 0
check("B17 the null vanishes on all three strings (30000 levels; tail ~ ln^2 N/N^2)", wn < mpf(10) ** -5, "worst %s" % mp.nstr(wn, 3))

# inequalities quoted from the literature, evaluated on the strings (8 pi G = M = 1)
Z3, Z5 = float(zeta(3)), float(zeta(5))
vals = {0: (2 * Z3, 0.0, 2 * Z5, 2 * Z5, 0), 1: (2 * Z3 + 1, -1.0, 2 * Z5 + 1, 2 * Z5 + 2 * Z3, 0),
        2: (2 * Z3 + 2, -2.0, 2 * Z5 + 2, 2 * Z5 + 4 * Z3 + 2, 4)}
ok = all(v[0] >= abs(v[1]) and -90 / 11 <= v[3] / v[2] <= 6 and v[0] >= 0.26 * v[4] and (v[4] / 4) / v[0] <= 13 / 15
         for v in vals.values())
check("B15 strings satisfy g4 >= |g5|, -90/11 <= g6'/g6 <= 6, g4/(8piG) >= 0.26|g3|^2, 2piG|g3|^2/g4 <= 13/15", ok,
      "bosonic 2piG|g3|^2 M^2/g4 = %.4f" % (1 / vals[2][0]))

# ----------------------------------------------------------------------------------------------
print("== C. one-loop massive matter (threshold M = 2m) ==")
# Table A (units G N/(8 pi), threshold mass M): g3 M^2, g4 M^4/(8piG), g5 M^6/(8piG), g6, g6'
TA = {"0": (Fr(2, 315), Fr(16, 1575), Fr(64, 10395), Fr(192, 35035), Fr(64, 135135)),
      "1/2": (Fr(-4, 315), Fr(58, 1575), Fr(944, 51975), Fr(32, 1911), Fr(1856, 675675)),
      "1": (Fr(6, 315), Fr(248, 1575), Fr(848, 17325), Fr(258304, 4729725), Fr(13856, 675675)),
      "3/2": (Fr(-8, 315), Fr(1676, 1575), Fr(160, 2079), Fr(434272, 1576575), Fr(32192, 135135)),
      "2": (Fr(10, 315), Fr(5368, 315), Fr(-31888, 10395), Fr(6024448, 1576575), Fr(800288, 135135))}
# Table B (multiplet pieces, f = K (a/m^4 + b t/m^6), K = (kappa/2)^4/(4 pi)^2 = 4 G^2): scalar, N=1 chiral, N=4 vector
TB = {"scalar": (Fr(1, 6300), Fr(1, 41580)), "chiral": (Fr(1, 1120), Fr(1, 8400)), "N4": (Fr(1, 180), Fr(1, 1680))}
toM = lambda ab: (4 * 16 * ab[0], 4 * 64 * ab[1])      # K = 4 G^2, m = M/2
mult = {"scalar": {"0": 1}, "chiral": {"1/2": 1, "0": 2}, "N4": {"1": 1, "1/2": 4, "0": 5}}
ok = all(toM(TB[k]) == (sum(c * TA[sp_][1] for sp_, c in mult[k].items()), sum(c * TA[sp_][2] for sp_, c in mult[k].items()))
         for k in TB)
check("C1 two published one-loop tables agree: scalar; chiral = F + 2S; N=4 = V_massive + 4F + 5S  (g4 and g5)", ok)
check("C2 scalar loop R^3: G/(5040 pi m^2) = (2/315) G/(8 pi M^2) at M = 2m", Fr(1, 5040) * 4 == Fr(2, 315) / 8 * 1 * 4 / 4 * 4 / 4 and Fr(4, 5040) == Fr(2, 315) / 8)
ok = all(TA[k][1] > 0 and TA[k][1] >= abs(TA[k][2]) and Fr(-90, 11) <= TA[k][4] / TA[k][3] <= 6 for k in TA)
check("C3 every spin 0..2 loop: g4 > 0, g4 >= |g5| M^2, -90/11 <= g6'/g6 <= 6", ok)
check("C4 scalar loop: g4 >= |ghat4| (16/1575 vs 8/945)", Fr(16, 1575) >= Fr(8, 945))
check("C5 sign pattern of the R^3 coupling: (-1)^{2S} (2S+1) 2/315 for S = 0..2",
      all(TA[k][0] == (-1) ** int(2 * Fr(k)) * (2 * Fr(k) + 1) * Fr(2, 315) for k in TA))

# ----------------------------------------------------------------------------------------------
print("== D. photons: Euler-Heisenberg from dispersion, birefringence ==")
mp.dps = 40
L_ = lambda b: log((1 + b) / (1 - b))
s_of = lambda b: 4 / (1 - b * b)                         # m = 1
jac = lambda b: 8 * b / (1 - b * b) ** 2                 # ds/dbeta
# spinor QED, units alpha = 1:  unpolarised Breit-Wheeler and the J_z = 0 cross section
sig_un_f = lambda b: 4 * pi / s_of(b) * ((1 + 4 / s_of(b) - 8 / s_of(b) ** 2) * L_(b) - b * (1 + 4 / s_of(b)))
# d sigma_0/d Omega = 2 alpha^2 beta (1 - beta^4)/(s (1 - beta^2 cos^2)^2)  (both final helicity states)
sig0_f = lambda b: 4 * pi / s_of(b) * (1 + b * b) * (b + (1 - b * b) * L_(b) / 2)
sig2_f = lambda b: 2 * sig_un_f(b) - sig0_f(b)
tau_f = lambda b: -sig0_f(b) * (1 - b * b) / (1 + b * b)          # sigma_par - sigma_perp
I = lambda g: quad(lambda b: g(b) * jac(b), [0, mpf(1) / 2, mpf(9) / 10, 1])
gdh_f = I(lambda b: (sig2_f(b) - sig0_f(b)) / s_of(b))
sum_f = I(lambda b: 2 * sig_un_f(b) / s_of(b) ** 2) / (8 * pi)
dif_f = I(lambda b: tau_f(b) / s_of(b) ** 2) / (8 * pi)
check("D1 spinor QED: int (sigma_2 - sigma_0) ds/s = 0", small(gdh_f, mpf(10) ** -25), mp.nstr(gdh_f, 3))
check("D2 spinor QED: c1 + c2 = (1/8pi) int (sig_par + sig_perp) ds/s^2 = 11 alpha^2/(360 m^4)", small(sum_f - mpf(11) / 360, mpf(10) ** -25))
check("D3 spinor QED: c1 - c2 = (1/8pi) int (sig_par - sig_perp) ds/s^2 = -alpha^2/(120 m^4)", small(dif_f + mpf(1) / 120, mpf(10) ** -25))
# scalar QED
sig0_s = lambda b: 2 * pi / s_of(b) * (1 - b * b) * (b + (1 - b * b) * L_(b) / 2)
ang2 = lambda b: quad(lambda c: (1 - c * c) ** 2 / (1 - b * b * c * c) ** 2, [-1, 0, 1])
sig2_s = lambda b: 2 * pi * b ** 5 / s_of(b) * ang2(b)
gdh_s = I(lambda b: (sig2_s(b) - sig0_s(b)) / s_of(b))
sum_s = I(lambda b: (sig2_s(b) + sig0_s(b)) / s_of(b) ** 2) / (8 * pi)
dif_s = I(lambda b: sig0_s(b) / s_of(b) ** 2) / (8 * pi)
check("D4 scalar QED: int (sigma_2 - sigma_0) ds/s = 0", small(gdh_s, mpf(10) ** -20), mp.nstr(gdh_s, 3))
check("D5 scalar QED: c1 + c2 = alpha^2/(180 m^4), c1 - c2 = +alpha^2/(240 m^4)",
      small(sum_s - mpf(1) / 180, mpf(10) ** -20) and small(dif_s - mpf(1) / 240, mpf(10) ** -20))
# helicity couplings  g2 = 8(a1+a2), f2 = 8(a1-a2)
a1f, a2f, a1s, a2s = Fr(1, 90), Fr(7, 360), Fr(7, 1440), Fr(1, 1440)
check("D6 g2 = 8(a1+a2), f2 = 8(a1-a2): QED (11/45, -1/15), scalar QED (2/45, 1/30); g2 > |f2| strictly",
      (8 * (a1f + a2f), 8 * (a1f - a2f)) == (Fr(11, 45), Fr(-1, 15)) and (8 * (a1s + a2s), 8 * (a1s - a2s)) == (Fr(2, 45), Fr(1, 30)))

# matter-class statement for N minimally coupled charged species of spin 0 or 1/2 (local Drummond-Hathrell coefficient):
# pi*beta = sum_i b_i alpha_i/m_i^2, g2 = sum_i gam_i alpha_i^2/m_i^4;  Cauchy-Schwarz gives (pi beta)^2 <= N max(b^2/gam) g2
b_dh = {"scalar": Fr(1, 720), "dirac": Fr(-1, 360)}
gam2 = {"scalar": 8 * (a1s + a2s), "dirac": 8 * (a1f + a2f)}
ratio = {k: b_dh[k] ** 2 / gam2[k] for k in b_dh}
import random
random.seed(7)
worst_cs = Fr(-1)
for _ in range(200):
    N_ = random.randint(1, 6)
    sp_ = [(random.choice(["scalar", "dirac"]), Fr(random.randint(1, 9), random.randint(1, 9)), Fr(random.randint(1, 9), random.randint(1, 9)))
           for _ in range(N_)]                                  # (kind, alpha_i, 1/m_i^2)
    pb = sum(b_dh[k] * al * im for k, al, im in sp_)
    g2_ = sum(gam2[k] * al ** 2 * im ** 2 for k, al, im in sp_)
    worst_cs = max(worst_cs, pb ** 2 - N_ * g2_ / 23040)
check("D9 (pi beta_loc)^2 <= N g2/23040 for N spin-0/1/2 species; scalar saturates (1/23040), Dirac gives 1/31680",
      ratio == {"scalar": Fr(1, 23040), "dirac": Fr(1, 31680)} and worst_cs <= 0)

# magnetic birefringence from L = (E^2-B^2)/2 + c1 (E^2-B^2)^2 + c2 (E.B)^2,  c1 = 4 a1, c2 = 16 a2
Ev, Bv = sp.symbols("E1:4"), sp.symbols("B1:4")
c1s, c2s, B0, nn = sp.symbols("c1 c2 B0 n", positive=True)
E2B2 = sum(e * e for e in Ev) - sum(b * b for b in Bv)
Lag = E2B2 / 2 + c1s * E2B2 ** 2 + c2s * sum(e * b for e, b in zip(Ev, Bv)) ** 2
Dv = [sp.diff(Lag, e) for e in Ev]
Hv = [-sp.diff(Lag, b) for b in Bv]
bg = {Ev[0]: 0, Ev[1]: 0, Ev[2]: 0, Bv[0]: B0, Bv[1]: 0, Bv[2]: 0}
jacm = lambda F, V: sp.Matrix(3, 3, lambda i, j: sp.diff(F[i], V[j]).subs(bg))
DE, DB, HE, HB = jacm(Dv, Ev), jacm(Dv, Bv), jacm(Hv, Ev), jacm(Hv, Bv)
kx = sp.Matrix([[0, 0, nn], [0, 0, 0], [-nn, 0, 0]])     # (k x v) for k = n*omega*yhat, omega = 1
# k x e = b ;  k x h = -d  with d = DE e + DB b, h = HE e + HB b
sysm = (kx * (HE + HB * kx) + DE + DB * kx)
sols = sp.solve(sp.factor(sysm.det() / nn ** 0), nn)
n_par = sp.sqrt(sp.simplify((sysm[0, 0]).subs(nn, 0) / (-sp.diff(sysm[0, 0], nn, 2) / 2)))      # e along B0 (x)
n_perp = sp.sqrt(sp.simplify((sysm[2, 2]).subs(nn, 0) / (-sp.diff(sysm[2, 2], nn, 2) / 2)))     # e along z, b along B0
ser = lambda e: sp.series(e, B0, 0, 3).removeO()
check("D7 n_par = 1 + c2 B^2 = 1 + 16 a2 B^2,  n_perp = 1 + 4 c1 B^2 = 1 + 16 a1 B^2  (k perp B)",
      sp.simplify(ser(n_par) - (1 + c2s * B0 ** 2)) == 0 and sp.simplify(ser(n_perp) - (1 + 4 * c1s * B0 ** 2)) == 0
      and sysm[0, 2] == 0 and sysm[2, 0] == 0)
alpha_fs, hbar, cl, me, mu0 = 7.2973525693e-3, 1.054571817e-34, 2.99792458e8, 9.1093837015e-31, 1.25663706212e-6
A_e = 2 * alpha_fs ** 2 * hbar ** 3 / (45 * mu0 * me ** 4 * cl ** 5)
check("D8 QED: n_par - n_perp = 3 A_e B^2, A_e = 2 alpha^2 hbar^3/(45 mu0 m^4 c^5) = 1.32e-24 /T^2",
      abs(A_e / 1.32e-24 - 1) < 0.01 and 16 * (a2f - a1f) == 3 * Fr(2, 45), "A_e = %.4e" % A_e)

# ----------------------------------------------------------------------------------------------
print("== E. black holes and curved-space light cones ==")
r, th, rg = sp.symbols("r theta r_g", positive=True)
Af, Bf = sp.Function("A")(r), sp.Function("B")(r)
xs = [sp.Symbol("t"), r, th, sp.Symbol("phi")]
gm = sp.diag(-Af, 1 / Bf, r ** 2, r ** 2 * sp.sin(th) ** 2)
gi = gm.inv()
Gm = [[[sp.simplify(sum(gi[a, d] * (sp.diff(gm[d, b], xs[c]) + sp.diff(gm[d, c], xs[b]) - sp.diff(gm[b, c], xs[d]))
                        for d in range(4)) / 2) for c in range(4)] for b in range(4)] for a in range(4)]


def riem(a, b, c, d):                                      # R^a_{bcd}
    return sp.diff(Gm[a][b][d], xs[c]) - sp.diff(Gm[a][b][c], xs[d]) + sum(
        Gm[a][c][e] * Gm[e][b][d] - Gm[a][d][e] * Gm[e][b][c] for e in range(4))


pairs = [(a, b) for a in range(4) for b in range(a + 1, 4)]
Mb = sp.Matrix(6, 6, lambda i, j: sp.simplify(sum(gi[pairs[i][1], e] * riem(pairs[i][0], e, *pairs[j]) for e in range(4))))
Rsc, Kre, I1 = sp.simplify(2 * Mb.trace()), sp.simplify(4 * (Mb * Mb).trace()), sp.simplify(8 * (Mb ** 3).trace())
sch = {Af: 1 - rg / r, Bf: 1 - rg / r}
on = lambda e: sp.simplify(e.subs(sch).doit())
check("E1 curvature conventions: R(S^3) = +6; Schwarzschild R = 0, Riem^2 = 12 r_g^2/r^6, Riem^3 = 12 r_g^3/r^9",
      all(Mb[i, j] == 0 for i in range(6) for j in range(6) if i != j)
      and sp.simplify(Rsc.subs({Af: 1, Bf: 1 - r ** 2}).doit()) == 6 and on(Rsc) == 0
      and on(Kre) == 12 * rg ** 2 / r ** 6 and on(I1) == 12 * rg ** 3 / r ** 9)


def euler_lagrange(Ld):
    A0, A1, A2, B0_, B1 = sp.symbols("A0 A1 A2 B0_ B1")
    Ls = Ld.subs({sp.Derivative(Af, (r, 2)): A2, sp.Derivative(Bf, r): B1}).subs({sp.Derivative(Af, r): A1}).subs({Af: A0, Bf: B0_})
    back = {A2: sp.Derivative(Af, (r, 2)), A1: sp.Derivative(Af, r), B1: sp.Derivative(Bf, r), A0: Af, B0_: Bf}
    f = lambda e: e.subs(back)
    return (f(sp.diff(Ls, A0)) - sp.diff(f(sp.diff(Ls, A1)), r) + sp.diff(f(sp.diff(Ls, A2)), r, 2),
            f(sp.diff(Ls, B0_)) - sp.diff(f(sp.diff(Ls, B1)), r))


vol = sp.sqrt(Af / Bf) * r ** 2
af, bf, epsl = sp.Function("a")(r), sp.Function("b")(r), sp.Symbol("epsilon")
EAh, EBh = euler_lagrange(vol * Rsc)
pert = {Af: 1 - rg / r + epsl * af, Bf: 1 - rg / r + epsl * bf}
lin = lambda Ex: sp.simplify(sp.diff(Ex.subs(pert).doit(), epsl).subs(epsl, 0).doit())
LA, LB = lin(EAh), lin(EBh)
check("E2 reduced Einstein-Hilbert action reproduces Schwarzschild", on(EAh) == 0 and on(EBh) == 0)


def first_order(op, N=14):
    """delta A, delta B for L = R + lambda*op, per unit lambda; asymptotically flat, mass fixed."""
    EAo, EBo = euler_lagrange(vol * op)
    ca, cb = sp.symbols("a1:%d" % (N + 1)), sp.symbols("b1:%d" % (N + 1))
    an = sum(ca[k - 1] * r ** (-k) for k in range(1, N + 1))
    bn = sum(cb[k - 1] * r ** (-k) for k in range(1, N + 1))
    eqs = []
    for Lx, Sx in ((LA, on(EAo)), (LB, on(EBo))):
        e = sp.together(sp.simplify(Lx.subs({af: an, bf: bn}).doit() + Sx))
        eqs += [c for c in sp.Poly(sp.expand(sp.numer(e)), r).all_coeffs() if c != 0]
    sol = sp.solve(eqs, list(ca) + list(cb), dict=True)[0]
    fix = {cb[0]: 0, ca[0]: 0}                               # no shift of the mass
    return sp.expand(an.subs(sol).subs(fix)), sp.expand(bn.subs(sol).subs(fix))


a3, b3 = first_order(I1)
a4, b4 = first_order(Kre ** 2)
check("E3 L = R + lam3 Riem^3:  dA = 5 r_g^3/r^7,  dB = 54 r_g^2/r^6 - 49 r_g^3/r^7   (per unit lam3)",
      a3 == 5 * rg ** 3 / r ** 7 and b3 == 54 * rg ** 2 / r ** 6 - 49 * rg ** 3 / r ** 7)
check("E4 L = R + lam4 (Riem^2)^2:  dA = 128 r_g^3/r^9 - 88 r_g^4/r^10,  dB = 576 r_g^3/r^9 - 536 r_g^4/r^10",
      a4 == 128 * rg ** 3 / r ** 9 - 88 * rg ** 4 / r ** 10 and b4 == 576 * rg ** 3 / r ** 9 - 536 * rg ** 4 / r ** 10)
# comparison with the published quartic metric (G = 1, r_g = 2M):  f_t = 1 - 2M/r + eps1(-1024 M^9/r^9 + 1408 M^10/r^10), etc.
Mbh = sp.Symbol("M", positive=True)
pub_t = -1024 * Mbh ** 9 / r ** 9 + 1408 * Mbh ** 10 / r ** 10
pub_r = -4608 * Mbh ** 9 / r ** 9 + 8576 * Mbh ** 10 / r ** 10
check("E5 published quartic metric = ours with lam4 = -eps1 M^6  (i.e. their action is R - C^2/Lambda^6, R>0 on spheres)",
      sp.expand(-Mbh ** 6 * a4.subs(rg, 2 * Mbh) - pub_t) == 0 and sp.expand(-Mbh ** 6 * b4.subs(rg, 2 * Mbh) - pub_r) == 0)
# published cubic metric: eps*(a6 x^6 + a7 x^7), a7 = 10 d9, b6 = 108 d9, b7 = -98 d9, x = r_g/r, lam3 = 2 d9 eps r_g^4
check("E6 published cubic metric (a7, b6, b7) = (10, 108, -98) d9 reproduced with lam3 = 2 d9/(M^2 M_Pl^2)",
      sp.expand(2 * rg ** 4 * a3 - 10 * (rg / r) ** 7) == 0 and sp.expand(2 * rg ** 4 * b3 - 108 * (rg / r) ** 6 + 98 * (rg / r) ** 7) == 0)
# dictionary for S = (1/16piG) int [R - (alpha3/6) Riem^3 + (alpha4/4)(Riem^2)^2]
al3, al4 = sp.symbols("alpha3 alpha4")
dA = -al3 / 6 * a3 + al4 / 4 * a4
dB = -al3 / 6 * b3 + al4 / 4 * b4
hor = sp.simplify(-dA.subs(r, rg))                           # r_H/r_g - 1
check("E7 horizon: r_H = r_g (1 + 5 alpha3/(6 r_g^4) - 10 alpha4/r_g^6), same from A and B",
      sp.simplify(hor - (sp.Rational(5, 6) * al3 / rg ** 4 - 10 * al4 / rg ** 6)) == 0 and sp.simplify(dA.subs(r, rg) - dB.subs(r, rg)) == 0)
# T = sqrt(A'B')/(4 pi) at r_H, to first order: A0'(r_H) = (1 - 2 hor)/r_g
Trel = sp.expand(sp.simplify(-2 * hor + rg / 2 * (sp.diff(dA, r) + sp.diff(dB, r)).subs(r, rg)))
check("E8 temperature: 4 pi r_g T = 1 - alpha3/(3 r_g^4) + 8 alpha4/r_g^6",
      sp.simplify(Trel - (-al3 / (3 * rg ** 4) + 8 * al4 / rg ** 6)) == 0)
# independent numeric check of E7/E8: root of A and sqrt(A'B') at small couplings (r_g = 1);
# the deviation from the first-order formulas must be second order, i.e. drop by 16 when the couplings drop by 4
errs = []
for scale in (1, sp.Rational(1, 4)):
    num = {rg: 1, al3: scale * sp.Rational(1, 2000), al4: -scale * sp.Rational(1, 50000)}
    An, Bn = (1 - rg / r + dA).subs(num), (1 - rg / r + dB).subs(num)
    rh_num = sp.nsolve(An, r, 1.0, prec=40)
    T_num = sp.sqrt((sp.diff(An, r) * sp.diff(Bn, r)).subs(r, rh_num))
    errs.append((rh_num - 1 - hor.subs(num), T_num - 1 - Trel.subs(num), Trel.subs(num)))
ratio_r, ratio_T = errs[0][0] / errs[1][0], errs[0][1] / errs[1][1]
check("E8b numeric horizon and temperature: deviation from the first-order formulas is second order (ratio 16)",
      abs(ratio_r - 16) < 1 and abs(ratio_T - 16) < 1 and abs(errs[0][1]) < abs(errs[0][2]) / 10,
      "ratios %.2f, %.2f" % (ratio_r, ratio_T))
lr = sp.Rational(3, 2) * sp.simplify(dA.subs(r, sp.Rational(3, 2) * rg))      # delta Omega/Omega at the light ring
check("E9 light ring: dOmega/Omega = -(160/2187) alpha3/r_g^4 + (13312/19683) alpha4/r_g^6; shadow b_c = 1/Omega",
      sp.simplify(lr - (-sp.Rational(160, 2187) * al3 / rg ** 4 + sp.Rational(13312, 19683) * al4 / rg ** 6)) == 0)
check("E10 published light-ring shift -832 eps1/19683 and horizon 5 eps1/8 follow with eps1 = -16 alpha4/r_g^6",
      sp.Rational(13312, 19683) == -sp.Rational(832, 19683) * (-16) and sp.Rational(-10) == sp.Rational(5, 8) * (-16))

# dual-tensor factor: published C~ = R.(eps R) (no 1/2) vs R~(2) = R.(eps R)/2 here, so (alpha4'/4)(R~(2))^2 = (alpha4'/16) C~^2
# and, with the same overall sign as the C^2 term (E5), eps2 = -alpha4'/(16 (GM)^6) = -4 alpha4'/r_g^6
eps1_c, eps2_c = Fr(-16), Fr(-1, 16) * 64                        # eps_i * r_g^6 per unit alpha4, alpha4'
check("E10b eps2 = -4 alpha4'/r_g^6 = eps1-coefficient/4; Love: k2^E = (16128/25) a4, k2^B = -(6912/25) a4 + (1536/5) a4' (per r_g^6)",
      eps2_c == -4 and eps2_c * 4 == eps1_c and Fr(-1008, 25) * eps1_c == Fr(16128, 25)
      and Fr(432, 25) * eps1_c == Fr(-6912, 25) and Fr(-384, 5) * eps2_c == Fr(1536, 5)
      and Fr(-384, 5) * Fr(-1, 4) == Fr(96, 5))                  # = (96/5) xi2/(GM)^6 with xi2 = alpha4'/4

# forward positivity fixes the sign of the quartic term: M = 8 pi G alpha4 * sum over pairings (F_a.F_b)^2 (F_c.F_d)^2
mp.dps = 30


def pol(nvec, h):
    """helicity h = +-1 polarisation vector for a photon moving along unit vector nvec (in the x-z plane)."""
    e1 = [nvec[2], 0, -nvec[0]]
    e2 = [0, 1, 0]                                           # e1 x e2 = nvec
    return [0] + [(e1[i] + h * mpc(0, 1) * e2[i]) / sqrt(2) for i in range(3)]


def Fdot(ka, ea, kb, eb):
    return 2 * (dot(ka, kb) * dot(ea, eb) - dot(ka, eb) * dot(kb, ea))


conj = lambda v: [mp.conj(c) for c in v]
neg_ = lambda v: [-c for c in v]
Ek = mpf(1)
worstM = mpf(0)
for ang_ in (mpf(0), mpf("0.6"), mpf("1.9")):
    n1, n2 = [0, 0, 1], [0, 0, -1]
    n3_, n4_ = [mp.sin(ang_), 0, mp.cos(ang_)], [-mp.sin(ang_), 0, -mp.cos(ang_)]
    k1, k2 = [Ek] + [Ek * c for c in n1], [Ek] + [Ek * c for c in n2]
    k3o, k4o = [Ek] + [Ek * c for c in n3_], [Ek] + [Ek * c for c in n4_]
    legs = [(k1, pol(n1, +1)), (k2, pol(n2, -1)), (neg_(k3o), conj(pol(n3_, +1))), (neg_(k4o), conj(pol(n4_, -1)))]
    tot = sum(Fdot(*legs[a], *legs[b]) ** 2 * Fdot(*legs[c], *legs[d]) ** 2 for (a, b, c, d) in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)))
    # outgoing (+,-) = incoming labels (3^-, 4^+): expected <23>^4 [14]^4 with |.| = (2 k1.k4_in)^4 = (2 k2.k3_in)^4
    t14 = 2 * dot(k1, legs[3][0])
    worstM = max(worstM, abs(abs(tot) - t14 ** 4))
    if ang_ == 0:
        fwd = tot
check("E11 (Riem^2)^2 contact term: |M(+- -> +-)| = 8piG alpha4 (2 k1.k4)^4; forward value = +8piG alpha4 s^4 > 0",
      worstM < mpf(10) ** -24 and abs(fwd - (4 * Ek * Ek) ** 4) < mpf(10) ** -24, "so g4 = 8piG alpha4 >= 0  <=>  alpha4 >= 0")

# Drummond-Hathrell light cone k^2 = 8 beta R_{mu a nu b} k^mu k^nu a^a a^b on Schwarzschild, tangential photon
Ms = Mb.subs(sch).doit().applyfunc(sp.simplify)
ix = {p_: i for i, p_ in enumerate(pairs)}
K_r = sp.simplify(-Ms[ix[(0, 1)], ix[(0, 1)]] + Ms[ix[(1, 3)], ix[(1, 3)]])       # polarisation along r
K_th = sp.simplify(-Ms[ix[(0, 2)], ix[(0, 2)]] + Ms[ix[(2, 3)], ix[(2, 3)]])      # polarisation along theta
K_rad = sp.simplify(-Ms[ix[(0, 2)], ix[(0, 2)]] + Ms[ix[(1, 2)], ix[(1, 2)]])     # radial photon, pol theta
check("E12 R_{k a k a}/omega^2 = -+ 3 r_g/(2 r^3) for the two polarisations of a tangential photon; 0 for a radial one",
      K_r == -3 * rg / (2 * r ** 3) and K_th == 3 * rg / (2 * r ** 3) and K_rad == 0)
c_dh = Fr(-2, 720)                                          # Drummond-Hathrell c in units alpha/(pi m^2)
check("E13 QED: |delta v| = 12 |c| G M/(m^2 r^3) = alpha G M/(30 pi m^2 r^3);  beta_QED = -alpha/(360 pi m^2)",
      12 * abs(c_dh) == Fr(1, 30) and c_dh == Fr(-1, 360))
xr, bimp, Mm = sp.symbols("x b M", positive=True)
ray = sp.integrate(-3 * Mm * bimp ** 2 / (xr ** 2 + bimp ** 2) ** sp.Rational(5, 2), (xr, -sp.oo, sp.oo))
check("E14 weak-field ray at impact parameter b: int R_{k a k a} dl = -+ 4 G M/b^2  =>  delay split 32 |beta| G M/b^2",
      sp.simplify(ray + 4 * Mm / bimp ** 2) == 0)

# ----------------------------------------------------------------------------------------------
bad = [n for n, ok in RESULTS if not ok]
print("\n%d checks, %d failed" % (len(RESULTS), len(bad)))
if bad:
    for n in bad:
        print("  FAILED:", n)
    sys.exit(1)
print("ALL CHECKS PASSED")
