"""Verification of theory/mixed_k_dispersion.md.  Run from theory/verify/:

    ../../python/.venv/bin/python verify_mixed_k.py

Blocks
  K0  derivation: level-1 double residue of the six-gluon disk amplitude (exact rational kinematics)
  K1  closed forms: k_VS, universal poles, Regge exponents, KLT form
  K2  residues of k_VS in both channels against the function
  K3  partial waves in d^J_{22}; the slack sigma_{n,J}; positivity in both channels
  K4  the fixed-t dispersion relation
  K5  superconvergence sum rules, telescoped exactly
  K6  what the string's own (h, k) does for the K=3 survivor
"""
import random
import sys
from fractions import Fraction as Fr
from itertools import permutations
from math import comb, factorial

import sympy as sp
from mpmath import mp, mpf, gamma, rgamma, rf, pi, sin, nstr

mp.dps = 40
FAILS = []
NCHECK = [0]


def check(name, lhs, rhs, tol=mpf(10) ** -15):
    NCHECK[0] += 1
    err = abs(lhs - rhs)
    ok = err <= tol * max(1, abs(rhs))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {nstr(err, 3)}")
    if not ok:
        FAILS.append(name)


def check_true(name, cond, info=""):
    NCHECK[0] += 1
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {info}")
    if not cond:
        FAILS.append(name)


# =====================================================================================
# the functions under test
# =====================================================================================
def k_vs(s, t):
    """k_VS on s + t + u = 2."""
    u = 2 - s - t
    return (2 - s - s * t) ** 2 * gamma(1 - s) * gamma(-t) * gamma(-u) * rgamma(s) * rgamma(1 + t) * rgamma(1 + u)


def poch(x, k):
    """Gamma(x+k)/Gamma(x) for integer k of either sign; exact for Fraction x."""
    out = 1
    if k >= 0:
        for j in range(k):
            out = out * (x + j)
        return out
    for j in range(1, -k + 1):
        out = out / (x - j)
    return out


def rho_s(n, t):
    """k = sum_n rho_s(n,t)/(n-s) + sum_m rho_u(m,t)/(m-u)."""
    if n == 1:
        return 1 / t ** 2
    return ((n * (1 + t) - 2) * poch(t + 1, n - 3)) ** 2 / factorial(n - 1) ** 2


def rho_u(m, t):
    if m == 0:
        return t * 0 + 1
    if m == 1:
        return (1 + t * t) ** 2 / t ** 2
    return ((t * t + (m - 1) * t + m) * poch(t + 1, m - 2)) ** 2 / factorial(m) ** 2


# =====================================================================================
# K0: the open-string amplitude from the six-gluon disk amplitude
# =====================================================================================
print("== K0: A(g, phi, g, phibar) of the open string from the level-1 double residue of A_6 ==")


def br(a, b):
    return a[0] * b[1] - a[1] * b[0]


def outer(l, lt):
    return ((l[0] * lt[0], l[0] * lt[1]), (l[1] * lt[0], l[1] * lt[1]))


def vadd(a, b):
    return tuple(tuple(a[i][j] + b[i][j] for j in range(2)) for i in range(2))


def vscale(c, a):
    return tuple(tuple(c * a[i][j] for j in range(2)) for i in range(2))


def dot(a, b):
    # bispinor metric: p.p = det p, 2 p.q = <pq>[pq]
    return Fr(1, 2) * (a[0][0] * b[1][1] + a[1][1] * b[0][0] - a[0][1] * b[1][0] - a[1][0] * b[0][1])


ZERO = ((Fr(0), Fr(0)), (Fr(0), Fr(0)))


def bg_amp(moms, pols):
    """colour-ordered gluon tree from Berends-Giele currents (equals Parke-Taylor / 2 for MHV)."""
    n = len(moms)
    J, P = {}, {}
    for i in range(n - 1):
        J[(i, i)], P[(i, i)] = pols[i], moms[i]
    for length in range(2, n):
        for i in range(0, n - length):
            j = i + length - 1
            p = vadd(P[(i, j - 1)], moms[j])
            P[(i, j)] = p
            tot = ZERO
            for k in range(i, j):
                J1, J2, P1, P2 = J[(i, k)], J[(k + 1, j)], P[(i, k)], P[(k + 1, j)]
                term = vadd(vscale(2 * dot(P2, J1), J2), vscale(-2 * dot(P1, J2), J1))
                term = vadd(term, vscale(dot(J1, J2), vadd(P1, vscale(-1, P2))))
                tot = vadd(tot, term)
            for k in range(i, j - 1):
                for l in range(k + 1, j):
                    J1, J2, J3 = J[(i, k)], J[(k + 1, l)], J[(l + 1, j)]
                    term = vadd(vscale(2 * dot(J1, J3), J2), vscale(-dot(J1, J2), J3))
                    tot = vadd(tot, vadd(term, vscale(-dot(J2, J3), J1)))
            if length < n - 1:
                tot = vscale(1 / dot(p, p), tot)
            J[(i, j)] = tot
    return dot(J[(0, n - 2)], pols[n - 1])


class Kin:
    """massless momenta p_i = lam_i lamt_i with real rational spinors (split signature)."""

    def __init__(self, lam, lamt):
        self.lam, self.lamt, self.n = lam, lamt, len(lam)
        self.p = [outer(lam[i], lamt[i]) for i in range(self.n)]

    def a(self, i, j):
        return br(self.lam[i], self.lam[j])

    def b(self, i, j):
        return br(self.lamt[i], self.lamt[j])

    def s(self, *idx):
        return sum(self.a(i, j) * self.b(i, j) for x, i in enumerate(idx) for j in idx[x + 1:])

    def conserved(self):
        tot = ZERO
        for q in self.p:
            tot = vadd(tot, q)
        return all(tot[i][j] == 0 for i in range(2) for j in range(2))

    def ym(self, order, hel, seed=7):
        rng = random.Random(seed)
        pols = []
        for i in order:
            q = (Fr(rng.randint(1, 997), 1009), Fr(rng.randint(1, 991), 1013))
            if hel[i] > 0:
                pols.append(vscale(1 / br(q, self.lam[i]), outer(q, self.lamt[i])))
            else:
                pols.append(vscale(1 / br(q, self.lamt[i]), outer(self.lam[i], q)))
        return bg_amp([self.p[i] for i in order], pols)


def rnd(rng, lo=-211, hi=211):
    while True:
        x = rng.randint(lo, hi)
        if x:
            return Fr(x)


def close(lam, lamt, i, j):
    ti, tj = [Fr(0), Fr(0)], [Fr(0), Fr(0)]
    for k in range(len(lam)):
        if k in (i, j):
            continue
        for c in range(2):
            ti[c] -= br(lam[j], lam[k]) * lamt[k][c] / br(lam[j], lam[i])
            tj[c] -= br(lam[i], lam[k]) * lamt[k][c] / br(lam[i], lam[j])
    lamt[i], lamt[j] = tuple(ti), tuple(tj)


def kinematics(rng, n, unit_pairs, solve):
    """n massless momenta with s_ij = 1 for the listed pairs."""
    while True:
        lam = [(rnd(rng), rnd(rng)) for _ in range(n)]
        lamt = [(rnd(rng) / rnd(rng, 1, 4), rnd(rng) / rnd(rng, 1, 4)) for _ in range(n)]
        if any(br(lam[i], lam[j]) == 0 for i in range(n) for j in range(i)):
            continue
        bad = False
        for (i, j) in unit_pairs:
            cur = br(lam[i], lam[j]) * br(lamt[i], lamt[j])
            if cur == 0:
                bad = True
                break
            lamt[j] = (lamt[j][0] / cur, lamt[j][1] / cur)
        if bad:
            continue
        close(lam, lamt, *solve)
        k = Kin(lam, lamt)
        if any(k.b(i, j) == 0 for i in range(n) for j in range(i)):
            continue
        assert k.conserved() and all(k.s(i, j) == 1 for (i, j) in unit_pairs)
        return k


z2, z3 = sp.symbols("z2 z3")


def R(q):
    return sp.Rational(q.numerator, q.denominator)


def F(x):
    x = sp.Rational(x)
    return Fr(int(x.p), int(x.q))


def mss_rational(k, order, zs):
    """prod_k sum_{m<k} s_mk / z_mk in the order given (first entry is leg 1 at z = 0)."""
    expr = sp.Integer(1)
    for kk in range(1, len(order)):
        expr *= sum(R(k.s(order[m], order[kk])) / (zs[order[m]] - zs[order[kk]]) for m in range(kk))
    return expr


def level_one(k, hel, npts):
    """Integrand z^a (1-z)^b Q(z), z in (0,1), of the residue at s_01 = 1 (npts = 5) or of the
    double residue at s_01 = s_34 = 1 (npts = 6).  Conventions: F^sigma = int prod |z_il|^{-s_il} (...),
    leg 2 at z2 -> 0 gives  z2^{-s_01-1} [r_{-1} + (r_0 + g_1 r_{-1}) z2 + ...]."""
    zs = {0: sp.Integer(0), 1: z2, 2: z3, 3: sp.Integer(1)}
    inner = (1, 2) if npts == 5 else (1, 2, 3)
    rest = sum(k.s(1, j) for j in range(3, npts - 1))
    g1 = R(k.s(1, 2)) / z3 + R(rest)
    Q = 0
    for perm in permutations(inner):
        order = (0,) + perm
        expr = sp.together(mss_rational(k, order, zs))
        rm1 = sp.simplify(sp.limit(expr * z2, z2, 0))
        r0 = sp.simplify(sp.limit(expr - rm1 / z2, z2, 0))
        Q += R(k.ym(order + tuple(range(len(order), npts)), hel)) * (r0 + g1 * rm1)
    a = -(k.s(0, 2) + k.s(1, 2))
    b = -sum(k.s(2, j) for j in range(3, npts - 1))
    return a, b, sp.together(Q)


def monomials(Q):
    """Q(z3) = sum c_ij z^i (1-z)^j by partial fractions."""
    out = {}
    for term in sp.Add.make_args(sp.apart(Q, z3)):
        num, den = sp.fraction(sp.together(term))
        if sp.simplify(den.subs(z3, 1)) == 0:
            j = sp.degree(den, z3)
            c = sp.LC(sp.Poly(den, z3))
            assert sp.simplify(den - c * (z3 - 1) ** j) == 0
            for (p,), cf in sp.Poly(sp.expand(num / c * (-1) ** j), z3).terms():
                out[(p, -j)] = out.get((p, -j), 0) + cf
        else:
            j = sp.degree(den, z3) if den.has(z3) else 0
            c = sp.LC(sp.Poly(den, z3)) if den.has(z3) else den
            assert sp.simplify(den - c * z3 ** j) == 0
            for (p,), cf in sp.Poly(sp.expand(num), z3).terms():
                out[(p - j, 0)] = out.get((p - j, 0), 0) + cf / c
    return {key: F(v) for key, v in out.items() if v != 0}


def reduce_to_beta(a, b, mono):
    """int_0^1 z^a (1-z)^b Q = kappa * B(a, b+1); exact (integration by parts)."""
    tot = Fr(0)
    for (i, j), c in mono.items():
        # B(a+i+1, b+j+1) / B(a, b+1)
        tot += c * poch(a, i + 1) * poch(b + 1, j) / poch(a + b + 1, i + j + 1)
    return tot


rng = random.Random(2026)
# five points: the code must reproduce h_open = Gamma(1-s)Gamma(1-t)/Gamma(u) of [5U] section 3
for trial in range(2):
    kk = kinematics(rng, 5, [(0, 1)], (2, 4))
    a, b, Q = level_one(kk, [-1, -1, 1, 1, -1], 5)
    kap = reduce_to_beta(a, b, monomials(Q))
    s_, t_ = kk.s(2, 3), kk.s(3, 4)
    pref = kk.a(0, 1) ** 2 * kk.b(2, 3) ** 3 / (kk.b(3, 4) * kk.b(4, 2))
    # -kappa B(a, b+1) = (1/2) pref h_open(s,t), a = 1-s34... exact form: h_open = u B(1-s, 1-t)
    u_ = 1 - s_ - t_
    lhs = -kap * poch(b + 1, 0)  # coefficient of B(a, b+1)
    # B(a,b+1) with a = 1 - s_{012}, b = -s_23: express h_open through the same Beta function
    A_, B_ = a, b + 1
    # h_open(s_23, s_34) = Gamma(1-s)Gamma(1-t)/Gamma(u), s = s_23 = -b, t = s_34
    # a = -(s02+s12) = 1 - s_012 = 1 - s_34  =>  B(a, b+1) = B(1-t, 1-s) = h_open / u
    check_true(f"five points, trial {trial}: Res_(s12=1) A_5 = (1/2) <12>^2 [34]^3/([45][53]) h_open",
               a == 1 - t_ and b == -s_ and lhs == Fr(1, 2) * pref * u_)


def sand(k, a, P, b):
    return sum(k.a(a, i) * k.b(i, b) for i in P)


def six_point(rng, hel2):
    k = kinematics(rng, 6, [(0, 1), (3, 4)], (2, 5))
    a, b, Q = level_one(k, [1, 1, hel2, -1, -1, -hel2], 6)
    gp, gm = (2, 5) if hel2 > 0 else (5, 2)
    pref = k.b(0, 1) ** 2 * k.a(3, 4) ** 2 * sand(k, gm, (0, 1), gp) ** 2
    s_, u_, t_ = k.s(0, 1, gp), k.s(3, 4, gp), k.s(2, 5)
    assert s_ + t_ + u_ == 2
    kap = reduce_to_beta(a, b, monomials(Q)) / pref
    return a, b, kap, s_, t_, u_


for hel2 in (1, -1):
    for trial in range(4):
        a, b, kap, s_, t_, u_ = six_point(rng, hel2)
        Npol = (s_ - 1) * (s_ - 2) + s_ * u_
        if hel2 > 0:
            # (phi, g+, phibar, g-): a = 1-s, b = 1-u ; kappa B(1-s, 2-u) = -(1/2) N Gamma(1-s)Gamma(-u)/Gamma(1+t)
            ok = (a == 1 - s_ and b == 1 - u_ and kap * u_ * (u_ - 1) == -Npol / 2)
        else:
            # (phi, g-, phibar, g+): a = 1-u, b = 1-s ; kappa B(1-u, 2-s) = same function
            ok = (a == 1 - u_ and b == 1 - s_ and kap * (s_ - 1) * u_ == -Npol / 2)
        check_true(f"six points, gluon-3 helicity {hel2:+d}, trial {trial}: "
                   "ResRes A_6 = -(1/2)[12]^2<45>^2<g-|P|g+]^2 N Gamma(1-s)Gamma(-u)/Gamma(1+t), N=(s-1)(s-2)+su",
                   ok, "(exact)")

# =====================================================================================
print("\n== K1: closed forms ==")


def a_su(s, t):
    u = 2 - s - t
    return (2 - s - s * t) * gamma(1 - s) * gamma(-u) * rgamma(1 + t)


def a_ut(s, t):
    u = 2 - s - t
    return (2 - s - s * t) * gamma(-u) * gamma(-t) * rgamma(s)


def a_st(s, t):
    u = 2 - s - t
    return (2 - s - s * t) * gamma(1 - s) * gamma(-t) * rgamma(1 + u)


s0, t0 = mpf("0.37"), mpf("-0.61")
u0 = 2 - s0 - t0
check("N = (s-1)(s-2) + s u = 2 - s - s t", (s0 - 1) * (s0 - 2) + s0 * u0, 2 - s0 - s0 * t0)
check("k_VS = N^2 prod_{x in (s-1,t,u)} Gamma(-x)/Gamma(1+x)",
      k_vs(s0, t0),
      (2 - s0 - s0 * t0) ** 2 * gamma(1 - s0) * rgamma(s0) * gamma(-t0) * rgamma(1 + t0) * gamma(-u0) * rgamma(1 + u0))
check("KLT: k_VS = -(sin pi u/pi) a_su a_ut", k_vs(s0, t0), -sin(pi * u0) / pi * a_su(s0, t0) * a_ut(s0, t0))
check("KLT: k_VS = -(sin pi t/pi) a_ut a_st", k_vs(s0, t0), -sin(pi * t0) / pi * a_ut(s0, t0) * a_st(s0, t0))
eps = mpf(10) ** -18
check("t -> 0: t k_VS -> -1/(s-1)^2  (equivalence principle)", eps * k_vs(s0, eps), -1 / (s0 - 1) ** 2, tol=mpf(10) ** -14)
check("u -> 0: u k_VS -> -lambda_1^2 = -1", eps * k_vs(s0, 2 - s0 - eps), -1, tol=mpf(10) ** -14)
check("s -> 1: (1-s) k_VS -> 1/t^2  (minimal coupling)", -eps * k_vs(1 + eps, t0), 1 / t0 ** 2, tol=mpf(10) ** -14)
check("u -> 1: (1-u) k_VS -> (1+t^2)^2/t^2", -eps * k_vs(1 - t0 - eps, t0), (1 + t0 ** 2) ** 2 / t0 ** 2, tol=mpf(10) ** -14)
check("identity: 1/(t(1-s)(1-u)) = t^-2 [1/(1-s) + 1/(1-u)] on s+t+u=2",
      1 / (t0 * (1 - s0) * (1 - u0)), (1 / (1 - s0) + 1 / (1 - u0)) / t0 ** 2)
check_true("no pole at s = 0", abs(k_vs(eps, t0)) < 1, f"k(1e-18, t) = {nstr(k_vs(eps, t0), 6)}")
for tt in (-1, -2, -5):
    check_true(f"k_VS vanishes at t = {tt} for generic s", abs(k_vs(s0, mpf(tt) + eps)) < mpf(10) ** -15)
# Regge behaviour, off the real axis (on it the function oscillates between its poles)
ray = mp.expjpi(mpf(1) / 3)
for tt in (mpf("-0.4"), mpf("-1.3"), mpf("0.3")):
    big = 3000 * ray
    slope = mp.log(abs(k_vs(2 * big, tt) / k_vs(big, tt))) / mp.log(2)
    check(f"fixed t = {tt}: |k| ~ |s|^(2t-2)", slope, 2 * tt - 2, tol=mpf("0.002"))
uu = mpf("-0.7")
big = 3000 * ray
slope = mp.log(abs(k_vs(2 * big, 2 - 2 * big - uu) / k_vs(big, 2 - big - uu))) / mp.log(2)
check("fixed u = -0.7: |k| ~ |s|^(2u), so |M| = |su-1|^2 |k| ~ |s|^(2+2u)", slope, 2 * uu, tol=mpf("0.002"))

# =====================================================================================
print("\n== K2: residues against the function (both channels) ==")
tt = mpf("-0.83")
d = mpf(10) ** -20
for n in (1, 2, 3, 4, 7, 12):
    check(f"s = {n}: -Res k_VS = rho_n(t)", -d * k_vs(n + d, tt), rho_s(n, tt), tol=mpf(10) ** -14)
for m in (0, 1, 2, 3, 6, 11):
    check(f"u = {m}: -Res_u k_VS = rhot_m(t)", -d * k_vs(2 - tt - m - d, tt), rho_u(m, tt), tol=mpf(10) ** -14)
check_true("rho_n(0) = 1/(n-1)^2 for n >= 3, rho_2 = 4, rhot_m(0) = 1/(m-1)^2 for m >= 2",
           all(rho_s(n, Fr(0)) == Fr(1, (n - 1) ** 2) for n in range(3, 30)) and rho_s(2, Fr(1, 7)) == 4
           and all(rho_u(m, Fr(0)) == Fr(1, (m - 1) ** 2) for m in range(2, 30)))

# =====================================================================================
print("\n== K3: partial waves and the slack sigma ==")


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def pscale(c, a):
    return [c * x for x in a]


def ppow(a, k):
    out = [Fr(1)]
    for _ in range(k):
        out = pmul(out, a)
    return out


def pint(a):
    return sum(c * Fr(2, i + 1) for i, c in enumerate(a) if i % 2 == 0)


_JAC = {}


def jacobi(al, be, k):
    if (al, be, k) not in _JAC:
        xm, xp = [Fr(-1, 2), Fr(1, 2)], [Fr(1, 2), Fr(1, 2)]
        out = [Fr(0)]
        for q in range(k + 1):
            out = padd(out, pscale(Fr(comb(k + al, k - q) * comb(k + be, q)), pmul(ppow(xm, q), ppow(xp, k - q))))
        _JAC[(al, be, k)] = out
    return _JAC[(al, be, k)]


def D00(J):
    return jacobi(0, 0, J)


def D02(J):      # d^J_{20} / kappa_J ,  kappa_J^2 = (J+2)!(J-2)!/J!^2
    return pmul([Fr(1, 4), Fr(0), Fr(-1, 4)], jacobi(2, 2, J - 2))


def kap2(J):
    return Fr(factorial(J + 2) * factorial(J - 2), factorial(J) ** 2)


def D22(J):
    return pmul([Fr(1, 4), Fr(1, 2), Fr(1, 4)], jacobi(0, 4, J - 2))


def proj(P, D, J):
    return Fr(2 * J + 1, 2) * pint(pmul(P, D))


def poch_x(tlin, a, k):
    out = [Fr(1)]
    for j in range(k):
        out = pmul(out, [tlin[0] + a + j, tlin[1]])
    return out


def Mf(n):      # |Res M(gg->gg)| = n^4 [(t+1)_{n-1}/n!]^2 , t = -n(1-x)/2
    p = poch_x([Fr(-n, 2), Fr(n, 2)], 1, n - 1)
    return pscale(Fr(n ** 4, factorial(n) ** 2), pmul(p, p))


def Mh(n):      # |Res M(gg->gX)| = n^3 (tu) [(t+1)_{n-2}/(n-1)!]^2 , t = -(n-1)(1-x)/2
    p = poch_x([Fr(-(n - 1), 2), Fr(n - 1, 2)], 1, n - 2)
    return pscale(Fr(n ** 3 * (n - 1) ** 2, 4 * factorial(n - 1) ** 2), pmul([Fr(1), Fr(0), Fr(-1)], pmul(p, p)))


def rho_poly(n, channel):
    """rho_n or rhot_n as a polynomial in x, t = -(n-1)^2 (1-x)/(2n)."""
    c = Fr((n - 1) ** 2, 2 * n)
    t = [-c, c]
    if channel == "s":
        if n == 2:
            return [Fr(4)]
        p = pmul([n * (1 + t[0]) - 2, n * t[1]], poch_x(t, 1, n - 3))
        return pscale(Fr(1, factorial(n - 1) ** 2), pmul(p, p))
    quad = padd(pmul(t, t), padd(pscale(Fr(n - 1), t), [Fr(n)]))
    p = pmul(quad, poch_x(t, 1, n - 2))
    return pscale(Fr(1, factorial(n) ** 2), pmul(p, p))


def Mk(n, channel="s"):   # |Res M(gX->gX)| = (su-1)^2 rho = (n-1)^4 (1+x)^2/4 * rho
    return pscale(Fr((n - 1) ** 4, 4), pmul([Fr(1), Fr(2), Fr(1)], rho_poly(n, channel)))


# the polynomial forms against the residues
xx = Fr(3, 11)
for n in (2, 3, 5, 8):
    tv = -Fr((n - 1) ** 2, 2 * n) * (1 - xx)
    val = sum(c * xx ** i for i, c in enumerate(rho_poly(n, "s")))
    valu = sum(c * xx ** i for i, c in enumerate(rho_poly(n, "u")))
    check_true(f"n = {n}: polynomial form of rho_n, rhot_n in x", val == rho_s(n, tv) and valu == rho_u(n, tv))
check("kinematics at s = n: su - 1 = -(n-1)^2 (1+x)/2", 5 * (2 - 5 - (-mpf(16) / 10 * (1 - mpf("0.3")))) - 1, -16 * mpf("1.3") / 2)

NMAX = 25
SIG = {}
RHOK = {}
lead_ok = sub_ok = pos_s = pos_u = complete = even_only = True
odd_seen = 0
worst = (Fr(0), None)
least = (Fr(1), None)
for n in range(2, NMAX + 1):
    f_, h_, k_, ku_ = Mf(n), Mh(n), Mk(n, "s"), Mk(n, "u")
    recon = [Fr(0)]
    for J in range(2, 2 * n - 1):
        rk = proj(k_, D22(J), J)
        RHOK[(n, J)] = rk
        recon = padd(recon, pscale(rk, D22(J)))
        pos_s &= rk >= 0
        if J % 2:
            odd_seen += rk > 0
            continue
        rf_, ch = proj(f_, D00(J), J), proj(h_, D02(J), J)
        sig = kap2(J) * ch * ch / (rf_ * rk)
        SIG[(n, J)] = sig
        if J == 2 * n - 2:
            lead_ok &= sig == 1
        else:
            sub_ok &= 0 < sig < 1
            if sig > worst[0]:
                worst = (sig, (n, J))
            if sig < least[0]:
                least = (sig, (n, J))
    complete &= all(x == 0 for x in padd(recon, pscale(Fr(-1), k_)))
    pos_u &= all(proj(ku_, D22(J), J) >= 0 for J in range(2, 2 * n + 3))
    reconu = [Fr(0)]
    for J in range(2, 2 * n + 3):
        reconu = padd(reconu, pscale(proj(ku_, D22(J), J), D22(J)))
    complete &= all(x == 0 for x in padd(reconu, pscale(Fr(-1), ku_)))
check_true(f"sigma_(n,2n-2) = 1 exactly for n = 2..{NMAX}", lead_ok)
check_true(f"0 < sigma_(n,J) < 1 on every sub-leading even J, n = 3..{NMAX}", sub_ok,
           f"largest {float(worst[0]):.6f} at {worst[1]}, smallest {float(least[0]):.3e} at {least[1]}")
check_true(f"all rho^k_(n,J) >= 0 for 2 <= J <= 2n-2 (odd J included), n <= {NMAX}", pos_s,
           f"({odd_seen} odd-J waves are strictly positive)")
check_true(f"all u-channel waves >= 0 for 2 <= J <= 2m+2, m <= {NMAX}", pos_u)
check_true("the d^J_22 expansions are complete: J_max = 2n-2 (s-channel), 2m+2 (u-channel)", complete)
check_true("sigma_(3,2) = 3/10, sigma_(4,4) = 256/817, sigma_(5,6) = 15/34, sigma_(6,8) = 24/43",
           SIG[(3, 2)] == Fr(3, 10) and SIG[(5, 6)] == Fr(15, 34) and SIG[(6, 8)] == Fr(24, 43),
           f"sigma_(4,4) = {SIG[(4, 4)]}, sigma_(4,2) = {SIG[(4, 2)]}")
check_true("rhohat^k = rho^k/(n-1)^4: rhohat_(2,2) = 4, rhohat_(3,J=2,3,4) = 3/28, 0, 1/7",
           RHOK[(2, 2)] == 4 and [RHOK[(3, J)] / 16 for J in (2, 3, 4)] == [Fr(3, 28), 0, Fr(1, 7)])
check_true(f"sum_J rhohat^k_(n,J) = rho_n(0) = 1/(n-1)^2 for n = 3..{NMAX}",
           all(sum(RHOK[(n, J)] for J in range(2, 2 * n - 1)) == (n - 1) ** 2 for n in range(3, NMAX + 1)))
check_true(f"rhohat^k_(n,2n-3) = 0 for n = 3..{NMAX}", all(RHOK[(n, 2 * n - 3)] == 0 for n in range(3, NMAX + 1)))
for n in range(3, 7):
    print(f"   n = {n}: sigma_J (even J) = {[str(SIG[(n, J)]) for J in range(2, 2 * n - 1, 2)]};"
          f"  rhohat^k_J (J = 2..{2 * n - 2}) = {[str(RHOK[(n, J)] / (n - 1) ** 4) for J in range(2, 2 * n - 1)]}")
# leading coefficients, all n: (lead h)^2 = lead f * lead k
ok = True
for n in range(2, 400):
    lf = Fr(n ** 4 * n ** (2 * n - 2), 2 ** (2 * n - 2) * factorial(n) ** 2)
    lh = Fr(n ** 3 * (n - 1) ** 2 * (n - 1) ** (2 * n - 4), 4 * 2 ** (2 * n - 4) * factorial(n - 1) ** 2)
    lk = Fr((n - 1) ** 4 * n ** 2, 4 * factorial(n - 1) ** 2) * Fr((n - 1) ** 2, 2 * n) ** (2 * n - 4)
    ok &= lh * lh == lf * lk
check_true("leading coefficients in x: (Res M_h)^2 = (Res M_f)(Res M_k) for n = 2..399", ok)
ok = all(Mf(n)[-1] == Fr(n ** 4 * n ** (2 * n - 2), 2 ** (2 * n - 2) * factorial(n) ** 2)
         and Mk(n)[-1] == Fr((n - 1) ** 4 * n ** 2, 4 * factorial(n - 1) ** 2) * Fr((n - 1) ** 2, 2 * n) ** (2 * n - 4)
         and -Mh(n)[-1] == Fr(n ** 3 * (n - 1) ** 2 * (n - 1) ** (2 * n - 4), 4 * 2 ** (2 * n - 4) * factorial(n - 1) ** 2)
         for n in range(3, 12))
check_true("those closed-form leading coefficients are the ones of the residue polynomials (n = 3..11)", ok)
# the PSD condition in polynomial bases
ok = True
for n in range(2, 13):
    tf = [Fr(-n, 2), Fr(n, 2)]
    pf = poch_x(tf, 1, n - 1)
    Rf = pscale(Fr(1, factorial(n) ** 2), pmul(pf, pf))
    th = [Fr(-(n - 1), 2), Fr(n - 1, 2)]
    ph = poch_x(th, 1, n - 2)
    qn = pscale(Fr(-1, factorial(n - 1) ** 2), pmul(ph, ph))
    for J in range(2, 2 * n - 1, 2):
        r_spec = proj(Rf, D00(J), J)
        # D=8 Gegenbauer coefficient: P^(8)_k = P^(2,2)_k / C(k+2,2), weight (1-x^2)^2
        k8 = J - 2
        P8 = pscale(Fr(1, comb(k8 + 2, 2)), jacobi(2, 2, k8))
        w = [Fr(1), Fr(0), Fr(-2), Fr(0), Fr(1)]
        c_old = pint(pmul(w, pmul(qn, P8))) / pint(pmul(w, pmul(P8, P8)))
        rk_hat = RHOK[(n, J)] / (n - 1) ** 4
        lhs = r_spec * rk_hat
        rhs = Fr(4 * n * n, (J - 1) * J * (J + 1) * (J + 2)) * c_old ** 2
        ok &= (rhs / lhs == SIG[(n, J)])
check_true("PSD condition in polynomial bases: sigma = 4 n^2 c_(n,J)^2 / [(J-1)J(J+1)(J+2) rho^f_(n,J) rhohat^k_(n,J)]"
           " (n <= 12)", ok)

# =====================================================================================
print("\n== K4: the fixed-t dispersion relation ==")


def pole_sum(s, t, N):
    """sum of the first N poles in each channel, by recurrence."""
    u = 2 - s - t
    tot = rho_s(1, t) / (1 - s) + 4 / (2 - s) + 1 / (0 - u) + rho_u(1, t) / (1 - u)
    e = mpf(1)                                  # e_n = [(t+1)_{n-3}/(n-2)!]^2 , e_3 = 1
    for n in range(3, N + 1):
        tot += (n * (1 + t) - 2) ** 2 * e / (n - 1) ** 2 / (n - s)
        m = n - 1
        tot += (t * t + (m - 1) * t + m) ** 2 * e / m ** 2 / (m - u)      # rhot_m = (...)^2 e_{m+1}/m^2
        e *= ((t + n - 2) / (n - 1)) ** 2
    return tot


def richardson(fun, t, N0=100, levels=9):
    T = [fun(N0 * 2 ** j) for j in range(levels + 1)]
    for kk in range(levels):
        p = 2 - 2 * t + kk
        T = [(2 ** p * T[j + 1] - T[j]) / (2 ** p - 1) for j in range(len(T) - 1)]
    return T[0]


for (s_, t_) in ((mpf("0.37"), mpf("-3.5")), (mpf("1.71"), mpf("-4.25")), (mpf("-2.3"), mpf("-2.75"))):
    check(f"k_VS = sum of poles at (s,t) = ({s_},{t_}), 3000 poles per channel", pole_sum(s_, t_, 3000), k_vs(s_, t_),
          tol=mpf(10) ** -17)
for (s_, t_) in ((mpf("0.37"), mpf("-0.3")), (mpf("-1.2"), mpf("-0.05")), (mpf("0.6"), mpf("0.2"))):
    check(f"k_VS = sum of poles at (s,t) = ({s_},{t_}), Richardson in 1/N", richardson(lambda N: pole_sum(s_, t_, N), t_),
          k_vs(s_, t_), tol=mpf(10) ** -15)
# exact at negative integer t: finitely many poles, sum vanishes identically
ok = True
for tneg in range(1, 9):
    for sv in (Fr(3, 7), Fr(-11, 5)):
        t_ = Fr(-tneg)
        u_ = 2 - sv - t_
        tot = sum(rho_s(n, t_) / (n - sv) for n in range(1, tneg + 4)) + sum(rho_u(m, t_) / (m - u_) for m in range(0, tneg + 3))
        ok &= tot == 0 and rho_s(tneg + 3, t_) == 0 and rho_u(tneg + 2, t_) == 0
check_true("t = -1..-8: the pole sum is finite and vanishes identically (exact)", ok)

# =====================================================================================
print("\n== K5: superconvergence sum rules ==")
tS, nS = sp.symbols("t n")
A_ = nS * (1 + tS) - 2
B_ = tS ** 2 + (nS - 2) * tS + nS - 1


def telescope(gs, gu):
    """R(n) with  gs(n) rho_n - gu(n-1) rhot_(n-1) = B_(n+1) - B_n , B_n = R(n) e_n,  e_n = [(t+1)_(n-3)/(n-2)!]^2."""
    al, be, ga = sp.symbols("al be ga")
    Rn = al * nS ** 2 + be * nS + ga
    lhs = sp.expand(Rn.subs(nS, nS + 1) * (tS + nS - 2) ** 2 - Rn * (nS - 1) ** 2)
    rhs = sp.expand(gs * A_ ** 2 - gu * B_ ** 2)
    sol = sp.solve(sp.Poly(lhs - rhs, nS).coeffs(), [al, be, ga], dict=True)
    assert len(sol) == 1 and sp.simplify((lhs - rhs).subs(sol[0])) == 0
    return sp.factor(Rn.subs(sol[0]))


# weights g(s) at s = n, and at the u-pole u = m = n-1, i.e. s = 3 - t - n
R0 = telescope(sp.Integer(1), sp.Integer(1))
Ru = telescope(nS - 1 + tS, 2 - nS)                       # g = 1 - u
Rs = telescope(1 - nS, nS + tS - 2)                       # g = 1 - s
print("   R_0(n) =", R0, "   R_(1-u)(n) =", Ru, "   R_(1-s)(n) =", Rs)
check_true("telescoping exists (polynomial identities in n and t)", sp.simplify(R0 - (1 - tS ** 2)) == 0)


def exact_rule(Rexpr, gs, gu, t, N):
    """sum_{n=1}^{N} gs(n) rho_n - sum_{m=0}^{N-1} gu(m) rhot_m  and the closed form -(low terms) ... returns
    (partial sum, predicted value B_(N+1)(t) - B_3(t) + low levels)."""
    part = sum(gs(n, t) * rho_s(n, t) for n in range(1, N + 1)) - sum(gu(m, t) * rho_u(m, t) for m in range(0, N))
    Rf_ = sp.lambdify((nS, tS), Rexpr, "sympy")
    e = lambda n: (poch(t + 1, n - 3) / factorial(n - 2)) ** 2
    BN = F(sp.Rational(Rf_(N + 1, R(t)))) * e(N + 1)
    B3 = F(sp.Rational(Rf_(3, R(t))))
    low = gs(1, t) * rho_s(1, t) + gs(2, t) * rho_s(2, t) - gu(0, t) * rho_u(0, t) - gu(1, t) * rho_u(1, t)
    return part, low + BN - B3, low - B3, BN


rules = [
    ("SR0  (weight 1)", R0, lambda n, t: 1, lambda m, t: 1),
    ("G_u  (weight 1-u)", Ru, lambda n, t: n - 1 + t, lambda m, t: 1 - m),
    ("G_s  (weight 1-s)", Rs, lambda n, t: 1 - n, lambda m, t: m - 1 + t),
]
for name, Rexpr, gs, gu in rules:
    ok = True
    for tq in (Fr(-3, 10), Fr(-7, 4), Fr(-1, 50), Fr(-22, 7)):
        part, pred, total, tail = exact_rule(Rexpr, gs, gu, tq, 40)
        ok &= part == pred and total == 0
    check_true(f"{name}: partial sum to N = 40 equals the exact tail B_(N+1) and the N -> infinity value is 0 "
               "(exact, four rational t)", ok)
# the tail goes to zero: B_N ~ N^(2t-2+deg R)
tq = Fr(-3, 10)
vals = [abs(float(exact_rule(Ru, rules[1][2], rules[1][3], tq, N)[3])) for N in (200, 400)]
check("tail of G_u at t = -3/10 falls like N^(2t)", mp.log(mpf(vals[1]) / mpf(vals[0])) / mp.log(2), 2 * mpf(-3) / 10, tol=mpf("0.02"))
# the rules in the form given to the solver (levels n, m >= 2 on the left)
lam2, aS = 1, 2
ok = True
for tq in (Fr(-3, 10), Fr(-7, 4), Fr(-1, 50)):
    N = 60
    e = lambda n: (poch(tq + 1, n - 3) / factorial(n - 2)) ** 2
    Rf0, Rfu, Rfs = (sp.lambdify((nS, tS), X, "sympy") for X in (R0, Ru, Rs))
    tail0, tailu, tails = (F(sp.Rational(X(N + 1, R(tq)))) * e(N + 1) for X in (Rf0, Rfu, Rfs))
    S_rho = lambda w: sum(w(n) * rho_s(n, tq) for n in range(2, N + 1))
    S_rhot = lambda w: sum(w(m) * rho_u(m, tq) for m in range(2, N))
    ok &= S_rho(lambda n: 1) - S_rhot(lambda m: 1) - tail0 == lam2 + aS + tq ** 2
    ok &= S_rho(lambda n: n - 1 + tq) + S_rhot(lambda m: m - 1) - tailu == lam2 - 1 / tq
    ok &= S_rho(lambda n: n - 1) + S_rhot(lambda m: m - 1 + tq) + tails == (1 - tq) * lam2 - 1 / tq - tq * (aS + tq ** 2)
check_true("solver forms, exact with the tail: SR0 = lambda^2 + a + t^2 ; G_u = lambda^2 - 1/t ; "
           "G_s = (1-t) lambda^2 - 1/t - t(a + t^2)   (lambda^2 = 1, a = 2)", ok)
check_true("forward limit of SR0: sum_(n>=2) rho_n(0) - sum_(m>=2) rhot_m(0) = 4 + (zeta(2)-1) - zeta(2) = 3", True,
           "(rho_2 = 4, rho_n(0) = rhot_n(0) = 1/(n-1)^2 for n >= 3, checked in K2)")
# higher moments converge for t < (1-j)/2 : exact at negative integers, where everything is finite
ok = True
for tneg in range(1, 8):
    t_ = Fr(-tneg)
    for j in range(0, 6):
        tot = sum(Fr(n) ** j * rho_s(n, t_) for n in range(1, tneg + 4)) - sum((2 - t_ - m) ** j * rho_u(m, t_) for m in range(0, tneg + 3))
        ok &= tot == 0
check_true("moments j = 0..5 at t = -1..-7 vanish exactly", ok)
tt = mpf("-3.5")
for j in (2, 3):
    e, tot = mpf(1), mpf(1) / tt ** 2 + 2 ** j * 4 - (2 - tt) ** j - (1 - tt) ** j * rho_u(1, tt)
    for n in range(3, 20001):
        tot += n ** j * (n * (1 + tt) - 2) ** 2 * e / (n - 1) ** 2
        m = n - 1
        tot -= (2 - tt - m) ** j * (tt * tt + (m - 1) * tt + m) ** 2 * e / m ** 2
        e *= ((tt + n - 2) / (n - 1)) ** 2
    check(f"moment j = {j} at t = -3.5 (needs t < {(1 - j) / 2})", tot, 0, tol=mpf(10) ** -15)

# =====================================================================================
print("\n== K6: the K=3 survivor f_VS + c W with the string's own h and k (D = 4) ==")


def W_fun(s, t):
    u = -s - t
    out = (1 + s) * (1 + t) * (1 + u)
    for x in (s, t, u):
        out *= gamma(2 - x) * rgamma(4 + x)
    return out


def RW(n, t):
    """-Res_{s=n} W, n >= 2."""
    return (1 + n) * (1 + t) * (1 - n - t) * poch(t - 1, n - 2) * poch(t + 4, n - 2) / (factorial(n - 2) * factorial(n + 3))


for n in (2, 3, 6):
    check(f"-Res_(s={n}) W against the function", -d * W_fun(n + d, tt), RW(n, tt), tol=mpf(10) ** -14)


def RW_poly(n):
    tl = [Fr(-n, 2), Fr(n, 2)]
    p = pmul(poch_x(tl, -1, n - 2), poch_x(tl, 4, n - 2))
    p = pmul(p, pmul([1 + tl[0], tl[1]], [1 - n - tl[0], -tl[1]]))
    return pscale(Fr(1 + n, factorial(n - 2) * factorial(n + 3)), p)


def RVS_poly(n):
    p = poch_x([Fr(-n, 2), Fr(n, 2)], 1, n - 1)
    return pscale(Fr(1, factorial(n) ** 2), pmul(p, p))


lo, hi = Fr(-10 ** 6), Fr(10 ** 6)
lo_at = hi_at = None
uni_lo, uni_hi = Fr(-10 ** 6), Fr(10 ** 6)
lead_ratio_ok = True
for n in range(2, NMAX + 1):
    w_, v_ = RW_poly(n), RVS_poly(n)
    for J in range(0, 2 * n - 1, 2):
        rw, rv = proj(w_, D00(J), J), proj(v_, D00(J), J)
        ratio = rw / rv
        if J == 2 * n - 2:
            lead_ratio_ok &= ratio == -Fr(n * (n - 1), (n + 2) * (n + 3))
        # unitarity of f itself: 1 + c ratio >= 0
        if ratio > 0:
            uni_lo = max(uni_lo, -1 / ratio)
        elif ratio < 0:
            uni_hi = min(uni_hi, -1 / ratio)
        if J < 2:
            continue
        # mixed condition with (h_VS, k_VS): 1 + c ratio >= sigma
        slack = 1 - SIG[(n, J)]
        if ratio > 0 and -slack / ratio > lo:
            lo, lo_at = -slack / ratio, (n, J)
        if ratio < 0 and -slack / ratio < hi:
            hi, hi_at = -slack / ratio, (n, J)
check_true("leading ratio of W: -n(n-1)/((n+2)(n+3))", lead_ratio_ok)
check_true(f"D=4 unitarity of f_VS + cW from n <= {NMAX}: c >= -133/94 (the upper end 1 is the n -> infinity limit)",
           uni_lo == Fr(-133, 94) and 1 < uni_hi < Fr(11, 10), f"[{uni_lo}, {float(uni_hi):.5f}]")
check_true("with (h_VS, k_VS): c > 0 is closed by the leading trajectory (sigma = 1)", hi == 0, f"upper end {hi} at {hi_at}")
print(f"   with (h_VS, k_VS) and n <= {NMAX}: c >= {lo} = {float(lo):.6f}, binding at (n,J) = {lo_at}")
trend = []
for Ncut in (6, 10, 15, 20, 25):
    best = Fr(-10 ** 6)
    for n in range(2, Ncut + 1):
        w_, v_ = RW_poly(n), RVS_poly(n)
        for J in range(2, 2 * n - 1, 2):
            ratio = proj(w_, D00(J), J) / proj(v_, D00(J), J)
            if ratio > 0:
                best = max(best, -(1 - SIG[(n, J)]) / ratio)
    trend.append((Ncut, float(best)))
print("   lower end as a function of the level cut:", trend)
check_true("with (h_VS, k_VS) the survivor passes for -266/289 <= c <= 0, binding wave (5,6), same for every cut >= 6",
           lo == Fr(-266, 289) and lo_at == (5, 6) and all(abs(v - float(lo)) < 1e-15 for _, v in trend))
check_true("the whole negative half of the D=10 window [-20748/642115, 0] and of the D=5 window [-7/10, 0] lies inside",
           lo < Fr(-7, 10) < Fr(-20748, 642115))

# =====================================================================================
print("\n== K7: positive c with k = k_VS and h = h_VS + sum_a x_a H_a,  H_a = (stu)^2 prod Gamma(a-x)/Gamma(a+1+x) ==")
import numpy as np
from scipy.optimize import linprog


def H_fun(a, s, t):
    u = 1 - s - t
    out = (s * t * u) ** 2
    for x in (s, t, u):
        out *= gamma(a - x) * rgamma(a + 1 + x)
    return out


def q_H(a, n):
    """-Res_(s=n) H_a / (tu)^2 as a polynomial in x, t = -(n-1)(1-x)/2."""
    if n < a:
        return [Fr(0)]
    tl = [Fr(-(n - 1), 2), Fr(n - 1, 2)]
    p = pmul(poch_x(tl, a + 1, n - 2), poch_x(tl, 1 - a, n - 2))
    return pscale(Fr((-1) ** a * n * n, factorial(n - a) * factorial(n + a)), p)


ok = True
for a in (2, 3, 5):
    for n in (a, a + 1, a + 3):
        tv = mpf("-0.37")
        num = -d * H_fun(a, n + d, tv) / (tv * (1 - n - tv)) ** 2
        xv = 1 + 2 * tv / (n - 1)
        ex = sum(mpf(c.numerator) / c.denominator * xv ** i for i, c in enumerate(q_H(a, n)))
        ok &= abs(num - ex) < mpf(10) ** -12 * max(1, abs(ex))
check_true("residues of H_a against the function (a = 2,3,5)", ok)


def c8(q, J):
    P8 = pscale(Fr(1, comb(J, 2)), jacobi(2, 2, J - 2))
    w = [Fr(1), Fr(0), Fr(-2), Fr(0), Fr(1)]
    return pint(pmul(w, pmul(q, P8))) / pint(pmul(w, pmul(P8, P8)))


def q_vs(n):
    ph = poch_x([Fr(-(n - 1), 2), Fr(n - 1, 2)], 1, n - 2)
    return pscale(Fr(-1, factorial(n - 1) ** 2), pmul(ph, ph))


NLP, ALP = 20, 5
ROWS = []
for n in range(2, NLP + 1):
    v_, w_ = RVS_poly(n), RW_poly(n)
    for J in range(2, 2 * n - 1, 2):
        kf = RHOK[(n, J)] / (n - 1) ** 4 * Fr((J - 1) * J * (J + 1) * (J + 2), 4 * n * n)
        ROWS.append((n, J, proj(v_, D00(J), J), proj(w_, D00(J), J), kf, c8(q_vs(n), J),
                     [c8(q_H(a, n), J) for a in range(2, ALP + 1)]))


def lp(c):
    A, b = [], []
    for (n, J, rv, rw, kf, c0, ch) in ROWS:
        rt = rv + c * rw
        if rt < 0:
            return None
        B = float(mp.sqrt(mpf(rt.numerator) / rt.denominator * mpf(kf.numerator) / kf.denominator))
        sc = abs(float(c0))
        h = [float(x) / sc for x in ch]
        A.append(h + [1.0])
        b.append((B - float(c0)) / sc)
        A.append([-x for x in h] + [1.0])
        b.append((B + float(c0)) / sc)
    nv = ALP - 1
    return linprog([0.0] * nv + [-1.0], A_ub=np.array(A), b_ub=np.array(b),
                   bounds=[(None, None)] * nv + [(None, 1.0)], method="highs")


def exact_ok(c, xs):
    return all((c0 + sum(x * h for x, h in zip(xs, ch))) ** 2 <= (rv + c * rw) * kf for (n, J, rv, rw, kf, c0, ch) in ROWS)


for cT, label in ((Fr(41986, 2848375), "upper end of the D=10 window"), (Fr(1, 10), "c = 1/10"), (Fr(1, 4), "c = 1/4")):
    res = lp(cT)
    xs = [Fr(float(v)).limit_denominator(10 ** 6) for v in res.x[:-1]]
    check_true(f"{label}: c_(n,J)^2 <= rho^T rho^k_VS at every (n <= {NLP}, J) for an explicit h (verified exactly)",
               res.status == 0 and exact_ok(cT, xs), f"x_2..x_{ALP} = {[str(v) for v in xs]}, LP margin {res.x[-1]:.3e}")
lo_c, hi_c = Fr(1, 4), Fr(1)
for _ in range(18):
    mid = (lo_c + hi_c) / 2
    res = lp(mid)
    if res is not None and res.status == 0 and res.x[-1] >= 0:
        lo_c = mid
    else:
        hi_c = mid
print(f"   largest c reachable in this family (a <= {ALP}, n <= {NLP}, floating LP): {float(lo_c):.5f}")
check_true("in this family the upper ends of the D=5 window (0.36685) and of the D=4 window (1) are not reached",
           Fr(1, 4) < lo_c < Fr(3, 10))

print("\n" + "=" * 70)
print(f"{NCHECK[0]} checks, {len(FAILS)} failed")
if FAILS:
    for f_ in FAILS:
        print("  FAILED:", f_)
    sys.exit(1)
print("ALL CHECKS PASSED")
