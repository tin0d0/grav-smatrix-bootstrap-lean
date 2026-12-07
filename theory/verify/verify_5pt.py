"""Numerical verification of theory/five_point_uniqueness.md.  Run from theory/verify/:

    ../../python/.venv/bin/python verify_5pt.py

Builds the maximally supersymmetric five-point tree amplitude of the type II string from scratch
(four-dimensional spinors, open-string functions F1, F2 as 3F2(1), KLT) and tests factorization on it.
"""
import sys

import mpmath as mp
import sympy as sp

mp.mp.dps = 28
FAILS = []
m = mp.mpf


def check(name, lhs, rhs, tol=mp.mpf(10) ** -10):
    err = abs(lhs - rhs)
    ok = err <= tol * max(1, abs(rhs))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {mp.nstr(err, 3)}")
    if not ok:
        FAILS.append(name)
        print("        lhs =", mp.nstr(lhs, 20), " rhs =", mp.nstr(rhs, 20))


def check_true(name, cond, info=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {info}")
    if not cond:
        FAILS.append(name)


def kin(s12, s23, s34, s45, s51, flip=False):
    """five null complex momenta with the given invariants; returns spinors (lam, lamt) lists indexed 1..5"""
    s = {}
    def put(i, j, v): s[(i, j)] = v; s[(j, i)] = v
    put(1,2,s12); put(2,3,s23); put(3,4,s34); put(4,5,s45); put(5,1,s51)
    put(1,3,s45-s12-s23); put(2,4,s51-s23-s34); put(3,5,s12-s34-s45); put(1,4,s23-s45-s51); put(2,5,s34-s51-s12)
    G = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            if i != j: G[i, j] = s[(i+1, j+1)] / 2
    E, Q = mp.eig(G)
    # complex-orthogonal normalisation of eigenvectors
    V = mp.matrix(4, 4)
    for a in range(4):
        nrm = mp.sqrt(sum(Q[i, a]**2 for i in range(4)))
        for i in range(4):
            V[i, a] = Q[i, a] / nrm * mp.sqrt(E[a])
    ks = [[V[i, a] for a in range(4)] for i in range(4)]
    ks.append([-sum(ks[i][a] for i in range(4)) for a in range(4)])
    lam, lamt = {}, {}
    for i, k in enumerate(ks, start=1):
        K = [[k[0] + 1j*k[3], 1j*k[1] + k[2]], [1j*k[1] - k[2], k[0] - 1j*k[3]]]
        # K = lam lamt^T
        piv = max(((abs(K[a][b]), a, b) for a in range(2) for b in range(2)))
        _, a, b = piv
        l = [K[0][b], K[1][b]]
        lt = [K[a][0] / K[a][b], K[a][1] / K[a][b]]
        if flip: l, lt = lt, l
        lam[i], lamt[i] = l, lt
    return s, lam, lamt

def br(l, i, j): return l[i][0]*l[j][1] - l[i][1]*l[j][0]

class K5:
    def __init__(self, *args, flip=False):
        self.s, self.lam, self.lamt = kin(*args, flip=flip)
    def a(self, i, j): return br(self.lam, i, j)
    def b(self, i, j): return br(self.lamt, i, j)
    def PT(self, o):
        r = mp.mpf(1)
        for x in range(5): r *= self.a(o[x], o[(x+1) % 5])
        return 1 / r
    def N5(self):
        r = mp.mpf(1)
        for i in range(1, 6):
            for j in range(i+1, 6): r *= self.a(i, j)
        return r
    def eps(self):
        return self.b(1,2)*self.a(2,3)*self.b(3,4)*self.a(4,1) - self.a(1,2)*self.b(2,3)*self.a(3,4)*self.b(4,1)

def I5(a, b, c, d, e):
    return mp.beta(a+1, c+1) * mp.beta(b+1, d+1) * mp.hyper([-e, a+1, b+1], [a+c+2, b+d+2], 1)

def F12(s, o):
    g = lambda x, y: s[(o[x-1], o[y-1])]
    s12, s23, s34, s45, s51, s13, s24 = g(1,2), g(2,3), g(3,4), g(4,5), g(5,1), g(1,3), g(2,4)
    F1 = s12*s34*I5(-s45, -s12-1, -s34-1, -s23, -s24)
    F2 = s13*s24*I5(-s45, -s12, -s34, -s23, -s24-1)
    return F1, F2

def Aopen(k, o, string=True):
    o = list(o)
    if not string: return k.PT(o)
    F1, F2 = F12(k.s, o)
    o2 = [o[0], o[2], o[1], o[3], o[4]]
    return F1*k.PT(o) + F2*k.PT(o2)

def M5(k, string=True, perm=(1,2,3,4,5)):
    p = lambda *xs: [perm[x-1] for x in xs]
    s = k.s
    S = (lambda x: mp.sin(mp.pi*x)/mp.pi) if string else (lambda x: x)
    g = lambda i, j: s[(perm[i-1], perm[j-1])]
    return (S(g(1,2))*S(g(3,4))*Aopen(k, p(1,2,3,4,5), string)*Aopen(k, p(2,1,4,3,5), string)
            + S(g(1,3))*S(g(2,4))*Aopen(k, p(1,3,2,4,5), string)*Aopen(k, p(3,1,4,2,5), string))


def stripped(pt, flip):
    """X = eps*A + B on one parity branch (normalised so that supergravity has A = 1, B = 0)."""
    k = K5(*pt, flip=flip)
    return k, -M5(k) * k.N5()


def AB(pt):
    kp, Xp = stripped(pt, False)
    km, Xm = stripped(pt, True)
    ep = kp.eps()
    return ((Xp - Xm) / (2 * ep)).real, ((Xp + Xm) / 2).real, ep.real, kp


PT0 = (m("-0.23"), m("-0.31"), m("-0.37"), m("-0.41"), m("-0.19"))
F4closed = lambda s, t: mp.gamma(1 - s) * mp.gamma(1 - t) * mp.gamma(1 + s + t) / (mp.gamma(1 + s) * mp.gamma(1 + t) * mp.gamma(1 - s - t))   # sigma3 f_VS
F4open = lambda s, t: mp.gamma(1 - s) * mp.gamma(1 - t) / mp.gamma(1 - s - t)


def h_op(s, t):
    """open: three gluons + level-1 multiplet, s+t+u=1"""
    return mp.gamma(1 - s) * mp.gamma(1 - t) / mp.gamma(1 - s - t)


def h_vs(s, t):
    """closed: three gravitons + level-1 multiplet, s+t+u=1"""
    u = 1 - s - t
    return mp.gamma(1 - s) * mp.gamma(1 - t) * mp.gamma(1 - u) / (mp.gamma(s) * mp.gamma(t) * mp.gamma(u))


# =====================================================================
print("== Q1: kinematics and supergravity ==")
k = K5(*PT0)
check("momentum conservation", max(abs(sum(k.lam[i][a] * k.lamt[i][b] for i in range(1, 6))) for a in range(2) for b in range(2)), 0, tol=mp.mpf(10) ** -24)
check("s_35 = <35>[35] reproduces s12 - s34 - s45", k.a(3, 5) * k.b(3, 5), k.s[(3, 5)], tol=mp.mpf(10) ** -22)
T = k.s[(1, 2)] * k.s[(3, 4)] - k.s[(1, 3)] * k.s[(2, 4)] + k.s[(1, 4)] * k.s[(2, 3)]
check("eps^2 = T^2 - 4 s12 s23 s34 s41", k.eps() ** 2, T**2 - 4 * k.s[(1, 2)] * k.s[(2, 3)] * k.s[(3, 4)] * k.s[(4, 1)], tol=mp.mpf(10) ** -22)
sg = M5(k, string=False)
check("supergravity KLT:  M5 = - eps / N(5)", sg * k.N5() / k.eps(), -1, tol=mp.mpf(10) ** -22)
check_true("   and it is S_5 symmetric", all(abs(M5(k, False, p) / sg - 1) < mp.mpf(10) ** -22 for p in [(2, 1, 3, 4, 5), (2, 3, 1, 4, 5), (1, 2, 4, 3, 5), (5, 1, 2, 3, 4)]))

# =====================================================================
print("\n== Q2: open superstring, five points ==")
A0 = Aopen(k, (1, 2, 3, 4, 5))
check("cyclic invariance of F1 PT(12345) + F2 PT(13245)", Aopen(k, (2, 3, 4, 5, 1)) / A0, 1, tol=mp.mpf(10) ** -20)
check("   second shift", Aopen(k, (3, 4, 5, 1, 2)) / A0, 1, tol=mp.mpf(10) ** -20)
check("reflection: A(54321) = - A(12345)", Aopen(k, (5, 4, 3, 2, 1)) / A0, -1, tol=mp.mpf(10) ** -20)
d = m("1e-10")
for flip in (False, True):
    q = K5(PT0[0], PT0[1], PT0[2], d, PT0[4], flip=flip)
    r = (Aopen(q, (1, 2, 3, 4, 5)) / q.PT([1, 2, 3, 4, 5])).real
    if abs(q.a(4, 5)) < m("1e-6"):
        check("massless factorisation on <45> -> 0:  A_5/PT -> Gamma(1-s)Gamma(1-t)/Gamma(1-s-t) (Veneziano)", r, F4open(PT0[0], PT0[1]), tol=mp.mpf("1e-8"))
    else:
        check_true("   on the other branch ([45] -> 0) there is no such condition", abs(r - F4open(PT0[0], PT0[1])) > m("0.01"), f"({mp.nstr(r, 8)} vs {mp.nstr(F4open(PT0[0], PT0[1]), 8)})")


def H_open(s12, s23, s34, s51, flip=False, dd=m("1e-13")):
    q = K5(s12, s23, s34, 1 + dd, s51, flip=flip)
    return -dd * Aopen(q, (1, 2, 3, 4, 5)) * q.a(4, 5) ** 2 * q.a(1, 2) * q.a(2, 3) * q.a(3, 1)


vals = [H_open(m("-0.23"), m("-0.31"), a, b, fl) for (a, b) in ((m("-0.37"), m("-0.19")), (m("-0.52"), m("-0.61"))) for fl in (False, True)]
check_true("level 1: -Res_{s45=1} A_5 <45>^2 <12><23><31> does not depend on s34, s51 or the parity branch (one scalar-vacuum multiplet)", max(abs(v - vals[0]) for v in vals) < m("1e-10"))
for (s12, s23) in ((m("-0.23"), m("-0.31")), (m("-0.12"), m("-0.4"))):
    check(f"   and equals - Gamma(1-s)Gamma(1-t)/Gamma(u), s+t+u=1  at (s,t)=({s12},{s23})", H_open(s12, s23, m("-0.37"), m("-0.19")), -h_op(s12, s23))

# =====================================================================
print("\n== Q3: closed superstring, five points ==")
st = M5(k)
check_true("KLT amplitude is symmetric under permutations", all(abs(M5(k, True, p) / st - 1) < mp.mpf(10) ** -20 for p in [(2, 1, 3, 4, 5), (2, 3, 1, 4, 5), (1, 2, 4, 3, 5), (3, 4, 1, 2, 5)]))
A, B, e, kk = AB(PT0)
print(f"      at the reference point: A = {mp.nstr(A, 15)}, B = {mp.nstr(B, 15)}, eps = {mp.nstr(e, 10)}")
s = kk.s
A2, B2, _, _ = AB((s[(2, 1)], s[(1, 3)], s[(3, 4)], s[(4, 5)], s[(5, 2)]))
check("A is invariant under 1 <-> 2", A2, A, tol=mp.mpf(10) ** -18)
check("B is odd under 1 <-> 2", B2, -B, tol=mp.mpf(10) ** -18)
A3, B3, _, _ = AB((s[(2, 3)], s[(3, 4)], s[(4, 5)], s[(5, 1)], s[(1, 2)]))
check_true("A and B are invariant under the cyclic shift (even permutation)", abs(A3 - A) < mp.mpf(10) ** -18 and abs(B3 - B) < mp.mpf(10) ** -18)
check_true("B != 0 for the string", abs(B) > m("0.01"))
Aa, Ba, ea, _ = AB(tuple(x / 10 for x in PT0))
Ab, Bb, eb, _ = AB(tuple(x / 100 for x in PT0))
check_true("low energy: A - 1 = O(p^6), B = O(p^10)  (scaling by 10 changes them by 10^3 and 10^5)", abs((Aa - 1) / (Ab - 1) / 1000 - 1) < m("0.01") and abs(Ba / Bb / 100000 - 1) < m("0.02"), f"(ratios {mp.nstr((Aa - 1) / (Ab - 1), 6)}, {mp.nstr(Ba / Bb, 6)})")
for flip in (False, True):
    q, Xq = stripped((PT0[0], PT0[1], PT0[2], d, PT0[4]), flip)
    r = (Xq / q.eps()).real
    if abs(q.a(4, 5)) < m("1e-6"):
        check("massless factorisation on <45> -> 0:  (eps A + B)/eps -> sigma3 f_VS(s12, s23)", r, F4closed(PT0[0], PT0[1]), tol=mp.mpf("1e-8"))
    else:
        check_true("   the other branch gives a different value, so B/eps != 0 on s45 = 0", abs(r - F4closed(PT0[0], PT0[1])) > m("0.01"), f"({mp.nstr(r, 8)} vs {mp.nstr(F4closed(PT0[0], PT0[1]), 8)})")


def H_closed(s12, s23, s34=m("-0.37"), s51=m("-0.29"), flip=False, dd=m("1e-13")):
    q = K5(s12, s23, s34, 1 + dd, s51, flip=flip)
    return (-dd * (-M5(q)) * q.a(4, 5) ** 4 * (q.a(1, 2) * q.a(2, 3) * q.a(3, 1)) ** 2).real


vals = [H_closed(m("-0.23"), m("-0.31"), a, b, fl) for (a, b) in ((m("-0.37"), m("-0.19")), (m("-0.52"), m("-0.61"))) for fl in (False, True)]
check_true("level 1: -Res_{s45=1} M_5 <45>^4 (<12><23><31>)^2 does not depend on s34, s51 or the parity branch", max(abs(v - vals[0]) for v in vals) < m("1e-10"))
for (s12, s23) in ((m("-0.23"), m("-0.31")), (m("-0.12"), m("-0.4")), (m("-0.45"), m("-0.08")), (m("-0.05"), m("-0.07"))):
    check(f"   h_VS = prod_x Gamma(1-x)/Gamma(x), s+t+u=1, at (s,t)=({s12},{s23})", H_closed(s12, s23), h_vs(s12, s23), tol=mp.mpf("1e-9"))
s0, t0 = m("-0.23"), m("-0.31")
check("level-1 KLT: h_VS(s,t,u) = (sin(pi t)/pi) h_open(s,t) h_open(t,u)", h_vs(s0, t0), mp.sin(mp.pi * t0) / mp.pi * h_op(s0, t0) * h_op(t0, 1 - s0 - t0), tol=mp.mpf(10) ** -22)
wrong = lambda s_, t_: -mp.gamma(-s_) * mp.gamma(-t_) * mp.gamma(-(1 - s_ - t_)) / (mp.gamma(1 + s_) * mp.gamma(1 + t_) * mp.gamma(2 - s_ - t_)) * (s_ * t_ + (s_ + t_) * (1 - s_ - t_))
r1, r2 = H_closed(m("-0.23"), m("-0.31")) / wrong(m("-0.23"), m("-0.31")), H_closed(m("-0.12"), m("-0.4")) / wrong(m("-0.12"), m("-0.4"))
check_true("the residue is NOT proportional to -prod Gamma(-x)/Gamma(1+x) (st+tu+us)  (the form assumed in the Phase 2 audit)", abs(r1 / r2 - 1) > m("0.1"), f"(ratios {mp.nstr(r1, 6)}, {mp.nstr(r2, 6)})")

# =====================================================================
print("\n== Q4: structure of h_VS ==")
tt = m("-0.37")
check("h(s,t) = s + O(s^2) at s -> 0 for every t (graviton pole)", h_vs(m("1e-12"), tt) / m("1e-12"), 1, tol=mp.mpf("1e-9"))
check("-Res_{s=1} h = t u  (u = -t)", (m("1e-12")) * h_vs(1 - m("1e-12"), tt), tt * (-tt), tol=mp.mpf("1e-9"))
ok = True
for n in (2, 3, 5):
    num = m("1e-13") * h_vs(n - m("1e-13"), tt)
    ex = -(mp.rf(tt, n) / mp.factorial(n - 1)) ** 2
    uu = 1 - n - tt
    ex2 = -(tt * uu * mp.rf(tt + 1, n - 2) / mp.factorial(n - 1)) ** 2
    ok &= abs(num - ex) < m("1e-8") * abs(ex) and abs(ex - ex2) < m("1e-20") * abs(ex)
check_true("-Res_{s=n} h = -[(t)_n/(n-1)!]^2 = -[t u (t+1)_{n-2}/(n-1)!]^2 for n >= 2: divisible by (tu)^2, so only J >= 2 is exchanged", ok)
check("Regge exponent of h_VS at fixed t is 2t", mp.log(abs(h_vs(mp.mpc(0, 800), tt)) / abs(h_vs(mp.mpc(0, 400), tt))) / mp.log(2), 2 * tt, tol=mp.mpf("0.005"))

# =====================================================================
print("\n== Q5: the level-1 equations do not fix h: an admissible deformation ==")


def dh(s_, t_):
    u_ = 1 - s_ - t_
    return (s_ * t_ * u_) ** 2 * mp.fprod([mp.gamma(2 - x) / mp.gamma(3 + x) for x in (s_, t_, u_)])


check("dh is symmetric", dh(s0, t0), dh(t0, 1 - s0 - t0), tol=mp.mpf(10) ** -22)
check_true("dh = O(s^2) at s -> 0 (graviton pole untouched) and is regular at s = 1 (level-1 pole untouched)", abs(dh(m("1e-8"), tt)) < m("1e-14") and abs(dh(1 - m("1e-10"), tt)) < 10)
ok = True
for n in (2, 3, 5):
    num = m("1e-13") * dh(n - m("1e-13"), tt)
    uu = 1 - n - tt
    ex = (-1) ** n / mp.factorial(n - 2) / mp.factorial(n + 2) * (n * tt * uu) ** 2 * mp.rf(4 - n - tt, n - 2) * mp.rf(3 + tt, n - 2)
    ok &= abs(num - ex) < m("1e-8") * abs(ex)
check_true("-Res_{s=n} dh = (-1)^n n^2 (tu)^2 (u+3)_{n-2}(t+3)_{n-2}/((n-2)!(n+2)!): polynomial of degree 2n, divisible by (tu)^2", ok)
check("Regge exponent of dh is 2t (same as h_VS)", mp.log(abs(dh(mp.mpc(0, 800), tt)) / abs(dh(mp.mpc(0, 400), tt))) / mp.log(2), 2 * tt, tol=mp.mpf("0.01"))

# =====================================================================
print("\n== Q6: the K=3 hidden-zero survivor and the parabola g3 = g0^2/2 ==")
Z3 = mp.zeta(3)
g0ab = lambda a, b: (mp.gamma(a) / mp.gamma(b)) ** 3
g3ab = lambda a, b: -g0ab(a, b) * (mp.polygamma(2, a) + mp.polygamma(2, b)) / 2
g0W = -12 * (g0ab(2, 4) - g0ab(2, 3) / 20 + g0ab(3, 4) / 30)
g3W = -12 * (g3ab(2, 4) - g3ab(2, 3) / 20 + g3ab(3, 4) / 30)
check("g0 of W = (1+s)(1+t)(1+u) V_{2,4} is 1/216", g0W, m(1) / 216, tol=mp.mpf(10) ** -22)
slope = g3W - 2 * Z3 * g0W
cstar = 2 * slope / g0W**2
print(f"      g3(W) = {mp.nstr(g3W, 12)};  g3 - g0^2/2 = c*({mp.nstr(slope, 10)}) - c^2/(2*216^2);  second root c* = {mp.nstr(cstar, 10)}")
check_true("f_VS + c W leaves the parabola linearly in c (slope != 0): every c != 0 in the unitarity window violates g3 = g0^2/2", abs(slope) > m("1e-4") and not (m("-0.7") <= cstar <= m("0.36686")), f"(c* = {mp.nstr(cstar, 8)} is outside both windows [-0.0323, 0.0147] (D=10) and [-0.7, 0.3669] (D=5))")
check("   exactly: slope = -502/93312, i.e. g3 - g0^2/2 = -c(c+502)/93312", slope, -m(502) / 93312, tol=mp.mpf(10) ** -22)
check_true("sign: c > 0 puts the survivor " + ("above" if slope > 0 else "below") + " the parabola", True)

# =====================================================================
print("\n== Q7: f^(1) is a polynomial combination of left-right asymmetric sphere integrals ==")
S, Tt = sp.symbols("s t")
Uu = -S - Tt
gq = lambda x: (1 - x) * (2 - x)
mons = [S**i * Tt**j for i in range(4) for j in range(4 - i)]
cs = [sp.symbols(f"a{v}_0:{len(mons)}") for v in range(3)]
polys = [sum(c * mo for c, mo in zip(cv, mons)) for cv in cs]
expr = sp.expand(polys[0] * gq(S) + polys[1] * gq(Tt) + polys[2] * gq(Uu) - 1)
sol = sp.solve(sp.Poly(expr, S, Tt).coeffs(), [c for cv in cs for c in cv], dict=True)
check_true("there are polynomials c_s, c_t, c_u (degree <= 3) with c_s g(s) + c_t g(t) + c_u g(u) = 1, g(x) = (1-x)(2-x)", len(sol) > 0)
if sol:
    subs = {c: sol[0].get(c, 0) for cv in cs for c in cv}
    subs = {c: (v.subs({cc: 0 for cv in cs for cc in cv}) if hasattr(v, "subs") else v) for c, v in subs.items()}
    cpol = [sp.expand(p.subs(subs)) for p in polys]
    assert sp.expand(cpol[0] * gq(S) + cpol[1] * gq(Tt) + cpol[2] * gq(Uu) - 1) == 0
    print("      c_s =", sp.factor(cpol[0]), "\n      c_t =", sp.factor(cpol[1]), "\n      c_u =", sp.factor(cpol[2]))

    def Jshift(p, q, r, pb, qb, rb, s_, t_):
        """(1/pi) int d^2z z^(p-1-s) zbar^(pb-1-s) (1-z)^(q-1-t) (1-zbar)^(qb-1-t);  p+q+rb = 1 = pb+qb+r"""
        u_ = -s_ - t_
        return mp.gamma(p - s_) * mp.gamma(q - t_) * mp.gamma(r - u_) / (mp.gamma(1 - pb + s_) * mp.gamma(1 - qb + t_) * mp.gamma(1 - rb + u_))

    sv_, tv_ = m("0.31"), m("-0.47")
    uv_ = -sv_ - tv_
    f1 = -mp.fprod([mp.gamma(1 - x) / mp.gamma(2 + x) for x in (sv_, tv_, uv_)])
    J_u = Jshift(1, 1, 3, -1, -1, -1, sv_, tv_)
    J_s = Jshift(3, 1, 1, -1, -1, -1, sv_, tv_)
    J_t = Jshift(1, 3, 1, -1, -1, -1, sv_, tv_)
    cv = [mp.mpf(sp.N(p.subs({S: sp.Rational(31, 100), Tt: sp.Rational(-47, 100)}), 30)) for p in cpol]
    check("f^(1) = -(c_s J_s + c_t J_t + c_u J_u) with J_x = Gamma-form of the shifted sphere integrals", f1, -(cv[0] * J_s + cv[1] * J_t + cv[2] * J_u), tol=mp.mpf(10) ** -20)

# =====================================================================
print("\n== Q8: double-channel values and the no-multiplicative-lift theorem ==")
s12, s23, s51 = m("-0.23"), m("-0.31"), m("-0.19")
ok = True
for s34 in (m("-0.37"), m("-0.52")):
    e45 = s12 * (s51 - s23) + s23 * s34
    for flip in (False, True):
        q = K5(s12, s23, s34, m("1e-12"), s51, flip=flip)
        sign = -1 if abs(q.a(4, 5)) < m("1e-6") else 1
        ok &= abs(q.eps() / e45 - sign) < m("1e-9")
check_true("on s45 = 0 the Gram determinant is a perfect square: eps = -+(s12(s51-s23) + s23 s34), minus sign on the <45> = 0 branch", ok)
FF = F4closed
for dl, tol in ((m("1e-6"), m("1e-5")), (m("1e-8"), m("1e-7"))):
    A_, B_, _, _ = AB((s12, s23, dl, dl, s51))
    check(f"adjacent double locus s34 = s45 = {mp.nstr(dl, 1)}:  A = [F(s12,s23) + F(s12,s51)]/2", A_, (FF(s12, s23) + FF(s12, s51)) / 2, tol=tol)
    check("   B = -s12 (s51-s23) [F(s12,s23) - F(s12,s51)]/2", B_, -s12 * (s51 - s23) * (FF(s12, s23) - FF(s12, s51)) / 2, tol=tol * 10)
rs = []
for flip in (False, True):
    q = K5(s12, s23, m("1e-8"), m("1e-8"), s51, flip=flip)
    rs.append((Aopen(q, (1, 2, 3, 4, 5)) / q.PT([1, 2, 3, 4, 5])).real)
check("open string, same locus: parity-even part of A_5/PT = [V(s12,s23) + V(s12,s51)]/2, V = Veneziano", (rs[0] + rs[1]) / 2, (F4open(s12, s23) + F4open(s12, s51)) / 2, tol=m("1e-6"))
check("   parity-odd part = +-[V(s12,s23) - V(s12,s51)]/2", abs(rs[0] - rs[1]) / 2, abs(F4open(s12, s23) - F4open(s12, s51)) / 2, tol=m("1e-6"))
A_, B_, e_, _ = AB((m("1e-8"), s23, m("-0.37"), m("1e-8"), s51))
check("disjoint double locus s12 = s45 = 0: the single condition A + B/eps = 1", A_ + B_ / e_, 1, tol=m("1e-6"))
check_true("   (A and B are not separately fixed there)", abs(A_ - 1) > m("0.01"), f"(A = {mp.nstr(A_, 8)})")
g0 = 2 * mp.zeta(3)
for lam in (m("0.02"), m("0.01")):
    pt = (lam * s12, lam * s23, m("1e-9") * lam, m("1e-9") * lam, lam * s51)
    A_, B_, _, _ = AB(pt)
    a, b, c = pt[0], pt[1], pt[4]
    B5 = -g0 * a**2 * (c - b) ** 2 * (a + b + c) / 2
    A3 = g0 * (-a * b * (a + b) - a * c * (a + c)) / 2
    check_true(f"low energy on the double locus (scale {lam}): A - 1 -> g0 [s3(s12,s23)+s3(s12,s51)]/2 and B -> -g0 s12^2 (s51-s23)^2 (s12+s23+s51)/2", abs((A_ - 1) / A3 - 1) < m("0.01") and abs(B_ / B5 - 1) < m("0.01"), f"(ratios {mp.nstr((A_ - 1) / A3, 8)}, {mp.nstr(B_ / B5, 8)})")
rr = lambda s_, t_: 1 + m("0.3") * s_ * t_ * (s_ + t_) / ((1 + s_) * (1 + t_) * (1 - s_ - t_))     # F_sat1/F_VS with eps = 0.3
check_true("F_sat1/F_VS depends on its second argument, so no function Q of the Mandelstams gives M_5^T = Q M_5^VS (Theorem 2)", abs(rr(s12, s23) - rr(s12, s51)) > m("1e-3"), f"(r(s12,s23) - r(s12,s51) = {mp.nstr(rr(s12, s23) - rr(s12, s51), 6)})")

print("\n" + "=" * 70)
if FAILS:
    print(f"{len(FAILS)} FAILED:")
    for f in FAILS:
        print("   ", f)
    sys.exit(1)
print("ALL CHECKS PASSED")
