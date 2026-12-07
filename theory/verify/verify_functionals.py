"""Numerical / exact verification of theory/analytic_functionals.md.  Run from theory/verify/:

    ../../python/.venv/bin/python verify_functionals.py
"""
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

from vs_common import e_coeff, v_coeff, vs_partial_waves, vs_wilson

mp.mp.dps = 30
FAILS = []
DIMS = (4, 5, 6, 7, 8, 9, 10)


def check_true(name, cond, info=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {info}")
    if not cond:
        FAILS.append(name)


def check(name, lhs, rhs, tol=mp.mpf(10) ** -20):
    err = abs(lhs - rhs)
    ok = err <= tol * max(1, abs(rhs))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {mp.nstr(err, 3)}")
    if not ok:
        FAILS.append(name)


G = vs_wilson(8)
g0, g2, g3, g4, g5, g6, g6p, g7, g8 = (G[k] for k in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (0, 2), (2, 1), (4, 0)])

# =====================================================================
# F1. Closed-form inequalities evaluated on Virasoro-Shapiro (must hold strictly)
# =====================================================================
print("== F1: VS lies strictly inside every closed-form bound ==")
ineqs = [
    ("T1  g0,g2,g4,g6,g8 > 0", min(g0, g2, g4, g6, g8)),
    ("T2  g0 - 2 g2 > 0", g0 - 2 * g2),
    ("T2  g2 - 2 g4 > 0", g2 - 2 * g4),
    ("T2  g4 - 2 g6 > 0", g4 - 2 * g6),
    ("T2  g6 - 2 g8 > 0", g6 - 2 * g8),
    ("T3  (k=2,a=0) g0 - 4 g2 + 4 g4 > 0", g0 - 4 * g2 + 4 * g4),
    ("T3  (k=2,a=1) g2 - 4 g4 + 4 g6 > 0", g2 - 4 * g4 + 4 * g6),
    ("T3  (k=3,a=0) g0 - 6 g2 + 12 g4 - 8 g6 > 0", g0 - 6 * g2 + 12 * g4 - 8 * g6),
    ("T4  g0 g4 - g2^2 > 0", g0 * g4 - g2**2),
    ("T4  g2 g6 - g4^2 > 0", g2 * g6 - g4**2),
    ("T4  shifted Hankel (g0-2g2)(g4-2g6) - (g2-2g4)^2 > 0", (g0 - 2 * g2) * (g4 - 2 * g6) - (g2 - 2 * g4) ** 2),
    ("T4  3x3 Hankel det[mu_{i+j}] > 0, mu_a = 2^a g_(a,0)", mp.det(mp.matrix([[g0, 2 * g2, 4 * g4], [2 * g2, 4 * g4, 8 * g6], [4 * g4, 8 * g6, 16 * g8]]))),
    ("T5  3 g2 - g3 > 0", 3 * g2 - g3),
    ("T5  5 g4 - g5 > 0", 5 * g4 - g5),
    ("T5  7 g6 - g7 > 0", 7 * g6 - g7),
    ("T5' 3 sqrt(2 g2 g4) - g3 > 0", 3 * mp.sqrt(2 * g2 * g4) - g3),
    ("T5' 5 sqrt(2 g4 g6) - g5 > 0", 5 * mp.sqrt(2 * g4 * g6) - g5),
    ("T6  g3 + g0/9 > 0", g3 + g0 / 9),
]
for name, val in ineqs:
    check_true(name, val > 0, f"[margin {mp.nstr(val, 8)}]")
print("  saturation: g2/(g0/2) =", mp.nstr(2 * g2 / g0, 6), " g3/(3 g2) =", mp.nstr(g3 / (3 * g2), 6), " g5/(5 g4) =", mp.nstr(g5 / (5 * g4), 6), " g7/(7 g6) =", mp.nstr(g7 / (7 * g6), 6))

# =====================================================================
# F2. Pointwise positivity of the functional kernels (y = 1/m^2 in (0,1], J even)
# =====================================================================
print("\n== F2: pointwise kernel positivity (exact rationals on a grid) ==")
YS = [Fraction(i, 200) for i in range(1, 201)]
JS = list(range(0, 62, 2))


def v1(D, J):
    return v_coeff(D, J, 1)


ok_T5 = ok_T6 = ok_T6tight = True
for D in DIMS:
    for J in JS:
        for y in YS:
            # T5: 3 g2 - g3 = < 3 y^3 - (3 - 2 v1) y^4 >,   and the tower (2a+3) g_(a+1,0) - g_(a,1)
            for a in range(0, 3):
                ok_T5 &= (2 * a + 3) * y ** (2 * a + 3) - (2 * a + 3 - 2 * v1(D, J)) * y ** (2 * a + 4) >= 0
            # T6: g3 + g0/9 + X_1 = < (3 - 2 v1) y^4 + (2/9) y + (2 v1 - 1) y^2 >
            ok_T6 &= (3 - 2 * v1(D, J)) * y**4 + Fraction(2, 9) * y + (2 * v1(D, J) - 1) * y**2 >= 0
check_true("T5 kernel (2a+3) y^(2a+3) - (2a+3-2v1) y^(2a+4) >= 0, a=0,1,2, D=4..10", ok_T5)
check_true("T6 kernel (3-2v1) y^4 + (2v1-1) y^2 + (2/9) y >= 0, D=4..10", ok_T6)
ys = sp.Symbol("y")
check_true("T6 exact factorisation at J=0: 3y^3 - y + 2/9 = (3y-1)^2 (3y+2)/9", sp.expand(3 * ys**3 - ys + sp.Rational(2, 9) - (3 * ys - 1) ** 2 * (3 * ys + 2) / 9) == 0)
check_true("T6 is optimal for X_1 alone: kernel vanishes at (y,J) = (1/3, 0)", (3 - 0) * Fraction(1, 3) ** 4 + Fraction(2, 9) * Fraction(1, 3) - Fraction(1, 3) ** 2 == 0)

# D-dependent closed forms already proven in Lean (Bounds.lean), re-derived here pointwise.
#   L1: g3 + c g2 + c X_2 >= 0,  c = (5D-2)/(4(D-1))                       [g3_lower_g2_X3]
#   L2: g3 + c' g0 + a3 X_2 >= 0, a3 = (5D-2)/(3D-2), c' = (2/243) a3^3     [g3_lower_g0_X3]
ok_L1 = ok_L2 = True
for D in DIMS:
    c = Fraction(5 * D - 2, 4 * (D - 1))
    a3 = Fraction(5 * D - 2, 3 * D - 2)
    cp = Fraction(2, 243) * a3**3
    for J in JS:
        x2 = 2 * v_coeff(D, J, 2) - v1(D, J) - 1
        for y in YS:
            ok_L1 &= (3 - 2 * v1(D, J)) * y**4 + c * y**3 + c * x2 * y**3 >= 0
            ok_L2 &= (3 - 2 * v1(D, J)) * y**4 + cp * 2 * y + a3 * x2 * y**3 >= 0
check_true("Lean g3_lower_g2_X3 kernel (3-2v1) y^4 + c y^3 (1 + 2v2 - v1 - 1) >= 0, c=(5D-2)/(4(D-1)), D=4..10", ok_L1)
check_true("Lean g3_lower_g0_X3 kernel (3-2v1) y^4 + 2c' y + a3 (2v2-v1-1) y^3 >= 0, D=4..10", ok_L2)
for D in (4, 10):
    c = mp.mpf(5 * D - 2) / (4 * (D - 1))
    a3 = mp.mpf(5 * D - 2) / (3 * D - 2)
    check_true(f"VS inside: g3 >= -c g2 and g3 >= -(2/243) a3^3 g0 (D={D})", g3 > -c * g2 and g3 > -mp.mpf(2) / 243 * a3**3 * g0)
check_true("VS inside the Lean D=4 upper bound g3 <= (67/50) g0", g3 < mp.mpf(67) / 50 * g0, f"[g3/g0 = {mp.nstr(g3 / g0, 8)}]")

# =====================================================================
# F3. Spin-tower structure of the B_0 null constraints
#   kappa_n(J) := kernel of X_n^{[0]} times m^{2(n+1)} = sum_{l<=n} e_{0,n-l} v_l - 2[n even]
#   claims: kappa_n(J) = -1 for every even J < n;  kappa_n(J) > 0 for every even J >= n.
# =====================================================================
print("\n== F3: spin tower from the X_n = X_n^{[0]} null constraints ==")


def kappa(D, n, J):
    val = sum(e_coeff(0, n - l) * v_coeff(D, J, l) for l in range(n + 1))
    return val - (2 if n % 2 == 0 else 0)


ok_alt = ok_low = ok_high = ok_mono = True
for D in DIMS:
    for J in range(0, 41, 2):
        ok_alt &= sum((-1) ** k * v_coeff(D, J, k) for k in range(J + 1)) == 1  # P_J(-1) = +1
    for n in range(1, 13):
        for J in range(0, 81, 2):
            k = kappa(D, n, J)
            if J < n:
                ok_low &= k == -1
            else:
                ok_high &= k > 0
                ok_mono &= kappa(D, n, J + 2) > k
check_true("sum_k (-1)^k v_(J,k) = P_J(-1) = 1 for even J (D=4..10, J<=40)", ok_alt)
check_true("kappa_n(J) = -1 exactly for all even J < n (n<=12, D=4..10)", ok_low)
check_true("kappa_n(J) > 0 and strictly increasing for even J >= n (n<=12, J<=80, D=4..10)", ok_high and ok_mono)

# proof ingredients:  P_J - P_{J-2} = (2J+D-5)/(D-2) (x^2-1) P^{(D+2)}_{J-2},  and
#   kappa_n(J) = v_{J,n} + q_{J,n} - 1,  q_{J,n} = 4 sum_{j=2,4..J} (2j+D-5)/(D-2) v^{(D+2)}_{j-2,n-1} >= 0
from vs_common import gegenbauer_poly

xs_ = sp.Symbol("x")
ok_id = ok_kq = ok_v = True
for D in (4, 5, 6, 10):
    for J in range(2, 15, 2):
        lhs = gegenbauer_poly(D, J).as_expr() - gegenbauer_poly(D, J - 2).as_expr()
        rhs = sp.Rational(2 * J + D - 5, D - 2) * (xs_**2 - 1) * gegenbauer_poly(D + 2, J - 2).as_expr()
        ok_id &= sp.expand(lhs - rhs) == 0
for D in DIMS:
    for J in range(0, 41, 2):
        for n in range(1, 13):
            q = 4 * sum(Fraction(2 * j + D - 5, D - 2) * v_coeff(D + 2, j - 2, n - 1) for j in range(2, J + 1, 2))
            ok_kq &= kappa(D, n, J) == v_coeff(D, J, n) + q - 1
            if 1 <= n <= J:
                ok_v &= v_coeff(D, J, n) > 1
check_true("P_J^(D) - P_(J-2)^(D) = (2J+D-5)/(D-2) (x^2-1) P_(J-2)^(D+2)  (D=4,5,6,10; J<=14)", ok_id)
check_true("kappa_n(J) = v_(J,n) + q_(J,n) - 1 with q_(J,n) = 4 sum_j (2j+D-5)/(D-2) v^(D+2)_(j-2,n-1) (exact; n<=12, J<=40, D=4..10)", ok_kq)
check_true("v_(J,n) > 1 for 1 <= n <= J", ok_v)

Dd = sp.Symbol("D", positive=True)


def v_sym(Jv, l):
    cas = Jv * (Jv + Dd - 3)
    num = sp.Integer(1)
    for q in range(l):
        num *= cas - q * (q + Dd - 3)
    return num / (sp.factorial(l) * sp.rf((Dd - 2) / 2, l))


k1 = sp.simplify(2 * v_sym(2, 1) - 1)
k2 = sp.simplify(2 * v_sym(2, 2) - v_sym(2, 1) - 1)
k3 = sp.simplify(2 * v_sym(4, 3) - v_sym(4, 2) + v_sym(4, 1) - 1)
check_true("kappa_1(J=2) = (7D-6)/(D-2)", sp.simplify(k1 - (7 * Dd - 6) / (Dd - 2)) == 0)
check_true("kappa_2(J=2) = (3D-2)/(D-2)", sp.simplify(k2 - (3 * Dd - 2) / (Dd - 2)) == 0)
print("  kappa_3(J=4) =", sp.factor(k3))

# VS: low-spin shares of the mass moments versus the bounds
print("  VS low-spin shares  f_n := <m^(-2(n+1))>_{J<n} / <m^(-2(n+1))>   (bound: f_n >= kappa_min/(1+kappa_min))")
ok_share = True
for D in (4, 10):
    for n in (1, 2, 3):
        Jmin = n if n % 2 == 0 else n + 1
        kmin = kappa(D, n, Jmin)
        bound = kmin / (1 + kmin)
        low = tot = mp.mpf(0)
        for lvl in range(1, 26):
            cw = vs_partial_waves(D, lvl)
            for J, c in cw.items():
                w = mp.mpf(sp.N(c, 30)) / mp.mpf(lvl) ** (n + 1)
                tot += w
                if J < n:
                    low += w
        tot_exact = mp.zeta(n + 3)  # sum_n n^{-2} n^{-(n+1)}
        share = 1 - (tot - low) / tot_exact  # levels > 25 contribute < 1e-6 to the high-spin part
        ok_share &= share >= mp.mpf(bound.numerator) / bound.denominator
        print(f"    D={D} n={n}: share = {mp.nstr(share, 8)}  >=  bound {bound} = {mp.nstr(mp.mpf(bound.numerator) / bound.denominator, 8)}")
check_true("VS low-spin shares satisfy the spin-tower bounds (D=4,10; n=1,2,3)", ok_share)

# =====================================================================
# F4. Askey-type positive-definiteness inputs for the smeared gravity functionals
# =====================================================================
print("\n== F4: Askey / Schoenberg inputs ==")
mp.mp.dps = 20


def P(D, J, x):
    return mp.hyp2f1(-J, J + D - 3, mp.mpf(D - 2) / 2, (1 - x) / 2)


# (a) truncated powers on the sphere: int_0^{theta_h} (h - 2 sin(theta/2))^nu P_J(cos theta) sin^{D-3} theta dtheta >= 0
for (D, nu) in [(5, 3), (4, 2), (6, 3), (10, 5)]:
    worst = None
    for h in (mp.mpf("0.2"), mp.mpf("0.7"), mp.mpf("1.3"), mp.mpf("1.8"), 2):
        th = 2 * mp.asin(mp.mpf(h) / 2)
        for J in range(0, 41):
            val = mp.quad(lambda t: (h - 2 * mp.sin(t / 2)) ** nu * P(D, J, mp.cos(t)) * mp.sin(t) ** (D - 3), mp.linspace(0, th, 2 + J // 2))
            rel = val / mp.quad(lambda t: (h - 2 * mp.sin(t / 2)) ** nu * mp.sin(t) ** (D - 3), [0, th])
            if worst is None or rel < worst[0]:
                worst = (rel, h, J)
    check_true(f"(h - chord)_+^{nu} has non-negative P^({D})_J coefficients, J<=40 (Askey exponent nu=floor((D-1)/2)+1)", worst[0] > -mp.mpf(10) ** -15, f"[min normalised coeff {mp.nstr(worst[0], 3)} at h={worst[1]}, J={worst[2]}]")

# below the Askey exponent positivity fails: (h - chord)_+^1 on S^3
h = mp.mpf(1)
th = 2 * mp.asin(h / 2)
vals = [mp.quad(lambda t: (h - 2 * mp.sin(t / 2)) * P(5, J, mp.cos(t)) * mp.sin(t) ** 2, mp.linspace(0, th, 2 + J // 2)) for J in range(0, 31)]
check_true("sharpness: (h - chord)_+^1 on S^3 has a negative coefficient", min(vals) < 0, f"[min {mp.nstr(min(vals), 3)}]")

# (b) derivative conditions for the two certified weights
p, z = sp.symbols("p z", positive=True)
a_ = sp.Rational(9, 10)
y_ = p**2 * z
phi5 = (1 - p / a_) ** 4 * (2 - y_) * (1 + z - y_) / (1 - y_) ** sp.Rational(3, 2)
d4 = sp.lambdify((p, z), sp.diff(phi5, p, 4), "mpmath")
phi4 = (1 - p) ** 3 * (2 - y_) * (1 + z - y_) / (1 - y_)
d3 = sp.lambdify((p, z), sp.diff(phi4, p, 3), "mpmath")
m5 = min(d4(mp.mpf(i) / 60 * mp.mpf(9) / 10, mp.mpf(j) / 60) for i in range(0, 61) for j in range(1, 61))
m4 = min(-d3(mp.mpf(i) / 60, mp.mpf(j) / 60) for i in range(0, 60) for j in range(1, 61))
check_true("D>=5 profile Phi_5 = (1-p/a)^4 (2-y)(1+z-y)/(1-y)^(3/2), a=9/10: d^4 Phi_5/dp^4 >= 0 on [0,a]x(0,1]", m5 >= 0, f"[grid min {mp.nstr(m5, 5)}]")
check_true("D=4 profile Phi_4 = (1-p)^3 (2-y)(1+z-y)/(1-y): -d^3 Phi_4/dp^3 >= 0 on [0,1)x(0,1]", m4 >= 0, f"[grid min {mp.nstr(m4, 5)}]")

# (c) Jacobians: p^2 dp = sin^2(theta) dtheta / (8 z^{3/2} sqrt(1-y)),  p dp = sin(theta) dtheta / (4 z)
th_, zz = sp.symbols("theta z", positive=True)
pp = sp.sin(th_ / 2) / sp.sqrt(zz)
yy = sp.sin(th_ / 2) ** 2
j5 = sp.simplify(pp**2 * sp.diff(pp, th_) - sp.sin(th_) ** 2 / (8 * zz ** sp.Rational(3, 2) * sp.cos(th_ / 2)))
j4 = sp.simplify(pp * sp.diff(pp, th_) - sp.sin(th_) / (4 * zz))
check_true("Jacobians for the S^3 and S^2 rewritings", j5 == 0 and j4 == 0)

# general D: p^{D-3} dp = sin^{D-3}(theta) dtheta / (2^{D-2} z^{(D-2)/2} (1-y)^{(D-4)/2})
okj = True
for Dv in (4, 5, 6, 7, 10):
    expr = pp ** (Dv - 3) * sp.diff(pp, th_) - sp.sin(th_) ** (Dv - 3) / (2 ** (Dv - 2) * zz ** sp.Rational(Dv - 2, 2) * sp.cos(th_ / 2) ** (Dv - 4))
    okj &= abs(sp.N(expr.subs({th_: sp.Rational(7, 10), zz: sp.Rational(3, 5)}), 30)) < 1e-25 and abs(sp.N(expr.subs({th_: sp.Rational(23, 10), zz: sp.Rational(1, 7)}), 30)) < 1e-25
check_true("general-D Jacobian p^(D-3) dp = sin^(D-3)(theta) dtheta / (2^(D-2) z^((D-2)/2) (1-y)^((D-4)/2)), D=4,5,6,7,10", okj)

# (d) Taylor representation with zero endpoint data: phi(p) = int_p^a (h-p)^3/3! phi''''(h) dh
f = sp.lambdify((p, z), phi5, "mpmath")
for (p0, z0) in [(mp.mpf("0.2"), mp.mpf("0.9")), (mp.mpf("0.55"), mp.mpf("0.3"))]:
    rep = mp.quad(lambda hh: (hh - p0) ** 3 / 6 * d4(hh, z0), [p0, mp.mpf(9) / 10])
    check(f"Phi_5 = int_p^a (h-p)^3/6 Phi_5''''(h) dh at (p,z)=({p0},{z0})", rep, f(p0, z0), tol=mp.mpf(10) ** -14)

# =====================================================================
# F5. Smeared improved-B_0 series of smearing_4d.md Sec. 2
# =====================================================================
print("\n== F5: series for the smeared improved B_0 kernel ==")


def I_closed(D, n, J, m2, q):
    tot = mp.mpf(0)
    for j in range(J + 1):
        c = mp.rf(-J, j) * mp.rf(J + D - 3, j) / (mp.rf(mp.mpf(D - 2) / 2, j) * mp.factorial(j))
        tot += c * (q * q / m2) ** j / (n + 1 + 2 * j)
    return q ** (n + 1) * tot


for (D, n, J, m2, q) in [(4, 1, 2, mp.mpf("1.3"), mp.mpf("0.9")), (5, 2, 4, mp.mpf(2), mp.mpf("0.8")), (10, 3, 6, mp.mpf("1.1"), mp.mpf("0.7"))]:
    zq = 1 / m2
    direct = mp.quad(lambda pv: pv**n * ((2 * m2 - pv * pv) / (m2 * (m2 - pv * pv)) * P(D, J, 1 - 2 * pv * pv / m2) - 2 * pv**4 / (m2 * (m2 * m2 - pv**4))), mp.linspace(0, q, 6))
    ser = mp.nsum(lambda r: zq ** (r + 2) * (2 * m2 * I_closed(D, n + 2 * int(r), J, m2, q) - I_closed(D, n + 2 * int(r) + 2, J, m2, q)) - 2 * zq ** (2 * r + 3) * q ** (n + 4 * r + 5) / (n + 4 * r + 5), [0, mp.inf])
    check(f"Psi_0[p^{n}] series == quadrature (D={D}, J={J}, m^2={m2}, q={q})", ser, direct, tol=mp.mpf(10) ** -13)

print("\n" + ("ALL CHECKS PASSED" if not FAILS else f"{len(FAILS)} FAILURES: {FAILS}"))
sys.exit(1 if FAILS else 0)
