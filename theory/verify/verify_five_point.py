"""Numerical verification of theory/five_point.md.  Run from theory/verify/:

    ../../python/.venv/bin/python verify_five_point.py
"""
import random
import sys

import mpmath as mp

from vs_common import f_vs

mp.mp.dps = 30
FAILS = []
Z3, Z5 = mp.zeta(3), mp.zeta(5)
random.seed(7)


def check(name, lhs, rhs, tol=mp.mpf(10) ** -20):
    err = abs(lhs - rhs)
    ok = err <= tol * max(1, abs(rhs))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {mp.nstr(err, 3)}")
    if not ok:
        FAILS.append(name)


def check_true(name, cond, info=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {info}")
    if not cond:
        FAILS.append(name)


def f_scaled(L, s, t):
    """Virasoro-Shapiro with lowest mass^2 = 1/L, unit graviton pole."""
    return L**3 * f_vs(L * s, L * t)


# =====================================================================
print("== P1: the one-parameter family of string amplitudes ==")
s0, t0 = mp.mpf("0.013"), mp.mpf("-0.021")
u0 = -s0 - t0
sig2, sig3 = s0**2 + t0**2 + u0**2, s0 * t0 * u0
for L in (mp.mpf(1), mp.mpf("0.6")):
    low = 1 / sig3 + 2 * Z3 * L**3 + Z5 * L**5 * sig2 + 2 * Z3**2 * L**6 * sig3
    check(f"L={L}: f_L = 1/(stu) + 2 zeta(3) L^3 + zeta(5) L^5 sigma2 + 2 zeta(3)^2 L^6 sigma3 + O(p^8)", f_scaled(L, s0, t0), low, tol=mp.mpf("1e-10"))
L = mp.mpf("0.6")
check_true("f_L has its first pole at s = 1/L >= 1", abs(f_scaled(L, 1 / L + mp.mpf("1e-12"), mp.mpf("-0.3"))) > mp.mpf("1e9") and abs(f_scaled(L, mp.mpf(1), mp.mpf("-0.3"))) < 10)

# =====================================================================
print("\n== P2: product theories and the universal graviton ==")
for N in (2, 3, 5):
    kap = [mp.mpf(random.uniform(0.3, 3)) for _ in range(N)]
    kappa = 1 / mp.sqrt(sum(1 / k**2 for k in kap))
    a = [kappa / k for k in kap]
    check(f"N={N}: sum a_i^2 = 1 for a_i = kappa/kappa_i, 1/kappa^2 = sum 1/kappa_i^2", sum(x**2 for x in a), 1)
    ok = all(abs(a[i] ** n * kap[i] ** (n - 2) - kappa ** (n - 2) * a[i] ** 2) < mp.mpf(10) ** -22 for i in range(N) for n in range(3, 9))
    check_true("   n-point weight a_i^n kappa_i^(n-2) = kappa^(n-2) a_i^2 for n = 3..8 (same convex weights at every multiplicity)", ok)
    # an orthogonal massless state
    b = [mp.mpf(random.uniform(-1, 1)) for _ in range(N)]
    dot = sum(x * y for x, y in zip(a, b))
    b = [y - dot * x for x, y in zip(a, b)]
    nb = mp.sqrt(sum(y**2 for y in b))
    b = [y / nb for y in b]
    check("   M_3(g,g,g_perp) = sum a_i^2 b_i kappa_i = 0", sum(a[i] ** 2 * b[i] * kap[i] for i in range(N)), 0)
    check("   M_3(g,g,g) = sum a_i^3 kappa_i = kappa", sum(a[i] ** 3 * kap[i] for i in range(N)), kappa)
    # a non-universal superposition: the 3-point coupling is too small for the 4-point pole
    c = [mp.mpf(random.uniform(0.1, 1)) for _ in range(N)]
    nc = mp.sqrt(sum(x**2 for x in c))
    c = [x / nc for x in c]
    check_true("   generic superposition: (sum c_i^3 kappa_i)^2 < sum c_i^4 kappa_i^2 (a second graviton is exchanged at four points)", sum(c[i] ** 3 * kap[i] for i in range(N)) ** 2 < sum(c[i] ** 4 * kap[i] ** 2 for i in range(N)))

# =====================================================================
print("\n== P3: the six-point three-particle massless channel sees the mixture ==")
w = [mp.mpf("0.3"), mp.mpf("0.45"), mp.mpf("0.25")]
Ls = [mp.mpf(1), mp.mpf("0.7"), mp.mpf("0.4")]
kinL, kinR = (mp.mpf("0.31"), mp.mpf("-0.12")), (mp.mpf("-0.27"), mp.mpf("0.44"))
FL = [f_scaled(L, *kinL) for L in Ls]
FR = [f_scaled(L, *kinR) for L in Ls]
true_res = sum(wi * x * y for wi, x, y in zip(w, FL, FR))
single = sum(wi * x for wi, x in zip(w, FL)) * sum(wi * y for wi, y in zip(w, FR))
cov = sum(w[i] * w[j] * (FL[i] - FL[j]) * (FR[i] - FR[j]) for i in range(3) for j in range(i + 1, 3))
check("residue at s_123=0: sum w F_L F_R - (sum w F_L)(sum w F_R) = sum_{i<j} w_i w_j (F_i-F_j)_L (F_i-F_j)_R", true_res - single, cov)
check_true("   the defect is non-zero for distinct tensions", abs(cov) > mp.mpf("1e-3"))
mu3, mu6 = sum(wi * L**3 for wi, L in zip(w, Ls)), sum(wi * L**6 for wi, L in zip(w, Ls))
g0, g3 = 2 * Z3 * mu3, 2 * Z3**2 * mu6
check("   contact level: g3 - g0^2/2 = 2 zeta(3)^2 Var_w(L^3)", g3 - g0**2 / 2, 2 * Z3**2 * (mu6 - mu3**2))

# =====================================================================
print("\n== P4: the string lamppost (convex hull of rescaled Virasoro-Shapiro, gap >= 1) ==")
ok = True
for _ in range(4000):
    N = random.randint(1, 6)
    ws = [random.random() for _ in range(N)]
    tot = sum(ws)
    ws = [x / tot for x in ws]
    Lr = [random.random() ** random.choice((0.3, 1, 3)) for _ in range(N)]
    m3, m5, m6 = (sum(wi * L**k for wi, L in zip(ws, Lr)) for k in (3, 5, 6))
    g0, g2, g3 = 2 * float(Z3) * m3, float(Z5) * m5, 2 * float(Z3) ** 2 * m6
    ok &= g0 <= 2 * float(Z3) + 1e-12 and g3 >= g0**2 / 2 - 1e-12 and g3 <= float(Z3) * g0 + 1e-12
    ok &= g2 <= float(Z5) / (2 * float(Z3)) * g0 + 1e-12 and g3 * float(Z5) <= 2 * float(Z3) ** 2 * g2 + 1e-12
check_true("4000 random mixtures: g0 <= 2 zeta(3);  g0^2/2 <= g3 <= zeta(3) g0;  g2 <= zeta(5)/(2 zeta(3)) g0;  g3 <= (2 zeta(3)^2/zeta(5)) g2", ok)
print(f"      lamppost ceilings: g0 <= {mp.nstr(2 * Z3, 8)}, g3/g0 <= {mp.nstr(Z3, 8)}, g2/g0 <= {mp.nstr(Z5 / (2 * Z3), 8)}")
check_true("the D=10 bootstrap tip g3/g0 in [1.2214300, 1.2214792] and the class-A_5 point 1.2179445 lie outside the lamppost (zeta(3) = 1.2020569)", Z3 < mp.mpf("1.2179445"))
for eps in (mp.mpf("0.5"), mp.mpf(1)):
    g0e, g3e = 2 * Z3 - eps, 2 * Z3**2 + eps * (1 - 2 * Z3)
    g2e = Z5 - eps / 2
    m3, m5, m6 = g0e / (2 * Z3), g2e / Z5, g3e / (2 * Z3**2)
    inside = m6 <= m5 <= m3 <= 1 and m6 >= m3**2 and m5 >= m3 ** (mp.mpf(5) / 3) and m5 <= m3 ** (mp.mpf(1) / 3) * m6 ** (mp.mpf(2) / 3)
    check_true(f"f_sat1(eps={eps}): (g0,g2,g3) passes the moment inequalities of the lamppost (g3/g0 = {mp.nstr(g3e / g0e, 7)} < zeta(3), g3 > g0^2/2): low-energy data do not tell it apart", inside)
g0e, g3e = 2 * Z3 + mp.mpf(3) / 16, 2 * Z3**2 - mp.mpf(3) / 16 * (1 - 2 * Z3)
check_true("f_sat1(eps=-3/16): g3 < g0^2/2, below every product of theories obeying the relation", g3e < g0e**2 / 2)

# =====================================================================
print("\n== P5: worldsheet properties are single-tension properties ==")
mix = lambda s, t: mp.mpf("0.5") * f_vs(s, t) + mp.mpf("0.5") * f_scaled(mp.mpf("0.6"), s, t)
check_true("the mixture (f_VS + f_0.6)/2 does not vanish on t=-1 (no hidden zero) and has poles off the integers", abs(mix(mp.mpf("0.37"), mp.mpf(-1) + mp.mpf("1e-25"))) > mp.mpf("1e-3") and abs(mix(1 / mp.mpf("0.6") + mp.mpf("1e-12"), mp.mpf("-0.3"))) > mp.mpf("1e9"))

print("\n" + "=" * 70)
if FAILS:
    print(f"{len(FAILS)} FAILED:")
    for f in FAILS:
        print("   ", f)
    sys.exit(1)
print("ALL CHECKS PASSED")
