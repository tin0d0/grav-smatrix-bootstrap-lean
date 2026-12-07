"""Numerical verification of theory/mixed_system.md.  Run from theory/verify/:

    ../../python/.venv/bin/python verify_mixed.py
"""
import sys
from fractions import Fraction
from math import factorial, gamma

import mpmath as mp
import numpy as np
from scipy.optimize import linprog

mp.mp.dps = 30
FAILS = []


def check(name, lhs, rhs, tol=mp.mpf(10) ** -12):
    err = abs(lhs - rhs)
    ok = err <= tol * max(1, abs(rhs))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: |diff| = {mp.nstr(err, 3)}")
    if not ok:
        FAILS.append(name)


def check_true(name, cond, info=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {info}")
    if not cond:
        FAILS.append(name)


def pmul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


_GEG = {}


def geg_polys(D, Jmax):
    """Coefficient lists (in x) of P_J^{(D)}, P_J(1)=1: (J+D-3) P_{J+1} = (2J+D-3) x P_J - J P_{J-1}."""
    ps = _GEG.setdefault(D, [[Fraction(1)], [Fraction(0), Fraction(1)]])
    while len(ps) <= Jmax:
        J = len(ps) - 1
        a = [Fraction(0)] + [Fraction(2 * J + D - 3, J + D - 3) * c for c in ps[J]]
        b = [Fraction(J, J + D - 3) * c for c in ps[J - 1]] + [Fraction(0)] * 2
        ps.append([ai - bi for ai, bi in zip(a, b)])
    return ps


def project(D, poly):
    """Gegenbauer coefficients {J: c_J} of a polynomial given by its coefficient list in x."""
    rem = list(poly)
    ps = geg_polys(D, len(rem) - 1)
    out = {}
    for J in range(len(rem) - 1, -1, -1):
        c = rem[J] / ps[J][J]
        out[J] = c
        if c:
            for i, pc in enumerate(ps[J]):
                rem[i] -= c * pc
    return out


_RES = {}


def residue_poly(k, n):
    """-Res_{s=n} f^{(k)} as a polynomial in x (t = n(x-1)/2); k = 0 is Virasoro-Shapiro.
    f^{(k)} = -prod_{x=s,t,u} Gamma(k-x)/Gamma(k+1+x)."""
    if (k, n) in _RES:
        return _RES[(k, n)]
    if n < k or n < 1:
        return [Fraction(0)]
    poly = [Fraction((-1) ** k, factorial(n - k) * factorial(n + k))]
    h = Fraction(n, 2)
    for j in range(1, n):
        poly = pmul(poly, [j - k - h, h])
        poly = pmul(poly, [j + k - h, h])
    _RES[(k, n)] = poly
    return poly


_PW = {}


def pw(D, k, n):
    if (D, k, n) not in _PW:
        _PW[(D, k, n)] = project(D, residue_poly(k, n))
    return _PW[(D, k, n)]


_RAB = {}


def residue_ab(a, b, n):
    """-Res_{s=n} V_{a,b} = (-1)^(n-a) (b-n-t)_m (b+t)_m / ((n-a)! (n+b-1)!),  m = n+a-b, as a polynomial in x."""
    if (a, b, n) in _RAB:
        return _RAB[(a, b, n)]
    if n < a:
        return [Fraction(0)]
    m = n + a - b
    poly = [Fraction((-1) ** (n - a), factorial(n - a) * factorial(n + b - 1))]
    h = Fraction(n, 2)
    for i in range(m):
        poly = pmul(poly, [b - n + i + h, -h])      # (b-n-t+i),  t = h(x-1)
        poly = pmul(poly, [b + i - h, h])           # (b+t+i)
    _RAB[(a, b, n)] = poly
    return poly


def pairs(K):
    return [(a, b) for b in range(2, K + 2) for a in range((b + 1) // 2, b)]



def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def q_vs(n):
    """q_n(x) for h_VS:  -Res_{s=n} h = (tu)^2 q_n,  q_n = -[(t+1)_{n-2}/(n-1)!]^2,  t = -(n-1)(1-x)/2."""
    h = Fraction(n - 1, 2)
    p = [Fraction(1, factorial(n - 1))]
    for j in range(1, n - 1):
        p = pmul(p, [j - h, h])
    return [-c for c in pmul(p, p)]


def q_dh(n):
    """q_n(x) for dh = (stu)^2 prod Gamma(2-x)/Gamma(3+x):  (-1)^n n^2 (u+3)_{n-2} (t+3)_{n-2}/((n-2)!(n+2)!)."""
    h = Fraction(n - 1, 2)
    p = [Fraction((-1) ** n * n * n, factorial(n - 2) * factorial(n + 2))]
    for j in range(n - 2):
        p = pmul(p, [3 + j - h, h])       # t + 3 + j
        p = pmul(p, [3 + j - h, -h])      # u + 3 + j,  u = -(n-1)(1+x)/2
    return p


# =====================================================================
print("== M1: partial waves of gg -> gX1 are D=8 Gegenbauer coefficients of q_n ==")
x0 = mp.mpf("0.37")
for k in (0, 2, 5):
    geg = sum(mp.mpf(c.numerator) / c.denominator * x0**i for i, c in enumerate(geg_polys(8, k)[k]))
    check(f"P_k^(D=8) = Jacobi P_k^(2,2) normalised to 1 at x=1, k={k}  (d^J_(0,2) ~ (1-x^2) P^(2,2)_(J-2))", geg, mp.jacobi(k, 2, 2, x0) / mp.jacobi(k, 2, 2, 1))
tt = mp.mpf("-0.83")
for n in (2, 3, 5):
    uu = 1 - n - tt
    xx = 1 + 2 * tt / (n - 1)
    num = mp.mpf("1e-14") * mp.fprod([mp.gamma(1 - y) / mp.gamma(y) for y in (n - mp.mpf("1e-14"), tt, 1 - n + mp.mpf("1e-14") - tt)])
    val = (tt * uu) ** 2 * sum(mp.mpf(c.numerator) / c.denominator * xx**i for i, c in enumerate(q_vs(n)))
    check(f"-Res_(s={n}) h_VS = (tu)^2 q_n(x), x = 1 + 2t/(n-1)", num, val, tol=mp.mpf("1e-9"))
same, odd, top = True, True, True
for n in range(2, 25):
    pr = project(8, q_vs(n))
    same &= all(pr[k] < 0 for k in range(0, 2 * n - 3, 2))
    odd &= all(pr[k] == 0 for k in range(1, 2 * n - 3, 2))
    top &= max(k for k in pr if pr[k] != 0) == 2 * n - 4
check_true("h_VS, 2 <= n <= 24: only even J, J_max = 2n-2, and all coefficients have the same sign", same and odd and top)
ok = True
for n in range(2, 25):
    a, b = project(8, q_dh(n)), project(8, q_vs(n))
    ok &= a[2 * n - 4] / b[2 * n - 4] == -Fraction(n * (n - 1), (n + 1) * (n + 2))
check_true("leading trajectory of dh relative to h_VS is -n(n-1)/((n+1)(n+2))", ok)

# =====================================================================
print("\n== M2: the superconvergence sum rule of gg -> gX1 ==")


def Rh(n, t):
    return -(mp.rf(t, n) / mp.factorial(n - 1)) ** 2


def Rdh(n, t):
    u = 1 - n - t
    return (-1) ** n * n**2 * (t * u) ** 2 * mp.rf(u + 3, n - 2) * mp.rf(t + 3, n - 2) / (mp.factorial(n - 2) * mp.factorial(n + 2))


for t, tol in ((mp.mpf("-1.6"), mp.mpf("1e-3")), (mp.mpf("-2.35"), mp.mpf("1e-9")), (mp.mpf("-3.1"), mp.mpf("1e-9"))):   # terms ~ n^(2t+1): slow near t = -1
    tail = mp.nsum(lambda n: Rh(int(n), t) * (2 * n - 1 + t), [2, mp.inf])
    check(f"t={t}: sum_(n>=2) R_n(t)(2n-1+t) = t^2 (1+t)  (level-1 term, fixed by the equivalence principle)", tail, t**2 * (1 + t), tol=tol)
    check(f"   and the deformation dh obeys the homogeneous rule", mp.nsum(lambda n: Rdh(int(n), t) * (2 * n - 1 + t), [2, mp.inf]), 0, tol=tol)
t = mp.mpf("-0.8")
part = [sum(Rh(n, t) * (2 * n - 1 + t) for n in range(1, N)) for N in (2000, 8000)]
check_true("for -1 < t the sum diverges (no rule): partial sums at N=2000, 8000", abs(part[1]) > 1.2 * abs(part[0]), f"({mp.nstr(part[0], 6)}, {mp.nstr(part[1], 6)})")

# =====================================================================
print("\n== M3: leading-trajectory ratios of the targets (D-independent) ==")
ok1, ok2 = True, True
for n in range(2, 20):
    base = project(4, residue_poly(0, n))
    sat = project(4, residue_ab(1, 2, n))
    h = Fraction(n, 2)
    Wp = [(1 + n) * c for c in pmul(pmul(residue_ab(2, 4, n), [1 - h, h]), [1 - h, -h])]
    w = project(4, Wp)
    J = 2 * n - 2
    ok1 &= sat[J] / base[J] == Fraction(n, n + 1)          # f_sat1 = f_VS - eps V_{1,2}:  ratio 1 - eps n/(n+1)
    ok2 &= w[J] / base[J] == -Fraction(n * (n - 1), (n + 2) * (n + 3))
check_true("f_sat1 = f_VS - eps V_{1,2}: rho_lead/rho_lead^VS = 1 - eps n/(n+1)", ok1)
check_true("f_VS + c W: rho_lead/rho_lead^VS = 1 - c n(n-1)/((n+2)(n+3))", ok2)

# =====================================================================
print("\n== M4: the leading-trajectory condition (c_T/c_VS)^2 <= (rho_T/rho_VS)(rho^k_T/rho^k_VS) with k = k_VS ==")
rW = lambda n: Fraction(n * (n - 1), (n + 2) * (n + 3))
rd = lambda n: Fraction(n * (n - 1), (n + 1) * (n + 2))
check_true("survivor, any 0 < c <= 1, h = h_VS: violated at every level (so h or k must differ from the string's)", all(1 > 1 - Fraction(1, 100) * rW(n) for n in range(2, 400)))
check_true("survivor at c = 1 with h = h_VS + dh: satisfied for 2 <= n <= 4000", all((1 - rd(n)) ** 2 <= 1 - rW(n) for n in range(2, 4001)))
check_true("survivor, 0 < c <= 1 with h = h_VS + c dh: satisfied for 2 <= n <= 4000 (c = 1/100, 1/10, 1/2, 1)", all((1 - c * rd(n)) ** 2 <= 1 - c * rW(n) for c in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 2), Fraction(1)) for n in range(2, 4001)))
check_true("   (h_VS + (c/2) dh is not enough at large n)", any((1 - Fraction(1, 20) * rd(n)) ** 2 > 1 - Fraction(1, 10) * rW(n) for n in range(2, 4001)))
lo = max((1 - 1 / mp.sqrt(n + 1)) / mp.mpf(rd(n).numerator) * rd(n).denominator for n in range(2, 4001))
hi = min((1 + 1 / mp.sqrt(n + 1)) / mp.mpf(rd(n).numerator) * rd(n).denominator for n in range(2, 4001))
check_true("f_sat1 at eps = 1 with h = h_VS + c' dh: no single c' works (n=2 needs c' >= 2.54, large n needs c' -> 1)", lo > hi, f"(needs {mp.nstr(lo, 5)} <= c' <= {mp.nstr(hi, 5)})")

# =====================================================================
print("\n== M5: no deformation with unchanged levels 0, 1 raises every J >= 2 spectral density ==")
N = 24
for D in (4, 10):
    for K in (3, 5):
        prs = [(a, b) for (a, b) in pairs(K) if a >= 2]
        R2, R0 = [], []
        for n in range(2, N + 1):
            base = project(D, residue_poly(0, n))
            projs = [project(D, residue_ab(a, b, n)) if n >= a else {} for (a, b) in prs]
            for J in range(0, 2 * n - 1, 2):
                (R0 if J == 0 else R2).append([float(pr.get(J, 0) / base[J]) for pr in projs])
        R2, R0 = np.array(R2), np.array(R0)
        g0 = np.array([(gamma(a) / gamma(b)) ** 3 for (a, b) in prs])
        A = np.vstack([-R2, -R0])
        bb = np.concatenate([np.zeros(len(R2)), np.ones(len(R0))])
        ext = []
        for obj in list(np.eye(len(prs))) + [g0]:
            for sg in (1, -1):
                res = linprog(-sg * obj, A_ub=A, b_ub=bb, bounds=[(None, None)] * len(prs), method="highs")
                ext.append(abs(res.fun) if res.status == 0 else np.inf)
        check_true(f"D={D}, defect <= {K} ({len(prs)} directions with a >= 2), n <= {N}: the cone is {{0}}", max(ext) < 1e-7, f"(largest |coefficient| or |g0 shift| reachable: {max(ext):.2e})")
pat = []
for n in range(2, 8):
    base = project(10, residue_poly(0, n))
    hh = Fraction(n, 2)
    w = project(10, [(1 + n) * c for c in pmul(pmul(residue_ab(2, 4, n), [1 - hh, hh]), [1 - hh, -hh])])
    pat.append("".join("+" if w[J] / base[J] > 0 else "-" for J in range(2, 2 * n - 1, 2)))
check_true("the J >= 2 partial waves of W have both signs at every level n >= 3 (signs for J = 2, 4, ... at n = 2..7)", all("+" in p and "-" in p for p in pat[1:]), f"({' | '.join(pat)})")

print("\n" + "=" * 70)
if FAILS:
    print(f"{len(FAILS)} FAILED:")
    for f in FAILS:
        print("   ", f)
    sys.exit(1)
print("ALL CHECKS PASSED")
