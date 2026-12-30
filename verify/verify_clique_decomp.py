#!/usr/bin/env python3
"""
Exact rational and integer verification suite for:
"Fractional Clique Decompositions via Simultaneous Vertex-and-Edge Reweighting"

Standard-library only (fractions.Fraction, json, math, itertools, os).
Zero floating-point assumptions in any certificate decision.
Zero external LP/SDP solver dependencies (replays stored exact certificates in certs/).
All checks use explicit runtime guards (safe even under `python3 -O -W error`).
"""

import json
import os
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(os.path.dirname(SCRIPT_DIR), "certs")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Gate 1: Upgraded Coupled General-r Engine (r = 4..24), Bridge (r = 25..28),
#         and Infinite Tails (1 - 0.436/r, 1 - 0.428/r, 1 - 0.46/(r+600), c_0)
# ---------------------------------------------------------------------------

# (r, 10^6 d, 10^6 z, 10^5 L, 10^3 lam, 10^4 kappa)
COUPLED_DP_ROWS = [
    (4, 136500, 68999, 18326, 775, 685),
    (5, 98083, 21673, 11152, 530, 430),
    (6, 77710, 12904, 8445, 475, 287),
    (7, 64809, 9353, 6896, 453, 215),
    (8, 55813, 7437, 5865, 443, 172),
    (9, 49133, 6231, 5122, 437, 143),
    (10, 43954, 5395, 4556, 434, 123),
    (11, 39809, 4778, 4109, 433, 108),
    (12, 36411, 4300, 3745, 432, 97),
    (13, 33566, 3918, 3444, 432, 87),
    (14, 31151, 3604, 3189, 432, 80),
    (15, 29071, 3341, 2971, 432, 74),
    (16, 27260, 3117, 2781, 432, 68),
    (17, 25667, 2924, 2615, 433, 64),
    (18, 24255, 2754, 2469, 433, 60),
    (19, 22994, 2605, 2338, 434, 56),
    (20, 21861, 2472, 2221, 434, 53),
    (21, 20837, 2352, 2115, 435, 50),
    (22, 19906, 2244, 2019, 435, 48),
    (23, 19056, 2147, 1932, 436, 45),
    (24, 18277, 2057, 1852, 436, 44),
]

COUPLED_SC_ROWS = [
    (4, 126040, 50161, 16120, 629, 677),
    (5, 92669, 18591, 10423, 480, 390),
    (6, 74313, 11574, 8036, 444, 260),
    (7, 62449, 8584, 6625, 431, 200),
    (8, 54067, 6924, 5671, 425, 161),
    (9, 47784, 5859, 4974, 422, 135),
    (10, 42877, 5111, 4439, 421, 117),
    (11, 38927, 4552, 4014, 421, 104),
    (12, 35672, 4116, 3667, 422, 93),
    (13, 32939, 3764, 3377, 422, 84),
    (14, 30609, 3473, 3132, 423, 77),
    (15, 28600, 3228, 2921, 424, 71),
    (16, 26847, 3019, 2738, 425, 66),
    (17, 25302, 2837, 2577, 426, 61),
    (18, 23930, 2678, 2435, 427, 58),
    (19, 22703, 2536, 2308, 427, 55),
    (20, 21598, 2410, 2194, 428, 52),
    (21, 20598, 2297, 2091, 429, 49),
    (22, 19689, 2194, 1997, 430, 47),
    (23, 18858, 2101, 1911, 431, 45),
    (24, 18096, 2015, 1833, 431, 43),
]

# Bridge rows (r = 25..28) for DP-conditional 1 - 0.436/r via standard StepCert
DP_BRIDGE_ROWS = [
    (25, 17551, 201200, 36844),
    (26, 16882, 193783, 33869),
    (27, 16263, 186920, 31289),
    (28, 15688, 180537, 29050),
]


def _q_poly(r: int, d: F, lam: F, kap: F, beta: F, zval: F) -> F:
    q = r - 2
    D = 1 - zval - 2 * d
    h = beta * (1 - zval - d) - d
    v = h / r
    S = D - 2 * v
    return h * (q * D - 2 * d) - kap * d * zval - lam * (v * (1 - 2 * d) - zval * (S - d))


def _check_cubic_bernstein(poly_fn, t0: F, t1: F, depth: int = 0):
    dt = (t1 - t0) / 3
    y0, y1, y2, y3 = (poly_fn(t0 + j * dt) for j in range(4))
    x1 = 27 * y1 - 8 * y0 - y3
    x2 = 27 * y2 - y0 - 8 * y3
    if min(y0, 2 * x1 - x2, 2 * x2 - x1, y3) > 0:
        return 1
    if depth >= 6:
        return None
    tm = (t0 + t1) / 2
    l_cnt = _check_cubic_bernstein(poly_fn, t0, tm, depth + 1)
    if l_cnt is None:
        return None
    r_cnt = _check_cubic_bernstein(poly_fn, tm, t1, depth + 1)
    if r_cnt is None:
        return None
    return l_cnt + r_cnt


def _verify_coupled_z_slice(r: int, d: F, L: F, lam: F, kap: F, beta: F, lo: F, hi: F, depth: int = 0):
    q = r - 2
    K = F(r * (q + 1), q)
    c = (1 - lam / r) * F(r, q)
    g = (r - 3 * lam) / 2
    n = 1 - lo
    D = 1 - hi - 2 * d
    v = (beta * (n - d) - d) / r
    # Exact quadratic Bernstein lower bound for Q(Z) on [lo, hi]
    q0 = _q_poly(r, d, lam, kap, beta, lo)
    q1 = _q_poly(r, d, lam, kap, beta, hi)
    qm = _q_poly(r, d, lam, kap, beta, (lo + hi) / 2)
    q_lo = min(q0, 2 * qm - (q0 + q1) / 2, q1)
    A = max(g * (v + w) ** 2 / (D + 2 * w) - kap * w for w in (F(0), L * d))
    f_val = r * d * d - K * d**4 / ((n - d) * (n - 2 * d) + d * d) - c * d**4 / (n * (n - d))
    B = (q_lo - f_val - A) / (r - 1)
    ok = B > 0
    leaves = 0
    if ok:
        for e in (0, 1):
            def poly_fn(t: F) -> F:
                u = t * d
                w = e * L * (d - u)
                P = u + v + w
                den = D + 2 * u + 2 * w
                return B * den - (d - u) * ((lam * u - kap * w - A) * den + g * P * P - lam * u * P)
            cnt = _check_cubic_bernstein(poly_fn, F(0), F(1))
            if cnt is None:
                ok = False
                break
            leaves += cnt
    if ok:
        return (1, leaves)
    require(depth < 10, f"coupled Bernstein depth exceeded at r={r} [{float(lo)}, {float(hi)}]")
    mid = (lo + hi) / 2
    z1, l1 = _verify_coupled_z_slice(r, d, L, lam, kap, beta, lo, mid, depth + 1)
    z2, l2 = _verify_coupled_z_slice(r, d, L, lam, kap, beta, mid, hi, depth + 1)
    return (z1 + z2, l1 + l2)


def _verify_coupled_row(r: int, d: F, z: F, L: F, lam: F, kap: F, beta: F):
    q = r - 2
    K = F(r * (q + 1), q)
    c = (1 - lam / r) * F(r, q)
    g = (r - 3 * lam) / 2
    N0 = 1 - z
    D0 = N0 - 2 * d
    h0 = beta * (N0 - d) - d
    S0 = D0 - 2 * h0 / r
    v0 = (beta * (1 - d) - d) / r
    require(h0 > 0 and S0 > d and g >= lam > 0 and 2 * lam <= r and q * D0 > 2 * d, f"r={r} signs")
    require((F(r - 1, 4) * d * d + d * z + v0) / S0 < z, f"r={r} box Z")
    require((1 - L) ** 2 * (1 + 2 * (d + v0) / S0) < 1, f"r={r} box L")
    require(r * d + F(r, 2) * (d + v0) ** 2 / S0 < q * D0 - 2 * d, f"r={r} f<1")
    require(r - 2 * K * d * d / ((N0 - d) * D0) - c / N0 * (2 * d * d / (N0 - d) + d) > 0, f"r={r} T-mono")
    require(r - 2 * K * d * d / ((N0 - d) * D0) ** 3 - 2 * c * d * d / (N0 - d) ** 3 > 0, f"r={r} a-convex")
    require(r * d * d - K * d**4 / ((N0 - d) * D0) - c * d**4 / (N0 * (N0 - d)) > F(r, 2) * d * d / S0, f"r={r} a=0")
    return _verify_coupled_z_slice(r, d, L, lam, kap, beta, F(0), z)


def _verify_step_cert(r: int, b: F, d: F, z: F, h: F) -> None:
    k = r - 2
    p = F(r - 1, 4) * d * d
    A = d + h / r
    D = 1 - z - 2 * d
    E = D + d
    s = D - 2 * h / r
    J = p + d * z + h / r
    V = (h / r) ** 2 + A * J
    require(0 < d < 1 and 0 < z < 1 and 0 < h < 1 and s > 0 and D > 0 and E > 0, f"StepCert signs r={r}")
    require(J <= z * s, f"StepCert J r={r}")
    require((r * d * d / (D + d * d) + (r * V / (2 * s) + 2 * d * h) / D) / k <= h, f"StepCert row_d r={r}")
    require((r * (A * A + A * J) / (2 * s) + 2 * d * h) / (k * E) <= h, f"StepCert row_0 r={r}")
    require((r * (d + A * A / (2 * s)) + 2 * h) / (k * D) <= 1, f"StepCert cap r={r}")
    require((d + h) / E <= b, f"StepCert link r={r}")


def gate1_coupled_rows_and_tails() -> None:
    print("[Gate 1] Verifying upgraded 42 coupled Bernstein rows + 4 bridge rows + 3 infinite tails...")
    specs = [
        ("Delcourt-Postle base 1/4", F(1, 4), COUPLED_DP_ROWS, F(436, 1000), 15),
        ("Self-contained base 43/200", F(43, 200), COUPLED_SC_ROWS, F(428, 1000), 12),
    ]
    for label, base, rows, c_unif, expected_min_r in specs:
        require(len(rows) == 21, f"{label} expected 21 rows")
        prev = base
        min_rd = None
        min_r = None
        tot_z, tot_c = 0, 0
        for idx, (r, d_i, z_i, L_i, l_i, k_i) in enumerate(rows):
            require(r == 4 + idx, f"row index mismatch {r}")
            d = F(d_i, 10**6)
            z = F(z_i, 10**6)
            L = F(L_i, 10**5)
            lam = F(l_i, 1000)
            kap = F(k_i, 10**4)
            zc, cc = _verify_coupled_row(r, d, z, L, lam, kap, prev)
            tot_z += zc
            tot_c += cc
            rd = r * d
            if min_rd is None or rd < min_rd:
                min_rd = rd
                min_r = r
            prev = d
        require(min_r == expected_min_r, f"{label} min_r={min_r} != {expected_min_r}")
        require(min_rd >= c_unif, f"{label} min_rd < c_unif")
        print(
            f"  PASS {label}: 21/21 coupled rows verified ({tot_z} Z-slices, {tot_c} cubic checks); "
            f"K4 <= {float(1 - F(rows[0][1], 10**6)):.6f}, K5 <= {float(1 - F(rows[1][1], 10**6)):.6f}, "
            f"min r*d = {float(min_rd):.6f} at r={min_r} (>= {float(c_unif):.3f})."
        )

    # Bridge rows r = 25..28 for DP-conditional 1 - 0.436/r
    prev = F(COUPLED_DP_ROWS[-1][1], 10**6)
    for r, d_i, z_i, h_i in DP_BRIDGE_ROWS:
        d = F(d_i, 10**6)
        _verify_step_cert(r, prev, d, F(z_i, 10**8), F(h_i, 10**8))
        require(r * d >= F(436, 1000), f"bridge r={r} below 0.436")
        prev = d
    require(prev >= F(436, 1000) / 28, "DP r=28 handoff failed")
    require(F(COUPLED_SC_ROWS[-1][1], 10**6) >= F(428, 1000) / 24, "SC r=24 handoff failed")

    # Infinite tails
    tails = [
        ("DP uniform c=0.436, r>=29", F(436, 1000), F(251, 5000), F(34987, 156250), F(1, 29)),
        ("SC uniform c=0.428, r>=25", F(428, 1000), F(61, 1250), F(279787, 1250000), F(1, 25)),
        ("Shifted c=0.46, L=600, r>=5000", F(46, 100), F(53, 1000), F(22397, 100000), F(1, 5000)),
    ]
    for label, c, Z, B, t in tails:
        D0 = 1 - (Z + 2 * c) * t
        s0 = D0 - 2 * B * t**3
        J0 = c * c / 4 + c * Z * t + B * t * t
        V0 = B * B * t**3 + (c + B * t * t) * J0
        require(D0 > 0 and s0 > 0, f"{label} signs")
        require(J0 <= Z * s0, f"{label} J0")
        require(c * c + V0 / (2 * s0) + 2 * c * B * t * t <= B * (1 - 2 * t) * D0, f"{label} row_d")
        require(((c + B * t * t) ** 2 + (c + B * t * t) * J0) / (2 * s0) + 2 * c * B * t * t <= B * (1 - 2 * t) * D0, f"{label} row_0")
        require(c * t + (c * t + B * t**3) ** 2 / (2 * s0) + 2 * B * t**3 <= (1 - 2 * t) * D0, f"{label} cap")
        require(B <= c * (1 - Z - c), f"{label} link")
    # Shifted handoff at r = 4999 from SC 0.428/r (even stronger than 0.4157/r)
    require(F(46, 100) * 4999 <= F(428, 1000) * 5599, "shifted tail handoff")
    # Asymptotic c_0 = (sqrt(352) - 16)/6
    f_c0 = lambda c: 2 * c + F(3, 8) * c * c - 1
    require(f_c0(F(460277, 1000000)) < 0 < f_c0(F(460278, 1000000)), "c_0 bracket")
    print("  PASS 4 DP bridge rows (r=25..28), all 3 infinite tails (0.436, 0.428, shifted 0.46), and c_0 bracket.")


# ---------------------------------------------------------------------------
# Gate 2: Self-Contained Triangle Base P_3(43/200)
# ---------------------------------------------------------------------------

def gate2_triangle_bernstein() -> None:
    print("[Gate 2] Verifying P_3(43/200) 34-leaf bivariate Bernstein certificate...")
    b = F(43, 200)
    P = {
        (3, 1): 200, (3, 0): -200,
        (2, 2): -1000, (2, 1): 600, (2, 0): 243,
        (1, 2): 1000, (1, 1): -800, (1, 0): -43,
        (0, 2): -157, (0, 1): 157,
    }
    for i in range(1, 5):
        for j in range(1, 4):
            x, y = F(i, 7), F(j, 7)
            expr = (1 - b - x) / x + (x - b) / y + (x - b) / (1 - x) + (y - b) / (1 - y) - 2
            cleared = expr * 200 * x * y * (1 - x) * (1 - y)
            poly_val = sum(coeff * (x**px) * (y**py) for (px, py), coeff in P.items())
            require(cleared == poly_val, "triangle polynomial identity mismatch")

    def bernstein_coeffs(x0: F, x1: F, y0: F, y1: F):
        def tab(a: F, b_: F, n: int):
            return [
                [
                    sum(F(comb(i, k) * comb(l, k), comb(n, k)) * a ** (l - k) * (b_ - a) ** k
                        for k in range(min(i, l) + 1))
                    for l in range(n + 1)
                ]
                for i in range(n + 1)
            ]
        C, D = tab(x0, x1, 3), tab(y0, y1, 2)
        return [sum(coeff * row[px] * col[py] for (px, py), coeff in P.items()) for row in C for col in D]

    leaves = []
    def subdivide(x0: F, x1: F, y0: F, y1: F, depth: int):
        lo = min(bernstein_coeffs(x0, x1, y0, y1))
        if lo > 0:
            leaves.append((x0, x1, y0, y1, depth, lo))
            return
        require(depth < 10, "triangle quadtree depth")
        xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
        subdivide(x0, xm, y0, ym, depth + 1)
        subdivide(x0, xm, ym, y1, depth + 1)
        subdivide(xm, x1, y0, ym, depth + 1)
        subdivide(xm, x1, ym, y1, depth + 1)

    subdivide(b, 1 - b, b, F(1, 2), 0)
    require(len(leaves) == 34 and max(d for *_, d, _ in leaves) == 5, "triangle quadtree shape")
    min_coeff = min(lo for *_, lo in leaves)
    require(min_coeff == F(42788537, 131072000000), "triangle min Bernstein coeff")
    require(sum((x1 - x0) * (y1 - y0) for x0, x1, y0, y1, _, _ in leaves) == (1 - 2 * b) * (F(1, 2) - b), "triangle area")
    require((1 - 2 * b) / b > 2, "triangle boundary")
    print(f"  PASS 34 leaves, max depth 5, min coeff = {min_coeff}.")


# ---------------------------------------------------------------------------
# Gate 3: Regular and deg^2 >= 0.8599 n dbar K_4 Bound
# ---------------------------------------------------------------------------

def gate3_regular_k4() -> None:
    print("[Gate 3] Verifying all 7 rational endpoint inequalities for regular K_4 (0.8599)...")
    d = F(1401, 10000)
    C = F(1629, 500)
    D = 1 - 2 * d
    H_star = C * d * d
    q_star = H_star / (1 - 4 * d)
    a = (1 - d) * D + d * d
    checks = [
        ("q_* < 0.146", F(146, 1000) - q_star),
        ("link deficit <= 1/4", (1 - q_star) * (F(1, 4) - 5 * d / 4) - H_star),
        ("T = d^2 margin > 0", (1 - 3 * d) * C - 2 + 3 * d * d / a + F(854, 1000) * d * d / (1 - d) ** 2),
        ("d-monotonicity > 0", 3 * C - (6 * d / a + 9 * d * d / a**2 + 2 * d / (1 - d) ** 3)),
        ("T-monotonicity > 0", 2 - 6 * d * d / ((1 - d) * D) - 2 * d / (1 - d)),
        ("f_ij <= 1 - q_*", 1 - q_star - 2 * d / (D - d)),
        ("final denom 2D - q_* - H_* > 0", 2 * D - q_star - H_star),
    ]
    for name, slack in checks:
        require(slack > 0, f"regular K_4 {name}")
    print(f"  PASS 7/7 regular K_4 inequalities (min slack = {float(min(s for _, s in checks)):.6e}).")


# ---------------------------------------------------------------------------
# Gate 4: Theorem C Lower Bounds (r = 4..100, K_5 witness 0.8404)
# ---------------------------------------------------------------------------

def gate4_theorem_c() -> None:
    print("[Gate 4] Verifying Theorem C (r = 4..100) and explicit K_5 witness (0.8404)...")
    def F_r(r: int, d: F) -> F:
        return r * (2 + (r - 3) * d) ** 2 - 8 * (r - 1) * (1 - d)

    def cut_val(r: int, d: F):
        x = (2 + (r - 3) * d) / (2 * (r - 1))
        require(d <= x <= 1 - d, f"cut x out of range r={r}")
        return x, x * (x - d) / 2 - x * (1 - d) / (r - 1) + (1 - d) / (r * (r - 1))

    for r in range(4, 101):
        lo, hi = F(0), F(1, r)
        require(F_r(r, lo) < 0 < F_r(r, hi), f"F_r bracket r={r}")
        for _ in range(50):
            mid = (lo + hi) / 2
            if F_r(r, mid) > 0:
                hi = mid
            else:
                lo = mid
        require(cut_val(r, hi)[1] < 0 <= cut_val(r, lo)[1], f"cut transition r={r}")
        old_d = F(4, 25) if r == 5 else min(
            (1 - F((b - 1) * (r - b), comb(r, 2) - (r - b))) / b for b in range((r + 1) // 2, r)
        )
        require(F_r(r, old_d) >= 0, f"DHLP comparison r={r}")

    d5 = F(399, 2500)
    x5, val5 = cut_val(5, d5)
    require(x5 == F(2899, 10000) and val5 == F(-201, 200000000) and 1 - d5 > F(21, 25), "K_5 witness")
    print("  PASS Theorem C (r=4..100) and K_5 witness (-201/200000000 at 0.8404 > 0.84).")


# ---------------------------------------------------------------------------
# Gate 5: Theorem 1 Cut Identity & Remark 3.18 Quadratic Remainder
# ---------------------------------------------------------------------------

def gate5_theorem1_cut_identities() -> None:
    print("[Gate 5] Verifying Theorem 1 algebraic identities over Q(sqrt(3))...")
    # In Q(sqrt(3)), d_* = -5 + 3*sqrt(3) satisfies d_*^2 + 10*d_* - 2 = 0.
    def q3_add(a, b): return (a[0] + b[0], a[1] + b[1])
    def q3_sub(a, b): return (a[0] - b[0], a[1] - b[1])
    def q3_mul(a, b): return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def q3_scale(a, k): return (a[0] * k, a[1] * k)

    d_star = (F(-5), F(3))
    one = (F(1), F(0))
    # Verify d_*^2 + 10 d_* - 2 = 0
    poly = q3_sub(q3_add(q3_mul(d_star, d_star), q3_scale(d_star, 10)), (F(2), F(0)))
    require(poly == (F(0), F(0)), "d_* quadratic equation")

    # Verify cut identity (1) and Remark 3.18 remainder (2) on rational x grid
    x_star = q3_scale(q3_add((F(2), F(0)), d_star), F(1, 6))
    x_rem = q3_scale(q3_sub(one, d_star), F(1, 3))
    for num in range(1, 10):
        x = (F(num, 10), F(0))
        y = q3_sub(one, x)
        # Identity (1) at tight b_X = x(x-d_*)/2, b_Y = y(y-d_*)/2, c = xy
        lhs1 = q3_sub(
            q3_add(
                q3_scale(q3_mul(x, q3_sub(x, d_star)), F(3, 2)),
                q3_scale(q3_mul(y, q3_sub(y, d_star)), F(1, 2)),
            ),
            q3_mul(x, y),
        )
        dx1 = q3_sub(x, x_star)
        rhs1 = q3_scale(q3_mul(dx1, dx1), F(3))
        require(lhs1 == rhs1, f"cut identity (1) mismatch at x={num}/10")

        # Remainder for 2d_* <= y <= 4d_*: x(x-d_*)/2 - d_* y + y^2/4 = (3/4)(x - (1-d_*)/3)^2
        lhs2 = q3_add(
            q3_sub(q3_scale(q3_mul(x, q3_sub(x, d_star)), F(1, 2)), q3_mul(d_star, y)),
            q3_scale(q3_mul(y, y), F(1, 4)),
        )
        dx2 = q3_sub(x, x_rem)
        rhs2 = q3_scale(q3_mul(dx2, dx2), F(3, 4))
        require(lhs2 == rhs2, f"cut remainder (2) mismatch at x={num}/10")
    print("  PASS exact Q(sqrt(3)) identities for Theorem 1 (cut identity + packing remainder).")


# ---------------------------------------------------------------------------
# Gate 6: Theorem 2 Solver-Free Replay over Q(sqrt(3)) (certs/theorem2_regular_join_cert.json)
# ---------------------------------------------------------------------------

def gate6_theorem2_regular_joins() -> None:
    print("[Gate 6] Replaying solver-free Q(sqrt(3)) certificate for Theorem 2 (arbitrary regular joins)...")
    cert_path = os.path.join(CERT_DIR, "theorem2_regular_join_cert.json")
    with open(cert_path) as f:
        cert = json.load(f)

    def dec_q(v) -> F:
        return F(v[0], v[1]) if isinstance(v, list) else F(v)

    def dec_q3(v):
        return (dec_q(v[0]), dec_q(v[1]))

    def enc_q(q: F):
        return [q.numerator, q.denominator] if q.denominator != 1 else q.numerator

    def enc_q3(x):
        return [enc_q(x[0]), enc_q(x[1])]

    def add(x, y): return (x[0] + y[0], x[1] + y[1])
    def sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def times(x, k): return (x[0] * k, x[1] * k)
    def mul(x, y): return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def nonneg(x) -> bool:
        a, b = x
        if a >= 0 and b >= 0:
            return True
        if a < 0 and b < 0:
            return False
        return a * a >= 3 * b * b if a >= 0 else 3 * b * b >= a * a

    def total(it):
        a, b = F(0), F(0)
        for u, v in it:
            a += u
            b += v
        return (a, b)

    zero = (F(0), F(0))
    one = (F(1), F(0))
    cut = (F(0), F(1, 2))
    total_checks = 0

    for m in (2, 3, 4, 5):
        n = m + 3
        S = (F(5, 2) - m, F(3, 2))
        E = list(combinations(range(n), 2)) + [(i, i) for i in range(m)]
        profiles = [
            q for q in combinations_with_replacement(range(n), 4)
            if all(q.count(i) <= 1 + (i < m) for i in q)
        ]
        # Sparse column incidence lists: col_entries[j] = list of (row_idx, mult)
        e_idx = {e: idx for idx, e in enumerate(E)}
        col_entries = []
        for q in profiles:
            counts = {}
            for pair in combinations(q, 2):
                ri = e_idx[pair]
                counts[ri] = counts.get(ri, 0) + 1
            col_entries.append(list(counts.items()))

        case = cert["cases"][str(m)]
        witnesses = case["witnesses"]
        decisions = case["decisions"]
        verified_keys = set()
        visited_cells = set()
        counts_stat = {"all_pairs": 0, "cones": 0, "halvings": 0, "empty": 0}

        def make_key(x, y):
            def k(a, b):
                T = list(zip(a, b))
                return (tuple(sorted(T[:m])), tuple(sorted(T[m:])))
            return min(k(x, y), k(y, x))

        def check_pair(x, y) -> None:
            nonlocal total_checks
            k_tup = make_key(x, y)
            if k_tup in verified_keys:
                return
            k_str = json.dumps([[enc_q3(u), enc_q3(v)] for u, v in k_tup[0] + k_tup[1]], separators=(",", ":"))
            require(k_str in witnesses, f"m={m} missing witness for pair")
            vs = k_tup[0] + k_tup[1]
            xv = [add(u, one) if i < m else u for i, (u, v) in enumerate(vs)]
            yv = [add(v, one) if i < m else v for i, (u, v) in enumerate(vs)]
            target = [
                times(add(mul(xv[i], yv[j]), mul(xv[j], yv[i])), 2) if i != j
                else add(mul(xv[i], vs[i][1]), mul(yv[i], vs[i][0]))
                for i, j in E
            ]
            lhs = [(F(0), F(0)) for _ in range(len(E))]
            for col_j, raw_w in witnesses[k_str]:
                require(0 <= col_j < len(profiles), f"m={m} bad col index {col_j}")
                w = dec_q3(raw_w)
                require(nonneg(w), f"m={m} negative witness weight {w}")
                for ri, mult in col_entries[col_j]:
                    lhs[ri] = add(lhs[ri], times(w, mult))
            require(lhs == target, f"m={m} A*sol != 4*B(x,y)")
            verified_keys.add(k_tup)
            total_checks += 1

        def replay_cell(bounds, depth: int = 0) -> None:
            bounds = tuple(sorted(bounds[:m])) + tuple(sorted(bounds[m:]))
            if bounds in visited_cells:
                return
            visited_cells.add(bounds)
            require(depth <= 10, f"m={m} recursion depth exceeded")
            vs = set()
            for i in range(n):
                for x in product(*(sorted(set(b)) if k != i else (zero,) for k, b in enumerate(bounds))):
                    t = sub(S, total(x))
                    if nonneg(sub(t, bounds[i][0])) and nonneg(sub(bounds[i][1], t)):
                        vs.add(x[:i] + (t,) + x[i + 1:])
            if not vs:
                counts_stat["empty"] += 1
                return
            vs_list = list(vs)
            b_str = json.dumps([[enc_q3(a), enc_q3(b)] for a, b in bounds], separators=(",", ":"))
            if b_str not in decisions:
                # All-pairs leaf: verify every unordered pair of vertices (including diagonals)
                for i_v, vx in enumerate(vs_list):
                    for vy in vs_list[i_v:]:
                        check_pair(vx, vy)
                counts_stat["all_pairs"] += 1
                return
            dec = decisions[b_str]
            if dec["kind"] == "cone":
                z = tuple(dec_q3(c) for c in dec["z"])
                require(total(z) == S, f"m={m} cone center sum != S")
                for (a, b), zv in zip(bounds, z):
                    require(nonneg(sub(zv, a)) and nonneg(sub(b, zv)), f"m={m} cone center outside box")
                check_pair(z, z)
                for vx in vs_list:
                    check_pair(z, vx)
                counts_stat["cones"] += 1
                for i, (a, b) in enumerate(bounds):
                    if a == b:
                        continue
                    for t in (a, b):
                        if t != z[i]:
                            replay_cell(bounds[:i] + ((t, t),) + bounds[i + 1:], depth)
            elif dec["kind"] == "halve":
                i = dec["coord"]
                a, b = bounds[i]
                require(a != b, f"m={m} halving degenerate interval")
                mid = times(add(a, b), F(1, 2))
                counts_stat["halvings"] += 1
                replay_cell(bounds[:i] + ((a, mid),) + bounds[i + 1:], depth + 1)
                replay_cell(bounds[:i] + ((mid, b),) + bounds[i + 1:], depth + 1)
            else:
                require(False, f"unknown decision kind {dec['kind']}")

        for j in range(m + 1):
            replay_cell(((zero, cut),) * (m - j) + ((cut, one),) * j + ((zero, one),) * 3, 0)
        print(
            f"  PASS m={m}: {len(verified_keys)} exact Q(sqrt(3)) solves "
            f"(all_pairs={counts_stat['all_pairs']}, cones={counts_stat['cones']}, "
            f"halvings={counts_stat['halvings']}, empty={counts_stat['empty']})."
        )
    require(total_checks == 916, f"expected 916 exact checks, got {total_checks}")


# ---------------------------------------------------------------------------
# Gate 7: Theorem 3 Irregular 3-Piece Joins (Pure Stdlib Fraction Matrix Inv)
# ---------------------------------------------------------------------------

def _invert_fraction_matrix(M):
    n = len(M)
    aug = [list(row) + [F(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        require(piv is not None, "singular interpolation matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def gate7_theorem3_irregular_three_part() -> None:
    print("[Gate 7] Verifying Theorem 3 irregular 3-piece join Bernstein positivity (480x2 coeffs)...")
    d = F(19616, 100000)
    require((5 + d) ** 2 > 27 and d < F(1, 5), "enlarged box threshold")
    indices = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
    nodes = [tuple(F(t, 4) for t in a) for a in indices]

    def basis(a, h):
        i, j, k = a
        return F(24, factorial(i) * factorial(j) * factorial(k)) * (h[0] ** i) * (h[1] ** j) * (h[2] ** k)

    M = [[basis(a, h) for a in indices] for h in nodes]
    Minv = _invert_fraction_matrix(M)
    # Verify exact M * Minv = I
    for i in range(15):
        for j in range(15):
            val = sum(M[i][k] * Minv[k][j] for k in range(15))
            require(val == F(1 if i == j else 0), "M * Minv != I")

    values = []
    for h in nodes:
        x, y, z = [2 * d - (6 * d - 1) * t for t in h]
        row = []
        for bits in product(range(2), repeat=5):
            b, c, e = [(t * (t - d) / 2, t * t / 4)[bit] for t, bit in zip((x, y, z), bits[:3])]
            rv, sv = [(t - d, d)[bit] for t, bit in zip((x, y), bits[3:])]
            T = (b + c + e + x * y + x * z + y * z) / 6
            I_v, J_v, K_v = [T + (a - t * (1 - t)) / 3 for t, a in zip((x, y, z), (b, c, e))]
            U = b * (y - (1 - x + rv) / 3) - rv * (K_v - J_v)
            V = c * (x - (1 - y + sv) / 3) - sv * (K_v - I_v)
            W = b * c - rv * sv * K_v - rv * V - sv * U
            row.extend([U, W])
        values.append(row)

    # Compute B = Minv * values and check M * B == values
    ncols = len(values[0])
    B = [[sum(Minv[i][k] * values[k][j] for k in range(15)) for j in range(ncols)] for i in range(15)]
    for i in range(15):
        for j in range(ncols):
            require(sum(M[i][k] * B[k][j] for k in range(15)) == values[i][j], "M * B != values")

    min_U = min(B[i][j] for i in range(15) for j in range(0, ncols, 2))
    min_W = min(B[i][j] for i in range(15) for j in range(1, ncols, 2))
    require(min_U == F(825098, 6103515625) and min_U > 0, f"min U mismatch: {min_U}")
    require(min_W == F(252892537, 19073486328125) and min_W > 0, f"min W mismatch: {min_W}")

    # Also verify exact proportional-discharging underpayment fractions
    x0 = b0 = 3660
    c0 = 2680
    d0 = 1961
    r0, s0 = x0 - d0, c0 - d0
    U0 = F(x0 * r0, 2)
    V0 = U0 + b0 * c0 + F(c0 * s0, 2)
    LB, LC, LM = U0 + x0 * c0, U0 + x0 * b0, U0 + x0 * (r0 + s0)
    charges = {}
    for name, ii, jj, tt, uu, pp in [("XB", b0, c0, r0, s0, LB), ("XC", c0, b0, s0, r0, LC)]:
        two = F(3 * r0 * (tt + jj), 4 * V0) + F(r0, 4) * (F(tt, pp) + F(jj, LM))
        one = (tt * jj * (1 / pp + 2 / LM) + F(jj * uu, 2) * (1 / (U0 + x0 * ii) + 2 / LM)) / 3
        charges[name] = one + two
    require(charges["XB"] == F(288905626732383887, 289626808558237020) and charges["XB"] < 1, "XB charge")
    require(charges["XC"] == F(96915253267925669, 96542269519412340) and charges["XC"] > 1, "XC charge")
    print(f"  PASS 480x2 positive Bernstein coeffs (min U={min_U}, min W={min_W}) + discharging check.")


# ---------------------------------------------------------------------------
# Gate 8: Theorem 4 Solver-Free Replay of 5-Vertex Flag-SDP Integer Certs
# ---------------------------------------------------------------------------

def gate8_theorem4_flag_sdp() -> None:
    print("[Gate 8] Replaying solver-free integer 5-vertex Flag-SDP certificates (k = 1..5)...")
    cert_path = os.path.join(CERT_DIR, "theorem4_flag_sdp_certs.json")
    with open(cert_path) as f:
        cert = json.load(f)

    E = list(combinations(range(5), 2))
    e_idx = {e: idx for idx, e in enumerate(E)}
    perms_edges = [
        tuple(e_idx[(p[i], p[j]) if p[i] < p[j] else (p[j], p[i])] for i, j in E)
        for p in permutations(range(5))
    ]
    pow3 = [3**i for i in range(10)]

    # Enumerate all 792 S_5-orbits of 3-colored K_5 and verify Orbit-Stabilizer sum = 3^10
    seen = bytearray(3**10)
    reps = []
    orbit_sum = 0
    for code in range(3**10):
        if seen[code]:
            continue
        g = tuple((code // pow3[i]) % 3 for i in range(10))
        orb = set()
        for pe in perms_edges:
            c2 = sum(g[pe[i]] * pow3[i] for i in range(10))
            orb.add(c2)
            seen[c2] = 1
        orbit_sum += len(orb)
        reps.append(g)
    require(len(reps) == 792 and orbit_sum == 3**10, "orbit enumeration mismatch")

    # Precompute 4-faces edge indices, degree edge index (0,4), 4-vertex pattern indices, and PSD indices
    faces4 = [tuple(e_idx[pair] for pair in combinations(s, 2)) for s in combinations(range(5), 4)]
    edges4 = tuple(e_idx[pair] for pair in combinations(range(4), 2))
    e04 = e_idx[(0, 4)]

    def flag_edges(r_sz: int, t_sz: int):
        root_e = tuple(e_idx[pair] for pair in combinations(range(r_sz), 2))
        def sub(start):
            S_v = list(range(r_sz)) + list(range(start, start + t_sz))
            return tuple(e_idx[pair] for pair in combinations(S_v, 2) if pair[1] >= r_sz)
        return root_e, sub(r_sz), sub(r_sz + t_sz)

    rt_specs = {rt: flag_edges(*rt) for rt in ((1, 2), (3, 1), (2, 1), (1, 1))}
    d_num = cert["d_num"]
    d_den = cert["d_den"]
    scale_price = cert["scale_price"]
    require(d_num == 981 and d_den == 5000 and scale_price == 10**14, "cert constants")

    for k in (1, 2, 3, 4, 5):
        case = cert["cases"][str(k)]
        eps = F(case["eps_num"], case["eps_den"])
        target = case["target"]
        require(target == int(eps * 10**15), f"k={k} target mismatch")
        # Ratio exclusion: (A/a)(B/b) > k(6 - k + eps)/((6 - k)(k - eps)) > 51/50 = 1.02
        require(k * (6 - k + eps) > F(51, 50) * (6 - k) * (k - eps), f"k={k} ratio bound failed")

        # Build fast lookup maps for active degree multipliers and PSD rows
        deg_mult = {int(pat): int(m) for pat, m in case["deg_rows"]}
        for m in deg_mult.values():
            require(m > 0, f"k={k} negative deg mult")

        # Group PSD rows by (r, t, root_code) -> list of (mult, dict(label -> y_val))
        psd_by_rt = {rt: {} for rt in rt_specs}
        for row in case["psd_rows"]:
            m = int(row["mult"])
            require(m > 0, f"k={k} negative psd mult")
            rt = (int(row["r"]), int(row["t"]))
            ymap = {int(lbl): int(yv) for lbl, yv in row["y"]}
            psd_by_rt[rt].setdefault(int(row["root"]), []).append((m, ymap))

        # Check every allowed orbit representative in pure exact Python integers
        allowed_cnt = 0
        min_margin = None
        for g in reps:
            # Skip if any 4-face is a complete K_4 with > k red edges
            forbidden = False
            for f4 in faces4:
                if all(g[e] > 0 for e in f4) and sum(1 for e in f4 if g[e] == 2) > k:
                    forbidden = True
                    break
            if forbidden:
                continue
            allowed_cnt += 1
            price = k * sum(1 for c in g if c > 0) - 6 * sum(1 for c in g if c == 2)
            # Sum over all 120 permutations
            dual_sum = 0
            for pe in perms_edges:
                # Degree row contribution (at most 1 pattern matches)
                pat4 = 0
                p3 = 1
                for e in edges4:
                    pat4 += g[pe[e]] * p3
                    p3 *= 3
                dm = deg_mult.get(pat4)
                if dm is not None:
                    dual_sum += dm * (d_num - d_den if g[pe[e04]] == 0 else d_num)
                # PSD row contributions (grouped by (r, t) and root code)
                for rt, root_map in psd_by_rt.items():
                    if not root_map:
                        continue
                    root_e, left_e, right_e = rt_specs[rt]
                    rc = 0
                    p3 = 1
                    for e in root_e:
                        rc += g[pe[e]] * p3
                        p3 *= 3
                    entries = root_map.get(rc)
                    if entries is None:
                        continue
                    lc = 0
                    p3 = 1
                    for e in left_e:
                        lc += g[pe[e]] * p3
                        p3 *= 3
                    rc_flag = 0
                    p3 = 1
                    for e in right_e:
                        rc_flag += g[pe[e]] * p3
                        p3 *= 3
                    for m_val, ymap in entries:
                        ya = ymap.get(lc)
                        if ya is not None:
                            yb = ymap.get(rc_flag)
                            if yb is not None:
                                dual_sum += m_val * (ya * yb)
            margin = price * scale_price - dual_sum
            if min_margin is None or margin < min_margin:
                min_margin = margin
        require(allowed_cnt == case["allowed_cols"], f"k={k} allowed_cols mismatch")
        require(min_margin == case["expected_margin"] and min_margin >= target, f"k={k} margin {min_margin} < {target}")
        print(
            f"  PASS k={k}: {allowed_cnt} orbits, {len(deg_mult)} deg + {len(case['psd_rows'])} PSD rows, "
            f"min integer margin = {min_margin:,} (>= {target:,})."
        )


def main() -> None:
    print("================================================================")
    print("Fractional Clique Decompositions Exact Rational & Integer Verification Suite (8 Gates)")
    print("================================================================")
    gate1_coupled_rows_and_tails()
    gate2_triangle_bernstein()
    gate3_regular_k4()
    gate4_theorem_c()
    gate5_theorem1_cut_identities()
    gate6_theorem2_regular_joins()
    gate7_theorem3_irregular_three_part()
    gate8_theorem4_flag_sdp()
    print("================================================================")
    print("ALL 8 EXACT RATIONAL/INTEGER GATES PASSED (EXIT 0).")
    print("================================================================")


if __name__ == "__main__":
    main()
