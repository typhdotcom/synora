"""Generate and verify the exact integer-checked BSP tree certificate for
unassistedPrice(cliffU) > 6075/10000 and exact rational brackets for
refBudget(cliffU, cliffRefWitness) < 6075/10000.
"""

from fractions import Fraction
import math

SCALE = 1_000_000

# Exact rational log2 bounds using log((1+1/3)/(1-1/3)) at degree 5:
# 0.69314709 < log 2 < 0.69314725
LOG2_LO_INT = 693_147  # 693147 / 10^6 < log 2
LOG2_HI_INT = 693_148  # log 2 < 693148 / 10^6


def log_ratio_lo_rat(a: int, b: int) -> Fraction:
    """2*(a/b + a^3/(3*b^3) + a^5/(5*b^5)) for 0 <= a < b."""
    t = Fraction(a, b)
    return 2 * (t + t**3 / 3 + t**5 / 5)


def log_ratio_hi_rat(a: int, b: int) -> Fraction:
    """Upper bound: lo + 2*(a/b)^7 / (7*(1 - (a/b)^2))."""
    t = Fraction(a, b)
    return log_ratio_lo_rat(a, b) + 2 * (t**7) / (7 * (1 - t * t))


def shift_to_half_one(p: int, q: int) -> tuple[int, int, int]:
    """For 0 < p <= q, find m >= 0 so that 1/2 <= (2^m * p) / q <= 1."""
    m = 0
    num = p
    while 2 * num < q:
        num *= 2
        m += 1
    assert q <= 2 * num <= 2 * q
    return m, num, q


def neg_log_rat_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    """Exact rational bounds on -log(x) for x in (0, 1]."""
    assert 0 < x <= 1
    m, num, den = shift_to_half_one(x.numerator, x.denominator)
    a = den - num
    b = den + num
    # -log(x) = m * log 2 + log((1 + a/b)/(1 - a/b))
    lo = Fraction(m * LOG2_LO_INT, SCALE) + log_ratio_lo_rat(a, b)
    hi = Fraction(m * LOG2_HI_INT, SCALE) + log_ratio_hi_rat(a, b)
    return lo, hi


def phi_rat_bounds(t: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds on phi(t) = h((1+t)/2) for |t| <= 1."""
    a = abs(t)
    if a == 1:
        return Fraction(0), Fraction(0)
    p = (1 + a) / 2
    q = (1 - a) / 2
    pl, ph = neg_log_rat_bounds(p)
    ql, qh = neg_log_rat_bounds(q)
    return p * pl + q * ql, p * ph + q * qh


def ngd_rat_bounds(r: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds on -g'(r^2) = -log((1-r)/(1+r)) / (4*r) for 0 < r < 1."""
    lo, hi = neg_log_rat_bounds((1 - r) / (1 + r))
    return lo / (4 * r), hi / (4 * r)


def floor_scale(x: Fraction) -> int:
    return math.floor(x * SCALE)


def ceil_scale(x: Fraction) -> int:
    return math.ceil(x * SCALE)


def min_quad_1d(a: Fraction, b: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    if 2 * a * lo + b >= 0:
        return a * lo * lo + b * lo
    if 2 * a * hi + b <= 0:
        return a * hi * hi + b * hi
    return -(b * b) / (4 * a)


def check_box(target: Fraction, z1: Fraction, z2: Fraction, x1: Fraction, x2: Fraction):
    z_min = Fraction(0) if z1 <= 0 <= z2 else min(abs(z1), abs(z2))
    x_min = Fraction(0) if x1 <= 0 <= x2 else min(abs(x1), abs(x2))
    if z_min * z_min + x_min * x_min > 1:
        return ("out", None)
    w1 = Fraction(-7, 25) * z2 + Fraction(24, 25) * x1
    w2 = Fraction(-7, 25) * z1 + Fraction(24, 25) * x2
    if max(abs(w1), abs(w2)) <= Fraction(2, 5):
        return ("smallW", None)
    if w1 > z2 or w2 < -z2:
        return ("symOut", None)
    w1c = max(Fraction(-1), min(Fraction(1), w1))
    w2c = max(Fraction(-1), min(Fraction(1), w2))
    if w1c == w2c:
        return (None, None)
    zc, xc = (z1 + z2) / 2, (x1 + x2) / 2
    rc = max(0.1, min(0.992, math.sqrt(float(zc * zc + xc * xc))))
    r0 = Fraction(max(1, min(63, round(rc * 64))), 64)

    # Round all 7 scalar bounds to integer / SCALE so Lean checks tiny numbers!
    pz1 = Fraction(floor_scale(phi_rat_bounds(z1)[0]), SCALE)
    pz2 = Fraction(floor_scale(phi_rat_bounds(z2)[0]), SCALE)
    pw1 = Fraction(floor_scale(phi_rat_bounds(w1c)[0]), SCALE)
    pw2 = Fraction(floor_scale(phi_rat_bounds(w2c)[0]), SCALE)
    pr0 = Fraction(ceil_scale(phi_rat_bounds(r0)[1]), SCALE)
    a_lo_r, a_hi_r = ngd_rat_bounds(r0)
    a_lo = Fraction(floor_scale(a_lo_r), SCALE)
    a_hi = Fraction(ceil_scale(a_hi_r), SCALE)

    sz = (pz2 - pz1) / (z2 - z1)
    cz = (z2 * pz1 - z1 * pz2) / (z2 - z1)
    sw = (pw2 - pw1) / (w2c - w1c)
    cw = (w2c * pw1 - w1c * pw2) / (w2c - w1c)
    B = sz - Fraction(7, 25) * sw
    C = Fraction(24, 25) * sw
    D = cz + cw - a_hi * r0 * r0 - pr0
    lb = min_quad_1d(a_lo, B, z1, z2) + min_quad_1d(a_lo, C, x1, x2) + D
    if lb > target:
        return (
            "quad",
            (
                r0,
                pz1.numerator * (SCALE // pz1.denominator),
                pz2.numerator * (SCALE // pz2.denominator),
                pw1.numerator * (SCALE // pw1.denominator),
                pw2.numerator * (SCALE // pw2.denominator),
                pr0.numerator * (SCALE // pr0.denominator),
                a_lo.numerator * (SCALE // a_lo.denominator),
                a_hi.numerator * (SCALE // a_hi.denominator),
            ),
        )
    return (None, None)


def build(
    target: Fraction,
    z1: Fraction,
    z2: Fraction,
    x1: Fraction,
    x2: Fraction,
    depth: int = 0,
):
    kind, data = check_box(target, z1, z2, x1, x2)
    if kind is not None:
        return (kind, z1, z2, x1, x2, data)
    if depth >= 14:
        raise RuntimeError(f"Failed at {z1} {z2} {x1} {x2}")
    if (z2 - z1) >= (x2 - x1):
        zm = (z1 + z2) / 2
        return (
            "splitZ",
            zm,
            build(target, z1, zm, x1, x2, depth + 1),
            build(target, zm, z2, x1, x2, depth + 1),
        )
    else:
        xm = (x1 + x2) / 2
        return (
            "splitX",
            xm,
            build(target, z1, z2, x1, xm, depth + 1),
            build(target, z1, z2, xm, x2, depth + 1),
        )


def fmt_q(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})"
    return f"({q.numerator} / {q.denominator})"


def emit_lean(node, indent: int = 2) -> str:
    pad = " " * indent
    kind = node[0]
    if kind == "splitZ":
        _, zm, l, r = node
        return f"{pad}.splitZ {fmt_q(zm)}\n{emit_lean(l, indent + 2)}\n{emit_lean(r, indent + 2)}"
    elif kind == "splitX":
        _, xm, l, r = node
        return f"{pad}.splitX {fmt_q(xm)}\n{emit_lean(l, indent + 2)}\n{emit_lean(r, indent + 2)}"
    elif kind == "out":
        return f"{pad}.outBall"
    elif kind == "smallW":
        return f"{pad}.smallW"
    elif kind == "symOut":
        return f"{pad}.symOut"
    elif kind == "quad":
        _, _, _, _, _, (r0, pz1, pz2, pw1, pw2, pr0, alo, ahi) = node
        return f"{pad}(.quad {fmt_q(r0)} {pz1} {pz2} {pw1} {pw2} {pr0} {alo} {ahi})"
    raise ValueError(kind)


def main():
    target = Fraction(6075, 10000)
    tree = build(target, Fraction(2, 5), Fraction(1), Fraction(-1), Fraction(1))

    # Count
    counts = {}

    def walk(n):
        if n[0] in ("splitZ", "splitX"):
            walk(n[2])
            walk(n[3])
        else:
            counts[n[0]] = counts.get(n[0], 0) + 1

    walk(tree)
    print("Tree counts:", counts, "Total:", sum(counts.values()))
    print("\n--- LEAN TREE ---")
    print(emit_lean(tree, 2))

    # Compute exact rational brackets for cliffRefWitness!
    L = [[41, -2], [-33, 2], [-18, -8], [4, 3]]
    rho = [
        [sum(L[i][k] * L[j][k] for k in range(2)) for j in range(4)] for i in range(4)
    ]
    tr = 3191

    def block_ent_bounds(a: int, b: int, d: int, scale: int, want_upper: bool):
        # Matrix [[a, b], [b, d]] / scale
        # s = (a + d) / scale, D = (a - d)^2 + 4*b^2 (integer!)
        # disc = sqrt(D) / scale
        D = (a - d) ** 2 + 4 * b * b
        # Pick integer K_disc with scale_k = 10000:
        # if want_upper: we want t_lo <= sqrt(D), so floor(sqrt(D) * 1000) / 1000
        # if not want_upper: we want sqrt(D) <= t_hi, so ceil(sqrt(D) * 1000) / 1000
        if want_upper:
            k = math.isqrt(D * 1_000_000)
            assert k * k <= D * 1_000_000
            t_rat = Fraction(k, 1000)
        else:
            k = math.isqrt(D * 1_000_000)
            if k * k < D * 1_000_000:
                k += 1
            assert k * k >= D * 1_000_000
            t_rat = Fraction(k, 1000)
        lam1 = (Fraction(a + d) + t_rat) / (2 * scale)
        lam2 = (Fraction(a + d) - t_rat) / (2 * scale)
        assert lam1 > 0 and lam2 > 0
        nl1_lo, nl1_hi = neg_log_rat_bounds(lam1)
        nl2_lo, nl2_hi = neg_log_rat_bounds(lam2)
        if want_upper:
            val = lam1 * nl1_hi + lam2 * nl2_hi
        else:
            val = lam1 * nl1_lo + lam2 * nl2_lo
        return val, D, t_rat, lam1, lam2

    G = [[sum(L[i][a] * L[i][b] for i in range(4)) for b in range(2)] for a in range(2)]
    B = [[rho[b1][b2] + rho[2 + b1][2 + b2] for b2 in range(2)] for b1 in range(2)]
    LY = [
        [3 * L[0][k] + 4 * L[2][k] for k in range(2)],
        [3 * L[1][k] + 4 * L[3][k] for k in range(2)],
        [4 * L[0][k] - 3 * L[2][k] for k in range(2)],
        [4 * L[1][k] - 3 * L[3][k] for k in range(2)],
    ]
    rhoY = [
        [sum(LY[i][k] * LY[j][k] for k in range(2)) for j in range(4)] for i in range(4)
    ]
    trY = 25 * tr

    s_ab_lo, d_ab, t_ab, l1_ab, l2_ab = block_ent_bounds(
        G[0][0], G[0][1], G[1][1], tr, False
    )
    s_b_lo, d_b, t_b, l1_b, l2_b = block_ent_bounds(
        B[0][0], B[0][1], B[1][1], tr, False
    )
    s_x0_hi, d_x0, t_x0, l1_x0, l2_x0 = block_ent_bounds(
        rho[0][0], rho[0][1], rho[1][1], tr, True
    )
    s_x1_hi, d_x1, t_x1, l1_x1, l2_x1 = block_ent_bounds(
        rho[2][2], rho[2][3], rho[3][3], tr, True
    )
    s_y0_hi, d_y0, t_y0, l1_y0, l2_y0 = block_ent_bounds(
        rhoY[0][0], rhoY[0][1], rhoY[1][1], trY, True
    )
    s_y1_hi, d_y1, t_y1, l1_y1, l2_y1 = block_ent_bounds(
        rhoY[2][2], rhoY[2][3], rhoY[3][3], trY, True
    )

    tot_hi = s_x0_hi + s_x1_hi + s_y0_hi + s_y1_hi - s_b_lo - s_ab_lo
    print("\n--- WITNESS RATIONAL BRACKETS ---")
    for name, a, b, d, sc, val, D, t_r, l1, l2 in [
        ("AB (lo)", G[0][0], G[0][1], G[1][1], tr, s_ab_lo, d_ab, t_ab, l1_ab, l2_ab),
        ("B  (lo)", B[0][0], B[0][1], B[1][1], tr, s_b_lo, d_b, t_b, l1_b, l2_b),
        (
            "X0 (hi)",
            rho[0][0],
            rho[0][1],
            rho[1][1],
            tr,
            s_x0_hi,
            d_x0,
            t_x0,
            l1_x0,
            l2_x0,
        ),
        (
            "X1 (hi)",
            rho[2][2],
            rho[2][3],
            rho[3][3],
            tr,
            s_x1_hi,
            d_x1,
            t_x1,
            l1_x1,
            l2_x1,
        ),
        (
            "Y0 (hi)",
            rhoY[0][0],
            rhoY[0][1],
            rhoY[1][1],
            trY,
            s_y0_hi,
            d_y0,
            t_y0,
            l1_y0,
            l2_y0,
        ),
        (
            "Y1 (hi)",
            rhoY[2][2],
            rhoY[2][3],
            rhoY[3][3],
            trY,
            s_y1_hi,
            d_y1,
            t_y1,
            l1_y1,
            l2_y1,
        ),
    ]:
        print(
            f"{name}: [[{a},{b}],[{b},{d}]]/{sc}, D={D}, t={t_r}, val={float(val):.7f}"
        )
    print(f"Total upper bound: {float(tot_hi):.7f} < 0.6075? {tot_hi < target}")


if __name__ == "__main__":
    main()
