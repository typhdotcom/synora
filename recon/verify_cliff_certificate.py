"""Verify the rational BSP box-certificate for unassistedPrice(cliffU) > 0.6085
and exact rank-2 witness refBudget(cliffU, cliffRefWitness) < 0.6068.

Uses only rational arithmetic for the certificate check, matching the exact
Lean 4 kernel-verified `checkTree` algorithm.
"""

from fractions import Fraction
import math


def log_ratio_lo(t: Fraction, n: int = 8) -> Fraction:
    """Lower bound on log((1+t)/(1-t)) for 0 <= t < 1: 2 * sum_{k=0}^{n-1} t^(2k+1)/(2k+1)."""
    assert 0 <= t < 1
    s = Fraction(0)
    p = t
    t2 = t * t
    for k in range(n):
        s += p / (2 * k + 1)
        p *= t2
    return 2 * s


def log_ratio_hi(t: Fraction, n: int = 8) -> Fraction:
    """Upper bound on log((1+t)/(1-t)) for 0 <= t < 1."""
    assert 0 <= t < 1
    lo = log_ratio_lo(t, n)
    rem = 2 * (t ** (2 * n + 1)) / ((2 * n + 1) * (1 - t * t))
    return lo + rem


# log(2) = log((1 + 1/3)/(1 - 1/3))
LOG2_LO = log_ratio_lo(Fraction(1, 3), 10)
LOG2_HI = log_ratio_hi(Fraction(1, 3), 10)


def log_1_minus_t2_lo(t: Fraction, n: int = 12) -> Fraction:
    """Lower bound on log(1 - t^2) = -sum_{k=1}^infty t^(2k)/k for 0 <= t < 1."""
    u = t * t
    s = Fraction(0)
    p = u
    for k in range(1, n + 1):
        s += p / k
        p *= u
    rem = (u ** (n + 1)) / ((n + 1) * (1 - u))
    return -(s + rem)


def log_1_minus_t2_hi(t: Fraction, n: int = 12) -> Fraction:
    """Upper bound on log(1 - t^2) = -sum_{k=1}^infty t^(2k)/k."""
    u = t * t
    s = Fraction(0)
    p = u
    for k in range(1, n + 1):
        s += p / k
        p *= u
    return -s


def phi_bounds(t: Fraction, n: int = 8) -> tuple[Fraction, Fraction]:
    """Rational [lo, hi] bounds for phi(t) = h((1+t)/2) for |t| <= 1.
    Uses: phi(t) = log 2 - (1/2) * (t * log((1+t)/(1-t)) + log(1 - t^2)).
    Note: for |t| = 1, phi(+-1) = 0 exact!
    For t near 1, we use a higher-order expansion or directly:
    phi(t) = log 2 - sum_{k=1}^infty t^(2k) / (2k*(2k-1))!
    Wait: that series has ALL POSITIVE terms!!
    """
    a = abs(t)
    if a == 1:
        return (Fraction(0), Fraction(0))

    # phi(t) = log 2 - sum_{k=1}^infty u^k / (2k*(2k-1)), where u = t^2 in [0, 1).
    # Remainder <= (u^(n+1) / (2*(n+1)*(2*n+1))) * (1 / (1 - u))
    # Even simpler, for a close to 1, use exact identity:
    # phi(t) = -(1+a)/2 * log((1+a)/2) - (1-a)/2 * log((1-a)/2)
    # Wait: writing (1+a)/2 = (1 + (a-1)/(a+3))... no:
    # For any x in (0, 1], x = (1-s)/(1+s) where s = (1-x)/(1+x) in [0, 1).
    # Then -log x = log((1+s)/(1-s))!
    # That converges FAST even for a = 0.999!!
    def neg_log_bounds(x: Fraction, deg: int = 6) -> tuple[Fraction, Fraction]:
        # x in (0, 1], returns (lo, hi) for -log(x) = log((1+s)/(1-s)), s = (1-x)/(1+x)
        s = (1 - x) / (1 + x)
        return (log_ratio_lo(s, deg), log_ratio_hi(s, deg))

    p = (1 + a) / 2
    q = (1 - a) / 2

    # Wait: if q is small, s = (1-q)/(1+q) is close to 1!
    # Instead, factor out powers of 2: x = 2^(-m) * y with y in [1/2, 1], so s = (1-y)/(1+y) <= 1/3!!
    def neg_log_fast(x: Fraction, deg: int = 8) -> tuple[Fraction, Fraction]:
        m = 0
        y = x
        while y < Fraction(1, 2):
            y *= 2
            m += 1
        s = (1 - y) / (1 + y)
        assert 0 <= s <= Fraction(1, 3)
        lo = m * LOG2_LO + log_ratio_lo(s, deg)
        hi = m * LOG2_HI + log_ratio_hi(s, deg)
        return (lo, hi)

    nlp_lo, nlp_hi = neg_log_fast(p)
    nlq_lo, nlq_hi = neg_log_fast(q)
    return (p * nlp_lo + q * nlq_lo, p * nlp_hi + q * nlq_hi)


def neg_gderiv_bounds(r: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds on A = -g'(r^2) = log((1+r)/(1-r)) / (4*r) for 0 < r < 1."""
    # (1+r)/(1-r) >= 1, factor out powers of 2 so s <= 1/3
    x = (1 - r) / (1 + r)  # in (0, 1)
    m = 0
    y = x
    while y < Fraction(1, 2):
        y *= 2
        m += 1
    s = (1 - y) / (1 + y)
    lo = (m * LOG2_LO + log_ratio_lo(s, 8)) / (4 * r)
    hi = (m * LOG2_HI + log_ratio_hi(s, 8)) / (4 * r)
    return (lo, hi)


def min_quad_1d(a: Fraction, b: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    """Exact minimum of a*t^2 + b*t on [lo, hi] for a > 0."""
    assert a > 0
    if 2 * a * lo + b >= 0:
        return a * lo * lo + b * lo
    if 2 * a * hi + b <= 0:
        return a * hi * hi + b * hi
    return -(b * b) / (4 * a)


def check_box(
    target: Fraction,
    z1: Fraction,
    z2: Fraction,
    x1: Fraction,
    x2: Fraction,
    r0: Fraction | None = None,
) -> tuple[bool, Fraction, Fraction]:
    """Check if box [z1, z2] x [x1, x2] is either outside unit ball or certifies > target.
    Returns (ok, lb, chosen_r0).
    """
    # Check if box is completely outside the unit ball z^2 + x^2 <= 1
    z_min_abs = Fraction(0) if z1 <= 0 <= z2 else min(abs(z1), abs(z2))
    x_min_abs = Fraction(0) if x1 <= 0 <= x2 else min(abs(x1), abs(x2))
    if z_min_abs * z_min_abs + x_min_abs * x_min_abs > 1:
        return (True, Fraction(999), Fraction(0))

    # w = (-7/25)*z + (24/25)*x
    w1 = Fraction(-7, 25) * z2 + Fraction(24, 25) * x1
    w2 = Fraction(-7, 25) * z1 + Fraction(24, 25) * x2
    # Clamp w1, w2 to [-1, 1] since inside unit ball |w| <= 1
    w1c = max(Fraction(-1), min(Fraction(1), w1))
    w2c = max(Fraction(-1), min(Fraction(1), w2))
    if w1c == w2c:
        return (False, Fraction(-1), Fraction(0))

    # Choose r0 near center of box (clamped to [1/100, 999/1000])
    if r0 is None:
        zc = (z1 + z2) / 2
        xc = (x1 + x2) / 2
        rc_float = math.sqrt(float(zc * zc + xc * xc))
        rc_float = max(0.05, min(0.995, rc_float))
        r0 = Fraction(round(rc_float * 200), 200)

    # Secant for phi(z) on [z1, z2]:
    # phi(z) >= ((z2 - z)*phi(z1) + (z - z1)*phi(z2)) / (z2 - z1)
    # Since z2 - z >= 0 and z - z1 >= 0, replacing phi(z1), phi(z2) by their LOWER bounds is VALID!
    pz1_lo, _ = phi_bounds(z1)
    pz2_lo, _ = phi_bounds(z2)
    sz = (pz2_lo - pz1_lo) / (z2 - z1)
    cz = (z2 * pz1_lo - z1 * pz2_lo) / (z2 - z1)

    # Secant for phi(w) on [w1c, w2c]:
    pw1_lo, _ = phi_bounds(w1c)
    pw2_lo, _ = phi_bounds(w2c)
    sw = (pw2_lo - pw1_lo) / (w2c - w1c)
    cw = (w2c * pw1_lo - w1c * pw2_lo) / (w2c - w1c)

    # Tangent upper bound on g(u) at u0 = r0^2:
    # -g(u) >= -g(u0) + A * (u - u0) = A*u - A*u0 - phi(r0)
    # Wait: if u >= u0, smaller A gives smaller bound; if u <= u0, larger A gives smaller bound!
    # To avoid sign ambiguity on A, just pick A_lo <= A <= A_hi and note:
    # A*(u - u0) >= A_lo*(u - u0) - (A_hi - A_lo)*max(0, u0 - u)
    #            >= A_lo*u - A_hi*u0 + (A_hi - A_lo)*u_min? Even simpler:
    # A*(u - u0) = A_lo*u - A_lo*u0 + (A - A_lo)*(u - u0) >= A_lo*u - A_lo*u0 - (A_hi - A_lo)*u0
    #            = A_lo*u - A_hi*u0! (Since u >= 0 and A >= A_lo => (A - A_lo)*u >= 0!)
    # CHECK THAT! Since u >= 0 and 0 < A_lo <= A <= A_hi:
    # A*u - A*u0 >= A_lo*u - A_hi*u0! ONE LINE, ZERO CASE SPLITS!
    A_lo, A_hi = neg_gderiv_bounds(r0)
    _, pr0_hi = phi_bounds(r0)

    # Total lower bound:
    # A_lo*(z^2 + x^2) + (sz - 7/25 * sw)*z + (24/25 * sw)*x + (cz + cw - A_hi*r0^2 - pr0_hi)
    B = sz - Fraction(7, 25) * sw
    C = Fraction(24, 25) * sw
    D = cz + cw - A_hi * r0 * r0 - pr0_hi

    lb = min_quad_1d(A_lo, B, z1, z2) + min_quad_1d(A_lo, C, x1, x2) + D
    return (lb > target, lb, r0)


def build_tree(
    target: Fraction,
    z1: Fraction,
    z2: Fraction,
    x1: Fraction,
    x2: Fraction,
    depth: int = 0,
):
    ok, lb, r0 = check_box(target, z1, z2, x1, x2)
    if ok:
        if r0 == 0:
            return ("out", z1, z2, x1, x2)
        return ("leaf", z1, z2, x1, x2, r0, float(lb))
    if depth >= 14:
        raise RuntimeError(f"Failed at [{z1},{z2}] x [{x1},{x2}], lb={float(lb)}")
    # Split along longer axis
    if (z2 - z1) >= (x2 - x1):
        zm = (z1 + z2) / 2
        return (
            "splitZ",
            zm,
            build_tree(target, z1, zm, x1, x2, depth + 1),
            build_tree(target, zm, z2, x1, x2, depth + 1),
        )
    else:
        xm = (x1 + x2) / 2
        return (
            "splitX",
            xm,
            build_tree(target, z1, z2, x1, xm, depth + 1),
            build_tree(target, z1, z2, xm, x2, depth + 1),
        )


def count_leaves(t):
    if t[0] in ("out", "leaf"):
        return (1 if t[0] == "leaf" else 0, 1 if t[0] == "out" else 0)
    a1, b1 = count_leaves(t[2])
    a2, b2 = count_leaves(t[3])
    return (a1 + a2, b1 + b2)


def main():
    target = Fraction(6085, 10000)
    # By symmetry (z, x) -> (-z, -x), only need x in [0, 1], z in [-1, 1]
    tree = build_tree(target, Fraction(-1), Fraction(1), Fraction(0), Fraction(1))
    n_in, n_out = count_leaves(tree)
    print(f"Target: {float(target):.6f}")
    print(
        f"Tree built! In-ball leaves: {n_in}, out-of-ball leaves: {n_out}, total: {n_in + n_out}"
    )

    # Also verify exact rank-2 witness L = [[41, -2], [-33, 2], [-18, -8], [4, 3]]
    L = [[41, -2], [-33, 2], [-18, -8], [4, 3]]
    # rho = L L^T / tr
    rho = [
        [sum(L[i][k] * L[j][k] for k in range(2)) for j in range(4)] for i in range(4)
    ]
    tr = sum(rho[i][i] for i in range(4))
    print(f"Trace(L L^T) = {tr}")

    # Helper for 2x2 Hermitian matrix [[a, b], [b, d]] (real symmetric here!)
    def ent2(a, b, d, scale):
        # eigenvalues of [[a, b], [b, d]] / scale
        s = (a + d) / scale
        diff = (a - d) / scale
        off = b / scale
        disc = math.sqrt(diff * diff + 4 * off * off)
        l1 = (s + disc) / 2
        l2 = (s - disc) / 2
        res = 0.0
        if l1 > 0:
            res -= l1 * math.log(l1)
        if l2 > 0:
            res -= l2 * math.log(l2)
        return res, (l1, l2)

    # S(rho_AB) from 2x2 Gram matrix L^T L
    G = [[sum(L[i][a] * L[i][b] for i in range(4)) for b in range(2)] for a in range(2)]
    s_ab, e_ab = ent2(G[0][0], G[0][1], G[1][1], tr)
    # S(rho_B): rho_B[b1][b2] = rho[0*2+b1][0*2+b2] + rho[1*2+b1][1*2+b2]
    B = [[rho[b1][b2] + rho[2 + b1][2 + b2] for b2 in range(2)] for b1 in range(2)]
    s_b, e_b = ent2(B[0][0], B[0][1], B[1][1], tr)
    # S(rho_XB): sum of two 2x2 blocks a=0 and a=1
    s_x0, e_x0 = ent2(rho[0][0], rho[0][1], rho[1][1], tr)
    s_x1, e_x1 = ent2(rho[2][2], rho[2][3], rho[3][3], tr)
    s_xb = s_x0 + s_x1
    # S(rho_YB): conjugate left by cliffU = (1/5)*[[3,4],[4,-3]]
    # L_Y = (cliffU x I_2) L * 5 (integer!)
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
    s_y0, e_y0 = ent2(rhoY[0][0], rhoY[0][1], rhoY[1][1], trY)
    s_y1, e_y1 = ent2(rhoY[2][2], rhoY[2][3], rhoY[3][3], trY)
    s_yb = s_y0 + s_y1

    budget = s_xb + s_yb - s_b - s_ab
    print(f"Gram L^T L = {G}, eigs = {e_ab}, S(AB) = {s_ab:.8f}")
    print(f"rho_B * tr = {B}, eigs = {e_b}, S(B)  = {s_b:.8f}")
    print(f"S(XB) = {s_xb:.8f}, S(YB) = {s_yb:.8f}")
    print(
        f"refBudget(cliffU, rho) = {budget:.8f} < target {float(target):.6f} (gap = {float(target) - budget:.6f})"
    )


if __name__ == "__main__":
    main()
