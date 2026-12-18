"""Generate and exact-integer-verify Synora/QuantumGainSO9Data.lean for D18 (SO(9)_2).

Certifies:
  forall u, v in Delta_5, ladder5(u, v, 16) <= 24998 / 100000 < 1 / 4.

Every check performed by this script matches the Lean kernel checker bit-for-bit
using pure exact Nat arithmetic (shifted Sym5 at scale SC = 10^12, U_SCALE = 10^6,
B_SCALE = 10^5).
"""

import heapq
import itertools
import json
import math
import sys
import numpy as np

SC = 10**12
SC2 = SC * SC
U_SCALE = 10**6
B_SCALE = 10**5
B_MULT = SC // B_SCALE  # 10^7, so b_sc = b_small * B_MULT

TARGET_NUM = 24998
TARGET_DEN = 100000

c1_f = math.cos(2 * math.pi / 9)
c2_f = math.cos(4 * math.pi / 9)
c4_f = math.cos(8 * math.pi / 9)
s2_f = math.sqrt(2)

S5_f = np.array(
    [
        [1 / 3, s2_f / 3, s2_f / 3, s2_f / 3, s2_f / 3],
        [s2_f / 3, 2 * c1_f / 3, 2 * c2_f / 3, -1 / 3, 2 * c4_f / 3],
        [s2_f / 3, 2 * c2_f / 3, 2 * c4_f / 3, -1 / 3, 2 * c1_f / 3],
        [s2_f / 3, -1 / 3, -1 / 3, 2 / 3, -1 / 3],
        [s2_f / 3, 2 * c4_f / 3, 2 * c1_f / 3, -1 / 3, 2 * c2_f / 3],
    ]
)
S5_int = [[int(round(S5_f[i, j] * SC)) for j in range(5)] for i in range(5)]
S5_shifted = [[S5_int[i][j] + SC for j in range(5)] for i in range(5)]

# Upper triangle of S5_shifted for Lean
SYM_IDXS = [(i, j) for i in range(5) for j in range(i, 5)]

w_f = np.array([0.5, 1.0, 1.0, 1.0, 1.0])
W_f = np.array([2.0, 1.0, 1.0, 1.0, 1.0])
W_int = [2, 1, 1, 1, 1]
M1_f = (S5_f**2) * w_f[:, None] * w_f[None, :]
# Exact upper bound on M1_f[i, j] * SC (for k=1 integer check)
M1_hi = [[int(math.ceil(M1_f[i, j] * SC)) + 1 for j in range(5)] for i in range(5)]
for i in range(5):
    for j in range(5):
        assert M1_hi[i][j] / SC > M1_f[i, j]


def cdiv(a, b):
    return (a + b - 1) // b


def q_step_shifted(Q, err, b_sc):
    """Exact shifted-Nat Q_{2m} = Q_m D_b Q_m matching Lean's qStepFast."""
    bs = sum(b_sc)
    off = SC2 * (bs + SC)
    p = [SC * sum(b_sc[l] * Q[i][l] for l in range(5)) for i in range(5)]
    Q2 = [[0] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(i, 5):
            wd = sum(b_sc[l] * Q[i][l] * Q[j][l] for l in range(5))
            val = (wd + off - (p[i] + p[j])) // SC2
            assert val >= 0
            Q2[i][j] = Q2[j][i] = val
    e2 = 1 + cdiv(2 * err * bs + cdiv(err * err * bs, SC), SC)
    return Q2, e2


def check_vertex_exact(a_int, b_small, k, M_u):
    """Bit-for-bit match with Lean's checkVertex.
    a_int: 5 Nats in [0, SC] (a_i = a_int[i] / SC)
    b_small: 5 Nats in [1, B_SCALE] (b_j = b_small[j] / B_SCALE = (b_small[j]*B_MULT) / SC)
    k: 2, 4, 8, or 16
    M_u: Nat in [1, U_SCALE] (cap M = M_u / U_SCALE)
    """
    assert all(0 <= x <= SC for x in a_int)
    assert all(1 <= x <= B_SCALE for x in b_small)
    b_sc = [x * B_MULT for x in b_small]
    Q, err = q_step_shifted(S5_shifted, 1, a_int)
    steps = {2: 0, 4: 1, 8: 2, 16: 3}[k]
    for _ in range(steps):
        Q, err = q_step_shifted(Q, err, b_sc)
    # Final diagonal D[j] = sum_l b_l * (Q[j,l] - SC)^2 / SC^2
    bs = sum(b_sc)
    err_D = 1 + cdiv(2 * err * bs + cdiv(err * err * bs, SC), SC)
    D_lo = []
    D_hi = []
    for j in range(5):
        # (Q[j,l] - SC)^2 as pure Nat:
        acc = sum(b_sc[l] * ((Q[j][l] - SC) ** 2) for l in range(5))
        d_hat = acc // SC2
        D_lo.append(max(0, d_hat - err_D))
        D_hi.append(d_hat + err_D + 1)
    # val_true = sum_j (b_small[j] / B_SCALE) * (D[j] / SC) in [val_lo / SC, val_hi / SC]
    val_lo = sum(b_small[j] * D_lo[j] for j in range(5)) // B_SCALE
    val_hi = cdiv(sum(b_small[j] * D_hi[j] for j in range(5)), B_SCALE)
    if val_lo <= 0:
        return False
    # S_v_small = sum_j W_int[j] * b_small[j]^k (exact Nat; true S_v = S_v_small / B_SCALE^k)
    # grad[j] = (S_v / (W_j * (b_small[j]/B_SCALE)^{k-1})) * (D[j] / SC)
    #         = (S_v_small / (W_int[j] * b_small[j]^{k-1} * B_SCALE)) * (D[j] / SC)
    S_v_small = sum(W_int[j] * (b_small[j] ** k) for j in range(5))
    G_hi = [
        cdiv(S_v_small * D_hi[j], W_int[j] * (b_small[j] ** (k - 1)) * B_SCALE)
        for j in range(5)
    ]
    # Knapsack max of G_hi with cap M = M_u / U_SCALE
    gs = sorted(G_hi, reverse=True)
    rem = U_SCALE
    g_acc = 0
    for x in gs:
        take = min(M_u, rem)
        g_acc += x * take
        rem -= take
        if rem == 0:
            break
    G_cap = cdiv(g_acc, U_SCALE)
    Bk = B_SCALE**k
    # Check both val_lo and val_hi (exact S_v = S_v_small / B_SCALE^k normalization):
    ok_lo = (((k - 1) * val_lo + G_cap) ** k) * Bk * TARGET_DEN <= (k**k) * (
        val_lo ** (k - 1)
    ) * S_v_small * SC * TARGET_NUM
    ok_hi = (((k - 1) * val_hi + G_cap) ** k) * Bk * TARGET_DEN <= (k**k) * (
        val_hi ** (k - 1)
    ) * S_v_small * SC * TARGET_NUM
    return ok_lo and ok_hi


def check_k1_exact(lo_u, hi_u):
    """Exact integer k=1 knapsack check matching Lean."""
    M_u = max(hi_u)
    # For each j, maximize sum_i M1_hi[i][j] * u_i over lo_u <= u <= hi_u, sum u = U_SCALE
    g1 = []
    for j in range(5):
        col = [M1_hi[i][j] for i in range(5)]
        order = sorted(range(5), key=lambda i: -col[i])
        rem = U_SCALE - sum(lo_u)
        if rem < 0:
            return True  # empty box!
        acc = sum(col[i] * lo_u[i] for i in range(5))
        for i in order:
            take = min(hi_u[i] - lo_u[i], rem)
            acc += col[i] * take
            rem -= take
            if rem == 0:
                break
        g1.append(cdiv(acc, U_SCALE))
    gs = sorted(g1, reverse=True)
    rem = U_SCALE
    g_acc = 0
    for x in gs:
        take = min(M_u, rem)
        g_acc += x * take
        rem -= take
        if rem == 0:
            break
    return g_acc * TARGET_DEN <= U_SCALE * SC * TARGET_NUM


def tighten_u_int(lo, hi):
    """Exact integer tightening of u-box on Z_3-reduced Delta_5 (u_4 >= u_1, u_4 >= u_2)."""
    lo = list(lo)
    hi = list(hi)
    for _ in range(5):
        lo[4] = max(lo[4], lo[1], lo[2])
        hi[1] = min(hi[1], hi[4])
        hi[2] = min(hi[2], hi[4])
        for i in range(5):
            if lo[i] > hi[i]:
                return None
        s_lo = sum(lo)
        s_hi = sum(hi)
        if s_lo > U_SCALE or s_hi < U_SCALE:
            return None
        for i in range(5):
            lo[i] = max(lo[i], U_SCALE - (s_hi - hi[i]))
            hi[i] = min(hi[i], U_SCALE - (s_lo - lo[i]))
            if lo[i] > hi[i]:
                return None
    return lo, hi


def floor_kth_root_scaled(u_int, W_i, k):
    """Largest a_int in [0, SC] such that W_i * a_int^k * U_SCALE <= u_int * SC^k."""
    if u_int <= 0:
        return 0
    rhs = u_int * (SC**k)
    est = int(((u_int / (U_SCALE * W_i)) ** (1.0 / k)) * SC)
    est = max(0, min(SC, est))
    while est > 0 and W_i * (est**k) * U_SCALE > rhs:
        est -= 1
    while est < SC and W_i * ((est + 1) ** k) * U_SCALE <= rhs:
        est += 1
    return est


def ceil_kth_root_scaled(u_int, W_i, k):
    """Smallest a_int in [0, SC] such that u_int * SC^k <= W_i * a_int^k * U_SCALE."""
    if u_int <= 0:
        return 0
    lhs = u_int * (SC**k)
    est = int(math.ceil(((u_int / (U_SCALE * W_i)) ** (1.0 / k)) * SC))
    est = max(0, min(SC, est))
    while est < SC and W_i * (est**k) * U_SCALE < lhs:
        est += 1
    while est > 0 and W_i * ((est - 1) ** k) * U_SCALE >= lhs:
        est -= 1
    return est


def compute_cut_verts_exact_int(lo_a, hi_a, active, c_small, k, R_act_u):
    """Exact integer computation of upper vertices of [lo_a, hi_a] on active coords
    subject to sum_{i in active} (W_i * k * c_i^{k-1}) * a_i <= rhs_act,
    with frozen coords fixed at hi_a[i].

    c_small[i] in [0, B_SCALE] represents c_i = c_small[i] / B_SCALE.
    Inequality for exact a_i = a_int[i] / SC:
      sum_{i in active} W_i * (k * c_i^{k-1} * a_i - (k-1) * c_i^k) <= R_act_u / U_SCALE
    Multiply by U_SCALE * B_SCALE^k * SC:
      sum_{i in active} N_i * a_int[i] <= RHS_int
    where:
      N_i = W_int[i] * k * c_small[i]^{k-1} * B_SCALE * U_SCALE
      RHS_int = (R_act_u * B_SCALE^k + (k-1) * U_SCALE * sum_{i in active} W_int[i] * c_small[i]^k) * SC.
    For every edge intersection, we take CEIL for xj (safe upper bound by monotonicity of Phi_k!),
    clamped to [lo_a[j], hi_a[j]].
    """
    Bk = B_SCALE**k
    N = [W_int[i] * k * (c_small[i] ** (k - 1)) * B_SCALE * U_SCALE for i in range(5)]
    RHS = (
        R_act_u * Bk
        + (k - 1) * U_SCALE * sum(W_int[i] * (c_small[i] ** k) for i in active)
    ) * SC

    # If hi_a itself satisfies sum_{i in active} N_i * hi_a[i] <= RHS: only 1 vertex (hi_a)!
    if sum(N[i] * hi_a[i] for i in active) <= RHS:
        return [list(hi_a)]

    R_rem = RHS - sum(N[i] * lo_a[i] for i in active)
    if R_rem < 0:
        return []  # Empty intersection!

    seen = set()
    verts = []
    for j in active:
        if N[j] == 0:
            continue
        other = [i for i in active if i != j]
        branch = [
            i
            for i in other
            if hi_a[i] > lo_a[i] and N[i] * (hi_a[i] - lo_a[i]) <= R_rem
        ]
        for bits in itertools.product([0, 1], repeat=len(branch)):
            v = list(hi_a)  # frozen coords at hi_a
            for i in active:
                v[i] = lo_a[i]
            for idx, b in zip(branch, bits):
                if b:
                    v[idx] = hi_a[idx]
            used = sum(N[i] * v[i] for i in active if i != j)
            if used > RHS:
                continue
            # Exact real intersection is (RHS - used) / N[j].
            # Valid vertex iff lo_a[j] <= real_xj <= hi_a[j], i.e., N[j]*lo_a[j] <= RHS - used <= N[j]*hi_a[j].
            rem_j = RHS - used
            if rem_j >= N[j] * lo_a[j] and rem_j <= N[j] * hi_a[j]:
                # Safe upper bound: ceil(rem_j / N[j]), clamped to hi_a[j]
                xj = min(hi_a[j], cdiv(rem_j, N[j]))
                v[j] = xj
                key = tuple(v)
                if key not in seen:
                    seen.add(key)
                    verts.append(v)
    return verts


# Fast float helpers for search (certificate is always verified by check_vertex_exact!)
def knapsack_max_f(g, M):
    gs = np.sort(g)[::-1]
    rem = 1.0
    val = 0.0
    for x in gs:
        take = min(M, rem)
        val += x * take
        rem -= take
        if rem <= 1e-15:
            break
    return val


def find_v_opt_cap_f(a_vec, k, M, n_iter=18):
    A = np.sqrt(np.maximum(a_vec, 0.0))[:, None] * S5_f
    v = np.ones(5) / 5.0
    for _ in range(n_iter):
        b = (w_f * np.maximum(v, 1e-15)) ** (1.0 / (2 * k))
        X = A * b[None, :]
        _, s, Vt = np.linalg.svd(X)
        g = np.sum((Vt.T**2) * (s ** (2 * k))[None, :], axis=1)
        tot = np.sum(g)
        if tot <= 0:
            break
        v_new = g / tot
        if np.max(v_new) > M + 1e-12:
            v_p = np.zeros(5)
            active = np.ones(5, dtype=bool)
            rem = 1.0
            while True:
                sg = np.sum(g[active])
                if sg <= 0:
                    v_p[active] = rem / np.sum(active)
                    break
                cand = rem * g[active] / sg
                over = cand > M
                if not np.any(over):
                    v_p[active] = cand
                    break
                idx = np.where(active)[0][over]
                v_p[idx] = M
                active[idx] = False
                rem -= M * len(idx)
            v_new = v_p
        v_new = np.maximum(v_new, 1e-12)
        v_new /= np.sum(v_new)
        if np.max(np.abs(v_new - v)) < 1e-9:
            v = v_new
            break
        v = v_new
    return v


def cl_ub_cap_f(a_vec, v, k, M):
    A = np.sqrt(np.maximum(a_vec, 0.0))[:, None] * S5_f
    b = (w_f * v) ** (1.0 / (2 * k))
    X = A * b[None, :]
    U_svd, s, Vt = np.linalg.svd(X)
    val = np.sum(s ** (2 * k))
    if val <= 1e-18:
        return 0.0
    P = U_svd.T @ A
    diag_C = np.sum((P**2) * (s ** (2 * k - 2))[:, None], axis=0)
    grad = (w_f ** (1.0 / k)) * (v ** (1.0 / k - 1.0)) * diag_C
    gmax = knapsack_max_f(grad, M)
    return (
        (1.0 - 1.0 / k) * (val ** (1.0 / k))
        + (1.0 / k) * (val ** (1.0 / k - 1.0)) * gmax
    ) ** k


def v_to_b_small(v, k):
    bf = (w_f * np.maximum(v, 1e-15)) ** (1.0 / k)
    return [max(1, min(B_SCALE, int(round(x * B_SCALE)))) for x in bf]


def try_certify_leaf_exact(lo_u, hi_u):
    """Attempt to certify box [lo_u, hi_u] with exact integer arithmetic!
    Returns (cert_dict, est_ub, gaps_f, c_u_f) where cert_dict is None if not certified.
    """
    if check_k1_exact(lo_u, hi_u):
        return {"kind": "k1", "lo_u": lo_u, "hi_u": hi_u}, 0.0, np.zeros(5), np.zeros(5)

    M_u = max(hi_u)
    M_f = M_u / U_SCALE
    lo_uf = np.array(lo_u, dtype=float) / U_SCALE
    hi_uf = np.array(hi_u, dtype=float) / U_SCALE
    mid_uf = 0.5 * (lo_uf + hi_uf)
    mid_uf /= np.sum(mid_uf)

    best_ub = 1.0
    best_gaps = hi_uf - lo_uf
    best_cu = 0.5 * (lo_uf + hi_uf)

    for k in [2, 4, 8, 16]:
        a_mf = (w_f * mid_uf) ** (1.0 / k)
        v_mf = find_v_opt_cap_f(a_mf, k, M_f, 12)
        ub_mid = cl_ub_cap_f(a_mf, v_mf, k, M_f)
        if ub_mid > 0.24995:
            continue

        lo_a = [floor_kth_root_scaled(lo_u[i], W_int[i], k) for i in range(5)]
        hi_a = [ceil_kth_root_scaled(hi_u[i], W_int[i], k) for i in range(5)]

        # Try hi_a alone first (1 vertex!)
        hi_af = np.array(hi_a, dtype=float) / SC
        v_hif = find_v_opt_cap_f(hi_af, k, M_f, 15)
        b_hi = v_to_b_small(v_hif, k)
        if cl_ub_cap_f(hi_af, v_hif, k, M_f) < 0.24996 and check_vertex_exact(
            hi_a, b_hi, k, M_u
        ):
            return (
                {
                    "kind": "hi",
                    "k": k,
                    "lo_u": lo_u,
                    "hi_u": hi_u,
                    "hi_a": hi_a,
                    "b": b_hi,
                    "nverts": 1,
                },
                0.0,
                np.zeros(5),
                np.zeros(5),
            )

        # Compute minimax c_small
        lo_af = np.array(lo_a, dtype=float) / SC
        c_f = np.zeros(5)
        for i in range(5):
            if hi_af[i] - lo_af[i] < 1e-12:
                c_f[i] = lo_af[i]
            else:
                c_f[i] = (
                    (hi_af[i] ** k - lo_af[i] ** k) / (k * (hi_af[i] - lo_af[i]))
                ) ** (1.0 / (k - 1))
        c_small = [max(0, min(B_SCALE, int(round(x * B_SCALE)))) for x in c_f]
        gaps = W_f * (hi_af**k - (k * (c_f ** (k - 1)) * hi_af - (k - 1) * (c_f**k)))
        c_uf = W_f * (c_f**k)

        # Order coords by hi_u - lo_u descending
        order = list(np.argsort(-(hi_uf - lo_uf)))
        for sz in [2, 3, 4, 5]:
            active = [int(i) for i in sorted(order[:sz])]
            frozen = [i for i in range(5) if i not in active]
            R_act_u = U_SCALE - sum(lo_u[i] for i in frozen)
            verts = compute_cut_verts_exact_int(lo_a, hi_a, active, c_small, k, R_act_u)
            if not verts:
                return (
                    {
                        "kind": "empty_cut",
                        "k": k,
                        "lo_u": lo_u,
                        "hi_u": hi_u,
                        "lo_a": lo_a,
                        "hi_a": hi_a,
                        "active": active,
                        "c_small": c_small,
                        "nverts": 0,
                    },
                    0.0,
                    np.zeros(5),
                    np.zeros(5),
                )

            # Fast float pre-check on all vertices before exact integer check
            b_list = []
            all_ok = True
            worst_v_ub = 0.0
            for va in verts:
                vaf = np.array(va, dtype=float) / SC
                ub1 = cl_ub_cap_f(vaf, v_hif, k, M_f)
                if ub1 < 0.24994:
                    bs = b_hi
                    if check_vertex_exact(va, bs, k, M_u):
                        b_list.append(bs)
                        worst_v_ub = max(worst_v_ub, ub1)
                        continue
                # Refine v_opt for this vertex
                v2f = find_v_opt_cap_f(vaf, k, M_f, 18)
                ub2 = cl_ub_cap_f(vaf, v2f, k, M_f)
                worst_v_ub = max(worst_v_ub, ub2)
                if ub2 >= 0.24996:
                    all_ok = False
                    break
                b2 = v_to_b_small(v2f, k)
                if not check_vertex_exact(va, b2, k, M_u):
                    # Try more iterations
                    v2f = find_v_opt_cap_f(vaf, k, M_f, 40)
                    b2 = v_to_b_small(v2f, k)
                    if not check_vertex_exact(va, b2, k, M_u):
                        all_ok = False
                        break
                b_list.append(b2)
            if all_ok:
                return (
                    {
                        "kind": "cut",
                        "k": k,
                        "lo_u": lo_u,
                        "hi_u": hi_u,
                        "lo_a": lo_a,
                        "hi_a": hi_a,
                        "active": active,
                        "c_small": c_small,
                        "verts": verts,
                        "bs": b_list,
                        "nverts": len(verts),
                    },
                    0.0,
                    np.zeros(5),
                    np.zeros(5),
                )
            if worst_v_ub < best_ub:
                best_ub = worst_v_ub
                best_gaps = gaps
                best_cu = c_uf

    return None, best_ub, best_gaps, best_cu


def build_tree():
    """Build exact integer BSP tree over Z_3-reduced Delta_5."""
    root_lo, root_hi = tighten_u_int([0, 0, 0, 0, 0], [U_SCALE] * 5)
    # Build explicit tree structure: {'type': 'split', 'axis': j, 'mid': m, 'left': ..., 'right': ...}
    # or {'type': 'leaf', 'cert': ...}
    node_root = {"lo": root_lo, "hi": root_hi}
    cert0, ub0, g0, c0 = try_certify_leaf_exact(root_lo, root_hi)
    if cert0 is not None:
        node_root["type"] = "leaf"
        node_root["cert"] = cert0
        return node_root, [cert0]

    pq = [(-ub0, 0, node_root, g0, c0)]
    cnt = 1
    leaves = []
    while pq:
        neg_ub, _, node, gaps, c_u = heapq.heappop(pq)
        lo, hi = node["lo"], node["hi"]
        # Choose split coordinate with largest gap (and hi > lo + 1)
        cand = [i for i in range(5) if hi[i] - lo[i] >= 2]
        assert cand, f"Cannot split atomic box {lo}..{hi}"
        j = max(cand, key=lambda i: gaps[i])
        if gaps[j] <= 0:
            j = max(cand, key=lambda i: hi[i] - lo[i])
        cu_int = int(round(c_u[j] * U_SCALE))
        if (
            lo[j] + max(1, (hi[j] - lo[j]) // 10)
            < cu_int
            < hi[j] - max(1, (hi[j] - lo[j]) // 10)
        ):
            mid = cu_int
        else:
            mid = (lo[j] + hi[j]) // 2
        if mid <= lo[j]:
            mid = lo[j] + 1
        if mid >= hi[j]:
            mid = hi[j] - 1

        node["type"] = "split"
        node["axis"] = int(j)
        node["mid"] = int(mid)

        # Left child: u_j <= mid; Right child: u_j >= mid
        l_hi = list(hi)
        l_hi[j] = mid
        r_lo = list(lo)
        r_lo[j] = mid

        for side, (alo, ahi) in [("left", (lo, l_hi)), ("right", (r_lo, hi))]:
            t = tighten_u_int(alo, ahi)
            if t is None:
                node[side] = {"type": "empty", "lo": alo, "hi": ahi}
            else:
                tlo, thi = t
                child = {"lo": tlo, "hi": thi}
                node[side] = child
                cert, ub, g, c = try_certify_leaf_exact(tlo, thi)
                if cert is not None:
                    child["type"] = "leaf"
                    child["cert"] = cert
                    leaves.append(cert)
                else:
                    heapq.heappush(pq, (-ub, cnt, child, g, c))
                    cnt += 1

        if (len(leaves) + len(pq)) % 200 == 0:
            print(
                f"  progress: leaves={len(leaves)}, open={len(pq)}, worst={-pq[0][0] if pq else 0:.6f}",
                flush=True,
            )

    return node_root, leaves


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(
        description="Build exact integer SO(9)_2 V_5 certificate."
    )
    parser.add_argument("--out", default="/tmp/so9_cert.json", help="Output JSON path")
    args = parser.parse_args()
    print(
        "Building exact integer SO(9)_2 V_5 certificate (TARGET = 24998/100000)...",
        flush=True,
    )
    tree, leaves = build_tree()
    by_k = {1: 0, 2: 0, 4: 0, 8: 0, 16: 0}
    verts_by_k = {1: 0, 2: 0, 4: 0, 8: 0, 16: 0}
    qsteps_map = {1: 0, 2: 1, 4: 2, 8: 3, 16: 4}
    tot_qs = 0
    for lf in leaves:
        k = 1 if lf["kind"] == "k1" else lf["k"]
        nv = lf.get("nverts", 0)
        by_k[k] += 1
        verts_by_k[k] += nv
        tot_qs += nv * qsteps_map[k]
    print(
        f"DONE! leaves={len(leaves)}, tot_verts={sum(verts_by_k.values())}, tot_qSteps={tot_qs}"
    )
    print(f"  by_k={by_k}")
    print(f"  verts_by_k={verts_by_k}")
    with open(args.out, "w") as f:
        json.dump(tree, f)
    print(f"Saved verified tree to {args.out}")
