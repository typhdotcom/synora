"""Discovery script for upcoming Pillar III, part 2 (Cliff A).

Tests three specific finite examples (discovery evidence only; not imported by any Lean proof):
1. `TwistGamma384` (SmallGroup(384, 5851) = TwistP(0, 1, 0, 0, 0) |> C_3):
   verifies `|G| = 384`, `|O^2(G)| = 24`, `[O^2(G), O^2(G)] = Q_8`, `[G, G] <= Q_8`
   (on generators), and computes `oPrimeFloor nu_2(k) = 8` for `k in {1, 2, 3}`.
2. A 1-vertex, 2-clock `MGSys` (`f = 1` iff `b00 == 0 and b10 == 1`):
   verifies `T_0 o T_1 != T_1 o T_0` on `init = (1, 1, 1, 1)` while the full
   generated transition monoid `<T_0, T_1>` has size 7 and is strictly aperiodic
   (`m^2 = m^3`, zero nontrivial subgroups).
3. A 4-world Heyting-GL `HFrame` (`le = diag U {(1, 2)}`, `acc = {(3, 1), (3, 2), (3, 0), (1, 0)}`):
   verifies all `HFrame` axioms, checks `Box_i(Box_c(A)) != Box_c(Box_i(A))` on both
   `A = {2, 3}` and `A = empty`, and checks that every nonempty word of length <= 4
   in `{Box_i, Box_c}` is nilpotent to the constant-top operator on all upward-closed sets.
"""

from itertools import product


def check_twist384():
    """Check O^2, [O^2, O^2] = Q_8, and oPrimeFloor nu_2(k) for k in {1, 2, 3} on TwistGamma384."""

    def carry8(k1, k2):
        return 1 if k1 + k2 >= 8 else 0

    def q8_kappa(u, v):
        return (u[0] * v[0] + u[1] * v[1] + u[1] * v[0]) % 2

    def fz_act(s, v):
        x, y = v
        if s % 3 == 0:
            return (x, y)
        if s % 3 == 1:
            return (y, (x + y) % 2)
        return ((x + y) % 2, x)

    def mul(a, b):
        k1, j1, v1, z1, s1 = a
        k2, j2, v2, z2, s2 = b
        v2_rot = fz_act(s1, v2)
        k = (k1 + k2) % 8
        j = (j1 + j2) % 2
        v = ((v1[0] + v2_rot[0]) % 2, (v1[1] + v2_rot[1]) % 2)
        z = (z1 + z2 + carry8(k1, k2) + q8_kappa(v1, v2_rot)) % 2
        s = (s1 + s2) % 3
        return (k, j, v, z, s)

    one = (0, 0, (0, 0), 0, 0)
    elems = [
        (k, j, (x, y), z, s)
        for k in range(8)
        for j in range(2)
        for x in range(2)
        for y in range(2)
        for z in range(2)
        for s in range(3)
    ]
    assert len(elems) == 384

    def chi8(g):
        k, j, _, _, _ = g
        return (k + 4 * j) % 8

    def order(g):
        cur = one
        for r in range(1, 385):
            cur = mul(cur, g)
            if cur == one:
                return r
        raise RuntimeError("element order exceeded group size")

    def inv(g):
        cur = g
        while True:
            nxt = mul(cur, g)
            if nxt == one:
                return cur
            cur = nxt

    def comm(a, b):
        return mul(mul(a, b), mul(inv(a), inv(b)))

    def closure(gens):
        S = {one}
        gens = list(gens)
        changed = True
        while changed:
            changed = False
            for a in list(S):
                for b in gens:
                    ab = mul(a, b)
                    if ab not in S:
                        S.add(ab)
                        changed = True
        return S

    odd_elems = [g for g in elems if order(g) % 2 == 1]
    o2 = closure(odd_elems)
    assert len(o2) == 24
    assert len(elems) // len(o2) == 16

    Q8 = {g for g in elems if g[0] == 0 and g[1] == 0 and g[4] == 0}
    comm_o2 = closure({comm(a, b) for a in o2 for b in o2})
    assert len(Q8) == 8
    assert comm_o2 == Q8

    gens = [
        (1, 0, (0, 0), 0, 0),
        (0, 1, (0, 0), 0, 0),
        (0, 0, (1, 0), 0, 0),
        (0, 0, (0, 1), 0, 0),
        (0, 0, (0, 0), 0, 1),
    ]
    assert all(comm(a, b) in Q8 for a in gens for b in gens)
    assert closure(gens) == set(elems)
    # Since Q8 = [O^2, O^2] <= [H, H] <= [G, G] <= Q8 (Q8 is normal in G), every H >= O^2 has [H, H] = Q8.
    assert all(mul(mul(g, q), inv(g)) in Q8 for g in gens for q in Q8)

    q_elems = [(k, j) for k in range(8) for j in range(2)]
    q_subs = set()
    for g1 in q_elems:
        for g2 in q_elems:
            S = {(0, 0)}
            ch = True
            while ch:
                ch = False
                for a in list(S):
                    for b in (g1, g2):
                        c = ((a[0] + b[0]) % 8, (a[1] + b[1]) % 2)
                        if c not in S:
                            S.add(c)
                            ch = True
            q_subs.add(frozenset(S))
    assert len(q_subs) == 11

    print(
        f"|TwistGamma384| = {len(elems)}, |O^2| = {len(o2)}, [G : O^2] = {len(elems) // len(o2)}"
    )
    print(
        f"|Q8| = {len(Q8)}, [O^2, O^2] == Q8: True, [G, G] <= Q8: True, #subgroups(C8 x C2) = {len(q_subs)}"
    )

    for exp_k in (1, 2, 3):
        q = 2**exp_k
        best = 999
        for qs in q_subs:
            H = [g for g in elems if (g[0], g[1]) in qs]
            ok = True
            for h in H:
                cur = one
                for _ in range(q):
                    cur = mul(cur, h)
                if cur in Q8 and chi8(h) != 0:
                    ok = False
                    break
            if ok:
                idx = 384 // len(H)
                if idx < best:
                    best = idx
        assert best == 8, f"Expected oPrimeFloor nu_2({exp_k}) = 8, got {best}"
        print(
            f"TwistGamma384 at p=2, k={exp_k} (q={q}): oPrimeFloor nu_2({exp_k}) = {best}"
        )


def check_noncomm_aperiodic_mgsys():
    """Check 1-vertex 2-clock MGSys non-commutation and full monoid aperiodicity."""

    def f(s):
        b00, _b01, b10, _b11 = s
        return 1 if (b00 == 0 and b10 == 1) else 0

    def step(c, s):
        b00, b01, b10, b11 = s
        v = f(s)
        if c == 0:
            return (b00 & (v ^ 0), b01 & (v ^ 1), b10, b11)
        return (b00, b01, b10 & (v ^ 0), b11 & (v ^ 1))

    states = list(product([0, 1], repeat=4))
    T0 = tuple(step(0, s) for s in states)
    T1 = tuple(step(1, s) for s in states)
    idx = {s: i for i, s in enumerate(states)}

    def comp(A, B):
        return tuple(A[idx[B[i]]] for i in range(len(states)))

    T01 = comp(T0, T1)
    T10 = comp(T1, T0)
    init_i = idx[(1, 1, 1, 1)]
    assert T01[init_i] == (0, 1, 0, 1)
    assert T10[init_i] == (0, 1, 1, 0)
    assert T01 != T10

    Id = tuple(states)
    M = {Id, T0, T1}
    changed = True
    while changed:
        changed = False
        for a in list(M):
            for b in (T0, T1):
                c = comp(a, b)
                if c not in M:
                    M.add(c)
                    changed = True
    assert len(M) == 7

    max_index = 0
    for m in M:
        cur = m
        for k in range(1, 20):
            nxt = comp(m, cur)
            if nxt == cur:
                max_index = max(max_index, k)
                break
            cur = nxt
        else:
            raise AssertionError("Non-aperiodic element found")
    assert max_index == 2
    print(
        f"MGSys 1-vert 2-clock: T0(T1(init)) = {T01[init_i]}, T1(T0(init)) = {T10[init_i]}, "
        f"|monoid| = {len(M)}, max aperiodic index = {max_index}"
    )


def check_noncomm_aperiodic_heyting():
    """Check 4-world HFrame non-commutation of Box_i, Box_c and nilpotence to const_top."""
    W = [0, 1, 2, 3]
    le = {(w, w) for w in W} | {(1, 2)}
    acc = {(3, 1), (3, 2), (3, 0), (1, 0)}

    for x in W:
        for y in W:
            for z in W:
                if (x, y) in le and (y, z) in le:
                    assert (x, z) in le
                if (x, y) in acc and (y, z) in acc:
                    assert (x, z) in acc
                if (x, y) in le and (y, z) in acc:
                    assert (x, z) in acc
                if (x, y) in acc and (y, z) in le:
                    assert (x, z) in acc
        assert (x, x) not in acc

    max_w = {w for w in W if all(u == w for u in W if (w, u) in le)}
    accC = {(w, u) for (w, u) in acc if u in max_w}
    ups = [
        frozenset(S)
        for mask in range(16)
        for S in [{w for w in W if (mask >> w) & 1}]
        if all(u in S for w in S for u in W if (w, u) in le)
    ]
    top = frozenset(W)

    def boxI(S):
        return frozenset(w for w in W if all(u in S for u in W if (w, u) in acc))

    def boxC(S):
        return frozenset(w for w in W if all(u in S for u in W if (w, u) in accC))

    for A in (frozenset({2, 3}), frozenset()):
        assert A in ups
        assert boxI(boxC(A)) == frozenset({0, 1, 2})
        assert boxC(boxI(A)) == top
        assert boxI(boxC(A)) != boxC(boxI(A))

    # Verify every nonempty operator in <Box_i, Box_c> is nilpotent to const_top within |W| steps.
    ops = {"I": boxI, "C": boxC}
    for length in range(1, len(W) + 1):
        for word in product(("I", "C"), repeat=length):

            def apply_word(S, w=word):
                cur = S
                for ch in reversed(w):
                    cur = ops[ch](cur)
                return cur

            for A in ups:
                cur = A
                for _ in range(len(W)):
                    cur = apply_word(cur)
                assert cur == top

    print(
        "4-world HFrame: Box_i(Box_c(A)) = {0, 1, 2} != {0, 1, 2, 3} = Box_c(Box_i(A)) "
        "on A = {2, 3} and A = empty; all nonempty words nilpotent to top in <= 4 steps"
    )


if __name__ == "__main__":
    check_twist384()
    check_noncomm_aperiodic_mgsys()
    check_noncomm_aperiodic_heyting()
