# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
r"""
Recon for Pillar III (Cliff B): Active vs. Passive Hopf Horizon (D4 / Q8 / H8).

Computes exact 2-site and 3-site commutant algebras (End_A(E^{\otimes n})) and
active/passive operational invariants for:
  - D4 (dihedral group of order 8, FS indicator +1, cocommutative)
  - Q8 (quaternion group of order 8, FS indicator -1, cocommutative)
  - H8 (Kac-Paljutkin Hopf algebra of dim 8, FS indicator +1, non-cocommutative)

Tests:
1. 2-site commutants: exact local-unitary equivalence (U1 \otimes U2) vs.
   identical-copy / SWAP separation (U \otimes U).
2. 3-site commutants: blind algebra isomorphism (Wedderburn dimensions),
   pair-channel inclusions, SWAP/triangle holonomy, and basis-blind triple traces.
3. All-n local-unitary gauge U(n) = \bigotimes_{k < n} diag(1, exp(i (2k-1) pi / 4))
   conjugating End_{H8}(E^{\otimes n}) identically onto End_{D4}(E^{\otimes n}) = End_{Q8}(E^{\otimes n}).
"""

import json
import numpy as np


def kron_list(mats):
    out = np.array([[1.0 + 0j]])
    for m in mats:
        out = np.kron(out, m)
    return out


def commutant_basis(gens, tol=1e-10):
    """Orthonormal basis (as dxd matrices) of {M : [M, g] = 0 for all g in gens}."""
    d = gens[0].shape[0]
    I = np.eye(d, dtype=complex)
    blocks = []
    for g in gens:
        # vec(g M - M g) = (I \otimes g - g^T \otimes I) vec(M)
        # using row-major vec: vec(A X B) = (A \otimes B^T) vec(X)
        # so vec(g M - M g) = (g \otimes I - I \otimes g^T) vec(M)
        blocks.append(np.kron(g, I) - np.kron(I, g.T))
    A = np.vstack(blocks)
    _, s, vh = np.linalg.svd(A, full_matrices=True)
    rank = np.sum(s > tol * (s[0] if len(s) else 1.0))
    null = vh[rank:, :]
    return [row.reshape(d, d) for row in null]


def algebra_proj(basis):
    """Orthogonal projector onto span(basis) in C^{d^2}."""
    V = np.column_stack([m.ravel() for m in basis])
    Q, _ = np.linalg.qr(V)
    return Q @ Q.conj().T


def in_span(M, P, tol=1e-9):
    v = M.ravel()
    return np.linalg.norm(v - P @ v) < tol * max(1.0, np.linalg.norm(v))


def swap_matrix(d1=2, d2=2):
    S = np.zeros((d1 * d2, d1 * d2), dtype=complex)
    for i in range(d1):
        for j in range(d2):
            S[j * d1 + i, i * d2 + j] = 1.0
    return S


def perm3_matrix(perm):
    r"""Permutation unitary on (C^2)^{\otimes 3}: |b0 b1 b2> -> |b_{perm[0]} b_{perm[1]} b_{perm[2]}>."""
    U = np.zeros((8, 8), dtype=complex)
    for idx in range(8):
        bits = [(idx >> (2 - k)) & 1 for k in range(3)]
        nbits = [bits[perm[k]] for k in range(3)]
        nidx = (nbits[0] << 2) | (nbits[1] << 1) | nbits[2]
        U[nidx, idx] = 1.0
    return U


# --- Symmetry generators on n copies of the 2-dim irrep E ---


def d4_gens(n):
    r = np.array([[0, -1], [1, 0]], dtype=complex)
    s = np.array([[1, 0], [0, -1]], dtype=complex)
    return [kron_list([r] * n), kron_list([s] * n)]


def q8_gens(n):
    i_mat = np.array([[1j, 0], [0, -1j]], dtype=complex)
    j_mat = np.array([[0, 1], [-1, 0]], dtype=complex)
    return [kron_list([i_mat] * n), kron_list([j_mat] * n)]


def h8_gens(n):
    X = np.array([[1, 0], [0, -1]], dtype=complex)
    Y = np.array([[-1, 0], [0, 1]], dtype=complex)
    Z = np.array([[0, 1], [1, 0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    xs, ys, zs = X, Y, Z
    for _ in range(1, n):
        eye = np.eye(xs.shape[0], dtype=complex)
        twist = (
            np.kron(eye, I2) + np.kron(eye, X) + np.kron(ys, I2) - np.kron(ys, X)
        ) / 2.0
        zs = twist @ np.kron(zs, Z)
        xs = np.kron(xs, X)
        ys = np.kron(ys, Y)
    return [xs, ys, zs]


def h8_pair_channel_vecs(gens2):
    """Find the 4 rank-1 invariant subspaces (as 2x2 matrices S_k) of E (x) E."""
    # End_A(E (x) E) is commutative of dim 4 (four 1D irreps). Use complex
    # random coefficients c * b + conj(c) * b^H so anti-Hermitian real basis
    # elements (like i*[[0,-1],[1,0]]) are NOT projected out!
    basis = commutant_basis(gens2)
    rng = np.random.default_rng(42)
    coeffs = rng.normal(size=len(basis)) + 1j * rng.normal(size=len(basis))
    H = sum(c * b + np.conj(c) * b.conj().T for c, b in zip(coeffs, basis))
    vals, vecs = np.linalg.eigh(H)
    # Sanity check: eigenvalues must be distinct
    diffs = np.diff(np.sort(vals))
    assert np.all(diffs > 1e-6), f"Degenerate eigenvalues: {vals}"
    return [vecs[:, k].reshape(2, 2) for k in range(4)]


def pair_subalgebra_projectors(comm3_P, keep):
    r"""Find the 4 rank-1 projectors in End(E^{\otimes 3}) acting only on pair `keep` (0-indexed)."""
    other = ({0, 1, 2} - set(keep)).pop()

    def embed_pair(M4):
        op = np.zeros((8, 8), dtype=complex)
        for r in range(8):
            rb = [(r >> (2 - k)) & 1 for k in range(3)]
            for c in range(8):
                cb = [(c >> (2 - k)) & 1 for k in range(3)]
                if rb[other] != cb[other]:
                    continue
                pr = (rb[keep[0]] << 1) | rb[keep[1]]
                pc = (cb[keep[0]] << 1) | cb[keep[1]]
                op[r, c] = M4[pr, pc]
        return op

    # Build basis of operators supported on `keep`
    E_cols = []
    for k in range(16):
        e = np.zeros(16, dtype=complex)
        e[k] = 1.0
        E_cols.append(embed_pair(e.reshape(4, 4)).ravel())
    Sub = np.column_stack(E_cols)  # 64 x 16
    # Intersection with comm3_P: vectors v = Sub @ c with (I - comm3_P) @ Sub @ c = 0
    M = (np.eye(64) - comm3_P) @ Sub
    _, s, vh = np.linalg.svd(M, full_matrices=True)
    rk = np.sum(s > 1e-9)
    null_c = vh[rk:, :]  # k x 16
    ops4 = [row.reshape(4, 4) for row in null_c]
    return ops4


def main():
    results = {}

    # 1. 2-site analysis
    print("=== 2-SITE ANALYSIS (E (x) E) ===")
    S2 = swap_matrix(2, 2)
    for name, fn in [("D4", d4_gens), ("Q8", q8_gens), ("H8", h8_gens)]:
        g2 = fn(2)
        c2 = commutant_basis(g2)
        P2 = algebra_proj(c2)
        swap_in = in_span(S2, P2)
        # Also check S2_dist = ||S2 - P2(S2)||_F
        s2_err = float(np.linalg.norm(S2.ravel() - P2 @ S2.ravel()))
        # Check whether channels are SWAP-invariant
        chans = h8_pair_channel_vecs(g2)
        sym_vals = [float(np.real(np.vdot(S2 @ c.ravel(), c.ravel()))) for c in chans]
        print(
            f"{name}: dim End = {len(c2)}, SWAP in End = {swap_in}, ||SWAP - proj|| = {s2_err:.6f}, <SWAP> on 4 channels = {[round(v, 4) for v in sorted(sym_vals)]}"
        )
        results[f"{name}_2site"] = {
            "dim_commutant": len(c2),
            "swap_in_commutant": bool(swap_in),
            "swap_proj_error": s2_err,
            "channel_swap_expectations": [round(v, 6) for v in sorted(sym_vals)],
        }

    # Verify explicit local unitary U1 (x) U2 conjugating End_{H8}(2) to End_{D4}(2)
    U1 = np.diag([1.0, np.exp(-1j * np.pi / 4)])
    U2 = np.diag([1.0, np.exp(1j * np.pi / 4)])
    U12 = np.kron(U1, U2)
    P2_D4 = algebra_proj(commutant_basis(d4_gens(2)))
    c2_H8 = commutant_basis(h8_gens(2))
    conj_err = max(
        np.linalg.norm(
            (U12 @ b @ U12.conj().T).ravel() - P2_D4 @ (U12 @ b @ U12.conj().T).ravel()
        )
        for b in c2_H8
    )
    print(
        f"Local unitary U1(x)U2 conjugates End_H8(2) onto End_D4(2): max error = {conj_err:.2e}"
    )
    results["local_unitary_2site_H8_to_D4_err"] = float(conj_err)

    # 2. 3-site analysis
    print("\n=== 3-SITE ANALYSIS (E (x) E (x) E) ===")
    # Note: on 3 sites, E^{x3} = 4*E (since E x E = 4 one-dim irreps, each x E = E).
    # So End_A(E^{x3}) = M_4(C) (dim 16) for ALL THREE (D4, Q8, H8)!
    for name, fn in [("D4", d4_gens), ("Q8", q8_gens), ("H8", h8_gens)]:
        g3 = fn(3)
        c3 = commutant_basis(g3)
        P3 = algebra_proj(c3)
        # Check pair subalgebras inside End_A(E^{x3})!
        dims_pairs = {}
        for pair in [(0, 1), (1, 2), (0, 2)]:
            ops = pair_subalgebra_projectors(P3, pair)
            dims_pairs[str(pair)] = len(ops)
        # Check all 6 permutations of the 3 sites!
        perms = {
            "(01)": perm3_matrix([1, 0, 2]),
            "(12)": perm3_matrix([0, 2, 1]),
            "(02)": perm3_matrix([2, 1, 0]),
            "(012)": perm3_matrix([1, 2, 0]),
        }
        perm_in = {k: in_span(U, P3) for k, U in perms.items()}
        print(
            f"{name}: dim End(3) = {len(c3)}, pair subalg dims = {dims_pairs}, perms in End(3) = {perm_in}"
        )
        results[f"{name}_3site"] = {
            "dim_commutant": len(c3),
            "pair_subalg_dims": dims_pairs,
            "perms_in_commutant": {k: bool(v) for k, v in perm_in.items()},
        }

    # 3. THE KILLER CHECK ON 3 SITES:
    # Look at the 3 pair subalgebras A_{01}, A_{12}, A_{02} inside End_A(E^{x3})!
    # Wait: for H8, does pair (0, 2) EVEN HAVE dim 4 inside End_{H8}(E^{x3})?!
    # AND for the pair-channel projectors {P_{01}^a}, {P_{12}^b}, {P_{02}^c}:
    # compute the EXACT overlap / trace matrix Tr(P_{01}^a P_{12}^b) and Tr(P_{01}^a P_{12}^b P_{02}^c)!
    # Note: Tr(P_{01}^a P_{12}^b) is 100% INVARIANT UNDER ARBITRARY LOCAL SCRAMBLING U1 (x) U2 (x) U3!
    print(
        "\n=== BASIS-BLIND 3-SITE PAIR-ALGEBRA INVARIANTS (INVARIANT UNDER U1 (x) U2 (x) U3!) ==="
    )
    for name, fn in [("D4", d4_gens), ("Q8", q8_gens), ("H8", h8_gens)]:
        g3 = fn(3)
        c3 = commutant_basis(g3)
        P3 = algebra_proj(c3)
        # Check for each pair: what are the 4 minimal projectors of the pair subalgebra,
        # and what is the multiset of pairwise Hilbert-Schmidt overlaps Tr(P_ij^a P_jk^b)
        # and triple traces Tr(P_01^a P_12^b P_02^c)?
        pair_projs = {}
        for pair in [(0, 1), (1, 2), (0, 2)]:
            ops4 = pair_subalgebra_projectors(P3, pair)
            if len(ops4) != 4:
                print(f"{name} pair {pair}: ONLY {len(ops4)} ops in End_A(E^3)!!")
                pair_projs[pair] = []
                continue
            rng = np.random.default_rng(7)
            coeffs = rng.normal(size=len(ops4)) + 1j * rng.normal(size=len(ops4))
            H = sum(c * m + np.conj(c) * m.conj().T for c, m in zip(coeffs, ops4))
            vals, vecs = np.linalg.eigh(H)
            assert np.all(np.diff(np.sort(vals)) > 1e-6), (
                f"Degenerate pair {pair}: {vals}"
            )
            # Embed each rank-1 projector back to 8x8
            other = ({0, 1, 2} - set(pair)).pop()
            projs8 = []
            for k in range(4):
                v = vecs[:, k]
                P4 = np.outer(v, v.conj())
                op = np.zeros((8, 8), dtype=complex)
                for r in range(8):
                    rb = [(r >> (2 - m)) & 1 for m in range(3)]
                    for c in range(8):
                        cb = [(c >> (2 - m)) & 1 for m in range(3)]
                        if rb[other] != cb[other]:
                            continue
                        pr = (rb[pair[0]] << 1) | rb[pair[1]]
                        pc = (cb[pair[0]] << 1) | cb[pair[1]]
                        op[r, c] = P4[pr, pc]
                projs8.append(op)
            pair_projs[pair] = projs8

        # Pairwise overlaps Tr(P_01^a P_12^b)
        if all(len(v) == 4 for v in pair_projs.values()):
            ov01_12 = sorted(
                [
                    round(float(np.real(np.trace(p @ q))), 6)
                    for p in pair_projs[(0, 1)]
                    for q in pair_projs[(1, 2)]
                ]
            )
            ov01_02 = sorted(
                [
                    round(float(np.real(np.trace(p @ q))), 6)
                    for p in pair_projs[(0, 1)]
                    for q in pair_projs[(0, 2)]
                ]
            )
            ov12_02 = sorted(
                [
                    round(float(np.real(np.trace(p @ q))), 6)
                    for p in pair_projs[(1, 2)]
                    for q in pair_projs[(0, 2)]
                ]
            )
            # Triple traces Re/Im of Tr(P_01^a P_12^b P_02^c)
            triples = [
                np.trace(p @ q @ r)
                for p in pair_projs[(0, 1)]
                for q in pair_projs[(1, 2)]
                for r in pair_projs[(0, 2)]
            ]
            tr_re = sorted([round(float(np.real(z)), 6) for z in triples])
            tr_im_abs = sorted([round(float(abs(np.imag(z))), 6) for z in triples])
            tr_abs = sorted([round(float(abs(z)), 6) for z in triples])
            print(f"{name}:")
            print(
                f"  ov(01,12) = {set(ov01_12)}, ov(01,02) = {set(ov01_02)}, ov(12,02) = {set(ov12_02)}"
            )
            print(f"  triple Re unique = {sorted(set(tr_re))}")
            print(f"  triple |Im| unique = {sorted(set(tr_im_abs))}")
            print(f"  triple |z| unique = {sorted(set(tr_abs))}")
            # Count distribution of (round(Re,4), round(|Im|,4))
            from collections import Counter

            dist = Counter(
                (round(float(np.real(z)), 4), round(float(abs(np.imag(z))), 4))
                for z in triples
            )
            print(f"  triple (Re, |Im|) dist = {dict(sorted(dist.items()))}")
            results[f"{name}_3site_invariants"] = {
                "ov01_12_unique": sorted(set(ov01_12)),
                "ov01_02_unique": sorted(set(ov01_02)),
                "ov12_02_unique": sorted(set(ov12_02)),
                "triple_dist": {str(k): v for k, v in sorted(dist.items())},
            }

    # 4. ALL-n LOCAL-UNITARY GAUGE CHECK: U(n) = \bigotimes_{k < n} diag(1, e^{i(2k-1)\pi/4})
    print(
        "\n=== ALL-n LOCAL-UNITARY GAUGE U(n) End_H8(n) U(n)^H == End_D4(n) == End_Q8(n) ==="
    )
    gauge_rows = {}
    for n in [2, 3, 4]:
        c_d4 = commutant_basis(d4_gens(n))
        c_q8 = commutant_basis(q8_gens(n))
        c_h8 = commutant_basis(h8_gens(n))
        P_d4 = algebra_proj(c_d4)
        P_q8 = algebra_proj(c_q8)
        U = kron_list(
            [np.diag([1.0, np.exp(1j * (2 * k - 1) * np.pi / 4)]) for k in range(n)]
        )
        err_h8_d4 = float(
            max(
                np.linalg.norm(
                    (U @ b @ U.conj().T).ravel() - P_d4 @ (U @ b @ U.conj().T).ravel()
                )
                for b in c_h8
            )
        )
        err_d4_q8 = float(
            max(np.linalg.norm(b.ravel() - P_q8 @ b.ravel()) for b in c_d4)
        )
        print(
            f"  n={n} (dim={len(c_h8)}): err(U End_H8 U^H == End_D4) = {err_h8_d4:.2e}, err(End_D4 == End_Q8) = {err_d4_q8:.2e}"
        )
        gauge_rows[str(n)] = {
            "dim": len(c_h8),
            "err_h8_to_d4": err_h8_d4,
            "err_d4_eq_q8": err_d4_q8,
        }
    results["all_n_local_gauge"] = gauge_rows
    with open("recon/hopf_horizon.json", "w") as f:
        json.dump(results, f, indent=2)
    print("\nSaved recon/hopf_horizon.json")


if __name__ == "__main__":
    main()
