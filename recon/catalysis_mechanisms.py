"""Exploratory recon for quantum-reference gain mechanisms: KD dependence, ALT ladder, double trine, SO(9)_2."""

import math
import numpy as np


def von_neumann(rho):
    eigs = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    eigs = eigs[eigs > 1e-15]
    return float(-np.sum(eigs * np.log(eigs)))


def no_ref_budget(U, sigma):
    px = np.real(np.diag(sigma))
    py = np.real(np.diag(U @ sigma @ U.conj().T))
    hx = float(-np.sum(px[px > 1e-15] * np.log(px[px > 1e-15])))
    hy = float(-np.sum(py[py > 1e-15] * np.log(py[py > 1e-15])))
    return hx + hy - von_neumann(sigma)


def ref_budget(U, rho, dB):
    dA = U.shape[0]
    U_AB = np.kron(U, np.eye(dB))
    rhoY = U_AB @ rho @ U_AB.conj().T
    sXB = sum(
        von_neumann(rho[a * dB : (a + 1) * dB, a * dB : (a + 1) * dB])
        for a in range(dA)
    )
    sYB = sum(
        von_neumann(rhoY[a * dB : (a + 1) * dB, a * dB : (a + 1) * dB])
        for a in range(dA)
    )
    rhoB = sum(rho[a * dB : (a + 1) * dB, a * dB : (a + 1) * dB] for a in range(dA))
    return sXB + sYB - von_neumann(rhoB) - von_neumann(rho)


def psd_pow(A, p):
    vals, vecs = np.linalg.eigh(0.5 * (A + A.conj().T))
    out = np.where(vals > 1e-13, np.maximum(vals, 0.0) ** p, 0.0)
    return (vecs * out) @ vecs.conj().T


def R_N(U, sigma_blocks, tau_blocks, N, with_ref=True):
    dA = U.shape[0]
    dB = sigma_blocks[0].shape[0]
    sB = sum(sigma_blocks)
    # Build block-diagonal Γ and T in X-basis
    # Note: our convention has Y = U X, so Y-basis projector is U† |y><y| U
    # Let's match diag(U * rho * U†) = q:
    # tau = sum_y (U† |y><y| U) ⊗ tau_y
    sig_pow = np.zeros((dA * dB, dA * dB), dtype=complex)
    tau_pow = np.zeros((dA * dB, dA * dB), dtype=complex)
    for x in range(dA):
        sig_pow[x * dB : (x + 1) * dB, x * dB : (x + 1) * dB] = psd_pow(
            sigma_blocks[x], 1.0 / N
        )
    for y in range(dA):
        tau_pow[y * dB : (y + 1) * dB, y * dB : (y + 1) * dB] = psd_pow(
            tau_blocks[y], 1.0 / N
        )
    U_AB = np.kron(U.conj().T, np.eye(dB))
    if with_ref:
        mid = np.kron(np.eye(dA), psd_pow(sB, -1.0 / N))
        M = sig_pow @ mid @ U_AB @ tau_pow
    else:
        M = sig_pow @ U_AB @ tau_pow
    sv = np.linalg.svd(M, compute_uv=False)
    return float(np.sum(sv**N))


def ladder_val(U, p, q, N):
    M = np.diag(p ** (1.0 / N)) @ U.conj().T @ np.diag(q ** (1.0 / N))
    sv = np.linalg.svd(M, compute_uv=False)
    return float(np.sum(sv**N))


def modular_so3_5():
    idx = [1, 3, 5]
    S = np.array([[math.sin(math.pi * i * j / 7.0) for j in idx] for i in idx])
    S /= np.linalg.norm(S[0])
    return S


def modular_so9_2():
    n = 9
    r = (n - 1) // 2  # 4
    q = math.sqrt(n)  # 3.0
    S = np.zeros((r + 4, r + 4))
    S[0:2, 0:2] = 1
    S[0:2, 2 : r + 2] = 2
    S[2 : r + 2, 0:2] = 2
    for i in range(1, r + 1):
        for j in range(1, r + 1):
            S[1 + i, 1 + j] = 4 * math.cos(2 * math.pi * i * j / n)
    S[0, r + 2 :] = q
    S[r + 2 :, 0] = q
    S[1, r + 2 :] = -q
    S[r + 2 :, 1] = -q
    S[r + 2 :, r + 2 :] = [[q, -q], [-q, q]]
    return S / (2 * q)


def check_cliff():
    U = np.array([[3.0, 4.0], [4.0, -3.0]]) / 5.0
    L = np.array([[41, -2], [-33, 2], [-18, -8], [4, 3]], dtype=float)
    rho = (L @ L.T) / 3191.0
    dB = 2
    rhoY = np.kron(U, np.eye(2)) @ rho @ np.kron(U, np.eye(2)).T
    sig = [rho[2 * x : 2 * x + 2, 2 * x : 2 * x + 2] for x in range(2)]
    tau = [rhoY[2 * y : 2 * y + 2, 2 * y : 2 * y + 2] for y in range(2)]
    sB = sum(sig)
    tB = sum(tau)
    tr_sBtB = float(np.real(np.trace(sB @ tB)))
    print("=== cliffU ===")
    print(f"refBudget(cliffRefWitness) = {ref_budget(U, rho, 2):.8f} nats")
    print(f"S(rho_B) = {von_neumann(sB):.8f}, H2(rho_B) = {-math.log(tr_sBtB):.8f}")
    # Check c_4, c_6 for cliffU on fine grid
    for N in [2, 4, 6]:
        best_c = 0.0
        for p0 in np.linspace(0.001, 0.999, 200):
            for q0 in np.linspace(0.001, 0.999, 200):
                val = ladder_val(U, np.array([p0, 1 - p0]), np.array([q0, 1 - q0]), N)
                if val > best_c:
                    best_c = val
        gN = R_N(U, sig, tau, N, with_ref=True)
        fN = R_N(U, sig, tau, N, with_ref=False)
        print(
            f"N={N}: c_N≈{best_c:.8f} (L_N≈{-math.log(best_c):.6f}), "
            f"g_N/c_N={gN / best_c:.6f}, f_N/(c_N*Tr[sB tB])={fN / (best_c * tr_sBtB):.6f}"
        )


def check_so3_5():
    S = modular_so3_5()
    angles = [2 * math.pi * k / 3.0 for k in range(3)]
    t = [np.array([math.cos(a), math.sin(a)], dtype=complex) for a in angles]
    phases = [-1j, 1j, 1j]
    e = [ph * v for ph, v in zip(phases, t)]
    V = [math.sqrt(2.0 / 3.0) * np.outer(e[x], t[x]) for x in range(3)]
    rho = np.zeros((6, 6), dtype=complex)
    for a in range(3):
        for b in range(3):
            rho[2 * a : 2 * a + 2, 2 * b : 2 * b + 2] = (V[a].T @ V[b].conj()) / 2.0
    print("\n=== SO(3)_5 double trine ===")
    print(
        f"isometry err = {np.linalg.norm(sum(v.conj().T @ v for v in V) - np.eye(2)):.2e}"
    )
    print(
        f"refBudget = {ref_budget(S, rho, 2):.8f} nats (2 ln 3 - 2 ln 2 = {2 * math.log(3) - 2 * math.log(2):.8f})"
    )
    rhoY = np.kron(S, np.eye(2)) @ rho @ np.kron(S, np.eye(2)).conj().T
    sig = [rho[2 * x : 2 * x + 2, 2 * x : 2 * x + 2] for x in range(3)]
    tau = [rhoY[2 * y : 2 * y + 2, 2 * y : 2 * y + 2] for y in range(3)]
    sB = sum(sig)
    tB = sum(tau)
    tr_sBtB = float(np.real(np.trace(sB @ tB)))
    print(
        f"rho_B - I/2 err = {np.linalg.norm(sB - np.eye(2) / 2):.2e}, Tr[sB tB] = {tr_sBtB:.6f}"
    )
    # Check c_4, c_6 for SO(3)_5
    for N in [4, 6]:
        gN = R_N(S, sig, tau, N, with_ref=True)
        fN = R_N(S, sig, tau, N, with_ref=False)
        print(f"N={N}: g_N={gN:.8f}, f_N/Tr[sB tB]={fN / tr_sBtB:.8f}")
    # Also check unassisted price of SO(3)_5 vs 2 ln 3 - 2 ln 2
    # Report: P = 1.215522 bits = 0.842536 nats, double trine = 1.169925 bits = 0.810930 nats
    print(
        f"SO(3)_5 P ≈ {1.215522 * math.log(2):.6f} nats, MU = {-math.log(np.max(np.abs(S) ** 2)):.6f} nats"
    )


def check_so9_2():
    S = modular_so9_2()
    print("\n=== SO(9)_2 (rank 8) ===")
    print(f"unitary err = {np.linalg.norm(S @ S.T - np.eye(8)):.2e}")
    # Flat sector state |6><6| (0-indexed: 0=1, 1=Z, 2..5=Y1..Y4, 6=X, 7=X')
    e6 = np.zeros((8, 8))
    e6[6, 6] = 1.0
    print(
        f"noRefBudget(|X><X|) = {no_ref_budget(S, e6):.8f} nats (2 ln 2 = {2 * math.log(2):.8f})"
    )
    print(f"row 6 of S = {np.round(S[6], 6)}")
    print(
        f"max |S_ij| = {np.max(np.abs(S)):.8f} (MU = {-math.log(np.max(np.abs(S)) ** 2):.8f} nats)"
    )
    # Find a simple rational (p, q) giving ladder_val(S, p, q, 6) > 1/4!
    # Look at the 4×4 Y-block (indices 2..5) or uniform on {0,1,2,3,4,5}
    for name, p in [
        ("Y-block uniform", np.array([0, 0, 1, 1, 1, 1, 0, 0], dtype=float) / 4),
        ("Y1 only", np.array([0, 0, 1, 0, 0, 0, 0, 0], dtype=float)),
        ("Y1+Y4", np.array([0, 0, 1, 0, 0, 1, 0, 0], dtype=float) / 2),
        ("1+Z+Y1..Y4", np.array([1, 1, 2, 2, 2, 2, 0, 0], dtype=float) / 10),
        ("Y2 only", np.array([0, 0, 0, 1, 0, 0, 0, 0], dtype=float)),
        ("Y1+Y2+Y4", np.array([0, 0, 1, 1, 0, 1, 0, 0], dtype=float) / 3),
        ("non-spinor uniform", np.array([1, 1, 1, 1, 1, 1, 0, 0], dtype=float) / 6),
        ("all uniform", np.ones(8) / 8),
        ("Y3 (dim2 cos 2pi/3) only", np.array([0, 0, 0, 0, 1, 0, 0, 0], dtype=float)),
    ]:
        v4 = ladder_val(S, p, p, 4)
        v6 = ladder_val(S, p, p, 6)
        print(
            f"  {name:25s}: L4_val={v4:.6f} ({'>1/4' if v4 > 0.25 else '<=1/4'}), L6_val={v6:.6f} ({'>1/4' if v6 > 0.25 else '<=1/4'})"
        )
    # Quick random search for a clean (p, q) with ladder_val(S, p, q, 6) > 0.25
    rng = np.random.default_rng(0)
    best6 = 0.0
    best_pq = None
    for _ in range(5000):
        a = rng.exponential(size=8)
        b = rng.exponential(size=8)
        a /= a.sum()
        b /= b.sum()
        v = ladder_val(S, a, b, 6)
        if v > best6:
            best6 = v
            best_pq = (a, b)
    print(f"  random search best L6_val = {best6:.8f} (bits: {-math.log2(best6):.6f})")
    print(f"    p ≈ {np.round(best_pq[0], 3)}")
    print(f"    q ≈ {np.round(best_pq[1], 3)}")


if __name__ == "__main__":
    check_cliff()
    check_so3_5()
    check_so9_2()
