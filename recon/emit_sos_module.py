"""Generate Synora/QuantumGainSOSData.lean with balanced-tree integer Cholesky SOS forms for
cliffU (c_6 <= 548/1000) and SO(3)_5 (c_6 <= 444/1000 < 4/9)."""

from fractions import Fraction
import math
import sys
import numpy as np


def dr_sos(F_dict, blks, contrib, max_iter=6000, eps_shift=1e-4, tol=1e-11):
    """Self-contained Douglas-Rachford SOS solver over block-diagonal Gram matrices.

    Finds symmetric matrices `Gs[bi]` (one per parity block `blks[bi]`) with
    minimum eigenvalue >= `eps_shift` satisfying for every monomial key `k`:
        sum_{(bi, r, c) in contrib[k]} Gs[bi][r, c] == F_dict[k].
    """
    n_blks = len(blks)
    sizes = [len(blk) for blk in blks]

    def proj_aff(Gs):
        out = [g.copy() for g in Gs]
        for k, entries in contrib.items():
            if not entries:
                continue
            cur = sum(out[bi][r, c] for bi, r, c in entries)
            delta = (F_dict[k] - cur) / len(entries)
            for bi, r, c in entries:
                out[bi][r, c] += delta
        return [0.5 * (g + g.T) for g in out]

    def proj_psd(Gs):
        out = []
        for g in Gs:
            s = 0.5 * (g + g.T)
            vals, vecs = np.linalg.eigh(s)
            vals = np.maximum(vals, eps_shift)
            out.append((vecs * vals) @ vecs.T)
        return out

    Z = proj_aff([np.zeros((sz, sz), dtype=float) for sz in sizes])
    for it in range(1, max_iter + 1):
        Y = proj_psd(Z)
        X = proj_aff([2.0 * y - z for y, z in zip(Y, Z)])
        Z = [z + (x - y) for z, x, y in zip(Z, X, Y)]
        if it % 200 == 0 or it == max_iter:
            res = max(
                abs(F_dict[k] - sum(X[bi][r, c] for bi, r, c in entries))
                for k, entries in contrib.items()
                if entries
            )
            me = min(float(np.min(np.linalg.eigvalsh(0.5 * (g + g.T)))) for g in X)
            if res < tol and me > 0.5 * eps_shift:
                return True, it, res, me, X
    res = max(
        abs(F_dict[k] - sum(X[bi][r, c] for bi, r, c in entries))
        for k, entries in contrib.items()
        if entries
    )
    me = min(float(np.min(np.linalg.eigvalsh(0.5 * (g + g.T)))) for g in X)
    return (res < 1e-8 and me > 0.0), max_iter, res, me, X


def to_btree_str(items, indent=0):
    """Format a non-empty list of Lean expressions as a balanced `BTree`."""
    pad = " " * indent
    if len(items) == 1:
        return f"{pad}(.leaf ({items[0]}))"
    mid = len(items) // 2
    left = to_btree_str(items[:mid], indent + 2)
    right = to_btree_str(items[mid:], indent + 2)
    return f"{pad}(.node\n{left}\n{right})"


def build_cliff_forms():
    M_frac = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(4, 5), Fraction(-3, 5)]]
    Fc = {(i, j): Fraction(0) for i in range(4) for j in range(4)}
    for a in range(2):
        for b in range(2):
            for c in range(2):
                for x in range(2):
                    for y in range(2):
                        for z in range(2):
                            Fc[(a + b + c, x + y + z)] -= (
                                M_frac[a][x]
                                * M_frac[b][x]
                                * M_frac[b][y]
                                * M_frac[c][y]
                                * M_frac[c][z]
                                * M_frac[a][z]
                            )
    for i in [0, 3]:
        for j in [0, 3]:
            Fc[(i, j)] += Fraction(5475, 10000)
    blks = [
        [(0, 0), (0, 2), (2, 0), (2, 2)],
        [(0, 1), (0, 3), (2, 1), (2, 3)],
        [(1, 0), (1, 2), (3, 0), (3, 2)],
        [(1, 1), (1, 3), (3, 1), (3, 3)],
    ]
    contrib = {(i, j): [] for i in range(4) for j in range(4)}
    for bi, blk in enumerate(blks):
        for r, (rx, ry) in enumerate(blk):
            for c, (cx, cy) in enumerate(blk):
                contrib[((rx + cx) // 2, (ry + cy) // 2)].append((bi, r, c))
    ok, _, _, me, Gs = dr_sos(
        {k: float(v) for k, v in Fc.items()},
        blks,
        contrib,
        max_iter=6000,
        eps_shift=5e-5,
    )
    assert ok and me > 2e-5
    LDEN = 100000
    forms = []
    for blk, g in zip(blks, Gs):
        L = np.linalg.cholesky(0.5 * (g + g.T))
        for col in range(len(blk)):
            terms = []
            for row in range(col, len(blk)):
                v = int(round(L[row, col] * LDEN))
                if v != 0:
                    rx, ry = blk[row]
                    terms.append((rx, ry, v))
            if terms:
                forms.append(terms)
    S = LDEN * LDEN
    got = {(i, j): 0 for i in range(4) for j in range(4)}
    for form in forms:
        for rx1, ry1, c1 in form:
            for rx2, ry2, c2 in form:
                got[((rx1 + rx2) // 2, (ry1 + ry2) // 2)] += c1 * c2
    tot_err = sum(
        abs(int(Fc[(i, j)] * S) - got[(i, j)]) for i in range(4) for j in range(4)
    )
    assert tot_err <= 5000000
    print(f"cliffU: {len(forms)} forms, tot_err={tot_err} <= 5000000")
    return forms


def build_so3_forms():
    s_true = [(2.0 / math.sqrt(7.0)) * math.sin(k * math.pi / 7.0) for k in [1, 3, 5]]
    QDEN = 10**6
    qn = [int(round(x * QDEN)) for x in s_true]
    q = [Fraction(v, QDEN) for v in qn]
    Sq = [[q[0], q[1], q[2]], [q[1], -q[2], q[0]], [q[2], q[0], -q[1]]]
    monos3 = [(i, j, 3 - i - j) for i in range(4) for j in range(4 - i)]
    m_to_idx = {m: idx for idx, m in enumerate(monos3)}
    F3 = {(mu, mv): Fraction(0) for mu in monos3 for mv in monos3}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                mu = [0, 0, 0]
                mu[a] += 1
                mu[b] += 1
                mu[c] += 1
                for x in range(3):
                    for y in range(3):
                        for z in range(3):
                            mv = [0, 0, 0]
                            mv[x] += 1
                            mv[y] += 1
                            mv[z] += 1
                            F3[(tuple(mu), tuple(mv))] -= (
                                Sq[a][x]
                                * Sq[b][x]
                                * Sq[b][y]
                                * Sq[c][y]
                                * Sq[c][z]
                                * Sq[a][z]
                            )
    for p in [(3, 0, 0), (0, 3, 0), (0, 0, 3)]:
        for r in [(3, 0, 0), (0, 3, 0), (0, 0, 3)]:
            F3[(p, r)] += Fraction(440, 1000)

    par_blocks = {}
    for mu in monos3:
        for mv in monos3:
            par = (mu[0] % 2, mu[1] % 2, mv[0] % 2, mv[1] % 2)
            par_blocks.setdefault(par, []).append((mu, mv))
    bl3 = list(par_blocks.values())
    c3 = {(mu, mv): [] for mu in monos3 for mv in monos3}
    for bi, blk in enumerate(bl3):
        for r, (ru, rv) in enumerate(blk):
            for c, (cu, cv) in enumerate(blk):
                mu = ((ru[0] + cu[0]) // 2, (ru[1] + cu[1]) // 2, (ru[2] + cu[2]) // 2)
                mv = ((rv[0] + cv[0]) // 2, (rv[1] + cv[1]) // 2, (rv[2] + cv[2]) // 2)
                c3[(mu, mv)].append((bi, r, c))
    ok3, _, _, me3, Gs3 = dr_sos(
        {k: float(v) for k, v in F3.items()}, bl3, c3, max_iter=6000, eps_shift=2e-4
    )
    assert ok3 and me3 > 1e-4

    LDEN = 50000
    forms = []
    for blk, g in zip(bl3, Gs3):
        L = np.linalg.cholesky(0.5 * (g + g.T))
        for col in range(len(blk)):
            terms = []
            for row in range(col, len(blk)):
                v = int(round(L[row, col] * LDEN))
                if v != 0:
                    ru, rv = blk[row]
                    terms.append((m_to_idx[ru], m_to_idx[rv], v))
            if terms:
                forms.append(terms)
    S_Q = QDEN**6
    L_SCALE = S_Q // (LDEN * LDEN)
    got = [[0 for _ in range(10)] for _ in range(10)]
    for form in forms:
        for ix1, iy1, c1 in form:
            u1, v1 = monos3[ix1], monos3[iy1]
            for ix2, iy2, c2 in form:
                u2, v2 = monos3[ix2], monos3[iy2]
                mu = tuple((u1[t] + u2[t]) // 2 for t in range(3))
                mv = tuple((v1[t] + v2[t]) // 2 for t in range(3))
                got[m_to_idx[mu]][m_to_idx[mv]] += c1 * c2
    row_errs = []
    for i, mu in enumerate(monos3):
        re = sum(
            abs(int(F3[(mu, mv)] * S_Q) - got[i][j] * L_SCALE)
            for j, mv in enumerate(monos3)
        )
        row_errs.append(re)
    tot_err = sum(row_errs)
    assert tot_err <= 2 * (S_Q // 1000)
    print(f"SO(3)_5: {len(forms)} forms, tot_err/S_Q = {tot_err / S_Q:.6e} <= 2e-3")
    return monos3, forms, qn, row_errs


def fmt_form(form):
    return "[" + ", ".join(f"({i}, {j}, {c})" for i, j, c in form) + "]"


def write_lean(out_path="Synora/QuantumGainSOSData.lean"):
    cliff_forms = build_cliff_forms()
    monos3, so3_forms, qn, row_errs = build_so3_forms()
    row_thms = "\n".join(
        f"theorem so3RowErr_eq_{i} : so3RowErr {i} = {row_errs[i]} := by decide"
        for i in range(10)
    )
    row_rw = ", ".join(f"so3RowErr_eq_{i}" for i in range(10))
    cliff_tree = to_btree_str([fmt_form(f) for f in cliff_forms], indent=2)
    so3_tree = to_btree_str([fmt_form(f) for f in so3_forms], indent=2)
    fin4_tree = to_btree_str([str(i) for i in range(4)], indent=2)
    fin10_tree = to_btree_str([str(i) for i in range(10)], indent=2)

    code = f"""module

/-!
# Balanced-Tree Integer Cholesky SOS Tables for Level-6 Memoryless ALT Bounds

Pure computable integer data (zero imports) used by `Synora/QuantumGainSOS.lean` to certify:
1. `ladderConst cliffU 3 ≤ 548 / 1000` (16 integer Cholesky forms at scale `10^5`),
2. `ladderConst so3_5_S 3 ≤ 444 / 1000 < 4 / 9` (100 integer Cholesky forms at scale `5 * 10^4`
   with rational entries `q = {qn} / 10^6`).

Balanced binary trees (`BTree`) keep kernel reduction depth `O(log N) ≤ 25` so all four
verification theorems compile instantaneously under pure kernel `decide`.
-/

@[expose] public section

namespace Synora

/-- Balanced binary tree for `O(log N)`-depth kernel reductions. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

/-- Sum an integer-valued function over a balanced binary tree. -/
def BTree.sumInt {{α : Type}} (f : α → Int) : BTree α → Int
  | .leaf a => f a
  | .node l r => l.sumInt f + r.sumInt f

/-- Conjunction of a boolean predicate over a balanced binary tree. -/
def BTree.allB {{α : Type}} (p : α → Bool) : BTree α → Bool
  | .leaf a => p a
  | .node l r => l.allB p && r.allB p

/-- Sum an integer-valued function over a short list (right-associative, depth `≤ 9`). -/
def listSumInt {{α : Type}} (f : α → Int) : List α → Int
  | [] => 0
  | a :: t => f a + listSumInt f t

def fin4Tree : BTree Nat :=
{fin4_tree}

def fin10Tree : BTree Nat :=
{fin10_tree}

/-! ### `cliffU` Level-6 SOS Data (`c_Q = 5475 / 10000`, `LDEN = 100000`) -/

def cliffSOSFormsTree : BTree (List (Nat × Nat × Int)) :=
{cliff_tree}

def cliffU5 (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 3
  | 0, 1 => 4
  | 1, 0 => 4
  | _, _ => -3

/-- Triples `(a, b, c)` in `Fin 2` with `a + b + c = ix`. -/
def cliffTriples (ix : Nat) : List (Nat × Nat × Nat) :=
  match ix with
  | 0 => [(0, 0, 0)]
  | 1 => [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | 2 => [(0, 1, 1), (1, 0, 1), (1, 1, 0)]
  | _ => [(1, 1, 1)]

def cliffTargetCoeff (ix iy : Nat) : Int :=
  let base : Int := if (ix == 0 || ix == 3) && (iy == 0 || iy == 3) then 5475000000 else 0
  let sum6 : Int :=
    listSumInt (fun (a, b, c) =>
      listSumInt (fun (x, y, z) =>
        cliffU5 a x * cliffU5 b x * cliffU5 b y * cliffU5 c y * cliffU5 c z * cliffU5 a z)
        (cliffTriples iy)) (cliffTriples ix)
  base - 640000 * sum6

def cliffFormCoeff (ix iy : Nat) (form : List (Nat × Nat × Int)) : Int :=
  listSumInt (fun (ix1, iy1, c1) =>
    listSumInt (fun (ix2, iy2, c2) =>
      if (ix1 + ix2) / 2 == ix && (iy1 + iy2) / 2 == iy then c1 * c2 else 0) form) form

def cliffSOSCoeff (ix iy : Nat) : Int :=
  cliffSOSFormsTree.sumInt (cliffFormCoeff ix iy)

def cliffFormParityOk (form : List (Nat × Nat × Int)) : Bool :=
  form.all fun (ix1, iy1, _) =>
    form.all fun (ix2, iy2, _) =>
      (ix1 + ix2) % 2 == 0 && (iy1 + iy2) % 2 == 0 &&
      (ix1 + ix2) / 2 < 4 && (iy1 + iy2) / 2 < 4

def cliffSOSParityOk : Bool :=
  cliffSOSFormsTree.allB cliffFormParityOk

def cliffSOSErrTotal : Int :=
  fin4Tree.sumInt fun ix =>
    fin4Tree.sumInt fun iy =>
      Int.ofNat (cliffTargetCoeff ix iy - cliffSOSCoeff ix iy).natAbs

theorem cliffSOSParityOk_true : cliffSOSParityOk = true := by decide
theorem cliffSOSErrTotal_le : cliffSOSErrTotal ≤ 5000000 := by decide

/-! ### `SO(3)₅` Level-6 SOS Data (`c_Q = 440 / 1000`, `LDEN = 50000`, `QDEN = 10^6`) -/

def mono3Exp (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => (0, 0, 3)
  | 1 => (0, 1, 2)
  | 2 => (0, 2, 1)
  | 3 => (0, 3, 0)
  | 4 => (1, 0, 2)
  | 5 => (1, 1, 1)
  | 6 => (1, 2, 0)
  | 7 => (2, 0, 1)
  | 8 => (2, 1, 0)
  | _ => (3, 0, 0)

def expToMono3 (e0 e1 : Nat) : Nat :=
  match e0, e1 with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 1, 0 => 4
  | 1, 1 => 5
  | 1, 2 => 6
  | 2, 0 => 7
  | 2, 1 => 8
  | _, _ => 9

def mono3Mid (i j : Nat) : Nat :=
  let (a0, a1, _) := mono3Exp i
  let (b0, b1, _) := mono3Exp j
  expToMono3 ((a0 + b0) / 2) ((a1 + b1) / 2)

/-- Triples `(a, b, c)` in `Fin 3` corresponding to monomial index `i : Fin 10`. -/
def so3Triples (i : Nat) : List (Nat × Nat × Nat) :=
  match i with
  | 0 => [(2, 2, 2)]
  | 1 => [(1, 2, 2), (2, 1, 2), (2, 2, 1)]
  | 2 => [(1, 1, 2), (1, 2, 1), (2, 1, 1)]
  | 3 => [(1, 1, 1)]
  | 4 => [(0, 2, 2), (2, 0, 2), (2, 2, 0)]
  | 5 => [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
  | 6 => [(0, 1, 1), (1, 0, 1), (1, 1, 0)]
  | 7 => [(0, 0, 2), (0, 2, 0), (2, 0, 0)]
  | 8 => [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | _ => [(0, 0, 0)]

def so3Q6 (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => {qn[0]}  | 0, 1 => {qn[1]}  | 0, 2 => {qn[2]}
  | 1, 0 => {qn[1]}  | 1, 1 => -{qn[2]} | 1, 2 => {qn[0]}
  | _, 0 => {qn[2]}  | _, 1 => {qn[0]}  | _, _ => -{qn[1]}

def so3SOSFormsTree : BTree (List (Nat × Nat × Int)) :=
{so3_tree}

def so3TargetCoeff (ix iy : Nat) : Int :=
  let base : Int :=
    if (ix == 0 || ix == 3 || ix == 9) && (iy == 0 || iy == 3 || iy == 9)
    then 440000000000000000000000000000000000 else 0
  let sum6 : Int :=
    listSumInt (fun (a, b, c) =>
      listSumInt (fun (x, y, z) =>
        so3Q6 a x * so3Q6 b x * so3Q6 b y * so3Q6 c y * so3Q6 c z * so3Q6 a z)
        (so3Triples iy)) (so3Triples ix)
  base - sum6

def so3FormCoeff (ix iy : Nat) (form : List (Nat × Nat × Int)) : Int :=
  listSumInt (fun (ix1, iy1, c1) =>
    listSumInt (fun (ix2, iy2, c2) =>
      if mono3Mid ix1 ix2 == ix && mono3Mid iy1 iy2 == iy then c1 * c2 else 0) form) form

def so3SOSCoeff (ix iy : Nat) : Int :=
  so3SOSFormsTree.sumInt (so3FormCoeff ix iy)

def so3FormParityOk (form : List (Nat × Nat × Int)) : Bool :=
  form.all fun (ix1, iy1, _) =>
    form.all fun (ix2, iy2, _) =>
      let (a0, a1, a2) := mono3Exp ix1
      let (b0, b1, b2) := mono3Exp ix2
      let (c0, c1, c2) := mono3Exp iy1
      let (d0, d1, d2) := mono3Exp iy2
      ix1 < 10 && ix2 < 10 && iy1 < 10 && iy2 < 10 &&
      (a0 + b0) % 2 == 0 && (a1 + b1) % 2 == 0 && (a2 + b2) % 2 == 0 &&
      (c0 + d0) % 2 == 0 && (c1 + d1) % 2 == 0 && (c2 + d2) % 2 == 0

def so3SOSParityOk : Bool :=
  so3SOSFormsTree.allB so3FormParityOk

def so3RowErr (ix : Nat) : Int :=
  fin10Tree.sumInt fun iy =>
    Int.ofNat (so3TargetCoeff ix iy - 400000000000000000000000000 * so3SOSCoeff ix iy).natAbs

def so3SOSErrTotal : Int :=
  fin10Tree.sumInt so3RowErr

theorem so3SOSParityOk_true : so3SOSParityOk = true := by decide
{row_thms}

theorem so3SOSErrTotal_le : so3SOSErrTotal ≤ 2000000000000000000000000000000000 := by
  simp only [so3SOSErrTotal, fin10Tree, BTree.sumInt, {row_rw}]
  decide

end Synora
"""
    with open(out_path, "w") as f:
        f.write(code)
    print(f"Wrote {out_path} ({len(code.splitlines())} lines)")


if __name__ == "__main__":
    out = (
        sys.argv[2]
        if len(sys.argv) >= 3 and sys.argv[1] == "--out"
        else "Synora/QuantumGainSOSData.lean"
    )
    write_lean(out)
