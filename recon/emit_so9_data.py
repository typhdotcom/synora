"""Emit Synora/SO9Cert/{Core,Part0..Part7}.lean and Synora/QuantumGainSO9Data.lean
from scratch/so9_cert.json and verify exact alignment."""

import json
import os
from gen_so9_cert import (
    SC,
    SC2,
    U_SCALE,
    B_SCALE,
    B_MULT,
    TARGET_NUM,
    TARGET_DEN,
    S5_shifted,
    M1_hi,
    W_int,
    cdiv,
    tighten_u_int,
    check_vertex_exact,
)

NUM_SHARDS = 8


def cut_verts_lean_order(lo_a, hi_a, active_bools, c_small, k, R_act_u):
    """Exact deterministic vertex enumeration matching Lean's `cutVerts` bit-for-bit."""
    active = [i for i in range(5) if active_bools[i]]
    Bk = B_SCALE**k
    N = [W_int[i] * k * (c_small[i] ** (k - 1)) * B_SCALE * U_SCALE for i in range(5)]
    RHS = (
        R_act_u * Bk
        + (k - 1) * U_SCALE * sum(W_int[i] * (c_small[i] ** k) for i in active)
    ) * SC

    if sum(N[i] * hi_a[i] for i in active) <= RHS:
        return [list(hi_a)]
    if sum(N[i] * lo_a[i] for i in active) > RHS:
        return []
    R_rem = RHS - sum(N[i] * lo_a[i] for i in active)

    verts = []

    def add_uniq(v, acc):
        if v in acc:
            return acc
        return [v] + acc

    for j in active:
        if N[j] == 0:
            continue
        branch = [
            i
            for i in active
            if i != j and lo_a[i] < hi_a[i] and N[i] * (hi_a[i] - lo_a[i]) <= R_rem
        ]

        def enum_bits(br, cur_v, acc):
            if not br:
                used = sum(N[i] * cur_v[i] for i in active if i != j)
                if used <= RHS:
                    rem_j = RHS - used
                    if N[j] * lo_a[j] <= rem_j and rem_j <= N[j] * hi_a[j]:
                        xj = min(hi_a[j], cdiv(rem_j, N[j]))
                        v_out = list(cur_v)
                        v_out[j] = xj
                        return add_uniq(v_out, acc)
                return acc
            bi = br[0]
            rest = br[1:]
            acc1 = enum_bits(rest, cur_v, acc)
            v2 = list(cur_v)
            v2[bi] = hi_a[bi]
            return enum_bits(rest, v2, acc1)

        v0 = list(hi_a)
        for i in active:
            v0[i] = lo_a[i]
        verts = enum_bits(branch, v0, verts)
    return verts


def fmt_v5(v):
    return f"⟨{v[0]},{v[1]},{v[2]},{v[3]},{v[4]}⟩"


def fmt_b5(bs):
    t = lambda b: "true" if b else "false"
    return f"⟨{t(bs[0])},{t(bs[1])},{t(bs[2])},{t(bs[3])},{t(bs[4])}⟩"


def count_leaves(node):
    if node["type"] == "leaf":
        return 1
    if node["type"] == "empty":
        return 0
    return count_leaves(node["left"]) + count_leaves(node["right"])


def split_into_chunks(node, lo, hi, max_leaves=18):
    chunks = []

    def rec(n, cur_lo, cur_hi):
        t = tighten_u_int(cur_lo, cur_hi)
        if t is None:
            return {"type": "empty"}
        tlo, thi = t
        if n["type"] == "empty":
            return {"type": "empty"}
        if count_leaves(n) <= max_leaves:
            cid = len(chunks)
            chunks.append((cid, tlo, thi, n))
            return {"type": "chunk", "id": cid, "lo": tlo, "hi": thi}
        j = n["axis"]
        mid = n["mid"]
        l_hi = list(thi)
        l_hi[j] = min(l_hi[j], mid)
        r_lo = list(tlo)
        r_lo[j] = max(r_lo[j], mid)
        return {
            "type": "split",
            "axis": j,
            "mid": mid,
            "lo": tlo,
            "hi": thi,
            "left": rec(n["left"], tlo, l_hi),
            "right": rec(n["right"], r_lo, thi),
        }

    top = rec(node, lo, hi)
    return top, chunks


def format_subtree(node, cur_lo, cur_hi):
    t = tighten_u_int(cur_lo, cur_hi)
    if t is None or node["type"] == "empty":
        return ".empty"
    tlo, thi = t
    if node["type"] == "leaf":
        c = node["cert"]
        assert c["lo_u"] == tlo and c["hi_u"] == thi
        if c["kind"] == "k1":
            return "(.leaf .k1)"
        if c["kind"] == "hi":
            return f"(.leaf (.hi {c['k']} {fmt_v5(c['hi_a'])} {fmt_v5(c['b'])}))"
        if c["kind"] == "empty_cut":
            ab = [i in c["active"] for i in range(5)]
            return f"(.leaf (.cut {c['k']} {fmt_v5(c['lo_a'])} {fmt_v5(c['hi_a'])} {fmt_b5(ab)} {fmt_v5(c['c_small'])} []))"
        if c["kind"] == "cut":
            ab = [i in c["active"] for i in range(5)]
            R_act_u = U_SCALE - sum(tlo[i] for i in range(5) if not ab[i])
            verts_lean = cut_verts_lean_order(
                c["lo_a"], c["hi_a"], ab, c["c_small"], c["k"], R_act_u
            )
            vmap = {tuple(v): b for v, b in zip(c["verts"], c["bs"])}
            bs_aligned = []
            M_u = max(thi)
            for v in verts_lean:
                b = vmap[tuple(v)]
                assert check_vertex_exact(v, b, c["k"], M_u)
                bs_aligned.append(b)
            bs_str = "[" + ",".join(fmt_v5(b) for b in bs_aligned) + "]"
            return f"(.leaf (.cut {c['k']} {fmt_v5(c['lo_a'])} {fmt_v5(c['hi_a'])} {fmt_b5(ab)} {fmt_v5(c['c_small'])} {bs_str}))"
        raise ValueError(c["kind"])
    j = node["axis"]
    mid = node["mid"]
    l_hi = list(thi)
    l_hi[j] = min(l_hi[j], mid)
    r_lo = list(tlo)
    r_lo[j] = max(r_lo[j], mid)
    ls = format_subtree(node["left"], tlo, l_hi)
    rs = format_subtree(node["right"], r_lo, thi)
    return f"(.split {j} {mid}\n{ls}\n{rs})"


def format_full_tree(node):
    if node["type"] == "empty":
        return ".empty"
    if node["type"] == "chunk":
        return f"chunkTree_{node['id']}"
    return f"(.split {node['axis']} {node['mid']} {format_full_tree(node['left'])} {format_full_tree(node['right'])})"


def emit_core():
    s5_vals = [S5_shifted[i][j] for i in range(5) for j in range(i, 5)]
    lines = []
    lines.append("module")
    lines.append("")
    lines.append("/-!")
    lines.append(
        "# Core Computable Checker for the `SO(9)₂` `V₅` Level-32 (`k = 16`) Certificate"
    )
    lines.append("")
    lines.append(
        "Pure `Nat` shifted-matrix evaluator and BSP tree checker shared across parallel certificate shards."
    )
    lines.append("-/")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("namespace Synora.SO9Cert")
    lines.append("")
    lines.append(f"def SC : Nat := {SC}")
    lines.append(f"def SC2 : Nat := {SC2}")
    lines.append(f"def UScale : Nat := {U_SCALE}")
    lines.append(f"def BScale : Nat := {B_SCALE}")
    lines.append(f"def BMult : Nat := {B_MULT}")
    lines.append(f"def TargetNum : Nat := {TARGET_NUM}")
    lines.append(f"def TargetDen : Nat := {TARGET_DEN}")
    lines.append("")
    lines.append("structure V5 where")
    lines.append("  a0 : Nat")
    lines.append("  a1 : Nat")
    lines.append("  a2 : Nat")
    lines.append("  a3 : Nat")
    lines.append("  a4 : Nat")
    lines.append("  deriving DecidableEq")
    lines.append("")
    lines.append("structure B5 where")
    lines.append("  b0 : Bool")
    lines.append("  b1 : Bool")
    lines.append("  b2 : Bool")
    lines.append("  b3 : Bool")
    lines.append("  b4 : Bool")
    lines.append("")
    lines.append("structure Sym5 where")
    for i, j in [(i, j) for i in range(5) for j in range(i, 5)]:
        lines.append(f"  m{i}{j} : Nat")
    lines.append("")
    lines.append("def leB (a b : Nat) : Bool := decide (a ≤ b)")
    lines.append("def ltB (a b : Nat) : Bool := decide (a < b)")
    lines.append("def eqB (a b : Nat) : Bool := decide (a = b)")
    lines.append("def nmax (a b : Nat) : Nat := if a ≤ b then b else a")
    lines.append("def nmin (a b : Nat) : Nat := if a ≤ b then a else b")
    lines.append("def cdiv (a b : Nat) : Nat := (a + b - 1) / b")
    lines.append("def wOf : Nat → Nat | 0 => 2 | _ => 1")
    lines.append("")
    lines.append("def V5.get (v : V5) : Nat → Nat")
    lines.append("  | 0 => v.a0 | 1 => v.a1 | 2 => v.a2 | 3 => v.a3 | _ => v.a4")
    lines.append("")
    lines.append("def V5.set (v : V5) (i x : Nat) : V5 :=")
    lines.append("  match i with")
    lines.append("  | 0 => ⟨x, v.a1, v.a2, v.a3, v.a4⟩")
    lines.append("  | 1 => ⟨v.a0, x, v.a2, v.a3, v.a4⟩")
    lines.append("  | 2 => ⟨v.a0, v.a1, x, v.a3, v.a4⟩")
    lines.append("  | 3 => ⟨v.a0, v.a1, v.a2, x, v.a4⟩")
    lines.append("  | _ => ⟨v.a0, v.a1, v.a2, v.a3, x⟩")
    lines.append("")
    lines.append("def V5.beq (u v : V5) : Bool :=")
    lines.append(
        "  eqB u.a0 v.a0 && eqB u.a1 v.a1 && eqB u.a2 v.a2 && eqB u.a3 v.a3 && eqB u.a4 v.a4"
    )
    lines.append("")
    lines.append("def V5.sum (v : V5) : Nat := v.a0 + v.a1 + v.a2 + v.a3 + v.a4")
    lines.append(
        "def V5.max5 (v : V5) : Nat := nmax v.a0 (nmax v.a1 (nmax v.a2 (nmax v.a3 v.a4)))"
    )
    lines.append("")
    lines.append("def B5.get (b : B5) : Nat → Bool")
    lines.append("  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3 | _ => b.b4")
    lines.append("")
    lines.append("def s5Shifted : Sym5 :=")
    lines.append("  ⟨" + ", ".join(str(x) for x in s5_vals) + "⟩")
    lines.append("")
    lines.append("def m1Hi (i j : Nat) : Nat :=")
    lines.append("  match i, j with")
    for i in range(5):
        row = " ".join(f"| {i}, {j} => {M1_hi[i][j]}" for j in range(5))
        lines.append(f"  {row}")
    lines.append("  | _, _ => 0")
    lines.append("")
    lines.append("def wdot (u v b : V5) : Nat :=")
    lines.append("  b.a0 * u.a0 * v.a0 + b.a1 * u.a1 * v.a1 + b.a2 * u.a2 * v.a2 +")
    lines.append("  b.a3 * u.a3 * v.a3 + b.a4 * u.a4 * v.a4")
    lines.append("")
    lines.append("def wsum (u b : V5) : Nat :=")
    lines.append(
        "  b.a0 * u.a0 + b.a1 * u.a1 + b.a2 * u.a2 + b.a3 * u.a3 + b.a4 * u.a4"
    )
    lines.append("")
    lines.append(
        "def sqDiff (x : Nat) : Nat := let d := if SC ≤ x then x - SC else SC - x; d * d"
    )
    lines.append("")
    lines.append("def qStepEntry (u v b : V5) (off pu pv : Nat) : Nat :=")
    lines.append("  (wdot u v b + off - (pu + pv)) / SC2")
    lines.append("")
    lines.append("def qStepMat (Q : Sym5) (b : V5) : Sym5 :=")
    lines.append("  let r0 : V5 := ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩")
    lines.append("  let r1 : V5 := ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩")
    lines.append("  let r2 : V5 := ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩")
    lines.append("  let r3 : V5 := ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩")
    lines.append("  let r4 : V5 := ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩")
    lines.append("  let off := SC2 * (b.sum + SC)")
    lines.append("  let p0 := SC * wsum r0 b")
    lines.append("  let p1 := SC * wsum r1 b")
    lines.append("  let p2 := SC * wsum r2 b")
    lines.append("  let p3 := SC * wsum r3 b")
    lines.append("  let p4 := SC * wsum r4 b")
    lines.append(
        "  ⟨qStepEntry r0 r0 b off p0 p0, qStepEntry r0 r1 b off p0 p1, qStepEntry r0 r2 b off p0 p2, qStepEntry r0 r3 b off p0 p3, qStepEntry r0 r4 b off p0 p4,"
    )
    lines.append(
        "   qStepEntry r1 r1 b off p1 p1, qStepEntry r1 r2 b off p1 p2, qStepEntry r1 r3 b off p1 p3, qStepEntry r1 r4 b off p1 p4,"
    )
    lines.append(
        "   qStepEntry r2 r2 b off p2 p2, qStepEntry r2 r3 b off p2 p3, qStepEntry r2 r4 b off p2 p4,"
    )
    lines.append("   qStepEntry r3 r3 b off p3 p3, qStepEntry r3 r4 b off p3 p4,")
    lines.append("   qStepEntry r4 r4 b off p4 p4⟩")
    lines.append("")
    lines.append("def qStepErr (err : Nat) (b : V5) : Nat :=")
    lines.append("  let bs := b.sum")
    lines.append("  1 + cdiv (2 * err * bs + cdiv (err * err * bs) SC) SC")
    lines.append("")
    lines.append("def qStep (Q : Sym5) (err : Nat) (b : V5) : Sym5 × Nat :=")
    lines.append("  (qStepMat Q b, qStepErr err b)")
    lines.append("")
    lines.append("def iterPair {α β : Type} (f : α → β → α × β) : Nat → α → β → α × β")
    lines.append("  | 0, a, b => (a, b)")
    lines.append("  | n + 1, a, b => let p := f a b; iterPair f n p.1 p.2")
    lines.append("")
    lines.append("def qSteps (n : Nat) (Q : Sym5) (err : Nat) (b : V5) : Sym5 × Nat :=")
    lines.append("  iterPair (fun Q e => qStep Q e b) n Q err")
    lines.append("")
    lines.append("def insDesc (x : Nat) : List Nat → List Nat")
    lines.append("  | [] => [x]")
    lines.append("  | y :: ys => if y ≤ x then x :: y :: ys else y :: insDesc x ys")
    lines.append("")
    lines.append("def sort5Desc (v : V5) : List Nat :=")
    lines.append("  insDesc v.a0 (insDesc v.a1 (insDesc v.a2 (insDesc v.a3 [v.a4])))")
    lines.append("")
    lines.append("def knapAux (cap : Nat) : Nat → List Nat → Nat")
    lines.append("  | _, [] => 0")
    lines.append("  | rem, x :: xs =>")
    lines.append("    let take := nmin cap rem")
    lines.append("    x * take + knapAux cap (rem - take) xs")
    lines.append("")
    lines.append(
        "def knapsackCap (v : V5) (cap : Nat) : Nat := knapAux cap UScale (sort5Desc v)"
    )
    lines.append(
        "def stepsOfK : Nat → Nat | 2 => 0 | 4 => 1 | 8 => 2 | 16 => 3 | _ => 99"
    )
    lines.append(
        "def validK (k : Nat) : Bool := eqB k 2 || eqB k 4 || eqB k 8 || eqB k 16"
    )
    lines.append("")
    lines.append("def powK (x : Nat) : Nat → Nat")
    lines.append("  | 2 => x * x")
    lines.append("  | 4 => let x2 := x * x; x2 * x2")
    lines.append("  | 8 => let x2 := x * x; let x4 := x2 * x2; x4 * x4")
    lines.append(
        "  | 16 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; x8 * x8"
    )
    lines.append("  | k => x ^ k")
    lines.append("")
    lines.append("def powKm1 (x : Nat) : Nat → Nat")
    lines.append("  | 2 => x")
    lines.append("  | 4 => x * x * x")
    lines.append("  | 8 => let x2 := x * x; let x4 := x2 * x2; x4 * x2 * x")
    lines.append(
        "  | 16 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; x8 * x4 * x2 * x"
    )
    lines.append("  | k => x ^ (k - 1)")
    lines.append("")
    lines.append("def checkVertex (a bSmall : V5) (k M_u : Nat) : Bool :=")
    lines.append(
        "  if validK k && leB a.a0 SC && leB a.a1 SC && leB a.a2 SC && leB a.a3 SC && leB a.a4 SC &&"
    )
    lines.append(
        "     leB 1 bSmall.a0 && leB bSmall.a0 BScale && leB 1 bSmall.a1 && leB bSmall.a1 BScale &&"
    )
    lines.append(
        "     leB 1 bSmall.a2 && leB bSmall.a2 BScale && leB 1 bSmall.a3 && leB bSmall.a3 BScale &&"
    )
    lines.append("     leB 1 bSmall.a4 && leB bSmall.a4 BScale then")
    lines.append(
        "    let bSc : V5 := ⟨bSmall.a0 * BMult, bSmall.a1 * BMult, bSmall.a2 * BMult, bSmall.a3 * BMult, bSmall.a4 * BMult⟩"
    )
    lines.append("    let (q1, e1) := qStep s5Shifted 1 a")
    lines.append("    let (Q, err) := qSteps (stepsOfK k) q1 e1 bSc")
    lines.append("    let bs := bSc.sum")
    lines.append(
        "    let errD := 1 + cdiv (2 * err * bs + cdiv (err * err * bs) SC) SC"
    )
    lines.append("    let diagRow (u : V5) : Nat :=")
    lines.append(
        "      (bSc.a0 * sqDiff u.a0 + bSc.a1 * sqDiff u.a1 + bSc.a2 * sqDiff u.a2 +"
    )
    lines.append("       bSc.a3 * sqDiff u.a3 + bSc.a4 * sqDiff u.a4) / SC2")
    lines.append("    let d0 := diagRow ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩")
    lines.append("    let d1 := diagRow ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩")
    lines.append("    let d2 := diagRow ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩")
    lines.append("    let d3 := diagRow ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩")
    lines.append("    let d4 := diagRow ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩")
    lines.append(
        "    let dLo0 := d0 - errD; let dLo1 := d1 - errD; let dLo2 := d2 - errD; let dLo3 := d3 - errD; let dLo4 := d4 - errD"
    )
    lines.append(
        "    let dHi0 := d0 + errD + 1; let dHi1 := d1 + errD + 1; let dHi2 := d2 + errD + 1; let dHi3 := d3 + errD + 1; let dHi4 := d4 + errD + 1"
    )
    lines.append(
        "    let valLo := (bSmall.a0 * dLo0 + bSmall.a1 * dLo1 + bSmall.a2 * dLo2 + bSmall.a3 * dLo3 + bSmall.a4 * dLo4) / BScale"
    )
    lines.append(
        "    let valHi := cdiv (bSmall.a0 * dHi0 + bSmall.a1 * dHi1 + bSmall.a2 * dHi2 + bSmall.a3 * dHi3 + bSmall.a4 * dHi4) BScale"
    )
    lines.append("    if ltB 0 valLo then")
    lines.append(
        "      let bm0 := powKm1 bSmall.a0 k; let bm1 := powKm1 bSmall.a1 k; let bm2 := powKm1 bSmall.a2 k"
    )
    lines.append("      let bm3 := powKm1 bSmall.a3 k; let bm4 := powKm1 bSmall.a4 k")
    lines.append(
        "      let sv := 2 * (bSmall.a0 * bm0) + bSmall.a1 * bm1 + bSmall.a2 * bm2 + bSmall.a3 * bm3 + bSmall.a4 * bm4"
    )
    lines.append("      let g0 := cdiv (sv * dHi0) (2 * bm0 * BScale)")
    lines.append("      let g1 := cdiv (sv * dHi1) (bm1 * BScale)")
    lines.append("      let g2 := cdiv (sv * dHi2) (bm2 * BScale)")
    lines.append("      let g3 := cdiv (sv * dHi3) (bm3 * BScale)")
    lines.append("      let g4 := cdiv (sv * dHi4) (bm4 * BScale)")
    lines.append("      let gCap := cdiv (knapsackCap ⟨g0, g1, g2, g3, g4⟩ M_u) UScale")
    lines.append("      let kk := powK k k")
    lines.append("      let bk := powK BScale k")
    lines.append(
        "      leB (powK ((k - 1) * valLo + gCap) k * bk * TargetDen) (kk * powKm1 valLo k * sv * SC * TargetNum) &&"
    )
    lines.append(
        "      leB (powK ((k - 1) * valHi + gCap) k * bk * TargetDen) (kk * powKm1 valHi k * sv * SC * TargetNum)"
    )
    lines.append("    else false")
    lines.append("  else false")
    lines.append("")
    lines.append(
        "def insPairDesc (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)"
    )
    lines.append("  | [] => [p]")
    lines.append(
        "  | q :: qs => if q.1 ≤ p.1 then p :: q :: qs else q :: insPairDesc p qs"
    )
    lines.append("")
    lines.append("def k1Go (lo hi : V5) : Nat → List (Nat × Nat) → Nat")
    lines.append("  | _, [] => 0")
    lines.append("  | rem, (c, i) :: rest =>")
    lines.append("    let take := nmin (hi.get i - lo.get i) rem")
    lines.append("    c * take + k1Go lo hi (rem - take) rest")
    lines.append("")
    lines.append("def k1ColMax (lo hi : V5) (j : Nat) : Nat :=")
    lines.append("  let ps := insPairDesc (m1Hi 0 j, 0) (insPairDesc (m1Hi 1 j, 1)")
    lines.append(
        "              (insPairDesc (m1Hi 2 j, 2) (insPairDesc (m1Hi 3 j, 3) [(m1Hi 4 j, 4)])))"
    )
    lines.append(
        "  let base := m1Hi 0 j * lo.a0 + m1Hi 1 j * lo.a1 + m1Hi 2 j * lo.a2 + m1Hi 3 j * lo.a3 + m1Hi 4 j * lo.a4"
    )
    lines.append("  cdiv (base + k1Go lo hi (UScale - lo.sum) ps) UScale")
    lines.append("")
    lines.append("def checkK1 (lo hi : V5) : Bool :=")
    lines.append("  if ltB UScale lo.sum then true")
    lines.append("  else")
    lines.append(
        "    let g : V5 := ⟨k1ColMax lo hi 0, k1ColMax lo hi 1, k1ColMax lo hi 2, k1ColMax lo hi 3, k1ColMax lo hi 4⟩"
    )
    lines.append(
        "    leB (knapsackCap g hi.max5 * TargetDen) (UScale * SC * TargetNum)"
    )
    lines.append("")
    lines.append("def tightenStep (lo hi : V5) : Option (V5 × V5) :=")
    lines.append("  let lo4 := nmax lo.a4 (nmax lo.a1 lo.a2)")
    lines.append("  let hi1 := nmin hi.a1 hi.a4")
    lines.append("  let hi2 := nmin hi.a2 hi.a4")
    lines.append("  let lo' : V5 := ⟨lo.a0, lo.a1, lo.a2, lo.a3, lo4⟩")
    lines.append("  let hi' : V5 := ⟨hi.a0, hi1, hi2, hi.a3, hi.a4⟩")
    lines.append(
        "  if leB lo'.a0 hi'.a0 && leB lo'.a1 hi'.a1 && leB lo'.a2 hi'.a2 && leB lo'.a3 hi'.a3 && leB lo'.a4 hi'.a4 &&"
    )
    lines.append("     leB lo'.sum UScale && leB UScale hi'.sum then")
    lines.append("    let sLo := lo'.sum; let sHi := hi'.sum")
    lines.append(
        "    let lo'' : V5 := ⟨nmax lo'.a0 (UScale - (sHi - hi'.a0)), nmax lo'.a1 (UScale - (sHi - hi'.a1)),"
    )
    lines.append(
        "                      nmax lo'.a2 (UScale - (sHi - hi'.a2)), nmax lo'.a3 (UScale - (sHi - hi'.a3)),"
    )
    lines.append("                      nmax lo'.a4 (UScale - (sHi - hi'.a4))⟩")
    lines.append(
        "    let hi'' : V5 := ⟨nmin hi'.a0 (UScale - (sLo - lo'.a0)), nmin hi'.a1 (UScale - (sLo - lo'.a1)),"
    )
    lines.append(
        "                      nmin hi'.a2 (UScale - (sLo - lo'.a2)), nmin hi'.a3 (UScale - (sLo - lo'.a3)),"
    )
    lines.append("                      nmin hi'.a4 (UScale - (sLo - lo'.a4))⟩")
    lines.append(
        "    if leB lo''.a0 hi''.a0 && leB lo''.a1 hi''.a1 && leB lo''.a2 hi''.a2 && leB lo''.a3 hi''.a3 && leB lo''.a4 hi''.a4"
    )
    lines.append("    then some (lo'', hi'') else none")
    lines.append("  else none")
    lines.append("")
    lines.append("def tightenN : Nat → V5 → V5 → Option (V5 × V5)")
    lines.append("  | 0, lo, hi => some (lo, hi)")
    lines.append(
        "  | n + 1, lo, hi => match tightenStep lo hi with | none => none | some (l, h) => tightenN n l h"
    )
    lines.append("")
    lines.append("def tightenBox (lo hi : V5) : Option (V5 × V5) := tightenN 5 lo hi")
    lines.append("")
    lines.append("def activeList (act : B5) : List Nat :=")
    lines.append("  (if act.b0 then [0] else []) ++ (if act.b1 then [1] else []) ++")
    lines.append(
        "  (if act.b2 then [2] else []) ++ (if act.b3 then [3] else []) ++ (if act.b4 then [4] else [])"
    )
    lines.append("")
    lines.append("def sumList (f : Nat → Nat) : List Nat → Nat")
    lines.append("  | [] => 0")
    lines.append("  | i :: rest => f i + sumList f rest")
    lines.append("")
    lines.append("def memV5 (v : V5) : List V5 → Bool")
    lines.append("  | [] => false")
    lines.append("  | x :: xs => if V5.beq v x then true else memV5 v xs")
    lines.append("")
    lines.append("def addUniq (v : V5) (acc : List V5) : List V5 :=")
    lines.append("  if memV5 v acc then acc else v :: acc")
    lines.append("")
    lines.append(
        "def filterBranch (loA hiA : V5) (N : Nat → Nat) (j R_rem : Nat) : List Nat → List Nat"
    )
    lines.append("  | [] => []")
    lines.append("  | i :: rest =>")
    lines.append("    let tl := filterBranch loA hiA N j R_rem rest")
    lines.append(
        "    if !(eqB i j) && ltB (loA.get i) (hiA.get i) && leB (N i * (hiA.get i - loA.get i)) R_rem"
    )
    lines.append("    then i :: tl else tl")
    lines.append("")
    lines.append(
        "def enumBits (loA hiA : V5) (active : List Nat) (N : Nat → Nat) (RHS j : Nat) :"
    )
    lines.append("    List Nat → V5 → List V5 → List V5")
    lines.append("  | [], cur, acc =>")
    lines.append(
        "    let used := sumList (fun i => if eqB i j then 0 else N i * cur.get i) active"
    )
    lines.append("    if leB used RHS then")
    lines.append("      let remJ := RHS - used")
    lines.append(
        "      if leB (N j * loA.get j) remJ && leB remJ (N j * hiA.get j) then"
    )
    lines.append("        let xj := nmin (hiA.get j) (cdiv remJ (N j))")
    lines.append("        addUniq (cur.set j xj) acc")
    lines.append("      else acc")
    lines.append("    else acc")
    lines.append("  | bi :: rest, cur, acc =>")
    lines.append("    let acc1 := enumBits loA hiA active N RHS j rest cur acc")
    lines.append(
        "    enumBits loA hiA active N RHS j rest (cur.set bi (hiA.get bi)) acc1"
    )
    lines.append("")
    lines.append(
        "def cutLoop (loA hiA : V5) (active : List Nat) (N : Nat → Nat) (RHS R_rem : Nat) (v0 : V5) :"
    )
    lines.append("    List Nat → List V5 → List V5")
    lines.append("  | [], acc => acc")
    lines.append("  | j :: rest, acc =>")
    lines.append(
        "    let acc' := if eqB (N j) 0 then acc else enumBits loA hiA active N RHS j (filterBranch loA hiA N j R_rem active) v0 acc"
    )
    lines.append("    cutLoop loA hiA active N RHS R_rem v0 rest acc'")
    lines.append("")
    lines.append(
        "def cutVerts (loA hiA : V5) (act : B5) (cSmall : V5) (k R_act_u : Nat) : List V5 :="
    )
    lines.append("  let active := activeList act")
    lines.append("  let Bk := powK BScale k")
    lines.append("  let bu := k * BScale * UScale")
    lines.append(
        "  let cm0 := powKm1 cSmall.a0 k; let cm1 := powKm1 cSmall.a1 k; let cm2 := powKm1 cSmall.a2 k"
    )
    lines.append("  let cm3 := powKm1 cSmall.a3 k; let cm4 := powKm1 cSmall.a4 k")
    lines.append(
        "  let nv : V5 := ⟨2 * cm0 * bu, cm1 * bu, cm2 * bu, cm3 * bu, cm4 * bu⟩"
    )
    lines.append(
        "  let ckV : V5 := ⟨2 * (cSmall.a0 * cm0), cSmall.a1 * cm1, cSmall.a2 * cm2, cSmall.a3 * cm3, cSmall.a4 * cm4⟩"
    )
    lines.append("  let N (i : Nat) : Nat := nv.get i")
    lines.append(
        "  let RHS := (R_act_u * Bk + (k - 1) * UScale * sumList (fun i => ckV.get i) active) * SC"
    )
    lines.append("  if leB (sumList (fun i => N i * hiA.get i) active) RHS then [hiA]")
    lines.append(
        "  else if ltB RHS (sumList (fun i => N i * loA.get i) active) then []"
    )
    lines.append("  else")
    lines.append("    let R_rem := RHS - sumList (fun i => N i * loA.get i) active")
    lines.append(
        "    let v0 : V5 := ⟨if act.b0 then loA.a0 else hiA.a0, if act.b1 then loA.a1 else hiA.a1,"
    )
    lines.append(
        "                    if act.b2 then loA.a2 else hiA.a2, if act.b3 then loA.a3 else hiA.a3,"
    )
    lines.append("                    if act.b4 then loA.a4 else hiA.a4⟩")
    lines.append("    cutLoop loA hiA active N RHS R_rem v0 active []")
    lines.append("")
    lines.append("def checkZipVerts (k M_u : Nat) : List V5 → List V5 → Bool")
    lines.append("  | [], [] => true")
    lines.append(
        "  | v :: vs, b :: bs => checkVertex v b k M_u && checkZipVerts k M_u vs bs"
    )
    lines.append("  | _, _ => false")
    lines.append("")
    lines.append("inductive LeafCert where")
    lines.append("  | k1 : LeafCert")
    lines.append("  | hi (k : Nat) (hiA b : V5) : LeafCert")
    lines.append(
        "  | cut (k : Nat) (loA hiA : V5) (act : B5) (cSmall : V5) (bs : List V5) : LeafCert"
    )
    lines.append("")
    lines.append("def checkABounds (loU hiU loA hiA : V5) (k : Nat) : Bool :=")
    lines.append("  let scK := powK SC k")
    lines.append("  let chk (i : Nat) : Bool :=")
    lines.append("    leB (loA.get i) (hiA.get i) && leB (hiA.get i) SC &&")
    lines.append("    leB (wOf i * powK (loA.get i) k * UScale) (loU.get i * scK) &&")
    lines.append("    leB (hiU.get i * scK) (wOf i * powK (hiA.get i) k * UScale)")
    lines.append("  chk 0 && chk 1 && chk 2 && chk 3 && chk 4")
    lines.append("")
    lines.append("def checkLeaf (loU hiU : V5) : LeafCert → Bool")
    lines.append("  | .k1 => checkK1 loU hiU")
    lines.append("  | .hi k hiA b =>")
    lines.append("    let scK := powK SC k")
    lines.append(
        "    let chk (i : Nat) : Bool := leB (hiA.get i) SC && leB (hiU.get i * scK) (wOf i * powK (hiA.get i) k * UScale)"
    )
    lines.append(
        "    chk 0 && chk 1 && chk 2 && chk 3 && chk 4 && checkVertex hiA b k hiU.max5"
    )
    lines.append("  | .cut k loA hiA act cSmall bs =>")
    lines.append(
        "    let frozenLo := (if act.b0 then 0 else loU.a0) + (if act.b1 then 0 else loU.a1) +"
    )
    lines.append(
        "                    (if act.b2 then 0 else loU.a2) + (if act.b3 then 0 else loU.a3) +"
    )
    lines.append("                    (if act.b4 then 0 else loU.a4)")
    lines.append(
        "    leB cSmall.a0 BScale && leB cSmall.a1 BScale && leB cSmall.a2 BScale &&"
    )
    lines.append(
        "    leB cSmall.a3 BScale && leB cSmall.a4 BScale && leB frozenLo UScale &&"
    )
    lines.append("    checkABounds loU hiU loA hiA k &&")
    lines.append(
        "    checkZipVerts k hiU.max5 (cutVerts loA hiA act cSmall k (UScale - frozenLo)) bs"
    )
    lines.append("")
    lines.append("inductive SO9Tree where")
    lines.append("  | empty : SO9Tree")
    lines.append("  | leaf (c : LeafCert) : SO9Tree")
    lines.append("  | split (axis mid : Nat) (left right : SO9Tree) : SO9Tree")
    lines.append("")
    lines.append("def checkTree (lo hi : V5) (t : SO9Tree) : Bool :=")
    lines.append("  match tightenBox lo hi with")
    lines.append("  | none => true")
    lines.append("  | some (lo', hi') =>")
    lines.append("    match t with")
    lines.append("    | .empty => false")
    lines.append("    | .leaf c => checkLeaf lo' hi' c")
    lines.append("    | .split axis mid l r =>")
    lines.append("      let lHi := hi'.set axis (nmin (hi'.get axis) mid)")
    lines.append("      let rLo := lo'.set axis (nmax (lo'.get axis) mid)")
    lines.append("      checkTree lo' lHi l && checkTree rLo hi' r")
    lines.append("")
    lines.append(
        "theorem checkTree_split {lo hi lo' hi' : V5} {axis mid : Nat} {l r : SO9Tree}"
    )
    lines.append("    (ht : tightenBox lo hi = some (lo', hi'))")
    lines.append(
        "    (hl : checkTree lo' (hi'.set axis (nmin (hi'.get axis) mid)) l = true)"
    )
    lines.append(
        "    (hr : checkTree (lo'.set axis (nmax (lo'.get axis) mid)) hi' r = true) :"
    )
    lines.append("    checkTree lo hi (.split axis mid l r) = true := by")
    lines.append("  simp [checkTree, ht, hl, hr]")
    lines.append("")
    lines.append(
        "theorem checkTree_empty {lo hi : V5} {t : SO9Tree} (ht : tightenBox lo hi = none) :"
    )
    lines.append("    checkTree lo hi t = true := by")
    lines.append("  simp [checkTree, ht]")
    lines.append("")
    lines.append("theorem checkTree_of_tighten_eq {lo hi lo' hi' : V5} {t : SO9Tree}")
    lines.append("    (ht1 : tightenBox lo hi = some (lo', hi'))")
    lines.append("    (ht2 : tightenBox lo' hi' = some (lo', hi'))")
    lines.append("    (h : checkTree lo' hi' t = true) :")
    lines.append("    checkTree lo hi t = true := by")
    lines.append("  rw [checkTree, ht1]")
    lines.append("  rw [checkTree, ht2] at h")
    lines.append("  exact h")
    lines.append("")
    lines.append("end Synora.SO9Cert")
    os.makedirs("Synora/SO9Cert", exist_ok=True)
    with open("Synora/SO9Cert/Core.lean", "w") as f:
        f.write("\n".join(lines) + "\n")


def main():
    import argparse

    parser = argparse.ArgumentParser(
        description="Emit SO(9)_2 V_5 certificate Lean modules."
    )
    parser.add_argument(
        "--cert", default="/tmp/so9_cert.json", help="Input JSON certificate path"
    )
    args = parser.parse_args()
    with open(args.cert) as f:
        tree = json.load(f)

    top, chunks = split_into_chunks(tree, [0] * 5, [U_SCALE] * 5, max_leaves=18)
    print(f"Split into {len(chunks)} chunks across {NUM_SHARDS} parallel shard modules")
    emit_core()

    # Round-robin shard assignment to balance load evenly across all 8 shards!
    shards = [[] for _ in range(NUM_SHARDS)]
    for idx, ch in enumerate(chunks):
        shards[idx % NUM_SHARDS].append(ch)

    for sidx, schunks in enumerate(shards):
        slines = []
        slines.append("module")
        slines.append("")
        slines.append("public import Synora.SO9Cert.Core")
        slines.append("")
        slines.append(
            f"/-! Parallel shard {sidx} of the `SO(9)₂` `V₅` level-32 certificate. -/"
        )
        slines.append("")
        slines.append("@[expose] public section")
        slines.append("")
        slines.append("namespace Synora.SO9Cert")
        slines.append("")
        for cid, clo, chi, csub in schunks:
            slines.append(f"def chunkLo_{cid} : V5 := {fmt_v5(clo)}")
            slines.append(f"def chunkHi_{cid} : V5 := {fmt_v5(chi)}")
            slines.append(f"def chunkTree_{cid} : SO9Tree :=")
            slines.append(format_subtree(csub, clo, chi))
            slines.append("")
        slines.append("set_option maxRecDepth 8192")
        for cid, _, _, _ in schunks:
            slines.append(
                f"theorem chunkOk_{cid} : checkTree chunkLo_{cid} chunkHi_{cid} chunkTree_{cid} = true := by decide"
            )
        slines.append("")
        slines.append("end Synora.SO9Cert")
        with open(f"Synora/SO9Cert/Part{sidx}.lean", "w") as f:
            f.write("\n".join(slines) + "\n")

    # Emit top-level aggregator Synora/QuantumGainSO9Data.lean
    mlines = []
    mlines.append("module")
    mlines.append("")
    mlines.append("public import Synora.SO9Cert.Core")
    for sidx in range(NUM_SHARDS):
        mlines.append(f"public import Synora.SO9Cert.Part{sidx}")
    mlines.append("")
    mlines.append("/-!")
    mlines.append("# Assembled `SO(9)₂` `V₅` Level-32 (`k = 16`) Certificate")
    mlines.append("")
    mlines.append(
        "Combines the 8 parallel certificate shards into `fullTree` and `fullTree_ok`."
    )
    mlines.append("-/")
    mlines.append("")
    mlines.append("@[expose] public section")
    mlines.append("")
    mlines.append("namespace Synora.SO9Cert")
    mlines.append("")
    mlines.append("def fullTree : SO9Tree :=")
    mlines.append("  " + format_full_tree(top))
    mlines.append("")

    def emit_proof(node, cur_lo, cur_hi, indent="  "):
        t = tighten_u_int(cur_lo, cur_hi)
        if t is None:
            return f"{indent}(checkTree_empty (by decide))"
        tlo, thi = t
        if node["type"] == "chunk":
            cid = node["id"]
            return f"{indent}(checkTree_of_tighten_eq (lo' := chunkLo_{cid}) (hi' := chunkHi_{cid}) (by decide) (by decide) chunkOk_{cid})"
        j = node["axis"]
        mid = node["mid"]
        l_hi = list(thi)
        l_hi[j] = min(l_hi[j], mid)
        r_lo = list(tlo)
        r_lo[j] = max(r_lo[j], mid)
        lp = emit_proof(node["left"], tlo, l_hi, indent + "  ")
        rp = emit_proof(node["right"], r_lo, thi, indent + "  ")
        return f"{indent}(checkTree_split (lo' := {fmt_v5(tlo)}) (hi' := {fmt_v5(thi)}) (by decide)\n{lp}\n{rp})"

    mlines.append("set_option maxRecDepth 8192 in")
    mlines.append(
        "theorem fullTree_ok : checkTree ⟨0,0,0,0,0⟩ ⟨UScale,UScale,UScale,UScale,UScale⟩ fullTree = true :="
    )
    mlines.append(emit_proof(top, [0] * 5, [U_SCALE] * 5, "  "))
    mlines.append("")
    mlines.append("end Synora.SO9Cert")
    with open("Synora/QuantumGainSO9Data.lean", "w") as f:
        f.write("\n".join(mlines) + "\n")
    print(
        "Emitted Synora/SO9Cert/{Core,Part0..Part7}.lean and Synora/QuantumGainSO9Data.lean"
    )


if __name__ == "__main__":
    main()
