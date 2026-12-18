module

/-!
# Balanced-Tree Integer Cholesky SOS Tables for Level-6 Memoryless ALT Bounds

Pure computable integer data (zero imports) used by `Synora/QuantumGainSOS.lean` to certify:
1. `ladderConst cliffU 3 ≤ 548 / 1000` (16 integer Cholesky forms at scale `10^5`),
2. `ladderConst so3_5_S 3 ≤ 444 / 1000 < 4 / 9` (100 integer Cholesky forms at scale `5 * 10^4`
   with rational entries `q = [327985, 736976, 591009] / 10^6`).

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
def BTree.sumInt {α : Type} (f : α → Int) : BTree α → Int
  | .leaf a => f a
  | .node l r => l.sumInt f + r.sumInt f

/-- Conjunction of a boolean predicate over a balanced binary tree. -/
def BTree.allB {α : Type} (p : α → Bool) : BTree α → Bool
  | .leaf a => p a
  | .node l r => l.allB p && r.allB p

/-- Sum an integer-valued function over a short list (right-associative, depth `≤ 9`). -/
def listSumInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: t => f a + listSumInt f t

def fin4Tree : BTree Nat :=
  (.node
    (.node
      (.leaf (0))
      (.leaf (1)))
    (.node
      (.leaf (2))
      (.leaf (3))))

def fin10Tree : BTree Nat :=
  (.node
    (.node
      (.node
        (.leaf (0))
        (.leaf (1)))
      (.node
        (.leaf (2))
        (.node
          (.leaf (3))
          (.leaf (4)))))
    (.node
      (.node
        (.leaf (5))
        (.leaf (6)))
      (.node
        (.leaf (7))
        (.node
          (.leaf (8))
          (.leaf (9))))))

/-! ### `cliffU` Level-6 SOS Data (`c_Q = 5475 / 10000`, `LDEN = 100000`) -/

def cliffSOSFormsTree : BTree (List (Nat × Nat × Int)) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf ([(0, 0, 70770), (0, 2, -46984), (2, 0, -46984), (2, 2, 43262)]))
          (.leaf ([(0, 2, 4365), (2, 0, 4149), (2, 2, -9489)])))
        (.node
          (.leaf ([(2, 0, 1356), (2, 2, -1512)]))
          (.leaf ([(2, 2, 2983)]))))
      (.node
        (.node
          (.leaf ([(0, 1, 64512), (0, 3, -51542), (2, 1, -46481), (2, 3, 55735)]))
          (.leaf ([(0, 3, 14033), (2, 1, 12568), (2, 3, -32236)])))
        (.node
          (.leaf ([(2, 1, 1159), (2, 3, -2436)]))
          (.leaf ([(2, 3, 3205)])))))
    (.node
      (.node
        (.node
          (.leaf ([(1, 0, 64512), (1, 2, -46481), (3, 0, -51542), (3, 2, 55735)]))
          (.leaf ([(1, 2, 12621), (3, 0, 13974), (3, 2, -32324)])))
        (.node
          (.leaf ([(3, 0, 1289), (3, 2, -535)]))
          (.leaf ([(3, 2, 3205)]))))
      (.node
        (.node
          (.leaf ([(1, 1, 44416), (1, 3, -46695), (3, 1, -46695), (3, 3, 68931)]))
          (.leaf ([(1, 3, 6790), (3, 1, 6651), (3, 3, -15661)])))
        (.node
          (.leaf ([(3, 1, 1366), (3, 3, -1592)]))
          (.leaf ([(3, 3, 3033)]))))))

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
  | 0, 0 => 327985  | 0, 1 => 736976  | 0, 2 => 591009
  | 1, 0 => 736976  | 1, 1 => -591009 | 1, 2 => 327985
  | _, 0 => 591009  | _, 1 => 327985  | _, _ => -736976

def so3SOSFormsTree : BTree (List (Nat × Nat × Int)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(0, 0, 26447), (0, 2, -7647), (0, 7, -21629), (2, 0, -7647), (2, 2, 377), (2, 7, 12417), (7, 0, -21629), (7, 2, 12417), (7, 7, -6356)]))
              (.node
                (.leaf ([(0, 2, 13493), (0, 7, -10395), (2, 0, -6690), (2, 2, -3777), (2, 7, 4367), (7, 0, 2681), (7, 2, -3265), (7, 7, 9550)]))
                (.leaf ([(0, 7, 3648), (2, 0, -9149), (2, 2, 5542), (2, 7, 691), (7, 0, 9360), (7, 2, -2747), (7, 7, -13634)]))))
            (.node
              (.leaf ([(2, 0, 7320), (2, 2, -3486), (2, 7, -1162), (7, 0, -5011), (7, 2, 1633), (7, 7, 9291)]))
              (.node
                (.leaf ([(2, 2, 896), (2, 7, 67), (7, 0, 284), (7, 2, 38), (7, 7, -651)]))
                (.leaf ([(2, 7, 840), (7, 0, -123), (7, 2, 48), (7, 7, 15)])))))
          (.node
            (.node
              (.leaf ([(7, 0, 1163), (7, 2, -203), (7, 7, -212)]))
              (.node
                (.leaf ([(7, 2, 835), (7, 7, -7)]))
                (.leaf ([(7, 7, 1227)]))))
            (.node
              (.leaf ([(0, 1, 12904), (0, 3, -11147), (0, 8, -11196), (2, 1, -8996), (2, 3, -3418), (2, 8, 11008), (7, 1, -7846), (7, 3, 8983), (7, 8, 116)]))
              (.node
                (.leaf ([(0, 3, 31187), (0, 8, -10115), (2, 1, -3611), (2, 3, -7335), (2, 8, 1686), (7, 1, -1418), (7, 3, -1401), (7, 8, -354)]))
                (.leaf ([(0, 8, 5307), (2, 1, 6933), (2, 3, -11171), (2, 8, 3771), (7, 1, -2999), (7, 3, 7970), (7, 8, -12199)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(2, 1, 5466), (2, 3, -7729), (2, 8, 3349), (7, 1, -1662), (7, 3, 4023), (7, 8, -3857)]))
              (.node
                (.leaf ([(2, 3, 2412), (2, 8, -945), (7, 1, 1121), (7, 3, -1622), (7, 8, 2381)]))
                (.leaf ([(2, 8, 1099), (7, 1, -242), (7, 3, 413), (7, 8, -151)]))))
            (.node
              (.leaf ([(7, 1, 882), (7, 3, -270), (7, 8, 600)]))
              (.node
                (.leaf ([(7, 3, 1121), (7, 8, -696)]))
                (.leaf ([(7, 8, 1236)])))))
          (.node
            (.node
              (.leaf ([(0, 4, 19268), (0, 6, -1768), (0, 9, -28186), (2, 4, -8527), (2, 6, -6575), (2, 9, 18907), (7, 4, -7430), (7, 6, 6523), (7, 9, 406)]))
              (.node
                (.leaf ([(0, 6, 18651), (0, 9, -12169), (2, 4, 7024), (2, 6, -5101), (2, 9, 2211), (7, 4, 986), (7, 6, -4208), (7, 9, 3360)]))
                (.leaf ([(0, 9, 7138), (2, 4, -6382), (2, 6, -2484), (2, 9, 2343), (7, 4, 4516), (7, 6, 4017), (7, 9, -17482)]))))
            (.node
              (.node
                (.leaf ([(2, 4, 2613), (2, 6, 1292), (2, 9, -1401), (7, 4, -763), (7, 6, -1399), (7, 9, 5496)]))
                (.leaf ([(2, 6, 919), (2, 9, 66), (7, 4, -212), (7, 6, -99), (7, 9, 878)])))
              (.node
                (.leaf ([(2, 9, 1203), (7, 4, -22), (7, 6, 246), (7, 9, -470)]))
                (.leaf ([(7, 4, 857), (7, 6, 101), (7, 9, -574)])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(7, 6, 808), (7, 9, -415)]))
              (.node
                (.leaf ([(7, 9, 1481)]))
                (.leaf ([(0, 5, 791), (2, 5, 56), (7, 5, 76)]))))
            (.node
              (.leaf ([(2, 5, 746), (7, 5, 25)]))
              (.node
                (.leaf ([(7, 5, 733)]))
                (.leaf ([(1, 0, 12904), (1, 2, -8996), (1, 7, -7846), (3, 0, -11147), (3, 2, -3418), (3, 7, 8983), (8, 0, -11196), (8, 2, 11008), (8, 7, 116)])))))
          (.node
            (.node
              (.leaf ([(1, 2, 9538), (1, 7, -2595), (3, 0, -11806), (3, 2, -9772), (3, 7, 8629), (8, 0, 7687), (8, 2, 4022), (8, 7, -10944)]))
              (.node
                (.leaf ([(1, 7, 3021), (3, 0, -24785), (3, 2, 11285), (3, 7, -2768), (8, 0, 6084), (8, 2, -3361), (8, 7, 6068)]))
                (.leaf ([(3, 0, 14798), (3, 2, -4353), (3, 7, -705), (8, 0, -4995), (8, 2, 1132), (8, 7, 686)]))))
            (.node
              (.leaf ([(3, 2, 1530), (3, 7, -829), (8, 0, -252), (8, 2, -322), (8, 7, 1304)]))
              (.node
                (.leaf ([(3, 7, 1580), (8, 0, 2060), (8, 2, -205), (8, 7, -2737)]))
                (.leaf ([(8, 0, 2263), (8, 2, -665), (8, 7, -2019)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(8, 2, 1018), (8, 7, 207)]))
              (.node
                (.leaf ([(8, 7, 1236)]))
                (.leaf ([(1, 1, 8893), (1, 3, -10122), (1, 8, -3745), (3, 1, -10122), (3, 3, -11691), (3, 8, 14133), (8, 1, -3745), (8, 3, 14133), (8, 8, -12872)]))))
            (.node
              (.leaf ([(1, 3, 15765), (1, 8, -7702), (3, 1, -2569), (3, 3, -18742), (3, 8, 9570), (8, 1, -404), (8, 3, 6913), (8, 8, 1001)]))
              (.node
                (.leaf ([(1, 8, 2143), (3, 1, -12205), (3, 3, 19378), (3, 8, -7713), (8, 1, 6665), (8, 3, -9574), (8, 8, -478)]))
                (.leaf ([(3, 1, 9642), (3, 3, -11107), (3, 8, 4089), (8, 1, -4264), (8, 3, 5371), (8, 8, 1299)])))))
          (.node
            (.node
              (.leaf ([(3, 3, 2581), (3, 8, -1399), (8, 1, 694), (8, 3, -1210), (8, 8, 495)]))
              (.node
                (.leaf ([(3, 8, 1328), (8, 1, -60), (8, 3, 680), (8, 8, -201)]))
                (.leaf ([(8, 1, 814), (8, 3, 175), (8, 8, 46)]))))
            (.node
              (.node
                (.leaf ([(8, 3, 1130), (8, 8, -110)]))
                (.leaf ([(8, 8, 832)])))
              (.node
                (.leaf ([(1, 4, 13259), (1, 6, -4334), (1, 9, -23490), (3, 4, -10484), (3, 6, -18452), (3, 9, 24768), (8, 4, -292), (8, 6, 10270), (8, 9, -2718)]))
                (.leaf ([(1, 6, 19672), (1, 9, -5761), (3, 4, 6711), (3, 6, -4651), (3, 9, -3088), (8, 4, -7536), (8, 6, -658), (8, 9, 8422)]))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(1, 9, 2051), (3, 4, -2938), (3, 6, 6753), (3, 9, -3907), (8, 4, 508), (8, 6, -3508), (8, 9, 4796)]))
              (.node
                (.leaf ([(3, 4, 8772), (3, 6, -13366), (3, 9, 7600), (8, 4, -551), (8, 6, 7496), (8, 9, -11709)]))
                (.leaf ([(3, 6, 1672), (3, 9, -833), (8, 4, 53), (8, 6, -665), (8, 9, 1025)]))))
            (.node
              (.leaf ([(3, 9, 1652), (8, 4, 85), (8, 6, 455), (8, 9, -212)]))
              (.node
                (.leaf ([(8, 4, 787), (8, 6, 90), (8, 9, -98)]))
                (.leaf ([(8, 6, 851), (8, 9, -195)])))))
          (.node
            (.node
              (.leaf ([(8, 9, 983)]))
              (.node
                (.leaf ([(1, 5, 738), (3, 5, 81), (8, 5, 31)]))
                (.leaf ([(3, 5, 787), (8, 5, 53)]))))
            (.node
              (.leaf ([(8, 5, 746)]))
              (.node
                (.leaf ([(4, 0, 19268), (4, 2, -8527), (4, 7, -7430), (6, 0, -1768), (6, 2, -6575), (6, 7, 6523), (9, 0, -28186), (9, 2, 18907), (9, 7, 406)]))
                (.leaf ([(4, 2, 9844), (4, 7, -2427), (6, 0, 13308), (6, 2, -1686), (6, 7, -5979), (9, 0, -13311), (9, 2, -313), (9, 7, 15191)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(4, 7, 4104), (6, 0, 12352), (6, 2, -5245), (6, 7, 159), (9, 0, -2940), (9, 2, 3175), (9, 7, -10632)]))
              (.node
                (.leaf ([(6, 0, 4260), (6, 2, -1857), (6, 7, -206), (9, 0, -3164), (9, 2, 1452), (9, 7, -1917)]))
                (.leaf ([(6, 2, 952), (6, 7, -46), (9, 0, 625), (9, 2, -29), (9, 7, 516)]))))
            (.node
              (.leaf ([(6, 7, 849), (9, 0, 168), (9, 2, 328), (9, 7, -604)]))
              (.node
                (.leaf ([(9, 0, 1664), (9, 2, -274), (9, 7, -613)]))
                (.leaf ([(9, 2, 1149), (9, 7, -342)])))))
          (.node
            (.node
              (.leaf ([(9, 7, 1481)]))
              (.node
                (.leaf ([(4, 1, 13259), (4, 3, -10484), (4, 8, -292), (6, 1, -4334), (6, 3, -18452), (6, 8, 10270), (9, 1, -23490), (9, 3, 24768), (9, 8, -2718)]))
                (.leaf ([(4, 3, 11429), (4, 8, -4979), (6, 1, 11552), (6, 3, -14726), (6, 8, 6269), (9, 1, -3910), (9, 3, 5024), (9, 8, -5274)]))))
            (.node
              (.node
                (.leaf ([(4, 8, 5762), (6, 1, -15749), (6, 3, -4753), (6, 8, 5265), (9, 1, 4337), (9, 3, 7327), (9, 8, -14039)]))
                (.leaf ([(6, 1, 2350), (6, 3, 1600), (6, 8, -1042), (9, 1, 62), (9, 3, -1448), (9, 8, 2348)])))
              (.node
                (.leaf ([(6, 3, 2584), (6, 8, -1133), (9, 1, 1385), (9, 3, -1498), (9, 8, 1270)]))
                (.leaf ([(6, 8, 962), (9, 1, -94), (9, 3, 768), (9, 8, -242)])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(9, 1, 1168), (9, 3, -101), (9, 8, -297)]))
              (.node
                (.leaf ([(9, 3, 1458), (9, 8, -88)]))
                (.leaf ([(9, 8, 983)]))))
            (.node
              (.leaf ([(4, 4, 12311), (4, 6, -4927), (4, 9, -9770), (6, 4, -4927), (6, 6, -8688), (6, 9, 11538), (9, 4, -9770), (9, 6, 11538), (9, 9, -5697)]))
              (.node
                (.leaf ([(4, 6, 12150), (4, 9, -9103), (6, 4, -10675), (6, 6, 248), (6, 9, 4802), (9, 4, 10361), (9, 6, -4874), (9, 9, -3325)]))
                (.leaf ([(4, 9, 8803), (6, 4, 3261), (6, 6, 413), (6, 9, 1361), (9, 4, 5911), (9, 6, 2755), (9, 9, -31419)])))))
          (.node
            (.node
              (.leaf ([(6, 4, 4798), (6, 6, 898), (6, 9, -2583), (9, 4, -4016), (9, 6, -556), (9, 9, 5534)]))
              (.node
                (.leaf ([(6, 6, 945), (6, 9, -452), (9, 4, -23), (9, 6, -450), (9, 9, 2727)]))
                (.leaf ([(6, 9, 1259), (9, 4, 349), (9, 6, 642), (9, 9, -3057)]))))
            (.node
              (.leaf ([(9, 4, 1350), (9, 6, 10), (9, 9, -2068)]))
              (.node
                (.leaf ([(9, 6, 1050), (9, 9, -1395)]))
                (.leaf ([(9, 9, 3552)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(4, 5, 748), (6, 5, 31), (9, 5, 59)]))
              (.node
                (.leaf ([(6, 5, 737), (9, 5, 79)]))
                (.leaf ([(9, 5, 785)]))))
            (.node
              (.leaf ([(5, 0, 791), (5, 2, 56), (5, 7, 76)]))
              (.node
                (.leaf ([(5, 2, 746), (5, 7, 25)]))
                (.leaf ([(5, 7, 733)])))))
          (.node
            (.node
              (.leaf ([(5, 1, 738), (5, 3, 81), (5, 8, 31)]))
              (.node
                (.leaf ([(5, 3, 787), (5, 8, 53)]))
                (.leaf ([(5, 8, 746)]))))
            (.node
              (.node
                (.leaf ([(5, 4, 748), (5, 6, 31), (5, 9, 59)]))
                (.leaf ([(5, 6, 737), (5, 9, 79)])))
              (.node
                (.leaf ([(5, 9, 785)]))
                (.leaf ([(5, 5, 723)])))))))))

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
theorem so3RowErr_eq_0 : so3RowErr 0 = 60700313163944807856013510214650 := by decide
theorem so3RowErr_eq_1 : so3RowErr 1 = 130260297717380214009597748108960 := by decide
theorem so3RowErr_eq_2 : so3RowErr 2 = 56365872144743572061093516896806 := by decide
theorem so3RowErr_eq_3 : so3RowErr 3 = 58969157758849594282460571077000 := by decide
theorem so3RowErr_eq_4 : so3RowErr 4 = 81548274922620046699936886679776 := by decide
theorem so3RowErr_eq_5 : so3RowErr 5 = 120104639651465017696249382978726 := by decide
theorem so3RowErr_eq_6 : so3RowErr 6 = 110473775776776961346458893782810 := by decide
theorem so3RowErr_eq_7 : so3RowErr 7 = 74891208119687215098959491604250 := by decide
theorem so3RowErr_eq_8 : so3RowErr 8 = 103613006996374113285906835000480 := by decide
theorem so3RowErr_eq_9 : so3RowErr 9 = 75251760285544877270474168189500 := by decide

theorem so3SOSErrTotal_le : so3SOSErrTotal ≤ 2000000000000000000000000000000000 := by
  simp only [so3SOSErrTotal, fin10Tree, BTree.sumInt, so3RowErr_eq_0, so3RowErr_eq_1, so3RowErr_eq_2, so3RowErr_eq_3, so3RowErr_eq_4, so3RowErr_eq_5, so3RowErr_eq_6, so3RowErr_eq_7, so3RowErr_eq_8, so3RowErr_eq_9]
  decide

end Synora
