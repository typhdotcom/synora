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
          (.leaf ([(0, 0, 70770), (0, 2, -49643), (2, 0, -49643), (2, 2, 49272)]))
          (.leaf ([(0, 2, 1630), (2, 0, 1060), (2, 2, 16)])))
        (.node
          (.leaf ([(2, 0, 1238), (2, 2, 7)]))
          (.leaf ([(2, 2, 886)]))))
      (.node
        (.node
          (.leaf ([(0, 1, 67366), (0, 3, -51144), (2, 1, -51145), (2, 3, 56316)]))
          (.leaf ([(0, 3, 15422), (2, 1, 15300), (2, 3, -36647)])))
        (.node
          (.leaf ([(2, 1, 1422), (2, 3, -3160)]))
          (.leaf ([(2, 3, 3709)])))))
    (.node
      (.node
        (.node
          (.leaf ([(1, 0, 67366), (1, 2, -51145), (3, 0, -51144), (3, 2, 56316)]))
          (.leaf ([(1, 2, 15365), (3, 0, 15356), (3, 2, -36782)])))
        (.node
          (.leaf ([(3, 0, 1427), (3, 2, -244)]))
          (.leaf ([(3, 2, 3709)]))))
      (.node
        (.node
          (.leaf ([(1, 1, 49280), (1, 3, -49635), (3, 1, -49635), (3, 3, 70759)]))
          (.leaf ([(1, 3, 1872), (3, 1, 1376), (3, 3, -626)])))
        (.node
          (.leaf ([(3, 1, 1269), (3, 3, -245)]))
          (.leaf ([(3, 3, 1080)]))))))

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
              (.leaf ([(0, 0, 26447), (0, 2, -8059), (0, 7, -21827), (2, 0, -8059), (2, 2, -393), (2, 7, 13797), (7, 0, -21827), (7, 2, 13797), (7, 7, -6424)]))
              (.node
                (.leaf ([(0, 2, 12001), (0, 7, -10192), (2, 0, -4349), (2, 2, -4214), (2, 7, 3259), (7, 0, 1122), (7, 2, -2369), (7, 7, 11484)]))
                (.leaf ([(0, 7, 3672), (2, 0, -8403), (2, 2, 5178), (2, 7, 623), (7, 0, 9273), (7, 2, -2252), (7, 7, -13579)]))))
            (.node
              (.leaf ([(2, 0, 7382), (2, 2, -3439), (2, 7, -1222), (7, 0, -5351), (7, 2, 1339), (7, 7, 9978)]))
              (.node
                (.leaf ([(2, 2, 894), (2, 7, 103), (7, 0, 302), (7, 2, 79), (7, 7, -642)]))
                (.leaf ([(2, 7, 853), (7, 0, -155), (7, 2, 108), (7, 7, 11)])))))
          (.node
            (.node
              (.leaf ([(7, 0, 1161), (7, 2, -194), (7, 7, -240)]))
              (.node
                (.leaf ([(7, 2, 842), (7, 7, -19)]))
                (.leaf ([(7, 7, 1273)]))))
            (.node
              (.leaf ([(0, 1, 13721), (0, 3, -9333), (0, 8, -12128), (2, 1, -9863), (2, 3, -4233), (2, 8, 11780), (7, 1, -8682), (7, 3, 9854), (7, 8, -807)]))
              (.node
                (.leaf ([(0, 3, 31777), (0, 8, -9562), (2, 1, -2798), (2, 3, -7244), (2, 8, 663), (7, 1, -1929), (7, 3, -1136), (7, 8, -139)]))
                (.leaf ([(0, 8, 5600), (2, 1, 8712), (2, 3, -13509), (2, 8, 4610), (7, 1, -3480), (7, 3, 9029), (7, 8, -13045)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(2, 1, 1787), (2, 3, -3510), (2, 8, 1345), (7, 1, -1299), (7, 3, 2394), (7, 8, -3154)]))
              (.node
                (.leaf ([(2, 3, 2163), (2, 8, -799), (7, 1, 910), (7, 3, -1178), (7, 8, 1592)]))
                (.leaf ([(2, 8, 1118), (7, 1, -262), (7, 3, 472), (7, 8, -206)]))))
            (.node
              (.leaf ([(7, 1, 824), (7, 3, -57), (7, 8, 162)]))
              (.node
                (.leaf ([(7, 3, 1008), (7, 8, -219)]))
                (.leaf ([(7, 8, 868)])))))
          (.node
            (.node
              (.leaf ([(0, 4, 19538), (0, 6, -2077), (0, 9, -27914), (2, 4, -9447), (2, 6, -7057), (2, 9, 19094), (7, 4, -8081), (7, 6, 7999), (7, 9, 221)]))
              (.node
                (.leaf ([(0, 6, 18621), (0, 9, -13003), (2, 4, 6956), (2, 6, -5265), (2, 9, 2362), (7, 4, 914), (7, 6, -4698), (7, 9, 4901)]))
                (.leaf ([(0, 9, 6723), (2, 4, -5954), (2, 6, -2983), (2, 9, 2727), (7, 4, 4717), (7, 6, 4268), (7, 9, -16994)]))))
            (.node
              (.node
                (.leaf ([(2, 4, 2716), (2, 6, 1624), (2, 9, -1613), (7, 4, -883), (7, 6, -1636), (7, 9, 5871)]))
                (.leaf ([(2, 6, 967), (2, 9, 53), (7, 4, -255), (7, 6, -121), (7, 9, 973)])))
              (.node
                (.leaf ([(2, 9, 1231), (7, 4, -5), (7, 6, 302), (7, 9, -500)]))
                (.leaf ([(7, 4, 873), (7, 6, 125), (7, 9, -559)])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(7, 6, 828), (7, 9, -427)]))
              (.node
                (.leaf ([(7, 9, 1410)]))
                (.leaf ([(0, 5, 804), (2, 5, 84), (7, 5, 102)]))))
            (.node
              (.leaf ([(2, 5, 758), (7, 5, 48)]))
              (.node
                (.leaf ([(7, 5, 745)]))
                (.leaf ([(1, 0, 13721), (1, 2, -9863), (1, 7, -8682), (3, 0, -9333), (3, 2, -4233), (3, 7, 9854), (8, 0, -12128), (8, 2, 11780), (8, 7, -807)])))))
          (.node
            (.node
              (.leaf ([(1, 2, 9323), (1, 7, -2921), (3, 0, -9538), (3, 2, -11121), (3, 7, 9236), (8, 0, 8103), (8, 2, 4366), (8, 7, -12753)]))
              (.node
                (.leaf ([(1, 7, 3249), (3, 0, -27443), (3, 2, 10777), (3, 7, -2029), (8, 0, 6966), (8, 2, -2256), (8, 7, 4351)]))
                (.leaf ([(3, 0, 12873), (3, 2, -3147), (3, 7, -286), (8, 0, -2751), (8, 2, 62), (8, 7, -516)]))))
            (.node
              (.leaf ([(3, 2, 1490), (3, 7, -669), (8, 0, 5), (8, 2, -306), (8, 7, 939)]))
              (.node
                (.leaf ([(3, 7, 1099), (8, 0, -64), (8, 2, 420), (8, 7, -251)]))
                (.leaf ([(8, 0, 1022), (8, 2, 9), (8, 7, -136)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(8, 2, 979), (8, 7, -49)]))
              (.node
                (.leaf ([(8, 7, 868)]))
                (.leaf ([(1, 1, 10380), (1, 3, -10027), (1, 8, -4549), (3, 1, -10027), (3, 3, -12862), (3, 8, 15056), (8, 1, -4549), (8, 3, 15056), (8, 8, -13304)]))))
            (.node
              (.leaf ([(1, 3, 15827), (1, 8, -8151), (3, 1, -615), (3, 3, -19784), (3, 8, 9811), (8, 1, -746), (8, 3, 6975), (8, 8, 994)]))
              (.node
                (.leaf ([(1, 8, 1694), (3, 1, -9931), (3, 3, 15136), (3, 8, -5565), (8, 1, 5720), (8, 3, -7403), (8, 8, -116)]))
                (.leaf ([(3, 1, 12308), (3, 3, -14216), (3, 8, 4969), (8, 1, -5903), (8, 3, 6992), (8, 8, 1234)])))))
          (.node
            (.node
              (.leaf ([(3, 3, 2332), (3, 8, -1179), (8, 1, 702), (8, 3, -985), (8, 8, 474)]))
              (.node
                (.leaf ([(3, 8, 1316), (8, 1, -59), (8, 3, 646), (8, 8, -194)]))
                (.leaf ([(8, 1, 829), (8, 3, 184), (8, 8, 59)]))))
            (.node
              (.node
                (.leaf ([(8, 3, 1136), (8, 8, -109)]))
                (.leaf ([(8, 8, 813)])))
              (.node
                (.leaf ([(1, 4, 14269), (1, 6, -5040), (1, 9, -23273), (3, 4, -9785), (3, 6, -19993), (3, 9, 25573), (8, 4, -815), (8, 6, 12593), (8, 9, -5051)]))
                (.leaf ([(1, 6, 20828), (1, 9, -6913), (3, 4, 6735), (3, 6, -6119), (3, 9, -1969), (8, 4, -7450), (8, 6, -405), (8, 9, 7880)]))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(1, 9, 2088), (3, 4, 3931), (3, 6, -4100), (3, 9, 2047), (8, 4, 27), (8, 6, 2402), (8, 9, -4545)]))
              (.node
                (.leaf ([(3, 4, 7239), (3, 6, -11701), (3, 9, 5844), (8, 4, -733), (8, 6, 6138), (8, 9, -9929)]))
                (.leaf ([(3, 6, 1704), (3, 9, -748), (8, 4, 102), (8, 6, -646), (8, 9, 1052)]))))
            (.node
              (.leaf ([(3, 9, 1647), (8, 4, 58), (8, 6, 465), (8, 9, -199)]))
              (.node
                (.leaf ([(8, 4, 787), (8, 6, 114), (8, 9, -81)]))
                (.leaf ([(8, 6, 858), (8, 9, -188)])))))
          (.node
            (.node
              (.leaf ([(8, 9, 958)]))
              (.node
                (.leaf ([(1, 5, 753), (3, 5, 109), (8, 5, 60)]))
                (.leaf ([(3, 5, 796), (8, 5, 77)]))))
            (.node
              (.leaf ([(8, 5, 757)]))
              (.node
                (.leaf ([(4, 0, 19538), (4, 2, -9447), (4, 7, -8081), (6, 0, -2077), (6, 2, -7057), (6, 7, 7999), (9, 0, -27914), (9, 2, 19094), (9, 7, 221)]))
                (.leaf ([(4, 2, 9550), (4, 7, -2526), (6, 0, 13562), (6, 2, -1513), (6, 7, -6547), (9, 0, -13662), (9, 2, -439), (9, 7, 15835)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(4, 7, 4279), (6, 0, 11984), (6, 2, -5699), (6, 7, 206), (9, 0, -3432), (9, 2, 3579), (9, 7, -9721)]))
              (.node
                (.leaf ([(6, 0, 4381), (6, 2, -2106), (6, 7, -262), (9, 0, -3589), (9, 2, 1604), (9, 7, -1592)]))
                (.leaf ([(6, 2, 996), (6, 7, -56), (9, 0, 626), (9, 2, -24), (9, 7, 571)]))))
            (.node
              (.leaf ([(6, 7, 885), (9, 0, 147), (9, 2, 403), (9, 7, -633)]))
              (.node
                (.leaf ([(9, 0, 1601), (9, 2, -233), (9, 7, -622)]))
                (.leaf ([(9, 2, 1156), (9, 7, -326)])))))
          (.node
            (.node
              (.leaf ([(9, 7, 1410)]))
              (.node
                (.leaf ([(4, 1, 14269), (4, 3, -9785), (4, 8, -815), (6, 1, -5040), (6, 3, -19993), (6, 8, 12593), (9, 1, -23273), (9, 3, 25573), (9, 8, -5051)]))
                (.leaf ([(4, 3, 10640), (4, 8, -5204), (6, 1, 13183), (6, 3, -13349), (6, 8, 4807), (9, 1, -3604), (9, 3, 3486), (9, 8, -3447)]))))
            (.node
              (.node
                (.leaf ([(4, 8, 5440), (6, 1, -15913), (6, 3, -2801), (6, 8, 4348), (9, 1, 6030), (9, 3, 5257), (9, 8, -12768)]))
                (.leaf ([(6, 1, 2607), (6, 3, 1512), (6, 8, -1006), (9, 1, -198), (9, 3, -1266), (9, 8, 2449)])))
              (.node
                (.leaf ([(6, 3, 2397), (6, 8, -1010), (9, 1, 1178), (9, 3, -1177), (9, 8, 1210)]))
                (.leaf ([(6, 8, 974), (9, 1, -88), (9, 3, 776), (9, 8, -234)])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf ([(9, 1, 1168), (9, 3, -44), (9, 8, -304)]))
              (.node
                (.leaf ([(9, 3, 1451), (9, 8, -82)]))
                (.leaf ([(9, 8, 958)]))))
            (.node
              (.leaf ([(4, 4, 12812), (4, 6, -5892), (4, 9, -9630), (6, 4, -5892), (6, 6, -9551), (6, 9, 12615), (9, 4, -9630), (9, 6, 12615), (9, 9, -6936)]))
              (.node
                (.leaf ([(4, 6, 12227), (4, 9, -9706), (6, 4, -11912), (6, 6, 175), (6, 9, 5173), (9, 4, 11321), (9, 6, -4990), (9, 9, -3087)]))
                (.leaf ([(4, 9, 9106), (6, 4, 2505), (6, 6, 1534), (6, 9, 582), (9, 4, 6819), (9, 6, 1645), (9, 9, -31565)])))))
          (.node
            (.node
              (.leaf ([(6, 4, 1155), (6, 6, 321), (6, 9, -739), (9, 4, -777), (9, 6, -271), (9, 9, 3955)]))
              (.node
                (.leaf ([(6, 6, 879), (6, 9, -234), (9, 4, 100), (9, 6, -242), (9, 9, 1363)]))
                (.leaf ([(6, 9, 1191), (9, 4, 279), (9, 6, 546), (9, 9, -2501)]))))
            (.node
              (.leaf ([(9, 4, 1329), (9, 6, 21), (9, 9, -2758)]))
              (.node
                (.leaf ([(9, 6, 1039), (9, 9, -1151)]))
                (.leaf ([(9, 9, 3194)]))))))
        (.node
          (.node
            (.node
              (.leaf ([(4, 5, 763), (6, 5, 59), (9, 5, 89)]))
              (.node
                (.leaf ([(6, 5, 751), (9, 5, 102)]))
                (.leaf ([(9, 5, 792)]))))
            (.node
              (.leaf ([(5, 0, 804), (5, 2, 84), (5, 7, 102)]))
              (.node
                (.leaf ([(5, 2, 758), (5, 7, 48)]))
                (.leaf ([(5, 7, 745)])))))
          (.node
            (.node
              (.leaf ([(5, 1, 753), (5, 3, 109), (5, 8, 60)]))
              (.node
                (.leaf ([(5, 3, 796), (5, 8, 77)]))
                (.leaf ([(5, 8, 757)]))))
            (.node
              (.node
                (.leaf ([(5, 4, 763), (5, 6, 59), (5, 9, 89)]))
                (.leaf ([(5, 6, 751), (5, 9, 102)])))
              (.node
                (.leaf ([(5, 9, 792)]))
                (.leaf ([(5, 5, 738)])))))))))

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
theorem so3RowErr_eq_0 : so3RowErr 0 = 50184850449402534652812529678150 := by decide
theorem so3RowErr_eq_1 : so3RowErr 1 = 119030528997902011056955926969440 := by decide
theorem so3RowErr_eq_2 : so3RowErr 2 = 114858158473273602470229213810790 := by decide
theorem so3RowErr_eq_3 : so3RowErr 3 = 96742434522973984637508558275132 := by decide
theorem so3RowErr_eq_4 : so3RowErr 4 = 80477397365784251097027525709926 := by decide
theorem so3RowErr_eq_5 : so3RowErr 5 = 35019044230112122124240562013594 := by decide
theorem so3RowErr_eq_6 : so3RowErr 6 = 101700459394361140709401954086630 := by decide
theorem so3RowErr_eq_7 : so3RowErr 7 = 93976990958375598438304682152224 := by decide
theorem so3RowErr_eq_8 : so3RowErr 8 = 147718359980646769146132226290790 := by decide
theorem so3RowErr_eq_9 : so3RowErr 9 = 105341176335824580526734354111482 := by decide

theorem so3SOSErrTotal_le : so3SOSErrTotal ≤ 2000000000000000000000000000000000 := by
  simp only [so3SOSErrTotal, fin10Tree, BTree.sumInt, so3RowErr_eq_0, so3RowErr_eq_1, so3RowErr_eq_2, so3RowErr_eq_3, so3RowErr_eq_4, so3RowErr_eq_5, so3RowErr_eq_6, so3RowErr_eq_7, so3RowErr_eq_8, so3RowErr_eq_9]
  decide

end Synora
