module

/-!
# Core Computable Checker for the `SO(9)₂` `V₅` Level-32 (`k = 16`) Certificate

Pure `Nat` shifted-matrix evaluator and BSP tree checker shared across parallel certificate shards.
-/

@[expose] public section

namespace Synora.SO9Cert

def SC : Nat := 1000000000000
def SC2 : Nat := 1000000000000000000000000
def UScale : Nat := 1000000
def BScale : Nat := 100000
def BMult : Nat := 10000000
def TargetNum : Nat := 24998
def TargetDen : Nat := 100000

structure V5 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  deriving DecidableEq

structure B5 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool

structure Sym5 where
  m00 : Nat
  m01 : Nat
  m02 : Nat
  m03 : Nat
  m04 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m22 : Nat
  m23 : Nat
  m24 : Nat
  m33 : Nat
  m34 : Nat
  m44 : Nat

def leB (a b : Nat) : Bool := decide (a ≤ b)
def ltB (a b : Nat) : Bool := decide (a < b)
def eqB (a b : Nat) : Bool := decide (a = b)
def nmax (a b : Nat) : Nat := if a ≤ b then b else a
def nmin (a b : Nat) : Nat := if a ≤ b then a else b
def cdiv (a b : Nat) : Nat := (a + b - 1) / b
def wOf : Nat → Nat | 0 => 2 | _ => 1

def V5.get (v : V5) : Nat → Nat
  | 0 => v.a0 | 1 => v.a1 | 2 => v.a2 | 3 => v.a3 | _ => v.a4

def V5.set (v : V5) (i x : Nat) : V5 :=
  match i with
  | 0 => ⟨x, v.a1, v.a2, v.a3, v.a4⟩
  | 1 => ⟨v.a0, x, v.a2, v.a3, v.a4⟩
  | 2 => ⟨v.a0, v.a1, x, v.a3, v.a4⟩
  | 3 => ⟨v.a0, v.a1, v.a2, x, v.a4⟩
  | _ => ⟨v.a0, v.a1, v.a2, v.a3, x⟩

def V5.beq (u v : V5) : Bool :=
  eqB u.a0 v.a0 && eqB u.a1 v.a1 && eqB u.a2 v.a2 && eqB u.a3 v.a3 && eqB u.a4 v.a4

def V5.sum (v : V5) : Nat := v.a0 + v.a1 + v.a2 + v.a3 + v.a4
def V5.max5 (v : V5) : Nat := nmax v.a0 (nmax v.a1 (nmax v.a2 (nmax v.a3 v.a4)))

def B5.get (b : B5) : Nat → Bool
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3 | _ => b.b4

def s5Shifted : Sym5 :=
  ⟨1333333333333, 1471404520791, 1471404520791, 1471404520791, 1471404520791, 1510696295413, 1115765451778, 666666666667, 373538252809, 373538252809, 666666666667, 1510696295413, 1666666666667, 666666666667, 1115765451778⟩

def m1Hi (i j : Nat) : Nat :=
  match i, j with
  | 0, 0 => 27777777779 | 0, 1 => 111111111113 | 0, 2 => 111111111113 | 0, 3 => 111111111113 | 0, 4 => 111111111113
  | 1, 0 => 111111111113 | 1, 1 => 260810706150 | 1, 2 => 13401639827 | 1, 3 => 111111111113 | 1, 4 => 392454320695
  | 2, 0 => 111111111113 | 2, 1 => 13401639827 | 2, 2 => 392454320695 | 2, 3 => 111111111113 | 2, 4 => 260810706150
  | 3, 0 => 111111111113 | 3, 1 => 111111111113 | 3, 2 => 111111111113 | 3, 3 => 444444444446 | 3, 4 => 111111111113
  | 4, 0 => 111111111113 | 4, 1 => 392454320695 | 4, 2 => 260810706150 | 4, 3 => 111111111113 | 4, 4 => 13401639827
  | _, _ => 0

def wdot (u v b : V5) : Nat :=
  b.a0 * u.a0 * v.a0 + b.a1 * u.a1 * v.a1 + b.a2 * u.a2 * v.a2 +
  b.a3 * u.a3 * v.a3 + b.a4 * u.a4 * v.a4

def wsum (u b : V5) : Nat :=
  b.a0 * u.a0 + b.a1 * u.a1 + b.a2 * u.a2 + b.a3 * u.a3 + b.a4 * u.a4

def sqDiff (x : Nat) : Nat := let d := if SC ≤ x then x - SC else SC - x; d * d

def qStepEntry (u v b : V5) (off pu pv : Nat) : Nat :=
  (wdot u v b + off - (pu + pv)) / SC2

def qStepMat (Q : Sym5) (b : V5) : Sym5 :=
  let r0 : V5 := ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩
  let r1 : V5 := ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩
  let r2 : V5 := ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩
  let r3 : V5 := ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩
  let r4 : V5 := ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩
  let off := SC2 * (b.sum + SC)
  let p0 := SC * wsum r0 b
  let p1 := SC * wsum r1 b
  let p2 := SC * wsum r2 b
  let p3 := SC * wsum r3 b
  let p4 := SC * wsum r4 b
  ⟨qStepEntry r0 r0 b off p0 p0, qStepEntry r0 r1 b off p0 p1, qStepEntry r0 r2 b off p0 p2, qStepEntry r0 r3 b off p0 p3, qStepEntry r0 r4 b off p0 p4,
   qStepEntry r1 r1 b off p1 p1, qStepEntry r1 r2 b off p1 p2, qStepEntry r1 r3 b off p1 p3, qStepEntry r1 r4 b off p1 p4,
   qStepEntry r2 r2 b off p2 p2, qStepEntry r2 r3 b off p2 p3, qStepEntry r2 r4 b off p2 p4,
   qStepEntry r3 r3 b off p3 p3, qStepEntry r3 r4 b off p3 p4,
   qStepEntry r4 r4 b off p4 p4⟩

def qStepErr (err : Nat) (b : V5) : Nat :=
  let bs := b.sum
  1 + cdiv (2 * err * bs + cdiv (err * err * bs) SC) SC

def qStep (Q : Sym5) (err : Nat) (b : V5) : Sym5 × Nat :=
  (qStepMat Q b, qStepErr err b)

def iterPair {α β : Type} (f : α → β → α × β) : Nat → α → β → α × β
  | 0, a, b => (a, b)
  | n + 1, a, b => let p := f a b; iterPair f n p.1 p.2

def qSteps (n : Nat) (Q : Sym5) (err : Nat) (b : V5) : Sym5 × Nat :=
  iterPair (fun Q e => qStep Q e b) n Q err

def insDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insDesc x ys

def sort5Desc (v : V5) : List Nat :=
  insDesc v.a0 (insDesc v.a1 (insDesc v.a2 (insDesc v.a3 [v.a4])))

def knapAux (cap : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | rem, x :: xs =>
    let take := nmin cap rem
    x * take + knapAux cap (rem - take) xs

def knapsackCap (v : V5) (cap : Nat) : Nat := knapAux cap UScale (sort5Desc v)
def stepsOfK : Nat → Nat | 2 => 0 | 4 => 1 | 8 => 2 | 16 => 3 | _ => 99
def validK (k : Nat) : Bool := eqB k 2 || eqB k 4 || eqB k 8 || eqB k 16

def powK (x : Nat) : Nat → Nat
  | 2 => x * x
  | 4 => let x2 := x * x; x2 * x2
  | 8 => let x2 := x * x; let x4 := x2 * x2; x4 * x4
  | 16 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; x8 * x8
  | k => x ^ k

def powKm1 (x : Nat) : Nat → Nat
  | 2 => x
  | 4 => x * x * x
  | 8 => let x2 := x * x; let x4 := x2 * x2; x4 * x2 * x
  | 16 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; x8 * x4 * x2 * x
  | k => x ^ (k - 1)

def checkVertex (a bSmall : V5) (k M_u : Nat) : Bool :=
  if validK k && leB a.a0 SC && leB a.a1 SC && leB a.a2 SC && leB a.a3 SC && leB a.a4 SC &&
     leB 1 bSmall.a0 && leB bSmall.a0 BScale && leB 1 bSmall.a1 && leB bSmall.a1 BScale &&
     leB 1 bSmall.a2 && leB bSmall.a2 BScale && leB 1 bSmall.a3 && leB bSmall.a3 BScale &&
     leB 1 bSmall.a4 && leB bSmall.a4 BScale then
    let bSc : V5 := ⟨bSmall.a0 * BMult, bSmall.a1 * BMult, bSmall.a2 * BMult, bSmall.a3 * BMult, bSmall.a4 * BMult⟩
    let p1 := qStep s5Shifted 1 a
    let p2 := qSteps (stepsOfK k) p1.1 p1.2 bSc
    let Q := p2.1
    let err := p2.2
    let bs := bSc.sum
    let errD := 1 + cdiv (2 * err * bs + cdiv (err * err * bs) SC) SC
    let diagRow (u : V5) : Nat :=
      (bSc.a0 * sqDiff u.a0 + bSc.a1 * sqDiff u.a1 + bSc.a2 * sqDiff u.a2 +
       bSc.a3 * sqDiff u.a3 + bSc.a4 * sqDiff u.a4) / SC2
    let d0 := diagRow ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩
    let d1 := diagRow ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩
    let d2 := diagRow ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩
    let d3 := diagRow ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩
    let d4 := diagRow ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩
    let dLo0 := d0 - errD; let dLo1 := d1 - errD; let dLo2 := d2 - errD; let dLo3 := d3 - errD; let dLo4 := d4 - errD
    let dHi0 := d0 + errD + 1; let dHi1 := d1 + errD + 1; let dHi2 := d2 + errD + 1; let dHi3 := d3 + errD + 1; let dHi4 := d4 + errD + 1
    let valLo := (bSmall.a0 * dLo0 + bSmall.a1 * dLo1 + bSmall.a2 * dLo2 + bSmall.a3 * dLo3 + bSmall.a4 * dLo4) / BScale
    let valHi := cdiv (bSmall.a0 * dHi0 + bSmall.a1 * dHi1 + bSmall.a2 * dHi2 + bSmall.a3 * dHi3 + bSmall.a4 * dHi4) BScale
    if ltB 0 valLo then
      let bm0 := powKm1 bSmall.a0 k; let bm1 := powKm1 bSmall.a1 k; let bm2 := powKm1 bSmall.a2 k
      let bm3 := powKm1 bSmall.a3 k; let bm4 := powKm1 bSmall.a4 k
      let sv := 2 * (bSmall.a0 * bm0) + bSmall.a1 * bm1 + bSmall.a2 * bm2 + bSmall.a3 * bm3 + bSmall.a4 * bm4
      let g0 := cdiv (sv * dHi0) (2 * bm0 * BScale)
      let g1 := cdiv (sv * dHi1) (bm1 * BScale)
      let g2 := cdiv (sv * dHi2) (bm2 * BScale)
      let g3 := cdiv (sv * dHi3) (bm3 * BScale)
      let g4 := cdiv (sv * dHi4) (bm4 * BScale)
      let gCap := cdiv (knapsackCap ⟨g0, g1, g2, g3, g4⟩ M_u) UScale
      let kk := powK k k
      let bk := powK BScale k
      leB (powK ((k - 1) * valLo + gCap) k * bk * TargetDen) (kk * powKm1 valLo k * sv * SC * TargetNum) &&
      leB (powK ((k - 1) * valHi + gCap) k * bk * TargetDen) (kk * powKm1 valHi k * sv * SC * TargetNum)
    else false
  else false

def insPairDesc (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: qs => if q.1 ≤ p.1 then p :: q :: qs else q :: insPairDesc p qs

def k1Go (lo hi : V5) : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | rem, (c, i) :: rest =>
    let take := nmin (hi.get i - lo.get i) rem
    c * take + k1Go lo hi (rem - take) rest

def k1ColMax (lo hi : V5) (j : Nat) : Nat :=
  let ps := insPairDesc (m1Hi 0 j, 0) (insPairDesc (m1Hi 1 j, 1)
              (insPairDesc (m1Hi 2 j, 2) (insPairDesc (m1Hi 3 j, 3) [(m1Hi 4 j, 4)])))
  let base := m1Hi 0 j * lo.a0 + m1Hi 1 j * lo.a1 + m1Hi 2 j * lo.a2 + m1Hi 3 j * lo.a3 + m1Hi 4 j * lo.a4
  cdiv (base + k1Go lo hi (UScale - lo.sum) ps) UScale

def checkK1 (lo hi : V5) : Bool :=
  if ltB UScale lo.sum then true
  else
    let g : V5 := ⟨k1ColMax lo hi 0, k1ColMax lo hi 1, k1ColMax lo hi 2, k1ColMax lo hi 3, k1ColMax lo hi 4⟩
    leB (knapsackCap g hi.max5 * TargetDen) (UScale * SC * TargetNum)

def tightenStep (lo hi : V5) : Option (V5 × V5) :=
  let lo4 := nmax lo.a4 (nmax lo.a1 lo.a2)
  let hi1 := nmin hi.a1 hi.a4
  let hi2 := nmin hi.a2 hi.a4
  let lo' : V5 := ⟨lo.a0, lo.a1, lo.a2, lo.a3, lo4⟩
  let hi' : V5 := ⟨hi.a0, hi1, hi2, hi.a3, hi.a4⟩
  if leB lo'.a0 hi'.a0 && leB lo'.a1 hi'.a1 && leB lo'.a2 hi'.a2 && leB lo'.a3 hi'.a3 && leB lo'.a4 hi'.a4 &&
     leB lo'.sum UScale && leB UScale hi'.sum then
    let sLo := lo'.sum; let sHi := hi'.sum
    let lo'' : V5 := ⟨nmax lo'.a0 (UScale - (sHi - hi'.a0)), nmax lo'.a1 (UScale - (sHi - hi'.a1)),
                      nmax lo'.a2 (UScale - (sHi - hi'.a2)), nmax lo'.a3 (UScale - (sHi - hi'.a3)),
                      nmax lo'.a4 (UScale - (sHi - hi'.a4))⟩
    let hi'' : V5 := ⟨nmin hi'.a0 (UScale - (sLo - lo'.a0)), nmin hi'.a1 (UScale - (sLo - lo'.a1)),
                      nmin hi'.a2 (UScale - (sLo - lo'.a2)), nmin hi'.a3 (UScale - (sLo - lo'.a3)),
                      nmin hi'.a4 (UScale - (sLo - lo'.a4))⟩
    if leB lo''.a0 hi''.a0 && leB lo''.a1 hi''.a1 && leB lo''.a2 hi''.a2 && leB lo''.a3 hi''.a3 && leB lo''.a4 hi''.a4
    then some (lo'', hi'') else none
  else none

def tightenN : Nat → V5 → V5 → Option (V5 × V5)
  | 0, lo, hi => some (lo, hi)
  | n + 1, lo, hi => match tightenStep lo hi with | none => none | some (l, h) => tightenN n l h

def tightenBox (lo hi : V5) : Option (V5 × V5) := tightenN 5 lo hi

def activeList (act : B5) : List Nat :=
  (if act.b0 then [0] else []) ++ (if act.b1 then [1] else []) ++
  (if act.b2 then [2] else []) ++ (if act.b3 then [3] else []) ++ (if act.b4 then [4] else [])

def sumList (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => f i + sumList f rest

def memV5 (v : V5) : List V5 → Bool
  | [] => false
  | x :: xs => if V5.beq v x then true else memV5 v xs

def addUniq (v : V5) (acc : List V5) : List V5 :=
  if memV5 v acc then acc else v :: acc

def filterBranch (loA hiA : V5) (N : Nat → Nat) (j R_rem : Nat) : List Nat → List Nat
  | [] => []
  | i :: rest =>
    let tl := filterBranch loA hiA N j R_rem rest
    if !(eqB i j) && ltB (loA.get i) (hiA.get i) && leB (N i * (hiA.get i - loA.get i)) R_rem
    then i :: tl else tl

def enumBits (loA hiA : V5) (active : List Nat) (N : Nat → Nat) (RHS j : Nat) :
    List Nat → V5 → List V5 → List V5
  | [], cur, acc =>
    let used := sumList (fun i => if eqB i j then 0 else N i * cur.get i) active
    if leB used RHS then
      let remJ := RHS - used
      if leB (N j * loA.get j) remJ && leB remJ (N j * hiA.get j) then
        let xj := nmin (hiA.get j) (cdiv remJ (N j))
        addUniq (cur.set j xj) acc
      else acc
    else acc
  | bi :: rest, cur, acc =>
    let acc1 := enumBits loA hiA active N RHS j rest cur acc
    enumBits loA hiA active N RHS j rest (cur.set bi (hiA.get bi)) acc1

def cutLoop (loA hiA : V5) (active : List Nat) (N : Nat → Nat) (RHS R_rem : Nat) (v0 : V5) :
    List Nat → List V5 → List V5
  | [], acc => acc
  | j :: rest, acc =>
    let acc' := if eqB (N j) 0 then acc else enumBits loA hiA active N RHS j (filterBranch loA hiA N j R_rem active) v0 acc
    cutLoop loA hiA active N RHS R_rem v0 rest acc'

def cutVerts (loA hiA : V5) (act : B5) (cSmall : V5) (k R_act_u : Nat) : List V5 :=
  let active := activeList act
  let Bk := powK BScale k
  let bu := k * BScale * UScale
  let cm0 := powKm1 cSmall.a0 k; let cm1 := powKm1 cSmall.a1 k; let cm2 := powKm1 cSmall.a2 k
  let cm3 := powKm1 cSmall.a3 k; let cm4 := powKm1 cSmall.a4 k
  let nv : V5 := ⟨2 * cm0 * bu, cm1 * bu, cm2 * bu, cm3 * bu, cm4 * bu⟩
  let ckV : V5 := ⟨2 * (cSmall.a0 * cm0), cSmall.a1 * cm1, cSmall.a2 * cm2, cSmall.a3 * cm3, cSmall.a4 * cm4⟩
  let N (i : Nat) : Nat := nv.get i
  let RHS := (R_act_u * Bk + (k - 1) * UScale * sumList (fun i => ckV.get i) active) * SC
  if leB (sumList (fun i => N i * hiA.get i) active) RHS then [hiA]
  else if ltB RHS (sumList (fun i => N i * loA.get i) active) then []
  else
    let R_rem := RHS - sumList (fun i => N i * loA.get i) active
    let v0 : V5 := ⟨if act.b0 then loA.a0 else hiA.a0, if act.b1 then loA.a1 else hiA.a1,
                    if act.b2 then loA.a2 else hiA.a2, if act.b3 then loA.a3 else hiA.a3,
                    if act.b4 then loA.a4 else hiA.a4⟩
    cutLoop loA hiA active N RHS R_rem v0 active []

def checkZipVerts (k M_u : Nat) : List V5 → List V5 → Bool
  | [], [] => true
  | v :: vs, b :: bs => checkVertex v b k M_u && checkZipVerts k M_u vs bs
  | _, _ => false

inductive LeafCert where
  | k1 : LeafCert
  | hi (k : Nat) (hiA b : V5) : LeafCert
  | cut (k : Nat) (loA hiA : V5) (act : B5) (cSmall : V5) (bs : List V5) : LeafCert

def checkABounds (loU hiU loA hiA : V5) (k : Nat) : Bool :=
  let scK := powK SC k
  let chk (i : Nat) : Bool :=
    leB (loA.get i) (hiA.get i) && leB (hiA.get i) SC &&
    leB (wOf i * powK (loA.get i) k * UScale) (loU.get i * scK) &&
    leB (hiU.get i * scK) (wOf i * powK (hiA.get i) k * UScale)
  chk 0 && chk 1 && chk 2 && chk 3 && chk 4

def checkLeaf (loU hiU : V5) : LeafCert → Bool
  | .k1 => checkK1 loU hiU
  | .hi k hiA b =>
    let scK := powK SC k
    let chk (i : Nat) : Bool := leB (hiA.get i) SC && leB (hiU.get i * scK) (wOf i * powK (hiA.get i) k * UScale)
    chk 0 && chk 1 && chk 2 && chk 3 && chk 4 && checkVertex hiA b k hiU.max5
  | .cut k loA hiA act cSmall bs =>
    let frozenLo := (if act.b0 then 0 else loU.a0) + (if act.b1 then 0 else loU.a1) +
                    (if act.b2 then 0 else loU.a2) + (if act.b3 then 0 else loU.a3) +
                    (if act.b4 then 0 else loU.a4)
    leB cSmall.a0 BScale && leB cSmall.a1 BScale && leB cSmall.a2 BScale &&
    leB cSmall.a3 BScale && leB cSmall.a4 BScale && leB frozenLo UScale &&
    checkABounds loU hiU loA hiA k &&
    checkZipVerts k hiU.max5 (cutVerts loA hiA act cSmall k (UScale - frozenLo)) bs

inductive SO9Tree where
  | empty : SO9Tree
  | leaf (c : LeafCert) : SO9Tree
  | split (axis mid : Nat) (left right : SO9Tree) : SO9Tree

def checkTree (lo hi : V5) (t : SO9Tree) : Bool :=
  match tightenBox lo hi with
  | none => true
  | some (lo', hi') =>
    match t with
    | .empty => false
    | .leaf c => checkLeaf lo' hi' c
    | .split axis mid l r =>
      let lHi := hi'.set axis (nmin (hi'.get axis) mid)
      let rLo := lo'.set axis (nmax (lo'.get axis) mid)
      checkTree lo' lHi l && checkTree rLo hi' r

theorem checkTree_split {lo hi lo' hi' : V5} {axis mid : Nat} {l r : SO9Tree}
    (ht : tightenBox lo hi = some (lo', hi'))
    (hl : checkTree lo' (hi'.set axis (nmin (hi'.get axis) mid)) l = true)
    (hr : checkTree (lo'.set axis (nmax (lo'.get axis) mid)) hi' r = true) :
    checkTree lo hi (.split axis mid l r) = true := by
  simp [checkTree, ht, hl, hr]

theorem checkTree_empty {lo hi : V5} {t : SO9Tree} (ht : tightenBox lo hi = none) :
    checkTree lo hi t = true := by
  simp [checkTree, ht]

theorem checkTree_of_tighten_eq {lo hi lo' hi' : V5} {t : SO9Tree}
    (ht1 : tightenBox lo hi = some (lo', hi'))
    (ht2 : tightenBox lo' hi' = some (lo', hi'))
    (h : checkTree lo' hi' t = true) :
    checkTree lo hi t = true := by
  rw [checkTree, ht1]
  rw [checkTree, ht2] at h
  exact h

end Synora.SO9Cert
