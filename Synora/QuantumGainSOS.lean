module

public import Synora.QuantumGainLadder
public import Synora.QuantumGainSOSData

/-!
# Certified Level-6 Memoryless ALT Bounds via Integer Cholesky SOS

Connects the kernel-verified integer Cholesky SOS tables in `Synora/QuantumGainSOSData.lean`
to exact bounds on `ladderConst` for `cliffU` and `so3_5_S`:

1. **`cliffU` bounds:**
   - `cliffU_ladderConst_3_le`: `ladderConst cliffU 3 ≤ 548 / 1000` (16-form SOS certificate).
   - `cliffU_ladderConst_2_ge`: `17273 / 31250 ≤ ladderConst cliffU 2` (rational witness `(9/10, 1/10)`).
   - `cliffU_ladderConst_3_ge`: `690896 / 1265625 ≤ ladderConst cliffU 3` (rational witness `(8/9, 1/9)`).
2. **`SO(3)₅` cubic roots and level-6 bound:**
   - `so3_5_s_bounds`: purely algebraic brackets `|s_k - q_k| ≤ 5 / 10^7` from the cubic
     `t³ + t² - 2t - 1 = 0` satisfied by `2 cos(2kπ/7)` (no `π` approximation needed).
   - `so3_5_ladderConst_3_le`: `ladderConst so3_5_S 3 ≤ 444 / 1000`.
   - `so3_5_ladderConst_3_lt_four_ninths`: `ladderConst so3_5_S 3 < 4 / 9`.
-/

@[expose] public section

open Matrix Anamnesis
open scoped ComplexOrder MatrixOrder

namespace Synora

/-! ### Balanced-Tree and List Real Summation Helpers -/

section TreeSumHelpers

/-- Real-valued sum over a balanced binary tree. -/
def BTree.sumReal {α : Type} (f : α → ℝ) : BTree α → ℝ
  | .leaf a => f a
  | .node l r => l.sumReal f + r.sumReal f

/-- Real-valued sum over a list. -/
def listSumReal {α : Type} (f : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: t => f a + listSumReal f t

theorem BTree.sumInt_cast {α : Type} (f : α → Int) (t : BTree α) :
    ((t.sumInt f : Int) : ℝ) = t.sumReal (fun a => (f a : ℝ)) := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.sumInt, BTree.sumReal, ihl, ihr]

theorem listSumInt_cast {α : Type} (f : α → Int) (l : List α) :
    ((listSumInt f l : Int) : ℝ) = listSumReal (fun a => (f a : ℝ)) l := by
  induction l with
  | nil => simp [listSumInt, listSumReal]
  | cons a t ih => simp [listSumInt, listSumReal, ih]

theorem BTree.sumReal_congr {α : Type} {f g : α → ℝ} (t : BTree α) (h : ∀ a, f a = g a) :
    t.sumReal f = t.sumReal g := by
  induction t with
  | leaf a => exact h a
  | node l r ihl ihr => simp [BTree.sumReal, ihl, ihr]

theorem BTree.sumReal_nonneg {α : Type} {f : α → ℝ} (t : BTree α) (h : ∀ a, 0 ≤ f a) :
    0 ≤ t.sumReal f := by
  induction t with
  | leaf a => exact h a
  | node l r ihl ihr => exact add_nonneg ihl ihr

theorem BTree.sumReal_add {α : Type} (f g : α → ℝ) (t : BTree α) :
    t.sumReal (fun a => f a + g a) = t.sumReal f + t.sumReal g := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.sumReal, ihl, ihr]; ring

theorem BTree.sumReal_sub {α : Type} (f g : α → ℝ) (t : BTree α) :
    t.sumReal (fun a => f a - g a) = t.sumReal f - t.sumReal g := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.sumReal, ihl, ihr]; ring

theorem BTree.sumReal_mul_left {α : Type} (c : ℝ) (f : α → ℝ) (t : BTree α) :
    t.sumReal (fun a => c * f a) = c * t.sumReal f := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.sumReal, ihl, ihr, mul_add]

theorem BTree.sumReal_mul_right {α : Type} (f : α → ℝ) (c : ℝ) (t : BTree α) :
    t.sumReal (fun a => f a * c) = t.sumReal f * c := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.sumReal, ihl, ihr, add_mul]

theorem BTree.sumReal_comm {α β : Type} (f : α → β → ℝ) (t1 : BTree α) (t2 : BTree β) :
    t1.sumReal (fun a => t2.sumReal (fun b => f a b))
      = t2.sumReal (fun b => t1.sumReal (fun a => f a b)) := by
  induction t1 with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp [BTree.sumReal, ihl, ihr, BTree.sumReal_add]

theorem BTree.sumReal_le_sumReal {α : Type} {f g : α → ℝ} (t : BTree α) (h : ∀ a, f a ≤ g a) :
    t.sumReal f ≤ t.sumReal g := by
  induction t with
  | leaf a => exact h a
  | node l r ihl ihr => exact add_le_add ihl ihr

theorem BTree.sumReal_nonneg_of_allB {α : Type} {p : α → Bool} {f : α → ℝ} (t : BTree α)
    (hp : t.allB p = true) (hf : ∀ a, p a = true → 0 ≤ f a) :
    0 ≤ t.sumReal f := by
  induction t with
  | leaf a => exact hf a hp
  | node l r ihl ihr =>
    simp only [BTree.allB, Bool.and_eq_true] at hp
    exact add_nonneg (ihl hp.1) (ihr hp.2)

theorem BTree.sumReal_congr_of_allB {α : Type} {p : α → Bool} {f g : α → ℝ} (t : BTree α)
    (hp : t.allB p = true) (h : ∀ a, p a = true → f a = g a) :
    t.sumReal f = t.sumReal g := by
  induction t with
  | leaf a => exact h a hp
  | node l r ihl ihr =>
    simp only [BTree.allB, Bool.and_eq_true] at hp
    simp [BTree.sumReal, ihl hp.1, ihr hp.2]

theorem listSumReal_add {α : Type} (f g : α → ℝ) (l : List α) :
    listSumReal (fun a => f a + g a) l = listSumReal f l + listSumReal g l := by
  induction l with
  | nil => simp [listSumReal]
  | cons a t ih => simp [listSumReal, ih]; ring

theorem listSumReal_mul_left {α : Type} (c : ℝ) (f : α → ℝ) (l : List α) :
    listSumReal (fun a => c * f a) l = c * listSumReal f l := by
  induction l with
  | nil => simp [listSumReal]
  | cons a t ih => simp [listSumReal, ih, mul_add]

theorem listSumReal_mul_right {α : Type} (f : α → ℝ) (c : ℝ) (l : List α) :
    listSumReal (fun a => f a * c) l = listSumReal f l * c := by
  induction l with
  | nil => simp [listSumReal]
  | cons a t ih => simp [listSumReal, ih, add_mul]

theorem BTree.sumReal_neg {α : Type} (f : α → ℝ) (t : BTree α) :
    -t.sumReal f = t.sumReal (fun a => -f a) := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.sumReal, ihl, ihr]; ring

theorem listSumReal_comm_btree {α β : Type} (f : α → β → ℝ) (t : BTree α) (l : List β) :
    t.sumReal (fun a => listSumReal (fun b => f a b) l)
      = listSumReal (fun b => t.sumReal (fun a => f a b)) l := by
  induction l with
  | nil =>
    induction t with
    | leaf _ => rfl
    | node l r ihl ihr =>
      rw [BTree.sumReal, listSumReal]
      rw [listSumReal] at ihl ihr
      linarith
  | cons b tail ih =>
    simp only [listSumReal, BTree.sumReal_add, ih]

theorem listSumReal_sq_eq {α : Type} (f : α → ℝ) (l : List α) :
    (listSumReal f l) ^ 2 = listSumReal (fun a => listSumReal (fun b => f a * f b) l) l := by
  rw [sq]
  have h1 : listSumReal f l * listSumReal f l
      = listSumReal (fun a => f a * listSumReal f l) l := by
    rw [listSumReal_mul_right]
  rw [h1]
  have h2 : ∀ a, f a * listSumReal f l = listSumReal (fun b => f a * f b) l :=
    fun a => (listSumReal_mul_left (f a) f l).symm
  simp_rw [h2]

theorem listSumReal_congr {α : Type} {f g : α → ℝ} (l : List α) (h : ∀ a ∈ l, f a = g a) :
    listSumReal f l = listSumReal g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumReal, h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem fin4Tree_sumReal_ite {ix0 : Nat} (hix : ix0 < 4) (f : Nat → ℝ) :
    fin4Tree.sumReal (fun ix => if ix0 == ix then f ix else 0) = f ix0 := by
  interval_cases ix0 <;> simp [fin4Tree, BTree.sumReal]

theorem fin10Tree_sumReal_ite {ix0 : Nat} (hix : ix0 < 10) (f : Nat → ℝ) :
    fin10Tree.sumReal (fun ix => if ix0 == ix then f ix else 0) = f ix0 := by
  interval_cases ix0 <;> simp [fin10Tree, BTree.sumReal]

theorem natAbs_int_cast_eq_abs (z : Int) : ((Int.ofNat z.natAbs : Int) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n =>
    simp [Int.natAbs]
  | negSucc n =>
    simp only [Int.natAbs, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc]
    rw [Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])]
    push_cast
    ring

private theorem prod_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

end TreeSumHelpers

/-! ### Explicit Trace Expansions for `ladderVal` at `k = 2, 3` -/

section TraceExpansions

/-- Explicit real-symmetric expansion of `ladderVal U p q 2`. -/
theorem ladderVal_two_real_symm {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (M : Fin d → Fin d → ℝ)
    (hU : ∀ i j, U i j = (M i j : ℂ)) (hM : ∀ i j, M i j = M j i)
    (p q : Anamnesis.Dist (Fin d)) :
    ladderVal U p q 2
      = ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin d, ∑ y : Fin d,
          (p.val a) ^ ((1 : ℝ) / 2) * (p.val b) ^ ((1 : ℝ) / 2)
            * (q.val x) ^ ((1 : ℝ) / 2) * (q.val y) ^ ((1 : ℝ) / 2)
            * (M a x * M b x * M b y * M a y) := by
  set u : Fin d → ℝ := fun a => (p.val a) ^ ((1 : ℝ) / 2)
  set v : Fin d → ℝ := fun x => (q.val x) ^ ((1 : ℝ) / 2)
  let A : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.diagonal fun a => (u a : ℂ)) * (Uᴴ * (Matrix.diagonal fun x => (v x : ℂ)) * U)
  have hA : ∀ a b, A a b = ((∑ x : Fin d, u a * v x * M a x * M b x : ℝ) : ℂ) := by
    intro a b
    have h1 : (Uᴴ * (Matrix.diagonal fun x => (v x : ℂ)) * U) a b
        = ∑ x : Fin d, Uᴴ a x * (v x : ℂ) * U x b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_diagonal]
    simp only [A, Matrix.diagonal_mul, h1, Matrix.conjTranspose_apply, hU, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hM x a, hM x b]
    push_cast; ring
  have htr : ladderVal U p q 2 = (A ^ 2).trace.re := by
    simp only [ladderVal, A, u, v]; norm_num
  rw [htr, sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hA, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Explicit real-symmetric expansion of `ladderVal U p q 3`. -/
theorem ladderVal_three_real_symm {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (M : Fin d → Fin d → ℝ)
    (hU : ∀ i j, U i j = (M i j : ℂ)) (hM : ∀ i j, M i j = M j i)
    (p q : Anamnesis.Dist (Fin d)) :
    ladderVal U p q 3
      = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ x : Fin d, ∑ y : Fin d, ∑ z : Fin d,
          (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
            * (M a x * M b x * M b y * M c y * M c z * M a z) := by
  set u : Fin d → ℝ := fun a => (p.val a) ^ ((1 : ℝ) / 3)
  set v : Fin d → ℝ := fun x => (q.val x) ^ ((1 : ℝ) / 3)
  let A : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.diagonal fun a => (u a : ℂ)) * (Uᴴ * (Matrix.diagonal fun x => (v x : ℂ)) * U)
  have hA : ∀ a b, A a b = ((∑ x : Fin d, u a * v x * M a x * M b x : ℝ) : ℂ) := by
    intro a b
    have h1 : (Uᴴ * (Matrix.diagonal fun x => (v x : ℂ)) * U) a b
        = ∑ x : Fin d, Uᴴ a x * (v x : ℂ) * U x b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_diagonal]
    simp only [A, Matrix.diagonal_mul, h1, Matrix.conjTranspose_apply, hU, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hM x a, hM x b]
    push_cast; ring
  have htr : ladderVal U p q 3 = (A * A * A).trace.re := by
    simp only [ladderVal, A, u, v, pow_succ, pow_zero, one_mul]; norm_num
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hA, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ c : Fin d, (∑ b : Fin d, (∑ x : Fin d, u a * v x * M a x * M b x)
          * (∑ y : Fin d, u b * v y * M b y * M c y))
        * (∑ z : Fin d, u c * v z * M c z * M a z)
      = ∑ c : Fin d, ∑ b : Fin d,
          (∑ x : Fin d, u a * v x * M a x * M b x)
            * (∑ y : Fin d, u b * v y * M b y * M c y)
            * (∑ z : Fin d, u c * v z * M c z * M a z) := by
        refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_mul]
    _ = ∑ b : Fin d, ∑ c : Fin d,
          (∑ x : Fin d, u a * v x * M a x * M b x)
            * (∑ y : Fin d, u b * v y * M b y * M c y)
            * (∑ z : Fin d, u c * v z * M c z * M a z) := Finset.sum_comm
    _ = ∑ b : Fin d, ∑ c : Fin d, ∑ x : Fin d, ∑ y : Fin d, ∑ z : Fin d,
          u a * u b * u c * v x * v y * v z * (M a x * M b x * M b y * M c y * M c z * M a z) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hstep : (u a * v x * M a x * M b x * ∑ y : Fin d, u b * v y * M b y * M c y)
              * ∑ z : Fin d, u c * v z * M c z * M a z
            = (∑ y : Fin d, u a * v x * M a x * M b x * (u b * v y * M b y * M c y))
              * ∑ z : Fin d, u c * v z * M c z * M a z := by
          congr 1
          exact Finset.mul_sum ..
        rw [hstep, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring

theorem ladderVal_bddAbove {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k) :
    BddAbove (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α => ladderVal U pq.1 pq.2 k) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨p, q⟩, rfl⟩
  exact ladderVal_le_one U hU p q k hk

end TraceExpansions

/-! ### `cliffU` Certified Level-4 and Level-6 Bounds -/

section CliffBounds

private def cliffMon (x0 x1 : ℝ) (ix : Nat) : ℝ :=
  x0 ^ (3 - ix) * x1 ^ ix

private noncomputable def cliffHalfMon (x0 x1 : ℝ) (ix : Nat) : ℝ :=
  Real.sqrt x0 ^ (3 - ix) * Real.sqrt x1 ^ ix

private theorem cliffHalfMon_mul {x0 x1 : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1)
    {i j : Nat} (hi : i < 4) (hj : j < 4) (heven : (i + j) % 2 = 0) :
    cliffHalfMon x0 x1 i * cliffHalfMon x0 x1 j = cliffMon x0 x1 ((i + j) / 2) := by
  have hs0 : Real.sqrt x0 ^ 2 = x0 := Real.sq_sqrt h0
  have hs1 : Real.sqrt x1 ^ 2 = x1 := Real.sq_sqrt h1
  unfold cliffHalfMon cliffMon
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  have he1 : (3 - i) + (3 - j) = 2 * (3 - (i + j) / 2) := by omega
  have he2 : i + j = 2 * ((i + j) / 2) := by omega
  rw [he1, he2, pow_mul, pow_mul, hs0, hs1]
  simp

private theorem cliffForm_eval_eq_sq {u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (form : List (Nat × Nat × Int)) (hok : cliffFormParityOk form = true) :
    fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
      (cliffFormCoeff ix iy form : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))
      = (listSumReal (fun t => (t.2.2 : ℝ) * (cliffHalfMon u0 u1 t.1 * cliffHalfMon v0 v1 t.2.1)) form) ^ 2 := by
  have hmem : ∀ t1 ∈ form, ∀ t2 ∈ form,
      (t1.1 + t2.1) % 2 = 0 ∧ (t1.2.1 + t2.2.1) % 2 = 0 ∧
      (t1.1 + t2.1) / 2 < 4 ∧ (t1.2.1 + t2.2.1) / 2 < 4 := by
    intro t1 h1 t2 h2
    simp only [cliffFormParityOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hok
    have hp := hok t1 h1 t2 h2
    exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩
  have hlt4 : ∀ t ∈ form, t.1 < 4 ∧ t.2.1 < 4 := by
    intro t ht
    have h := hmem t ht t ht
    omega
  rw [listSumReal_sq_eq]
  have hcoeff : ∀ ix iy, (cliffFormCoeff ix iy form : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)
      = listSumReal (fun t1 => listSumReal (fun t2 =>
          (if (t1.1 + t2.1) / 2 == ix && (t1.2.1 + t2.2.1) / 2 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
            * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)) form) form := by
    intro ix iy
    unfold cliffFormCoeff
    rw [listSumInt_cast, ← listSumReal_mul_right]
    refine listSumReal_congr form fun t1 _ => ?_
    rw [listSumInt_cast, ← listSumReal_mul_right]
    refine listSumReal_congr form fun t2 _ => ?_
    by_cases hcond : ((t1.1 + t2.1) / 2 == ix && (t1.2.1 + t2.2.1) / 2 == iy) = true
    · simp [hcond]
    · simp [hcond]
  simp_rw [hcoeff]
  have hswap1 : ∀ ix, fin4Tree.sumReal (fun iy =>
      listSumReal (fun t1 => listSumReal (fun t2 =>
        (if (t1.1 + t2.1) / 2 == ix && (t1.2.1 + t2.2.1) / 2 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
          * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)) form) form)
      = listSumReal (fun t1 => listSumReal (fun t2 =>
          fin4Tree.sumReal (fun iy =>
            (if (t1.1 + t2.1) / 2 == ix && (t1.2.1 + t2.2.1) / 2 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
              * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))) form) form := fun ix => by
    rw [listSumReal_comm_btree]
    refine listSumReal_congr form fun t1 _ => ?_
    rw [listSumReal_comm_btree]
  simp_rw [hswap1]
  rw [listSumReal_comm_btree]
  refine listSumReal_congr form fun t1 ht1 => ?_
  rw [listSumReal_comm_btree]
  refine listSumReal_congr form fun t2 ht2 => ?_
  obtain ⟨hex, hey, hmx, hmy⟩ := hmem t1 ht1 t2 ht2
  obtain ⟨h1x, h1y⟩ := hlt4 t1 ht1
  obtain ⟨h2x, h2y⟩ := hlt4 t2 ht2
  have hinner : ∀ ix, fin4Tree.sumReal (fun iy =>
      (if (t1.1 + t2.1) / 2 == ix && (t1.2.1 + t2.2.1) / 2 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
        * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))
      = if (t1.1 + t2.1) / 2 == ix
        then (t1.2.2 * t2.2.2 : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 ((t1.2.1 + t2.2.1) / 2))
        else 0 := fun ix => by
    by_cases hx : ((t1.1 + t2.1) / 2 == ix) = true
    · simp only [hx, Bool.true_and, ite_true]
      have hite : ∀ iy, (if ((t1.2.1 + t2.2.1) / 2 == iy) = true then (t1.2.2 * t2.2.2 : ℝ) else 0)
            * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)
          = if (t1.2.1 + t2.2.1) / 2 == iy
            then (t1.2.2 * t2.2.2 : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy) else 0 := fun iy => by
        by_cases hy : ((t1.2.1 + t2.2.1) / 2 == iy) = true <;> simp [hy]
      simp_rw [hite]
      exact fin4Tree_sumReal_ite hmy (fun iy => (t1.2.2 * t2.2.2 : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))
    · simp only [hx, Bool.false_and]
      simp [fin4Tree, BTree.sumReal]
  simp_rw [hinner]
  rw [fin4Tree_sumReal_ite hmx (fun ix => (t1.2.2 * t2.2.2 : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 ((t1.2.1 + t2.2.1) / 2)))]
  rw [← cliffHalfMon_mul hu0 hu1 h1x h2x hex, ← cliffHalfMon_mul hv0 hv1 h1y h2y hey]
  ring

/-- **Certified Level-6 upper bound for `cliffU`:** `ladderConst cliffU 3 ≤ 548 / 1000`. -/
theorem cliffU_ladderConst_3_le : ladderConst cliffU 3 ≤ (548 / 1000 : ℝ) := by
  have hne : (Set.range fun pq : Anamnesis.Dist (Fin 2) × Anamnesis.Dist (Fin 2) =>
      ladderVal cliffU pq.1 pq.2 3).Nonempty := by
    let p0 : Anamnesis.Dist (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
    exact ⟨_, ⟨(p0, p0), rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨p, q⟩, rfl⟩
  set u0 : ℝ := (p.val 0) ^ ((1 : ℝ) / 3)
  set u1 : ℝ := (p.val 1) ^ ((1 : ℝ) / 3)
  set v0 : ℝ := (q.val 0) ^ ((1 : ℝ) / 3)
  set v1 : ℝ := (q.val 1) ^ ((1 : ℝ) / 3)
  have hp0 : 0 ≤ p.val 0 := p.nonneg 0
  have hp1 : 0 ≤ p.val 1 := p.nonneg 1
  have hq0 : 0 ≤ q.val 0 := q.nonneg 0
  have hq1 : 0 ≤ q.val 1 := q.nonneg 1
  have hpsum : p.val 0 + p.val 1 = 1 := by simpa [Fin.sum_univ_two] using p.sum_eq_one
  have hqsum : q.val 0 + q.val 1 = 1 := by simpa [Fin.sum_univ_two] using q.sum_eq_one
  have hu0_nn : 0 ≤ u0 := Real.rpow_nonneg hp0 _
  have hu1_nn : 0 ≤ u1 := Real.rpow_nonneg hp1 _
  have hv0_nn : 0 ≤ v0 := Real.rpow_nonneg hq0 _
  have hv1_nn : 0 ≤ v1 := Real.rpow_nonneg hq1 _
  have hu0_le : u0 ≤ 1 := Real.rpow_le_one hp0 (by linarith) (by positivity)
  have hu1_le : u1 ≤ 1 := Real.rpow_le_one hp1 (by linarith) (by positivity)
  have hv0_le : v0 ≤ 1 := Real.rpow_le_one hq0 (by linarith) (by positivity)
  have hv1_le : v1 ≤ 1 := Real.rpow_le_one hq1 (by linarith) (by positivity)
  have hu0_cub : u0 ^ 3 = p.val 0 := by
    rw [← Real.rpow_natCast u0 3, ← Real.rpow_mul hp0]; norm_num
  have hu1_cub : u1 ^ 3 = p.val 1 := by
    rw [← Real.rpow_natCast u1 3, ← Real.rpow_mul hp1]; norm_num
  have hv0_cub : v0 ^ 3 = q.val 0 := by
    rw [← Real.rpow_natCast v0 3, ← Real.rpow_mul hq0]; norm_num
  have hv1_cub : v1 ^ 3 = q.val 1 := by
    rw [← Real.rpow_natCast v1 3, ← Real.rpow_mul hq1]; norm_num
  -- 1. SOS polynomial is ≥ 0
  have hsos_nn : 0 ≤ fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
      (cliffSOSCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))) := by
    have hcomm : fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
        (cliffSOSCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))
        = cliffSOSFormsTree.sumReal (fun form =>
            fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
              (cliffFormCoeff ix iy form : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))) := by
      have hstep : ∀ ix iy, (cliffSOSCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)
          = cliffSOSFormsTree.sumReal (fun form =>
              (cliffFormCoeff ix iy form : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)) := by
        intro ix iy
        unfold cliffSOSCoeff
        rw [BTree.sumInt_cast, ← BTree.sumReal_mul_right]
      simp_rw [hstep]
      have h1 : ∀ ix, fin4Tree.sumReal (fun iy =>
          cliffSOSFormsTree.sumReal (fun form =>
            (cliffFormCoeff ix iy form : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))
          = cliffSOSFormsTree.sumReal (fun form =>
              fin4Tree.sumReal (fun iy =>
                (cliffFormCoeff ix iy form : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))) :=
        fun ix => BTree.sumReal_comm _ fin4Tree cliffSOSFormsTree
      simp_rw [h1]
      exact BTree.sumReal_comm _ fin4Tree cliffSOSFormsTree
    rw [hcomm]
    refine BTree.sumReal_nonneg_of_allB cliffSOSFormsTree cliffSOSParityOk_true fun form hok => ?_
    rw [cliffForm_eval_eq_sq hu0_nn hu1_nn hv0_nn hv1_nn form hok]
    exact sq_nonneg _
  -- 2. Target polynomial equals 10^10 * (5475 / 10000 - ladderVal cliffU p q 3)
  have htarget : fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
      (cliffTargetCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))
      = (10000000000 : ℝ) * ((5475 / 10000 : ℝ) - ladderVal cliffU p q 3) := by
    have hM : ∀ i j : Fin 2, cliffU i j = (((cliffU5 i.val j.val : ℝ) / 5 : ℝ) : ℂ) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [cliffU, cliffU5] <;> ring
    have hMsym : ∀ i j : Fin 2, (cliffU5 i.val j.val : ℝ) / 5 = (cliffU5 j.val i.val : ℝ) / 5 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [cliffU5]
    rw [ladderVal_three_real_symm cliffU (fun i j => (cliffU5 i.val j.val : ℝ) / 5) hM hMsym p q]
    simp only [fin4Tree, BTree.sumReal, cliffTargetCoeff, cliffTriples, listSumInt, cliffU5,
      cliffMon, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    have h1 : (u0 ^ 3 + u1 ^ 3) * (v0 ^ 3 + v1 ^ 3) = 1 := by
      rw [hu0_cub, hu1_cub, hv0_cub, hv1_cub, hpsum, hqsum]; norm_num
    have hbase : (5475000000 : ℝ) * (u0 ^ 3 * v0 ^ 3 + u0 ^ 3 * v1 ^ 3 + u1 ^ 3 * v0 ^ 3 + u1 ^ 3 * v1 ^ 3)
        = (10000000000 : ℝ) * (5475 / 10000 : ℝ) := by
      have : u0 ^ 3 * v0 ^ 3 + u0 ^ 3 * v1 ^ 3 + u1 ^ 3 * v0 ^ 3 + u1 ^ 3 * v1 ^ 3
          = (u0 ^ 3 + u1 ^ 3) * (v0 ^ 3 + v1 ^ 3) := by ring
      rw [this, h1]; norm_num
    change _ = (10000000000 : ℝ) * ((5475 / 10000 : ℝ) - _)
    dsimp only [u0, u1, v0, v1] at hbase ⊢
    norm_num
    ring_nf at hbase ⊢
    linarith [hbase]
  -- 3. Error bound using 0 ≤ cliffMon u0 u1 ix * cliffMon v0 v1 iy ≤ 1
  have hmon_le : ∀ ix iy, 0 ≤ cliffMon u0 u1 ix * cliffMon v0 v1 iy ∧
      cliffMon u0 u1 ix * cliffMon v0 v1 iy ≤ 1 := fun ix iy => by
    have hmu : 0 ≤ cliffMon u0 u1 ix ∧ cliffMon u0 u1 ix ≤ 1 := by
      unfold cliffMon
      exact ⟨mul_nonneg (pow_nonneg hu0_nn _) (pow_nonneg hu1_nn _),
        prod_le_one (pow_le_one₀ hu0_nn hu0_le) (pow_nonneg hu1_nn _) (pow_le_one₀ hu1_nn hu1_le)⟩
    have hmv : 0 ≤ cliffMon v0 v1 iy ∧ cliffMon v0 v1 iy ≤ 1 := by
      unfold cliffMon
      exact ⟨mul_nonneg (pow_nonneg hv0_nn _) (pow_nonneg hv1_nn _),
        prod_le_one (pow_le_one₀ hv0_nn hv0_le) (pow_nonneg hv1_nn _) (pow_le_one₀ hv1_nn hv1_le)⟩
    exact ⟨mul_nonneg hmu.1 hmv.1, prod_le_one hmu.2 hmv.1 hmv.2⟩
  have herr_le : -(cliffSOSErrTotal : ℝ) ≤
      fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
        ((cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ))
          * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))) := by
    have hcast : (cliffSOSErrTotal : ℝ) = fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
        |(cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ)|)) := by
      unfold cliffSOSErrTotal
      rw [BTree.sumInt_cast]
      refine BTree.sumReal_congr fin4Tree fun ix => ?_
      rw [BTree.sumInt_cast]
      refine BTree.sumReal_congr fin4Tree fun iy => ?_
      rw [natAbs_int_cast_eq_abs]; push_cast; rfl
    rw [hcast]
    have hneg : -fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
        |(cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ)|))
        = fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
            -|(cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ)|)) := by
      rw [BTree.sumReal_neg]
      exact BTree.sumReal_congr fin4Tree fun ix => BTree.sumReal_neg _ fin4Tree
    rw [hneg]
    refine BTree.sumReal_le_sumReal fin4Tree fun ix =>
      BTree.sumReal_le_sumReal fin4Tree fun iy => ?_
    obtain ⟨hm0, hm1⟩ := hmon_le ix iy
    set d : ℝ := (cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ)
    have habs : -|d| ≤ d := neg_abs_le d
    nlinarith [abs_nonneg d]
  have hdiff : fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
      ((cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ))
        * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))
      = fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
          (cliffTargetCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)))
        - fin4Tree.sumReal (fun ix => fin4Tree.sumReal (fun iy =>
          (cliffSOSCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))) := by
    have h1 : ∀ ix, fin4Tree.sumReal (fun iy =>
        ((cliffTargetCoeff ix iy : ℝ) - (cliffSOSCoeff ix iy : ℝ))
          * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))
        = fin4Tree.sumReal (fun iy => (cliffTargetCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy))
          - fin4Tree.sumReal (fun iy => (cliffSOSCoeff ix iy : ℝ) * (cliffMon u0 u1 ix * cliffMon v0 v1 iy)) := by
      intro ix
      rw [← BTree.sumReal_sub]
      refine BTree.sumReal_congr fin4Tree fun iy => by ring
    simp_rw [h1]
    exact BTree.sumReal_sub _ _ fin4Tree
  have herr_num : (cliffSOSErrTotal : ℝ) ≤ 5000000 := by exact_mod_cast cliffSOSErrTotal_le
  linarith

/-- **Rational Level-4 lower bound for `cliffU`:**
`17273 / 31250 ≤ ladderConst cliffU 2`, witnessed at `p = (9/10, 1/10), q = (1/10, 9/10)`. -/
theorem cliffU_ladderConst_2_ge : (17273 / 31250 : ℝ) ≤ ladderConst cliffU 2 := by
  let p : Anamnesis.Dist (Fin 2) :=
    { val := fun i => if i = 0 then 9 / 10 else 1 / 10
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_two]; norm_num }
  let q : Anamnesis.Dist (Fin 2) :=
    { val := fun i => if i = 0 then 1 / 10 else 9 / 10
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_two]; norm_num }
  have hval : ladderVal cliffU p q 2 = 17273 / 31250 := by
    have hM : ∀ i j : Fin 2, cliffU i j = (((cliffU5 i.val j.val : ℝ) / 5 : ℝ) : ℂ) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [cliffU, cliffU5] <;> ring
    have hMsym : ∀ i j : Fin 2, (cliffU5 i.val j.val : ℝ) / 5 = (cliffU5 j.val i.val : ℝ) / 5 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [cliffU5]
    rw [ladderVal_two_real_symm cliffU (fun i j => (cliffU5 i.val j.val : ℝ) / 5) hM hMsym p q]
    set s : ℝ := (1 / 10 : ℝ) ^ ((1 : ℝ) / 2)
    have hs2 : s ^ 2 = 1 / 10 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have h9 : (9 / 10 : ℝ) ^ ((1 : ℝ) / 2) = 3 * s := by
      have h91 : (9 / 10 : ℝ) = (9 : ℝ) * (1 / 10 : ℝ) := by norm_num
      rw [h91, Real.mul_rpow (by norm_num) (by norm_num)]
      have h3 : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h3]
    simp only [Fin.sum_univ_two, p, q, ite_true, Fin.isValue, one_ne_zero, ite_false,
      cliffU5, Fin.val_zero, Fin.val_one, h9]
    change _ = (17273 / 31250 : ℝ)
    have hs4 : s ^ 4 = 1 / 100 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
    change _ = (17273 / 31250 : ℝ)
    dsimp only [s]
    ring_nf
    rw [show ((1 / 10 : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 = 1 / 100 from hs4]
    norm_num
  rw [← hval]
  exact le_csSup (ladderVal_bddAbove cliffU cliffU_isUnitary 2 (by omega)) ⟨(p, q), rfl⟩

/-- **Rational Level-6 lower bound for `cliffU`:**
`690896 / 1265625 ≤ ladderConst cliffU 3`, witnessed at `p = (8/9, 1/9), q = (1/9, 8/9)`. -/
theorem cliffU_ladderConst_3_ge : (690896 / 1265625 : ℝ) ≤ ladderConst cliffU 3 := by
  let p : Anamnesis.Dist (Fin 2) :=
    { val := fun i => if i = 0 then 8 / 9 else 1 / 9
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_two]; norm_num }
  let q : Anamnesis.Dist (Fin 2) :=
    { val := fun i => if i = 0 then 1 / 9 else 8 / 9
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_two]; norm_num }
  have hval : ladderVal cliffU p q 3 = 690896 / 1265625 := by
    have hM : ∀ i j : Fin 2, cliffU i j = (((cliffU5 i.val j.val : ℝ) / 5 : ℝ) : ℂ) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [cliffU, cliffU5] <;> ring
    have hMsym : ∀ i j : Fin 2, (cliffU5 i.val j.val : ℝ) / 5 = (cliffU5 j.val i.val : ℝ) / 5 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [cliffU5]
    rw [ladderVal_three_real_symm cliffU (fun i j => (cliffU5 i.val j.val : ℝ) / 5) hM hMsym p q]
    set s : ℝ := (1 / 9 : ℝ) ^ ((1 : ℝ) / 3)
    have hs3 : s ^ 3 = 1 / 9 := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hs6 : s ^ 6 = 1 / 81 := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hs3]; norm_num
    have h8 : (8 / 9 : ℝ) ^ ((1 : ℝ) / 3) = 2 * s := by
      have h81 : (8 / 9 : ℝ) = (8 : ℝ) * (1 / 9 : ℝ) := by norm_num
      rw [h81, Real.mul_rpow (by norm_num) (by norm_num)]
      have h2 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h2]
    simp only [Fin.sum_univ_two, p, q, ite_true, Fin.isValue, one_ne_zero, ite_false,
      cliffU5, Fin.val_zero, Fin.val_one, h8]
    dsimp only [s]
    ring_nf
    rw [show ((1 / 9 : ℝ) ^ ((1 : ℝ) / 3)) ^ 6 = 1 / 81 from hs6]
    norm_num
  rw [← hval]
  exact le_csSup (ladderVal_bddAbove cliffU cliffU_isUnitary 3 (by omega)) ⟨(p, q), rfl⟩

end CliffBounds

/-! ### `SO(3)₅` Cubic Root Brackets and Certified Level-6 Bound (`≤ 444/1000 < 4/9`) -/

section SO3Bounds

/-- The three distinct values `s_1, s_2, s_3` appearing in `so3_5_S`. -/
noncomputable def so3SVal (k : Fin 3) : ℝ :=
  match k with
  | 0 => (2 / Real.sqrt 7) * Real.sin (Real.pi / 7)
  | 1 => (2 / Real.sqrt 7) * Real.sin (3 * Real.pi / 7)
  | 2 => (2 / Real.sqrt 7) * Real.sin (5 * Real.pi / 7)

/-- Real entry matrix of `so3_5_S`. -/
noncomputable def so3Real (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => so3SVal 0   | 0, 1 => so3SVal 1   | 0, 2 => so3SVal 2
  | 1, 0 => so3SVal 1   | 1, 1 => -so3SVal 2  | 1, 2 => so3SVal 0
  | 2, 0 => so3SVal 2   | 2, 1 => so3SVal 0   | 2, 2 => -so3SVal 1

theorem so3_5_S_eq_so3Real (i j : Fin 3) : so3_5_S i j = (so3Real i j : ℂ) := by
  have hs9 : Real.sin (9 * Real.pi / 7) = -Real.sin (5 * Real.pi / 7) := by
    have h1 : (9 : ℝ) * Real.pi / 7 = 2 * Real.pi / 7 + Real.pi := by ring
    have h2 : (5 : ℝ) * Real.pi / 7 = Real.pi - 2 * Real.pi / 7 := by ring
    rw [h1, Real.sin_add_pi, h2, Real.sin_pi_sub]
  have hs15 : Real.sin (15 * Real.pi / 7) = Real.sin (Real.pi / 7) := by
    have h1 : (15 : ℝ) * Real.pi / 7 = Real.pi / 7 + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_two_pi]
  have hs25 : Real.sin (25 * Real.pi / 7) = -Real.sin (3 * Real.pi / 7) := by
    have h1 : (25 : ℝ) * Real.pi / 7 = -(3 * Real.pi / 7) + 2 * Real.pi + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg]
  fin_cases i <;> fin_cases j <;>
    simp only [so3_5_S, so3Real, so3SVal, Matrix.of_apply]
  · congr 1; norm_num
  · congr 1
  · congr 1
  · congr 1
  · congr 1
    have harg : (((2 * 1 + 1) * (2 * 1 + 1) : ℕ) : ℝ) * Real.pi / 7
        = 9 * Real.pi / 7 := by norm_num
    rw [harg, hs9]; ring
  · congr 1
    have harg : (((2 * 1 + 1) * (2 * 2 + 1) : ℕ) : ℝ) * Real.pi / 7
        = 15 * Real.pi / 7 := by norm_num
    rw [harg, hs15]
  · congr 1
  · congr 1
    have harg : (((2 * 2 + 1) * (2 * 1 + 1) : ℕ) : ℝ) * Real.pi / 7
        = 15 * Real.pi / 7 := by norm_num
    rw [harg, hs15]
  · congr 1
    have harg : (((2 * 2 + 1) * (2 * 2 + 1) : ℕ) : ℝ) * Real.pi / 7
        = 25 * Real.pi / 7 := by norm_num
    rw [harg, hs25]; ring

/-- Purely algebraic cubic-root approximation `|so3Real i j - so3Q6 i j / 10^6| ≤ 5 / 10^7`
and `|so3Real i j| ≤ 3 / 4`. -/
theorem so3_5_entry_bounds :
    (∀ i j : Fin 3, |so3Real i j - (so3Q6 i.val j.val : ℝ) / 1000000| ≤ 5 / 10000000) ∧
    (∀ i j : Fin 3, |so3Real i j| ≤ 3 / 4) ∧
    (∀ i j : Fin 3, |(so3Q6 i.val j.val : ℝ) / 1000000| ≤ 3 / 4) := by
  set c1 : ℝ := 2 * Real.cos (2 * Real.pi / 7)
  set c2 : ℝ := 2 * Real.cos (4 * Real.pi / 7)
  set c3 : ℝ := 2 * Real.cos (6 * Real.pi / 7)
  have hsum : c1 + c2 + c3 = -1 := by
    have hsin_pos : 0 < Real.sin (Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have htel : 2 * Real.sin (Real.pi / 7)
        * (Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7))
        = -Real.sin (Real.pi / 7) := by
      have h1 := Real.two_mul_sin_mul_cos (Real.pi / 7) (2 * Real.pi / 7)
      have h2 := Real.two_mul_sin_mul_cos (Real.pi / 7) (4 * Real.pi / 7)
      have h3 := Real.two_mul_sin_mul_cos (Real.pi / 7) (6 * Real.pi / 7)
      have ha1 : Real.pi / 7 + 2 * Real.pi / 7 = 3 * Real.pi / 7 := by ring
      have ha2 : Real.pi / 7 - 2 * Real.pi / 7 = -(Real.pi / 7) := by ring
      have hb1 : Real.pi / 7 + 4 * Real.pi / 7 = 5 * Real.pi / 7 := by ring
      have hb2 : Real.pi / 7 - 4 * Real.pi / 7 = -(3 * Real.pi / 7) := by ring
      have hc1 : Real.pi / 7 + 6 * Real.pi / 7 = Real.pi := by ring
      have hc2 : Real.pi / 7 - 6 * Real.pi / 7 = -(5 * Real.pi / 7) := by ring
      rw [ha1, ha2, Real.sin_neg] at h1
      rw [hb1, hb2, Real.sin_neg] at h2
      rw [hc1, hc2, Real.sin_pi, Real.sin_neg] at h3
      linarith
    nlinarith
  have hc12 : c1 ^ 2 - 2 = c2 := by
    have h := Real.cos_two_mul (2 * Real.pi / 7)
    rw [show 2 * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring] at h
    simp only [c1, c2]; nlinarith
  have hc1c2 : c1 * c2 = c3 + c1 := by
    have h := Real.two_mul_cos_mul_cos (2 * Real.pi / 7) (4 * Real.pi / 7)
    rw [show 2 * Real.pi / 7 + 4 * Real.pi / 7 = 6 * Real.pi / 7 by ring,
      show 2 * Real.pi / 7 - 4 * Real.pi / 7 = -(2 * Real.pi / 7) by ring, Real.cos_neg] at h
    simp only [c1, c2, c3]; linarith
  have hcub : c1 ^ 3 + c1 ^ 2 - 2 * c1 - 1 = 0 := by
    linear_combination c1 * hc12 + hc12 + hc1c2 + hsum
  have hc1_pos : 0 < c1 := by
    have h := Real.cos_pos_of_mem_Ioo
      (show 2 * Real.pi / 7 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
        constructor <;> linarith [Real.pi_pos])
    simp only [c1]; linarith
  -- Since c1 > 0 and c1^3 + c1^2 - 2*c1 - 1 = 0, we have 1 < c1 and tight rational brackets
  have hc1_gt1 : 1 < c1 := by
    by_contra hle; push Not at hle
    nlinarith [sq_nonneg c1]
  have hc1_lo : (12469796 / 10000000 : ℝ) < c1 := by
    by_contra hle; push Not at hle
    have hmono : c1 ^ 3 + c1 ^ 2 - 2 * c1 - 1
        ≤ (12469796 / 10000000 : ℝ) ^ 3 + (12469796 / 10000000 : ℝ) ^ 2
          - 2 * (12469796 / 10000000 : ℝ) - 1 := by
      have hfac : (12469796 / 10000000 : ℝ) ^ 3 + (12469796 / 10000000 : ℝ) ^ 2
            - 2 * (12469796 / 10000000 : ℝ) - 1 - (c1 ^ 3 + c1 ^ 2 - 2 * c1 - 1)
          = (12469796 / 10000000 - c1)
            * ((12469796 / 10000000) ^ 2 + (12469796 / 10000000) * c1 + c1 ^ 2
              + (12469796 / 10000000) + c1 - 2) := by ring
      have h2 : 0 ≤ (12469796 / 10000000 : ℝ) ^ 2 + (12469796 / 10000000) * c1 + c1 ^ 2
          + (12469796 / 10000000) + c1 - 2 := by nlinarith
      nlinarith
    norm_num at hmono
    linarith
  have hc1_hi : c1 < (12469797 / 10000000 : ℝ) := by
    by_contra hle; push Not at hle
    have hmono : (12469797 / 10000000 : ℝ) ^ 3 + (12469797 / 10000000 : ℝ) ^ 2
          - 2 * (12469797 / 10000000 : ℝ) - 1
        ≤ c1 ^ 3 + c1 ^ 2 - 2 * c1 - 1 := by
      have hfac : c1 ^ 3 + c1 ^ 2 - 2 * c1 - 1
            - ((12469797 / 10000000 : ℝ) ^ 3 + (12469797 / 10000000 : ℝ) ^ 2
              - 2 * (12469797 / 10000000 : ℝ) - 1)
          = (c1 - 12469797 / 10000000)
            * (c1 ^ 2 + c1 * (12469797 / 10000000) + (12469797 / 10000000) ^ 2
              + c1 + (12469797 / 10000000) - 2) := by ring
      have h2 : 0 ≤ c1 ^ 2 + c1 * (12469797 / 10000000) + (12469797 / 10000000) ^ 2
          + c1 + (12469797 / 10000000) - 2 := by nlinarith
      nlinarith
    norm_num at hmono
    linarith
  -- Deduce tight brackets for c2 = c1^2 - 2 and c3 = -1 - c1 - c2
  have hc2_lo : (-4450420 / 10000000 : ℝ) < c2 := by nlinarith
  have hc2_hi : c2 < (-4450416 / 10000000 : ℝ) := by nlinarith
  have hc3_lo : (-18019381 / 10000000 : ℝ) < c3 := by linarith
  have hc3_hi : c3 < (-18019376 / 10000000 : ℝ) := by linarith
  -- Relate s_k^2 to (2 - c_j) / 7 and positivity of s_k
  have hs0_pos : 0 < so3SVal 0 := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hs1_pos : 0 < so3SVal 1 := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hs2_pos : 0 < so3SVal 2 := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have h47 : (2 / Real.sqrt 7) ^ 2 = 4 / 7 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0_sq : so3SVal 0 ^ 2 = (2 - c1) / 7 := by
    simp only [so3SVal, mul_pow, h47, c1]
    have h := Real.cos_two_mul (Real.pi / 7)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 7)
    rw [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at h
    linarith
  have hs1_sq : so3SVal 1 ^ 2 = (2 - c3) / 7 := by
    simp only [so3SVal, mul_pow, h47, c3]
    have h := Real.cos_two_mul (3 * Real.pi / 7)
    have hsc := Real.sin_sq_add_cos_sq (3 * Real.pi / 7)
    rw [show 2 * (3 * Real.pi / 7) = 6 * Real.pi / 7 by ring] at h
    linarith
  have hs2_sq : so3SVal 2 ^ 2 = (2 - c2) / 7 := by
    simp only [so3SVal, mul_pow, h47, c2]
    have h := Real.cos_two_mul (5 * Real.pi / 7)
    have hsc := Real.sin_sq_add_cos_sq (5 * Real.pi / 7)
    have hc10 : Real.cos (2 * (5 * Real.pi / 7)) = Real.cos (4 * Real.pi / 7) := by
      rw [show 2 * (5 * Real.pi / 7) = -(4 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    rw [hc10] at h
    linarith
  have hb0 : |so3SVal 0 - (327985 / 1000000 : ℝ)| ≤ 5 / 10000000 := by
    rw [abs_le]; constructor <;> nlinarith
  have hb1 : |so3SVal 1 - (736976 / 1000000 : ℝ)| ≤ 5 / 10000000 := by
    rw [abs_le]; constructor <;> nlinarith
  have hb2 : |so3SVal 2 - (591009 / 1000000 : ℝ)| ≤ 5 / 10000000 := by
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [so3Real, so3Q6]
    · simpa using hb0
    · simpa using hb1
    · simpa using hb2
    · simpa using hb1
    · rw [show -so3SVal 2 - ((-591009 : Int) : ℝ) / 1000000 = -(so3SVal 2 - 591009 / 1000000) by push_cast; ring,
        abs_neg]; exact hb2
    · simpa using hb0
    · simpa using hb2
    · simpa using hb0
    · rw [show -so3SVal 1 - ((-736976 : Int) : ℝ) / 1000000 = -(so3SVal 1 - 736976 / 1000000) by push_cast; ring,
        abs_neg]; exact hb1
  · intro i j
    have ha0 : |so3SVal 0| ≤ 3 / 4 := by rw [abs_of_pos hs0_pos]; linarith [(abs_le.mp hb0).2]
    have ha1 : |so3SVal 1| ≤ 3 / 4 := by rw [abs_of_pos hs1_pos]; linarith [(abs_le.mp hb1).2]
    have ha2 : |so3SVal 2| ≤ 3 / 4 := by rw [abs_of_pos hs2_pos]; linarith [(abs_le.mp hb2).2]
    fin_cases i <;> fin_cases j <;> simp [so3Real, abs_neg, ha0, ha1, ha2]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [so3Q6] <;> norm_num

private def so3Mon (x0 x1 x2 : ℝ) (i : Nat) : ℝ :=
  let (e0, e1, e2) := mono3Exp i
  x0 ^ e0 * x1 ^ e1 * x2 ^ e2

private noncomputable def so3HalfMon (x0 x1 x2 : ℝ) (i : Nat) : ℝ :=
  let (e0, e1, e2) := mono3Exp i
  Real.sqrt x0 ^ e0 * Real.sqrt x1 ^ e1 * Real.sqrt x2 ^ e2

private theorem mono3Mid_spec_fin10 :
    ∀ i j : Fin 10,
      ((mono3Exp i.val).1 + (mono3Exp j.val).1) % 2 == 0 &&
      ((mono3Exp i.val).2.1 + (mono3Exp j.val).2.1) % 2 == 0 &&
      ((mono3Exp i.val).2.2 + (mono3Exp j.val).2.2) % 2 == 0 →
      mono3Mid i.val j.val < 10 ∧
      mono3Exp (mono3Mid i.val j.val)
        = (((mono3Exp i.val).1 + (mono3Exp j.val).1) / 2,
           ((mono3Exp i.val).2.1 + (mono3Exp j.val).2.1) / 2,
           ((mono3Exp i.val).2.2 + (mono3Exp j.val).2.2) / 2) := by
  decide

private theorem so3HalfMon_mul {x0 x1 x2 : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2)
    {i j : Nat} (hi : i < 10) (hj : j < 10)
    (he0 : ((mono3Exp i).1 + (mono3Exp j).1) % 2 = 0)
    (he1 : ((mono3Exp i).2.1 + (mono3Exp j).2.1) % 2 = 0)
    (he2 : ((mono3Exp i).2.2 + (mono3Exp j).2.2) % 2 = 0) :
    mono3Mid i j < 10 ∧
    so3HalfMon x0 x1 x2 i * so3HalfMon x0 x1 x2 j = so3Mon x0 x1 x2 (mono3Mid i j) := by
  have hspec := mono3Mid_spec_fin10 ⟨i, hi⟩ ⟨j, hj⟩ (by simp [he0, he1, he2])
  refine ⟨hspec.1, ?_⟩
  unfold so3HalfMon so3Mon
  rw [hspec.2]
  set a0 := (mono3Exp i).1; set a1 := (mono3Exp i).2.1; set a2 := (mono3Exp i).2.2
  set b0 := (mono3Exp j).1; set b1 := (mono3Exp j).2.1; set b2 := (mono3Exp j).2.2
  have hs0 : Real.sqrt x0 ^ 2 = x0 := Real.sq_sqrt h0
  have hs1 : Real.sqrt x1 ^ 2 = x1 := Real.sq_sqrt h1
  have hs2 : Real.sqrt x2 ^ 2 = x2 := Real.sq_sqrt h2
  have hre : Real.sqrt x0 ^ a0 * Real.sqrt x1 ^ a1 * Real.sqrt x2 ^ a2
        * (Real.sqrt x0 ^ b0 * Real.sqrt x1 ^ b1 * Real.sqrt x2 ^ b2)
      = Real.sqrt x0 ^ (a0 + b0) * Real.sqrt x1 ^ (a1 + b1) * Real.sqrt x2 ^ (a2 + b2) := by
    rw [pow_add, pow_add, pow_add]; ring
  rw [hre, show a0 + b0 = 2 * ((a0 + b0) / 2) by omega,
    show a1 + b1 = 2 * ((a1 + b1) / 2) by omega,
    show a2 + b2 = 2 * ((a2 + b2) / 2) by omega,
    pow_mul, pow_mul, pow_mul, hs0, hs1, hs2]
  simp

private theorem so3Form_eval_eq_sq {u0 u1 u2 v0 v1 v2 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (form : List (Nat × Nat × Int)) (hok : so3FormParityOk form = true) :
    fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
      (so3FormCoeff ix iy form : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
      = (listSumReal (fun t =>
          (t.2.2 : ℝ) * (so3HalfMon u0 u1 u2 t.1 * so3HalfMon v0 v1 v2 t.2.1)) form) ^ 2 := by
  have hmem : ∀ t1 ∈ form, ∀ t2 ∈ form,
      t1.1 < 10 ∧ t2.1 < 10 ∧ t1.2.1 < 10 ∧ t2.2.1 < 10 ∧
      ((mono3Exp t1.1).1 + (mono3Exp t2.1).1) % 2 = 0 ∧
      ((mono3Exp t1.1).2.1 + (mono3Exp t2.1).2.1) % 2 = 0 ∧
      ((mono3Exp t1.1).2.2 + (mono3Exp t2.1).2.2) % 2 = 0 ∧
      ((mono3Exp t1.2.1).1 + (mono3Exp t2.2.1).1) % 2 = 0 ∧
      ((mono3Exp t1.2.1).2.1 + (mono3Exp t2.2.1).2.1) % 2 = 0 ∧
      ((mono3Exp t1.2.1).2.2 + (mono3Exp t2.2.1).2.2) % 2 = 0 := by
    intro t1 h1 t2 h2
    simp only [so3FormParityOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hok
    have hp := hok t1 h1 t2 h2
    refine ⟨hp.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.2,
      hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩
  rw [listSumReal_sq_eq]
  have hcoeff : ∀ ix iy, (so3FormCoeff ix iy form : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
      = listSumReal (fun t1 => listSumReal (fun t2 =>
          (if mono3Mid t1.1 t2.1 == ix && mono3Mid t1.2.1 t2.2.1 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
            * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)) form) form := by
    intro ix iy
    unfold so3FormCoeff
    rw [listSumInt_cast, ← listSumReal_mul_right]
    refine listSumReal_congr form fun t1 _ => ?_
    rw [listSumInt_cast, ← listSumReal_mul_right]
    refine listSumReal_congr form fun t2 _ => ?_
    by_cases hcond : (mono3Mid t1.1 t2.1 == ix && mono3Mid t1.2.1 t2.2.1 == iy) = true
    · simp [hcond]
    · simp [hcond]
  simp_rw [hcoeff]
  have hswap1 : ∀ ix, fin10Tree.sumReal (fun iy =>
      listSumReal (fun t1 => listSumReal (fun t2 =>
        (if mono3Mid t1.1 t2.1 == ix && mono3Mid t1.2.1 t2.2.1 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
          * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)) form) form)
      = listSumReal (fun t1 => listSumReal (fun t2 =>
          fin10Tree.sumReal (fun iy =>
            (if mono3Mid t1.1 t2.1 == ix && mono3Mid t1.2.1 t2.2.1 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
              * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))) form) form := fun ix => by
    rw [listSumReal_comm_btree]
    refine listSumReal_congr form fun t1 _ => ?_
    rw [listSumReal_comm_btree]
  simp_rw [hswap1]
  rw [listSumReal_comm_btree]
  refine listSumReal_congr form fun t1 ht1 => ?_
  rw [listSumReal_comm_btree]
  refine listSumReal_congr form fun t2 ht2 => ?_
  obtain ⟨h1x, h2x, h1y, h2y, hx0, hx1, hx2, hy0, hy1, hy2⟩ := hmem t1 ht1 t2 ht2
  obtain ⟨hmx, hmulx⟩ := so3HalfMon_mul hu0 hu1 hu2 h1x h2x hx0 hx1 hx2
  obtain ⟨hmy, hmuly⟩ := so3HalfMon_mul hv0 hv1 hv2 h1y h2y hy0 hy1 hy2
  have hinner : ∀ ix, fin10Tree.sumReal (fun iy =>
      (if mono3Mid t1.1 t2.1 == ix && mono3Mid t1.2.1 t2.2.1 == iy then (t1.2.2 * t2.2.2 : ℝ) else 0)
        * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
      = if mono3Mid t1.1 t2.1 == ix
        then (t1.2.2 * t2.2.2 : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 (mono3Mid t1.2.1 t2.2.1))
        else 0 := fun ix => by
    by_cases hx : (mono3Mid t1.1 t2.1 == ix) = true
    · simp only [hx, Bool.true_and, ite_true]
      have hite : ∀ iy, (if (mono3Mid t1.2.1 t2.2.1 == iy) = true then (t1.2.2 * t2.2.2 : ℝ) else 0)
            * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
          = if mono3Mid t1.2.1 t2.2.1 == iy
            then (t1.2.2 * t2.2.2 : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy) else 0 := fun iy => by
        by_cases hy : (mono3Mid t1.2.1 t2.2.1 == iy) = true <;> simp [hy]
      simp_rw [hite]
      exact fin10Tree_sumReal_ite hmy (fun iy =>
        (t1.2.2 * t2.2.2 : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
    · simp only [hx, Bool.false_and]
      simp [fin10Tree, BTree.sumReal]
  simp_rw [hinner]
  rw [fin10Tree_sumReal_ite hmx (fun ix =>
    (t1.2.2 * t2.2.2 : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 (mono3Mid t1.2.1 t2.2.1)))]
  rw [← hmulx, ← hmuly]
  ring

private theorem abs_prod6_sub_le {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 B ε : ℝ}
    (hB : 0 ≤ B)
    (_ha1 : |a1| ≤ B) (ha2 : |a2| ≤ B) (ha3 : |a3| ≤ B)
    (ha4 : |a4| ≤ B) (ha5 : |a5| ≤ B) (ha6 : |a6| ≤ B)
    (hb1 : |b1| ≤ B) (hb2 : |b2| ≤ B) (hb3 : |b3| ≤ B)
    (hb4 : |b4| ≤ B) (hb5 : |b5| ≤ B) (_hb6 : |b6| ≤ B)
    (hd1 : |a1 - b1| ≤ ε) (hd2 : |a2 - b2| ≤ ε) (hd3 : |a3 - b3| ≤ ε)
    (hd4 : |a4 - b4| ≤ ε) (hd5 : |a5 - b5| ≤ ε) (hd6 : |a6 - b6| ≤ ε) :
    |a1 * a2 * a3 * a4 * a5 * a6 - b1 * b2 * b3 * b4 * b5 * b6| ≤ 6 * B ^ 5 * ε := by
  have htel : a1 * a2 * a3 * a4 * a5 * a6 - b1 * b2 * b3 * b4 * b5 * b6
      = (a1 - b1) * (a2 * a3 * a4 * a5 * a6)
        + b1 * (a2 - b2) * (a3 * a4 * a5 * a6)
        + b1 * b2 * (a3 - b3) * (a4 * a5 * a6)
        + b1 * b2 * b3 * (a4 - b4) * (a5 * a6)
        + b1 * b2 * b3 * b4 * (a5 - b5) * a6
        + b1 * b2 * b3 * b4 * b5 * (a6 - b6) := by ring
  rw [htel]
  have h1 : |(a1 - b1) * (a2 * a3 * a4 * a5 * a6)| ≤ B ^ 5 * ε := by
    simp only [abs_mul]
    have hmul : |a2| * |a3| * |a4| * |a5| * |a6| ≤ B ^ 5 := by
      have p1 : |a2| * |a3| ≤ B * B := mul_le_mul ha2 ha3 (abs_nonneg _) hB
      have p2 : |a2| * |a3| * |a4| ≤ B * B * B := mul_le_mul p1 ha4 (abs_nonneg _) (by positivity)
      have p3 : |a2| * |a3| * |a4| * |a5| ≤ B * B * B * B := mul_le_mul p2 ha5 (abs_nonneg _) (by positivity)
      have p4 : |a2| * |a3| * |a4| * |a5| * |a6| ≤ B * B * B * B * B := mul_le_mul p3 ha6 (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B * B = B ^ 5 by ring]
    calc |a1 - b1| * (|a2| * |a3| * |a4| * |a5| * |a6|)
        ≤ ε * B ^ 5 := mul_le_mul hd1 hmul (by positivity) (le_trans (abs_nonneg _) hd1)
      _ = B ^ 5 * ε := by ring
  have h2 : |b1 * (a2 - b2) * (a3 * a4 * a5 * a6)| ≤ B ^ 5 * ε := by
    simp only [abs_mul]
    have hmul : |b1| * |a3| * |a4| * |a5| * |a6| ≤ B ^ 5 := by
      have p1 : |b1| * |a3| ≤ B * B := mul_le_mul hb1 ha3 (abs_nonneg _) hB
      have p2 : |b1| * |a3| * |a4| ≤ B * B * B := mul_le_mul p1 ha4 (abs_nonneg _) (by positivity)
      have p3 : |b1| * |a3| * |a4| * |a5| ≤ B * B * B * B := mul_le_mul p2 ha5 (abs_nonneg _) (by positivity)
      have p4 : |b1| * |a3| * |a4| * |a5| * |a6| ≤ B * B * B * B * B := mul_le_mul p3 ha6 (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B * B = B ^ 5 by ring]
    calc |b1| * |a2 - b2| * (|a3| * |a4| * |a5| * |a6|)
        = |a2 - b2| * (|b1| * |a3| * |a4| * |a5| * |a6|) := by ring
      _ ≤ ε * B ^ 5 := mul_le_mul hd2 hmul (by positivity) (le_trans (abs_nonneg _) hd2)
      _ = B ^ 5 * ε := by ring
  have h3 : |b1 * b2 * (a3 - b3) * (a4 * a5 * a6)| ≤ B ^ 5 * ε := by
    simp only [abs_mul]
    have hmul : |b1| * |b2| * |a4| * |a5| * |a6| ≤ B ^ 5 := by
      have p1 : |b1| * |b2| ≤ B * B := mul_le_mul hb1 hb2 (abs_nonneg _) hB
      have p2 : |b1| * |b2| * |a4| ≤ B * B * B := mul_le_mul p1 ha4 (abs_nonneg _) (by positivity)
      have p3 : |b1| * |b2| * |a4| * |a5| ≤ B * B * B * B := mul_le_mul p2 ha5 (abs_nonneg _) (by positivity)
      have p4 : |b1| * |b2| * |a4| * |a5| * |a6| ≤ B * B * B * B * B := mul_le_mul p3 ha6 (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B * B = B ^ 5 by ring]
    calc |b1| * |b2| * |a3 - b3| * (|a4| * |a5| * |a6|)
        = |a3 - b3| * (|b1| * |b2| * |a4| * |a5| * |a6|) := by ring
      _ ≤ ε * B ^ 5 := mul_le_mul hd3 hmul (by positivity) (le_trans (abs_nonneg _) hd3)
      _ = B ^ 5 * ε := by ring
  have h4 : |b1 * b2 * b3 * (a4 - b4) * (a5 * a6)| ≤ B ^ 5 * ε := by
    simp only [abs_mul]
    have hmul : |b1| * |b2| * |b3| * |a5| * |a6| ≤ B ^ 5 := by
      have p1 : |b1| * |b2| ≤ B * B := mul_le_mul hb1 hb2 (abs_nonneg _) hB
      have p2 : |b1| * |b2| * |b3| ≤ B * B * B := mul_le_mul p1 hb3 (abs_nonneg _) (by positivity)
      have p3 : |b1| * |b2| * |b3| * |a5| ≤ B * B * B * B := mul_le_mul p2 ha5 (abs_nonneg _) (by positivity)
      have p4 : |b1| * |b2| * |b3| * |a5| * |a6| ≤ B * B * B * B * B := mul_le_mul p3 ha6 (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B * B = B ^ 5 by ring]
    calc |b1| * |b2| * |b3| * |a4 - b4| * (|a5| * |a6|)
        = |a4 - b4| * (|b1| * |b2| * |b3| * |a5| * |a6|) := by ring
      _ ≤ ε * B ^ 5 := mul_le_mul hd4 hmul (by positivity) (le_trans (abs_nonneg _) hd4)
      _ = B ^ 5 * ε := by ring
  have h5 : |b1 * b2 * b3 * b4 * (a5 - b5) * a6| ≤ B ^ 5 * ε := by
    simp only [abs_mul]
    have hmul : |b1| * |b2| * |b3| * |b4| * |a6| ≤ B ^ 5 := by
      have p1 : |b1| * |b2| ≤ B * B := mul_le_mul hb1 hb2 (abs_nonneg _) hB
      have p2 : |b1| * |b2| * |b3| ≤ B * B * B := mul_le_mul p1 hb3 (abs_nonneg _) (by positivity)
      have p3 : |b1| * |b2| * |b3| * |b4| ≤ B * B * B * B := mul_le_mul p2 hb4 (abs_nonneg _) (by positivity)
      have p4 : |b1| * |b2| * |b3| * |b4| * |a6| ≤ B * B * B * B * B := mul_le_mul p3 ha6 (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B * B = B ^ 5 by ring]
    calc |b1| * |b2| * |b3| * |b4| * |a5 - b5| * |a6|
        = |a5 - b5| * (|b1| * |b2| * |b3| * |b4| * |a6|) := by ring
      _ ≤ ε * B ^ 5 := mul_le_mul hd5 hmul (by positivity) (le_trans (abs_nonneg _) hd5)
      _ = B ^ 5 * ε := by ring
  have h6 : |b1 * b2 * b3 * b4 * b5 * (a6 - b6)| ≤ B ^ 5 * ε := by
    simp only [abs_mul]
    have hmul : |b1| * |b2| * |b3| * |b4| * |b5| ≤ B ^ 5 := by
      have p1 : |b1| * |b2| ≤ B * B := mul_le_mul hb1 hb2 (abs_nonneg _) hB
      have p2 : |b1| * |b2| * |b3| ≤ B * B * B := mul_le_mul p1 hb3 (abs_nonneg _) (by positivity)
      have p3 : |b1| * |b2| * |b3| * |b4| ≤ B * B * B * B := mul_le_mul p2 hb4 (abs_nonneg _) (by positivity)
      have p4 : |b1| * |b2| * |b3| * |b4| * |b5| ≤ B * B * B * B * B := mul_le_mul p3 hb5 (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B * B = B ^ 5 by ring]
    calc |b1| * |b2| * |b3| * |b4| * |b5| * |a6 - b6|
        = |a6 - b6| * (|b1| * |b2| * |b3| * |b4| * |b5|) := by ring
      _ ≤ ε * B ^ 5 := mul_le_mul hd6 hmul (by positivity) (le_trans (abs_nonneg _) hd6)
      _ = B ^ 5 * ε := by ring
  have htri1 := abs_add_le
    ((a1 - b1) * (a2 * a3 * a4 * a5 * a6) + b1 * (a2 - b2) * (a3 * a4 * a5 * a6)
      + b1 * b2 * (a3 - b3) * (a4 * a5 * a6) + b1 * b2 * b3 * (a4 - b4) * (a5 * a6)
      + b1 * b2 * b3 * b4 * (a5 - b5) * a6)
    (b1 * b2 * b3 * b4 * b5 * (a6 - b6))
  have htri2 := abs_add_le
    ((a1 - b1) * (a2 * a3 * a4 * a5 * a6) + b1 * (a2 - b2) * (a3 * a4 * a5 * a6)
      + b1 * b2 * (a3 - b3) * (a4 * a5 * a6) + b1 * b2 * b3 * (a4 - b4) * (a5 * a6))
    (b1 * b2 * b3 * b4 * (a5 - b5) * a6)
  have htri3 := abs_add_le
    ((a1 - b1) * (a2 * a3 * a4 * a5 * a6) + b1 * (a2 - b2) * (a3 * a4 * a5 * a6)
      + b1 * b2 * (a3 - b3) * (a4 * a5 * a6))
    (b1 * b2 * b3 * (a4 - b4) * (a5 * a6))
  have htri4 := abs_add_le
    ((a1 - b1) * (a2 * a3 * a4 * a5 * a6) + b1 * (a2 - b2) * (a3 * a4 * a5 * a6))
    (b1 * b2 * (a3 - b3) * (a4 * a5 * a6))
  have htri5 := abs_add_le
    ((a1 - b1) * (a2 * a3 * a4 * a5 * a6))
    (b1 * (a2 - b2) * (a3 * a4 * a5 * a6))
  linarith

/-- Grouping triples `(a, b, c) ∈ (Fin 3)^3` by monomial index `ix ∈ 0..9` matches `so3Triples`. -/
private theorem sum_fin3_triples_eq (u0 u1 u2 : ℝ) (g : Nat → Nat → Nat → ℝ) :
    fin10Tree.sumReal (fun ix =>
      listSumReal (fun t => g t.1 t.2.1 t.2.2) (so3Triples ix) * so3Mon u0 u1 u2 ix)
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (if a = 0 then u0 else if a = 1 then u1 else u2)
            * (if b = 0 then u0 else if b = 1 then u1 else u2)
            * (if c = 0 then u0 else if c = 1 then u1 else u2)
            * g a.val b.val c.val := by
  simp only [fin10Tree, BTree.sumReal, so3Triples, listSumReal, so3Mon, mono3Exp,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- **Certified Level-6 upper bound for `SO(3)₅`:** `ladderConst so3_5_S 3 ≤ 444 / 1000`. -/
theorem so3_5_ladderConst_3_le : ladderConst so3_5_S 3 ≤ (444 / 1000 : ℝ) := by
  have hne : (Set.range fun pq : Anamnesis.Dist (Fin 3) × Anamnesis.Dist (Fin 3) =>
      ladderVal so3_5_S pq.1 pq.2 3).Nonempty := by
    let p0 : Anamnesis.Dist (Fin 3) :=
      ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
    exact ⟨_, ⟨(p0, p0), rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨p, q⟩, rfl⟩
  set u0 : ℝ := (p.val 0) ^ ((1 : ℝ) / 3)
  set u1 : ℝ := (p.val 1) ^ ((1 : ℝ) / 3)
  set u2 : ℝ := (p.val 2) ^ ((1 : ℝ) / 3)
  set v0 : ℝ := (q.val 0) ^ ((1 : ℝ) / 3)
  set v1 : ℝ := (q.val 1) ^ ((1 : ℝ) / 3)
  set v2 : ℝ := (q.val 2) ^ ((1 : ℝ) / 3)
  have hp : ∀ a : Fin 3, 0 ≤ p.val a := p.nonneg
  have hq : ∀ x : Fin 3, 0 ≤ q.val x := q.nonneg
  have hpsum : p.val 0 + p.val 1 + p.val 2 = 1 := by
    simpa [Fin.sum_univ_three] using p.sum_eq_one
  have hqsum : q.val 0 + q.val 1 + q.val 2 = 1 := by
    simpa [Fin.sum_univ_three] using q.sum_eq_one
  have hp_le : ∀ a : Fin 3, p.val a ≤ 1 := fun a => by
    fin_cases a <;> dsimp <;> linarith [hp 0, hp 1, hp 2]
  have hq_le : ∀ x : Fin 3, q.val x ≤ 1 := fun x => by
    fin_cases x <;> dsimp <;> linarith [hq 0, hq 1, hq 2]
  have hu_nn : 0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u2 :=
    ⟨Real.rpow_nonneg (hp 0) _, Real.rpow_nonneg (hp 1) _, Real.rpow_nonneg (hp 2) _⟩
  have hv_nn : 0 ≤ v0 ∧ 0 ≤ v1 ∧ 0 ≤ v2 :=
    ⟨Real.rpow_nonneg (hq 0) _, Real.rpow_nonneg (hq 1) _, Real.rpow_nonneg (hq 2) _⟩
  have hu_le : u0 ≤ 1 ∧ u1 ≤ 1 ∧ u2 ≤ 1 :=
    ⟨Real.rpow_le_one (hp 0) (hp_le 0) (by positivity),
     Real.rpow_le_one (hp 1) (hp_le 1) (by positivity),
     Real.rpow_le_one (hp 2) (hp_le 2) (by positivity)⟩
  have hv_le : v0 ≤ 1 ∧ v1 ≤ 1 ∧ v2 ≤ 1 :=
    ⟨Real.rpow_le_one (hq 0) (hq_le 0) (by positivity),
     Real.rpow_le_one (hq 1) (hq_le 1) (by positivity),
     Real.rpow_le_one (hq 2) (hq_le 2) (by positivity)⟩
  have hu_cub : u0 ^ 3 = p.val 0 ∧ u1 ^ 3 = p.val 1 ∧ u2 ^ 3 = p.val 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (hp _)]; norm_num)
  have hv_cub : v0 ^ 3 = q.val 0 ∧ v1 ^ 3 = q.val 1 ∧ v2 ^ 3 = q.val 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (hq _)]; norm_num)
  -- 1. SOS polynomial is ≥ 0
  have hsos_nn : 0 ≤ fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
      ((400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
        * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))) := by
    have hfac : fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        ((400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
          * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
        = (400000000000000000000000000 : ℝ) * fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
            (so3SOSCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))) := by
      rw [← BTree.sumReal_mul_left]
      refine BTree.sumReal_congr fin10Tree fun ix => ?_
      rw [← BTree.sumReal_mul_left]
      refine BTree.sumReal_congr fin10Tree fun iy => by ring
    rw [hfac]
    refine mul_nonneg (by positivity) ?_
    have hcomm : fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        (so3SOSCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
        = so3SOSFormsTree.sumReal (fun form =>
            fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
              (so3FormCoeff ix iy form : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))) := by
      have hstep : ∀ ix iy, (so3SOSCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
          = so3SOSFormsTree.sumReal (fun form =>
              (so3FormCoeff ix iy form : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)) := by
        intro ix iy
        unfold so3SOSCoeff
        rw [BTree.sumInt_cast, ← BTree.sumReal_mul_right]
      simp_rw [hstep]
      have h1 : ∀ ix, fin10Tree.sumReal (fun iy =>
          so3SOSFormsTree.sumReal (fun form =>
            (so3FormCoeff ix iy form : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
          = so3SOSFormsTree.sumReal (fun form =>
              fin10Tree.sumReal (fun iy =>
                (so3FormCoeff ix iy form : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))) :=
        fun ix => BTree.sumReal_comm _ fin10Tree so3SOSFormsTree
      simp_rw [h1]
      exact BTree.sumReal_comm _ fin10Tree so3SOSFormsTree
    rw [hcomm]
    refine BTree.sumReal_nonneg_of_allB so3SOSFormsTree so3SOSParityOk_true fun form hok => ?_
    rw [so3Form_eval_eq_sq hu_nn.1 hu_nn.2.1 hu_nn.2.2 hv_nn.1 hv_nn.2.1 hv_nn.2.2 form hok]
    exact sq_nonneg _
  -- 2. Define the rational-matrix 6-fold sum `valQ` and match `so3TargetCoeff`
  let Qmat : Fin 3 → Fin 3 → ℝ := fun i j => (so3Q6 i.val j.val : ℝ) / 1000000
  let valQ : ℝ :=
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
      (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
        * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
        * (Qmat a x * Qmat b x * Qmat b y * Qmat c y * Qmat c z * Qmat a z)
  have htarget : fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
      (so3TargetCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
      = (1000000000000000000000000000000000000 : ℝ) * ((440 / 1000 : ℝ) - valQ) := by
    have hsplit : ∀ ix iy, (so3TargetCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
        = (if (ix == 0 || ix == 3 || ix == 9) && (iy == 0 || iy == 3 || iy == 9)
            then (440000000000000000000000000000000000 : ℝ) else 0)
            * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
          - (listSumReal (fun t1 => listSumReal (fun t2 =>
              (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
                * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
              (so3Triples iy)) (so3Triples ix)) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy) := by
      intro ix iy
      unfold so3TargetCoeff
      rw [Int.cast_sub, sub_mul]
      congr 1
      · by_cases hc : ((ix == 0 || ix == 3 || ix == 9) && (iy == 0 || iy == 3 || iy == 9)) = true
        · simp [hc]
        · simp [hc]
      · congr 1
        rw [listSumInt_cast]
        refine listSumReal_congr (so3Triples ix) fun t1 _ => ?_
        rw [listSumInt_cast]
        refine listSumReal_congr (so3Triples iy) fun t2 _ => ?_
        push_cast; rfl
    simp_rw [hsplit]
    have hsub1 : ∀ ix, fin10Tree.sumReal (fun iy =>
        (if (ix == 0 || ix == 3 || ix == 9) && (iy == 0 || iy == 3 || iy == 9)
          then (440000000000000000000000000000000000 : ℝ) else 0)
          * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
        - (listSumReal (fun t1 => listSumReal (fun t2 =>
            (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
              * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
            (so3Triples iy)) (so3Triples ix)) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
        = fin10Tree.sumReal (fun iy =>
            (if (ix == 0 || ix == 3 || ix == 9) && (iy == 0 || iy == 3 || iy == 9)
              then (440000000000000000000000000000000000 : ℝ) else 0)
              * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
          - fin10Tree.sumReal (fun iy =>
            (listSumReal (fun t1 => listSumReal (fun t2 =>
              (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
                * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
              (so3Triples iy)) (so3Triples ix)) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)) :=
      fun ix => BTree.sumReal_sub _ _ fin10Tree
    simp_rw [hsub1]
    rw [BTree.sumReal_sub]
    have hbase : fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        (if (ix == 0 || ix == 3 || ix == 9) && (iy == 0 || iy == 3 || iy == 9)
          then (440000000000000000000000000000000000 : ℝ) else 0)
          * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
        = (1000000000000000000000000000000000000 : ℝ) * (440 / 1000 : ℝ) := by
      simp only [fin10Tree, BTree.sumReal, so3Mon, mono3Exp]
      norm_num
      have h1 : (u0 ^ 3 + u1 ^ 3 + u2 ^ 3) * (v0 ^ 3 + v1 ^ 3 + v2 ^ 3) = 1 := by
        rw [hu_cub.1, hu_cub.2.1, hu_cub.2.2, hv_cub.1, hv_cub.2.1, hv_cub.2.2, hpsum, hqsum]
        norm_num
      nlinarith
    have hsum6 : fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        (listSumReal (fun t1 => listSumReal (fun t2 =>
          (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
            * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
          (so3Triples iy)) (so3Triples ix)) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
        = (1000000000000000000000000000000000000 : ℝ) * valQ := by
      have hinner : ∀ ix, fin10Tree.sumReal (fun iy =>
          (listSumReal (fun t1 => listSumReal (fun t2 =>
            (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
              * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
            (so3Triples iy)) (so3Triples ix)) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
          = listSumReal (fun t1 =>
              fin10Tree.sumReal (fun iy =>
                listSumReal (fun t2 =>
                  (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
                    * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
                  (so3Triples iy) * so3Mon v0 v1 v2 iy))
              (so3Triples ix) * so3Mon u0 u1 u2 ix := fun ix => by
        rw [← listSumReal_mul_right]
        have hstep : ∀ iy,
            listSumReal (fun t1 => listSumReal (fun t2 =>
              (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
                * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
              (so3Triples iy)) (so3Triples ix) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)
            = listSumReal (fun t1 =>
                listSumReal (fun t2 =>
                  (so3Q6 t1.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.1 : ℝ) * (so3Q6 t1.2.1 t2.2.1 : ℝ)
                    * (so3Q6 t1.2.2 t2.2.1 : ℝ) * (so3Q6 t1.2.2 t2.2.2 : ℝ) * (so3Q6 t1.1 t2.2.2 : ℝ))
                  (so3Triples iy) * so3Mon v0 v1 v2 iy * so3Mon u0 u1 u2 ix) (so3Triples ix) := by
          intro iy
          rw [← listSumReal_mul_right]
          refine listSumReal_congr (so3Triples ix) fun t1 _ => by ring
        simp_rw [hstep]
        rw [listSumReal_comm_btree]
        refine listSumReal_congr (so3Triples ix) fun t1 _ => ?_
        exact BTree.sumReal_mul_right _ _ fin10Tree
      simp_rw [hinner]
      have hinner2 : ∀ a b c : Nat,
          fin10Tree.sumReal (fun iy =>
            listSumReal (fun t2 =>
              (so3Q6 a t2.1 : ℝ) * (so3Q6 b t2.1 : ℝ) * (so3Q6 b t2.2.1 : ℝ)
                * (so3Q6 c t2.2.1 : ℝ) * (so3Q6 c t2.2.2 : ℝ) * (so3Q6 a t2.2.2 : ℝ))
              (so3Triples iy) * so3Mon v0 v1 v2 iy)
          = ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
              (if x = 0 then v0 else if x = 1 then v1 else v2)
                * (if y = 0 then v0 else if y = 1 then v1 else v2)
                * (if z = 0 then v0 else if z = 1 then v1 else v2)
                * ((so3Q6 a x.val : ℝ) * (so3Q6 b x.val : ℝ) * (so3Q6 b y.val : ℝ)
                    * (so3Q6 c y.val : ℝ) * (so3Q6 c z.val : ℝ) * (so3Q6 a z.val : ℝ)) :=
        fun a b c => sum_fin3_triples_eq v0 v1 v2 (fun x y z =>
          (so3Q6 a x : ℝ) * (so3Q6 b x : ℝ) * (so3Q6 b y : ℝ)
            * (so3Q6 c y : ℝ) * (so3Q6 c z : ℝ) * (so3Q6 a z : ℝ))
      simp_rw [hinner2]
      rw [sum_fin3_triples_eq u0 u1 u2 (fun a b c =>
        ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
          (if x = 0 then v0 else if x = 1 then v1 else v2)
            * (if y = 0 then v0 else if y = 1 then v1 else v2)
            * (if z = 0 then v0 else if z = 1 then v1 else v2)
            * ((so3Q6 a x.val : ℝ) * (so3Q6 b x.val : ℝ) * (so3Q6 b y.val : ℝ)
                * (so3Q6 c y.val : ℝ) * (so3Q6 c z.val : ℝ) * (so3Q6 a z.val : ℝ)))]
      simp only [valQ, Qmat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      have hua : (if a = 0 then u0 else if a = 1 then u1 else u2) = (p.val a) ^ ((1 : ℝ) / 3) := by
        fin_cases a <;> rfl
      have hub : (if b = 0 then u0 else if b = 1 then u1 else u2) = (p.val b) ^ ((1 : ℝ) / 3) := by
        fin_cases b <;> rfl
      have huc : (if c = 0 then u0 else if c = 1 then u1 else u2) = (p.val c) ^ ((1 : ℝ) / 3) := by
        fin_cases c <;> rfl
      have hvx : (if x = 0 then v0 else if x = 1 then v1 else v2) = (q.val x) ^ ((1 : ℝ) / 3) := by
        fin_cases x <;> rfl
      have hvy : (if y = 0 then v0 else if y = 1 then v1 else v2) = (q.val y) ^ ((1 : ℝ) / 3) := by
        fin_cases y <;> rfl
      have hvz : (if z = 0 then v0 else if z = 1 then v1 else v2) = (q.val z) ^ ((1 : ℝ) / 3) := by
        fin_cases z <;> rfl
      rw [hua, hub, huc, hvx, hvy, hvz]
      ring
    rw [hbase, hsum6]; ring
  -- 3. SOS residual bound: valQ ≤ 442 / 1000
  have hmon_le : ∀ ix iy, 0 ≤ so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy ∧
      so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy ≤ 1 := fun ix iy => by
    have hmu : 0 ≤ so3Mon u0 u1 u2 ix ∧ so3Mon u0 u1 u2 ix ≤ 1 := by
      unfold so3Mon
      refine ⟨mul_nonneg (mul_nonneg (pow_nonneg hu_nn.1 _) (pow_nonneg hu_nn.2.1 _))
        (pow_nonneg hu_nn.2.2 _), ?_⟩
      exact prod_le_one
        (prod_le_one (pow_le_one₀ hu_nn.1 hu_le.1) (pow_nonneg hu_nn.2.1 _) (pow_le_one₀ hu_nn.2.1 hu_le.2.1))
        (pow_nonneg hu_nn.2.2 _) (pow_le_one₀ hu_nn.2.2 hu_le.2.2)
    have hmv : 0 ≤ so3Mon v0 v1 v2 iy ∧ so3Mon v0 v1 v2 iy ≤ 1 := by
      unfold so3Mon
      refine ⟨mul_nonneg (mul_nonneg (pow_nonneg hv_nn.1 _) (pow_nonneg hv_nn.2.1 _))
        (pow_nonneg hv_nn.2.2 _), ?_⟩
      exact prod_le_one
        (prod_le_one (pow_le_one₀ hv_nn.1 hv_le.1) (pow_nonneg hv_nn.2.1 _) (pow_le_one₀ hv_nn.2.1 hv_le.2.1))
        (pow_nonneg hv_nn.2.2 _) (pow_le_one₀ hv_nn.2.2 hv_le.2.2)
    exact ⟨mul_nonneg hmu.1 hmv.1, prod_le_one hmu.2 hmv.1 hmv.2⟩
  have herr_le : -(so3SOSErrTotal : ℝ) ≤
      fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        ((so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
          * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))) := by
    have hcast : (so3SOSErrTotal : ℝ) = fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        |(so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ)|)) := by
      unfold so3SOSErrTotal so3RowErr
      rw [BTree.sumInt_cast]
      refine BTree.sumReal_congr fin10Tree fun ix => ?_
      rw [BTree.sumInt_cast]
      refine BTree.sumReal_congr fin10Tree fun iy => ?_
      rw [natAbs_int_cast_eq_abs]; push_cast; rfl
    rw [hcast]
    have hneg : -fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
        |(so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ)|))
        = fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
            -|(so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ)|)) := by
      rw [BTree.sumReal_neg]
      exact BTree.sumReal_congr fin10Tree fun ix => BTree.sumReal_neg _ fin10Tree
    rw [hneg]
    refine BTree.sumReal_le_sumReal fin10Tree fun ix =>
      BTree.sumReal_le_sumReal fin10Tree fun iy => ?_
    obtain ⟨hm0, hm1⟩ := hmon_le ix iy
    set d : ℝ := (so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ)
    have habs : -|d| ≤ d := neg_abs_le d
    nlinarith [abs_nonneg d]
  have hdiff : fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
      ((so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
        * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
      = fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
          (so3TargetCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)))
        - fin10Tree.sumReal (fun ix => fin10Tree.sumReal (fun iy =>
          ((400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
            * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))) := by
    have h1 : ∀ ix, fin10Tree.sumReal (fun iy =>
        ((so3TargetCoeff ix iy : ℝ) - (400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
          * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
        = fin10Tree.sumReal (fun iy =>
            (so3TargetCoeff ix iy : ℝ) * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy))
          - fin10Tree.sumReal (fun iy =>
            ((400000000000000000000000000 : ℝ) * (so3SOSCoeff ix iy : ℝ))
              * (so3Mon u0 u1 u2 ix * so3Mon v0 v1 v2 iy)) := fun ix => by
      rw [← BTree.sumReal_sub]
      refine BTree.sumReal_congr fin10Tree fun iy => by ring
    simp_rw [h1]
    exact BTree.sumReal_sub _ _ fin10Tree
  have herr_num : (so3SOSErrTotal : ℝ) ≤ 2000000000000000000000000000000000 := by
    exact_mod_cast so3SOSErrTotal_le
  have hvalQ_le : valQ ≤ 442 / 1000 := by linarith
  -- 4. Perturbation bound |ladderVal so3_5_S p q 3 - valQ| ≤ 2 / 1000
  obtain ⟨hent_diff, hent_S, hent_Q⟩ := so3_5_entry_bounds
  have hMsym : ∀ i j : Fin 3, so3Real i j = so3Real j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hpert : ladderVal so3_5_S p q 3 - valQ ≤ 2 / 1000 := by
    rw [ladderVal_three_real_symm so3_5_S so3Real so3_5_S_eq_so3Real hMsym p q]
    have hsub_sum :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
          (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
            * (so3Real a x * so3Real b x * so3Real b y * so3Real c y * so3Real c z * so3Real a z)) - valQ
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
          (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
            * (so3Real a x * so3Real b x * so3Real b y * so3Real c y * so3Real c z * so3Real a z
                - Qmat a x * Qmat b x * Qmat b y * Qmat c y * Qmat c z * Qmat a z) := by
      simp only [valQ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hsub_sum]
    have hterm : ∀ a b c x y z : Fin 3,
        (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
          * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
          * (so3Real a x * so3Real b x * so3Real b y * so3Real c y * so3Real c z * so3Real a z
              - Qmat a x * Qmat b x * Qmat b y * Qmat c y * Qmat c z * Qmat a z)
        ≤ 6 * (3 / 4 : ℝ) ^ 5 * (5 / 10000000) := by
      intro a b c x y z
      have hprod_le :
          (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
          ≤ 1 := by
        have hpa : 0 ≤ (p.val a) ^ ((1 : ℝ) / 3) ∧ (p.val a) ^ ((1 : ℝ) / 3) ≤ 1 :=
          ⟨Real.rpow_nonneg (hp a) _, Real.rpow_le_one (hp a) (hp_le a) (by positivity)⟩
        have hpb : 0 ≤ (p.val b) ^ ((1 : ℝ) / 3) ∧ (p.val b) ^ ((1 : ℝ) / 3) ≤ 1 :=
          ⟨Real.rpow_nonneg (hp b) _, Real.rpow_le_one (hp b) (hp_le b) (by positivity)⟩
        have hpc : 0 ≤ (p.val c) ^ ((1 : ℝ) / 3) ∧ (p.val c) ^ ((1 : ℝ) / 3) ≤ 1 :=
          ⟨Real.rpow_nonneg (hp c) _, Real.rpow_le_one (hp c) (hp_le c) (by positivity)⟩
        have hqx : 0 ≤ (q.val x) ^ ((1 : ℝ) / 3) ∧ (q.val x) ^ ((1 : ℝ) / 3) ≤ 1 :=
          ⟨Real.rpow_nonneg (hq x) _, Real.rpow_le_one (hq x) (hq_le x) (by positivity)⟩
        have hqy : 0 ≤ (q.val y) ^ ((1 : ℝ) / 3) ∧ (q.val y) ^ ((1 : ℝ) / 3) ≤ 1 :=
          ⟨Real.rpow_nonneg (hq y) _, Real.rpow_le_one (hq y) (hq_le y) (by positivity)⟩
        have hqz : 0 ≤ (q.val z) ^ ((1 : ℝ) / 3) ∧ (q.val z) ^ ((1 : ℝ) / 3) ≤ 1 :=
          ⟨Real.rpow_nonneg (hq z) _, Real.rpow_le_one (hq z) (hq_le z) (by positivity)⟩
        have w1 : (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) ≤ 1 :=
          prod_le_one hpa.2 hpb.1 hpb.2
        have w2 : (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3) ≤ 1 :=
          prod_le_one w1 hpc.1 hpc.2
        have w3 : (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) ≤ 1 := prod_le_one w2 hqx.1 hqx.2
        have w4 : (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) ≤ 1 := prod_le_one w3 hqy.1 hqy.2
        exact prod_le_one w4 hqz.1 hqz.2
      have hprod_nn :
          0 ≤ (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (hp a) _) (Real.rpow_nonneg (hp b) _))
          (Real.rpow_nonneg (hp c) _)) (Real.rpow_nonneg (hq x) _))
          (Real.rpow_nonneg (hq y) _)) (Real.rpow_nonneg (hq z) _)
      have hd := abs_prod6_sub_le (B := 3 / 4) (ε := 5 / 10000000) (by norm_num)
        (hent_S a x) (hent_S b x) (hent_S b y) (hent_S c y) (hent_S c z) (hent_S a z)
        (hent_Q a x) (hent_Q b x) (hent_Q b y) (hent_Q c y) (hent_Q c z) (hent_Q a z)
        (hent_diff a x) (hent_diff b x) (hent_diff b y) (hent_diff c y) (hent_diff c z) (hent_diff a z)
      have hd_le : so3Real a x * so3Real b x * so3Real b y * so3Real c y * so3Real c z * so3Real a z
          - Qmat a x * Qmat b x * Qmat b y * Qmat c y * Qmat c z * Qmat a z
          ≤ 6 * (3 / 4 : ℝ) ^ 5 * (5 / 10000000) := (abs_le.mp hd).2
      nlinarith
    have hsum_le :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
          (p.val a) ^ ((1 : ℝ) / 3) * (p.val b) ^ ((1 : ℝ) / 3) * (p.val c) ^ ((1 : ℝ) / 3)
            * (q.val x) ^ ((1 : ℝ) / 3) * (q.val y) ^ ((1 : ℝ) / 3) * (q.val z) ^ ((1 : ℝ) / 3)
            * (so3Real a x * so3Real b x * so3Real b y * so3Real c y * so3Real c z * so3Real a z
                - Qmat a x * Qmat b x * Qmat b y * Qmat c y * Qmat c z * Qmat a z))
        ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ∑ _c : Fin 3, ∑ _x : Fin 3, ∑ _y : Fin 3, ∑ _z : Fin 3,
          (6 * (3 / 4 : ℝ) ^ 5 * (5 / 10000000)) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
          hterm a b c x y z
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    norm_num at hsum_le
    linarith
  linarith

/-- Strict separation below `4 / 9 = exp(-(2 log 3 - 2 log 2))`:
`ladderConst so3_5_S 3 < 4 / 9`. -/
theorem so3_5_ladderConst_3_lt_four_ninths : ladderConst so3_5_S 3 < (4 / 9 : ℝ) :=
  lt_of_le_of_lt so3_5_ladderConst_3_le (by norm_num)

end SO3Bounds

end Synora
