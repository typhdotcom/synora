module

public import Incomplete.ClEnv
public import Incomplete.Diag
public import Incomplete.Int.Gluing
public import Incomplete.Obj.BChecker
public import Incomplete.Obj.Fields
public import Incomplete.Obj.Ineq
public import Incomplete.Obj.Numeral
public import Synora.HorizonQuadrants

/-!
# Zero-Decoupling Internal `natEnv` vs. `clEnv` Separation for the Four-Quadrant Witnesses

Bridges Mathlib's computability library (`Nat.Primrec`, `Primrec`, `Computable`) and the
object-theory proof systems (`Incomplete.natEnv` and `Incomplete.clEnv`) with zero witness
decoupling:

1. **Two-Way Extensional Equivalence (`Nat.Primrec ↔ Incomplete.PR`):**
   - `primrec_pr_eval`: every `f : Incomplete.PR` evaluates via a Mathlib `Primrec` function on
     `List ℕ` (so `bchkNum natT` and numeral instantiation `encExpr (Q m N)` are `Primrec` in
     Mathlib for computable dovetailing).
   - `exists_pr_of_nat_primrec`: every Mathlib `Nat.Primrec` function compiles bit-for-bit into
     an `Incomplete.PR` code computing the identical function (`nat_primrec_iff_exists_pr`).

2. **General Constructive `Π⁰₃` Skolem-Extraction Theorem (`natEnv_pi03_skolem_computable`):**
   For every `r : Incomplete.PR`, if `BProvable natEnv (∀ₒ m, ∃ₒ N, ∀ₒ n, ev r [m, N, n] =ₒ 0)`
   (syntactically a `Π⁰₃` presentation: three alternating unbounded quantifier blocks over a
   primitive recursive matrix), then there exists a total `Computable` Skolem function `M : ℕ → ℕ`
   such that `∀ m n, r.eval [m, M m, n] = 0` (via `bex_property`, `bchkNum_complete`, computable
   dovetailing over `bchkNum natT`, and `Π⁰₁` reflection via `ev_lits` + `bconsistent`).
   (Individual relations `r` may admit lower-complexity classical equivalents—e.g. a `Σ⁰₁` case
   split for `baireBranchRelPR`—distinct from the uniform syntactic `Π⁰₃` schema `pi03Sentence r`.)

3. **Shared-Witness Internal `clEnv \ natEnv` Separations:**
   Using the exact `Incomplete.PR` compilation of Mathlib's `firstHalt`, `haltingDepth`, and
   `baireTree` (with `leastHaltPR` giving 3-line internal uniqueness):
   - **Halting-Depth Modulus Task:** `BProvable clEnv` AND `¬ BProvable natEnv` for both the
     direct implication `∀ₒ m, ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ m ≤ₒ ev haltingDepthPR [n]` and its
     syntactic `Π⁰₃` PR presentation `pi03Sentence modRelPR`, tied explicitly to the `4 * m` /
     `2 * m` operational face-transcript and uniform Choi error bounds of `iidHappyTreeChannel`.
   - **Baire Branch Task:** `BProvable clEnv` AND `¬ BProvable natEnv` for `pi03Sentence
     baireBranchRelPR`, whose external Skolem functions are *identically* the branches of
     `baireTree`.
   - **Kleene Leftmost-Branch Coordinate Task:** `BProvable clEnv` AND `¬ BProvable natEnv` for
     `pi03Sentence kleeneLeftmostRelPR`, compiled directly from the exact `evaln` diagonal of
     `kleeneTree` (zero output forces `true`, positive output forces `false`, unconstrained
     divergent coordinate takes `false` on the leftmost branch). Because `natEnv`/`clEnv` are
     first-order arithmetic over `ℕ` (without second-order quantification over arbitrary functions
     `ℕ → Bool`), the internal sentence expresses first-order coordinate witness existence
     (`∀ₒ e, ∃ₒ w, ∀ₒ s, ...`, syntactically `Π⁰₃` and classically equivalent per coordinate to
     the `Σ⁰₁` zero-halting decision), while externally its Skolem functions determine the
     unique leftmost infinite branch of `kleeneTree` via `e ↦ decide (w e ≠ 0)`.
-/

@[expose] public section

namespace Synora
namespace InternalHorizon

open Lean4Lean Incomplete Incomplete.Obj Incomplete.PR Incomplete.Gluing
open Synora.HorizonQuadrants Anamnesis Parallaxis.Quantum
open Nat.Partrec (Code)
open Nat.Partrec.Code

instance : ObjEnv (bounded clEnv) := .bounded hasNat_clEnv clEnv_ordered

/-! ## Part 1: Two-Way Extensional Equivalence `Nat.Primrec ↔ Incomplete.PR` -/

/-- Valuation on `ℕ → ℕ` backed by a finite list of arguments padded with `0`. -/
def valOfList (l : List ℕ) : Incomplete.Val :=
  fun i => l.getD i 0

private theorem valOfList_cons (a : ℕ) (l : List ℕ) :
    vcons a (valOfList l) = valOfList (a :: l) := by
  funext i; cases i <;> rfl

private theorem tl_valOfList (l : List ℕ) :
    tl (valOfList l) = valOfList l.tail := by
  funext i; cases l <;> rfl

/-- **Direction 1 (`Incomplete.PR → Mathlib Primrec`):**
Every `Incomplete.PR` code evaluates via a Mathlib `Primrec` function on argument lists. -/
theorem primrec_pr_eval (f : PR) : Primrec fun l : List ℕ => f.eval (valOfList l) := by
  induction f with
  | zero =>
    exact Primrec.const 0
  | var i =>
    have hget : Primrec fun l : List ℕ => (l[i]?).getD 0 :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const i))
        (Primrec.const 0)
    exact hget.of_eq fun l => by simp [PR.eval, valOfList, List.getD_eq_getElem?_getD]
  | succ f ih =>
    exact Primrec.succ.comp ih
  | push h g ihh ihg =>
    refine (ihg.comp (Primrec.list_cons.comp ihh Primrec.id)).of_eq fun l => ?_
    simp only [PR.eval, valOfList_cons, id_eq]
  | prec g h ihg ihh =>
    have harg0 : Primrec fun l : List ℕ => l.getD 0 0 :=
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
        (Primrec.const 0)).of_eq fun l => by simp [List.getD_eq_getElem?_getD]
    have hbase : Primrec fun l : List ℕ => g.eval (valOfList l.tail) :=
      ihg.comp Primrec.list_tail
    have hstep : Primrec fun p : List ℕ × ℕ × ℕ =>
        h.eval (valOfList (p.2.2 :: p.2.1 :: p.1.tail)) :=
      ihh.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_tail.comp Primrec.fst)))
    refine (Primrec.nat_rec' harg0 hbase hstep.to₂).of_eq fun l => ?_
    simp only [PR.eval, tl_valOfList]
    have h0 : valOfList l 0 = l.getD 0 0 := rfl
    rw [h0]
    generalize l.getD 0 0 = n
    induction n with
    | zero => rfl
    | succ y ihy =>
      simp only [recNat_succ, ihy, valOfList_cons]

/-- `Incomplete.PR` code computing Mathlib's `Nat.pair a b = if a < b then b*b + a else a*a + a + b`. -/
def mathPairC : PR :=
  ifz (leq (PR.succ (.var 0)) (.var 1))
    (comp2 addC (comp2 mulC (.var 1) (.var 1)) (.var 0))
    (comp2 addC (comp2 addC (comp2 mulC (.var 0) (.var 0)) (.var 0)) (.var 1))

theorem mathPairC_computes : Computes2 mathPairC Nat.pair := by
  intro ρ
  simp only [mathPairC, eval_ifz, eval_leq, eval_succ, eval_var,
    eval_comp2 addC_computes, eval_comp2 mulC_computes, Nat.pair]
  by_cases h : ρ 0 < ρ 1
  · have hsub : ρ 0 + 1 - ρ 1 = 0 := by omega
    simp [h, hsub]
  · have hsub : ρ 0 + 1 - ρ 1 ≠ 0 := by omega
    simp [h, hsub]

/-- `Incomplete.PR` code computing `Nat.sqrt n` by primitive recursion up to `n`. -/
def mathSqrtC : PR :=
  PR.prec PR.zero
    (ifz (leq (comp2 mulC (PR.succ (.var 0)) (PR.succ (.var 0))) (PR.succ (.var 1)))
      (PR.succ (.var 0))
      (.var 0))

private theorem mathSqrt_rec_spec (n : ℕ) :
    let r := recNat 0 (fun y r => if (r + 1) * (r + 1) - (y + 1) = 0 then r + 1 else r) n
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction n with
  | zero => simp [recNat]
  | succ y ih =>
    obtain ⟨hlo, hhi⟩ := ih
    simp only [recNat_succ]
    set r := recNat 0 (fun y r => if (r + 1) * (r + 1) - (y + 1) = 0 then r + 1 else r) y
    by_cases h : (r + 1) * (r + 1) ≤ y + 1
    · have h0 : (r + 1) * (r + 1) - (y + 1) = 0 := by omega
      simp only [h0, ↓reduceIte]
      exact ⟨h, by nlinarith⟩
    · have hne : (r + 1) * (r + 1) - (y + 1) ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨by omega, by omega⟩

theorem mathSqrtC_computes : Computes1 mathSqrtC Nat.sqrt := by
  intro ρ
  have hrec : mathSqrtC.eval ρ =
      recNat 0 (fun y r => if (r + 1) * (r + 1) - (y + 1) = 0 then r + 1 else r) (ρ 0) := by
    simp only [mathSqrtC, PR.eval]
    congr 1
    funext y r
    simp only [eval_ifz, eval_leq, eval_comp2 mulC_computes, eval_succ, eval_var, vcons_zero,
      vcons_succ]
  rw [hrec]
  have hspec := mathSqrt_rec_spec (ρ 0)
  exact Nat.le_antisymm (Nat.le_sqrt.mpr hspec.1)
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa only [Nat.succ_eq_add_one, sq] using hspec.2)))

/-- `Incomplete.PR` code computing `(Nat.unpair n).1`. -/
def mathLeftC : PR :=
  PR.push mathSqrtC
    (let s := PR.var 0
     let n := PR.var 1
     let d := leq n (comp2 mulC s s)
     ifz (leq (PR.succ d) s) d s)

/-- `Incomplete.PR` code computing `(Nat.unpair n).2`. -/
def mathRightC : PR :=
  PR.push mathSqrtC
    (let s := PR.var 0
     let n := PR.var 1
     let d := leq n (comp2 mulC s s)
     ifz (leq (PR.succ d) s) s (leq d s))

theorem mathLeftC_computes : Computes1 mathLeftC (fun n => n.unpair.1) := by
  intro ρ
  rw [mathLeftC, PR.eval, mathSqrtC_computes]
  simp only [eval_ifz, eval_leq, eval_succ, eval_comp2 mulC_computes, eval_var,
    vcons_zero, vcons_succ, Nat.unpair]
  set s := Nat.sqrt (ρ 0)
  by_cases h : ρ 0 - s * s < s
  · have h0 : ρ 0 - s * s + 1 - s = 0 := by omega
    simp [h, h0]
  · have hne : ρ 0 - s * s + 1 - s ≠ 0 := by omega
    simp [h, hne]

theorem mathRightC_computes : Computes1 mathRightC (fun n => n.unpair.2) := by
  intro ρ
  rw [mathRightC, PR.eval, mathSqrtC_computes]
  simp only [eval_ifz, eval_leq, eval_succ, eval_comp2 mulC_computes, eval_var,
    vcons_zero, vcons_succ, Nat.unpair]
  set s := Nat.sqrt (ρ 0)
  by_cases h : ρ 0 - s * s < s
  · have h0 : ρ 0 - s * s + 1 - s = 0 := by omega
    simp [h, h0]
  · have hne : ρ 0 - s * s + 1 - s ≠ 0 := by omega
    simp [h, hne]

private theorem bnd_ren_le :
    ∀ (f : PR) (ρ : ℕ → ℕ) (k n : ℕ), Obj.bnd f ≤ k → (∀ i < k, ρ i < n) → Obj.bnd (PR.ren ρ f) ≤ n
  | .zero, _, _, _, _, _ => Nat.zero_le _
  | .var i, ρ, k, n, h, hρ => hρ i h
  | .succ f, ρ, k, n, h, hρ => bnd_ren_le f ρ k n h hρ
  | .push h g, ρ, k, n, hb, hρ => by
    simp only [PR.ren, Obj.bnd, Nat.max_le] at hb ⊢
    refine ⟨bnd_ren_le h ρ k n hb.1 hρ, Nat.sub_le_iff_le_add.mpr ?_⟩
    refine bnd_ren_le g (liftR ρ) (k + 1) (n + 1) (by omega) ?_
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ n
    | succ j => exact Nat.succ_lt_succ (hρ j (by omega))
  | .prec g h, ρ, k, n, hb, hρ => by
    simp only [PR.ren, Obj.bnd, Nat.max_le] at hb ⊢
    have h0 : ρ 0 < n := hρ 0 (by omega)
    have hg : Obj.bnd (PR.ren (fun i => ρ (i + 1)) g) ≤ n :=
      bnd_ren_le g (fun i => ρ (i + 1)) (k - 1) n (by omega) fun i hi => hρ (i + 1) (by omega)
    have hh : Obj.bnd (PR.ren (liftR (liftR fun i => ρ (i + 1))) h) ≤ n + 2 := by
      refine bnd_ren_le h (liftR (liftR fun i => ρ (i + 1))) (k + 1) (n + 2) (by omega) ?_
      intro i hi
      cases i with
      | zero => simp only [liftR]; omega
      | succ j =>
        cases j with
        | zero => simp only [liftR]; omega
        | succ m =>
          have := hρ (m + 1) (by omega)
          simp only [liftR]
          omega
    omega

private theorem bnd_comp2_le {g a b : PR} {m : ℕ}
    (hg : Obj.bnd g ≤ 2) (ha : Obj.bnd a ≤ m) (hb : Obj.bnd b ≤ m) :
    Obj.bnd (comp2 g a b) ≤ m := by
  have hb' : Obj.bnd (PR.ren Nat.succ b) ≤ m + 1 :=
    bnd_ren_le b Nat.succ m (m + 1) hb fun i hi => Nat.succ_lt_succ hi
  have hg' : Obj.bnd (PR.ren (fun | 0 => 1 | 1 => 0 | i => i) g) ≤ 2 := by
    refine bnd_ren_le g (fun | 0 => 1 | 1 => 0 | i => i) 2 2 hg ?_
    intro i hi
    cases i with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ _ => omega
  change max (Obj.bnd a) (max (Obj.bnd (PR.ren Nat.succ b))
    (Obj.bnd (PR.ren (fun | 0 => 1 | 1 => 0 | i => i) g) - 1) - 1) ≤ m
  omega

private theorem bnd_ifz_le {c a b : PR} {m : ℕ}
    (hc : Obj.bnd c ≤ m) (ha : Obj.bnd a ≤ m) (hb : Obj.bnd b ≤ m) :
    Obj.bnd (ifz c a b) ≤ m := by
  have ha' : Obj.bnd (PR.ren Nat.succ a) ≤ m + 1 :=
    bnd_ren_le a Nat.succ m (m + 1) ha fun i hi => Nat.succ_lt_succ hi
  have hb' : Obj.bnd (PR.ren (· + 2) b) ≤ m + 2 :=
    bnd_ren_le b (· + 2) m (m + 2) hb fun i hi => by omega
  have hs : Obj.bnd (PR.ren (fun | 0 => 2 | 1 => 1 | 2 => 0 | i => i) selC) ≤ 3 := by
    refine bnd_ren_le selC (fun | 0 => 2 | 1 => 1 | 2 => 0 | i => i) 3 3 (by decide) ?_
    intro i hi
    cases i with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ _ => omega
  change max (Obj.bnd c) (max (Obj.bnd (PR.ren Nat.succ a))
    (max (Obj.bnd (PR.ren (· + 2) b))
      (Obj.bnd (PR.ren (fun | 0 => 2 | 1 => 1 | 2 => 0 | i => i) selC) - 1) - 1) - 1) ≤ m
  omega

private theorem bnd_mathPairC : Obj.bnd mathPairC ≤ 2 := by decide
private theorem bnd_mathLeftC : Obj.bnd mathLeftC ≤ 1 := by decide
private theorem bnd_mathRightC : Obj.bnd mathRightC ≤ 1 := by decide

/-- **Direction 2 (`Nat.Primrec → Incomplete.PR`, with arity bound):**
Every Mathlib `Nat.Primrec` function compiles bit-for-bit into a 1-variable `Incomplete.PR` code. -/
theorem exists_pr_of_nat_primrec_bnd {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : PR, Computes1 c f ∧ Obj.bnd c ≤ 1 := by
  induction hf with
  | zero =>
    exact ⟨PR.zero, fun _ => rfl, by decide⟩
  | succ =>
    exact ⟨PR.succ (.var 0), fun _ => rfl, by decide⟩
  | left =>
    exact ⟨mathLeftC, mathLeftC_computes, bnd_mathLeftC⟩
  | right =>
    exact ⟨mathRightC, mathRightC_computes, bnd_mathRightC⟩
  | pair _ _ ihf ihg =>
    rcases ihf with ⟨cf, hcf, hbf⟩
    rcases ihg with ⟨cg, hcg, hbg⟩
    exact ⟨comp2 mathPairC cf cg, fun ρ => by rw [eval_comp2 mathPairC_computes, hcf, hcg],
      bnd_comp2_le bnd_mathPairC hbf hbg⟩
  | comp _ _ ihf ihg =>
    rcases ihf with ⟨cf, hcf, hbf⟩
    rcases ihg with ⟨cg, hcg, hbg⟩
    refine ⟨PR.push cg cf, fun ρ => by rw [eval_push hcf, hcg], ?_⟩
    simp only [Obj.bnd]; omega
  | @prec f₀ g₀ _ _ ihf ihg =>
    rcases ihf with ⟨cf, hcf, hbf⟩
    rcases ihg with ⟨cg, hcg, hbg⟩
    let step : PR := PR.push (comp2 mathPairC (.var 2) (comp2 mathPairC (.var 1) (.var 0))) cg
    let c : PR := PR.push mathLeftC (PR.push (PR.push (.var 1) mathRightC) (PR.prec cf step))
    have hstep_bnd : Obj.bnd step ≤ 3 := by
      have h1 : Obj.bnd (comp2 mathPairC (.var 1) (.var 0)) ≤ 2 :=
        bnd_comp2_le bnd_mathPairC (by decide) (by decide)
      have h2 : Obj.bnd (comp2 mathPairC (.var 2) (comp2 mathPairC (.var 1) (.var 0))) ≤ 3 :=
        bnd_comp2_le bnd_mathPairC (by decide) (by omega)
      simp only [step, Obj.bnd]; omega
    have hc_bnd : Obj.bnd c ≤ 1 := by
      have hml := bnd_mathLeftC
      have hmr := bnd_mathRightC
      simp only [c, Obj.bnd]; omega
    refine ⟨c, fun ρ => ?_, hc_bnd⟩
    dsimp only [c]
    rw [PR.eval, mathLeftC_computes, PR.eval, eval_push mathRightC_computes, eval_var,
      vcons_succ, PR.eval, tl_vcons, vcons_zero]
    have hrec : ∀ n z : ℕ, ∀ ρ' : Incomplete.Val,
        recNat (cf.eval (vcons z ρ'))
          (fun y r => step.eval (vcons r (vcons y (vcons z ρ')))) n =
        n.rec (f₀ z) (fun y IH => g₀ (Nat.pair z (Nat.pair y IH))) := by
      intro n z ρ'
      induction n with
      | zero => exact hcf (vcons z ρ')
      | succ y ih =>
        rw [recNat_succ, ih]
        simp only [step, eval_push hcg, eval_comp2 mathPairC_computes, eval_var,
          vcons_zero, vcons_succ]
    simpa [Nat.unpaired] using hrec (ρ 0).unpair.2 (ρ 0).unpair.1 ρ

/-- **Direction 2 (`Nat.Primrec → Incomplete.PR`):**
Every Mathlib `Nat.Primrec` function compiles bit-for-bit into an `Incomplete.PR` code. -/
theorem exists_pr_of_nat_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : PR, Computes1 c f :=
  let ⟨c, hc, _⟩ := exists_pr_of_nat_primrec_bnd hf
  ⟨c, hc⟩

/-- **Two-Way Extensional Equivalence (`Nat.Primrec ↔ Incomplete.PR`):**
A unary arithmetic function `f : ℕ → ℕ` is Mathlib `Nat.Primrec` if and only if it is computed
by an `Incomplete.PR` code. -/
theorem nat_primrec_iff_exists_pr (f : ℕ → ℕ) :
    Nat.Primrec f ↔ ∃ c : PR, ∀ n : ℕ, c.eval (valOfList [n]) = f n := by
  constructor
  · intro hf
    rcases exists_pr_of_nat_primrec hf with ⟨c, hc⟩
    exact ⟨c, fun n => hc (valOfList [n])⟩
  · rintro ⟨c, hc⟩
    have h1 : Primrec fun n : ℕ => c.eval (valOfList [n]) :=
      (primrec_pr_eval c).comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))
    exact Primrec.nat_iff.mp (h1.of_eq hc)

/-! ## Part 2: General Constructive `Π⁰₃` Skolem-Extraction Theorem for `natEnv` -/

/-- Canonical syntactic `Π⁰₃` object sentence `∀ₒ m, ∃ₒ N, ∀ₒ n, ev r [m, N, n] =ₒ 0` for a
3-variable primitive recursive relation `r : Incomplete.PR` (three alternating unbounded quantifier
blocks above a primitive recursive matrix; particular relations `r` may also admit lower-complexity
semantic equivalents). -/
def pi03Sentence (r : PR) : VExpr :=
  all (ex (all (EqN (ev r [.bvar 2, .bvar 1, .bvar 0]) zero)))

/-- The `Π⁰₁` inner matrix `∀ₒ n, ev r [lit m, lit N, n] =ₒ 0` at numerals `(m, N)`. -/
def pi01Matrix (r : PR) (m N : ℕ) : VExpr :=
  all (EqN (ev r [lit m, lit N, .bvar 0]) zero)

private theorem pi01Matrix_eq_inst (r : PR) (m N : ℕ) :
    let Q0 : VExpr := all (EqN (ev r [.bvar 2, .bvar 1, .bvar 0]) zero)
    (Q0.inst (lit N) 0).inst (lit m) 0 = pi01Matrix r m N := by
  simp only [pi01Matrix, obj_simp, VExpr.inst, VExpr.instVar]

private theorem pi03_allE_ex (r : PR) (m : ℕ) (hp : BProvable natEnv (pi03Sentence r)) :
    BProvable natEnv (ex (all (EqN (ev r [lit m, .bvar 1, .bvar 0]) zero))) := by
  have h1 : Thm (bounded natEnv) []
      ((ex (all (EqN (ev r [.bvar 2, .bvar 1, .bvar 0]) zero))).inst (lit m)) :=
    Thm.allE hp (litTy m)
  have heq : (ex (all (EqN (ev r [.bvar 2, .bvar 1, .bvar 0]) zero))).inst (lit m) =
      ex (all (EqN (ev r [lit m, .bvar 1, .bvar 0]) zero)) := by
    simp only [obj_simp, VExpr.inst, VExpr.instVar]
  rwa [heq] at h1

private theorem pi01Matrix_reflect {r : PR} {m N : ℕ}
    (hp : BProvable natEnv (pi01Matrix r m N)) (n : ℕ) :
    r.eval (valOfList [m, N, n]) = 0 := by
  have h1 : Thm (bounded natEnv) [] ((EqN (ev r [lit m, lit N, .bvar 0]) zero).inst (lit n)) :=
    Thm.allE hp (litTy n)
  have heq : (EqN (ev r [lit m, lit N, .bvar 0]) zero).inst (lit n) =
      EqN (ev r [lit m, lit N, lit n]) zero := by
    simp only [obj_simp, VExpr.inst, VExpr.instVar, (Inert.lit m).inst, (Inert.lit N).inst]
  rw [heq] at h1
  have h2 : Thm (bounded natEnv) []
      (EqN (ev r [lit m, lit N, lit n]) (lit (r.eval (valOfList [m, N, n])))) :=
    ev_lits (env := bounded natEnv) (Γ := []) r [m, N, n]
  cases hv : r.eval (valOfList [m, N, n]) with
  | zero => rfl
  | succ j =>
    rw [hv] at h2
    have h3 : Thm (bounded natEnv) [] (EqN (S (lit j)) zero) :=
      Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) h2) h1
    exact False.elim (bconsistent ((succ_ne_zero (env := bounded natEnv) (litTy j)).mp h3))

/-- **Constructive `Π⁰₃` Skolem-Extraction Theorem for `BProvable natEnv`:**
Whenever the constructive fragment `natEnv` proves a syntactic `Π⁰₃` sentence
`∀ₒ m, ∃ₒ N, ∀ₒ n, ev r [m, N, n] =ₒ 0` (three alternating unbounded quantifier blocks over a
primitive recursive matrix `r`), there exists a total **`Computable`** Skolem function
`M : ℕ → ℕ` such that `∀ m n, r.eval [m, M m, n] = 0`. -/
theorem natEnv_pi03_skolem_computable (r : PR)
    (hp : BProvable natEnv (pi03Sentence r)) :
    ∃ M : ℕ → ℕ, Computable M ∧ ∀ m n : ℕ, r.eval (valOfList [m, M m, n]) = 0 := by
  let Q0 : VExpr := all (EqN (ev r [.bvar 2, .bvar 1, .bvar 0]) zero)
  let encQPR : PR :=
    instP (instP (PR.num (encExpr Q0)) (PR.push (.var 1) litC) (PR.num 0))
      (PR.push (.var 0) litC) (PR.num 0)
  have hencQ : Computes2 encQPR (fun m N => encExpr (pi01Matrix r m N)) := by
    intro ρ
    simp only [encQPR, eval_instP, eval_num, eval_push litC_computes, eval_var,
      instNum, decExpr_enc]
    have hinst := pi01Matrix_eq_inst r (ρ 0) (ρ 1)
    dsimp only at hinst
    rw [hinst]
  let searchPR : PR :=
    comp2 (bchkT natT) (comp2 encQPR (.var 0) (PR.push (.var 1) mathLeftC))
      (PR.push (.var 1) mathRightC)
  have hsearch_eval : ∀ m p : ℕ,
      searchPR.eval (valOfList [m, p]) =
        bchkNum natT (encExpr (pi01Matrix r m p.unpair.1)) p.unpair.2 := by
    intro m p
    simp only [searchPR, eval_comp2 (bchkT_computes natT), eval_comp2 hencQ,
      eval_push mathLeftC_computes, eval_push mathRightC_computes, eval_var, valOfList]
    rfl
  have hsearch_pr : Primrec₂ fun m p : ℕ => decide (searchPR.eval (valOfList [m, p]) = 0) := by
    have hlist : Primrec fun q : ℕ × ℕ => [q.1, q.2] :=
      Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    have hev : Primrec fun q : ℕ × ℕ => searchPR.eval (valOfList [q.1, q.2]) :=
      (primrec_pr_eval searchPR).comp hlist
    have hdec : Primrec fun n : ℕ => decide (n = 0) :=
      (Primrec.nat_casesOn Primrec.id (Primrec.const true) (Primrec.const false).to₂).of_eq fun n => by
        cases n <;> rfl
    exact hdec.comp hev
  let findP : ℕ →. ℕ := fun m => Nat.rfind (fun p => Part.some (decide (searchPR.eval (valOfList [m, p]) = 0)))
  have hfindP_part : Partrec findP := Partrec.rfind hsearch_pr.to_comp.partrec₂
  have hfindP_dom : ∀ m : ℕ, (findP m).Dom := fun m => by
    have hex_m := pi03_allE_ex r m hp
    have hbody : BDefEq natEnv [nat] (all (EqN (ev r [lit m, .bvar 1, .bvar 0]) zero))
        (all (EqN (ev r [lit m, .bvar 1, .bvar 0]) zero)) (.sort .zero) :=
      show (bounded natEnv).HasType [nat] _ (.sort .zero) by otype
    obtain ⟨N, hN⟩ := bex_property hbody hex_m
    have hN' : BProvable natEnv (pi01Matrix r m N) := by
      have heq : (all (EqN (ev r [lit m, .bvar 1, .bvar 0]) zero)).inst (lit N) =
          pi01Matrix r m N := by
        simp only [pi01Matrix, obj_simp, VExpr.inst, VExpr.instVar, (Inert.lit m).inst]
      rwa [heq] at hN
    obtain ⟨k, hk⟩ := bchkNum_complete natEnv_tables hN'
    refine Nat.rfind_dom.mpr ⟨Nat.pair N k, ?_, fun {_} _ => trivial⟩
    rw [Part.mem_some_iff]
    simp [hsearch_eval, Nat.unpair_pair, hk]
  let M : ℕ → ℕ := fun m => ((findP m).get (hfindP_dom m)).unpair.1
  have hM_comp : Computable M := by
    have hfst : Computable₂ fun (_ : ℕ) (p : ℕ) => p.unpair.1 :=
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
    refine Partrec.of_eq_tot (Partrec.map hfindP_part hfst) fun m => ?_
    exact Part.mem_map _ (Part.get_mem (hfindP_dom m))
  refine ⟨M, hM_comp, fun m n => ?_⟩
  have hmem : (findP m).get (hfindP_dom m) ∈ findP m := Part.get_mem (hfindP_dom m)
  have hspec := (Part.mem_some_iff.mp (Nat.rfind_spec hmem)).symm
  have hzero : searchPR.eval (valOfList [m, (findP m).get (hfindP_dom m)]) = 0 :=
    of_decide_eq_true hspec
  rw [hsearch_eval] at hzero
  exact pi01Matrix_reflect (bchkNum_sound natEnv_tables hzero) n

/-! ## Part 3: Shared Bit-for-Bit `Incomplete.PR` Compilation of `firstHalt`, `haltingDepth`, `baireTree` -/

theorem nat_primrec_rawHaltFn :
    Nat.Primrec (fun p : ℕ => if firstHalt p.unpair.1 p.unpair.2 then 0 else 1) := by
  have hb : Primrec fun p : ℕ => firstHalt p.unpair.1 p.unpair.2 :=
    primrec₂_firstHalt.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have hfn : Primrec fun p : ℕ => if firstHalt p.unpair.1 p.unpair.2 then 0 else 1 :=
    (Primrec.cond hb (Primrec.const 0) (Primrec.const 1)).of_eq fun p => by
      cases firstHalt p.unpair.1 p.unpair.2 <;> rfl
  exact Primrec.nat_iff.mp hfn

/-- Exact `Incomplete.PR` code for Mathlib's `firstHalt e t` (`0` = true, `1` = false). -/
noncomputable def rawHalt1 : PR :=
  Classical.choose (exists_pr_of_nat_primrec_bnd nat_primrec_rawHaltFn)

theorem rawHalt1_computes :
    Computes1 rawHalt1 (fun p => if firstHalt p.unpair.1 p.unpair.2 then 0 else 1) :=
  (Classical.choose_spec (exists_pr_of_nat_primrec_bnd nat_primrec_rawHaltFn)).1

private theorem bnd_rawHalt1 : Obj.bnd rawHalt1 ≤ 1 :=
  (Classical.choose_spec (exists_pr_of_nat_primrec_bnd nat_primrec_rawHaltFn)).2

/-- Binary `Incomplete.PR` code for Mathlib's `firstHalt e t` on `[e, t]`. -/
noncomputable def rawHaltPR : PR :=
  PR.push mathPairC rawHalt1

private theorem bnd_rawHaltPR : Obj.bnd rawHaltPR ≤ 2 := by
  have h1 := bnd_rawHalt1
  have h2 := bnd_mathPairC
  simp only [rawHaltPR, Obj.bnd]; omega

theorem rawHaltPR_computes :
    Computes2 rawHaltPR (fun e t => if firstHalt e t then 0 else 1) := by
  intro ρ
  rw [rawHaltPR, eval_push rawHalt1_computes, mathPairC_computes, Nat.unpair_pair]

/-- Bounded existential check `∃ s < t, rawHaltPR e s = 0` with recursion variable `t` at slot `0`
and machine code `e` at slot `1`. Returns `0` if found, `1` otherwise. -/
noncomputable def hasHaltBeforeSwapPR : PR :=
  PR.prec (PR.num 1) (ifz (comp2 rawHaltPR (.var 2) (.var 1)) PR.zero (.var 0))

/-- Bounded existential check `∃ s < t, rawHaltPR e s = 0` on `[e, t]`. -/
noncomputable def hasHaltBeforePR : PR :=
  comp2 hasHaltBeforeSwapPR (.var 1) (.var 0)

/-- Exact `Incomplete.PR` code for the *least* halting stage `leastHaltPR e t` (`0` iff
`rawHaltPR e t = 0 ∧ ∀ s < t, rawHaltPR e s ≠ 0`).
Externally it is extensionally equal to Mathlib's `firstHalt`, while internally its uniqueness
`leastHaltPR e t₁ = 0 → leastHaltPR e t₂ = 0 → t₁ = t₂` follows by a 3-line trichotomy proof. -/
noncomputable def leastHaltPR : PR :=
  ifz rawHaltPR (ifz hasHaltBeforePR (PR.num 1) PR.zero) (PR.num 1)

private def hasHaltBeforeFn (e : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if firstHalt e t then 0 else hasHaltBeforeFn e t

private theorem hasHaltBeforeFn_eq_zero_iff (e t : ℕ) :
    hasHaltBeforeFn e t = 0 ↔ ∃ s < t, firstHalt e s = true := by
  induction t with
  | zero => simp [hasHaltBeforeFn]
  | succ t ih =>
    simp only [hasHaltBeforeFn]
    by_cases h : firstHalt e t = true
    · simp only [h, ↓reduceIte, true_iff]
      exact ⟨t, Nat.lt_succ_self t, h⟩
    · have hf : firstHalt e t = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨s, hs, hfs⟩; exact ⟨s, Nat.lt_succ_of_lt hs, hfs⟩
      · rintro ⟨s, hs, hfs⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | rfl
        · exact ⟨s, hlt, hfs⟩
        · rw [hf] at hfs; cases hfs

private theorem hasHaltBeforeSwapPR_computes :
    Computes2 hasHaltBeforeSwapPR (fun t e => hasHaltBeforeFn e t) := by
  intro ρ
  show recNat 1 (fun y r => (ifz (comp2 rawHaltPR (.var 2) (.var 1)) PR.zero (.var 0)).eval
      (vcons r (vcons y (tl ρ)))) (ρ 0) = hasHaltBeforeFn (ρ 1) (ρ 0)
  generalize ρ 0 = t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [recNat_succ, ih]
    simp only [eval_ifz, eval_comp2 rawHaltPR_computes, eval_var, vcons_zero, vcons_succ, tl_apply,
      hasHaltBeforeFn]
    change (if (if firstHalt (ρ 1) t = true then 0 else 1) = 0 then 0 else hasHaltBeforeFn (ρ 1) t) = _
    by_cases h : firstHalt (ρ 1) t = true <;> simp [h]

private theorem hasHaltBeforePR_computes :
    Computes2 hasHaltBeforePR (fun e t => hasHaltBeforeFn e t) := by
  intro ρ
  rw [hasHaltBeforePR, eval_comp2 hasHaltBeforeSwapPR_computes, eval_var, eval_var]

theorem leastHaltPR_computes :
    Computes2 leastHaltPR (fun e t => if firstHalt e t then 0 else 1) := by
  intro ρ
  rw [leastHaltPR, eval_ifz, rawHaltPR_computes, eval_ifz, hasHaltBeforePR_computes, eval_num]
  change (if (if firstHalt (ρ 0) (ρ 1) = true then 0 else 1) = 0 then
    if hasHaltBeforeFn (ρ 0) (ρ 1) = 0 then 1 else 0 else 1) = _
  by_cases h : firstHalt (ρ 0) (ρ 1) = true
  · have hno : hasHaltBeforeFn (ρ 0) (ρ 1) ≠ 0 := by
      intro hz
      rcases (hasHaltBeforeFn_eq_zero_iff _ _).mp hz with ⟨s, hs, hfs⟩
      have := firstHalt_unique hfs h
      omega
    simp [h, hno]
  · have hf : firstHalt (ρ 0) (ρ 1) = false := Bool.eq_false_iff.mpr h
    simp [hf]

/-- Exact `Incomplete.PR` compilation of Mathlib's `haltingDepth`:
`haltingDepthPR n = if leastHaltPR n.unpair.1 n.unpair.2 = 0 then n.unpair.1 else n`. -/
noncomputable def haltingDepthPR : PR :=
  ifz (comp2 leastHaltPR mathLeftC mathRightC) mathLeftC (.var 0)

theorem haltingDepthPR_computes : Computes1 haltingDepthPR haltingDepth := by
  intro ρ
  rw [haltingDepthPR, eval_ifz, eval_comp2 leastHaltPR_computes, mathLeftC_computes,
    mathRightC_computes, eval_var, haltingDepth]
  cases firstHalt (ρ 0).unpair.1 (ρ 0).unpair.2 <;> simp

/-- `Incomplete.PR` encoding of the halting-depth modulus matrix `N ≤ n → m ≤ haltingDepth n`
on `[m, N, n]` (yielding the syntactic `Π⁰₃` presentation `pi03Sentence modRelPR`). -/
noncomputable def modRelPR : PR :=
  ifz (leq (.var 1) (.var 2)) (leq (.var 0) (PR.push (.var 2) haltingDepthPR)) PR.zero

theorem modRelPR_eq_zero_iff (m N n : ℕ) :
    modRelPR.eval (valOfList [m, N, n]) = 0 ↔ (N ≤ n → m ≤ haltingDepth n) := by
  rw [modRelPR, eval_ifz, eval_leq, eval_leq, eval_push haltingDepthPR_computes, eval_var,
    eval_var, eval_var]
  change (if N - n = 0 then m - haltingDepth n else 0) = 0 ↔ (N ≤ n → m ≤ haltingDepth n)
  by_cases hNn : N ≤ n
  · have hsub : N - n = 0 := by omega
    simp only [hsub, ↓reduceIte, hNn, true_imp_iff]
    omega
  · have hsub : N - n ≠ 0 := by omega
    simp [hsub, hNn]

/-- `Incomplete.PR` encoding of the Baire branch coordinate matrix for `baireTree` on `[e, v, s]`
(yielding the syntactic `Π⁰₃` presentation `pi03Sentence baireBranchRelPR`; classically each
coordinate `v` is also determined by the `Σ⁰₁` halting disjunction for `e`):
- `v = 0`: `leastHaltPR e s ≠ 0` (machine `e` does not halt at stage `s`),
- `v = t + 1`: `leastHaltPR e t = 0` (machine `e` first halts at stage `t`). -/
noncomputable def baireBranchRelPR : PR :=
  ifz (.var 1)
    (ifz (comp2 leastHaltPR (.var 0) (.var 2)) (PR.num 1) PR.zero)
    (comp2 leastHaltPR (.var 0) (PR.push (.var 1) predC))

private theorem takeSeq_len {α : Type} (b : ℕ → α) (n : ℕ) : (takeSeq b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [takeSeq, ih]

private theorem takeSeq_get_lt {α : Type} (b : ℕ → α) {n i : ℕ} (hi : i < n) :
    (takeSeq b n)[i]? = some (b i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [takeSeq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [List.getElem?_append_left (by rw [takeSeq_len]; exact hlt)]
      exact ih hlt
    · rw [List.getElem?_append_right (by rw [takeSeq_len])]
      simp [takeSeq_len]

theorem baireBranchRelPR_iff_isBranch (b : ℕ → ℕ) :
    IsBranch baireTree b ↔ ∀ e s : ℕ, baireBranchRelPR.eval (valOfList [e, b e, s]) = 0 := by
  have hev : ∀ e v s : ℕ,
      baireBranchRelPR.eval (valOfList [e, v, s]) = 0 ↔
        (if v = 0 then firstHalt e s = false else firstHalt e (v - 1) = true) := by
    intro e v s
    rw [baireBranchRelPR, eval_ifz, eval_ifz, eval_comp2 leastHaltPR_computes,
      eval_comp2 leastHaltPR_computes, eval_push predC_computes, eval_num, eval_var, eval_var,
      eval_var]
    change (if v = 0 then if (if firstHalt e s = true then 0 else 1) = 0 then 1 else 0
      else if firstHalt e (v - 1) = true then 0 else 1) = 0 ↔ _
    cases v with
    | zero =>
      by_cases h : firstHalt e s = true <;> simp [h]
    | succ t =>
      by_cases h : firstHalt e t = true <;> simp [h]
  constructor
  · intro hb e s
    rw [hev e (b e) s]
    cases hbe : b e with
    | zero =>
      simp only [↓reduceIte]
      have hmem := hb (max (e + 1) (s + 1))
      simp only [baireTree, List.all_eq_true, List.mem_range, takeSeq_len] at hmem
      have hce := hmem e (by omega)
      rw [takeSeq_get_lt b (by omega), hbe] at hce
      simp only [firstHalt, Bool.and_eq_false_iff]
      left
      cases hval : evaln (s + 1) (Denumerable.ofNat Code e) 0 with
      | none => rfl
      | some y =>
        have hmono : y ∈ evaln (max (e + 1) (s + 1)) (Denumerable.ofNat Code e) 0 :=
          evaln_mono (by omega) (Option.mem_def.mpr hval)
        rw [Option.mem_def.mp hmono] at hce
        cases hce
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hmem := hb (e + 1)
      simp only [baireTree, List.all_eq_true, List.mem_range, takeSeq_len] at hmem
      have hce := hmem e (Nat.lt_succ_self e)
      rw [takeSeq_get_lt b (Nat.lt_succ_self e), hbe] at hce
      exact hce
  · intro hall n
    simp only [baireTree, List.all_eq_true, List.mem_range, takeSeq_len]
    intro e he
    rw [takeSeq_get_lt b he]
    cases hbe : b e with
    | zero =>
      cases hval : evaln n (Denumerable.ofNat Code e) 0 with
      | none => rfl
      | some y =>
        have hdom : (eval (Denumerable.ofNat Code e) 0).Dom :=
          Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hval)⟩
        rcases existsUnique_firstHalt_of_dom hdom with ⟨s, hs, _⟩
        have h0 := (hev e (b e) s).mp (hall e s)
        rw [hbe] at h0
        simp only [↓reduceIte] at h0
        rw [hs] at h0
        cases h0
    | succ t =>
      have h0 := (hev e (b e) 0).mp (hall e 0)
      rw [hbe] at h0
      simpa using h0

/-! ## Part 4: Internal `clEnv` Provability & `natEnv` Unprovability for Both Shared Witnesses -/

section InternalProofs

private theorem ocut {env : Typing} {Γ : List VExpr} {P Q : VExpr}
    (hP : Thm env Γ P) (k : Thm env Γ P → Thm env Γ Q) : Thm env Γ Q := k hP

local macro "ohave " h:ident " : " p:term " := " v:term : tactic =>
  `(tactic| refine ocut (P := $p) ($v) fun $h => ?_)

private theorem bnd_hasHaltBeforeSwapPR : Obj.bnd hasHaltBeforeSwapPR ≤ 2 := by
  have h0 : Obj.bnd (PR.num 1) = 0 := rfl
  have h1 : Obj.bnd (comp2 rawHaltPR (.var 2) (.var 1)) ≤ 3 :=
    bnd_comp2_le bnd_rawHaltPR (by decide) (by decide)
  have h2 : Obj.bnd (ifz (comp2 rawHaltPR (.var 2) (.var 1)) PR.zero (.var 0)) ≤ 3 :=
    bnd_ifz_le h1 (by decide) (by decide)
  simp only [hasHaltBeforeSwapPR, Obj.bnd]; omega

private theorem ev_comp2_trim {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {f g a b : PR} (hf : f = comp2 g a b) (hg : Obj.bnd g ≤ 2) {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev f l =ₒ ev g [ev a l, ev b l]) := by
  have h1 : Thm env Γ (ev f l =ₒ ev g (ev a l :: ev b l :: l)) := ev_comp2 hf hl
  rwa [ev_take 2 hg (ev a l :: ev b l :: l)] at h1

private theorem ev_push_trim1 {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {f h g : PR} (hf : f = PR.push h g) (hg : Obj.bnd g ≤ 1) {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev f l =ₒ ev g [ev h l]) := by
  have h1 : Thm env Γ (ev f l =ₒ ev g (ev h l :: l)) := ev_push hf hl
  rwa [ev_take 1 hg (ev h l :: l)] at h1

private theorem bnd_hasHaltBeforePR : Obj.bnd hasHaltBeforePR ≤ 2 :=
  bnd_comp2_le bnd_hasHaltBeforeSwapPR (by decide) (by decide)

private theorem bnd_leastHaltPR : Obj.bnd leastHaltPR ≤ 2 :=
  bnd_ifz_le bnd_rawHaltPR (bnd_ifz_le bnd_hasHaltBeforePR (by decide) (by decide)) (by decide)

private theorem bnd_haltingDepthPR : Obj.bnd haltingDepthPR ≤ 1 :=
  bnd_ifz_le (bnd_comp2_le bnd_leastHaltPR bnd_mathLeftC bnd_mathRightC) bnd_mathLeftC (by decide)

/-- Classical Law of Excluded Middle inside `bounded clEnv` in any context `Γ`. -/
private theorem clEnv_lem {Γ : List VExpr} {P : VExpr}
    (hP : (bounded clEnv).HasType Γ P (.sort .zero)) :
    Thm (bounded clEnv) Γ (disj P (neg P)) := by
  have hdne : Thm (bounded clEnv) Γ dneS :=
    Thm.weak0 (env := bounded clEnv) clEnv_dne
  have hdn : Thm (bounded clEnv) Γ (neg (neg (disj P (neg P)))) := by
    ointro hnot
    have hnp : Thm (bounded clEnv) (neg (disj P (neg P)) :: Γ) (neg P.lift) := by
      ointro hp
      olift hnot
      have hdisj : Thm (bounded clEnv) (P.lift :: neg (disj P (neg P)) :: Γ)
          (disj P.lift.lift (neg P.lift.lift)) := by
        oleft
        exact hp
      exact hnot.mp hdisj
    have hdisj2 : Thm (bounded clEnv) (neg (disj P (neg P)) :: Γ)
        (disj P.lift (neg P.lift)) := by
      oright
      exact hnp
    exact hnot.mp hdisj2
  have happ := Thm.pallE hdne (disjTy hP (negTy hP))
  simp only [obj_simp] at happ
  exact happ.mp hdn

private theorem le_maxObj_left {env : Typing} [E : ObjEnv env] {Γ : List VExpr} {a b : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) : Thm env Γ (a ≤ₒ add a (sub b a)) :=
  le_add_right ha (subTy hb ha)

private theorem le_maxObj_right {env : Typing} [E : ObjEnv env] {Γ : List VExpr} {a b : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) : Thm env Γ (b ≤ₒ add a (sub b a)) := by
  ocases (le_total ha hb) with h1 h2
  · orw [le_elim (by otype) (by otype) h1]
    exact le_refl (by otype)
  · orw [h2, Obj.add_zero]
    exact h2

/-- Internal object-theory lemma (swapped args):
`t₁ < t₂ ∧ rawHaltPR e t₁ = 0 → hasHaltBeforeSwapPR t₂ e = 0`. -/
private theorem hasHaltBeforeSwap_of_lt_obj {env : Typing} [E : ObjEnv env] :
    Thm env [] (∀ₒ t₂ e t₁, t₁ <ₒ t₂ →ₒ ev rawHaltPR [e, t₁] =ₒ zero →ₒ
      ev hasHaltBeforeSwapPR [t₂, e] =ₒ zero) := by
  oind
  · ointro; ointro; ointro hlt; ointro hraw
    oexfalso
    olift hlt
    exact not_lt_zero (by otype) hlt
  · ointro ih
    -- Γ = [ih, t₂:nat]
    ointro; ointro; ointro hlt; ointro hraw
    -- Γ = [hraw, hlt, t₁:nat (2), e:nat (3), ih (4), t₂:nat (5)]
    orw [ev_prec_succ (f := hasHaltBeforeSwapPR) rfl (by otype)]
    olift hlt
    have hle : Thm env _ (.bvar 2 ≤ₒ .bvar 5) :=
      le_of_succ_le_succ (by otype) (by otype) hlt
    ocases (eq_or_lt_of_le (by otype) (by otype) hle) with heq hlt'
    · -- Γ = [heq, hraw, hlt, t₁:nat (3), e:nat (4), ih (5), t₂:nat (6)]
      olift hraw
      ohave hcond : ev (comp2 rawHaltPR (.var 2) (.var 1))
          [ev hasHaltBeforeSwapPR [.bvar 6, .bvar 4], .bvar 6, .bvar 4] =ₒ zero := by
        orw [ev_comp2_trim rfl bnd_rawHaltPR (by otype)]
        orw [← heq]
        exact hraw
      orw [ev_ifz_zero rfl (by otype) hcond]
    · -- Γ = [hlt', hraw, hlt, t₁:nat (3), e:nat (4), ih (5), t₂:nat (6)]
      olift ih; olift hraw
      have ih' := Thm.allE (Thm.allE ih (t := .bvar 4) (by otype)) (t := .bvar 3) (by otype)
      onorm at ih'
      have hrec0 := (ih'.mp hlt').mp hraw
      ocases (zero_or_succ (n := ev (comp2 rawHaltPR (.var 2) (.var 1))
        [ev hasHaltBeforeSwapPR [.bvar 6, .bvar 4], .bvar 6, .bvar 4]) (by otype)) with hz hs
      · orw [ev_ifz_zero rfl (by otype) hz]
      · ocases hs with hsc
        orw [ev_ifz_succ rfl (by otype) (by otype) hsc]
        olift hrec0
        exact hrec0

private theorem hasHaltBeforeSwap_of_lt {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {t₂ e t₁ : VExpr} (hlt : Thm env Γ (t₁ <ₒ t₂)) (hraw : Thm env Γ (ev rawHaltPR [e, t₁] =ₒ zero))
    (ht₂ : Tm env Γ t₂) (he : Tm env Γ e) (ht₁ : Tm env Γ t₁) :
    Thm env Γ (ev hasHaltBeforeSwapPR [t₂, e] =ₒ zero) := by
  have h : Thm env Γ (t₁ <ₒ t₂ →ₒ ev rawHaltPR [e, t₁] =ₒ zero →ₒ
      ev hasHaltBeforeSwapPR [t₂, e] =ₒ zero) := by
    ospec (hasHaltBeforeSwap_of_lt_obj (env := env)) ht₂ he ht₁
  exact (h.mp hlt).mp hraw

/-- Internal object-theory lemma: `t₁ < t₂ ∧ rawHaltPR e t₁ = 0 → hasHaltBeforePR e t₂ = 0`. -/
private theorem hasHaltBefore_of_lt {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {t₂ e t₁ : VExpr} (hlt : Thm env Γ (t₁ <ₒ t₂)) (hraw : Thm env Γ (ev rawHaltPR [e, t₁] =ₒ zero))
    (ht₂ : Tm env Γ t₂) (he : Tm env Γ e) (ht₁ : Tm env Γ t₁) :
    Thm env Γ (ev hasHaltBeforePR [e, t₂] =ₒ zero) := by
  orw [ev_comp2_trim (f := hasHaltBeforePR) rfl bnd_hasHaltBeforeSwapPR (by otype)]
  exact hasHaltBeforeSwap_of_lt hlt hraw ht₂ he ht₁

private theorem leastHaltPR_decomp_obj {env : Typing} [E : ObjEnv env] :
    Thm env [] (∀ₒ e t, ev leastHaltPR [e, t] =ₒ zero →ₒ
      ev rawHaltPR [e, t] =ₒ zero ∧ₒ ¬ₒ (ev hasHaltBeforePR [e, t] =ₒ zero)) := by
  ointro; ointro; ointro hl
  -- Γ = [hl, t:nat (1), e:nat (2)]
  ocases (zero_or_succ (n := ev rawHaltPR [.bvar 2, .bvar 1]) (by otype)) with hz hs
  · olift hl
    orw [ev_ifz_zero (f := leastHaltPR) rfl (by otype) hz] at hl
    osplit
    · exact hz
    · ointro hbef
      olift hl
      orw [ev_ifz_zero rfl (by otype) hbef] at hl
      exact (succ_ne_zero zeroTy).mp hl
  · ocases hs with hsc
    olift hl
    orw [ev_ifz_succ (f := leastHaltPR) rfl (by otype) (by otype) hsc] at hl
    oexfalso
    exact (succ_ne_zero zeroTy).mp hl

private theorem leastHaltPR_decomp {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {e t : VExpr} (hl : Thm env Γ (ev leastHaltPR [e, t] =ₒ zero))
    (he : Tm env Γ e) (ht : Tm env Γ t) :
    Thm env Γ (ev rawHaltPR [e, t] =ₒ zero ∧ₒ ¬ₒ (ev hasHaltBeforePR [e, t] =ₒ zero)) := by
  have h : Thm env Γ (ev leastHaltPR [e, t] =ₒ zero →ₒ
      ev rawHaltPR [e, t] =ₒ zero ∧ₒ ¬ₒ (ev hasHaltBeforePR [e, t] =ₒ zero)) := by
    ospec (leastHaltPR_decomp_obj (env := env)) he ht
  exact h.mp hl

/-- Internal object-theory uniqueness of `leastHaltPR`:
`ev leastHaltPR [e, t₁] =ₒ 0 → ev leastHaltPR [e, t₂] =ₒ 0 → t₁ = t₂`. -/
private theorem leastHaltPR_unique {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {e t₁ t₂ : VExpr}
    (h1 : Thm env Γ (ev leastHaltPR [e, t₁] =ₒ zero))
    (h2 : Thm env Γ (ev leastHaltPR [e, t₂] =ₒ zero))
    (he : Tm env Γ e) (ht₁ : Tm env Γ t₁) (ht₂ : Tm env Γ t₂) :
    Thm env Γ (t₁ =ₒ t₂) := by
  ocases (leastHaltPR_decomp h1 he ht₁) with hr1 hnb1
  ocases (leastHaltPR_decomp h2 he ht₂) with hr2 hnb2
  ocases (lt_trichotomy ht₁ ht₂) with hlt hrest
  · oexfalso
    olift hr1; olift hnb2
    exact hnb2.mp (hasHaltBefore_of_lt hlt hr1 (by otype) (by otype) (by otype))
  · ocases hrest with heq hgt
    · exact heq
    · oexfalso
      olift hr2; olift hnb1
      exact hnb1.mp (hasHaltBefore_of_lt hgt hr2 (by otype) (by otype) (by otype))

private theorem sq_lt_succ_sq {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {x : VExpr} (hx : Tm env Γ x) :
    Thm env Γ (mul x x <ₒ mul (S x) (S x)) := by
  refine le_intro (c := add x x) (by otype) (by otype) (by otype) ?_
  orw [Obj.succ_add, Obj.mul_succ, Obj.add_succ, Obj.succ_mul, Obj.add_assoc]

/-- Internal object-theory specification of `mathSqrtC`: `s * s ≤ n ∧ n < (s + 1) * (s + 1)`. -/
private theorem mathSqrtC_spec_obj {env : Typing} [E : ObjEnv env] :
    Thm env [] (∀ₒ n, mul (ev mathSqrtC [n]) (ev mathSqrtC [n]) ≤ₒ n ∧ₒ
      n <ₒ mul (S (ev mathSqrtC [n])) (S (ev mathSqrtC [n]))) := by
  oind
  · orw [ev_prec_zero (f := mathSqrtC) rfl (by otype)]
    osplit
    · orw [Obj.mul_zero]; exact le_refl zeroTy
    · orw [Obj.mul_succ, Obj.mul_zero, Obj.zero_add]; exact zero_lt_succ zeroTy
  · ointro ih
    -- Γ = [ih, n:nat (1)]
    ocases ih with hlo hhi
    orw [ev_prec_succ (f := mathSqrtC) rfl (by otype)]
    let r : VExpr := ev mathSqrtC [.bvar 1]
    ohave hcond_eq : ev (leq (comp2 mulC (PR.succ (.var 0)) (PR.succ (.var 0))) (PR.succ (.var 1)))
        [r, .bvar 1] =ₒ sub (mul (S r) (S r)) (S (.bvar 1)) := by
      orw [ev_leq rfl (by otype), ev_comp2 rfl (by otype), ev_fn2 (by otype),
        mulC_eq_mul (by otype) (by otype)]
    ocases (zero_or_succ (n := sub (mul (S r) (S r)) (S (.bvar 1))) (by otype)) with hz hs
    · -- Γ = [hz, ih, n:nat (2)]
      olift hcond_eq
      dsimp only [r] at hcond_eq hz
      onorm at hcond_eq; onorm at hz
      ohave hc0 : ev (leq (comp2 mulC (PR.succ (.var 0)) (PR.succ (.var 0))) (PR.succ (.var 1)))
          [ev mathSqrtC [.bvar 2], .bvar 2] =ₒ zero := by
        orw [hcond_eq]; exact hz
      orw [ev_ifz_zero rfl (by otype) hc0]
      olift hhi
      osplit
      · exact hz
      · exact lt_of_le_of_lt (by otype) (by otype) (by otype) hhi
          (sq_lt_succ_sq (x := S (ev mathSqrtC [.bvar 2])) (by otype))
    · ocases hs with hsc
      -- Γ = [hsc, k:nat (1), hs, ih, n:nat (4)]
      olift hcond_eq
      dsimp only [r] at hcond_eq hsc
      onorm at hcond_eq; onorm at hsc
      ohave hcs : ev (leq (comp2 mulC (PR.succ (.var 0)) (PR.succ (.var 0))) (PR.succ (.var 1)))
          [ev mathSqrtC [.bvar 4], .bvar 4] =ₒ S (.bvar 1) := by
        orw [hcond_eq]; exact hsc
      orw [ev_ifz_succ rfl (by otype) (by otype) hcs]
      olift hlo
      osplit
      · exact le_trans (by otype) (by otype) (by otype) hlo (le_succ (by otype))
      · exact lt_of_sub_eq_succ (by otype) (by otype) (by otype) hsc

private theorem mathSqrtC_spec {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {n : VExpr} (hn : Tm env Γ n) :
    Thm env Γ (mul (ev mathSqrtC [n]) (ev mathSqrtC [n]) ≤ₒ n ∧ₒ
      n <ₒ mul (S (ev mathSqrtC [n])) (S (ev mathSqrtC [n]))) := by
  ospec (mathSqrtC_spec_obj (env := env)) hn

private theorem ev_mathPair_ge {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {a b k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k)
    (h : Thm env Γ (sub (S a) b =ₒ S k)) :
    Thm env Γ (ev mathPairC [a, b] =ₒ add (add (mul a a) a) b) := by
  ohave hpc : ev (leq (PR.succ (.var 0)) (.var 1)) [a, b] =ₒ S k := by
    orw [ev_leq rfl (by otype)]; exact h
  orw [ev_ifz_succ (f := mathPairC) rfl (by otype) hk hpc,
    ev_comp2 rfl (by otype), ev_fn2 (by otype), ev_comp2 rfl (by otype), ev_fn2 (by otype),
    ev_comp2 rfl (by otype), ev_fn2 (by otype), mulC_eq_mul (by otype) (by otype),
    Obj.add_comm (a := b), Obj.add_comm (a := a)]

/-- Internal object-theory identity `mathPairC (mathLeftC n) (mathRightC n) = n`. -/
private theorem mathPair_unpair_obj {env : Typing} [E : ObjEnv env] :
    Thm env [] (∀ₒ n, ev mathPairC [ev mathLeftC [n], ev mathRightC [n]] =ₒ n) := by
  ointro
  -- Γ = [n:nat (0)]
  ocases (mathSqrtC_spec (env := env) (Γ := [nat]) (n := .bvar 0) (by otype)) with hlo hhi
  let s : VExpr := ev mathSqrtC [.bvar 0]
  let d : VExpr := sub (.bvar 0) (mul s s)
  ohave hL_eq : ev mathLeftC [.bvar 0] =ₒ
      ev (ifz (leq (PR.succ (leq (.var 1) (comp2 mulC (.var 0) (.var 0)))) (.var 0))
        (leq (.var 1) (comp2 mulC (.var 0) (.var 0))) (.var 0)) [s, .bvar 0] := by
    orw [ev_push (f := mathLeftC) rfl (by otype)]
  ohave hR_eq : ev mathRightC [.bvar 0] =ₒ
      ev (ifz (leq (PR.succ (leq (.var 1) (comp2 mulC (.var 0) (.var 0)))) (.var 0))
        (.var 0) (leq (leq (.var 1) (comp2 mulC (.var 0) (.var 0))) (.var 0))) [s, .bvar 0] := by
    orw [ev_push (f := mathRightC) rfl (by otype)]
  ohave hd_ev : ev (leq (.var 1) (comp2 mulC (.var 0) (.var 0))) [s, .bvar 0] =ₒ d := by
    orw [ev_leq rfl (by otype), ev_comp2 rfl (by otype), ev_fn2 (by otype),
      mulC_eq_mul (by otype) (by otype)]
  ohave hcond_ev : ev (leq (PR.succ (leq (.var 1) (comp2 mulC (.var 0) (.var 0)))) (.var 0)) [s, .bvar 0] =ₒ
      sub (S d) s := by
    orw [ev_leq rfl (by otype), hd_ev]
  ocases (zero_or_succ (n := sub (S d) s) (by otype)) with hz hs
  · -- Case `d < s`: Γ = [hz, n:nat (1)]
    olift hL_eq; olift hR_eq; olift hd_ev; olift hcond_ev; olift hlo
    dsimp only [s, d] at hL_eq hR_eq hd_ev hcond_ev hz
    onorm at hL_eq; onorm at hR_eq; onorm at hd_ev; onorm at hcond_ev; onorm at hz
    let s1 : VExpr := ev mathSqrtC [.bvar 1]
    let d1 : VExpr := sub (.bvar 1) (mul s1 s1)
    ohave hc0 : ev (leq (PR.succ (leq (.var 1) (comp2 mulC (.var 0) (.var 0)))) (.var 0))
        [s1, .bvar 1] =ₒ zero := by orw [hcond_ev]; exact hz
    ohave hL : ev mathLeftC [.bvar 1] =ₒ d1 := by
      orw [hL_eq, ev_ifz_zero rfl (by otype) hc0, hd_ev]
    ohave hR : ev mathRightC [.bvar 1] =ₒ s1 := by
      orw [hR_eq, ev_ifz_zero rfl (by otype) hc0]
    orw [hL, hR]
    ohave hpc : ev (leq (PR.succ (.var 0)) (.var 1)) [d1, s1] =ₒ zero := by
      orw [ev_leq rfl (by otype)]; exact hz
    orw [ev_ifz_zero (f := mathPairC) rfl (by otype) hpc,
      ev_comp2 rfl (by otype), ev_fn2 (by otype), ev_comp2 rfl (by otype), ev_fn2 (by otype),
      mulC_eq_mul (by otype) (by otype), Obj.add_comm]
    exact le_elim (by otype) (by otype) hlo
  · -- Case `s ≤ d`: Γ = [hs, n:nat (1)]
    ocases hs with hsc
    -- Γ = [hsc, k:nat (1), hs, n:nat (3)]
    olift hL_eq; olift hR_eq; olift hd_ev; olift hcond_ev; olift hlo; olift hhi
    dsimp only [s, d] at hL_eq hR_eq hd_ev hcond_ev hlo hhi hsc ⊢
    onorm at hL_eq; onorm at hR_eq; onorm at hd_ev; onorm at hcond_ev
    onorm at hlo; onorm at hhi; onorm at hsc; onorm
    let s' : VExpr := ev mathSqrtC [.bvar 3]
    let d' : VExpr := sub (.bvar 3) (mul s' s')
    ohave hcs : ev (leq (PR.succ (leq (.var 1) (comp2 mulC (.var 0) (.var 0)))) (.var 0))
        [s', .bvar 3] =ₒ S (.bvar 1) := by orw [hcond_ev]; exact hsc
    ohave hL : ev mathLeftC [.bvar 3] =ₒ s' := by
      orw [hL_eq, ev_ifz_succ rfl (by otype) (by otype) hcs]
    ohave hR : ev mathRightC [.bvar 3] =ₒ sub d' s' := by
      orw [hR_eq, ev_ifz_succ rfl (by otype) (by otype) hcs, ev_leq rfl (by otype), hd_ev]
    orw [hL, hR]
    have hs_le_d := le_of_succ_le_succ (by otype) (by otype)
      (lt_of_sub_eq_succ (by otype) (by otype) (by otype) hsc)
    have hsum := le_elim (by otype) (by otype) hlo
    have hds := le_elim (by otype) (by otype) hs_le_d
    ohave hds_le_s : sub d' s' ≤ₒ s' := by
      have hhi_eq := le_elim (by otype) (by otype) hhi
      let k : VExpr := sub (mul (S s') (S s')) (S (.bvar 3))
      refine le_intro (c := k) (by otype) (by otype) (by otype) ?_
      ohave heq_s : S (add (add (mul s' s') s') (add (sub d' s') k)) =ₒ
          S (add (add (mul s' s') s') s') := by
        dsimp only [s', d', k]
        orw [← Obj.add_assoc, Obj.add_assoc (a := mul (ev mathSqrtC [.bvar 3]) (ev mathSqrtC [.bvar 3])),
          hds, hsum, ← Obj.succ_add, hhi_eq, Obj.mul_succ, Obj.add_succ, Obj.succ_mul]
      ohave heq1 : add (add (mul s' s') s') (add (sub d' s') k) =ₒ
          add (add (mul s' s') s') s' :=
        (succ_inj (by otype) (by otype)).mp heq_s
      orw [Obj.add_comm (a := add (mul s' s') s') (b := add (sub d' s') k)] at heq1
      orw [Obj.add_comm (a := add (mul s' s') s') (b := s')] at heq1
      exact add_right_cancel (by otype) (by otype) (by otype) heq1
    ohave hpc_s : sub (S s') (sub d' s') =ₒ S (sub s' (sub d' s')) := by
      have hsub_eq := le_elim (by otype) (by otype) hds_le_s
      ohave hss : S s' =ₒ add (S (sub s' (sub d' s'))) (sub d' s') := by
        orw [Obj.succ_add, Obj.add_comm (a := sub s' (sub d' s')), hsub_eq]
      orw [hss, Obj.add_sub_cancel (by otype) (by otype)]
    orw [ev_mathPair_ge (by otype) (by otype) (by otype) hpc_s]
    dsimp only [s', d']
    orw [Obj.add_assoc, hds, hsum]

private theorem mathPair_unpair {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    {n : VExpr} (hn : Tm env Γ n) :
    Thm env Γ (ev mathPairC [ev mathLeftC [n], ev mathRightC [n]] =ₒ n) := by
  ospec (mathPair_unpair_obj (env := env)) hn

/-- **Halting-Depth Modulus Theorem inside `clEnv`:**
`clEnv` proves `∀ₒ m, ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ m ≤ₒ ev haltingDepthPR [n]` and equivalently
`pi03Sentence modRelPR`. -/
theorem clEnv_proves_haltingDepth_modulus :
    BProvable clEnv
      (all (ex (all (imp (EqN (sub (.bvar 1) (.bvar 0)) zero)
        (EqN (sub (.bvar 2) (ev haltingDepthPR [.bvar 0])) zero))))) ∧
    BProvable clEnv (pi03Sentence modRelPR) := by
  have himp : Thm (bounded clEnv) []
      (∀ₒ m, ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ m ≤ₒ ev haltingDepthPR [n]) := by
    oind
    · oexists zero
      ointro; ointro h0
      exact zero_le (by otype)
    · ointro ih
      -- Γ = [ih, m:nat (1)]
      ocases ih with hih
      -- Γ = [hih, N0:nat (1), ih, m:nat (3)]
      ocases (clEnv_lem (P := ex (EqN (ev leastHaltPR [.bvar 4, .bvar 0]) zero)) (by otype)) with hex hno
      · -- Case 1: Γ = [hex, hih, N0:nat (2), ih, m:nat (4)]
        ocases hex with ht
        -- Γ = [ht, t:nat (1), hex, hih, N0:nat (4), ih, m:nat (6)]
        let b1 : VExpr := add (.bvar 4) (sub (S (.bvar 6)) (.bvar 4))
        let N1 : VExpr := add b1 (sub (S (ev mathPairC [.bvar 6, .bvar 1])) b1)
        oexists N1
        ointro; ointro hNn
        -- Γ = [hNn, n:nat (1), ht, t:nat (3), hex, hih, N0:nat (6), ih, m:nat (8)]
        have hN0_le :=
          le_trans (by otype) (by otype) (by otype)
            (le_trans (by otype) (by otype) (by otype) (le_maxObj_left (by otype) (by otype))
              (le_maxObj_left (by otype) (by otype))) hNn
        have hSm_le :=
          le_trans (by otype) (by otype) (by otype)
            (le_trans (by otype) (by otype) (by otype) (le_maxObj_right (by otype) (by otype))
              (le_maxObj_left (by otype) (by otype))) hNn
        have hpair_lt :=
          le_trans (by otype) (by otype) (by otype) (le_maxObj_right (by otype) (by otype)) hNn
        olift hih
        have hih_n := Thm.allE hih (t := .bvar 1) (by otype)
        onorm at hih_n
        have hm_le_hd := hih_n.mp hN0_le
        ocases (zero_or_succ (n := ev (comp2 leastHaltPR mathLeftC mathRightC) [.bvar 1]) (by otype)) with hz hs
        · -- Γ = [hz, hNn, n:nat (2), ht, t:nat (4), hex, hih, N0:nat (7), ih, m:nat (9)]
          olift hm_le_hd; olift ht; olift hpair_lt
          orw [ev_ifz_zero (f := haltingDepthPR) rfl (by otype) hz] at hm_le_hd
          orw [ev_ifz_zero (f := haltingDepthPR) rfl (by otype) hz]
          refine lt_of_le_of_ne (by otype) (by otype) hm_le_hd ?_
          ointro hm_eq
          -- Γ = [hm_eq, hz, hNn, n:nat (3), ht, t:nat (5), hex, hih, N0:nat (8), ih, m:nat (10)]
          have hln_eq := Thm.symm (by otype) (by otype) hm_eq
          olift hz; olift ht; olift hpair_lt
          orw [ev_comp2_trim rfl bnd_leastHaltPR (by otype)] at hz
          orw [hln_eq] at hz
          have hrn_eq := leastHaltPR_unique hz ht (by otype) (by otype) (by otype)
          ohave hpu : ev mathPairC [ev mathLeftC [.bvar 3], ev mathRightC [.bvar 3]] =ₒ .bvar 3 :=
            mathPair_unpair (by otype)
          orw [hln_eq, hrn_eq] at hpu
          orw [hpu] at hpair_lt
          exact lt_irrefl (by otype) hpair_lt
        · ocases hs with hsc
          orw [ev_ifz_succ (f := haltingDepthPR) rfl (by otype) (by otype) hsc]
          olift hSm_le
          exact hSm_le
      · -- Case 2: Γ = [hno, hih, N0:nat (2), ih, m:nat (4)]
        let N2 : VExpr := add (.bvar 2) (sub (S (.bvar 4)) (.bvar 2))
        oexists N2
        ointro; ointro hNn
        -- Γ = [hNn, n:nat (1), hno, hih, N0:nat (4), ih, m:nat (6)]
        have hN0_le :=
          le_trans (by otype) (by otype) (by otype) (le_maxObj_left (by otype) (by otype)) hNn
        have hSm_le :=
          le_trans (by otype) (by otype) (by otype) (le_maxObj_right (by otype) (by otype)) hNn
        olift hih
        have hih_n := Thm.allE hih (t := .bvar 1) (by otype)
        onorm at hih_n
        have hm_le_hd := hih_n.mp hN0_le
        ocases (zero_or_succ (n := ev (comp2 leastHaltPR mathLeftC mathRightC) [.bvar 1]) (by otype)) with hz hs
        · -- Γ = [hz, hNn, n:nat (2), hno, hih, N0:nat (5), ih, m:nat (7)]
          olift hm_le_hd; olift hno
          orw [ev_ifz_zero (f := haltingDepthPR) rfl (by otype) hz] at hm_le_hd
          orw [ev_ifz_zero (f := haltingDepthPR) rfl (by otype) hz]
          refine lt_of_le_of_ne (by otype) (by otype) hm_le_hd ?_
          ointro hm_eq
          -- Γ = [hm_eq, hz, hNn, n:nat (3), hno, hih, N0:nat (6), ih, m:nat (8)]
          olift hz; olift hno
          orw [ev_comp2_trim rfl bnd_leastHaltPR (by otype)] at hz
          orw [← hm_eq] at hz
          ohave hex_w : ∃ₒ t, ev leastHaltPR [.bvar 9, t] =ₒ zero := by
            oexists (ev mathRightC [.bvar 3])
            exact hz
          exact hno.mp hex_w
        · ocases hs with hsc
          orw [ev_ifz_succ (f := haltingDepthPR) rfl (by otype) (by otype) hsc]
          olift hSm_le
          exact hSm_le
  refine ⟨himp, ?_⟩
  show Thm (bounded clEnv) [] (pi03Sentence modRelPR)
  -- Deduce `pi03Sentence modRelPR` from `himp`
  ointro
  ohave hm : ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ .bvar 2 ≤ₒ ev haltingDepthPR [n] := by
    have h' := Thm.allE (Thm.weak0 (Γ := [nat]) himp) (t := .bvar 0) (by otype)
    onorm at h'
    exact h'
  ocases hm with hN
  -- Γ = [hN, N:nat (1), m:nat (2)]
  oexists (.bvar 1)
  ointro
  -- Γ = [n:nat (0), hN, N:nat (2), m:nat (3)]
  ocases (zero_or_succ (n := ev (leq (.var 1) (.var 2)) [.bvar 3, .bvar 2, .bvar 0]) (by otype)) with hz hs
  · -- Γ = [hz, n:nat (1), hN, N:nat (3), m:nat (4)]
    orw [ev_ifz_zero (f := modRelPR) rfl (by otype) hz]
    orw [ev_leq rfl (by otype), ev_push_trim1 rfl bnd_haltingDepthPR (by otype)]
    orw [ev_leq rfl (by otype)] at hz
    olift hN
    have hn := Thm.allE hN (t := .bvar 1) (by otype)
    onorm at hn
    exact hn.mp hz
  · ocases hs with hsc
    orw [ev_ifz_succ (f := modRelPR) rfl (by otype) (by otype) hsc]

/-- **Constructive Unprovability of the Halting-Depth Modulus in `natEnv`:**
Neither `pi03Sentence modRelPR` nor the direct implication
`∀ₒ m, ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ m ≤ₒ ev haltingDepthPR [n]` is provable in `BProvable natEnv`. -/
theorem natEnv_not_proves_haltingDepth_modulus :
    ¬ BProvable natEnv (pi03Sentence modRelPR) ∧
    ¬ BProvable natEnv
      (all (ex (all (imp (EqN (sub (.bvar 1) (.bvar 0)) zero)
        (EqN (sub (.bvar 2) (ev haltingDepthPR [.bvar 0])) zero))))) := by
  have hnot_pr : ¬ BProvable natEnv (pi03Sentence modRelPR) := by
    intro hp
    rcases natEnv_pi03_skolem_computable modRelPR hp with ⟨M, hM, hspec⟩
    have hmod_coh : ∃ M' : ℕ → ℕ, Computable M' ∧
        ∀ m n, M' m ≤ n →
          ‖((iidHappyTreeChannel (1 / 10) (haltingDepth n) (unitMat false false) -
              conjMap cliffordK (unitMat false false)) *
            conjMap cliffordK (unitMat false false)).trace‖ < 1 / ((m : ℝ) + 1) := by
      refine ⟨fun m => M (4 * m), hM.comp
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).to_comp, fun m n hmn => ?_⟩
      have hhd : 4 * m ≤ haltingDepth n := (modRelPR_eq_zero_iff (4 * m) (M (4 * m)) n).mp
        (hspec (4 * m) n) hmn
      exact (quadrant1_operational_and_choi_modulus m (haltingDepth n) hhd).1
    exact quadrant2_no_operational_or_choi_modulus.1 hmod_coh
  refine ⟨hnot_pr, fun himp => hnot_pr ?_⟩
  change Thm (bounded natEnv) [] (pi03Sentence modRelPR)
  have himp' : Thm (bounded natEnv) []
      (∀ₒ m, ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ m ≤ₒ ev haltingDepthPR [n]) := himp
  ointro
  ohave hm : ∃ₒ N, ∀ₒ n, N ≤ₒ n →ₒ .bvar 2 ≤ₒ ev haltingDepthPR [n] := by
    have h' := Thm.allE (Thm.weak0 (Γ := [nat]) himp') (t := .bvar 0) (by otype)
    onorm at h'
    exact h'
  ocases hm with hN
  oexists (.bvar 1)
  ointro
  ocases (zero_or_succ (n := ev (leq (.var 1) (.var 2)) [.bvar 3, .bvar 2, .bvar 0]) (by otype)) with hz hs
  · orw [ev_ifz_zero (f := modRelPR) rfl (by otype) hz]
    orw [ev_leq rfl (by otype), ev_push_trim1 rfl bnd_haltingDepthPR (by otype)]
    orw [ev_leq rfl (by otype)] at hz
    olift hN
    have hn := Thm.allE hN (t := .bvar 1) (by otype)
    onorm at hn
    exact hn.mp hz
  · ocases hs with hsc
    orw [ev_ifz_succ (f := modRelPR) rfl (by otype) (by otype) hsc]

/-- **Baire Branch Existence inside `clEnv` vs. Constructive Unprovability in `natEnv`:**
For the exact `Incomplete.PR` relation `baireBranchRelPR` characterizing branches of Mathlib's
`baireTree`, `BProvable clEnv` proves `pi03Sentence baireBranchRelPR` while `BProvable natEnv`
cannot prove it. -/
theorem clEnv_vs_natEnv_baireBranch :
    BProvable clEnv (pi03Sentence baireBranchRelPR) ∧
    ¬ BProvable natEnv (pi03Sentence baireBranchRelPR) := by
  constructor
  · show Thm (bounded clEnv) [] (pi03Sentence baireBranchRelPR)
    ointro
    -- Γ = [e:nat (0)]
    ocases (clEnv_lem (P := ex (EqN (ev leastHaltPR [.bvar 1, .bvar 0]) zero)) (by otype)) with hex hno
    · -- Γ = [hex, e:nat (1)]
      ocases hex with ht
      -- Γ = [ht, t:nat (1), hex, e:nat (3)]
      oexists (S (.bvar 1))
      ointro
      -- Γ = [s:nat (0), ht, t:nat (2), hex, e:nat (4)]
      orw [ev_ifz_succ (f := baireBranchRelPR) rfl (by otype) (by otype) (Thm.refl (by otype))]
      orw [ev_comp2_trim rfl bnd_leastHaltPR (by otype), ev_push rfl (by otype),
        ev_fn1 (f := predC) (by otype), pred_succ (by otype)]
      olift ht
      exact ht
    · -- Γ = [hno, e:nat (1)]
      oexists zero
      ointro
      -- Γ = [s:nat (0), hno, e:nat (2)]
      orw [ev_ifz_zero (f := baireBranchRelPR) rfl (by otype) (Thm.refl zeroTy)]
      ocases (zero_or_succ (n := ev (comp2 leastHaltPR (.var 0) (.var 2)) [.bvar 2, zero, .bvar 0])
          (by otype)) with hz hs
      · -- Γ = [hz, s:nat (1), hno, e:nat (3)]
        oexfalso
        orw [ev_comp2_trim rfl bnd_leastHaltPR (by otype)] at hz
        olift hno
        ohave hex_w : ∃ₒ t, ev leastHaltPR [.bvar 4, t] =ₒ zero := by
          oexists (.bvar 1)
          exact hz
        exact hno.mp hex_w
      · ocases hs with hsc
        orw [ev_ifz_succ rfl (by otype) (by otype) hsc]
  · intro hp
    rcases natEnv_pi03_skolem_computable baireBranchRelPR hp with ⟨b, hb_comp, hb_spec⟩
    have hb_branch : IsBranch baireTree b := (baireBranchRelPR_iff_isBranch b).mpr hb_spec
    exact baireTree_unique_noncomputable_branch.2.2.2 b hb_branch hb_comp

/-! ### Internal Kleene Leftmost-Branch Coordinate Task (Same `kleeneTree`) -/

def kleeneZeroNat (p : ℕ) : ℕ :=
  match Nat.Partrec.Code.evaln p.unpair.2 (Denumerable.ofNat Nat.Partrec.Code p.unpair.1)
      p.unpair.1 with
  | some 0 => 0
  | _ => 1

theorem primrec_kleeneZeroNat : Nat.Primrec kleeneZeroNat := by
  have hev : Primrec fun p : ℕ =>
      Nat.Partrec.Code.evaln p.unpair.2 (Denumerable.ofNat Nat.Partrec.Code p.unpair.1)
        p.unpair.1 :=
    primrec_evaln.comp
      (((Primrec.snd.comp Primrec.unpair).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair))).pair
        (Primrec.fst.comp Primrec.unpair))
  have hinner : Primrec₂ fun (_ : ℕ) (v : ℕ) => Nat.casesOn (motive := fun _ => ℕ) v 0 (fun _ => 1) :=
    Primrec.nat_casesOn Primrec.snd (Primrec.const 0) (Primrec.const 1).to₂
  have h : Primrec kleeneZeroNat :=
    (Primrec.option_casesOn hev (Primrec.const 1) hinner).of_eq fun p => by
      simp only [kleeneZeroNat]
      cases Nat.Partrec.Code.evaln p.unpair.2 (Denumerable.ofNat Nat.Partrec.Code p.unpair.1)
          p.unpair.1 with
      | none => rfl
      | some v => cases v <;> rfl
  exact Primrec.nat_iff.mp h

/-- Exact `Incomplete.PR` code computing `kleeneZeroNat` (`0` iff `evaln s c_e e = some 0`). -/
noncomputable def kleeneZero1 : PR :=
  Classical.choose (exists_pr_of_nat_primrec_bnd primrec_kleeneZeroNat)

private theorem bnd_kleeneZero1 : Obj.bnd kleeneZero1 ≤ 1 :=
  (Classical.choose_spec (exists_pr_of_nat_primrec_bnd primrec_kleeneZeroNat)).2

private theorem kleeneZero1_computes : Computes1 kleeneZero1 kleeneZeroNat :=
  (Classical.choose_spec (exists_pr_of_nat_primrec_bnd primrec_kleeneZeroNat)).1

/-- 2-variable `Incomplete.PR` code for `kleeneZeroHaltPR e s` (`0` iff `evaln s c_e e = some 0`). -/
noncomputable def kleeneZeroHaltPR : PR :=
  PR.push mathPairC kleeneZero1

private theorem bnd_kleeneZeroHaltPR : Obj.bnd kleeneZeroHaltPR ≤ 2 := by
  have hb := bnd_kleeneZero1
  have h1 := bnd_mathPairC
  simp only [kleeneZeroHaltPR, Obj.bnd]; omega

theorem kleeneZeroHaltPR_computes :
    Computes2 kleeneZeroHaltPR
      (fun e s => match Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e with
        | some 0 => 0
        | _ => 1) := by
  intro ρ
  rw [kleeneZeroHaltPR, eval_push kleeneZero1_computes, mathPairC_computes, kleeneZeroNat,
    Nat.unpair_pair]

/-- `Incomplete.PR` coordinate-witness matrix for `kleeneTree`'s unique leftmost branch on
`[e, w, s]` (yielding the syntactic `Π⁰₃` first-order coordinate sentence
`pi03Sentence kleeneLeftmostRelPR`; classically each coordinate is determined by the `Σ⁰₁`
zero-halting predicate `∃ t, evaln t c_e e = some 0`):
- `w = 0`: asserts `b_left e = false`, checked via `∀ s, kleeneZeroHaltPR e s ≠ 0`
  (covers both positive halting outputs and unconstrained divergent coordinates, which take
  `false` on the leftmost path);
- `w = t + 1`: asserts `b_left e = true` witnessed at stage `t`, checked via
  `kleeneZeroHaltPR e t = 0` (`evaln t c_e e = some 0`, which forces `b e = true`). -/
noncomputable def kleeneLeftmostRelPR : PR :=
  ifz (.var 1)
    (ifz (comp2 kleeneZeroHaltPR (.var 0) (.var 2)) (PR.num 1) PR.zero)
    (comp2 kleeneZeroHaltPR (.var 0) (PR.push (.var 1) predC))

theorem kleeneLeftmostRelPR_iff_isLeftmost (b : ℕ → Bool) :
    IsLeftmostBranch kleeneTree b ↔
      ∃ w : ℕ → ℕ, (∀ e : ℕ, decide (w e ≠ 0) = b e) ∧
        ∀ e s : ℕ, kleeneLeftmostRelPR.eval (valOfList [e, w e, s]) = 0 := by
  rw [kleeneTree_isLeftmost_iff_zero_eval]
  have hrel : ∀ e w s : ℕ, kleeneLeftmostRelPR.eval (valOfList [e, w, s]) = 0 ↔
      (w = 0 ∧ Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e ≠ some 0) ∨
      (0 < w ∧ Nat.Partrec.Code.evaln (w - 1) (Denumerable.ofNat Nat.Partrec.Code e) e = some 0) := by
    intro e w s
    rw [kleeneLeftmostRelPR, eval_ifz, eval_var]
    cases w with
    | zero =>
      simp only [↓reduceIte, eval_ifz, eval_comp2 kleeneZeroHaltPR_computes,
        eval_num, PR.eval, valOfList, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, true_and, Nat.lt_irrefl, false_and, or_false]
      cases Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e with
      | none => simp
      | some v => cases v <;> simp
    | succ t =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        eval_comp2 kleeneZeroHaltPR_computes, eval_push predC_computes, eval_var,
        valOfList, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Nat.add_sub_cancel, false_and, Nat.succ_pos, true_and, false_or]
      cases Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) e with
      | none => simp
      | some v => cases v <;> simp
  constructor
  · intro hb
    classical
    let w : ℕ → ℕ := fun e =>
      if h : ∃ s : ℕ, Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e = some 0
      then Nat.find h + 1 else 0
    refine ⟨w, fun e => ?_, fun e s => ?_⟩
    · dsimp only [w]
      split_ifs with h
      · have hbe : b e = true := (hb e).mpr h
        simp [hbe]
      · have hbe : b e = false := Bool.eq_false_iff.mpr fun ht => h ((hb e).mp ht)
        simp [hbe]
    · rw [hrel]
      dsimp only [w]
      split_ifs with h
      · right
        exact ⟨Nat.succ_pos _, by simpa using Nat.find_spec h⟩
      · left
        exact ⟨rfl, fun hs => h ⟨s, hs⟩⟩
  · rintro ⟨w, hwb, hspec⟩ e
    constructor
    · intro hbe
      have hwne : w e ≠ 0 := by
        have h := hwb e
        rw [hbe] at h
        exact of_decide_eq_true h
      rcases (hrel e (w e) 0).mp (hspec e 0) with ⟨hz, _⟩ | ⟨_, h0⟩
      · exact False.elim (hwne hz)
      · exact ⟨w e - 1, h0⟩
    · rintro ⟨s, hs⟩
      rcases (hrel e (w e) s).mp (hspec e s) with ⟨_, hne⟩ | ⟨hpos, _⟩
      · exact False.elim (hne hs)
      · rw [← hwb e]
        exact decide_eq_true (Nat.pos_iff_ne_zero.mp hpos)

/-- **Kleene Leftmost-Branch Coordinate Existence inside `clEnv` vs. Constructive Unprovability
in `natEnv`:**
For the exact `Incomplete.PR` coordinate-witness relation `kleeneLeftmostRelPR` tied to Mathlib's
`kleeneTree`:
- `BProvable clEnv (pi03Sentence kleeneLeftmostRelPR)` holds (first-order coordinate witness
  existence via classical excluded middle on `∃ₒ t, ev kleeneZeroHaltPR [e, t] =ₒ 0`, distinct
  from second-order function quantification which first-order bounded arithmetic does not possess);
- `¬ BProvable natEnv (pi03Sentence kleeneLeftmostRelPR)` holds (by `natEnv_pi03_skolem_computable`,
  since any computable Skolem function `w` produces the computable leftmost branch
  `e ↦ decide (w e ≠ 0)` of `kleeneTree`, contradicting `kleeneTree_no_computable_branch`). -/
theorem clEnv_vs_natEnv_kleeneLeftmost :
    BProvable clEnv (pi03Sentence kleeneLeftmostRelPR) ∧
    ¬ BProvable natEnv (pi03Sentence kleeneLeftmostRelPR) := by
  constructor
  · show Thm (bounded clEnv) [] (pi03Sentence kleeneLeftmostRelPR)
    ointro
    -- Γ = [e:nat (0)]
    ocases (clEnv_lem (P := ex (EqN (ev kleeneZeroHaltPR [.bvar 1, .bvar 0]) zero)) (by otype)) with hex hno
    · -- Γ = [hex, e:nat (1)]
      ocases hex with ht
      -- Γ = [ht, t:nat (1), hex, e:nat (3)]
      oexists (S (.bvar 1))
      ointro
      -- Γ = [s:nat (0), ht, t:nat (2), hex, e:nat (4)]
      orw [ev_ifz_succ (f := kleeneLeftmostRelPR) rfl (by otype) (by otype) (Thm.refl (by otype))]
      orw [ev_comp2_trim rfl bnd_kleeneZeroHaltPR (by otype), ev_push rfl (by otype),
        ev_fn1 (f := predC) (by otype), pred_succ (by otype)]
      olift ht
      exact ht
    · -- Γ = [hno, e:nat (1)]
      oexists zero
      ointro
      -- Γ = [s:nat (0), hno, e:nat (2)]
      orw [ev_ifz_zero (f := kleeneLeftmostRelPR) rfl (by otype) (Thm.refl zeroTy)]
      ocases (zero_or_succ (n := ev (comp2 kleeneZeroHaltPR (.var 0) (.var 2)) [.bvar 2, zero, .bvar 0])
          (by otype)) with hz hs
      · -- Γ = [hz, s:nat (1), hno, e:nat (3)]
        oexfalso
        orw [ev_comp2_trim rfl bnd_kleeneZeroHaltPR (by otype)] at hz
        olift hno
        ohave hex_w : ∃ₒ t, ev kleeneZeroHaltPR [.bvar 4, t] =ₒ zero := by
          oexists (.bvar 1)
          exact hz
        exact hno.mp hex_w
      · ocases hs with hsc
        orw [ev_ifz_succ rfl (by otype) (by otype) hsc]
  · intro hp
    rcases natEnv_pi03_skolem_computable kleeneLeftmostRelPR hp with ⟨w, hw_comp, hw_spec⟩
    let b : ℕ → Bool := fun e => decide (w e ≠ 0)
    have hb_comp : Computable b := by
      have hne0 : Primrec fun n : ℕ => decide (n ≠ 0) :=
        (Primrec.nat_casesOn Primrec.id (Primrec.const false) (Primrec.const true).to₂).of_eq fun n => by
          cases n <;> simp
      exact hne0.to_comp.comp hw_comp
    have hb_left : IsLeftmostBranch kleeneTree b :=
      (kleeneLeftmostRelPR_iff_isLeftmost b).mpr ⟨w, fun _ => rfl, hw_spec⟩
    exact kleeneTree_no_computable_branch b hb_left.1 hb_comp

end InternalProofs

end InternalHorizon
end Synora
