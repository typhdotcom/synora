module

public import Incomplete.Int.CheckerStack
public import Incomplete.Int.Friedman
public import Synora.Face

/-!
# Native `Incomplete` Bounded-Arithmetic Checker-Stack Face across `Synora.Face`

Embeds `Incomplete`'s constructive (`natEnv`) and classical (`clEnv`) bounded type theories
directly as `Synora.FaceSystem`s over the mixed checker-stack face `checkerStackFace`:
- Queries `q = (w, P) : List Bool × VExpr` (where `false` is the constructive bounded checker
  `bchkT natT` and `true` is the classical bounded checker `bchkT clT`, applied innermost-first
  via `w.foldl`).
- Shadows `Bool`: whether `BProvable env (boolStack w P)` holds.

Main results (flowing natively through `Synora.FaceEquiv`):
1. **Lossless Friedman Recovery on Boxed & `Σ₁` Queries (`checkerStackFace_boxed_equiv`):**
   `checkerStackFaceSystem natEnv` and `checkerStackFaceSystem clEnv` are operationally
   indistinguishable under all adaptive protocols whose queries lie in `BoxedSigmaProtocols`
   (nonempty stacks `w ≠ []`, `Σ₁` checker sentences `ProvC T R`, or `falseS`), proved via
   `Incomplete.CheckerStack.provable_iff`, `Incomplete.bsigma_conservative_provC`, and
   `Incomplete.bsigma_conservative_false`.
2. **Depth-0 Holonomy at `lemBot` (`checkerStackFace_lemBot_separated`):**
   Unboxed letterless excluded middle `lemBot = BProvN ⊥ ∨ ¬BProvN ⊥` is provable in `clEnv`
   yet unprovable in `natEnv`, separating the two systems at tick 0 (`¬ FullFaceEquiv`).
3. **Internal Commutation & Sharp Transfer Law (`incomplete_checker_stack_recovery_law`):**
   Mixed stack normalization above `P` is equivalent to constructive transfer
   `BProv P → BProvN P` (`CheckerStack.normalize_iff`); at `lemBot`, single transfer is
   constructively equivalent to `BProvN (BProvN ⊥)` and fails even classically, whereas
   every second transfer commutes constructively (`CheckerStack.transfer_sharp`).
-/

@[expose] public section

namespace Synora
namespace IncompleteFace

open Lean4Lean Incomplete Incomplete.Obj Incomplete.CheckerStack

/-- Wraps `P` in the constructive (`false`) or classical (`true`) bounded checker. -/
noncomputable def wrapBool (P : VExpr) (b : Bool) : VExpr :=
  ProvC (bchkT (if b then clT else natT)) P

/-- Mixed checker stack indexed by `List Bool` (innermost first), matching
`Incomplete.CheckerStack.stack`. -/
noncomputable def boolStack (w : List Bool) (P : VExpr) : VExpr :=
  w.foldl wrapBool P

/-- Converts a `Bool` checker tag (`false = i`, `true = c`) into `CheckerStack.Kind`. -/
def toKind (b : Bool) : CheckerStack.Kind :=
  if b then .c else .i

theorem boolStack_eq_stack (w : List Bool) (P : VExpr) :
    boolStack w P = CheckerStack.stack (w.map toKind) P := by
  induction w generalizing P with
  | nil => rfl
  | cons b w ih =>
    simp only [boolStack, List.foldl_cons, List.map_cons, CheckerStack.stack]
    have hwrap : wrapBool P b = CheckerStack.box (toKind b) P := by
      cases b <;> rfl
    rw [hwrap]
    exact ih (CheckerStack.box (toKind b) P)

/-- The native `Incomplete` checker-stack face: `R₀` queries `(w, P) : List Bool × VExpr`
and receives the bounded provability bit of `boolStack w P`. -/
abbrev checkerStackFace : Face :=
  ⟨List Bool × VExpr, Bool⟩

/-- Native `FaceSystem` exposing bounded provability of mixed checker stacks in `env`. -/
noncomputable def checkerStackFaceSystem (env : VEnv) : FaceSystem checkerStackFace where
  State := Unit
  init := ()
  step _ q := ((), @decide (BProvable env (boolStack q.1 q.2)) (Classical.propDecidable _))

/-- Queries lying in the Friedman-conservative (boxed / `Σ₁` / `⊥`) fragment of
`checkerStackFace`. -/
def IsBoxedOrSigmaQuery (q : checkerStackFace.Q) : Prop :=
  q.1 ≠ [] ∨ (∃ T R, q.2 = ProvC T R) ∨ q.2 = falseS

/-- Adaptive local protocols whose queries stay inside the boxed / `Σ₁` / `⊥` fragment. -/
def BoxedSigmaProtocols : ProtocolClass checkerStackFace :=
  fun _ P => ∀ m, IsBoxedOrSigmaQuery (P.query m)

private theorem bprovable_nat_iff_cl_of_boxedOrSigma {q : checkerStackFace.Q}
    (hq : IsBoxedOrSigmaQuery q) :
    BProvable natEnv (boolStack q.1 q.2) ↔ BProvable clEnv (boolStack q.1 q.2) := by
  rcases q with ⟨w, P⟩
  rw [boolStack_eq_stack]
  cases w with
  | cons b w' =>
    simp only [List.map_cons]
    have hp := CheckerStack.provable_iff (w'.map toKind) (toKind b) P
    exact hp.1.trans hp.2.symm
  | nil =>
    simp only [List.map_nil, CheckerStack.stack]
    constructor
    · intro ⟨e, he⟩
      exact ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩
    · intro hcl
      rcases hq with hne | ⟨T, R, rfl⟩ | rfl
      · exact False.elim (hne rfl)
      · exact bsigma_conservative_provC T R hcl
      · exact bsigma_conservative_false hcl

/-- **Lossless Friedman Recovery on the Boxed/`Σ₁` Checker-Stack Face:**
`natEnv` and `clEnv` are operationally indistinguishable across `checkerStackFace` under every
adaptive protocol in `BoxedSigmaProtocols`. -/
theorem checkerStackFace_boxed_equiv :
    FaceEquiv BoxedSigmaProtocols
      (checkerStackFaceSystem natEnv) (checkerStackFaceSystem clEnv) := by
  intro M P hP n
  have hrun : ∀ k,
      run P (checkerStackFaceSystem natEnv) k = run P (checkerStackFaceSystem clEnv) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run, run, ih]
      let ms := run P (checkerStackFaceSystem clEnv) k
      have hiff := bprovable_nat_iff_cl_of_boxedOrSigma (hP ms.1)
      have hdec : @decide (BProvable natEnv (boolStack (P.query ms.1).1 (P.query ms.1).2))
            (Classical.propDecidable _) =
          @decide (BProvable clEnv (boolStack (P.query ms.1).1 (P.query ms.1).2))
            (Classical.propDecidable _) := by
        by_cases h : BProvable clEnv (boolStack (P.query ms.1).1 (P.query ms.1).2)
        · simp [h, hiff.mpr h]
        · have hnot : ¬ BProvable natEnv (boolStack (P.query ms.1).1 (P.query ms.1).2) :=
            fun hn => h (hiff.mp hn)
          simp [h, hnot]
      exact Prod.ext (congrArg (P.update ms.1) hdec) rfl
  have hiff := bprovable_nat_iff_cl_of_boxedOrSigma (hP (run P (checkerStackFaceSystem clEnv) n).1)
  have hdec : @decide (BProvable natEnv
          (boolStack (P.query (run P (checkerStackFaceSystem clEnv) n).1).1
            (P.query (run P (checkerStackFaceSystem clEnv) n).1).2))
        (Classical.propDecidable _) =
      @decide (BProvable clEnv
          (boolStack (P.query (run P (checkerStackFaceSystem clEnv) n).1).1
            (P.query (run P (checkerStackFaceSystem clEnv) n).1).2))
        (Classical.propDecidable _) := by
    by_cases h : BProvable clEnv
        (boolStack (P.query (run P (checkerStackFaceSystem clEnv) n).1).1
          (P.query (run P (checkerStackFaceSystem clEnv) n).1).2)
    · simp [h, hiff.mpr h]
    · have hnot : ¬ BProvable natEnv
          (boolStack (P.query (run P (checkerStackFaceSystem clEnv) n).1).1
            (P.query (run P (checkerStackFaceSystem clEnv) n).1).2) :=
        fun hn => h (hiff.mp hn)
      simp [h, hnot]
  rw [transcript, transcript, hrun n]
  exact Prod.ext rfl hdec

/-- **Depth-0 Logical Holonomy across `checkerStackFace`:**
Unboxed `lemBot = BProvN ⊥ ∨ ¬BProvN ⊥` is provable in `clEnv`, unprovable in `natEnv`,
and separates `checkerStackFaceSystem natEnv` from `checkerStackFaceSystem clEnv` at tick 0. -/
theorem checkerStackFace_lemBot_separated :
    BProvable clEnv CheckerStack.lemBot ∧
    ¬ BProvable natEnv CheckerStack.lemBot ∧
    ¬ FullFaceEquiv (checkerStackFaceSystem natEnv) (checkerStackFaceSystem clEnv) := by
  have hcl : BProvable clEnv CheckerStack.lemBot :=
    (CheckerStack.provable_iff [] .c CheckerStack.lemBot).1.mp
      (CheckerStack.separate [] []).1
  have hnotnat : ¬ BProvable natEnv CheckerStack.lemBot := by
    intro hnat
    exact (CheckerStack.separate [] []).2
      ((CheckerStack.provable_iff [] .i CheckerStack.lemBot).2.mpr hnat)
  refine ⟨hcl, hnotnat, ?_⟩
  intro heq
  let P : Protocol checkerStackFace Unit := ⟨(), fun _ => ([], CheckerStack.lemBot), fun _ _ => ()⟩
  have h0 := congrArg Prod.snd (heq Unit P trivial 0)
  change @decide (BProvable natEnv CheckerStack.lemBot) (Classical.propDecidable _) =
    @decide (BProvable clEnv CheckerStack.lemBot) (Classical.propDecidable _) at h0
  simp [hcl, hnotnat] at h0

/-- **Native `Incomplete` Checker-Stack Adjoint-Recovery Law across `Synora.Face`:**
1. Lossless Friedman recovery on all boxed and `Σ₁` queries (`FaceEquiv BoxedSigmaProtocols`).
2. Strict depth-0 separation at `lemBot` (`¬ FullFaceEquiv`).
3. Internal commutation: mixed stack normalization above `P` is equivalent to constructive
   transfer `BProv P → BProvN P` (`CheckerStack.normalize_iff`).
4. Sharp transfer boundary: at `lemBot`, single transfer is constructively equivalent to
   `BProvN (BProvN ⊥)` and fails even classically, while two transfers always succeed
   constructively (`CheckerStack.transfer_lemBot`, `CheckerStack.transfer_sharp`). -/
theorem incomplete_checker_stack_recovery_law :
    FaceEquiv BoxedSigmaProtocols
      (checkerStackFaceSystem natEnv) (checkerStackFaceSystem clEnv) ∧
    ¬ FullFaceEquiv (checkerStackFaceSystem natEnv) (checkerStackFaceSystem clEnv) ∧
    (∀ P : VExpr, BDefEq natEnv [] P P (.sort .zero) →
      ((∀ w : List Bool,
          BProvable natEnv (Obj.iff (boolStack w P) (iterBProvN w.length P))) ↔
        BProvable natEnv (CheckerStack.transfer P))) ∧
    BProvable natEnv (Obj.iff (CheckerStack.transfer CheckerStack.lemBot) (BProvN (BProvN falseS))) ∧
    ¬ BProvable clEnv (CheckerStack.transfer CheckerStack.lemBot) ∧
    (∀ P : VExpr, BProvable natEnv (CheckerStack.transfer (CheckerStack.transfer P))) := by
  refine ⟨checkerStackFace_boxed_equiv, checkerStackFace_lemBot_separated.2.2, ?_,
    CheckerStack.transfer_lemBot, CheckerStack.transfer_sharp.1, CheckerStack.transfer_sharp.2⟩
  intro P hp
  have hnorm := CheckerStack.normalize_iff hp
  constructor
  · intro hall
    refine hnorm.mp fun w => ?_
    let wb : List Bool := w.map fun | .i => false | .c => true
    have hmap : wb.map toKind = w := by
      induction w with
      | nil => rfl
      | cons b w ih => cases b <;> simp [wb, toKind, ih]
    have hlen : wb.length = w.length := List.length_map _
    have h := hall wb
    rw [boolStack_eq_stack, hmap, hlen] at h
    exact h
  · intro htr w
    rw [boolStack_eq_stack]
    simpa [List.length_map] using hnorm.mpr htr (w.map toKind)

end IncompleteFace
end Synora
