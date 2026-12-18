module

public import Incomplete.Int.CheckerStack
public import Incomplete.Int.ElimDNE
public import Incomplete.Int.Friedman
public import Incomplete.Int.Gluing
public import Synora.Face
public import Synora.IncompleteDefs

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
4. **Two-Panel `RecoverySystem` (`incompleteRecoverySystem`) & Uniqueness (`bRec_least_in_fiber`,
   `bRec_unique_of_least_in_fiber`, `incomplete_commutes_vs_transfer_obstruction`):**
   The recovery face `checkerStackRecoveryFace := ⟨{q // IsProvCQuery q} ⊕ Unit, Bool⟩` combines
   the boxed/`ProvC` panel (`.inl q`) with an explicit global classical-validity query (`.inr ()`:
   whether `IsClassicalExt T` holds). The canonical pullback `bRec` preserves the `ProvC` panel,
   returns a constructive `extNat P`, depends only on the `ProvC` panel, and is **uniquely
   characterized** on every datum as the least theory in its `ProvC`-panel fiber (`bExtNat trueS`
   on the base fiber, and the unique constructive `extNat P` on every non-base fiber).
   Furthermore, `incomplete_commutes_vs_transfer_obstruction` proves that global face-reproduction
   `Commutes (bObs T)` cannot be identified with local sentence transfer `BProvable natEnv (transfer P)`
   in either direction (`trueS` satisfies `transfer` while `bExtCl trueS` fails `Commutes`;
   `bExtNat lemBot` satisfies `Commutes` while `lemBot` fails `transfer`).
-/

@[expose] public section

namespace Synora
namespace IncompleteFace

open Lean4Lean Incomplete Incomplete.Obj Incomplete.CheckerStack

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

/-! ### Instance 3 of `RecoverySystem`: Native `Incomplete` Checker-Stack Extensions -/

open Gluing ZFSet Friedman VExpr
attribute [local instance] Classical.propDecidable

theorem trueSTy : BDefEq natEnv [] trueS trueS (.sort .zero) :=
  impTy (env := bounded natEnv) (falseTy (env := bounded natEnv)) (falseTy (env := bounded natEnv))

theorem bprovable_nat_trueS : BProvable natEnv trueS :=
  Thm.introH (env := bounded natEnv) (falseTy (env := bounded natEnv)) id

private theorem boolStack_eq_provC_of_isProvCQuery {q : checkerStackFace.Q}
    (hq : IsProvCQuery q) : ∃ T R, boolStack q.1 q.2 = ProvC T R := by
  rcases q with ⟨w, Q⟩
  cases w with
  | nil =>
    rcases hq with hne | ⟨T, R, rfl⟩
    · exact False.elim (hne rfl)
    · exact ⟨T, R, rfl⟩
  | cons b w' =>
    have haux : ∀ (u : List Bool) (c : Bool) (X : VExpr),
        ∃ T R, boolStack (c :: u) X = ProvC T R := by
      intro u
      induction u with
      | nil =>
        intro c X
        exact ⟨bchkT (if c then clT else natT), X, rfl⟩
      | cons d u ih =>
        intro c X
        simpa only [boolStack, List.foldl_cons] using ih d (wrapBool X c)
    exact haux w' b Q

private theorem bdefeq_nat_to_cl {Γ : List VExpr} {e₁ e₂ T : VExpr}
    (h : BDefEq natEnv Γ e₁ e₂ T) : BDefEq clEnv Γ e₁ e₂ T :=
  Friedman.bdefeq_mono natEnv_le_clEnv h

private theorem bprovable_nat_to_cl {P : VExpr} (h : BProvable natEnv P) : BProvable clEnv P := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, bdefeq_nat_to_cl he⟩

private theorem lemBotTy_nat : BDefEq natEnv [] CheckerStack.lemBot CheckerStack.lemBot (.sort .zero) :=
  disjTy (env := bounded natEnv)
    (ProvTy (env := bounded natEnv) (bchkT natT) falseS)
    (negTy (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) falseS))

theorem isRecoveryPayload_trueS : IsRecoveryPayload trueS :=
  Or.inl rfl

theorem isRecoveryPayload_lemBot : IsRecoveryPayload CheckerStack.lemBot :=
  Or.inr (Or.inl rfl)

theorem isRecoveryPayload_falseS : IsRecoveryPayload falseS :=
  Or.inr (Or.inr (Or.inl rfl))

theorem isRecoveryPayload_provC (T : PR) (R : VExpr) : IsRecoveryPayload (ProvC T R) :=
  Or.inr (Or.inr (Or.inr ⟨T, R, rfl⟩))

/-- Exact `ProvC` conservativity across the entire payload family: for every valid payload `P`
and every boxed/`ProvC` query `q`, `extCl P q ↔ extNat P q`. -/
theorem extCl_iff_extNat_on_provC {P : VExpr} (hP : IsRecoveryPayload P)
    {q : checkerStackFace.Q} (hq : IsProvCQuery q) :
    extCl P q ↔ extNat P q := by
  obtain ⟨T', R', hqeq⟩ := boolStack_eq_provC_of_isProvCQuery hq
  simp only [extCl, extNat, hqeq]
  have hQ_ty : BDefEq natEnv [] (ProvC T' R') (ProvC T' R') (.sort .zero) :=
    ProvTy (env := bounded natEnv) T' R'
  constructor
  · intro hcl
    rcases hP with rfl | rfl | rfl | ⟨T, R, rfl⟩
    · have hcl' : BProvable clEnv (ProvC T' R') :=
        Thm.mp (env := bounded clEnv) hcl (bprovable_nat_to_cl bprovable_nat_trueS)
      have hnat' : BProvable natEnv (ProvC T' R') := bsigma_conservative_provC T' R' hcl'
      exact Thm.mp (env := bounded natEnv) (imp_k1 (env := bounded natEnv) hQ_ty trueSTy) hnat'
    · have hcl' : BProvable clEnv (ProvC T' R') :=
        Thm.mp (env := bounded clEnv) hcl checkerStackFace_lemBot_separated.1
      have hnat' : BProvable natEnv (ProvC T' R') := bsigma_conservative_provC T' R' hcl'
      exact Thm.mp (env := bounded natEnv) (imp_k1 (env := bounded natEnv) hQ_ty lemBotTy_nat) hnat'
    · exact imp_efq (env := bounded natEnv) hQ_ty
    · exact bprovN_sound_ext
        (Thm.mp (env := bounded natEnv) (bprov_cl_imp_nat_checker_imp T T' R R') (bprov_of_cl hcl))
  · exact bprovable_nat_to_cl

theorem bDatum_exists_nat_of_fst
    (B : {q : checkerStackFace.Q // IsProvCQuery q} → Prop)
    (hB : ∃ T : BTheory, B = fun q => T.val q.1) :
    ∃ P : VExpr, IsRecoveryPayload P ∧
      (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P q.1) = B := by
  obtain ⟨⟨T, P, hP, hT⟩, h1⟩ := hB
  refine ⟨P, hP, ?_⟩
  funext q
  rw [h1]
  rcases hT with rfl | rfl
  · rfl
  · exact propext (extCl_iff_extNat_on_provC hP q.property).symm

/-- Helper lifting a `ProvC`-face predicate `B` to its canonical constructive `BTheory`. -/
noncomputable def bLift
    (B : {q : checkerStackFace.Q // IsProvCQuery q} → Prop)
    (hB : ∃ T : BTheory, B = fun q => T.val q.1) : BTheory :=
  if B = (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => extNat trueS q.1) then
    bExtNat trueS isRecoveryPayload_trueS
  else
    bExtNat (Classical.choose (bDatum_exists_nat_of_fst B hB))
      (Classical.choose_spec (bDatum_exists_nat_of_fst B hB)).1

/-- **Canonical Friedman/CheckerStack pullback `BDatum → BTheory`:**
depends only on the `ProvC` panel `d.val.1`; selects `natEnv` (`extNat trueS`) on the base
`ProvC`-face fiber (containing `extNat trueS`, `extNat lemBotS`, `extCl trueS`, `extCl lemBotS`)
and on every non-base fiber selects the unique constructive `extNat P` lifting `d.val.1` (via
`extCl_iff_extNat_on_provC`). As proved in `bRec_least_in_fiber` and `bRec_unique_of_least_in_fiber`,
this makes `bRec d` the **unique least theory** in its `ProvC`-panel fiber on every `d : BDatum`,
completely independent of `Classical.choose`. -/
noncomputable def bRec (d : BDatum) : BTheory :=
  bLift d.val.1 (let ⟨T, h1, _⟩ := d.property; ⟨T, h1⟩)

theorem bRec_eq_of_fst_eq {d₁ d₂ : BDatum} (h : d₁.val.1 = d₂.val.1) :
    bRec d₁ = bRec d₂ := by
  have hl : ∀ {B₁ B₂ : {q : checkerStackFace.Q // IsProvCQuery q} → Prop}
      (heq : B₁ = B₂) (h₁ : ∃ T : BTheory, B₁ = fun q => T.val q.1)
      (h₂ : ∃ T : BTheory, B₂ = fun q => T.val q.1),
      bLift B₁ h₁ = bLift B₂ h₂ := by
    rintro _ _ rfl _ _
    rfl
  exact hl h _ _

theorem bObs_bRec_fst (d : BDatum) : (bObs (bRec d)).val.1 = d.val.1 := by
  have hB : ∃ T : BTheory, d.val.1 = fun q => T.val q.1 :=
    let ⟨T, h1, _⟩ := d.property; ⟨T, h1⟩
  change (fun q => (bLift d.val.1 hB).val q.1) = d.val.1
  simp only [bLift]
  by_cases h : d.val.1 = (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => extNat trueS q.1)
  · simp [h, bExtNat]
  · simp only [h, ↓reduceIte, bExtNat]
    exact (Classical.choose_spec (bDatum_exists_nat_of_fst d.val.1 hB)).2

theorem checkerStackRecoveryFaceEquiv_iff_bObs_eq (T₁ T₂ : BTheory) :
    FullFaceEquiv (checkerStackRecoveryFaceSystem T₁) (checkerStackRecoveryFaceSystem T₂) ↔
      bObs T₁ = bObs T₂ := by
  constructor
  · intro heq
    apply Subtype.ext
    apply Prod.ext
    · funext q
      have h0 := congrArg Prod.snd (heq Unit ⟨(), fun _ => .inl q, fun _ _ => ()⟩ trivial 0)
      simp only [transcript, run, checkerStackRecoveryFaceSystem, Sum.elim_inl] at h0
      exact propext (decide_eq_decide.mp h0)
    · have h0 := congrArg Prod.snd (heq Unit ⟨(), fun _ => .inr (), fun _ _ => ()⟩ trivial 0)
      simpa only [transcript, run, checkerStackRecoveryFaceSystem, Sum.elim_inr, bObs] using h0
  · intro hobs
    have h1 : (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => T₁.val q.1) =
        (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => T₂.val q.1) :=
      congrArg (fun d => d.val.1) hobs
    have h2 : @decide (IsClassicalExt T₁.val) (Classical.propDecidable _) =
        @decide (IsClassicalExt T₂.val) (Classical.propDecidable _) :=
      congrArg (fun d => d.val.2) hobs
    refine faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ q => by
          cases q with
          | inl qb =>
            have hqb := congrFun h1 qb
            simp [checkerStackRecoveryFaceSystem, hqb]
          | inr u =>
            simpa [checkerStackRecoveryFaceSystem] using h2
        step_rel := fun _ _ => trivial }

/-- **Instance 3 of `RecoverySystem` — Native `Incomplete` Checker-Stack Recovery.** -/
noncomputable def incompleteRecoverySystem :
    RecoverySystem checkerStackRecoveryFace (AllProtocols checkerStackRecoveryFace) where
  S := BTheory
  O := BDatum
  sys := checkerStackRecoveryFaceSystem
  obs := bObs
  faithful := checkerStackRecoveryFaceEquiv_iff_bObs_eq
  recover := bRec
  Commutes d := d.val.2 = true ↔ IsClassicalExt (bRec d).val
  commutes_iff_reproduces d := by
    have hfst : (bObs (bRec d)).val.1 = d.val.1 := bObs_bRec_fst d
    constructor
    · intro hcomm
      apply Subtype.ext
      apply Prod.ext hfst
      change @decide (IsClassicalExt (bRec d).val) (Classical.propDecidable _) = d.val.2
      cases hd2 : d.val.2 with
      | true => exact decide_eq_true (hcomm.mp hd2)
      | false =>
        exact decide_eq_false fun hcl => by
          have := hcomm.mpr hcl
          rw [hd2] at this
          cases this
    · intro hobs
      have h2 := congrArg (fun x => x.val.2) hobs
      change @decide (IsClassicalExt (bRec d).val) (Classical.propDecidable _) = d.val.2 at h2
      constructor
      · intro ht; rw [ht] at h2; exact of_decide_eq_true h2
      · intro hcl; rw [← h2]; exact decide_eq_true hcl

/-! #### Gluing Disjunction Property over `Δ = [¬□⊥]` and Regime II Control for `Incomplete` -/

/-- Context-general gluing disjunction property: any glued inhabitant of `disj A B` over context `Δ`
yields a syntactic derivation of `A` or `B` in `Δ`. -/
private theorem bdisj_property_gluing {Δ : List VExpr} {A B e : VExpr} {s : ZS}
    (hA : BDefEq natEnv [] A A (.sort .zero)) (hB : BDefEq natEnv [] B B (.sort .zero))
    (hm : gmk e s ∈ ginterp Δ (disj A B) Subst.id ρ0) :
    Thm (bounded natEnv) Δ A ∨ Thm (bounded natEnv) Δ B := by
  let R_syn : VExpr := disj A B
  let R_sem : ZS := if Thm (bounded natEnv) Δ A ∨ Thm (bounded natEnv) Δ B then gProofs Δ R_syn else empty
  have hR_ty0 : BDefEq natEnv [] R_syn R_syn (.sort .zero) := disjTy (env := bounded natEnv) hA hB
  have hR_ty : BDefEq natEnv Δ R_syn R_syn (.sort .zero) := bdefeq_append (Δ := Δ) hR_ty0
  have hR_closed : GClosed Δ R_syn R_sem := by
    dsimp only [R_sem]; by_cases hdp : Thm (bounded natEnv) Δ A ∨ Thm (bounded natEnv) Δ B
    · rw [ite_eq_left hdp]; exact gProofs_closed Δ R_syn
    · rw [ite_eq_right hdp]; exact GClosed.empty Δ R_syn
  have hpR : gmk R_syn R_sem ∈ gPropU Δ :=
    mem_gPropU.2 ⟨R_syn, R_sem, rfl, hR_ty, by
      dsimp only [R_sem]; by_cases hdp : Thm (bounded natEnv) Δ A ∨ Thm (bounded natEnv) Δ B
      · right; rw [ite_eq_left hdp]
      · left; rw [ite_eq_right hdp]⟩
  have hCA : GClosed Δ A (ginterp Δ A Subst.id ρ0) :=
    gPropU_elem_closed (ginterp_closed_prop (Δ := Δ) hA)
  have hCB : GClosed Δ B (ginterp Δ B Subst.id ρ0) :=
    gPropU_elem_closed (ginterp_closed_prop (Δ := Δ) hB)
  simp only [disj, imp, ginterp, VLevel.eval, guniv] at hm
  obtain ⟨_, _, hfeq, _, _, happ0, _, _⟩ := mem_gPi.1 hm
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
  have hm1 := happ0 (gmk R_syn R_sem) hpR (by rw [gSyn_gmk]; exact hR_ty)
  obtain ⟨fA, hfA0⟩ : Thm (bounded natEnv) [] (imp A R_syn) := by
    refine Thm.intro (env := bounded natEnv) hA ?_
    have hdisj := Thm.disjI1 (env := bounded natEnv) (Γ := [A])
      (weakTy (env := bounded natEnv) hA) (weakTy (env := bounded natEnv) hB)
      (Thm.hyp (env := bounded natEnv) .zero)
    simpa only [R_syn, disj_liftN, VExpr.lift] using hdisj
  obtain ⟨fB, hfB0⟩ : Thm (bounded natEnv) [] (imp B R_syn) := by
    refine Thm.intro (env := bounded natEnv) hB ?_
    have hdisj := Thm.disjI2 (env := bounded natEnv) (Γ := [B])
      (weakTy (env := bounded natEnv) hA) (weakTy (env := bounded natEnv) hB)
      (Thm.hyp (env := bounded natEnv) .zero)
    simpa only [R_syn, disj_liftN, VExpr.lift] using hdisj
  have hfA : BDefEq natEnv Δ fA fA (imp A R_syn) := bdefeq_append (Δ := Δ) hfA0
  have hfB : BDefEq natEnv Δ fB fB (imp B R_syn) := bdefeq_append (Δ := Δ) hfB0
  have hfA_mem : gmk fA empty ∈ gPi Δ A R_syn.lift (ginterp Δ A Subst.id ρ0) (fun _ => R_sem) :=
    gmk_empty_mem_gPi_prop hfA hCA hR_closed fun p hp => by
      obtain ⟨t, _, _, ht⟩ := hCA.1 p hp
      have hdp : Thm (bounded natEnv) Δ A ∨ Thm (bounded natEnv) Δ B := .inl ⟨t, ht⟩
      dsimp only [R_sem]; rw [ite_eq_left hdp]
  have hfB_mem : gmk fB empty ∈ gPi Δ B R_syn.lift (ginterp Δ B Subst.id ρ0) (fun _ => R_sem) :=
    gmk_empty_mem_gPi_prop hfB hCB hR_closed fun p hp => by
      obtain ⟨t, _, _, ht⟩ := hCB.1 p hp
      have hdp : Thm (bounded natEnv) Δ A ∨ Thm (bounded natEnv) Δ B := .inr ⟨t, ht⟩
      dsimp only [R_sem]; rw [ite_eq_left hdp]
  have hsubA : (VExpr.forallE A.lift (VExpr.bvar 0).lift).subst (scons R_syn Subst.id) = imp A R_syn := by
    rw [imp, VExpr.subst, subst_lift_scons, VExpr.subst_id]; congr 1
  have hsubB : (VExpr.forallE B.lift (VExpr.bvar 0).lift).subst (scons R_syn Subst.id) = imp B R_syn := by
    rw [imp, VExpr.subst, subst_lift_scons, VExpr.subst_id]; congr 1
  have hsubA' : (VExpr.bvar 0).lift.subst (Subst.lift (scons R_syn Subst.id)) = R_syn.lift := rfl
  have hm1' : gmk (.app e R_syn) (app s (gmk R_syn R_sem)) ∈
      gPi Δ (imp A R_syn) (imp (imp B R_syn) R_syn).lift
        (gPi Δ A R_syn.lift (ginterp Δ A Subst.id ρ0) (fun _ => R_sem)) (fun _ =>
      gPi Δ (imp B R_syn) R_syn.lift
        (gPi Δ B R_syn.lift (ginterp Δ B Subst.id ρ0) (fun _ => R_sem)) (fun _ => R_sem)) := by
    have hbody1 : (VExpr.forallE (VExpr.forallE B.lift (VExpr.bvar 0).lift) (VExpr.bvar 0).lift).lift.subst
        (Subst.lift (scons R_syn Subst.id)) = (imp (imp B R_syn) R_syn).lift := by
      rw [subst_lift_comm]; congr 1; rw [imp, VExpr.subst, hsubB]; rfl
    have hbody2 : ∀ q : ZS,
        (VExpr.forallE B.lift (VExpr.bvar 0).lift).lift.subst (scons (gSyn q) (scons R_syn Subst.id)) =
        imp B R_syn := fun q => by
      rw [subst_lift_scons]; exact hsubB
    have hbody3 : ∀ q : ZS,
        (VExpr.bvar 0).lift.lift.subst (Subst.lift (scons (gSyn q) (scons R_syn Subst.id))) =
        R_syn.lift := fun q => by
      rw [subst_lift_comm, subst_lift_scons]; rfl
    have hA_eq : A.lift.subst (scons R_syn Subst.id) = A := by
      rw [subst_lift_scons, VExpr.subst_id]
    have hB_eq : ∀ q : ZS, B.lift.lift.subst (scons (gSyn q) (scons R_syn Subst.id)) = B := fun q => by
      rw [subst_lift_scons, subst_lift_scons, VExpr.subst_id]
    simpa only [gSyn_gmk, gSem_gmk, VExpr.subst, ginterp, subst_lift_scons, ginterp_lift, hsubA, hsubA',
      hbody1, hbody2, hbody3, hA_eq, hB_eq, zcons_zero, scons_zero, VExpr.subst_id, imp] using hm1
  obtain ⟨_, _, hfeq1, _, _, happ1, _, _⟩ := mem_gPi.1 hm1'
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq1
  have hm2 := happ1 (gmk fA empty) hfA_mem (by rw [gSyn_gmk]; exact hfA)
  obtain ⟨_, _, hfeq2, _, _, happ2, _, _⟩ := mem_gPi.1 hm2
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq2
  have hm3 := happ2 (gmk fB empty) hfB_mem (by rw [gSyn_gmk]; exact hfB)
  apply Classical.byContradiction; intro hnot
  dsimp only [R_sem] at hm3
  rw [ite_eq_right hnot] at hm3
  exact not_mem_empty _ hm3

private theorem not_extNat_lemBot_classical :
    ¬ IsClassicalExt (extNat CheckerStack.lemBot) := by
  let A : VExpr := BProv (BProv falseS)
  let B : VExpr := neg A
  let lem2 : VExpr := disj A B
  have hBox : BDefEq natEnv [] (BProvN falseS) (BProvN falseS) (.sort .zero) :=
    ProvTy (env := bounded natEnv) (bchkT natT) falseS
  have hNegBox : BDefEq natEnv [] (neg (BProvN falseS)) (neg (BProvN falseS)) (.sort .zero) :=
    negTy (env := bounded natEnv) hBox
  have hA : BDefEq natEnv [] A A (.sort .zero) :=
    ProvTy (env := bounded natEnv) (bchkT clT) (BProv falseS)
  have hB : BDefEq natEnv [] B B (.sort .zero) := negTy (env := bounded natEnv) hA
  have hlem2Ty : BDefEq natEnv [] lem2 lem2 (.sort .zero) := disjTy (env := bounded natEnv) hA hB
  have hcl_lem2 : BProvable clEnv lem2 := by
    have hPL : PL_cl (.or (.box (.box .bot)) (.neg (.box (.box .bot)))) :=
      (PL_cl_iff_GL _).2 ((Modal.GL_iff_dec (by decide)).2 (by decide))
    exact hPL (fun _ => falseS) (fun _ => falseTy (env := bounded clEnv))
  intro hclass
  have hlem_imp : BProvable natEnv (Obj.imp CheckerStack.lemBot lem2) :=
    hclass lem2 hlem2Ty hcl_lem2
  have hneg_to_lem : BProvable natEnv (Obj.imp (neg (BProvN falseS)) CheckerStack.lemBot) := by
    refine Thm.intro (env := bounded natEnv) hNegBox ?_
    have hdisj := Thm.disjI2 (env := bounded natEnv) (Γ := [neg (BProvN falseS)])
      (weakTy (env := bounded natEnv) hBox) (weakTy (env := bounded natEnv) hNegBox)
      (Thm.hyp (env := bounded natEnv) .zero)
    simpa only [CheckerStack.lemBot, disj_liftN, VExpr.lift] using hdisj
  obtain ⟨e, he⟩ : BProvable natEnv (Obj.imp (neg (BProvN falseS)) lem2) :=
    imp_trans (env := bounded natEnv) hNegBox hlem2Ty hneg_to_lem hlem_imp
  let Δ : List VExpr := [neg (BProvN falseS)]
  have hΔ_cons : ¬ Thm (bounded natEnv) Δ falseS := by
    intro hbot
    have hdneg : BProvable natEnv (neg (neg (BProvN falseS))) :=
      Thm.intro (env := bounded natEnv) hNegBox hbot
    have hcl_box : BProvable clEnv (BProvN falseS) :=
      Thm.mp (env := bounded clEnv)
        (imp_dne (env := bounded clEnv) (bdefeq_nat_to_cl hBox) clEnv_dne)
        (bprovable_nat_to_cl hdneg)
    exact bconsistent (bprovN_sound_ext (bsigma_conservative_bprovN falseS hcl_box))
  let Pprf : VExpr := prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0) =ₒ zero
  have hPprf : BDefEq natEnv [nat] Pprf Pprf (.sort .zero) :=
    show (bounded natEnv).HasType [nat] Pprf (.sort .zero) by otype
  have hBox_empty : ginterp Δ (BProvN falseS) Subst.id ρ0 = empty :=
    ginterp_ex_elim hPprf fun k hk => by
      have heq : Pprf.inst (lit k) = (prf (bchkT natT) (numT (encExpr falseS)) (lit k) =ₒ zero) := by
        simp only [Pprf, obj_simp]
      rw [heq] at hk
      exact not_thm_prf_falseS hΔ_cons k hk
  obtain ⟨p0, hp0⟩ : Thm (bounded natEnv) Δ (neg (BProvN falseS)) := by
    have hx := Thm.hyp (env := bounded natEnv) (Γ := Δ) .zero
    have hcl : (neg (BProvN falseS)).ClosedN :=
      (Typing.HasType.closedN (env := bounded natEnv) hNegBox).1
    rw [VExpr.lift, hcl.liftN_eq (Nat.zero_le _)] at hx
    exact hx
  have hNeg_mem : gmk p0 empty ∈ ginterp Δ (neg (BProvN falseS)) Subst.id ρ0 := by
    rw [neg, ginterp_imp_id, hBox_empty, ginterp_falseS]
    exact gmk_empty_mem_gPi_prop hp0 (GClosed.empty Δ _) (GClosed.empty Δ _)
      fun _ h => absurd h (not_mem_empty _)
  have hm := bdefeq_gsound_closed (Δ := Δ) he
  rw [ginterp_imp_id] at hm
  obtain ⟨_, _, hfeq, _, _, happ, _, _⟩ := mem_gPi.1 hm
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
  have hm_lem2 := happ (gmk p0 empty) hNeg_mem (by rw [gSyn_gmk]; exact hp0)
  have hdp := bdisj_property_gluing hA hB hm_lem2
  have hcl_c1 : BProvable clEnv (Obj.iff (BProv falseS) (BProvN falseS)) :=
    bprovable_nat_to_cl bcon_nat_iff_cl
  have hBoxC1 : BDefEq clEnv [] (BProv falseS) (BProv falseS) (.sort .zero) :=
    ProvTy (env := bounded clEnv) (bchkT clT) falseS
  have hNegBoxC1 : BDefEq clEnv [] (neg (BProv falseS)) (neg (BProv falseS)) (.sort .zero) :=
    negTy (env := bounded clEnv) hBoxC1
  have hNegBoxN1_cl : BDefEq clEnv [] (neg (BProvN falseS)) (neg (BProvN falseS)) (.sort .zero) :=
    bdefeq_nat_to_cl hNegBox
  have hneg_equiv : BProvable clEnv (Obj.imp (neg (BProv falseS)) (neg (BProvN falseS))) := by
    have hcl_n2c : BProvable clEnv (Obj.imp (BProvN falseS) (BProv falseS)) :=
      Thm.iffE2 (env := bounded clEnv) hBoxC1 (bdefeq_nat_to_cl hBox) hcl_c1
    refine Thm.intro (env := bounded clEnv) hNegBoxC1 ?_
    have hNegBoxN1_cl_lift : (neg (BProvN falseS)).lift = neg (BProvN falseS) :=
      (Typing.HasType.closedN (env := bounded clEnv) hNegBoxN1_cl).1.liftN_eq (Nat.zero_le _)
    rw [hNegBoxN1_cl_lift]
    have hBoxN_lift : (BProvN falseS).lift = BProvN falseS :=
      (Typing.HasType.closedN (env := bounded clEnv) (bdefeq_nat_to_cl hBox)).1.liftN_eq (Nat.zero_le _)
    have hBoxN_wk : (bounded clEnv).HasType [neg (BProv falseS)] (BProvN falseS) (.sort .zero) :=
      bdefeq_nat_to_cl (bdefeq_append (Δ := [neg (BProv falseS)]) hBox)
    refine Thm.intro (env := bounded clEnv) hBoxN_wk ?_
    have hfl : falseS.lift = falseS := rfl
    rw [hfl]
    have h0 : Thm (bounded clEnv) [BProvN falseS, neg (BProv falseS)] (BProvN falseS) := by
      have hx := Thm.hyp (env := bounded clEnv) (Γ := [BProvN falseS, neg (BProv falseS)]) .zero
      rw [hBoxN_lift] at hx
      exact hx
    have h1 : Thm (bounded clEnv) [BProvN falseS, neg (BProv falseS)] (neg (BProv falseS)) := by
      have hx := Thm.hyp (env := bounded clEnv) (Γ := [BProvN falseS, neg (BProv falseS)]) (.succ .zero)
      have hcl : (neg (BProv falseS)).ClosedN :=
        (Typing.HasType.closedN (env := bounded clEnv) hNegBoxC1).1
      rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN, hcl.liftN_eq (Nat.zero_le _)] at hx
      exact hx
    exact Thm.mp (env := bounded clEnv) h1
      (Thm.mp (env := bounded clEnv)
        (Thm.weak0 (env := bounded clEnv) (Thm.weak0 (env := bounded clEnv) hcl_n2c)) h0)
  rcases hdp with h1 | h2
  · have hAlift : A.lift = A :=
      (Typing.HasType.closedN (env := bounded natEnv) hA).1.liftN_eq (Nat.zero_le _)
    have h1' : Thm (bounded natEnv) Δ A.lift := by rw [hAlift]; exact h1
    have hnat1 : BProvable natEnv (Obj.imp (neg (BProvN falseS)) A) :=
      Thm.intro (env := bounded natEnv) hNegBox h1'
    have hcl1 : BProvable clEnv (Obj.imp (neg (BProv falseS)) A) :=
      imp_trans (env := bounded clEnv) hNegBoxC1 (bdefeq_nat_to_cl hA)
        hneg_equiv (bprovable_nat_to_cl hnat1)
    have hPL : PL_cl (.imp (.neg (.box .bot)) (.box (.box .bot))) := fun _ _ => hcl1
    rw [PL_cl_iff_GL] at hPL
    exact absurd ((Modal.GL_iff_dec (by decide)).1 hPL) (by decide)
  · have hBlift : B.lift = B :=
      (Typing.HasType.closedN (env := bounded natEnv) hB).1.liftN_eq (Nat.zero_le _)
    have h2' : Thm (bounded natEnv) Δ B.lift := by rw [hBlift]; exact h2
    have hnat2 : BProvable natEnv (Obj.imp (neg (BProvN falseS)) B) :=
      Thm.intro (env := bounded natEnv) hNegBox h2'
    have hcl2 : BProvable clEnv (Obj.imp (neg (BProv falseS)) B) :=
      imp_trans (env := bounded clEnv) hNegBoxC1 (bdefeq_nat_to_cl hB)
        hneg_equiv (bprovable_nat_to_cl hnat2)
    have hPL : PL_cl (.imp (.neg (.box .bot)) (.neg (.box (.box .bot)))) := fun _ _ => hcl2
    rw [PL_cl_iff_GL] at hPL
    exact absurd ((Modal.GL_iff_dec (by decide)).1 hPL) (by decide)

private theorem not_isClassicalExt_nat : ¬ IsClassicalExt (extNat trueS) := by
  intro hcl
  have hlem := hcl CheckerStack.lemBot lemBotTy_nat checkerStackFace_lemBot_separated.1
  exact checkerStackFace_lemBot_separated.2.1
    (Thm.mp (env := bounded natEnv) hlem bprovable_nat_trueS)

private theorem isClassicalExt_cl (P : VExpr) (hP : BDefEq natEnv [] P P (.sort .zero)) :
    IsClassicalExt (extCl P) := fun _ hQ hcl =>
  Thm.mp (env := bounded clEnv)
    (imp_k1 (env := bounded clEnv) (bdefeq_nat_to_cl hQ) (bdefeq_nat_to_cl hP)) hcl

/-- **Non-constancy of `incompleteRecoverySystem`:** `natEnv` (`extNat trueS`) and the
canonical constructive lift of `natEnv + □⊥` (`bRec (bObs (bExtNat (BProvN falseS)))`) both
commute and recover strictly distinct theories (separated on the `ProvC` query `([], BProvN falseS)`). -/
theorem incompleteRecoverySystem_nonConstant :
    incompleteRecoverySystem.NonConstant ∧
    let x₁ := bExtNat trueS isRecoveryPayload_trueS
    let x₂ := bRec (bObs (bExtNat (BProvN falseS) (isRecoveryPayload_provC (bchkT natT) falseS)))
    incompleteRecoverySystem.Commutes (bObs x₁) ∧
    incompleteRecoverySystem.Commutes (bObs x₂) ∧
    bRec (bObs x₁) ≠ bRec (bObs x₂) := by
  let x₁ := bExtNat trueS isRecoveryPayload_trueS
  let y₀ := bExtNat (BProvN falseS) (isRecoveryPayload_provC (bchkT natT) falseS)
  let x₂ := bRec (bObs y₀)
  have hrec₁ : bRec (bObs x₁) = x₁ := by
    apply Subtype.ext
    simp [bRec, bLift, bObs, bExtNat, x₁]
  have hcomm₁ : incompleteRecoverySystem.Commutes (bObs x₁) := by
    change (@decide (IsClassicalExt x₁.val) (Classical.propDecidable _) = true ↔
      IsClassicalExt (bRec (bObs x₁)).val)
    rw [hrec₁]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  have hrec₂ : bRec (bObs x₂) = x₂ := bRec_eq_of_fst_eq (bObs_bRec_fst (bObs y₀))
  have hcomm₂ : incompleteRecoverySystem.Commutes (bObs x₂) := by
    change (@decide (IsClassicalExt x₂.val) (Classical.propDecidable _) = true ↔
      IsClassicalExt (bRec (bObs x₂)).val)
    rw [hrec₂]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  have hne : bRec (bObs x₁) ≠ bRec (bObs x₂) := by
    rw [hrec₁, hrec₂]
    intro heq
    let qBox : {q : checkerStackFace.Q // IsProvCQuery q} :=
      ⟨([], BProvN falseS), Or.inr ⟨bchkT natT, falseS, rfl⟩⟩
    have hx₂_q : x₂.val qBox.1 := by
      have hfst : x₂.val qBox.1 = y₀.val qBox.1 :=
        congrFun (bObs_bRec_fst (bObs y₀)) qBox
      have hy₀_q : y₀.val qBox.1 :=
        Thm.introH (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) falseS) id
      exact hfst.symm ▸ hy₀_q
    have hx₁_q : x₁.val qBox.1 := heq.symm ▸ hx₂_q
    exact bconsistent (bprovN_sound_ext (Thm.mp (env := bounded natEnv) hx₁_q bprovable_nat_trueS))
  exact ⟨⟨x₁, x₂, hcomm₁, hcomm₂, hne⟩, hcomm₁, hcomm₂, hne⟩

/-- **Regime I (Face-Audible Holonomy in `incompleteRecoverySystem`):**
`clEnv` (`bExtCl trueS`) fails `Commutes` (witnessed by `lemBot`) and its constructive pullback
`natEnv` (`bExtNat trueS`) is NOT `FullFaceEquiv` to `clEnv` across `checkerStackRecoveryFace`. -/
theorem incomplete_holonomy_control :
    let xCl := bExtCl trueS isRecoveryPayload_trueS
    let xNat := bExtNat trueS isRecoveryPayload_trueS
    bRec (bObs xCl) = xNat ∧
    ¬ incompleteRecoverySystem.Commutes (bObs xCl) ∧
    ¬ FullFaceEquiv (checkerStackRecoveryFaceSystem (bRec (bObs xCl)))
        (checkerStackRecoveryFaceSystem xCl) := by
  intro xCl xNat
  have hfst : (bObs xCl).val.1 = (bObs xNat).val.1 := by
    funext q
    exact propext (extCl_iff_extNat_on_provC isRecoveryPayload_trueS q.property)
  have hrec : bRec (bObs xCl) = xNat := by
    rw [bRec_eq_of_fst_eq hfst]
    apply Subtype.ext
    simp [bRec, bLift, bObs, bExtNat, xNat]
  have hnc : ¬ incompleteRecoverySystem.Commutes (bObs xCl) := by
    intro hc
    have htrue : (bObs xCl).val.2 = true :=
      decide_eq_true (isClassicalExt_cl trueS trueSTy)
    have hnat_cl := hc.mp htrue
    rw [hrec] at hnat_cl
    exact not_isClassicalExt_nat hnat_cl
  exact ⟨hrec, hnc, fun hfe => hnc ((incompleteRecoverySystem.commutes_iff_faceEquiv _).mpr hfe)⟩

/-- **Regime II (Face-Silent Fiber Multiplicity — Native `Incomplete` Twin of `fair_selection`):**
`natEnv` (`bExtNat trueS`) and `natEnv + lemBot` (`bExtNat lemBot`) are strictly distinct
constructive theories (`natEnv + lemBot` proves `lemBot` while `natEnv` does not), yet share
the exact same `checkerStackRecoveryFace` (`FullFaceEquiv` with commuting datum, since both
share the same `ProvC` panel by `bsigma_conservative_provC` and both fail `IsClassicalExt`),
and Friedman/CheckerStack recovery returns `natEnv` for both. -/
theorem incomplete_fiber_multiplicity_control :
    let x₁ := bExtNat trueS isRecoveryPayload_trueS
    let x₂ := bExtNat CheckerStack.lemBot isRecoveryPayload_lemBot
    x₁ ≠ x₂ ∧
    FullFaceEquiv (checkerStackRecoveryFaceSystem x₁) (checkerStackRecoveryFaceSystem x₂) ∧
    incompleteRecoverySystem.Commutes (bObs x₁) ∧
    incompleteRecoverySystem.Commutes (bObs x₂) ∧
    bRec (bObs x₁) = x₁ ∧
    bRec (bObs x₂) = x₁ ∧
    x₂.val ([], CheckerStack.lemBot) ∧
    ¬ x₁.val ([], CheckerStack.lemBot) := by
  intro x₁ x₂
  have hlem₂ : x₂.val ([], CheckerStack.lemBot) :=
    Thm.introH (env := bounded natEnv) lemBotTy_nat id
  have hnotlem₁ : ¬ x₁.val ([], CheckerStack.lemBot) := fun h =>
    checkerStackFace_lemBot_separated.2.1 (Thm.mp (env := bounded natEnv) h bprovable_nat_trueS)
  have hne : x₁ ≠ x₂ := fun heq => hnotlem₁ (heq ▸ hlem₂)
  have hfst : (bObs x₁).val.1 = (bObs x₂).val.1 := by
    funext q
    have h1 := extCl_iff_extNat_on_provC isRecoveryPayload_trueS q.property
    have h2 := extCl_iff_extNat_on_provC isRecoveryPayload_lemBot q.property
    have hcl : extCl trueS q.1 ↔ extCl CheckerStack.lemBot q.1 := by
      obtain ⟨T', R', hqeq⟩ := boolStack_eq_provC_of_isProvCQuery q.property
      simp only [extCl, hqeq]
      have hQ_ty : BDefEq clEnv [] (ProvC T' R') (ProvC T' R') (.sort .zero) :=
        ProvTy (env := bounded clEnv) T' R'
      constructor
      · intro h
        have hq' := Thm.mp (env := bounded clEnv) h (bprovable_nat_to_cl bprovable_nat_trueS)
        exact Thm.mp (env := bounded clEnv) (imp_k1 (env := bounded clEnv) hQ_ty (bdefeq_nat_to_cl lemBotTy_nat)) hq'
      · intro h
        have hq' := Thm.mp (env := bounded clEnv) h checkerStackFace_lemBot_separated.1
        exact Thm.mp (env := bounded clEnv) (imp_k1 (env := bounded clEnv) hQ_ty (bdefeq_nat_to_cl trueSTy)) hq'
    exact propext (h1.symm.trans (hcl.trans h2))
  have hobs_eq : bObs x₁ = bObs x₂ := by
    apply Subtype.ext
    apply Prod.ext hfst
    change @decide (IsClassicalExt (extNat trueS)) (Classical.propDecidable _) =
      @decide (IsClassicalExt (extNat CheckerStack.lemBot)) (Classical.propDecidable _)
    simp [not_isClassicalExt_nat, not_extNat_lemBot_classical]
  have hfe : FullFaceEquiv (checkerStackRecoveryFaceSystem x₁) (checkerStackRecoveryFaceSystem x₂) :=
    (checkerStackRecoveryFaceEquiv_iff_bObs_eq x₁ x₂).mpr hobs_eq
  have hrec₁ : bRec (bObs x₁) = x₁ := by
    apply Subtype.ext
    simp [bRec, bLift, bObs, bExtNat, x₁]
  have hrec₂ : bRec (bObs x₂) = x₁ := by rw [← hobs_eq]; exact hrec₁
  have hcomm₁ : incompleteRecoverySystem.Commutes (bObs x₁) := by
    change (@decide (IsClassicalExt x₁.val) (Classical.propDecidable _) = true ↔
      IsClassicalExt (bRec (bObs x₁)).val)
    rw [hrec₁]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  have hcomm₂ : incompleteRecoverySystem.Commutes (bObs x₂) := by rw [← hobs_eq]; exact hcomm₁
  exact ⟨hne, hfe, hcomm₁, hcomm₂, hrec₁, hrec₂, hlem₂, hnotlem₁⟩

/-! #### Uniqueness of `bRec` as Fiberwise Least Theory & `Commutes` vs. `transfer` Obstruction -/

/-- Every valid recovery payload is a well-typed proposition in `natEnv`. -/
theorem IsRecoveryPayload.hasType {P : VExpr} (hP : IsRecoveryPayload P) :
    BDefEq natEnv [] P P (.sort .zero) := by
  rcases hP with rfl | rfl | rfl | ⟨T, R, rfl⟩
  · exact trueSTy
  · exact lemBotTy_nat
  · exact falseTy (env := bounded natEnv)
  · exact ProvTy (env := bounded natEnv) T R

private theorem closedN_of_liftN_closedN : ∀ (e : VExpr) (k : Nat),
    (e.liftN 1 k).ClosedN (k + 1) → e.ClosedN k
  | .bvar i, k, h => by
    simp only [VExpr.liftN, VExpr.ClosedN, liftVar] at h ⊢
    split at h <;> omega
  | .sort .., _, _ | .const .., _, _ => trivial
  | .app f a, k, h =>
    ⟨closedN_of_liftN_closedN f k h.1, closedN_of_liftN_closedN a k h.2⟩
  | .lam t b, k, h =>
    ⟨closedN_of_liftN_closedN t k h.1, closedN_of_liftN_closedN b (k + 1) h.2⟩
  | .forallE t b, k, h =>
    ⟨closedN_of_liftN_closedN t k h.1, closedN_of_liftN_closedN b (k + 1) h.2⟩
  | .proj _ _ e, k, h => closedN_of_liftN_closedN e k h

private theorem bprovable_imp_trans {P₁ P₂ Q : VExpr}
    (hP₁ : BDefEq natEnv [] P₁ P₁ (.sort .zero))
    (h1 : BProvable natEnv (Obj.imp P₁ P₂))
    (h2 : BProvable natEnv (Obj.imp P₂ Q)) :
    BProvable natEnv (Obj.imp P₁ Q) := by
  obtain ⟨_, he2⟩ := h2
  have hQ_closed : Q.ClosedN 0 :=
    closedN_of_liftN_closedN Q 0 (Typing.HasType.closedN (env := bounded natEnv) he2).2.2
  refine Thm.intro (env := bounded natEnv) hP₁ ?_
  rw [VExpr.lift, hQ_closed.liftN_eq (Nat.zero_le _)]
  have hx : Thm (bounded natEnv) [P₁] P₁ := by
    have h0 := Thm.hyp (env := bounded natEnv) (Γ := [P₁]) .zero
    have hP1c := (Typing.HasType.closedN (env := bounded natEnv) hP₁).1
    rw [VExpr.lift, hP1c.liftN_eq (Nat.zero_le _)] at h0
    exact h0
  exact (Thm.weak0 (env := bounded natEnv) ⟨_, he2⟩).mp ((Thm.weak0 (env := bounded natEnv) h1).mp hx)

private theorem bprovable_imp_weaken_trueS {P Q : VExpr}
    (hP : BDefEq natEnv [] P P (.sort .zero))
    (h : BProvable natEnv (Obj.imp trueS Q)) :
    BProvable natEnv (Obj.imp P Q) := by
  have h1 : BProvable natEnv (Obj.imp P trueS) :=
    Thm.mp (env := bounded natEnv) (imp_k1 (env := bounded natEnv) trueSTy hP) bprovable_nat_trueS
  exact bprovable_imp_trans hP h1 h

private theorem bprovable_nat_provC_one_imp_falseS :
    BProvable natEnv (Obj.imp (ProvC (PR.num 1) falseS) falseS) := by
  refine Thm.intro (env := bounded natEnv)
    (ProvTy (env := bounded natEnv) (PR.num 1) falseS) ?_
  have hfl : falseS.lift = falseS := rfl
  rw [hfl]
  have hp : Thm (bounded natEnv) [ProvC (PR.num 1) falseS] (ProvC (PR.num 1) falseS) := by
    have h0 := Thm.hyp (env := bounded natEnv) (Γ := [ProvC (PR.num 1) falseS]) .zero
    have hc := (Typing.HasType.closedN (env := bounded natEnv)
      (ProvTy (env := bounded natEnv) (PR.num 1) falseS)).1
    rw [VExpr.lift, hc.liftN_eq (Nat.zero_le _)] at h0
    exact h0
  have hP_ty : (bounded natEnv).HasType [nat, ProvC (PR.num 1) falseS]
      (prf (PR.num 1) (numT (encExpr falseS)) (.bvar 0) =ₒ zero) (.sort .zero) := by
    unfold prf; otype
  have hfl_ty : (bounded natEnv).HasType [ProvC (PR.num 1) falseS] falseS (.sort .zero) :=
    closedTy (falseTy (env := bounded natEnv))
  refine Thm.exEHT (env := bounded natEnv) hP_ty hfl_ty hp fun _ hk => ?_
  have hev : prf (PR.num 1) (numT (encExpr falseS)) (.bvar 0) = S zero := by
    unfold prf
    exact ev_num _ 1
  have h10 : Thm (bounded natEnv)
      [(prf (PR.num 1) (numT (encExpr falseS)) (.bvar 0) =ₒ zero).lift, nat,
        ProvC (PR.num 1) falseS]
      (EqN (S zero) zero) := by
    have hlift : (prf (PR.num 1) (numT (encExpr falseS)) (.bvar 0) =ₒ zero).lift =
        EqN (S zero) zero := by
      rw [hev]; rfl
    rw [← hlift]
    exact hk
  exact (succ_ne_zero (env := bounded natEnv) Obj.zeroTy).mp h10

private theorem provC_panel_lemBot_eq_trueS :
    (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => extNat CheckerStack.lemBot q.1) =
    (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => extNat trueS q.1) := by
  have hfe := incomplete_fiber_multiplicity_control.2.1
  have hobs := (checkerStackRecoveryFaceEquiv_iff_bObs_eq _ _).mp hfe
  exact (congrArg (fun d => d.val.1) hobs).symm

/-- `bRec d` always returns a constructive extension `extNat P` for a valid payload `P`. -/
theorem bRec_returns_extNat (d : BDatum) :
    ∃ P : VExpr, IsRecoveryPayload P ∧ (bRec d).val = extNat P := by
  have hB : ∃ T : BTheory, d.val.1 = fun q => T.val q.1 :=
    let ⟨T, h1, _⟩ := d.property; ⟨T, h1⟩
  unfold bRec bLift
  by_cases h : d.val.1 = (fun q : {q : checkerStackFace.Q // IsProvCQuery q} => extNat trueS q.1)
  · simp only [h, ↓reduceIte]
    exact ⟨trueS, isRecoveryPayload_trueS, rfl⟩
  · simp only [h, ↓reduceIte]
    exact ⟨Classical.choose (bDatum_exists_nat_of_fst d.val.1 hB),
      (Classical.choose_spec (bDatum_exists_nat_of_fst d.val.1 hB)).1, rfl⟩

/-- **Fiberwise Least-Theory Characterization of `bRec`:**
On *every* datum `d : BDatum` (both on the base `natEnv` fiber and on every non-base fiber),
`bRec d` preserves the `ProvC` panel AND is the least theory in its `ProvC`-panel fiber:
every `T : BTheory` sharing the `ProvC` panel `d.val.1` contains `(bRec d).val` on all queries
(including unboxed queries). -/
theorem bRec_least_in_fiber (d : BDatum) :
    (bObs (bRec d)).val.1 = d.val.1 ∧
    ∀ T : BTheory, (bObs T).val.1 = d.val.1 →
      ∀ q : checkerStackFace.Q, (bRec d).val q → T.val q := by
  refine ⟨bObs_bRec_fst d, fun T hT q hq => ?_⟩
  rcases T with ⟨Tval, P, hP, rfl | rfl⟩
  · -- `T = extNat P`
    by_cases hbase : d.val.1 = (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat trueS qb.1)
    · have hrec_eq : bRec d = bExtNat trueS isRecoveryPayload_trueS := by
        unfold bRec bLift; simp [hbase]
      rw [hrec_eq] at hq
      exact bprovable_imp_weaken_trueS hP.hasType hq
    · obtain ⟨P₀, hP₀, hrec_val⟩ := bRec_returns_extNat d
      have hpanel₀ : (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P₀ qb.1) =
          d.val.1 := by
        have hf := bObs_bRec_fst d
        simpa only [bObs, hrec_val] using hf
      have hpanel_eq :
          (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P₀ qb.1) =
          (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P qb.1) :=
        hpanel₀.trans hT.symm
      rw [hrec_val] at hq
      rcases hP₀ with rfl | rfl | rfl | ⟨T₀, R₀, rfl⟩
      · exact False.elim (hbase hpanel₀.symm)
      · exact False.elim (hbase (provC_panel_lemBot_eq_trueS.symm.trans hpanel₀).symm)
      · -- `P₀ = falseS`
        rcases hP with rfl | rfl | rfl | ⟨T₁, R₁, rfl⟩
        · exact False.elim (hbase hT.symm)
        · exact False.elim (hbase (provC_panel_lemBot_eq_trueS.symm.trans hT).symm)
        · exact hq
        · let qBot : {q : checkerStackFace.Q // IsProvCQuery q} :=
            ⟨([], ProvC (PR.num 1) falseS), Or.inr ⟨PR.num 1, falseS, rfl⟩⟩
          have hbot0 : extNat falseS qBot.1 :=
            imp_efq (env := bounded natEnv) (ProvTy (env := bounded natEnv) (PR.num 1) falseS)
          have hbot1 : extNat (ProvC T₁ R₁) qBot.1 := (congrFun hpanel_eq qBot).mp hbot0
          have himp_f : BProvable natEnv (Obj.imp (ProvC T₁ R₁) falseS) :=
            bprovable_imp_trans (ProvTy (env := bounded natEnv) T₁ R₁) hbot1
              bprovable_nat_provC_one_imp_falseS
          exact bprovable_imp_trans (ProvTy (env := bounded natEnv) T₁ R₁) himp_f hq
      · -- `P₀ = ProvC T₀ R₀`
        rcases hP with rfl | rfl | rfl | ⟨T₁, R₁, rfl⟩
        · exact False.elim (hbase hT.symm)
        · exact False.elim (hbase (provC_panel_lemBot_eq_trueS.symm.trans hT).symm)
        · have himp : BProvable natEnv (Obj.imp falseS (ProvC T₀ R₀)) :=
            imp_efq (env := bounded natEnv) (ProvTy (env := bounded natEnv) T₀ R₀)
          exact bprovable_imp_trans (falseTy (env := bounded natEnv)) himp hq
        · let q0 : {q : checkerStackFace.Q // IsProvCQuery q} :=
            ⟨([], ProvC T₀ R₀), Or.inr ⟨T₀, R₀, rfl⟩⟩
          have hid : extNat (ProvC T₀ R₀) q0.1 :=
            Thm.introH (env := bounded natEnv) (ProvTy (env := bounded natEnv) T₀ R₀) id
          have himp : BProvable natEnv (Obj.imp (ProvC T₁ R₁) (ProvC T₀ R₀)) :=
            (congrFun hpanel_eq q0).mp hid
          exact bprovable_imp_trans (ProvTy (env := bounded natEnv) T₁ R₁) himp hq
  · -- `T = extCl P`: reduce to `extNat P` via `extCl_iff_extNat_on_provC` + `natEnv ≤ clEnv`
    have hpanel_nat : (bObs (bExtNat P hP)).val.1 = d.val.1 := by
      have h1 : (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P qb.1) =
          (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extCl P qb.1) := by
        funext qb
        exact propext (extCl_iff_extNat_on_provC hP qb.property).symm
      exact h1.trans hT
    have hnat_q : extNat P q := by
      -- apply the constructive case proved above
      by_cases hbase : d.val.1 = (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat trueS qb.1)
      · have hrec_eq : bRec d = bExtNat trueS isRecoveryPayload_trueS := by
          unfold bRec bLift; simp [hbase]
        rw [hrec_eq] at hq
        exact bprovable_imp_weaken_trueS hP.hasType hq
      · obtain ⟨P₀, hP₀, hrec_val⟩ := bRec_returns_extNat d
        have hpanel₀ : (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P₀ qb.1) =
            d.val.1 := by
          have hf := bObs_bRec_fst d
          simpa only [bObs, hrec_val] using hf
        have hpanel_eq :
            (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P₀ qb.1) =
            (fun qb : {q : checkerStackFace.Q // IsProvCQuery q} => extNat P qb.1) :=
          hpanel₀.trans hpanel_nat.symm
        rw [hrec_val] at hq
        rcases hP₀ with rfl | rfl | rfl | ⟨T₀, R₀, rfl⟩
        · exact False.elim (hbase hpanel₀.symm)
        · exact False.elim (hbase (provC_panel_lemBot_eq_trueS.symm.trans hpanel₀).symm)
        · rcases hP with rfl | rfl | rfl | ⟨T₁, R₁, rfl⟩
          · exact False.elim (hbase hpanel_nat.symm)
          · exact False.elim (hbase (provC_panel_lemBot_eq_trueS.symm.trans hpanel_nat).symm)
          · exact hq
          · let qBot : {q : checkerStackFace.Q // IsProvCQuery q} :=
              ⟨([], ProvC (PR.num 1) falseS), Or.inr ⟨PR.num 1, falseS, rfl⟩⟩
            have hbot0 : extNat falseS qBot.1 :=
              imp_efq (env := bounded natEnv) (ProvTy (env := bounded natEnv) (PR.num 1) falseS)
            have hbot1 : extNat (ProvC T₁ R₁) qBot.1 := (congrFun hpanel_eq qBot).mp hbot0
            have himp_f : BProvable natEnv (Obj.imp (ProvC T₁ R₁) falseS) :=
              bprovable_imp_trans (ProvTy (env := bounded natEnv) T₁ R₁) hbot1
                bprovable_nat_provC_one_imp_falseS
            exact bprovable_imp_trans (ProvTy (env := bounded natEnv) T₁ R₁) himp_f hq
        · rcases hP with rfl | rfl | rfl | ⟨T₁, R₁, rfl⟩
          · exact False.elim (hbase hpanel_nat.symm)
          · exact False.elim (hbase (provC_panel_lemBot_eq_trueS.symm.trans hpanel_nat).symm)
          · have himp : BProvable natEnv (Obj.imp falseS (ProvC T₀ R₀)) :=
              imp_efq (env := bounded natEnv) (ProvTy (env := bounded natEnv) T₀ R₀)
            exact bprovable_imp_trans (falseTy (env := bounded natEnv)) himp hq
          · let q0 : {q : checkerStackFace.Q // IsProvCQuery q} :=
              ⟨([], ProvC T₀ R₀), Or.inr ⟨T₀, R₀, rfl⟩⟩
            have hid : extNat (ProvC T₀ R₀) q0.1 :=
              Thm.introH (env := bounded natEnv) (ProvTy (env := bounded natEnv) T₀ R₀) id
            have himp : BProvable natEnv (Obj.imp (ProvC T₁ R₁) (ProvC T₀ R₀)) :=
              (congrFun hpanel_eq q0).mp hid
            exact bprovable_imp_trans (ProvTy (env := bounded natEnv) T₁ R₁) himp hq
    exact bprovable_nat_to_cl hnat_q

/-- **Uniqueness of `bRec`:** any recovery map `rec : BDatum → BTheory` that preserves the `ProvC`
panel and selects a least theory in its `ProvC`-panel fiber coincides identically with `bRec`
(eliminating any dependence on `Classical.choose` in `bLift`). -/
theorem bRec_unique_of_least_in_fiber (rec : BDatum → BTheory)
    (hpanel : ∀ d : BDatum, (bObs (rec d)).val.1 = d.val.1)
    (hleast : ∀ (d : BDatum) (T : BTheory), (bObs T).val.1 = d.val.1 →
      ∀ q : checkerStackFace.Q, (rec d).val q → T.val q) :
    ∀ d : BDatum, rec d = bRec d := by
  intro d
  apply Subtype.ext
  funext q
  exact propext
    ⟨hleast d (bRec d) (bObs_bRec_fst d) q,
     (bRec_least_in_fiber d).2 (rec d) (hpanel d) q⟩

/-- **Exact Two-Way Obstruction Between Native `Commutes` and Checker `transfer`:**
Global face-reproduction (`incompleteRecoverySystem.Commutes (bObs T)`, governed by the `.inr ()`
classical-validity panel `IsClassicalExt`) cannot be identified with local mixed-stack transfer
(`BProvable natEnv (CheckerStack.transfer P)`) in either direction:
1. At `P = trueS`, `BProvable natEnv (transfer trueS)` holds, yet `bExtCl trueS` fails `Commutes`
   (witnessed by unboxed `lemBot`).
2. At `P = lemBot`, `bExtNat lemBot` satisfies `Commutes` (neither `natEnv` nor `natEnv + lemBot`
   satisfies `IsClassicalExt`), yet `transfer lemBot` fails in both `natEnv` and `clEnv`. -/
theorem incomplete_commutes_vs_transfer_obstruction :
    BProvable natEnv (CheckerStack.transfer trueS) ∧
    ¬ incompleteRecoverySystem.Commutes (bObs (bExtCl trueS isRecoveryPayload_trueS)) ∧
    incompleteRecoverySystem.Commutes (bObs (bExtNat CheckerStack.lemBot isRecoveryPayload_lemBot)) ∧
    ¬ BProvable natEnv (CheckerStack.transfer CheckerStack.lemBot) ∧
    ¬ BProvable clEnv (CheckerStack.transfer CheckerStack.lemBot) := by
  have htr_true : BProvable natEnv (CheckerStack.transfer trueS) := by
    obtain ⟨k, hk⟩ := bchkNum_complete natEnv_tables bprovable_nat_trueS
    have hboxN : BProvable natEnv (BProvN trueS) :=
      provC_of_witness (env := bounded natEnv) (bchkT_computes natT) hk
    exact Thm.mp (env := bounded natEnv)
      (imp_k1 (env := bounded natEnv)
        (ProvTy (env := bounded natEnv) (bchkT natT) trueS)
        (ProvTy (env := bounded natEnv) (bchkT clT) trueS)) hboxN
  have hnot_cl_tr : ¬ BProvable clEnv (CheckerStack.transfer CheckerStack.lemBot) :=
    CheckerStack.transfer_sharp.1
  have hnot_nat_tr : ¬ BProvable natEnv (CheckerStack.transfer CheckerStack.lemBot) :=
    fun h => hnot_cl_tr (bprovable_nat_to_cl h)
  exact ⟨htr_true, incomplete_holonomy_control.2.1,
    incomplete_fiber_multiplicity_control.2.2.2.1, hnot_nat_tr, hnot_cl_tr⟩

end IncompleteFace
end Synora
