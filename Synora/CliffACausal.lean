module

public import Synora.CliffADefs
public import Synora.Face
public import Synora.Feedback

/-!
# Cliff A Causal Wall: Non-Commutativity Without Group Holonomy (`Synora.CliffACausal`)

Resolves the causal-graph half of Pillar III, Part 2 (Cliff A, `[R, R] ≠ 1`):
even when untwisted `Γ = 1` multi-clock and bimodal causal systems genuinely
break commutativity across `Synora.Face`, they hit an earlier structural barrier—
the **Aperiodicity / Krohn–Rhodes Group-Divisor Wall**—and can never generate
any nontrivial finite group holonomy (`C₂`, `Q₈`, `SL(2,3)`, `TwistGamma384`):

1. **Universal Krohn–Rhodes Group-Divisor Obstruction
   (`subsingleton_of_group_divisor_of_aperiodic`):**
   For *every* `FaceSystem U`, if `transitionSubmonoid U` is aperiodic
   (`∀ f ∈ M, ∃ k, f ^ (k + 1) = f ^ k`), then every group `H` dividing
   `transitionSubmonoid U` (`DividesByGroup (transitionSubmonoid U) H`) is trivial
   (`Subsingleton H`).
2. **Multi-Clock `MGSys` (and `MSys`):**
   - Exact tick-for-tick simulation of `Parallaxis.MGSys.boxesAt` / `MGSys.val`
     (`mgsysFaceSystem_clock_run`, `mgsysFaceSystem_clock_transcript`) and exact
     embedding of conjunctive `MSys` (`msysToMGSys_val_eq`).
   - Concrete 1-vertex, 2-clock `noncommMGSys` separates mask order `[0, 1]` from
     `[1, 0]` at tick 2 on `mgsysFace` (`true ≠ false`) and has non-commuting
     clock transitions (`noncommMGSys_face_noncomm`).
   - Yet for *every* finite `V, C` and *every* `G : MGSys V C`, every transition
     is coordinatewise antitone and stabilizes by `H = 2 * |V| * |C|`
     (`mgsys_transition_pow_stab`, `mgsys_isAperiodic`), admitting zero nontrivial
     group divisors (`mgsys_no_nontrivial_group_divisor`).
3. **2D Heyting–GL Frames (`HFrame`, bimodal `(□_i, □_c)`):**
   - Concrete 4-world `noncommHFrame4` separates `[□_c, □_i]` from `[□_i, □_c]`
     at tick 2 on `heytingModFace` for both `A₀ = {2, 3}` (upward-closed) and
     `A₀ = ∅` (`{0, 1, 2} ≠ {0, 1, 2, 3}`, `noncommHFrame4_face_noncomm`).
   - Yet for *every* finite `HFrame W`, every nonempty product of `□_i, □_c`
     maps every subset to `Set.univ` in at most `|W|` iterations
     (`heyting_nonempty_pow_eq_univ`), so `transitionSubmonoid (heytingModSystem F A₀)`
     is universally aperiodic (`heyting_isAperiodic`) with zero nontrivial group
     divisors (`heyting_no_nontrivial_group_divisor`)—covering `noncommHFrame4`,
     ruler-locked `parallaxFrame5`, and `N`-flip `sawtoothFrame N`.
4. **Mutual Observation (`Holes.Mutual`):**
   - `mutualRoom_fullFaceEquiv` proves `mutualRoomSystem α false ≡_F mutualRoomSystem α true ≡_F selfRoomSystem α`
     on all protocols for every ordinal `α`, so room-exchange holonomy is
     identically trivial even while first failures reach every ordinal `< ω ^ ω`
     (exceeding every `k`-level one-way `Observer.exact_tower` ceiling `ω * k`).
-/

@[expose] public section

namespace Synora.CliffA

open Parallaxis Parallaxis.Heyting Synora.Feedback

/-! ### 1. General Krohn–Rhodes Group-Divisor Obstruction -/

/-- Positive semigroup power `spow s n = s ^ (n + 1)` without requiring an identity element. -/
private def spow {S : Type*} [Semigroup S] (s : S) : ℕ → S
  | 0 => s
  | n + 1 => s * spow s n

private lemma map_spow {S H : Type*} [Semigroup S] [Group H] (φ : S →ₙ* H) (s : S) :
    ∀ n : ℕ, φ (spow s n) = φ s ^ (n + 1)
  | 0 => by simp [spow]
  | n + 1 => by
    rw [spow, map_mul, map_spow φ s n, ← pow_succ']

/-- **Universal Krohn–Rhodes Group-Divisor Obstruction**:
if a submonoid `M ≤ Function.End α` is aperiodic, then *every* group `H` dividing `M`
(any homomorphic image of any subsemigroup `S ≤ M`) is trivial (`Subsingleton H`). -/
theorem subsingleton_of_group_divisor_of_aperiodic {α : Type*}
    {M : Submonoid (Function.End α)} (hap : IsAperiodic M)
    (H : Type*) [Group H] (hdiv : DividesByGroup M H) :
    Subsingleton H := by
  obtain ⟨S, φ, hsurj⟩ := hdiv
  have hone : ∀ h : H, h = 1 := by
    intro h
    obtain ⟨s, rfl⟩ := hsurj h
    obtain ⟨k, hk⟩ := hap s.1.1 s.1.2
    have hk2 : s.1.1 ^ (k + 2) = s.1.1 ^ (k + 1) := by
      calc s.1.1 ^ (k + 2) = s.1.1 * s.1.1 ^ (k + 1) := pow_succ' _ _
        _ = s.1.1 * s.1.1 ^ k := by rw [hk]
        _ = s.1.1 ^ (k + 1) := (pow_succ' _ _).symm
    have hspow : spow s (k + 1) = spow s k := by
      have hval : ∀ n : ℕ, ((spow s n : S) : M).1 = s.1.1 ^ (n + 1) := by
        intro n
        induction n with
        | zero => simp [spow]
        | succ n ih =>
          change s.1.1 * ((spow s n : S) : M).1 = s.1.1 ^ (n + 2)
          rw [ih, ← pow_succ']
      apply Subtype.ext
      apply Subtype.ext
      rw [hval (k + 1), hval k, hk2]
    have hpowH : φ s ^ (k + 2) = φ s ^ (k + 1) := by
      rw [← map_spow φ s (k + 1), ← map_spow φ s k, hspow]
    rw [pow_succ'] at hpowH
    exact mul_right_cancel (hpowH.trans (one_mul _).symm)
  exact ⟨fun a b => (hone a).trans (hone b).symm⟩

/-! ### 2. Multi-Clock `MGSys` (and `MSys`): Simulation, Non-Commutativity, and Aperiodicity Wall -/

/-- Exact tick-for-tick simulation of `MGSys.boxesAt` by `mgsysFaceSystem` under `clockMaskProto`. -/
theorem mgsysFaceSystem_clockMask_run {V C : Type} (G : MGSys V C) (W : C → Clock) (n : ℕ) :
    run (clockMaskProto (V := V) W) (mgsysFaceSystem G) n = (n, G.boxesAt W n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih]
    rfl

/-- Exact transcript readout of `MGSys.val` on `mgsysFaceSystem` under `clockMaskProto`. -/
theorem mgsysFaceSystem_clockMask_transcript {V C : Type} (G : MGSys V C) (W : C → Clock) (n : ℕ) :
    transcript (clockMaskProto (V := V) W) (mgsysFaceSystem G) n = (fun c => W c n, G.val W n) := by
  rw [transcript, mgsysFaceSystem_clockMask_run G W n]
  rfl

/-- Exact tick-for-tick simulation of `MGSys.boxesAt` by `mgsysFaceSystem` under `clock`. -/
theorem mgsysFaceSystem_clock_run {V C : Type} (G : MGSys V C) (W : C → Clock)
    (N i : ℕ) (hi : i ≤ N) :
    run (clock (F := mgsysFace V C) (fun n c => W c n) N) (mgsysFaceSystem G) i =
      (⟨i, by omega⟩, G.boxesAt W i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, ih (by omega)]
    simp only [clock, mgsysFaceSystem, MGSys.boxesAt, Nat.min_eq_right hi]
    rfl

/-- Exact transcript readout of `MGSys.val` on `mgsysFaceSystem`. -/
theorem mgsysFaceSystem_clock_transcript {V C : Type} (G : MGSys V C) (W : C → Clock) (N : ℕ) :
    transcript (clock (F := mgsysFace V C) (fun n c => W c n) N) (mgsysFaceSystem G) N =
      (fun c => W c N, G.val W N) := by
  rw [transcript, mgsysFaceSystem_clock_run G W N N (Nat.le_refl N)]
  rfl

/-- `msysToMGSys` reproduces `MSys.boxesAt` on every edge and `MSys.val` on every vertex. -/
theorem msysToMGSys_boxesAt_and_val {V E C : Type} [Fintype E] [DecidableEq V]
    (S : MSys V E C) (W : C → Clock) (n : ℕ) :
    (∀ e : E, (msysToMGSys S).boxesAt W n (S.tgt e) (S.clk e) (S.b e) = S.boxesAt W n e) ∧
    (∀ v : V, (msysToMGSys S).val W n v = S.val W n v) := by
  have hboxes : ∀ k e, (msysToMGSys S).boxesAt W k (S.tgt e) (S.clk e) (S.b e) = S.boxesAt W k e := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro e
      have hval : ∀ v, (msysToMGSys S).f v ((msysToMGSys S).boxesAt W k) = S.evalAt (S.boxesAt W k) v := by
        intro v
        change (S.ν v ^^ decide (∀ e' : E, S.src e' = v →
            (S.a e' ^^ (msysToMGSys S).boxesAt W k (S.tgt e') (S.clk e') (S.b e')) = true)) =
          (S.ν v ^^ decide (∀ e' : E, S.src e' = v → (S.a e' ^^ S.boxesAt W k e') = true))
        congr 1
        refine decide_eq_decide.mpr ?_
        constructor <;> intro h e' he'
        · rw [← ih e']; exact h e' he'
        · rw [ih e']; exact h e' he'
      simp only [MGSys.boxesAt, MSys.boxesAt, ih e, hval (S.tgt e)]
  refine ⟨hboxes n, fun v => ?_⟩
  change (S.ν v ^^ decide (∀ e : E, S.src e = v →
      (S.a e ^^ (msysToMGSys S).boxesAt W n (S.tgt e) (S.clk e) (S.b e)) = true)) =
    (S.ν v ^^ decide (∀ e : E, S.src e = v → (S.a e ^^ S.boxesAt W n e) = true))
  congr 1
  refine decide_eq_decide.mpr ?_
  constructor <;> intro h e he
  · rw [← hboxes n e]; exact h e he
  · rw [hboxes n e]; exact h e he

/-- Coordinatewise order-decreasing property of a box-table endomorphism. -/
private def BoxDecreasing {V C : Type} (f : Function.End (V → C → Bool → Bool)) : Prop :=
  ∀ (s : V → C → Bool → Bool) (w : V) (c : C) (b : Bool), f s w c b ≤ s w c b

private lemma mgsysStep_boxDecreasing {V C : Type} (G : MGSys V C) (mask : C → Bool) :
    BoxDecreasing (stepEnd (mgsysFaceSystem G) mask) := by
  intro s w c b
  change (s w c b && (!mask c || (G.f w s ^^ b))) ≤ s w c b
  cases s w c b <;> simp

private lemma mgsys_transition_boxDecreasing {V C : Type} (G : MGSys V C)
    {f : Function.End (V → C → Bool → Bool)} (hf : f ∈ transitionSubmonoid (mgsysFaceSystem G)) :
    BoxDecreasing f := by
  induction hf using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨mask, rfl⟩ := hg
    exact mgsysStep_boxDecreasing G mask
  | one =>
    intro s w c b
    exact le_rfl
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    intro s w c b
    exact le_trans (ih₁ (f₂ s) w c b) (ih₂ s w c b)

/-- Count of surviving (`true`) boxed literals in a finite `MGSys` state. -/
private def boxTrueCount {V C : Type} [Fintype V] [Fintype C]
    (s : V → C → Bool → Bool) : ℕ :=
  (Finset.univ.filter fun p : V × C × Bool => s p.1 p.2.1 p.2.2 = true).card

private lemma boxTrueCount_le_card {V C : Type} [Fintype V] [Fintype C]
    (s : V → C → Bool → Bool) :
    boxTrueCount s ≤ 2 * Fintype.card V * Fintype.card C := by
  unfold boxTrueCount
  calc (Finset.univ.filter fun p : V × C × Bool => s p.1 p.2.1 p.2.2 = true).card
      ≤ (Finset.univ : Finset (V × C × Bool)).card := Finset.card_filter_le _ _
    _ = Fintype.card V * (Fintype.card C * 2) := by simp [Fintype.card_prod]
    _ = 2 * Fintype.card V * Fintype.card C := by ring

private lemma boxTrueCount_lt_of_ne {V C : Type} [Fintype V] [Fintype C]
    {s₁ s₂ : V → C → Bool → Bool} (h : ∀ w c b, s₁ w c b ≤ s₂ w c b) (hne : s₁ ≠ s₂) :
    boxTrueCount s₁ < boxTrueCount s₂ := by
  have hex : ∃ p : V × C × Bool, s₁ p.1 p.2.1 p.2.2 = false ∧ s₂ p.1 p.2.1 p.2.2 = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext w c b
    have hle := h w c b
    cases h1 : s₁ w c b <;> cases h2 : s₂ w c b
    · rfl
    · exact absurd h2 (hall (w, c, b) h1)
    · rw [h1, h2] at hle; exact absurd (hle rfl) Bool.false_ne_true
    · rfl
  obtain ⟨p, hp1, hp2⟩ := hex
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · simp [hp2]
    · simp [hp1]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hle := h q.1 q.2.1 q.2.2
    rw [hq] at hle
    exact hle rfl

private lemma pow_stab_of_boxDecreasing {V C : Type} [Fintype V] [Fintype C]
    {f : Function.End (V → C → Bool → Bool)} (hf : BoxDecreasing f) :
    ∀ (m : ℕ) (s : V → C → Bool → Bool), boxTrueCount s ≤ m → (f ^ (m + 1)) s = (f ^ m) s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    by_contra hne
    have hne' : f s ≠ s := by
      intro heq
      apply hne
      rw [zero_add, pow_one, pow_zero]
      exact heq
    have hlt := boxTrueCount_lt_of_ne (hf s) hne'
    omega
  | succ m ih =>
    intro s hs
    by_cases hfix : f s = s
    · have hconst : ∀ n : ℕ, (f ^ n) s = s := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [pow_succ']
          change f ((f ^ n) s) = s
          rw [ihn, hfix]
      rw [hconst (m + 2), hconst (m + 1)]
    · have hlt : boxTrueCount (f s) < boxTrueCount s := boxTrueCount_lt_of_ne (hf s) hfix
      rw [pow_succ, pow_succ]
      change (f ^ (m + 1)) (f s) = (f ^ m) (f s)
      exact ih (f s) (by omega)

/-- **Uniform Aperiodicity Ceiling for Finite `MGSys`**:
for *every* finite `V, C`, *every* `G : MGSys V C`, and *every* element `f` of the
transition monoid of `mgsysFaceSystem G`, `f ^ (2 * |V| * |C| + 1) = f ^ (2 * |V| * |C|)`. -/
theorem mgsys_transition_pow_stab {V C : Type} [Fintype V] [Fintype C] (G : MGSys V C)
    {f : Function.End (V → C → Bool → Bool)} (hf : f ∈ transitionSubmonoid (mgsysFaceSystem G)) :
    f ^ (2 * Fintype.card V * Fintype.card C + 1) = f ^ (2 * Fintype.card V * Fintype.card C) := by
  funext s
  exact pow_stab_of_boxDecreasing (mgsys_transition_boxDecreasing G hf)
    (2 * Fintype.card V * Fintype.card C) s (boxTrueCount_le_card s)

/-- Every finite `MGSys` (and hence every finite `MSys` via `msysToMGSys`) has an
aperiodic transition monoid on `mgsysFace`. -/
theorem mgsys_isAperiodic {V C : Type} [Fintype V] [Fintype C] (G : MGSys V C) :
    IsAperiodic (transitionSubmonoid (mgsysFaceSystem G)) :=
  fun _ hf => ⟨2 * Fintype.card V * Fintype.card C, mgsys_transition_pow_stab G hf⟩

/-- **Zero-Group-Divisor Wall for Finite `MGSys`**:
no nontrivial group (`C₂`, `Q₈`, `SL(2,3)`, `TwistGamma384`, ...) can ever divide
the transition monoid of *any* finite `MGSys`. -/
theorem mgsys_no_nontrivial_group_divisor {V C : Type} [Fintype V] [Fintype C]
    (G : MGSys V C) (H : Type*) [Group H]
    (hdiv : DividesByGroup (transitionSubmonoid (mgsysFaceSystem G)) H) :
    Subsingleton H :=
  subsingleton_of_group_divisor_of_aperiodic (mgsys_isAperiodic G) H hdiv

/-- **Genuine Face-Level Non-Commutativity in `MGSys` (`noncommMGSys`)**:
on 1 vertex and 2 clocks, pulsing clock `0` then `1` vs. clock `1` then `0` yields
strictly different tick-2 face shadows (`true ≠ false`) and non-commuting elements in
`transitionSubmonoid (mgsysFaceSystem noncommMGSys)`, even though the full transition
monoid is strictly aperiodic with zero nontrivial group divisors. -/
theorem noncommMGSys_face_noncomm :
    (transcript (maskSeqProto (V := Unit) [pulseMask2 0, pulseMask2 1])
        (mgsysFaceSystem noncommMGSys) 2).2 () = true ∧
    (transcript (maskSeqProto (V := Unit) [pulseMask2 1, pulseMask2 0])
        (mgsysFaceSystem noncommMGSys) 2).2 () = false ∧
    transcript (maskSeqProto (V := Unit) [pulseMask2 0, pulseMask2 1])
        (mgsysFaceSystem noncommMGSys) 2 ≠
      transcript (maskSeqProto (V := Unit) [pulseMask2 1, pulseMask2 0])
        (mgsysFaceSystem noncommMGSys) 2 ∧
    stepEnd (mgsysFaceSystem noncommMGSys) (pulseMask2 1) *
        stepEnd (mgsysFaceSystem noncommMGSys) (pulseMask2 0) ≠
      stepEnd (mgsysFaceSystem noncommMGSys) (pulseMask2 0) *
        stepEnd (mgsysFaceSystem noncommMGSys) (pulseMask2 1) := by
  have h01 : (transcript (maskSeqProto (V := Unit) [pulseMask2 0, pulseMask2 1])
      (mgsysFaceSystem noncommMGSys) 2).2 () = true := by
    decide
  have h10 : (transcript (maskSeqProto (V := Unit) [pulseMask2 1, pulseMask2 0])
      (mgsysFaceSystem noncommMGSys) 2).2 () = false := by
    decide
  refine ⟨h01, h10, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun p => p.2 ()) heq
    rw [h01, h10] at hval
    cases hval
  · intro hcomm
    have hstate := congrFun hcomm (mgsysFaceSystem noncommMGSys).init
    have hbit := congrFun (congrFun (congrFun hstate ()) 1) false
    revert hbit
    decide

/-! ### 3. 2D Heyting–GL Frames (`HFrame`): Non-Commutativity and Nilpotence-to-`⊤` Wall -/

private lemma exists_world_of_rankI_le {W : Type} [Fintype W] (F : HFrame W) :
    ∀ (k : ℕ) (w : W), F.rankI w = k → ∀ r ≤ k, ∃ u : W, F.rankI u = r := by
  intro k
  induction k with
  | zero =>
    intro w hw r hr
    have hr0 : r = 0 := by omega
    exact ⟨w, hw.trans hr0.symm⟩
  | succ k ih =>
    intro w hw r hr
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · exact ⟨w, hw⟩
    · have hnot : ¬ HFm.Holds F w (HFm.iterBoxI (k + 1)) := by
        rw [F.holds_iterBoxI_iff, hw]
        omega
      have hex : ∃ v : W, F.acc w v ∧ ¬ HFm.Holds F v (HFm.iterBoxI k) := by
        by_contra hall
        push Not at hall
        exact hnot hall
      obtain ⟨v, hwv, hvnot⟩ := hex
      have hlt_v : F.rankI v < k + 1 := hw ▸ F.rankI_lt_of_acc hwv
      have hge_v : k ≤ F.rankI v := by
        by_contra hlt'
        push Not at hlt'
        exact hvnot ((F.holds_iterBoxI_iff v k).mpr hlt')
      have hv_eq : F.rankI v = k := by omega
      exact ih v hv_eq r (by omega)

/-- On every finite `HFrame W`, every world has GL rank strictly below `|W|`. -/
theorem rankI_lt_card {W : Type} [Fintype W] (F : HFrame W) (w : W) :
    F.rankI w < Fintype.card W := by
  have hsub : Finset.range (F.rankI w + 1) ⊆ Finset.univ.image F.rankI := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨u, hu⟩ := exists_world_of_rankI_le F (F.rankI w) w rfl r (by omega)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hcard : F.rankI w + 1 ≤ Fintype.card W :=
    calc F.rankI w + 1 = (Finset.range (F.rankI w + 1)).card := (Finset.card_range _).symm
      _ ≤ (Finset.univ.image F.rankI).card := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card W := rfl
  omega

/-- A monotone rank-shifting operator on subsets of a finite `HFrame W`. -/
private def IsRankShifting {W : Type} [Fintype W] (F : HFrame W)
    (f : Function.End (Set W)) : Prop :=
  (∀ A B : Set W, A ⊆ B → f A ⊆ f B) ∧
  (∀ (A : Set W) (w : W), (∀ u : W, F.rankI u < F.rankI w → u ∈ A) → w ∈ f A)

private lemma boxOp_isRankShifting {W : Type} [Fintype W] (F : HFrame W) (clk : Bool) :
    IsRankShifting F (boxOp F clk) := by
  refine ⟨fun A B hAB w hw u hu => hAB (hw u hu), fun A w hrank u hu => ?_⟩
  exact hrank u (F.rankI_lt_of_acc (F.accOf_imp_acc hu))

private lemma isRankShifting_comp {W : Type} [Fintype W] (F : HFrame W)
    {f g : Function.End (Set W)} (hf : IsRankShifting F f) (hg : IsRankShifting F g) :
    IsRankShifting F (f * g) := by
  refine ⟨fun A B hAB => hf.1 _ _ (hg.1 A B hAB), fun A w hrank => ?_⟩
  apply hf.2 (g A) w
  intro u hu
  apply hg.2 A u
  intro v hv
  exact hrank v (lt_trans hv hu)

private lemma isRankShifting_pow_mem {W : Type} [Fintype W] (F : HFrame W)
    {f : Function.End (Set W)} (hf : IsRankShifting F f) :
    ∀ (n : ℕ) (A : Set W) (w : W), F.rankI w < n → w ∈ (f ^ n) A := by
  intro n
  induction n with
  | zero =>
    intro _ _ h
    omega
  | succ n ih =>
    intro A w hw
    rw [pow_succ']
    change w ∈ f ((f ^ n) A)
    apply hf.2 ((f ^ n) A) w
    intro u hu
    exact ih A u (by omega)

private lemma isRankShifting_pow_card_eq_univ {W : Type} [Fintype W] (F : HFrame W)
    {f : Function.End (Set W)} (hf : IsRankShifting F f) {n : ℕ} (hn : Fintype.card W ≤ n)
    (A : Set W) :
    (f ^ n) A = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  exact isRankShifting_pow_mem F hf n A w (lt_of_lt_of_le (rankI_lt_card F w) hn)

/-- Every element of the bimodal operator monoid `⟨□_i, □_c⟩` on a finite `HFrame W`
is either the identity `1` or a monotone rank-shifting operator. -/
private lemma heyting_transition_eq_one_or_rankShifting {W : Type} [Fintype W]
    (F : HFrame W) (A₀ : Set W)
    {f : Function.End (Set W)} (hf : f ∈ transitionSubmonoid (heytingModSystem F A₀)) :
    f = 1 ∨ IsRankShifting F f := by
  induction hf using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨clk, rfl⟩ := hg
    exact Or.inr (boxOp_isRankShifting F clk)
  | one =>
    exact Or.inl rfl
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h1
    · exact ih₂
    · rcases ih₂ with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (isRankShifting_comp F h1 h2)

/-- **Universal Nilpotence to `⊤` for Finite 2D Heyting–GL Frames**:
every non-identity element `f` of `⟨□_i, □_c⟩` satisfies `f ^ |W| = const Set.univ`. -/
theorem heyting_nonempty_pow_eq_univ {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W)
    {f : Function.End (Set W)} (hf : f ∈ transitionSubmonoid (heytingModSystem F A₀))
    (hne : f ≠ 1) :
    f ^ Fintype.card W = fun _ => Set.univ := by
  rcases heyting_transition_eq_one_or_rankShifting F A₀ hf with rfl | hrs
  · exact absurd rfl hne
  · funext A
    exact isRankShifting_pow_card_eq_univ F hrs le_rfl A

/-- **Uniform Aperiodicity Ceiling for Finite 2D Heyting–GL Frames**:
for *every* finite `HFrame W` and *every* `f ∈ ⟨□_i, □_c⟩`, `f ^ (|W| + 1) = f ^ |W|`. -/
theorem heyting_transition_pow_stab {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W)
    {f : Function.End (Set W)} (hf : f ∈ transitionSubmonoid (heytingModSystem F A₀)) :
    f ^ (Fintype.card W + 1) = f ^ Fintype.card W := by
  rcases heyting_transition_eq_one_or_rankShifting F A₀ hf with rfl | hrs
  · simp
  · funext A
    rw [isRankShifting_pow_card_eq_univ F hrs (Nat.le_succ _) A,
      isRankShifting_pow_card_eq_univ F hrs le_rfl A]

/-- Every finite 2D Heyting–GL frame (including `noncommHFrame4`, ruler-locked
`parallaxFrame5`, and `N`-flip `sawtoothFrame N`) has an aperiodic bimodal operator monoid. -/
theorem heyting_isAperiodic {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W) :
    IsAperiodic (transitionSubmonoid (heytingModSystem F A₀)) :=
  fun _ hf => ⟨Fintype.card W, heyting_transition_pow_stab F A₀ hf⟩

/-- **Zero-Group-Divisor Wall for Finite 2D Heyting–GL Frames**:
no nontrivial group can ever divide `⟨□_i, □_c⟩` on *any* finite `HFrame W`. -/
theorem heyting_no_nontrivial_group_divisor {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W)
    (H : Type*) [Group H]
    (hdiv : DividesByGroup (transitionSubmonoid (heytingModSystem F A₀)) H) :
    Subsingleton H :=
  subsingleton_of_group_divisor_of_aperiodic (heyting_isAperiodic F A₀) H hdiv

private lemma noncommHFrame4_isMax_iff (w : Fin 4) :
    noncommHFrame4.IsMax w ↔ w ≠ 1 := by
  constructor
  · intro hmax h1
    subst h1
    have h12 : (2 : Fin 4) = 1 := hmax 2 (Or.inr ⟨rfl, rfl⟩)
    cases h12
  · intro hne u hu
    rcases hu with rfl | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl hne

private lemma noncommHFrame4_boxI_boxC (A : Set (Fin 4))
    (h0 : (0 : Fin 4) ∉ A) (_h1 : (1 : Fin 4) ∉ A) :
    boxOp noncommHFrame4 false (boxOp noncommHFrame4 true A) = {w : Fin 4 | w ≠ 3} := by
  ext w
  simp only [boxOp, HFrame.accOf, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
  fin_cases w
  · constructor
    · intro _; decide
    · intro _ u hu; rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · constructor
    · intro _; decide
    · intro _ u hu
      rcases hu with ⟨h, _⟩ | ⟨_, rfl⟩
      · cases h
      · intro v hv
        rcases hv.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · constructor
    · intro _; decide
    · intro _ u hu; rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · constructor
    · intro h
      have h1_mem : (1 : Fin 4) ∈ {w | ∀ u, noncommHFrame4.accC w u → u ∈ A} :=
        h 1 (Or.inl ⟨rfl, Or.inl rfl⟩)
      have h0_mem : (0 : Fin 4) ∈ A :=
        h1_mem 0 ⟨Or.inr ⟨rfl, rfl⟩, (noncommHFrame4_isMax_iff 0).mpr (by decide)⟩
      exact absurd h0_mem h0
    · intro h
      exact absurd rfl h

private lemma noncommHFrame4_boxC_boxI (A : Set (Fin 4)) :
    boxOp noncommHFrame4 true (boxOp noncommHFrame4 false A) = Set.univ := by
  ext w
  simp only [boxOp, HFrame.accOf, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro u hu v hv
  have hu_ne1 : u ≠ 1 := (noncommHFrame4_isMax_iff u).mp hu.2
  rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases hu.1 with ⟨_, h | h | h⟩ | ⟨_, h⟩ <;> cases h
  · exact absurd rfl hu_ne1

/-- `boxOp F clk` preserves upward-closed propositions (upsets) on every `HFrame`. -/
theorem boxOp_upward_closed {W : Type} (F : HFrame W) (clk : Bool) {A : Set W} :
    ∀ w w' : W, F.le w w' → w ∈ boxOp F clk A → w' ∈ boxOp F clk A :=
  fun _ _ hle hw u hu => hw u (F.le_accOf hle hu)

/-- `noncommUpset4 = {2, 3}` is upward-closed under `noncommHFrame4.le`. -/
theorem noncommUpset4_upward_closed :
    ∀ w w' : Fin 4, noncommHFrame4.le w w' → w ∈ noncommUpset4 → w' ∈ noncommUpset4 := by
  intro w w' hle hw
  rcases hle with rfl | ⟨rfl, rfl⟩
  · exact hw
  · exact Or.inl rfl

/-- **Genuine Face-Level Non-Commutativity in 2D Heyting–GL (`noncommHFrame4`)**:
on both the upward-closed set `A₀ = {2, 3}` and `A₀ = ∅`, applying `[□_c, □_i]` vs.
`[□_i, □_c]` gives strictly different tick-2 shadows (`{0, 1, 2} ≠ Set.univ`) and
non-commuting operators in `transitionSubmonoid`, while every nonempty operator is
nilpotent to `Set.univ` in `≤ 4` steps with zero nontrivial group divisors. -/
theorem noncommHFrame4_face_noncomm (A₀ : Set (Fin 4))
    (hA : A₀ = noncommUpset4 ∨ A₀ = ∅) :
    (transcript (modalSeqProto [true, false]) (heytingModSystem noncommHFrame4 A₀) 2).2 =
      {w : Fin 4 | w ≠ 3} ∧
    (transcript (modalSeqProto [false, true]) (heytingModSystem noncommHFrame4 A₀) 2).2 =
      Set.univ ∧
    transcript (modalSeqProto [true, false]) (heytingModSystem noncommHFrame4 A₀) 2 ≠
      transcript (modalSeqProto [false, true]) (heytingModSystem noncommHFrame4 A₀) 2 ∧
    stepEnd (heytingModSystem noncommHFrame4 A₀) false *
        stepEnd (heytingModSystem noncommHFrame4 A₀) true ≠
      stepEnd (heytingModSystem noncommHFrame4 A₀) true *
        stepEnd (heytingModSystem noncommHFrame4 A₀) false := by
  have h01 : (0 : Fin 4) ∉ A₀ ∧ (1 : Fin 4) ∉ A₀ := by
    rcases hA with rfl | rfl
    · constructor <;> intro h <;> rcases h with h | h <;> cases h
    · exact ⟨Set.notMem_empty 0, Set.notMem_empty 1⟩
  have htf : (transcript (modalSeqProto [true, false]) (heytingModSystem noncommHFrame4 A₀) 2).2 =
      {w : Fin 4 | w ≠ 3} := by
    change boxOp noncommHFrame4 false (boxOp noncommHFrame4 true A₀) = {w : Fin 4 | w ≠ 3}
    exact noncommHFrame4_boxI_boxC A₀ h01.1 h01.2
  have hft : (transcript (modalSeqProto [false, true]) (heytingModSystem noncommHFrame4 A₀) 2).2 =
      Set.univ := by
    change boxOp noncommHFrame4 true (boxOp noncommHFrame4 false A₀) = Set.univ
    exact noncommHFrame4_boxC_boxI A₀
  have hset_ne : ({w : Fin 4 | w ≠ 3} : Set (Fin 4)) ≠ Set.univ := by
    intro heq
    have h3 : (3 : Fin 4) ∈ ({w : Fin 4 | w ≠ 3} : Set (Fin 4)) := heq.symm ▸ Set.mem_univ 3
    exact h3 rfl
  refine ⟨htf, hft, ?_, ?_⟩
  · intro heq
    have h2 := congrArg Prod.snd heq
    rw [htf, hft] at h2
    exact hset_ne h2
  · intro hcomm
    have hval := congrFun hcomm A₀
    change boxOp noncommHFrame4 false (boxOp noncommHFrame4 true A₀) =
      boxOp noncommHFrame4 true (boxOp noncommHFrame4 false A₀) at hval
    rw [noncommHFrame4_boxI_boxC A₀ h01.1 h01.2, noncommHFrame4_boxC_boxI A₀] at hval
    exact hset_ne hval

/-! ### 4. Mutual Observation (`Holes.Mutual`): Trivial Room-Swap Holonomy -/

/-- **Trivial room-exchange holonomy in `Holes.Mutual`**:
for every ordinal `α` and room `s : Bool`, `mutualRoomSystem α false`,
`mutualRoomSystem α true`, and `selfRoomSystem α` are `FullFaceEquiv` across all
protocols on `mutualRoomFace`—even while `Mutual.exists_firstFails_mutual` achieves
every ordinal `< ω ^ ω` (exceeding every `k`-level one-way `Observer.exact_tower`
ceiling `ω * k`). -/
theorem mutualRoom_fullFaceEquiv (α : Ordinal.{0}) (s : Bool) :
    FullFaceEquiv (mutualRoomSystem α false) (mutualRoomSystem α true) ∧
    FullFaceEquiv (mutualRoomSystem α s) (selfRoomSystem α) := by
  have hself : ∀ b : Bool, FullFaceEquiv (mutualRoomSystem α b) (selfRoomSystem α) := by
    intro b
    refine faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ q => propext (Mutual.holds_mutual_iff α b q.1 q.2)
        step_rel := fun _ _ => trivial }
  exact ⟨faceEquiv_trans (hself false) (faceEquiv_symm (hself true)), hself s⟩

/-- Summary pairing trivial room-exchange holonomy with the ordinal jump from
one-way `Observer.exact_tower` (`ω * k`) to `Mutual` (`ω ^ ω`). -/
theorem mutual_trivial_holonomy_and_ordinal_jump :
    (∀ (α : Ordinal.{0}) (s : Bool),
      FullFaceEquiv (mutualRoomSystem α false) (mutualRoomSystem α true) ∧
      FullFaceEquiv (mutualRoomSystem α s) (selfRoomSystem α)) ∧
    (∀ k : ℕ, Observer.Exact (Observer.tower k) (Ordinal.omega0 * k)) ∧
    (∀ (s : Bool) (γ : Ordinal.{0}), γ < Ordinal.omega0 ^ Ordinal.omega0 →
      ∃ φ : Mutual.Sn, (∀ β, β < γ → Mutual.HM s β Mutual.rho0 φ) ∧
        ¬ Mutual.HM s γ Mutual.rho0 φ) :=
  ⟨mutualRoom_fullFaceEquiv, Observer.exact_tower, Mutual.exists_firstFails_mutual⟩

end Synora.CliffA
