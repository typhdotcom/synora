module

public import Synora.CliffA
public import Synora.CliffADefs
public import Synora.Face
public import Synora.Feedback

/-!
# Cliff A Causal Walls, Distinguishing Protocols, and Unbounded Tape Realization (`Synora.CliffACausal`)

Causal realization, obstruction, and countable-tape theorems for the commutator
dichotomy (`[R, R] ≠ 1`, Cliff A) on the single observable transport face `transportFace L A`:

1. **Universal Krohn–Rhodes Group-Divisor Obstruction & Finite Transition Walls:**
   - `subsingleton_of_group_divisor_of_aperiodic` (any group dividing an aperiodic
     transition submonoid is trivial).
   - Native simulation (`mgsysFaceSystem_clockMask_run`, `mgsysFaceSystem_clockMask_transcript`,
     `mgsysFaceSystem_clock_run`, `mgsysFaceSystem_clock_transcript`, `msysToMGSys_boxesAt_and_val`),
     tick-2 non-commutativity controls (`noncommMGSys_face_noncomm`, `noncommHFrame4_face_noncomm`),
     deflationary stabilization (`mgsys_transition_pow_stab`, `mgsys_isAperiodic`,
     `mgsys_no_nontrivial_group_divisor`), and finite `HFrame` nilpotence to `Set.univ`
     (`heyting_nonempty_pow_eq_univ`, `heyting_isAperiodic`, `heyting_no_nontrivial_group_divisor`).
2. **Realized-Group Quotient & Commuting / Single-Clock Abelian Wall (Arbitrary Bulk):**
   - `realizes_equal_init_action_forces_equal_prod`: equal reachable actions in any
     realization `U` of `(Γ, gen, χ)` force equal group products via continuation tests.
   - `realizes_commuting_forces_abelian_and_wall`: any realization whose encoded label
     steps commute on reachable states (even on an infinite bulk!) forces abelian `Γ`
     and hence the full Pege Abelian Compaction Wall (`Complemented Γ`, zero lending
     `μ = ν′ = ν` at every prime, pure gauge `floor = indexGcd`, zero coprime defect).
   - `mgsysBlock_singleClock_commutes` and `mgsysBlock_singleClock_abelian_wall`:
     every single-clock `MGSys` (`C = Unit`, finite or infinite `V`) has commuting
     block transitions and obeys the abelian wall; `unaryCycleBlockSystem_fullFaceEquiv`
     shows this wall is non-vacuously inhabited on `V = ℕ ⊕ Fin (1 + bitWidth C_N)`.
   - `mgsysBlock_agrees_with_native` and `heytingBlock_agrees_with_native` verify
     exact agreement of the stateless block adapters with native runs.
3. **Obstructions with Explicit Finite `wordClock` Distinguishing Protocols:**
   - **Finite-support (and finite!) `MGSys` (`mgsysBlock_finiteSupport_obstruction`):**
     if each observed vertex `obs i` has fixed finite box support `S i` (total size `K`),
     observed outputs change at most `K` times along any repeated block (eventually
     stabilizing), yielding an explicit finite `wordClock` distinguishing protocol of
     length `≤ orderOf (gen l) * K + 1` against every nontrivial `(Γ, gen, χ)`
     (instantiated against both `twist384TransportSys` and `sl23TransportSys`).
   - **Arbitrary (finite or infinite, no rank bound) 2D Heyting–GL `HFrame`
     (`heytingBlock_arbitrary_obstruction`):**
     every nonempty modal word has transitive composed accessibility (`accWord_trans`),
     so iterating it from step 1 onward increases the subset by inclusion
     (`heyting_block_increasing`), forcing stabilization of the `m` observed worlds
     and an explicit finite `wordClock` distinguishing protocol of length
     `≤ orderOf (gen l) * (m + 1) + 1` against both `twist384TransportSys` and
     `sl23TransportSys`.
   - **`Holes.Mutual` with evolving room exchange (`mutualBlock_obstruction`):**
     `mutualEvolvingSystem α` is `FullFaceEquiv` to roomless `selfEvolvingSystem α`
     under all native adaptive tests. With only stays and flips from `rho0`,
     `mutualBlockSystem` outputs a constant shadow
     and is distinguished by tick 1 from both `twist384TransportSys` and
     `sl23TransportSys` (with the `ω * k` vs. `< ω ^ ω` ordinal jump kept separate).
4. **Unbounded Positive Realization (Countable Two-Clock Untwisted `MGSys`):**
   - Proves the write-once tape invariant (`tapeEncodes_step`, `tapeEncodes_stepWord`,
     `tape_probe_101100`) using the native deflationary `mgsysStep`.
   - Proves `tapeBlockSystem_fullFaceEquiv`: for *every* finite marked group `(Γ, gen, χ)`,
     `tapeBlockSystem gen χ` (on `V = ℕ ⊕ Fin (1 + bitWidth A)`, `C = Bool`, using
     unbounded fresh tape sites and nonlocal output truths `MGSys.f`) is `FullFaceEquiv`
     to `markedTransportSystem gen χ`, instantiated for both `TwistGamma384` (transferring
     `Q₈` word relations, Zarhin `4 / 6 / 6` fibers, invalid Hall class `0`, and `(4, 8, 8)`)
     and `SL(2,3) ∘ C₁₆` (transferring `3, 4 → 6`, `divDefect = log 2`, and `(2, 4, 4)`).
-/

@[expose] public section

namespace Synora.CliffA

open Parallaxis Parallaxis.Heyting Pege Pege.Twist Pege.Central Synora.Feedback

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

/-! ### 2. Multi-Clock `MGSys` (and `MSys`): Simulation, Deflationary Stabilization, and Order Control -/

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

/-- Coordinatewise deflationary property (`f s ≤ s`) of a box-table endomorphism. -/
private def BoxDeflationary {V C : Type} (f : Function.End (V → C → Bool → Bool)) : Prop :=
  ∀ (s : V → C → Bool → Bool) (w : V) (c : C) (b : Bool), f s w c b ≤ s w c b

/-- Single-tick `mgsysStep` is deflationary (`mgsysStep G mask s ≤ s`). -/
theorem mgsysStep_deflationary {V C : Type} (G : MGSys V C) (mask : C → Bool)
    (s : V → C → Bool → Bool) (w : V) (c : C) (b : Bool) :
    mgsysStep G mask s w c b ≤ s w c b := by
  change (s w c b && (!mask c || (G.f w s ^^ b))) ≤ s w c b
  cases s w c b <;> simp

/-- Idle mask `fun _ => false` acts as the identity on every box table. -/
theorem mgsysStep_idle {V C : Type} (G : MGSys V C) (s : V → C → Bool → Bool) :
    mgsysStep G (fun _ => false) s = s := by
  funext w c b
  simp [mgsysStep]

/-- Every finite mask word acts deflationarily on `mgsysFaceSystem G`. -/
theorem mgsys_stepWord_deflationary {V C : Type} (G : MGSys V C) (ms : List (C → Bool))
    (s : V → C → Bool → Bool) (w : V) (c : C) (b : Bool) :
    stepWord (mgsysFaceSystem G) ms s w c b ≤ s w c b := by
  induction ms generalizing s with
  | nil => exact le_rfl
  | cons m rest ih =>
    exact le_trans (ih (mgsysStep G m s)) (mgsysStep_deflationary G m s w c b)

private lemma mgsys_transition_deflationary {V C : Type} (G : MGSys V C)
    {f : Function.End (V → C → Bool → Bool)} (hf : f ∈ transitionSubmonoid (mgsysFaceSystem G)) :
    BoxDeflationary f := by
  induction hf using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨mask, rfl⟩ := hg
    exact fun s w c b => mgsysStep_deflationary G mask s w c b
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

private lemma pow_stab_of_boxDeflationary {V C : Type} [Fintype V] [Fintype C]
    {f : Function.End (V → C → Bool → Bool)} (hf : BoxDeflationary f) :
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
  exact pow_stab_of_boxDeflationary (mgsys_transition_deflationary G hf)
    (2 * Fintype.card V * Fintype.card C) s (boxTrueCount_le_card s)

theorem mgsys_isAperiodic {V C : Type} [Fintype V] [Fintype C] (G : MGSys V C) :
    IsAperiodic (transitionSubmonoid (mgsysFaceSystem G)) :=
  fun _ hf => ⟨2 * Fintype.card V * Fintype.card C, mgsys_transition_pow_stab G hf⟩

theorem mgsys_no_nontrivial_group_divisor {V C : Type} [Fintype V] [Fintype C]
    (G : MGSys V C) (H : Type*) [Group H]
    (hdiv : DividesByGroup (transitionSubmonoid (mgsysFaceSystem G)) H) :
    Subsingleton H :=
  subsingleton_of_group_divisor_of_aperiodic (mgsys_isAperiodic G) H hdiv

/-- **Tick-2 Face-Level Non-Commutativity Control in `MGSys` (`noncommMGSys`)**:
on 1 vertex and 2 clocks, pulsing clock `0` then `1` vs. clock `1` then `0` yields
strictly different tick-2 face shadows (`true ≠ false`) and non-commuting clock steps. -/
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

/-! ### 3. Finite 2D Heyting–GL Frames: Nilpotence to `⊤` and Tick-2 Order Control -/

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
  | zero => intro _ _ h; omega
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

private lemma heyting_transition_eq_one_or_rankShifting {W : Type} [Fintype W]
    (F : HFrame W) (A₀ : Set W)
    {f : Function.End (Set W)} (hf : f ∈ transitionSubmonoid (heytingModSystem F A₀)) :
    f = 1 ∨ IsRankShifting F f := by
  induction hf using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨clk, rfl⟩ := hg
    exact Or.inr (boxOp_isRankShifting F clk)
  | one => exact Or.inl rfl
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h1
    · exact ih₂
    · rcases ih₂ with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (isRankShifting_comp F h1 h2)

theorem heyting_nonempty_pow_eq_univ {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W)
    {f : Function.End (Set W)} (hf : f ∈ transitionSubmonoid (heytingModSystem F A₀))
    (hne : f ≠ 1) :
    f ^ Fintype.card W = fun _ => Set.univ := by
  rcases heyting_transition_eq_one_or_rankShifting F A₀ hf with rfl | hrs
  · exact absurd rfl hne
  · funext A
    exact isRankShifting_pow_card_eq_univ F hrs le_rfl A

theorem heyting_transition_pow_stab {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W)
    {f : Function.End (Set W)} (hf : f ∈ transitionSubmonoid (heytingModSystem F A₀)) :
    f ^ (Fintype.card W + 1) = f ^ Fintype.card W := by
  rcases heyting_transition_eq_one_or_rankShifting F A₀ hf with rfl | hrs
  · simp
  · funext A
    rw [isRankShifting_pow_card_eq_univ F hrs (Nat.le_succ _) A,
      isRankShifting_pow_card_eq_univ F hrs le_rfl A]

theorem heyting_isAperiodic {W : Type} [Fintype W] (F : HFrame W) (A₀ : Set W) :
    IsAperiodic (transitionSubmonoid (heytingModSystem F A₀)) :=
  fun _ hf => ⟨Fintype.card W, heyting_transition_pow_stab F A₀ hf⟩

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

theorem boxOp_upward_closed {W : Type} (F : HFrame W) (clk : Bool) {A : Set W} :
    ∀ w w' : W, F.le w w' → w ∈ boxOp F clk A → w' ∈ boxOp F clk A :=
  fun _ _ hle hw u hu => hw u (F.le_accOf hle hu)

theorem noncommUpset4_upward_closed :
    ∀ w w' : Fin 4, noncommHFrame4.le w w' → w ∈ noncommUpset4 → w' ∈ noncommUpset4 := by
  intro w w' hle hw
  rcases hle with rfl | ⟨rfl, rfl⟩
  · exact hw
  · exact Or.inl rfl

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

/-! ### 4. Realized-Group Quotient, Commuting / Single-Clock Wall, and Native Agreement -/

/-- **Equal reachable actions force equal group products**:
if `U` realizes `(Γ, gen, χ)` on `transportFace L A` and two label words `u, v` reach
the same state from `U.init` (in particular if they induce equal actions on reachable
states), then `wordProd gen u = wordProd gen v` by the observable continuation test. -/
theorem realizes_equal_init_action_forces_equal_prod {L A Γ : Type} [Nonempty L]
    [Group Γ] [Finite Γ] [CommGroup A]
    (U : FaceSystem (transportFace L A))
    (gen : L → Γ) (χ : Γ →* A) (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hreal : FullFaceEquiv U (markedTransportSystem gen χ))
    {u v : List L} (hact : stepWord U u U.init = stepWord U v U.init) :
    wordProd gen u = wordProd gen v := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  obtain ⟨c, hc⟩ := exists_wordProd_eq_of_closure_top gen hgen (wordProd gen v)⁻¹
  have hstep_eq : stepWord U (u ++ c) U.init = stepWord U (v ++ c) U.init :=
    (stepWord_append U u c U.init).trans
      ((congrArg (stepWord U c) hact).trans (stepWord_append U v c U.init).symm)
  have hshU : wordTestShadow U l₀ (u ++ c) = wordTestShadow U l₀ (v ++ c) := by
    rw [wordTestShadow_eq_stepWord, wordTestShadow_eq_stepWord, hstep_eq]
  have hsh_u : wordTestShadow U l₀ (u ++ c) =
      wordTestShadow (markedTransportSystem gen χ) l₀ (u ++ c) :=
    congrArg Prod.snd (hreal _ (testWordClock l₀ (u ++ c)) trivial (u ++ c).length)
  have hsh_v : wordTestShadow U l₀ (v ++ c) =
      wordTestShadow (markedTransportSystem gen χ) l₀ (v ++ c) :=
    congrArg Prod.snd (hreal _ (testWordClock l₀ (v ++ c)) trivial (v ++ c).length)
  have hshG : wordTestShadow (markedTransportSystem gen χ) l₀ (u ++ c) =
      wordTestShadow (markedTransportSystem gen χ) l₀ (v ++ c) :=
    hsh_u.symm.trans (hshU.trans hsh_v)
  rw [wordTestShadow_markedTransport, wordTestShadow_markedTransport] at hshG
  have hbit := congrArg Prod.fst hshG
  have hv1 : wordProd gen (v ++ c) = 1 := by rw [wordProd_append, hc, mul_inv_cancel]
  have hu1 : wordProd gen (u ++ c) = 1 := by
    classical
    have hiff : wordProd gen (u ++ c) = 1 ↔ wordProd gen (v ++ c) = 1 := by
      simpa [decide_eq_decide] using hbit
    exact hiff.mpr hv1
  rw [wordProd_append, hc] at hu1
  exact mul_inv_eq_one.mp hu1

/-- The opposite monoid of reachable single-label actions of `U` on `ReachableStates U`. -/
def reachableActionEnd {F : Face} (U : FaceSystem F) (q : F.Q) :
    (Function.End (ReachableStates U))ᵐᵒᵖ :=
  MulOpposite.op fun s =>
    ⟨(U.step s.1 q).1, by
      obtain ⟨w, hw⟩ := s.2
      exact ⟨w ++ [q], by rw [stepWord_append, hw]; rfl⟩⟩

/-- Submonoid of `(Function.End (ReachableStates U))ᵐᵒᵖ` generated by label steps. -/
def reachableActionMonoid {F : Face} (U : FaceSystem F) :
    Submonoid (Function.End (ReachableStates U))ᵐᵒᵖ :=
  Submonoid.closure {f | ∃ q : F.Q, f = reachableActionEnd U q}

/-- **Realized group as a quotient of reachable word actions**:
any `U` realizing `(Γ, gen, χ)` on `transportFace L A` yields a surjective monoid
homomorphism `reachableActionMonoid U →* Γ` sending `reachableActionEnd U l ↦ gen l`. -/
theorem realizes_quotient_of_reachable_actions {L A Γ : Type} [Nonempty L]
    [Group Γ] [Finite Γ] [CommGroup A]
    (U : FaceSystem (transportFace L A))
    (gen : L → Γ) (χ : Γ →* A) (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hreal : FullFaceEquiv U (markedTransportSystem gen χ)) :
    ∃ φ : reachableActionMonoid U →* Γ,
      Function.Surjective φ ∧
      ∀ l : L, φ ⟨reachableActionEnd U l, Submonoid.subset_closure ⟨l, rfl⟩⟩ = gen l := by
  let elem : L → reachableActionMonoid U := fun l =>
    ⟨reachableActionEnd U l, Submonoid.subset_closure ⟨l, rfl⟩⟩
  let actOfWord : List L → reachableActionMonoid U := fun w => (w.map elem).prod
  have hact_single : ∀ l : L, actOfWord [l] = elem l := fun l => by
    simp [actOfWord]
  have hact_append : ∀ u v : List L, actOfWord (u ++ v) = actOfWord u * actOfWord v := fun u v => by
    simp [actOfWord]
  have hact_apply : ∀ (w : List L) (s : ReachableStates U),
      ((MulOpposite.unop (actOfWord w).1) s).1 = stepWord U w s.1 := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons l ls ih =>
      intro s
      have hmul : actOfWord (l :: ls) = elem l * actOfWord ls := rfl
      rw [hmul]
      change ((MulOpposite.unop (actOfWord ls).1)
        ((MulOpposite.unop (reachableActionEnd U l)) s)).1 = stepWord U ls (U.step s.1 l).1
      exact ih ⟨(U.step s.1 l).1, by
        obtain ⟨ws, hws⟩ := s.2
        refine ⟨ws ++ ([l] : List (transportFace L A).Q), ?_⟩
        rw [stepWord_append, hws]
        rfl⟩
  have hsurj_word : ∀ m : reachableActionMonoid U, ∃ w : List L, actOfWord w = m := by
    rintro ⟨m, hm⟩
    induction hm using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨l, rfl⟩ := hg
      exact ⟨[l], hact_single l⟩
    | one =>
      exact ⟨[], rfl⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨wa, hwa⟩ := iha
      obtain ⟨wb, hwb⟩ := ihb
      refine ⟨wa ++ wb, ?_⟩
      rw [hact_append, hwa, hwb]
      rfl
  have hinit_reach : U.init ∈ ReachableStates U := ⟨[], rfl⟩
  have hwell : ∀ u v : List L, actOfWord u = actOfWord v → wordProd gen u = wordProd gen v := by
    intro u v huv
    apply realizes_equal_init_action_forces_equal_prod U gen χ hgen hreal
    rw [← hact_apply u ⟨U.init, hinit_reach⟩, ← hact_apply v ⟨U.init, hinit_reach⟩, huv]
  let pickW : reachableActionMonoid U → List L := fun m => Classical.choose (hsurj_word m)
  have hpickW : ∀ m, actOfWord (pickW m) = m := fun m => Classical.choose_spec (hsurj_word m)
  let toFun : reachableActionMonoid U → Γ := fun m => wordProd gen (pickW m)
  have htoFun_word : ∀ w : List L, toFun (actOfWord w) = wordProd gen w := fun w =>
    hwell _ _ (hpickW (actOfWord w))
  let φ : reachableActionMonoid U →* Γ :=
    { toFun := toFun
      map_one' := by
        change toFun (actOfWord []) = 1
        rw [htoFun_word []]
        rfl
      map_mul' := fun a b => by
        obtain ⟨wa, rfl⟩ := hsurj_word a
        obtain ⟨wb, rfl⟩ := hsurj_word b
        rw [← hact_append, htoFun_word, htoFun_word, htoFun_word, wordProd_append] }
  refine ⟨φ, ?_, ?_⟩
  · intro g
    obtain ⟨w, rfl⟩ := exists_wordProd_eq_of_closure_top gen hgen g
    exact ⟨actOfWord w, htoFun_word w⟩
  · intro l
    change toFun (elem l) = gen l
    rw [← hact_single l, htoFun_word [l]]
    simp [wordProd]

/-- **Commuting Causal Realizations Force Abelian `Γ` and the Full Pege Compaction Wall
(No Bulk Finiteness Assumed)**:
if `U` realizes `(Γ, gen, χ)` on `transportFace L A` and its single-label transitions
commute on reachable states, then `Γ` is abelian and obeys `Complemented Γ`, zero lending
at every prime, pure gauge at every nonzero modulus, and zero coprime catalysis defect. -/
theorem realizes_commuting_forces_abelian_and_wall {L A Γ : Type} [Nonempty L]
    [Group Γ] [Finite Γ] [CommGroup A]
    (U : FaceSystem (transportFace L A))
    (gen : L → Γ) (χ : Γ →* A) (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hreal : FullFaceEquiv U (markedTransportSystem gen χ))
    (hcomm : CommutesOnReachable U) :
    (∀ g h : Γ, g * h = h * g) ∧
    Pege.Complemented Γ ∧
    (∀ p : ℕ, p.Prime → GaugeZeroLendingAt (cliffAGaugeSystem χ) p) ∧
    GaugePureAt (cliffAGaugeSystem χ) ∧
    (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b → divDefect (priceField χ) a b = 0) := by
  have hgen_comm : ∀ l₁ l₂ : L, gen l₁ * gen l₂ = gen l₂ * gen l₁ := by
    intro l₁ l₂
    have h12 : wordProd gen [l₁, l₂] = wordProd gen [l₂, l₁] := by
      apply realizes_equal_init_action_forces_equal_prod U gen χ hgen hreal
      exact hcomm l₁ l₂ U.init ⟨[], rfl⟩
    simpa [wordProd] using h12
  have hcommG : ∀ g h : Γ, g * h = h * g := by
    have hstep : ∀ (w : List L) (l : L), wordProd gen w * gen l = gen l * wordProd gen w := by
      intro w l
      induction w with
      | nil => simp [wordProd]
      | cons a rest ih =>
        change (gen a * wordProd gen rest) * gen l = gen l * (gen a * wordProd gen rest)
        rw [mul_assoc, ih, ← mul_assoc, hgen_comm a l, mul_assoc]
    intro g h
    obtain ⟨wg, rfl⟩ := exists_wordProd_eq_of_closure_top gen hgen g
    obtain ⟨wh, rfl⟩ := exists_wordProd_eq_of_closure_top gen hgen h
    induction wh with
    | nil => simp [wordProd]
    | cons a rest ih =>
      change wordProd gen wg * (gen a * wordProd gen rest) =
        (gen a * wordProd gen rest) * wordProd gen wg
      rw [← mul_assoc, hstep wg a, mul_assoc, ih, mul_assoc]
  have hab_hyp : ∀ p : ℕ, p.Prime → ∀ P : Sylow p Γ,
      IsMulCommutative ↥((P : Subgroup Γ) ⊓ oPrime Γ p) := fun _ _ _ =>
    ⟨⟨fun a b => Subtype.ext (hcommG a.1 b.1)⟩⟩
  obtain ⟨hC, hZ, hP, hD⟩ := cliffAGauge_abelian_compaction_wall χ hab_hyp
  exact ⟨hcommG, hC, hZ, hP, hD⟩

/-- Exact agreement of `mgsysBlockSystem` with native `MGSys.boxesAt` and `MGSys.val`
at every block boundary. -/
theorem mgsysBlock_agrees_with_native {L A V C : Type} {m : ℕ}
    (G : MGSys V C) (encode : L → List (C → Bool)) (obs : Fin m → V)
    (decode : (Fin m → Bool) → Bool × A) (l₀ : L) (w : List L) :
    let ms := (w.map encode).flatten
    stepWord (mgsysBlockSystem G encode obs decode) w (mgsysBlockSystem G encode obs decode).init =
      G.boxesAt (clocksOfMasks ms) ms.length ∧
    wordTestShadow (mgsysBlockSystem G encode obs decode) l₀ w =
      decode (fun i => G.val (clocksOfMasks ms) ms.length (obs i)) := by
  have hflat : ∀ (u : List L) (s : V → C → Bool → Bool),
      stepWord (mgsysBlockSystem G encode obs decode) u s =
        stepWord (mgsysFaceSystem G) ((u.map encode).flatten) s := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons l rest ih =>
      intro s
      exact (ih (stepWord (mgsysFaceSystem G) (encode l) s)).trans
        (stepWord_append (mgsysFaceSystem G) (encode l) (rest.map encode).flatten s).symm
  have hboxes : ∀ (ms : List (C → Bool)) (k : ℕ), k ≤ ms.length →
      stepWord (mgsysFaceSystem G) (ms.take k) (mgsysFaceSystem G).init =
        G.boxesAt (clocksOfMasks ms) k := by
    intro ms k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have htake : ms.take (k + 1) = ms.take k ++ [ms.getD k (fun _ => false)] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k < ms.length)]
        rfl
      exact (congrArg (fun l => stepWord (mgsysFaceSystem G) l (mgsysFaceSystem G).init) htake).trans
        ((stepWord_append (mgsysFaceSystem G) _ _ _).trans
          (congrArg (stepWord (mgsysFaceSystem G) [ms.getD k (fun _ => false)]) (ih (by omega))))
  dsimp only
  have hst : stepWord (mgsysBlockSystem G encode obs decode) w
      (mgsysBlockSystem G encode obs decode).init =
      G.boxesAt (clocksOfMasks (w.map encode).flatten) (w.map encode).flatten.length :=
    (hflat w (mgsysFaceSystem G).init).trans (by
      have h := hboxes (w.map encode).flatten (w.map encode).flatten.length (Nat.le_refl _)
      exact (congrArg (fun l => stepWord (mgsysFaceSystem G) l (mgsysFaceSystem G).init)
        (List.take_length (l := (w.map encode).flatten)).symm).trans h)
  refine ⟨hst, ?_⟩
  rw [wordTestShadow_eq_stepWord, hst]
  rfl

/-- Exact agreement of `heytingBlockSystem` with native `heytingModSystem` runs. -/
theorem heytingBlock_agrees_with_native {L A W : Type} {m : ℕ}
    (F : HFrame W) (A₀ : Set W) (encode : L → List Bool) (obs : Fin m → W)
    (decode : (Fin m → Bool) → Bool × A) (w : List L) :
    stepWord (heytingBlockSystem F A₀ encode obs decode) w A₀ =
      stepWord (heytingModSystem F A₀) ((w.map encode).flatten) A₀ := by
  have hflat : ∀ (u : List L) (S : Set W),
      stepWord (heytingBlockSystem F A₀ encode obs decode) u S =
        stepWord (heytingModSystem F A₀) ((u.map encode).flatten) S := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons l rest ih =>
      intro S
      exact (ih (stepWord (heytingModSystem F A₀) (encode l) S)).trans
        (stepWord_append (heytingModSystem F A₀) (encode l) (rest.map encode).flatten S).symm
  exact hflat w A₀

/-- Every single-clock `MGSys` (`C = Unit`, finite or infinite `V`) has commuting block
transitions on all states, because every mask is either `id` (`false`) or the single
clock step (`true`), so every word acts as a power of the single clock step. -/
theorem mgsysBlock_singleClock_commutes {L A V : Type} {m : ℕ}
    (G : MGSys V Unit) (encode : L → List (Unit → Bool)) (obs : Fin m → V)
    (decode : (Fin m → Bool) → Bool × A) :
    CommutesOnReachable (mgsysBlockSystem G encode obs decode) := by
  let T : (V → Unit → Bool → Bool) → (V → Unit → Bool → Bool) :=
    mgsysStep G (fun _ => true)
  have hmask : ∀ (mask : Unit → Bool) (s : V → Unit → Bool → Bool),
      mgsysStep G mask s = if mask () then T s else s := by
    intro mask s
    cases hm : mask () with
    | true =>
      have hfun : mask = fun _ => true := by funext ⟨⟩; exact hm
      rw [hfun]; rfl
    | false =>
      have hfun : mask = fun _ => false := by funext ⟨⟩; exact hm
      rw [hfun, mgsysStep_idle]; rfl
  have hword_iter : ∀ (ms : List (Unit → Bool)), ∃ k : ℕ, ∀ (s : V → Unit → Bool → Bool),
      stepWord (mgsysFaceSystem G) ms s = T^[k] s := by
    intro ms
    induction ms with
    | nil => exact ⟨0, fun _ => rfl⟩
    | cons mask rest ih =>
      obtain ⟨k, hk⟩ := ih
      cases hm : mask () with
      | true =>
        refine ⟨k + 1, fun s => ?_⟩
        change stepWord (mgsysFaceSystem G) rest (mgsysStep G mask s) = T^[k + 1] s
        have hm' : mgsysStep G mask s = T s := by rw [hmask mask s, hm]; rfl
        rw [hm', hk (T s), Function.iterate_succ_apply]
      | false =>
        refine ⟨k, fun s => ?_⟩
        change stepWord (mgsysFaceSystem G) rest (mgsysStep G mask s) = T^[k] s
        have hm' : mgsysStep G mask s = s := by rw [hmask mask s, hm]; rfl
        rw [hm', hk s]
  intro (l₁ : L) (l₂ : L) (s : V → Unit → Bool → Bool) _
  obtain ⟨k₁, hk₁⟩ := hword_iter (encode l₁)
  obtain ⟨k₂, hk₂⟩ := hword_iter (encode l₂)
  change stepWord (mgsysFaceSystem G) (encode l₂)
      (stepWord (mgsysFaceSystem G) (encode l₁) s) =
    stepWord (mgsysFaceSystem G) (encode l₁)
      (stepWord (mgsysFaceSystem G) (encode l₂) s)
  rw [hk₁ s, hk₂ (T^[k₁] s), hk₂ s, hk₁ (T^[k₂] s),
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

/-- **Single-Clock Causal Abelian Wall (Arbitrary Vertex Set `V`)**:
every single-clock `MGSys` realization of a finite generated `(Γ, gen, χ)`—even on an
infinite vertex set `V`—forces `Γ` to be abelian and obey the full Pege compaction wall. -/
theorem mgsysBlock_singleClock_abelian_wall {L A V Γ : Type} {m : ℕ} [Nonempty L]
    [Group Γ] [Finite Γ] [CommGroup A]
    (G : MGSys V Unit) (encode : L → List (Unit → Bool)) (obs : Fin m → V)
    (decode : (Fin m → Bool) → Bool × A)
    (gen : L → Γ) (χ : Γ →* A) (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hreal : FullFaceEquiv (mgsysBlockSystem G encode obs decode) (markedTransportSystem gen χ)) :
    (∀ g h : Γ, g * h = h * g) ∧
    Pege.Complemented Γ ∧
    (∀ p : ℕ, p.Prime → GaugeZeroLendingAt (cliffAGaugeSystem χ) p) ∧
    GaugePureAt (cliffAGaugeSystem χ) ∧
    (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b → divDefect (priceField χ) a b = 0) :=
  realizes_commuting_forces_abelian_and_wall (mgsysBlockSystem G encode obs decode)
    gen χ hgen hreal (mgsysBlock_singleClock_commutes G encode obs decode)

/-! ### 5. Explicit Finite `wordClock` Distinguishing Helper -/

/-- If `U` outputs the exact same shadow at `d * j` and `d * j + 1` repetitions of `l`
(where `d = orderOf (gen l)` and `gen l ≠ 1`), then one of those two explicit finite
`wordClock` protocols distinguishes `U` from `markedTransportSystem gen χ`. -/
theorem distinguish_of_repeated_equal_shadow {L A Γ : Type} [Group Γ] [Finite Γ] [CommGroup A]
    (U : FaceSystem (transportFace L A))
    (gen : L → Γ) (χ : Γ →* A) (l : L) (hne : gen l ≠ 1) (j : ℕ)
    (hsame : wordTestShadow U l (List.replicate (orderOf (gen l) * j) l) =
      wordTestShadow U l (List.replicate (orderOf (gen l) * j + 1) l)) :
    (∃ (t : ℕ) (w : List L),
      t ≤ orderOf (gen l) * j + 1 ∧ w.length = t ∧
      transcript (testWordClock l w) U t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t) ∧
    ¬ FullFaceEquiv U (markedTransportSystem gen χ) := by
  let d := orderOf (gen l)
  let w0 := List.replicate (d * j) l
  let w1 := List.replicate (d * j + 1) l
  have hprod0 : wordProd gen w0 = 1 := by
    have h1 : w0 = (List.replicate (d * j) [l]).flatten := by
      simp [w0]
    rw [h1, wordProd_replicate_flatten]
    simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pow_mul, d, pow_orderOf_eq_one, one_pow]
  have hprod1 : wordProd gen w1 = gen l := by
    have h1 : w1 = w0 ++ [l] := by simp [w1, w0, List.replicate_succ']
    rw [h1, wordProd_append, hprod0, one_mul]
    simp [wordProd]
  have hdiffG : wordTestShadow (markedTransportSystem gen χ) l w0 ≠
      wordTestShadow (markedTransportSystem gen χ) l w1 := by
    rw [wordTestShadow_markedTransport, wordTestShadow_markedTransport, hprod0, hprod1]
    intro heq
    have hbit := congrArg Prod.fst heq
    classical
    simp only [decide_true] at hbit
    have : gen l = 1 := of_decide_eq_true hbit.symm
    exact hne this
  have hcase : wordTestShadow U l w0 ≠ wordTestShadow (markedTransportSystem gen χ) l w0 ∨
      wordTestShadow U l w1 ≠ wordTestShadow (markedTransportSystem gen χ) l w1 := by
    by_contra hboth
    push Not at hboth
    exact hdiffG (hboth.1.symm.trans (hsame.trans hboth.2))
  have hex : ∃ (t : ℕ) (w : List L),
      t ≤ d * j + 1 ∧ w.length = t ∧
      transcript (testWordClock l w) U t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t := by
    rcases hcase with h0 | h1
    · refine ⟨w0.length, w0, by simp [w0], rfl, fun heq => h0 (congrArg Prod.snd heq)⟩
    · refine ⟨w1.length, w1, by simp [w1], rfl, fun heq => h1 (congrArg Prod.snd heq)⟩
  refine ⟨hex, fun heq => ?_⟩
  obtain ⟨t, w, -, rfl, hne_tr⟩ := hex
  exact hne_tr (heq _ (testWordClock l w) trivial w.length)

/-! ### 6. Obstruction #1: Finite-Support (and Finite) `MGSys` -/

private def suppTrueCount {V C : Type} (S : Finset (V × C × Bool))
    (b : V → C → Bool → Bool) : ℕ :=
  (S.filter fun p => b p.1 p.2.1 p.2.2 = true).card

private lemma suppTrueCount_le_card {V C : Type} (S : Finset (V × C × Bool))
    (b : V → C → Bool → Bool) : suppTrueCount S b ≤ S.card :=
  Finset.card_filter_le _ _

private lemma suppTrueCount_le_of_le {V C : Type} (S : Finset (V × C × Bool))
    {b₁ b₂ : V → C → Bool → Bool} (h : ∀ w c pol, b₁ w c pol ≤ b₂ w c pol) :
    suppTrueCount S b₁ ≤ suppTrueCount S b₂ := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have hle := h p.1 p.2.1 p.2.2
  rw [hp.2] at hle
  exact hle rfl

private lemma suppTrueCount_lt_of_ne_on {V C : Type} (S : Finset (V × C × Bool))
    {b₁ b₂ : V → C → Bool → Bool} (h : ∀ w c pol, b₁ w c pol ≤ b₂ w c pol)
    (hne : ∃ p ∈ S, b₁ p.1 p.2.1 p.2.2 ≠ b₂ p.1 p.2.1 p.2.2) :
    suppTrueCount S b₁ < suppTrueCount S b₂ := by
  obtain ⟨p, hpS, hpne⟩ := hne
  have hp12 : b₁ p.1 p.2.1 p.2.2 = false ∧ b₂ p.1 p.2.1 p.2.2 = true := by
    have hle := h p.1 p.2.1 p.2.2
    cases h1 : b₁ p.1 p.2.1 p.2.2 <;> cases h2 : b₂ p.1 p.2.1 p.2.2
    · exact absurd (h1.trans h2.symm) hpne
    · exact ⟨rfl, rfl⟩
    · rw [h1, h2] at hle; exact absurd (hle rfl) Bool.false_ne_true
    · exact absurd (h1.trans h2.symm) hpne
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, Finset.mem_filter.mpr ⟨hpS, hp12.2⟩, ?_⟩
    simp [hp12.1]
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, ?_⟩
    have hle := h q.1 q.2.1 q.2.2
    rw [hq.2] at hle
    exact hle rfl

private lemma stepWord_replicate_flatten {F : Face} (U : FaceSystem F) (w : List F.Q) :
    ∀ (k : ℕ) (s : U.State),
      stepWord U (List.replicate (k + 1) w).flatten s =
        stepWord U w (stepWord U (List.replicate k w).flatten s) := by
  intro k s
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, stepWord_append]

private lemma mgsys_stepWord_iter_le {V C : Type} (G : MGSys V C) (w : List (C → Bool))
    {a b : ℕ} (hab : a ≤ b) (s : V → C → Bool → Bool) (v : V) (c : C) (pol : Bool) :
    stepWord (mgsysFaceSystem G) (List.replicate b w).flatten s v c pol ≤
      stepWord (mgsysFaceSystem G) (List.replicate a w).flatten s v c pol := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hstep := stepWord_replicate_flatten (mgsysFaceSystem G) w k s
    calc stepWord (mgsysFaceSystem G) (List.replicate (k + 1) w).flatten s v c pol
        = stepWord (mgsysFaceSystem G) w
            (stepWord (mgsysFaceSystem G) (List.replicate k w).flatten s) v c pol :=
          congrFun (congrFun (congrFun hstep v) c) pol
      _ ≤ stepWord (mgsysFaceSystem G) (List.replicate k w).flatten s v c pol :=
          mgsys_stepWord_deflationary G w _ v c pol
      _ ≤ stepWord (mgsysFaceSystem G) (List.replicate a w).flatten s v c pol := ih

/-- **Complementary Obstruction #1 (Finite-Support / Local `MGSys`, Finite or Infinite Bulk)**:
if each of the `m` observed vertices `obs i` has fixed finite box support `S i`
(total support size `K = (Finset.univ.biUnion S).card`), then:
1. Along any repeated block `encode l`, the observed truth vector eventually stabilizes
   (changing at most `K` times across all `k : ℕ`).
2. For any nontrivial finite generated `(Γ, gen, χ)` with `gen l ≠ 1`, there is an
   explicit finite `wordClock` protocol of length `≤ orderOf (gen l) * K + 1`
   distinguishing `mgsysBlockSystem G encode obs decode` from `markedTransportSystem gen χ`. -/
theorem mgsysBlock_finiteSupport_obstruction {L A V C Γ : Type} {m : ℕ}
    [Group Γ] [Finite Γ] [CommGroup A]
    (G : MGSys V C) (encode : L → List (C → Bool)) (obs : Fin m → V)
    (decode : (Fin m → Bool) → Bool × A)
    (S : Fin m → Finset (V × C × Bool))
    (hsupp : ∀ i : Fin m, HasFiniteBoxSupport G (obs i) (S i))
    (gen : L → Γ) (χ : Γ →* A) (l : L) (hne : gen l ≠ 1) :
    let U := mgsysBlockSystem G encode obs decode
    let K := by classical exact (Finset.univ.biUnion S).card
    (∃ N : ℕ, ∀ k, N ≤ k →
      wordTestShadow U l (List.replicate k l) = wordTestShadow U l (List.replicate N l)) ∧
    (∃ (t : ℕ) (w : List L),
      t ≤ orderOf (gen l) * K + 1 ∧ w.length = t ∧
      transcript (testWordClock l w) U t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t) ∧
    ¬ FullFaceEquiv U (markedTransportSystem gen χ) := by
  classical
  let U := mgsysBlockSystem G encode obs decode
  let supp : Finset (V × C × Bool) := Finset.univ.biUnion S
  let K : ℕ := supp.card
  let bAt : ℕ → (V → C → Bool → Bool) := fun k =>
    stepWord (mgsysFaceSystem G) (List.replicate k (encode l)).flatten (mgsysFaceSystem G).init
  have hst_eq : ∀ k : ℕ, stepWord U (List.replicate k l) U.init = bAt k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hrep : (List.replicate (k + 1) l : List (transportFace L A).Q) =
          (List.replicate k l : List (transportFace L A).Q) ++ ([l] : List (transportFace L A).Q) :=
        List.replicate_succ'
      change stepWord U (List.replicate (k + 1) l : List (transportFace L A).Q) U.init = bAt (k + 1)
      rw [hrep, stepWord_append, ih]
      change stepWord (mgsysFaceSystem G) (encode l) (bAt k) = bAt (k + 1)
      exact (stepWord_replicate_flatten (mgsysFaceSystem G) (encode l) k _).symm
  have hle_b : ∀ {a b : ℕ}, a ≤ b → ∀ v c pol, bAt b v c pol ≤ bAt a v c pol :=
    fun hab => mgsys_stepWord_iter_le G (encode l) hab _
  have hobs_eq_of_supp : ∀ {a b : ℕ},
      (∀ p ∈ supp, bAt a p.1 p.2.1 p.2.2 = bAt b p.1 p.2.1 p.2.2) →
      wordTestShadow U l (List.replicate a l) = wordTestShadow U l (List.replicate b l) := by
    intro a b heq
    rw [wordTestShadow_eq_stepWord, wordTestShadow_eq_stepWord]
    change (U.step (stepWord U (List.replicate a l) U.init) l).2 =
      (U.step (stepWord U (List.replicate b l) U.init) l).2
    rw [hst_eq a, hst_eq b]
    change decode (fun i => G.f (obs i) (bAt a)) = decode (fun i => G.f (obs i) (bAt b))
    congr 1
    funext i
    exact hsupp i (bAt a) (bAt b) fun p hp =>
      heq p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)
  -- Stabilization of `suppTrueCount supp (bAt k)` gives eventual stabilization of outputs.
  have hstab : ∃ N : ℕ, ∀ k, N ≤ k →
      wordTestShadow U l (List.replicate k l) = wordTestShadow U l (List.replicate N l) := by
    have hmin_ex : ∃ n : ℕ, ∃ k : ℕ, suppTrueCount supp (bAt k) = n := ⟨_, 0, rfl⟩
    let n0 := Nat.find hmin_ex
    obtain ⟨N, hN⟩ := Nat.find_spec hmin_ex
    refine ⟨N, fun k hk => ?_⟩
    apply hobs_eq_of_supp
    intro p hp
    by_contra hne_p
    have hlt : suppTrueCount supp (bAt k) < suppTrueCount supp (bAt N) :=
      suppTrueCount_lt_of_ne_on supp (hle_b hk) ⟨p, hp, hne_p⟩
    have hle_min : n0 ≤ suppTrueCount supp (bAt k) := Nat.find_min' hmin_ex ⟨k, rfl⟩
    omega
  -- Pigeonhole on the `K + 1` intervals `[d * j, d * j + 1]` for `j = 0, ..., K`.
  let d := orderOf (gen l)
  have hd_ge2 : 2 ≤ d := by
    have hpos : 0 < d := orderOf_pos (gen l)
    have hne1 : d ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
    omega
  have hex_same : ∃ j ≤ K,
      wordTestShadow U l (List.replicate (d * j) l) =
        wordTestShadow U l (List.replicate (d * j + 1) l) := by
    by_contra hno
    push Not at hno
    have hdrop : ∀ r : ℕ, r ≤ K + 1 → suppTrueCount supp (bAt (d * r)) + r ≤ suppTrueCount supp (bAt 0) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hstep_ne := hno r (by omega)
        have hsupp_ne : ∃ p ∈ supp, bAt (d * r + 1) p.1 p.2.1 p.2.2 ≠ bAt (d * r) p.1 p.2.1 p.2.2 := by
          by_contra hall
          push Not at hall
          exact hstep_ne (hobs_eq_of_supp fun p hp => (hall p hp).symm)
        have hlt1 : suppTrueCount supp (bAt (d * r + 1)) < suppTrueCount supp (bAt (d * r)) :=
          suppTrueCount_lt_of_ne_on supp (hle_b (Nat.le_succ _)) hsupp_ne
        have hle2 : suppTrueCount supp (bAt (d * (r + 1))) ≤ suppTrueCount supp (bAt (d * r + 1)) :=
          suppTrueCount_le_of_le supp (hle_b (by rw [mul_add, mul_one]; omega))
        have hprev := ih (by omega)
        omega
    have hcontra := hdrop (K + 1) le_rfl
    have h0le : suppTrueCount supp (bAt 0) ≤ K := suppTrueCount_le_card supp (bAt 0)
    omega
  obtain ⟨j, hjK, hsame⟩ := hex_same
  obtain ⟨⟨t, w, ht, hlen, htr⟩, hnotEq⟩ :=
    distinguish_of_repeated_equal_shadow U gen χ l hne j hsame
  refine ⟨hstab, ⟨t, w, le_trans ht ?_, hlen, htr⟩, hnotEq⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left d hjK) 1

/-- Specialization of `mgsysBlock_finiteSupport_obstruction` to every **finite** `MGSys V C`
(and hence every embedded finite `MSys` via `msysToMGSys`), taking `S i = Finset.univ`. -/
theorem mgsysBlock_finite_obstruction {L A V C Γ : Type} {m : ℕ}
    [Fintype V] [Fintype C] [Group Γ] [Finite Γ] [CommGroup A]
    (G : MGSys V C) (encode : L → List (C → Bool)) (obs : Fin m → V)
    (decode : (Fin m → Bool) → Bool × A)
    (gen : L → Γ) (χ : Γ →* A) (l : L) (hne : gen l ≠ 1) :
    (∃ (t : ℕ) (w : List L),
      t ≤ orderOf (gen l) * (2 * Fintype.card V * Fintype.card C) + 1 ∧ w.length = t ∧
      transcript (testWordClock l w) (mgsysBlockSystem G encode obs decode) t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t) ∧
    ¬ FullFaceEquiv (mgsysBlockSystem G encode obs decode) (markedTransportSystem gen χ) := by
  classical
  have h := mgsysBlock_finiteSupport_obstruction G encode obs decode
    (fun _ => (Finset.univ : Finset (V × C × Bool)))
    (fun _ b₁ b₂ heq => by
      have : b₁ = b₂ := by funext v c pol; exact heq (v, c, pol) (Finset.mem_univ _)
      rw [this])
    gen χ l hne
  obtain ⟨-, ⟨t, w, ht, hlen, htr⟩, hnotEq⟩ := h
  refine ⟨⟨t, w, le_trans ht ?_, hlen, htr⟩, hnotEq⟩
  have hcard : (Finset.univ.biUnion fun _ : Fin m => (Finset.univ : Finset (V × C × Bool))).card ≤
      2 * Fintype.card V * Fintype.card C := by
    calc (Finset.univ.biUnion fun _ : Fin m => (Finset.univ : Finset (V × C × Bool))).card
        ≤ (Finset.univ : Finset (V × C × Bool)).card := Finset.card_le_card (by intro x _; exact Finset.mem_univ x)
      _ = Fintype.card V * (Fintype.card C * 2) := by simp [Fintype.card_prod]
      _ = 2 * Fintype.card V * Fintype.card C := by ring
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) 1

/-! ### 7. Obstruction #2: Arbitrary (Finite or Infinite, No Rank Bound) `HFrame` -/

/-- Composed accessibility relation along a modal clock word `u : List Bool`. -/
def accWord {W : Type} (F : HFrame W) : List Bool → W → W → Prop
  | [], x, y => x = y
  | clk :: rest, x, z => ∃ y, F.accOf clk x y ∧ accWord F rest y z

private lemma accWord_append {W : Type} (F : HFrame W) (u v : List Bool) (x z : W) :
    accWord F (u ++ v) x z ↔ ∃ y, accWord F u x y ∧ accWord F v y z := by
  induction u generalizing x with
  | nil => simp [accWord]
  | cons clk rest ih =>
    constructor
    · rintro ⟨w, hxw, hwz⟩
      obtain ⟨y, hwy, hyz⟩ := (ih w).mp hwz
      exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
    · rintro ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
      exact ⟨w, hxw, (ih w).mpr ⟨y, hwy, hyz⟩⟩

private lemma accWord_imp_acc {W : Type} (F : HFrame W) :
    ∀ {u : List Bool}, u ≠ [] → ∀ {x y : W}, accWord F u x y → F.acc x y
  | [], hne, _, _, _ => absurd rfl hne
  | [clk], _, _, _, ⟨y, hxy, hyz⟩ => by
    subst hyz
    exact F.accOf_imp_acc hxy
  | clk :: clk' :: rest, _, x, z, ⟨y, hxy, hyz⟩ =>
    F.acc_trans (F.accOf_imp_acc hxy) (accWord_imp_acc F (List.cons_ne_nil clk' rest) hyz)

/-- **Transitivity of any nonempty modal-word accessibility on an arbitrary `HFrame`**
(contracting a doubled path into its second copy via `F.acc_trans` while preserving
target maximality tests `F.IsMax`). -/
theorem accWord_trans {W : Type} (F : HFrame W) {u : List Bool} (hu : u ≠ [])
    {x y z : W} (hxy : accWord F u x y) (hyz : accWord F u y z) :
    accWord F u x z := by
  cases u with
  | nil => exact absurd rfl hu
  | cons clk rest =>
    have hacc_xy : F.acc x y := accWord_imp_acc F hu hxy
    obtain ⟨y₁, hyy₁, hy₁z⟩ := hyz
    have hxy₁ : F.accOf clk x y₁ := by
      cases clk with
      | false => exact F.acc_trans hacc_xy hyy₁
      | true => exact ⟨F.acc_trans hacc_xy hyy₁.1, hyy₁.2⟩
    exact ⟨y₁, hxy₁, hy₁z⟩

private lemma stepWord_heyting_eq {W : Type} (F : HFrame W) (A₀ : Set W) :
    ∀ (w : List Bool) (S : Set W),
      (stepWord (heytingModSystem F A₀) w S : Set W) = {x | ∀ y, accWord F w.reverse x y → y ∈ S} := by
  intro w
  induction w with
  | nil =>
    intro S
    apply Set.ext
    intro x
    simp [stepWord, accWord]
  | cons clk rest ih =>
    intro S
    change (stepWord (heytingModSystem F A₀) rest (boxOp F clk S) : Set W) = _
    rw [ih (boxOp F clk S)]
    apply Set.ext
    intro x
    simp only [Set.mem_ofPred_eq, List.reverse_cons, accWord_append, boxOp]
    constructor
    · rintro h z ⟨y, hxy, ⟨w', hyw', rfl⟩⟩
      exact h y hxy w' hyw'
    · intro h y hxy z hyz
      exact h z ⟨y, hxy, ⟨z, hyz, rfl⟩⟩

private lemma stepWord_heyting_mono {W : Type} (F : HFrame W) (A₀ : Set W) (w : List Bool)
    {S₁ S₂ : Set W} (h : S₁ ⊆ S₂) :
    Set.Subset (stepWord (heytingModSystem F A₀) w S₁)
      (stepWord (heytingModSystem F A₀) w S₂) := by
  rw [stepWord_heyting_eq, stepWord_heyting_eq]
  exact fun _ hx y hy => h (hx y hy)

/-- **Increasing iteration of any nonempty modal block on an arbitrary `HFrame`**
(no finiteness or rank bound): `T S ⊆ T (T S)` for `T = stepWord (heytingModSystem F A₀) w`. -/
theorem heyting_block_increasing {W : Type} (F : HFrame W) (A₀ : Set W)
    {w : List Bool} (hw : w ≠ []) (S : Set W) :
    Set.Subset (stepWord (heytingModSystem F A₀) w S)
      (stepWord (heytingModSystem F A₀) w (stepWord (heytingModSystem F A₀) w S)) := by
  rw [stepWord_heyting_eq, stepWord_heyting_eq]
  intro x hx y hxy z hyz
  have hrev : w.reverse ≠ [] := by simpa using hw
  exact hx z (accWord_trans F hrev hxy hyz)

private lemma heyting_block_iter_mono {W : Type} (F : HFrame W) (A₀ : Set W)
    {w : List Bool} (hw : w ≠ []) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      Set.Subset (stepWord (heytingModSystem F A₀) (List.replicate a w).flatten A₀)
        (stepWord (heytingModSystem F A₀) (List.replicate b w).flatten A₀) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Set.Subset (stepWord (heytingModSystem F A₀) (List.replicate k w).flatten A₀)
        (stepWord (heytingModSystem F A₀) (List.replicate (k + 1) w).flatten A₀) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      induction k with
      | zero =>
        have h2 : (stepWord (heytingModSystem F A₀) (List.replicate 2 w).flatten A₀ : Set W) =
            stepWord (heytingModSystem F A₀) w
              (stepWord (heytingModSystem F A₀) (List.replicate 1 w).flatten A₀) :=
          stepWord_replicate_flatten (heytingModSystem F A₀) w 1 A₀
        have h1 : (List.replicate 1 w).flatten = w := by simp
        intro x hx
        have h1s : (stepWord (heytingModSystem F A₀) (List.replicate 1 w).flatten A₀ : Set W) =
            stepWord (heytingModSystem F A₀) w A₀ :=
          congrArg (fun l => (stepWord (heytingModSystem F A₀) l A₀ : Set W)) h1
        have h2s : (stepWord (heytingModSystem F A₀) (List.replicate 2 w).flatten A₀ : Set W) =
            stepWord (heytingModSystem F A₀) w (stepWord (heytingModSystem F A₀) w A₀) :=
          h2.trans (congrArg (fun S => (stepWord (heytingModSystem F A₀) w S : Set W)) h1s)
        exact h2s.symm ▸ heyting_block_increasing F A₀ hw A₀ (h1s ▸ hx)
      | succ k ih =>
        have h2 : (stepWord (heytingModSystem F A₀) (List.replicate (k + 2) w).flatten A₀ : Set W) =
            stepWord (heytingModSystem F A₀) w
              (stepWord (heytingModSystem F A₀) (List.replicate (k + 1) w).flatten A₀) :=
          stepWord_replicate_flatten (heytingModSystem F A₀) w (k + 1) A₀
        have h3 : (stepWord (heytingModSystem F A₀) (List.replicate (k + 3) w).flatten A₀ : Set W) =
            stepWord (heytingModSystem F A₀) w
              (stepWord (heytingModSystem F A₀) (List.replicate (k + 2) w).flatten A₀) :=
          stepWord_replicate_flatten (heytingModSystem F A₀) w (k + 2) A₀
        intro x hx
        exact h3.symm ▸ stepWord_heyting_mono F A₀ w (ih (Nat.succ_pos k)) (h2 ▸ hx)
  intro a b ha hab
  induction b, hab using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hak ih => exact Set.Subset.trans ih (hstep k (le_trans ha hak))

/-- **Complementary Obstruction #2 (Arbitrary Finite or Infinite `HFrame`, No Rank Bound)**:
on *any* Heyting–GL frame `F : HFrame W` (finite or infinite, arbitrary rank) observed
at finitely many worlds `obs : Fin m → W` with nonempty block encodings `encode l ≠ []`:
1. Along any repeated label `l`, the vector of observed world memberships increases monotonically
   from step 1 onward and eventually stabilizes (changing at most `m` times for `k ≥ 1`).
2. For any nontrivial finite generated `(Γ, gen, χ)` with `gen l ≠ 1`, there is an
   explicit finite `wordClock` protocol of length `≤ orderOf (gen l) * (m + 1) + 1`
   distinguishing `heytingBlockSystem F A₀ encode obs decode` from `markedTransportSystem gen χ`. -/
theorem heytingBlock_arbitrary_obstruction {L A W Γ : Type} {m : ℕ}
    [Group Γ] [Finite Γ] [CommGroup A]
    (F : HFrame W) (A₀ : Set W) (encode : L → List Bool) (obs : Fin m → W)
    (decode : (Fin m → Bool) → Bool × A)
    (henc : ∀ l : L, encode l ≠ [])
    (gen : L → Γ) (χ : Γ →* A) (l : L) (hne : gen l ≠ 1) :
    let U := heytingBlockSystem F A₀ encode obs decode
    (∃ N : ℕ, 1 ≤ N ∧ ∀ k, N ≤ k →
      wordTestShadow U l (List.replicate k l) = wordTestShadow U l (List.replicate N l)) ∧
    (∃ (t : ℕ) (w : List L),
      t ≤ orderOf (gen l) * (m + 1) + 1 ∧ w.length = t ∧
      transcript (testWordClock l w) U t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t) ∧
    ¬ FullFaceEquiv U (markedTransportSystem gen χ) := by
  classical
  let U := heytingBlockSystem F A₀ encode obs decode
  let setAt : ℕ → Set W := fun k =>
    stepWord (heytingModSystem F A₀) (List.replicate k (encode l)).flatten A₀
  have hst_eq : ∀ k : ℕ, stepWord U (List.replicate k l) U.init = setAt k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hrep : (List.replicate (k + 1) l : List (transportFace L A).Q) =
          (List.replicate k l : List (transportFace L A).Q) ++ ([l] : List (transportFace L A).Q) :=
        List.replicate_succ'
      change stepWord U (List.replicate (k + 1) l : List (transportFace L A).Q) U.init = setAt (k + 1)
      rw [hrep, stepWord_append, ih]
      exact (stepWord_replicate_flatten (heytingModSystem F A₀) (encode l) k A₀).symm
  let cnt : ℕ → ℕ := fun k => (Finset.univ.filter fun i : Fin m => obs i ∈ setAt k).card
  have hcnt_le_m : ∀ k, cnt k ≤ m := fun k =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hcnt_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → cnt a ≤ cnt b := by
    intro a b ha hab
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact heyting_block_iter_mono F A₀ (henc l) ha hab hi
  have hcnt_lt : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      wordTestShadow U l (List.replicate a l) ≠ wordTestShadow U l (List.replicate b l) →
      cnt a < cnt b := by
    intro a b ha hab hne_sh
    have hex : ∃ i : Fin m, obs i ∉ setAt a ∧ obs i ∈ setAt b := by
      by_contra hall
      push Not at hall
      apply hne_sh
      rw [wordTestShadow_eq_stepWord, wordTestShadow_eq_stepWord]
      change (U.step (stepWord U (List.replicate a l) U.init) l).2 =
        (U.step (stepWord U (List.replicate b l) U.init) l).2
      rw [hst_eq a, hst_eq b]
      change decode (fun i => decide (obs i ∈ setAt a)) = decode (fun i => decide (obs i ∈ setAt b))
      congr 1
      funext i
      rw [decide_eq_decide]
      exact ⟨fun h => heyting_block_iter_mono F A₀ (henc l) ha hab h,
        fun h => by by_contra hna; exact hall i hna h⟩
    obtain ⟨i, hna, hnb⟩ := hex
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnb⟩, ?_⟩
      simp [hna]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact heyting_block_iter_mono F A₀ (henc l) ha hab hj
  -- Eventual stabilization via maximum of `cnt k` over `k ≥ 1` (bounded by `m`).
  have hstab : ∃ N : ℕ, 1 ≤ N ∧ ∀ k, N ≤ k →
      wordTestShadow U l (List.replicate k l) = wordTestShadow U l (List.replicate N l) := by
    have hmax_ex : ∃ r : ℕ, ∃ k ≥ 1, m - cnt k = r := ⟨m - cnt 1, 1, le_rfl, rfl⟩
    let r0 := Nat.find hmax_ex
    obtain ⟨N, hN1, hN⟩ := Nat.find_spec hmax_ex
    refine ⟨N, hN1, fun k hk => ?_⟩
    by_contra hne_sh
    have hlt := hcnt_lt hN1 hk (Ne.symm hne_sh)
    have hle_m := hcnt_le_m k
    have hmin : r0 ≤ m - cnt k := Nat.find_min' hmax_ex ⟨k, le_trans hN1 hk, rfl⟩
    omega
  -- Pigeonhole on `j = 1, ..., m + 1`.
  let d := orderOf (gen l)
  have hd_ge2 : 2 ≤ d := by
    have hpos : 0 < d := orderOf_pos (gen l)
    have hne1 : d ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
    omega
  have hex_same : ∃ j, 1 ≤ j ∧ j ≤ m + 1 ∧
      wordTestShadow U l (List.replicate (d * j) l) =
        wordTestShadow U l (List.replicate (d * j + 1) l) := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ r : ℕ, r ≤ m + 1 → r ≤ cnt (d * (r + 1)) := by
      intro r
      induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
        intro hr
        have h1 : 1 ≤ d * (r + 1) := by nlinarith
        have hstep_ne := hno (r + 1) (Nat.succ_pos r) hr
        have hlt1 : cnt (d * (r + 1)) < cnt (d * (r + 1) + 1) :=
          hcnt_lt h1 (Nat.le_succ _) hstep_ne
        have hle2 : cnt (d * (r + 1) + 1) ≤ cnt (d * (r + 1 + 1)) :=
          hcnt_mono (by omega) (by rw [mul_add, mul_add]; nlinarith)
        have hprev := ih (by omega)
        omega
    have hcontra := hgrow (m + 1) le_rfl
    have hle := hcnt_le_m (d * (m + 1 + 1))
    omega
  obtain ⟨j, _, hjm, hsame⟩ := hex_same
  obtain ⟨⟨t, w, ht, hlen, htr⟩, hnotEq⟩ :=
    distinguish_of_repeated_equal_shadow U gen χ l hne j hsame
  refine ⟨hstab, ⟨t, w, le_trans ht ?_, hlen, htr⟩, hnotEq⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left d hjm) 1

/-! ### 8. Obstruction #3: `Holes.Mutual` with Genuine Evolving Room Exchange -/

/-- Preserved static-room equivalence (`FullFaceEquiv`). -/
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

/-- Preserved ordinal separation (`Observer.exact_tower` vs. `Mutual.exists_firstFails_mutual`). -/
theorem mutual_trivial_holonomy_and_ordinal_jump :
    (∀ (α : Ordinal.{0}) (s : Bool),
      FullFaceEquiv (mutualRoomSystem α false) (mutualRoomSystem α true) ∧
      FullFaceEquiv (mutualRoomSystem α s) (selfRoomSystem α)) ∧
    (∀ k : ℕ, Observer.Exact (Observer.tower k) (Ordinal.omega0 * k)) ∧
    (∀ (s : Bool) (γ : Ordinal.{0}), γ < Ordinal.omega0 ^ Ordinal.omega0 →
      ∃ φ : Mutual.Sn, (∀ β, β < γ → Mutual.HM s β Mutual.rho0 φ) ∧
        ¬ Mutual.HM s γ Mutual.rho0 φ) :=
  ⟨mutualRoom_fullFaceEquiv, Observer.exact_tower, Mutual.exists_firstFails_mutual⟩

/-- **Invisibility of evolving room exchange (`Holes.Mutual` with `.flip` reset)**:
tracking the active room `s : Bool` and assignment `ρ` with `.flip` flipping `s ↦ !s`
and resetting `ρ ↦ Mutual.rho0` is `FullFaceEquiv` to the roomless `selfEvolvingSystem α`
across all adaptive native tests on `mutualFlipFace`. -/
theorem mutualEvolving_fullFaceEquiv_selfEvolving (α : Ordinal.{0}) :
    FullFaceEquiv (mutualEvolvingSystem α) (selfEvolvingSystem α) :=
  faceEquiv_of_bisim
    { rel := fun st ρ => st.2 = ρ
      init_rel := rfl
      shadow_eq := fun {st ρ} h q => by
        change Mutual.HM st.1 α st.2 q.2.2 = Mutual.HS α ρ q.2.2
        rw [h]
        exact propext (Mutual.holds_mutual_iff α st.1 ρ q.2.2)
      step_rel := fun {st ρ} h q => by
        rcases q with ⟨b, upd, φ⟩
        cases b with
        | true => rfl
        | false =>
          cases upd with
          | none => exact h
          | some p => exact congrArg (fun r => Function.update r p.1 p.2) h }

/-- **Obstruction for `Holes.Mutual` evolving-room block adapters**:
every word leaves the assignment at `Mutual.rho0` and the room bit invisible, so
`mutualBlockSystem` outputs a constant shadow and is distinguished by tick `1`
from every nontrivial finite generated `(Γ, gen, χ)`. -/
theorem mutualBlock_obstruction {L A Γ : Type} {m : ℕ} [Group Γ] [Finite Γ] [CommGroup A]
    (α : Ordinal.{0}) (encode : L → List Bool) (obs : Fin m → Mutual.Sn)
    (decode : (Fin m → Bool) → Bool × A)
    (gen : L → Γ) (χ : Γ →* A) (l : L) (hne : gen l ≠ 1) :
    let U := mutualBlockSystem (L := L) (A := A) α encode obs decode
    (∀ w : List L, wordTestShadow U l w =
      decode (fun i => by classical exact decide (Mutual.HS α Mutual.rho0 (obs i)))) ∧
    (∃ (t : ℕ) (w : List L),
      t ≤ 1 ∧ w.length = t ∧
      transcript (testWordClock l w) U t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t) ∧
    ¬ FullFaceEquiv U (markedTransportSystem gen χ) := by
  let U := mutualBlockSystem (L := L) (A := A) α encode obs decode
  have hrho : ∀ (bs : List Bool) (st : Bool × (ℕ → Mutual.Sn)),
      st.2 = Mutual.rho0 →
      (stepWord (mutualEvolvingSystem α) (bs.map fun b => (b, none, Mutual.Sn.bot)) st).2 =
        Mutual.rho0 := by
    intro bs
    induction bs with
    | nil => intro st h; exact h
    | cons b rest ih =>
      intro st h
      apply ih
      cases b with
      | true => rfl
      | false => exact h
  have hst_rho : ∀ w : List L, (stepWord U w U.init).2 = Mutual.rho0 := by
    intro w
    have hgen : ∀ (u : List L) (st : Bool × (ℕ → Mutual.Sn)), st.2 = Mutual.rho0 →
        (stepWord U u st).2 = Mutual.rho0 := by
      intro u
      induction u with
      | nil => intro _ h; exact h
      | cons a rest ih =>
        intro st h
        exact ih _ (hrho (encode a) st h)
    exact hgen w U.init rfl
  have hconst : ∀ w : List L, wordTestShadow U l w =
      decode (fun i => by classical exact decide (Mutual.HS α Mutual.rho0 (obs i))) := by
    intro w
    rw [wordTestShadow_eq_stepWord]
    change decode (fun i => by classical exact decide (Mutual.HM (stepWord U w U.init).1 α
      (stepWord U w U.init).2 (obs i))) = _
    congr 1
    funext i
    rw [hst_rho w]
    classical
    simp only [decide_eq_decide]
    exact Mutual.holds_mutual_iff α (stepWord U w U.init).1 Mutual.rho0 (obs i)
  have hsame : wordTestShadow U l [] = wordTestShadow U l [l] := by
    rw [hconst [], hconst [l]]
  have hdiffG : wordTestShadow (markedTransportSystem gen χ) l [] ≠
      wordTestShadow (markedTransportSystem gen χ) l [l] := by
    rw [wordTestShadow_markedTransport, wordTestShadow_markedTransport]
    intro heq
    have hbit := congrArg Prod.fst heq
    classical
    simp only [wordProd, List.map_nil, List.prod_nil, decide_true, List.map_cons,
      List.prod_cons, mul_one] at hbit
    exact hne (of_decide_eq_true hbit.symm)
  have hex : ∃ (t : ℕ) (w : List L),
      t ≤ 1 ∧ w.length = t ∧
      transcript (testWordClock l w) U t ≠
        transcript (testWordClock l w) (markedTransportSystem gen χ) t := by
    by_cases h0 : wordTestShadow U l [] = wordTestShadow (markedTransportSystem gen χ) l []
    · refine ⟨1, [l], le_rfl, rfl, fun heq => hdiffG (h0.symm.trans (hsame.trans (congrArg Prod.snd heq)))⟩
    · refine ⟨0, [], Nat.zero_le 1, rfl, fun heq => h0 (congrArg Prod.snd heq)⟩
  refine ⟨hconst, hex, fun heq => ?_⟩
  obtain ⟨t, w, -, rfl, hne_tr⟩ := hex
  exact hne_tr (heq _ (testWordClock l w) trivial w.length)

/-! ### 9. Positive Realization: Countable Two-Clock Tape `MGSys` & Single-Clock Counter -/

/-- Exact write-once tape invariant for a single bit pulse `bitMask bit` under native `mgsysStep`. -/
theorem tapeEncodes_step {m : ℕ} (G : MGSys (ℕ ⊕ Fin m) Bool)
    (hG : ∀ (n : ℕ) (boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool), G.f (.inl n) boxes = tapeF boxes n)
    {boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool} {bits : List Bool}
    (h : TapeEncodes boxes bits) (bit : Bool) :
    TapeEncodes (mgsysStep G (bitMask bit) boxes) (bits ++ [bit]) := by
  have hfresh_lt : ∀ i, i < bits.length → tapeIsFresh boxes i = false := by
    intro i hi
    obtain ⟨h0, _⟩ := h.1 i hi
    unfold tapeIsFresh
    cases hb : bits.get ⟨i, hi⟩ with
    | false => rw [hb] at h0; simp [h0]
    | true => rw [hb] at h0; simp [h0]
  have hfresh_ge : ∀ j, bits.length ≤ j → tapeIsFresh boxes j = true := by
    intro j hj
    obtain ⟨h0, h1⟩ := h.2 j hj
    simp [tapeIsFresh, h0, h1]
  constructor
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < bits.length
    · have hget : (bits ++ [bit]).get ⟨i, by rw [List.length_append, List.length_singleton]; exact hi⟩ =
          bits.get ⟨i, hlt⟩ := by
        simp [List.getElem_append_left hlt]
      rw [hget]
      have hf : G.f (.inl i) boxes = true := by
        rw [hG, tapeF, hfresh_lt i hlt]; rfl
      obtain ⟨h0, h1⟩ := h.1 i hlt
      rw [List.get_eq_getElem] at h0 h1
      constructor
      · simp [mgsysStep, hf, h0]
      · simp [mgsysStep, hf, h1]
    · have heq : i = bits.length := by omega
      subst heq
      have hget : (bits ++ [bit]).get
          ⟨bits.length, by rw [List.length_append, List.length_singleton]; exact hi⟩ = bit := by
        simp
      rw [hget]
      have hf : G.f (.inl bits.length) boxes = false := by
        rw [hG, tapeF, hfresh_ge bits.length le_rfl]
        cases hlen : bits.length with
        | zero => rfl
        | succ k =>
          have hprev : tapeIsFresh boxes k = false := hfresh_lt k (by omega)
          simp [hprev]
      obtain ⟨h0, h1⟩ := h.2 bits.length le_rfl
      constructor
      · cases bit <;> simp [mgsysStep, bitMask, hf, h0, h1]
      · cases bit <;> simp [mgsysStep, bitMask, hf, h0, h1]
  · intro j hj
    rw [List.length_append, List.length_singleton] at hj
    have hj_pos : j ≠ 0 := by omega
    have hj_prev : bits.length ≤ j - 1 := by omega
    have hf : G.f (.inl j) boxes = true := by
      rw [hG, tapeF, hfresh_ge j (by omega), hfresh_ge (j - 1) hj_prev]
      simp [hj_pos]
    obtain ⟨h0, h1⟩ := h.2 j (by omega)
    constructor <;> simp [mgsysStep, hf, h0, h1]

theorem tapeEncodes_init {m : ℕ} :
    TapeEncodes (m := m) (fun _ _ _ => true) [] :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => ⟨rfl, rfl⟩⟩

theorem tapeEncodes_stepWord {m : ℕ} (G : MGSys (ℕ ⊕ Fin m) Bool)
    (hG : ∀ (n : ℕ) (boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool), G.f (.inl n) boxes = tapeF boxes n)
    {boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool} {bits : List Bool}
    (h : TapeEncodes boxes bits) (bs : List Bool) :
    TapeEncodes (stepWord (mgsysFaceSystem G) (bs.map bitMask) boxes) (bits ++ bs) := by
  induction bs generalizing boxes bits with
  | nil =>
    rw [List.append_nil]
    exact h
  | cons b rest ih =>
    have hstep := tapeEncodes_step G hG h b
    have hih := ih hstep
    rw [List.append_assoc, List.singleton_append] at hih
    exact hih

theorem tapeEncodes_unique {m : ℕ} {boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool}
    {b₁ b₂ : List Bool} (h₁ : TapeEncodes boxes b₁) (h₂ : TapeEncodes boxes b₂) :
    b₁ = b₂ := by
  have hlen : b₁.length = b₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hf, _⟩ := h₂.1 b₁.length hlt
      obtain ⟨ht0, ht1⟩ := h₁.2 b₁.length le_rfl
      cases hval : b₂.get ⟨b₁.length, hlt⟩ <;> rw [hval] at hf <;> simp_all
    · obtain ⟨hf, _⟩ := h₁.1 b₂.length hgt
      obtain ⟨ht0, ht1⟩ := h₂.2 b₂.length le_rfl
      cases hval : b₁.get ⟨b₂.length, hgt⟩ <;> rw [hval] at hf <;> simp_all
  apply List.ext_getElem hlen
  intro i hi1 hi2
  obtain ⟨h1f, h1t⟩ := h₁.1 i hi1
  obtain ⟨h2f, _⟩ := h₂.1 i hi2
  cases hb1 : b₁[i] <;> cases hb2 : b₂[i]
  · rfl
  · simp only [List.get_eq_getElem, hb1, Bool.not_false] at h1f h1t
    simp only [List.get_eq_getElem, hb2] at h2f
    rw [h1t] at h2f; cases h2f
  · simp only [List.get_eq_getElem, hb1, Bool.not_true] at h1f h1t
    simp only [List.get_eq_getElem, hb2] at h2f
    rw [h1t] at h2f; cases h2f
  · rfl

theorem readTapeBits_of_tapeEncodes {m : ℕ} {boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool}
    {bits : List Bool} (h : TapeEncodes boxes bits) :
    readTapeBits boxes = bits := by
  unfold readTapeBits
  classical
  have hex : ∃ bs : List Bool, TapeEncodes boxes bs := ⟨bits, h⟩
  rw [dite_eq_left hex]
  exact tapeEncodes_unique (Classical.choose_spec hex) h

/-- Concrete `101100` write-once tape probe directly from `tapeEncodes_stepWord`:
the first seven `(box false, box true)` pairs are `TF, FT, TF, TF, FT, FT, TT`. -/
theorem tape_probe_101100 {m : ℕ} (G : MGSys (ℕ ⊕ Fin m) Bool)
    (hG : ∀ (n : ℕ) (boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool), G.f (.inl n) boxes = tapeF boxes n) :
    let bits : List Bool := [true, false, true, true, false, false]
    let st := stepWord (mgsysFaceSystem G) (bits.map bitMask) (fun _ _ _ => true)
    (List.range 7).map (fun n => (st (.inl n) false false, st (.inl n) true false)) =
      [(true, false), (false, true), (true, false), (true, false),
       (false, true), (false, true), (true, true)] := by
  have h := tapeEncodes_stepWord G hG (tapeEncodes_init (m := m))
    [true, false, true, true, false, false]
  simp only [List.nil_append] at h
  have h0 := h.1 0 (by decide)
  have h1 := h.1 1 (by decide)
  have h2 := h.1 2 (by decide)
  have h3 := h.1 3 (by decide)
  have h4 := h.1 4 (by decide)
  have h5 := h.1 5 (by decide)
  have h6 := h.2 6 (by decide)
  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
    Bool.not_true, Bool.not_false] at h0 h1 h2 h3 h4 h5
  simp [List.range_succ, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2]

private lemma decodeNatBits_encodeNatBits :
    ∀ (w n : ℕ), decodeNatBits (encodeNatBits w n) = n % 2 ^ w := by
  intro w
  induction w with
  | zero => intro n; simp [encodeNatBits, decodeNatBits, Nat.mod_one]
  | succ w ih =>
    intro n
    have hrange : List.range (w + 1) = 0 :: (List.range w).map Nat.succ := by
      rw [List.range_succ_eq_map]
    rw [encodeNatBits, hrange, List.map_cons, List.map_map, decodeNatBits]
    have hmap : (List.range w).map ((fun j => n.testBit j) ∘ Nat.succ) =
        encodeNatBits w (n / 2) := by
      unfold encodeNatBits
      apply List.map_congr_left
      intro j _
      exact Nat.testBit_succ n j
    rw [hmap, ih (n / 2)]
    have h0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      cases hmod : n % 2 == 1 with
      | true =>
        have : n % 2 = 1 := by simpa using hmod
        simp [this]
      | false =>
        have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
        have hne : n % 2 ≠ 1 := by simpa using hmod
        have : n % 2 = 0 := by omega
        simp [this]
    rw [h0, pow_succ']
    have hdiv := Nat.mod_mul_right_div_self n 2 (2 ^ w)
    have hdm := Nat.div_add_mod (n % (2 * 2 ^ w)) 2
    have hm2 : (n % (2 * 2 ^ w)) % 2 = n % 2 := Nat.mod_mul_right_mod n 2 (2 ^ w)
    omega

private lemma lt_two_pow_bitWidth (α : Type) [Fintype α] :
    Fintype.card α < 2 ^ bitWidth α := by
  unfold bitWidth
  have hle : Fintype.card α ≤ 2 ^ Nat.clog 2 (Fintype.card α) :=
    Nat.le_pow_clog (by norm_num) (Fintype.card α)
  have hpos : 0 < 2 ^ Nat.clog 2 (Fintype.card α) := pow_pos (by norm_num) _
  rw [pow_succ]
  omega

private lemma chunkBits_flatten_fixed (w : ℕ) (hw : 0 < w) :
    ∀ chunks : List (List Bool), (∀ c ∈ chunks, c.length = w) →
      chunkBits w hw chunks.flatten = chunks := by
  intro chunks hlen
  induction chunks with
  | nil => simp [chunkBits]
  | cons c rest ih =>
    have hc_len : c.length = w := hlen c (by simp)
    cases c with
    | nil => simp at hc_len; omega
    | cons b c' =>
      rw [List.flatten_cons, List.cons_append, chunkBits]
      have htake : ((b :: c') ++ rest.flatten).take w = b :: c' := by
        rw [List.take_left' hc_len]
      have hdrop : ((b :: c') ++ rest.flatten).drop w = rest.flatten := by
        rw [List.drop_left' hc_len]
      change ((b :: c') ++ rest.flatten).take w ::
        chunkBits w hw (((b :: c') ++ rest.flatten).drop w) = (b :: c') :: rest
      rw [htake, hdrop, ih fun x hx => hlen x (by simp [hx])]

private lemma decodeLabelChunk_tapeLabelBits {L : Type} [Fintype L] (l : L) :
    decodeLabelChunk (tapeLabelBits l) = some l := by
  unfold decodeLabelChunk tapeLabelBits
  rw [decodeNatBits_encodeNatBits]
  have hlt : ((Fintype.equivFin L) l).val < 2 ^ bitWidth L :=
    lt_trans ((Fintype.equivFin L) l).isLt (lt_two_pow_bitWidth L)
  rw [Nat.mod_eq_of_lt hlt, dite_eq_left ((Fintype.equivFin L) l).isLt]
  simp

private lemma decodeTapeLabels_flatten {L : Type} [Fintype L] (w : List L) :
    decodeTapeLabels (L := L) ((w.map tapeLabelBits).flatten) = w := by
  unfold decodeTapeLabels
  rw [chunkBits_flatten_fixed (bitWidth L) (Nat.succ_pos _) (w.map tapeLabelBits)]
  · induction w with
    | nil => rfl
    | cons l rest ih =>
      simp [decodeLabelChunk_tapeLabelBits, ih]
  · intro c hc
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
    simp [tapeLabelBits, encodeNatBits]

private lemma tapeOutputDecode_readout {A : Type} [CommGroup A] [Fintype A]
    (rb : Bool) (a : A) :
    tapeOutputDecode A (fun i : Fin (1 + bitWidth A) =>
      if i.val = 0 then rb else ((Fintype.equivFin A a).val).testBit (i.val - 1)) = (rb, a) := by
  dsimp only [tapeOutputDecode]
  have hbits : ((List.range (bitWidth A)).map fun j =>
      if hj : j + 1 < 1 + bitWidth A then
        (if (⟨j + 1, hj⟩ : Fin (1 + bitWidth A)).val = 0 then rb
          else ((Fintype.equivFin A a).val).testBit ((⟨j + 1, hj⟩ : Fin (1 + bitWidth A)).val - 1))
      else false) = encodeNatBits (bitWidth A) ((Fintype.equivFin A a).val) := by
    unfold encodeNatBits
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hj' : j + 1 < 1 + bitWidth A := by omega
    simp [hj']
  have hlt : ((Fintype.equivFin A a).val) < 2 ^ bitWidth A :=
    lt_trans (Fintype.equivFin A a).isLt (lt_two_pow_bitWidth A)
  refine Prod.ext (by simp) ?_
  dsimp only
  rw [hbits, decodeNatBits_encodeNatBits, Nat.mod_eq_of_lt hlt,
    dite_eq_left (Fintype.equivFin A a).isLt]
  simp

/-- **Positive Realization Theorem (Unbounded Countable Two-Clock Untwisted `MGSys`)**:
for *every* finite label alphabet `L`, finite abelian character target `A`, and marked
group `(Γ, gen, χ)`, the countable two-clock untwisted `MGSys` `tapeBlockSystem gen χ`
(using unbounded fresh tape sites `ℕ`, fixed-width nonempty binary label codes, and
`1 + bitWidth A` nonlocal output vertices `Sum.inr`) is `FullFaceEquiv` to
`markedTransportSystem gen χ` on `transportFace L A`. -/
theorem tapeBlockSystem_fullFaceEquiv {L A Γ : Type} [Fintype L]
    [Group Γ] [CommGroup A] [Fintype A]
    (gen : L → Γ) (χ : Γ →* A) :
    (∀ l : L, tapeLabelEncode l ≠ []) ∧
    FullFaceEquiv (tapeBlockSystem gen χ) (markedTransportSystem gen χ) := by
  have hne : ∀ l : L, tapeLabelEncode l ≠ [] := fun l => by
    intro h
    have hlen := congrArg List.length h
    simp [tapeLabelEncode, tapeLabelBits, encodeNatBits, bitWidth] at hlen
  refine ⟨hne, faceEquiv_of_bisim
    { rel := fun boxes (g : Γ) =>
        ∃ w : List L, TapeEncodes boxes ((w.map tapeLabelBits).flatten) ∧ wordProd gen w = g
      init_rel := ⟨[], tapeEncodes_init, rfl⟩
      shadow_eq := fun {boxes} {g : Γ} h _ => by
        obtain ⟨w, htape, hprod⟩ := h
        have hread : readTapeBits boxes = (w.map tapeLabelBits).flatten :=
          readTapeBits_of_tapeEncodes htape
        have hdec : decodeTapeLabels (L := L) (readTapeBits boxes) = w := by
          rw [hread]
          exact decodeTapeLabels_flatten w
        change tapeOutputDecode A (fun i => (tapeGroupMGSys gen χ).f (.inr i) boxes) =
          (by classical exact decide (g = 1), χ g)
        have hfun : (fun i : Fin (1 + bitWidth A) => (tapeGroupMGSys gen χ).f (.inr i) boxes) =
            (fun i => if i.val = 0 then (by classical exact decide (g = 1))
              else ((Fintype.equivFin A (χ g)).val).testBit (i.val - 1)) := by
          funext i
          dsimp only [tapeGroupMGSys]
          rw [hdec, hprod]
          split_ifs <;> rfl
        rw [hfun]
        exact tapeOutputDecode_readout _ (χ g)
      step_rel := fun {boxes} {g : Γ} h (l : L) => by
        obtain ⟨w, htape, hprod⟩ := h
        refine ⟨w ++ [l], ?_, ?_⟩
        · have hstep := tapeEncodes_stepWord (tapeGroupMGSys gen χ) (fun _ _ => rfl) htape (tapeLabelBits l)
          have hfl : ((w ++ [l]).map tapeLabelBits).flatten =
              (w.map tapeLabelBits).flatten ++ tapeLabelBits l := by simp
          rw [hfl]
          exact hstep
        · change wordProd gen (w ++ [l]) = g * gen l
          rw [wordProd_append, hprod]; simp [wordProd] }⟩

/-- **Instantiation for `TwistGamma384`**:
a countable 2-clock untwisted `MGSys` realizes `twist384TransportSys` on
`transportFace (Fin 5) (Multiplicative (ZMod 8))`, transferring the `Q₈` word relations,
exact Zarhin `4 / 6 / 6` fibers and validity locus, invalid Hall class `0`, and `(4, 8, 8)`. -/
theorem twist384_tapeBlock_realization :
    let U := tapeBlockSystem twist384Gen twistChi8
    (∀ l : Fin 5, tapeLabelEncode l ≠ []) ∧
    FullFaceEquiv U twist384TransportSys ∧
    (∀ x : V2 × V2, zarhinWordRead U x = zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x) ∧
    (∀ x : V2 × V2, Valid twistChi8 2 (compSub384 x) ↔ zarhinWordRead U x = zarhinVal1 1 0 0) ∧
    zarhinWordRead U 0 ≠ zarhinVal1 1 0 0 := by
  obtain ⟨hne, heq⟩ := tapeBlockSystem_fullFaceEquiv twist384Gen twistChi8
  obtain ⟨hread, hval, -, hhall⟩ := twist384_word_tests_recover_zarhin.2 _ heq
  exact ⟨hne, heq, hread, hval, hhall⟩

/-- **Instantiation for `SL(2,3) ∘ C₁₆`**:
a countable 2-clock untwisted `MGSys` realizes `sl23TransportSys` on
`transportFace (Fin 3) (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))`. -/
theorem sl23_tapeBlock_realization :
    (∀ l : Fin 3, tapeLabelEncode l ≠ []) ∧
    FullFaceEquiv (tapeBlockSystem sl23Gen Pege.Central.chi) sl23TransportSys :=
  tapeBlockSystem_fullFaceEquiv sl23Gen Pege.Central.chi

/-- **Non-vacuity of the Single-Clock Abelian Wall on Infinite Bulks**:
`unaryCycleBlockSystem N` (`C = Unit`, `V = ℕ ⊕ Fin (1 + bitWidth C_N)`) realizes the
cyclic group `C_N = Multiplicative (ZMod N)` with generator `ofAdd 1` and identity
character on `transportFace Unit (Multiplicative (ZMod N))`. -/
theorem unaryCycleBlockSystem_fullFaceEquiv (N : ℕ) [NeZero N] :
    FullFaceEquiv (unaryCycleBlockSystem N)
      (markedTransportSystem (fun _ : Unit => Multiplicative.ofAdd (1 : ZMod N))
        (MonoidHom.id (Multiplicative (ZMod N)))) := by
  have hunary_step : ∀ {boxes : (ℕ ⊕ Fin (1 + bitWidth (Multiplicative (ZMod N)))) → Unit → Bool → Bool}
      {t : ℕ}, UnaryEncodes boxes t →
      UnaryEncodes (mgsysStep (unaryCycleMGSys N) (fun _ => true) boxes) (t + 1) := by
    intro boxes t h
    constructor
    · intro i hi
      by_cases hlt : i < t
      · have h0 := h.1 i hlt
        simp [mgsysStep, h0]
      · have heq : i = t := by omega
        rw [heq]
        have hf : (unaryCycleMGSys N).f (.inl t) boxes = false := by
          change unaryF boxes t = false
          unfold unaryF unaryIsFresh
          rw [h.2 t le_rfl]
          cases ht : t with
          | zero => rfl
          | succ k =>
            have hp := h.1 k (by omega)
            simp [hp]
        simp [mgsysStep, hf, h.2 t le_rfl]
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      have hjp : t ≤ j - 1 := by omega
      have hf : (unaryCycleMGSys N).f (.inl j) boxes = true := by
        change unaryF boxes j = true
        unfold unaryF unaryIsFresh
        rw [h.2 j (by omega), h.2 (j - 1) hjp]
        simp [hj0]
      simp [mgsysStep, hf, h.2 j (by omega)]
  have hunary_unique : ∀ {boxes : (ℕ ⊕ Fin (1 + bitWidth (Multiplicative (ZMod N)))) → Unit → Bool → Bool}
      {t₁ t₂ : ℕ}, UnaryEncodes boxes t₁ → UnaryEncodes boxes t₂ → t₁ = t₂ := by
    intro boxes t₁ t₂ h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf := h2.1 t₁ hlt; have ht := h1.2 t₁ le_rfl; rw [ht] at hf; cases hf
    · have hf := h1.1 t₂ hgt; have ht := h2.2 t₂ le_rfl; rw [ht] at hf; cases hf
  have hread : ∀ {boxes : (ℕ ⊕ Fin (1 + bitWidth (Multiplicative (ZMod N)))) → Unit → Bool → Bool}
      {t : ℕ}, UnaryEncodes boxes t → readUnaryCount boxes = t := by
    intro boxes t h
    unfold readUnaryCount
    classical
    have hex : ∃ n, UnaryEncodes boxes n := ⟨t, h⟩
    rw [dite_eq_left hex]
    exact hunary_unique (Classical.choose_spec hex) h
  refine faceEquiv_of_bisim
    { rel := fun boxes (g : Multiplicative (ZMod N)) =>
        ∃ t : ℕ, UnaryEncodes boxes t ∧ Multiplicative.ofAdd (t : ZMod N) = g
      init_rel := ⟨0, ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩,
        by change Multiplicative.ofAdd ((0 : ℕ) : ZMod N) = (1 : Multiplicative (ZMod N)); simp⟩
      shadow_eq := fun {boxes} {g : Multiplicative (ZMod N)} h _ => by
        obtain ⟨t, ht, hg⟩ := h
        change tapeOutputDecode (Multiplicative (ZMod N))
          (fun i => (unaryCycleMGSys N).f (.inr i) boxes) =
          (@decide (g = 1) (Classical.propDecidable _), g)
        have hfun : (fun i : Fin (1 + bitWidth (Multiplicative (ZMod N))) =>
            (unaryCycleMGSys N).f (.inr i) boxes) =
            (fun i => if i.val = 0 then decide (g = 1)
              else ((Fintype.equivFin (Multiplicative (ZMod N)) g).val).testBit (i.val - 1)) := by
          funext i
          dsimp only [unaryCycleMGSys]
          rw [hread ht, hg]
        rw [hfun, tapeOutputDecode_readout]
        exact Prod.ext (by simp [decide_eq_decide]) rfl
      step_rel := fun {boxes} {g : Multiplicative (ZMod N)} h _ => by
        obtain ⟨t, ht, hg⟩ := h
        refine ⟨t + 1, hunary_step ht, ?_⟩
        change Multiplicative.ofAdd ((t + 1 : ℕ) : ZMod N) = g * Multiplicative.ofAdd (1 : ZMod N)
        rw [Nat.cast_add, Nat.cast_one, ofAdd_add, hg] }

/-! ### 10. Explicit Named-Target Obstruction Corollaries (`TwistGamma384` & `SL(2,3) ∘ C₁₆`) -/

private lemma twist384Gen_zero_ne_one : twist384Gen 0 ≠ 1 := by decide

private lemma sl23Gen_zero_ne_one : sl23Gen 0 ≠ 1 := by
  intro h
  have hmem := (QuotientGroup.eq_one_iff _).mp h
  rcases Pege.Central.mem_zpowers_c hmem with h1 | hc
  · have := congrArg Prod.fst h1; revert this; decide +kernel
  · have := congrArg Prod.snd hc; revert this; decide +kernel

/-- Explicit finite distinguishing `wordClock` protocols against **both** `twist384TransportSys`
and `sl23TransportSys` for every finite-support `MGSys`, every arbitrary `HFrame`, and
every `Holes.Mutual` evolving-room adapter. -/
theorem named_target_obstructions :
    -- 1. Finite-support (including finite) MGSys cannot realize TwistGamma384 or SL(2,3) ∘ C₁₆
    (∀ (V C : Type) (m : ℕ) (G : MGSys V C) (obs : Fin m → V)
      (S : Fin m → Finset (V × C × Bool)), (∀ i, HasFiniteBoxSupport G (obs i) (S i)) →
      (∀ (encode : Fin 5 → List (C → Bool)) (decode : (Fin m → Bool) → Bool × Multiplicative (ZMod 8)),
        ¬ FullFaceEquiv (mgsysBlockSystem G encode obs decode) twist384TransportSys) ∧
      (∀ (encode : Fin 3 → List (C → Bool))
        (decode : (Fin m → Bool) → Bool × (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))),
        ¬ FullFaceEquiv (mgsysBlockSystem G encode obs decode) sl23TransportSys)) ∧
    -- 2. Arbitrary (finite or infinite) HFrame cannot realize TwistGamma384 or SL(2,3) ∘ C₁₆
    (∀ (W : Type) (m : ℕ) (F : HFrame W) (A₀ : Set W) (obs : Fin m → W),
      (∀ (encode : Fin 5 → List Bool), (∀ l, encode l ≠ []) →
        ∀ (decode : (Fin m → Bool) → Bool × Multiplicative (ZMod 8)),
        ¬ FullFaceEquiv (heytingBlockSystem F A₀ encode obs decode) twist384TransportSys) ∧
      (∀ (encode : Fin 3 → List Bool), (∀ l, encode l ≠ []) →
        ∀ (decode : (Fin m → Bool) → Bool × (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))),
        ¬ FullFaceEquiv (heytingBlockSystem F A₀ encode obs decode) sl23TransportSys)) ∧
    -- 3. Holes.Mutual evolving-room exchange cannot realize TwistGamma384 or SL(2,3) ∘ C₁₆
    (∀ (α : Ordinal.{0}) (m : ℕ) (obs : Fin m → Mutual.Sn),
      (∀ (encode : Fin 5 → List Bool) (decode : (Fin m → Bool) → Bool × Multiplicative (ZMod 8)),
        ¬ FullFaceEquiv (mutualBlockSystem α encode obs decode) twist384TransportSys) ∧
      (∀ (encode : Fin 3 → List Bool)
        (decode : (Fin m → Bool) → Bool × (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))),
        ¬ FullFaceEquiv (mutualBlockSystem α encode obs decode) sl23TransportSys)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V C m G obs S hsupp
    exact ⟨fun encode decode =>
        (mgsysBlock_finiteSupport_obstruction G encode obs decode S hsupp
          twist384Gen twistChi8 0 twist384Gen_zero_ne_one).2.2,
      fun encode decode =>
        (mgsysBlock_finiteSupport_obstruction G encode obs decode S hsupp
          sl23Gen Pege.Central.chi 0 sl23Gen_zero_ne_one).2.2⟩
  · intro W m F A₀ obs
    exact ⟨fun encode henc decode =>
        (heytingBlock_arbitrary_obstruction F A₀ encode obs decode henc
          twist384Gen twistChi8 0 twist384Gen_zero_ne_one).2.2,
      fun encode henc decode =>
        (heytingBlock_arbitrary_obstruction F A₀ encode obs decode henc
          sl23Gen Pege.Central.chi 0 sl23Gen_zero_ne_one).2.2⟩
  · intro α m obs
    exact ⟨fun encode decode =>
        (mutualBlock_obstruction α encode obs decode
          twist384Gen twistChi8 0 twist384Gen_zero_ne_one).2.2,
      fun encode decode =>
        (mutualBlock_obstruction α encode obs decode
          sl23Gen Pege.Central.chi 0 sl23Gen_zero_ne_one).2.2⟩

end Synora.CliffA
