module

public import Synora.ClockCatalysisDefs
public import Synora.Face

/-!
# Clock-Dilation Catalysis, Live Feedback Starvation Lifting, and `recipSys` Controls

Formalizes the clock-dilation catalyst currency (`docs/proposal.md` §3.2) directly
through `Synora`'s interactive face `R₀(M) ⇌ F ⇌ U`:

1. **Silent-clock reindexing invariance (`reindexed_silent_clock_faceEquiv`,
   `mutual_starvation_reindexing_invariant`):**
   for every single-clock system `S : MSys V E Unit`, permanently silent clock `W`, and
   reindexing `f : ℕ → ℕ`, the reindexed clock `W ∘ f` stays permanently silent, leaves
   `S` frozen at snapshot `S.valBase 0`, and induces `FullFaceEquiv` on `msysFace V`.
   In particular, reindexing the starved endogenous clock of `(goedel1Sys, goedel1Sys)`
   never lifts starvation.
2. **Exact tick-supply pricing for lifting endogenous starvation on `feedbackLoopFace`
   (`delayLoop_sharp_tick_price`, `goedelLoop_sharp_tick_price`):**
   - For every `k : ℕ`, `delayChainSys k` paired with `goedel1Sys` has solo and one-way
     limits `true`, starves completely under zero external ticks (`silentSupplyProto`),
     **cannot** be lifted by *any* adaptive protocol `P` with *any* memory `M` supplying
     fewer than `k + 1` external ticks (`shadow P U n = (false, false)` for all `n`), and
     **is** permanently lifted by `pulseSupplyProto (k + 1)` (cost `k + 1`), reaching
     `shadow = (true, true)` for all `n ≥ k + 2` with zero external ticks after tick `k`.
   - At `k = 0` and on `(goedel1Sys, goedel1Sys)` itself, the exact sharp tick price is `1`.
3. **Periodic cycle clock-dilation thresholds (`Parallaxis.RepairPrice`), exact joint
   repair-and-lift price law (`asymCycle_joint_repair_and_lift_iff`), and equal-cap control
   (`asymCycle_equal_cap_control`):**
   - On `asymTwist` (`k = 5`, twists at `0, 1`), `price asymTwist 5 true = 1` and
     `price asymTwist 5 false = 4`: `D = 0` admits no perfect repair, `D = 1` repairs
     phase `true` while failing phase `false`, and `D = 4` repairs both phases;
     `period_floor` yields exact minimum odd-block period `4` at `n = 12`.
   - Routing `vertex0Clock` through `feedbackLoopFace` via `forwardCappedProto · (k + 1)`
     permanently lifts `delayLoopSys k` iff some prefix offers at least `k + 1` ticks
     (`delayLoop_forwardCapped_lifts_iff`), preserving the starvation obstruction for every
     adaptive protocol drawing from the source (`delayLoop_drawsFrom_below_starved`), with
     synchronous `k = 0` boundary case (`asymCycle_sync_boundary_k0`).
   - Exact joint price law (`asymCycle_joint_repair_and_lift_iff`): for every `k, D : ℕ` and
     phase `b : Bool`, repairing `asymCycleGraph` in phase `b` (`asymPhaseVal b`, equivalent
     to `Repair.Cycle.phase asymTwist b`) AND permanently lifting `delayLoopSys k` from
     `vertex0Clock` is possible—both over arbitrary fair 5-edge schedules with `Cap D` and
     arbitrary adaptive protocols drawing from `vertex0Clock`, and over 2-clock schedules on
     the explicit channel assignment `asymPhaseChan b` (`asymPhaseTrueChan` vs.
     `asymPhaseFalseChan`)—if and only if `D ≥ 1` (`b = true`) or `D ≥ k + 4` (`b = false`),
     recovering bare repair prices `1` and `4` at `k = 0`. `asymPhaseTrueChan` cannot realize
     phase `false` at any fair 2-clock schedule (`asymPhaseTrueChan_cannot_realize_false`).
   - Equal-cap control (`asymCycle_equal_cap_control`): `asymPhaseFalseClocks 0 5` and
     `asymPhaseFalseClocks 1 5` share identical least cap `5`, phase `false`, all five
     equations, and equal values for `n ≥ 5`, yet yield opposite permanent outcomes on
     `delayLoopSys 1` (`(false, false)` forever vs. `(true, true)` from tick `3` onward).
4. **Disturbance-bound test on `Parallaxis.recipSys` (`recipSys_disturbance_test`):**
   - `(fullClock, fullClock)` and `(fullClock, skipClock {0})` differ at a single tick
     (`n = 0` on clock `true`), are `FaceEquiv` on `VertexSubsetProtocols {0}` (identical
     autonomous output clock `skipClock {0}`), yet separate passively on `msysFace (Fin 3)`,
     permanently flip `limit 1 : true → false`, ignite `IsHole · fullClock 2`, and still
     stabilize by tick `2` — sharply contrasting with 1-clock systems, where `skipClock {0}`
     preserves every limit and every hole universally.
-/

@[expose] public section

namespace Synora.ClockCatalysis

open Parallaxis Parallaxis.MSys Parallaxis.Repair Parallaxis.Repair.Cycle

/-! ### Section 1: Faithfulness of `msysFace` and Silent-Clock Reindexing Invariance -/

theorem msysFace_run_snd {V E C : Type} [Fintype E] [DecidableEq V]
    (S : MSys V E C) (W : C → Clock) {M : Type} (P : Protocol (msysFace V) M) (n : ℕ) :
    (run P (msysFaceSystem S W) n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem readVertex_transcript {V E C : Type} [Fintype E] [DecidableEq V]
    (S : MSys V E C) (W : C → Clock) (v : V) (n : ℕ) :
    transcript (readVertex v) (msysFaceSystem S W) n = (v, S.val W n v) := by
  change (v, S.val W (run (readVertex v) (msysFaceSystem S W) n).2 v) = (v, S.val W n v)
  rw [msysFace_run_snd]

theorem msysFace_equiv_iff {V E₁ C₁ E₂ C₂ : Type}
    [Fintype E₁] [Fintype E₂] [DecidableEq V]
    (S₁ : MSys V E₁ C₁) (W₁ : C₁ → Clock) (S₂ : MSys V E₂ C₂) (W₂ : C₂ → Clock)
    (U : Set V) :
    FaceEquiv (VertexSubsetProtocols U) (msysFaceSystem S₁ W₁) (msysFaceSystem S₂ W₂) ↔
      ∀ n, ∀ v ∈ U, S₁.val W₁ n v = S₂.val W₂ n v := by
  constructor
  · intro h n v hv
    have ht := h Unit (readVertex v) (fun _ => hv) n
    rw [readVertex_transcript, readVertex_transcript] at ht
    exact congrArg Prod.snd ht
  · intro h M P hP n
    have hrun : ∀ k, (run P (msysFaceSystem S₁ W₁) k).1 =
        (run P (msysFaceSystem S₂ W₂) k).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change P.update (run P (msysFaceSystem S₁ W₁) k).1
            (S₁.val W₁ (run P (msysFaceSystem S₁ W₁) k).2
              (P.query (run P (msysFaceSystem S₁ W₁) k).1)) =
          P.update (run P (msysFaceSystem S₂ W₂) k).1
            (S₂.val W₂ (run P (msysFaceSystem S₂ W₂) k).2
              (P.query (run P (msysFaceSystem S₂ W₂) k).1))
        rw [msysFace_run_snd, msysFace_run_snd, ih, h k _ (hP _)]
    change (P.query (run P (msysFaceSystem S₁ W₁) n).1,
        S₁.val W₁ (run P (msysFaceSystem S₁ W₁) n).2
          (P.query (run P (msysFaceSystem S₁ W₁) n).1)) =
      (P.query (run P (msysFaceSystem S₂ W₂) n).1,
        S₂.val W₂ (run P (msysFaceSystem S₂ W₂) n).2
          (P.query (run P (msysFaceSystem S₂ W₂) n).1))
    rw [msysFace_run_snd, msysFace_run_snd, hrun n, h n _ (hP _)]

theorem ticks_eq_zero_of_silent {W : Clock} (hW : ∀ n, W n = false) (n : ℕ) :
    MSys.ticks W n = 0 := by
  unfold MSys.ticks
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _
  rw [hW m]
  exact Bool.false_ne_true

/-- **Silent-clock reindexing invariance:** for every single-clock system `S`, every
permanently silent clock `W`, and every reindexing `f : ℕ → ℕ`, the reindexed clock
`W ∘ f` stays permanently silent, freezes `S` at snapshot `S.valBase 0`, preserves
every limit, and is `FullFaceEquiv` to `W` on `msysFace V`. -/
theorem reindexed_silent_clock_faceEquiv {V E : Type} [Fintype E] [DecidableEq V]
    (S : MSys V E Unit) {W : Clock} (hW : ∀ n, W n = false) (f : ℕ → ℕ) :
    (∀ n, (W ∘ f) n = false) ∧
    (∀ n v, S.val (constClock (W ∘ f)) n v = S.valBase 0 v) ∧
    (∀ v, S.limit (constClock (W ∘ f)) v = S.valBase 0 v) ∧
    FullFaceEquiv (msysFaceSystem S (constClock (W ∘ f))) (msysFaceSystem S (constClock W)) := by
  have hWf : ∀ n, (W ∘ f) n = false := fun n => hW (f n)
  have hval_f : ∀ n v, S.val (constClock (W ∘ f)) n v = S.valBase 0 v := by
    intro n v
    change S.val1 (W ∘ f) n v = S.valBase 0 v
    rw [S.val_timeWarp, ticks_eq_zero_of_silent hWf n]
  have hval_W : ∀ n v, S.val (constClock W) n v = S.valBase 0 v := by
    intro n v
    change S.val1 W n v = S.valBase 0 v
    rw [S.val_timeWarp, ticks_eq_zero_of_silent hW n]
  have hlim : ∀ v, S.limit (constClock (W ∘ f)) v = S.valBase 0 v := by
    intro v
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex (constClock (W ∘ f)) v
    rw [← hN N le_rfl, hval_f N v]
  have hfe : FullFaceEquiv (msysFaceSystem S (constClock (W ∘ f)))
      (msysFaceSystem S (constClock W)) := by
    have hsub : FaceEquiv (VertexSubsetProtocols Set.univ)
        (msysFaceSystem S (constClock (W ∘ f))) (msysFaceSystem S (constClock W)) :=
      (msysFace_equiv_iff S (constClock (W ∘ f)) S (constClock W) Set.univ).mpr
        fun n v _ => (hval_f n v).trans (hval_W n v).symm
    exact fun M P _ n => hsub M P (fun _ => trivial) n
  exact ⟨hWf, hval_f, hlim, hfe⟩

/-- Reindexing the starved endogenous clock of `(goedel1Sys, goedel1Sys)` leaves it
permanently silent and leaves `goedel1Sys` frozen at `false`. -/
theorem mutual_starvation_reindexing_invariant (f : ℕ → ℕ) :
    let W := clockFromB goedel1Sys () goedel1Sys ()
    (∀ n, (W ∘ f) n = false) ∧
    goedel1Sys.limit (constClock (W ∘ f)) () = false ∧
    FullFaceEquiv (msysFaceSystem goedel1Sys (constClock (W ∘ f)))
      (msysFaceSystem goedel1Sys (constClock W)) := by
  have hW : ∀ n, clockFromB goedel1Sys () goedel1Sys () n = false :=
    fun n => (mutual_starvation_witness.2.2.2.1 n).2
  have h := reindexed_silent_clock_faceEquiv goedel1Sys hW f
  refine ⟨h.1, ?_, h.2.2.2⟩
  rw [h.2.2.1 ()]
  decide

/-! ### Section 2: Exact Tick-Supply Price for Lifting Endogenous Starvation -/

theorem silentSupply_run {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) (n : ℕ) :
    (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2 =
      mutualBoxes A outA B outB n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun e => (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.1 e &&
        (!(B.evalAt (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.2 outB || false) ||
          (A.evalAt (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.1 (A.tgt e) ^^ A.b e)),
      fun e => (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.2 e &&
        (!A.evalAt (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.1 outA ||
          (B.evalAt (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.2 (B.tgt e) ^^ B.b e))) =
      mutualBoxes A outA B outB (n + 1)
    rw [ih]
    simp only [Bool.or_false]
    rfl

theorem silentSupply_shadow {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) (n : ℕ) :
    shadow silentSupplyProto (assistedLoopSystem A outA B outB) n =
      (mutualValA A outA B outB n outA, mutualValB A outA B outB n outB) := by
  change (A.evalAt (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.1 outA,
      B.evalAt (run silentSupplyProto (assistedLoopSystem A outA B outB) n).2.2 outB) = _
  rw [silentSupply_run]
  rfl

theorem ticksSupplied_zero {M : Type} (P : Protocol feedbackLoopFace M)
    (U : FaceSystem feedbackLoopFace) :
    ticksSupplied P U 0 = 0 := by
  simp [ticksSupplied]

theorem ticksSupplied_succ {M : Type} (P : Protocol feedbackLoopFace M)
    (U : FaceSystem feedbackLoopFace) (n : ℕ) :
    ticksSupplied P U (n + 1) =
      ticksSupplied P U n + if (transcript P U n).1 = true then 1 else 0 := by
  unfold ticksSupplied
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, Finset.mem_range]
  · simp

theorem delayChainSys_evalAt (k : ℕ) (boxes : Fin (k + 1) → Bool) (v : Fin (k + 1)) :
    (delayChainSys k).evalAt boxes v = !boxes v := by
  unfold MSys.evalAt delayChainSys
  simp only [Bool.false_xor]
  cases hbv : boxes v <;> simp [hbv]

theorem delayChainSys_boxesAt_base (k t : ℕ) (e : Fin (k + 1)) :
    (delayChainSys k).boxesAt (constClock fullClock) t e = decide (t ≤ e.val) := by
  induction t generalizing e with
  | zero => simp [MSys.boxesAt]
  | succ t ih =>
    dsimp only [MSys.boxesAt, constClock, fullClock]
    rw [ih e, delayChainSys_evalAt, ih ((delayChainSys k).tgt e)]
    change (decide (t ≤ e.val) && (!true || ((!decide (t ≤ e.val - 1)) ^^ decide (e.val ≠ 0)))) =
      decide (t + 1 ≤ e.val)
    by_cases he : e.val = 0
    · by_cases ht : t = 0 <;> simp [he, ht]
    · by_cases hle : t + 1 ≤ e.val
      · have h1 : t ≤ e.val := by omega
        have h2 : t ≤ e.val - 1 := by omega
        simp [he, hle, h1, h2]
      · by_cases h1 : t ≤ e.val
        · have h2 : ¬ (t ≤ e.val - 1) := by omega
          simp [he, hle, h1, h2]
        · simp [he, hle, h1]

theorem delayChainSys_valBase (k t : ℕ) (v : Fin (k + 1)) :
    (delayChainSys k).valBase t v = decide (v.val + 1 ≤ t) := by
  change (delayChainSys k).evalAt ((delayChainSys k).boxesAt (constClock fullClock) t) v = _
  rw [delayChainSys_evalAt, delayChainSys_boxesAt_base]
  by_cases h : v.val + 1 ≤ t
  · have hn : ¬ t ≤ v.val := by omega
    simp [h, hn]
  · have hle : t ≤ v.val := by omega
    simp [h, hle]

theorem delayChainSys_limit_base (k : ℕ) :
    (delayChainSys k).limit (constClock fullClock) (Fin.last k) = true := by
  obtain ⟨N, hN⟩ := (delayChainSys k).eventually_eq_limit_vertex (constClock fullClock) (Fin.last k)
  have h := hN (max N (k + 1)) (le_max_left _ _)
  rw [← h]
  change (delayChainSys k).valBase (max N (k + 1)) (Fin.last k) = true
  rw [delayChainSys_valBase]
  simp [Fin.last]

theorem goedel1Sys_evalAt (boxes : Unit → Bool) :
    goedel1Sys.evalAt boxes () = !boxes () := by
  unfold MSys.evalAt goedel1Sys
  cases hb : boxes () <;> simp [hb]

private theorem delayLoop_below_budget_inv (k : ℕ) {M : Type}
    (P : Protocol feedbackLoopFace M)
    (hbud : ∀ N, ticksSupplied P (delayLoopSys k) N < k + 1) :
    ∀ n,
      (run P (delayLoopSys k) n).2.1 =
        (delayChainSys k).boxesAt (constClock fullClock) (ticksSupplied P (delayLoopSys k) n) ∧
      (run P (delayLoopSys k) n).2.2 () = true := by
  intro n
  induction n with
  | zero =>
    rw [ticksSupplied_zero]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hlt : ticksSupplied P (delayLoopSys k) n < k + 1 := hbud n
    have hvA : (delayChainSys k).evalAt (run P (delayLoopSys k) n).2.1 (Fin.last k) = false := by
      rw [hA]
      change (delayChainSys k).valBase (ticksSupplied P (delayLoopSys k) n) (Fin.last k) = false
      rw [delayChainSys_valBase]
      simp [Fin.last]
      omega
    have hvB : goedel1Sys.evalAt (run P (delayLoopSys k) n).2.2 () = false := by
      rw [goedel1Sys_evalAt, hB]
      rfl
    have hq_eq : (transcript P (delayLoopSys k) n).1 = P.query (run P (delayLoopSys k) n).1 := rfl
    rw [ticksSupplied_succ, hq_eq]
    constructor
    · change (fun e => (run P (delayLoopSys k) n).2.1 e &&
          (!(goedel1Sys.evalAt (run P (delayLoopSys k) n).2.2 () ||
              P.query (run P (delayLoopSys k) n).1) ||
            ((delayChainSys k).evalAt (run P (delayLoopSys k) n).2.1 ((delayChainSys k).tgt e) ^^
              (delayChainSys k).b e))) = _
      rw [hvB, Bool.false_or]
      cases hq : P.query (run P (delayLoopSys k) n).1
      · simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ite_false,
          add_zero]
        exact hA
      · simp only [Bool.not_true, Bool.false_or, ite_true]
        rw [hA]
        rfl
    · change ((run P (delayLoopSys k) n).2.2 () &&
          (!(delayChainSys k).evalAt (run P (delayLoopSys k) n).2.1 (Fin.last k) ||
            (goedel1Sys.evalAt (run P (delayLoopSys k) n).2.2 () ^^ goedel1Sys.b ()))) = true
      rw [hB, hvA]
      rfl

/-- **Sharp lower bound on `delayLoopSys k`:** NO adaptive protocol `P` with ANY memory `M`
supplying fewer than `k + 1` external catalyst ticks can ever move either side off `false`. -/
theorem delayLoop_below_budget_starved (k : ℕ) {M : Type}
    (P : Protocol feedbackLoopFace M)
    (hbud : ∀ N, ticksSupplied P (delayLoopSys k) N < k + 1) (n : ℕ) :
    shadow P (delayLoopSys k) n = (false, false) := by
  obtain ⟨hA, hB⟩ := delayLoop_below_budget_inv k P hbud n
  have hlt := hbud n
  change ((delayChainSys k).evalAt (run P (delayLoopSys k) n).2.1 (Fin.last k),
      goedel1Sys.evalAt (run P (delayLoopSys k) n).2.2 ()) = (false, false)
  apply Prod.ext
  · rw [hA]
    change (delayChainSys k).valBase (ticksSupplied P (delayLoopSys k) n) (Fin.last k) = false
    rw [delayChainSys_valBase]
    simp [Fin.last]
    omega
  · rw [goedel1Sys_evalAt, hB]
    rfl

private theorem pulseSupply_mem (m : ℕ) (U : FaceSystem feedbackLoopFace) (n : ℕ) :
    (run (pulseSupplyProto m) U n).1 = ⟨min m n, Nat.lt_succ_of_le (Nat.min_le_left m n)⟩ := by
  induction n with
  | zero =>
    apply Fin.ext
    simp [run, pulseSupplyProto]
  | succ n ih =>
    apply Fin.ext
    change min m ((run (pulseSupplyProto m) U n).1.val + 1) = min m (n + 1)
    rw [ih]
    dsimp only
    omega

theorem pulseSupply_query (m : ℕ) (U : FaceSystem feedbackLoopFace) (n : ℕ) :
    (transcript (pulseSupplyProto m) U n).1 = decide (n < m) := by
  change decide ((run (pulseSupplyProto m) U n).1.val < m) = decide (n < m)
  rw [pulseSupply_mem]
  dsimp only
  by_cases h : n < m
  · have hm : min m n = n := Nat.min_eq_right (Nat.le_of_lt h)
    simp [h, hm]
  · have hm : min m n = m := Nat.min_eq_left (Nat.le_of_not_lt h)
    simp [h, hm]

theorem pulseSupply_ticksSupplied (m : ℕ) (U : FaceSystem feedbackLoopFace) (N : ℕ) :
    ticksSupplied (pulseSupplyProto m) U N = min m N := by
  induction N with
  | zero => simp [ticksSupplied_zero]
  | succ N ih =>
    rw [ticksSupplied_succ, ih, pulseSupply_query]
    by_cases h : N < m <;> simp [h] <;> omega

private theorem delayLoop_pulse_state (k : ℕ) (n : ℕ) :
    (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.1 =
      (delayChainSys k).boxesAt (constClock fullClock) n ∧
    (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.2 () = decide (n ≤ k + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hq : (pulseSupplyProto (k + 1)).query
        (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).1 = decide (n < k + 1) :=
      pulseSupply_query (k + 1) (delayLoopSys k) n
    have hvA : (delayChainSys k).evalAt
        (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.1 (Fin.last k) =
        decide (k + 1 ≤ n) := by
      rw [hA]
      change (delayChainSys k).valBase n (Fin.last k) = decide (k + 1 ≤ n)
      rw [delayChainSys_valBase]
      simp [Fin.last]
    have hvB : goedel1Sys.evalAt
        (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.2 () = decide (k + 2 ≤ n) := by
      rw [goedel1Sys_evalAt, hB]
      by_cases h : k + 2 ≤ n
      · have hn : ¬ n ≤ k + 1 := by omega
        simp [h, hn]
      · have hle : n ≤ k + 1 := by omega
        simp [h, hle]
    constructor
    · change (fun e => (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.1 e &&
          (!(goedel1Sys.evalAt (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.2 () ||
              (pulseSupplyProto (k + 1)).query
                (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).1) ||
            ((delayChainSys k).evalAt
              (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.1
              ((delayChainSys k).tgt e) ^^ (delayChainSys k).b e))) = _
      rw [hvB, hq, hA]
      funext e
      by_cases hn : n < k + 1
      · simp [hn, MSys.boxesAt, constClock, fullClock]
      · have hle : k + 1 ≤ n := by omega
        rw [delayChainSys_boxesAt_base, delayChainSys_boxesAt_base]
        have hne1 : ¬ n ≤ e.val := by omega
        have hne2 : ¬ n + 1 ≤ e.val := by omega
        simp [hne1, hne2]
    · change ((run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.2 () &&
          (!(delayChainSys k).evalAt
              (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.1 (Fin.last k) ||
            (goedel1Sys.evalAt
              (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.2 () ^^ goedel1Sys.b ()))) =
        decide (n + 1 ≤ k + 1)
      rw [hB, hvA, hvB]
      have hb : goedel1Sys.b () = false := rfl
      rw [hb]
      by_cases h1 : n + 1 ≤ k + 1
      · have ha : n ≤ k + 1 := by omega
        have hc : ¬ k + 1 ≤ n := by omega
        simp [h1, ha, hc]
      · by_cases h2 : n ≤ k + 1
        · have heq : n = k + 1 := by omega
          subst heq
          simp
        · simp [h1, h2]

/-- **Sharp tick-supply price (`k + 1`) for lifting endogenous starvation on `delayLoopSys k`:**
1. Solo baseline limits are `true` on both systems.
2. Zero external ticks (`silentSupplyProto`) starve both sides permanently (`(false, false)`).
3. Any adaptive protocol `P` with any memory `M` supplying `< k + 1` ticks fails to lift
   starvation at every tick `n`.
4. `pulseSupplyProto (k + 1)` pays exact total cost `k + 1`, stops supplying ticks from
   tick `k + 1` onward, and lifts both outputs permanently to `(true, true)` for all `n ≥ k + 2`. -/
theorem delayLoop_sharp_tick_price (k : ℕ) :
    ((delayChainSys k).limit (constClock fullClock) (Fin.last k) = true ∧
      goedel1Sys.limit (constClock fullClock) () = true) ∧
    (∀ n, shadow silentSupplyProto (delayLoopSys k) n = (false, false)) ∧
    (∀ (M : Type) (P : Protocol feedbackLoopFace M),
      (∀ N, ticksSupplied P (delayLoopSys k) N < k + 1) →
      ∀ n, shadow P (delayLoopSys k) n = (false, false)) ∧
    ((∀ N, k + 1 ≤ N → ticksSupplied (pulseSupplyProto (k + 1)) (delayLoopSys k) N = k + 1) ∧
      (∀ n, k + 1 ≤ n → (transcript (pulseSupplyProto (k + 1)) (delayLoopSys k) n).1 = false) ∧
      (∀ n, k + 2 ≤ n → shadow (pulseSupplyProto (k + 1)) (delayLoopSys k) n = (true, true))) := by
  refine ⟨⟨delayChainSys_limit_base k, mutual_starvation_witness.1⟩, ?_, ?_, ?_⟩
  · intro n
    have hzero : ∀ N, ticksSupplied silentSupplyProto (delayLoopSys k) N < k + 1 := by
      intro N
      have h0 : ticksSupplied silentSupplyProto (delayLoopSys k) N = 0 := by
        unfold ticksSupplied
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _
        change ¬ (false = true)
        exact Bool.false_ne_true
      omega
    exact delayLoop_below_budget_starved k silentSupplyProto hzero n
  · intro M P hbud n
    exact delayLoop_below_budget_starved k P hbud n
  · refine ⟨?_, ?_, ?_⟩
    · intro N hN
      rw [pulseSupply_ticksSupplied]
      exact Nat.min_eq_left hN
    · intro n hn
      rw [pulseSupply_query]
      simp [show ¬ n < k + 1 by omega]
    · intro n hn
      obtain ⟨hA, hB⟩ := delayLoop_pulse_state k n
      change ((delayChainSys k).evalAt
            (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.1 (Fin.last k),
          goedel1Sys.evalAt
            (run (pulseSupplyProto (k + 1)) (delayLoopSys k) n).2.2 ()) = (true, true)
      apply Prod.ext
      · rw [hA]
        change (delayChainSys k).valBase n (Fin.last k) = true
        rw [delayChainSys_valBase]
        simp [Fin.last]
        omega
      · rw [goedel1Sys_evalAt, hB]
        simp [show ¬ n ≤ k + 1 by omega]

/-- **Sharp price `1` on `(goedel1Sys, goedel1Sys)`:** zero supplied ticks starve both
copies permanently; supplying `1` external tick via `pulseSupplyProto 1` lifts both
outputs permanently to `(true, true)` from tick `2` onward with zero further ticks. -/
theorem goedelLoop_sharp_tick_price :
    (∀ (M : Type) (P : Protocol feedbackLoopFace M),
      (∀ N, ticksSupplied P goedelLoopSys N < 1) →
      ∀ n, shadow P goedelLoopSys n = (false, false)) ∧
    ((∀ N, 1 ≤ N → ticksSupplied (pulseSupplyProto 1) goedelLoopSys N = 1) ∧
      (∀ n, 1 ≤ n → (transcript (pulseSupplyProto 1) goedelLoopSys n).1 = false) ∧
      (∀ n, 2 ≤ n → shadow (pulseSupplyProto 1) goedelLoopSys n = (true, true))) := by
  constructor
  · intro M P hbud n
    have hinv : ∀ m, (run P goedelLoopSys m).2 = (fun _ => true, fun _ => true) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hq : P.query (run P goedelLoopSys m).1 = false := by
          by_contra hne
          have ht : (transcript P goedelLoopSys m).1 = true := by
            cases h : P.query (run P goedelLoopSys m).1
            · exact absurd h hne
            · exact h
          have hge := hbud (m + 1)
          rw [ticksSupplied_succ, ht] at hge
          simp at hge
        change (fun e => (run P goedelLoopSys m).2.1 e &&
            (!(goedel1Sys.evalAt (run P goedelLoopSys m).2.2 () ||
                P.query (run P goedelLoopSys m).1) ||
              (goedel1Sys.evalAt (run P goedelLoopSys m).2.1 (goedel1Sys.tgt e) ^^
                goedel1Sys.b e)),
          fun e => (run P goedelLoopSys m).2.2 e &&
            (!goedel1Sys.evalAt (run P goedelLoopSys m).2.1 () ||
              (goedel1Sys.evalAt (run P goedelLoopSys m).2.2 (goedel1Sys.tgt e) ^^
                goedel1Sys.b e))) = (fun _ => true, fun _ => true)
        rw [ih, hq]
        have h0 : goedel1Sys.evalAt (fun _ => true) () = false := by decide
        apply Prod.ext <;> (funext ⟨⟩; simp [h0])
    change (goedel1Sys.evalAt (run P goedelLoopSys n).2.1 (),
        goedel1Sys.evalAt (run P goedelLoopSys n).2.2 ()) = (false, false)
    rw [hinv n]
    decide
  · refine ⟨fun N hN => by rw [pulseSupply_ticksSupplied]; exact Nat.min_eq_left hN,
      fun n hn => by rw [pulseSupply_query]; simp [show ¬ n < 1 by omega], ?_⟩
    have hstate : ∀ n, 2 ≤ n →
        (run (pulseSupplyProto 1) goedelLoopSys n).2 = (fun _ => false, fun _ => false) := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction m with
      | zero =>
        change (run (pulseSupplyProto 1) goedelLoopSys 2).2 = (fun _ => false, fun _ => false)
        apply Prod.ext <;> (funext ⟨⟩; decide)
      | succ m ih =>
        have ih' := ih (by omega)
        change (fun e => (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).2.1 e &&
            (!(goedel1Sys.evalAt (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).2.2 () ||
                (pulseSupplyProto 1).query
                  (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).1) ||
              (goedel1Sys.evalAt (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).2.1
                (goedel1Sys.tgt e) ^^ goedel1Sys.b e)),
          fun e => (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).2.2 e &&
            (!goedel1Sys.evalAt (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).2.1 () ||
              (goedel1Sys.evalAt (run (pulseSupplyProto 1) goedelLoopSys (m + 2)).2.2
                (goedel1Sys.tgt e) ^^ goedel1Sys.b e))) = (fun _ => false, fun _ => false)
        rw [ih']
        apply Prod.ext <;> (funext ⟨⟩; simp)
    intro n hn
    change (goedel1Sys.evalAt (run (pulseSupplyProto 1) goedelLoopSys n).2.1 (),
        goedel1Sys.evalAt (run (pulseSupplyProto 1) goedelLoopSys n).2.2 ()) = (true, true)
    rw [hstate n hn]
    decide

/-! ### Section 3: `Parallaxis.RepairPrice` Periodic Cycle Dilation Thresholds -/

theorem asymTwist_repeats : Repeats asymTwist 5 := by
  intro i
  simp [asymTwist, Nat.add_mod_right]

theorem asymTwist_count : count asymTwist 5 = 2 := by
  have h : ∀ i < 5, bit (asymTwist i) = if i = 0 ∨ i = 1 then 1 else 0 := by
    intro i hi
    interval_cases i <;> simp [asymTwist]
  unfold count
  rw [Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)]
  decide

theorem asymTwist_gap_zero : gap asymTwist 0 = 1 := by
  have ht := asymTwist_repeats
  have hpos : 0 < count asymTwist 5 := by rw [asymTwist_count]; omega
  apply le_antisymm
  · rw [gap_le ht hpos]
    exact Or.inl (Or.inr (by norm_num))
  · by_contra hlt
    have h0 : gap asymTwist 0 ≤ 0 := by omega
    have hnear := (gap_le ht hpos 0 0).mp h0
    exact hnear

theorem asymTwist_gap_one : gap asymTwist 1 = 4 := by
  have ht := asymTwist_repeats
  have hpos : 0 < count asymTwist 5 := by rw [asymTwist_count]; omega
  apply le_antisymm
  · rw [gap_le ht hpos]
    exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by norm_num)))))
  · by_contra hlt
    have h3 : gap asymTwist 1 ≤ 3 := by omega
    have hnear := (gap_le ht hpos 1 3).mp h3
    rcases hnear with h2 | h3' | h4 | h5
    · rcases h2 with h | h <;> omega
    · rcases h3' with h | h <;> omega
    · rcases h4 with h | h <;> omega
    · exact h5

theorem asymTwist_price_true : price asymTwist 5 true = 1 := by
  classical
  have hmem : ((Finset.range 5).filter (kept asymTwist (phase asymTwist true))) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, kept, phase]
    constructor
    · rintro ⟨hi, htw, hph⟩
      interval_cases i
      · rfl
      · exfalso
        have hc : count asymTwist 1 = 1 := by
          unfold count; simp [asymTwist]
        rw [hc] at hph
        norm_num at hph
      · rcases htw with h | h <;> omega
      · rcases htw with h | h <;> omega
      · rcases htw with h | h <;> omega
    · rintro rfl
      refine ⟨by omega, Or.inl (by norm_num), ?_⟩
      simp
  rw [price, hmem, Finset.sup_singleton, asymTwist_gap_zero]

theorem asymTwist_price_false : price asymTwist 5 false = 4 := by
  classical
  have hmem : ((Finset.range 5).filter (kept asymTwist (phase asymTwist false))) = {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, kept, phase]
    constructor
    · rintro ⟨hi, htw, hph⟩
      interval_cases i
      · exfalso; simp at hph
      · rfl
      · rcases htw with h | h <;> omega
      · rcases htw with h | h <;> omega
      · rcases htw with h | h <;> omega
    · rintro rfl
      refine ⟨by omega, Or.inr (by norm_num), ?_⟩
      have hc : count asymTwist 1 = 1 := by
        unfold count; simp [asymTwist]
      rw [hc]
      norm_num
  rw [price, hmem, Finset.sup_singleton, asymTwist_gap_one]

/-- **Sharp periodic clock-dilation thresholds (`Parallaxis.RepairPrice`):**
on `asymTwist` (`k = 5`, twists at `0, 1`), `D = 0` admits no perfect repair, `D = 1`
repairs phase `true` while failing phase `false`, and `D = 4` repairs both phases;
plus `period_floor` yields exact minimum odd-block repair period `4` at `n = 12`. -/
theorem asymTwist_dilation_thresholds :
    price asymTwist 5 true = 1 ∧
    price asymTwist 5 false = 4 ∧
    (¬ ∃ v, Repeats v 5 ∧ Fair v ∧ Cap v 0 ∧ ∀ i, ¬ Broken Nat.succ asymTwist v i) ∧
    ((∃ v, Repeats v 5 ∧ Fair v ∧ Cap v 1 ∧ survives Nat.succ asymTwist v = phase asymTwist true) ∧
      (¬ ∃ v, Repeats v 5 ∧ Fair v ∧ Cap v 1 ∧
        survives Nat.succ asymTwist v = phase asymTwist false)) ∧
    (∃ v, Repeats v 5 ∧ Fair v ∧ Cap v 4 ∧
      survives Nat.succ asymTwist v = phase asymTwist false) ∧
    IsLeast {k | 0 < k ∧ OddBlock 12 k} 4 := by
  have ht := asymTwist_repeats
  have hpos : 0 < count asymTwist 5 := by rw [asymTwist_count]; omega
  have heven : count asymTwist 5 % 2 = 0 := by rw [asymTwist_count]
  refine ⟨asymTwist_price_true, asymTwist_price_false, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [perfect_budget ht hpos heven 0, asymTwist_price_false, asymTwist_price_true]
    omega
  · rw [phase_price ht hpos heven true 1, asymTwist_price_true]
  · rw [phase_price ht hpos heven false 1, asymTwist_price_false]
    omega
  · rw [phase_price ht hpos heven false 4, asymTwist_price_false]
  · have hpf := period_floor (n := 12) (by norm_num)
    have hf : (12 : ℕ).factorization 2 = 2 := by
      have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
      rw [h12, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]
    rw [hf] at hpf
    simpa using hpf

/-- **Operational separation on `msysFace (Fin 5)` for `asymCycleGraph`:**
under synchronous `fullClock`, both twisted equations (`0` and `1`) fail; under the
`D = 1` dilated clock `(fullClock, skipClock {0})`, every equation holds and the two
exteriors are passively separated on `msysFace (Fin 5)`. -/
theorem asymCycle_sync_vs_dilated :
    (¬ asymCycleGraph.equation
        ((asymCycleGraph.system asymPhaseTrueChan).limit (pairClock fullClock fullClock)) 0 ∧
      ¬ asymCycleGraph.equation
        ((asymCycleGraph.system asymPhaseTrueChan).limit (pairClock fullClock fullClock)) 1) ∧
    (∀ i : Fin 5, asymCycleGraph.equation
      ((asymCycleGraph.system asymPhaseTrueChan).limit
        (pairClock fullClock (skipClock {0}))) i) ∧
    ¬ FaceEquiv (PassiveProtocols (msysFace (Fin 5))) asymCycleSyncSys asymCycleDilatedSys := by
  have hsync_cert : ∀ e,
      ¬ (asymCycleGraph.system asymPhaseTrueChan).boxAt (pairClock fullClock fullClock) e 4 ∨
        (asymCycleGraph.system asymPhaseTrueChan).lit (pairClock fullClock fullClock) e 4 := by
    decide
  have hdil_cert : ∀ e,
      ¬ (asymCycleGraph.system asymPhaseTrueChan).boxAt
          (pairClock fullClock (skipClock {0})) e 2 ∨
        (asymCycleGraph.system asymPhaseTrueChan).lit
          (pairClock fullClock (skipClock {0})) e 2 := by
    decide
  have hsync_lim : ∀ i,
      (asymCycleGraph.system asymPhaseTrueChan).limit (pairClock fullClock fullClock) i =
      (asymCycleGraph.system asymPhaseTrueChan).val (pairClock fullClock fullClock) 4 i :=
    fun i => MSys.limit_eq_of_cert _ _ hsync_cert i
  have hdil_lim : ∀ i,
      (asymCycleGraph.system asymPhaseTrueChan).limit (pairClock fullClock (skipClock {0})) i =
      (asymCycleGraph.system asymPhaseTrueChan).val (pairClock fullClock (skipClock {0})) 2 i :=
    fun i => MSys.limit_eq_of_cert _ _ hdil_cert i
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Graph.equation
    rw [hsync_lim 0, hsync_lim (asymCycleGraph.next 0)]
    decide
  · unfold Graph.equation
    rw [hsync_lim 1, hsync_lim (asymCycleGraph.next 1)]
    decide
  · intro i
    unfold Graph.equation
    rw [hdil_lim i, hdil_lim (asymCycleGraph.next i)]
    fin_cases i <;> decide
  · intro h
    have h1 := h Unit (readVertex (0 : Fin 5)) (fun _ _ => rfl) 1
    unfold asymCycleSyncSys asymCycleDilatedSys at h1
    rw [readVertex_transcript, readVertex_transcript] at h1
    have hv : (asymCycleGraph.system asymPhaseTrueChan).val (pairClock fullClock fullClock) 1 0 =
        (asymCycleGraph.system asymPhaseTrueChan).val
          (pairClock fullClock (skipClock {0})) 1 0 :=
      congrArg Prod.snd h1
    revert hv
    decide

/-- **Clock dilation lifts downstream endogenous starvation:**
the endogenous clock emitted by vertex `0` of `asymCycleGraph` under synchronous
(`D = 0`) clocking dies after a single tick (`t = 0`), starving every downstream
`delayChainSys k` (`k ≥ 1`) into permanent `limit = false`; applying `D = 1` clock
dilation (`price asymTwist 5 true = 1`) keeps vertex `0` alive forever (`fullClock`),
lifting every `delayChainSys k` to `limit = true` and separating the downstream
faces passively. -/
theorem asymCycle_dilation_lifts_downstream_starvation (k : ℕ) (hk : 1 ≤ k) :
    let clkSync : Clock :=
      fun n => (asymCycleGraph.system asymPhaseTrueChan).val (pairClock fullClock fullClock) n 0
    let clkDil : Clock :=
      fun n => (asymCycleGraph.system asymPhaseTrueChan).val
        (pairClock fullClock (skipClock {0})) n 0
    (∀ n, 1 ≤ n → clkSync n = false) ∧
    (∀ n, clkDil n = true) ∧
    (delayChainSys k).limit (constClock clkSync) (Fin.last k) = false ∧
    (delayChainSys k).limit (constClock clkDil) (Fin.last k) = true ∧
    ¬ FaceEquiv (PassiveProtocols (msysFace (Fin (k + 1))))
      (msysFaceSystem (delayChainSys k) (constClock clkSync))
      (msysFaceSystem (delayChainSys k) (constClock clkDil)) := by
  have hsync_box0 : ∀ n, 1 ≤ n →
      (asymCycleGraph.system asymPhaseTrueChan).boxesAt (pairClock fullClock fullClock) n 0 =
        false := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => decide
    | succ m ih =>
      have ih' := ih (by omega)
      change ((asymCycleGraph.system asymPhaseTrueChan).boxesAt
          (pairClock fullClock fullClock) (m + 1) 0 && _) = false
      rw [ih']; rfl
  have hsync_val0 : ∀ n, 1 ≤ n →
      (asymCycleGraph.system asymPhaseTrueChan).val (pairClock fullClock fullClock) n 0 = false := by
    intro n hn
    rw [MSys.val, asymCycleGraph.eval, hsync_box0 n hn]
    rfl
  have hdil_cert : ∀ e,
      ¬ (asymCycleGraph.system asymPhaseTrueChan).boxAt
          (pairClock fullClock (skipClock {0})) e 2 ∨
        (asymCycleGraph.system asymPhaseTrueChan).lit
          (pairClock fullClock (skipClock {0})) e 2 := by
    decide
  have hdil_boxes_const : ∀ n, 2 ≤ n →
      (asymCycleGraph.system asymPhaseTrueChan).boxesAt
          (pairClock fullClock (skipClock {0})) n =
      (asymCycleGraph.system asymPhaseTrueChan).boxesAt
          (pairClock fullClock (skipClock {0})) 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => rfl
    | succ m ih =>
      have ih' := ih (by omega)
      funext e
      change ((asymCycleGraph.system asymPhaseTrueChan).boxesAt
          (pairClock fullClock (skipClock {0})) (m + 2) e &&
          (!pairClock fullClock (skipClock {0})
              ((asymCycleGraph.system asymPhaseTrueChan).clk e) (m + 2) ||
            ((asymCycleGraph.system asymPhaseTrueChan).evalAt
              ((asymCycleGraph.system asymPhaseTrueChan).boxesAt
                (pairClock fullClock (skipClock {0})) (m + 2))
              ((asymCycleGraph.system asymPhaseTrueChan).tgt e) ^^
              (asymCycleGraph.system asymPhaseTrueChan).b e))) =
        (asymCycleGraph.system asymPhaseTrueChan).boxesAt
          (pairClock fullClock (skipClock {0})) 2 e
      rw [ih']
      cases hbox : (asymCycleGraph.system asymPhaseTrueChan).boxesAt
          (pairClock fullClock (skipClock {0})) 2 e
      · rfl
      · have hlit : (asymCycleGraph.system asymPhaseTrueChan).lit
            (pairClock fullClock (skipClock {0})) e 2 := by
          rcases hdil_cert e with hnot | hlit
          · exact absurd (((asymCycleGraph.system asymPhaseTrueChan).boxesAt_eq_true_iff _ e 2).mp
              hbox) hnot
          · exact hlit
        have hlit' : ((asymCycleGraph.system asymPhaseTrueChan).val
            (pairClock fullClock (skipClock {0})) 2
            ((asymCycleGraph.system asymPhaseTrueChan).tgt e) ^^
            (asymCycleGraph.system asymPhaseTrueChan).b e) = true := hlit
        change (true && (!pairClock fullClock (skipClock {0})
            ((asymCycleGraph.system asymPhaseTrueChan).clk e) (m + 2) ||
            ((asymCycleGraph.system asymPhaseTrueChan).val
              (pairClock fullClock (skipClock {0})) 2
              ((asymCycleGraph.system asymPhaseTrueChan).tgt e) ^^
              (asymCycleGraph.system asymPhaseTrueChan).b e))) = true
        rw [hlit', Bool.or_true, Bool.and_true]
  have hdil_val0 : ∀ n,
      (asymCycleGraph.system asymPhaseTrueChan).val
        (pairClock fullClock (skipClock {0})) n 0 = true := by
    intro n
    by_cases h2 : 2 ≤ n
    · unfold MSys.val
      rw [hdil_boxes_const n h2]
      decide
    · interval_cases n <;> decide
  set clkSync : Clock :=
    fun n => (asymCycleGraph.system asymPhaseTrueChan).val (pairClock fullClock fullClock) n 0
  set clkDil : Clock :=
    fun n => (asymCycleGraph.system asymPhaseTrueChan).val
      (pairClock fullClock (skipClock {0})) n 0
  have hticks_sync : ∀ n, MSys.ticks clkSync n ≤ 1 := by
    intro n
    have hsub : (Finset.range n).filter (fun m => clkSync m = true) ⊆ {0} := by
      intro m hm
      have hmt : clkSync m = true := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_singleton]
      by_contra hne
      have hfalse := hsync_val0 m (by omega)
      change clkSync m = false at hfalse
      rw [hmt] at hfalse
      exact Bool.noConfusion hfalse
    exact (Finset.card_le_card hsub).trans (by simp)
  have hval_sync : ∀ n, (delayChainSys k).val (constClock clkSync) n (Fin.last k) = false := by
    intro n
    change (delayChainSys k).val1 clkSync n (Fin.last k) = false
    rw [(delayChainSys k).val_timeWarp, delayChainSys_valBase]
    have ht := hticks_sync n
    simp [Fin.last]
    omega
  have hclkDil_eq : clkDil = fullClock := funext hdil_val0
  refine ⟨hsync_val0, hdil_val0, ?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := (delayChainSys k).eventually_eq_limit_vertex (constClock clkSync) (Fin.last k)
    rw [← hN N le_rfl, hval_sync N]
  · rw [hclkDil_eq]
    exact delayChainSys_limit_base k
  · intro hfe
    have h := hfe Unit (readVertex (Fin.last k)) (fun _ _ => rfl) (k + 1)
    rw [readVertex_transcript, readVertex_transcript] at h
    have hv := congrArg Prod.snd h
    rw [hval_sync (k + 1), hclkDil_eq] at hv
    change false = (delayChainSys k).valBase (k + 1) (Fin.last k) at hv
    rw [delayChainSys_valBase] at hv
    simp [Fin.last] at hv

/-! ### Section 4: `recipSys` Disturbance-Bound Test & 1-Clock Contrast -/

private theorem recipSys_val0_eq (W : Clock) (n : ℕ) :
    recipSys.val (pairClock fullClock W) n 0 = skipClock {0} n := by
  have hbox0 : ∀ m : ℕ, recipSys.boxesAt (pairClock fullClock W) m 0 = decide (m = 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero =>
        change (true && (!fullClock 0 || (recipSys.evalAt (fun _ => true) 0 ^^ false))) = false
        decide
      | succ m' =>
        change (recipSys.boxesAt (pairClock fullClock W) (m' + 1) 0 && _) = false
        rw [ih]; rfl
  unfold MSys.val MSys.evalAt
  have hν : recipSys.ν 0 = false := rfl
  rw [hν, Bool.false_xor]
  by_cases hn : n = 0
  · subst hn
    have h0 := hbox0 0
    simp only [decide_true] at h0
    have hfalse : ¬ (∀ e : Fin 4, recipSys.src e = 0 →
        (recipSys.a e ^^ recipSys.boxesAt (pairClock fullClock W) 0 e) = true) := by
      intro hall
      have := hall 0 rfl
      rw [h0] at this
      exact Bool.false_ne_true this
    exact decide_eq_false hfalse
  · have h0 := hbox0 n
    simp only [decide_eq_false hn] at h0
    have htrue : ∀ e : Fin 4, recipSys.src e = 0 →
        (recipSys.a e ^^ recipSys.boxesAt (pairClock fullClock W) n e) = true := by
      intro e he
      fin_cases e
      · change (recipSys.a 0 ^^ recipSys.boxesAt (pairClock fullClock W) n 0) = true
        rw [h0]; rfl
      · simp [recipSys, mkMSys] at he
      · simp [recipSys, mkMSys] at he
      · simp [recipSys, mkMSys] at he
    cases n with
    | zero => exact absurd rfl hn
    | succ _ => exact @decide_eq_true _ Fintype.decidableForallFintype htrue

private theorem skipClock0_isInfinite : MSys.IsInfinite (skipClock {0}) :=
  fun k => ⟨k + 1, Nat.le_succ k, by simp [skipClock]⟩

/-- **Complete disturbance-bound test on `Parallaxis.recipSys`:**
1. The clock inputs `(fullClock, fullClock)` and `(fullClock, skipClock {0})` agree on
   clock `false` and at every tick `n ≥ 1` on clock `true`, differing at the single tick `0`.
2. On the output-clock channel `{0}`, `recipFullSys` and `recipSkipSys` are `FaceEquiv`
   (both emit `skipClock {0}` identically at every tick).
3. On `msysFace (Fin 3)`, they separate passively, flip `limit 1` from `true` to `false`,
   ignite `IsHole · fullClock 2`, AND both stabilize completely by tick `2`.
4. Contrast with 1-clock systems: for *every* finite single-clock `MSys V E Unit`,
   replacing `fullClock` by `skipClock {0}` preserves every asymptotic limit and every hole. -/
theorem recipSys_disturbance_test :
    -- 1. Exact 1-tick input discrepancy
    ((pairClock fullClock fullClock false = pairClock fullClock (skipClock {0}) false) ∧
      (pairClock fullClock fullClock true 0 ≠ pairClock fullClock (skipClock {0}) true 0) ∧
      (∀ n, 1 ≤ n →
        pairClock fullClock fullClock true n = pairClock fullClock (skipClock {0}) true n)) ∧
    -- 2. Blindness on output-clock channel {0}
    FaceEquiv (VertexSubsetProtocols {(0 : Fin 3)}) recipFullSys recipSkipSys ∧
    -- 3. Passive separation, permanent limit flip, and hole ignition
    (¬ FaceEquiv (PassiveProtocols (msysFace (Fin 3))) recipFullSys recipSkipSys ∧
      recipSys.limit (pairClock fullClock fullClock) 1 = true ∧
      recipSys.limit (pairClock fullClock (skipClock {0})) 1 = false ∧
      ¬ recipSys.IsHole (pairClock fullClock fullClock) fullClock 2 ∧
      recipSys.IsHole (pairClock fullClock (skipClock {0})) fullClock 2) ∧
    -- 4. Fast stabilization by tick 2 (tick 1 for full, tick 2 for skip)
    ((∀ n, 1 ≤ n → ∀ v,
        recipSys.val (pairClock fullClock fullClock) n v =
        recipSys.val (pairClock fullClock fullClock) 1 v) ∧
      (∀ n, 2 ≤ n → ∀ v,
        recipSys.val (pairClock fullClock (skipClock {0})) n v =
        recipSys.val (pairClock fullClock (skipClock {0})) 2 v)) ∧
    -- 5. Sharp contrast: 1-clock systems are 100% immune to skipClock {0} on limits and holes
    (∀ (V E : Type) [Fintype E] [DecidableEq V] (S : MSys V E Unit) (v : V),
      S.limit (constClock (skipClock {0})) v = S.limit (constClock fullClock) v ∧
      (S.IsHole (constClock (skipClock {0})) (skipClock {0}) v ↔
        S.IsHole (constClock fullClock) fullClock v)) := by
  have hfull_cert : ∀ e,
      ¬ recipSys.boxAt (pairClock fullClock fullClock) e 1 ∨
        recipSys.lit (pairClock fullClock fullClock) e 1 := by decide
  have hskip_cert : ∀ e,
      ¬ recipSys.boxAt (pairClock fullClock (skipClock {0})) e 2 ∨
        recipSys.lit (pairClock fullClock (skipClock {0})) e 2 := by decide
  have hfull_boxes_const : ∀ n, 1 ≤ n →
      recipSys.boxesAt (pairClock fullClock fullClock) n =
      recipSys.boxesAt (pairClock fullClock fullClock) 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => rfl
    | succ m ih =>
      have ih' := ih (by omega)
      funext e
      change (recipSys.boxesAt (pairClock fullClock fullClock) (m + 1) e &&
          (!pairClock fullClock fullClock (recipSys.clk e) (m + 1) ||
            (recipSys.evalAt (recipSys.boxesAt (pairClock fullClock fullClock) (m + 1))
              (recipSys.tgt e) ^^ recipSys.b e))) =
        recipSys.boxesAt (pairClock fullClock fullClock) 1 e
      rw [ih']
      cases hbox : recipSys.boxesAt (pairClock fullClock fullClock) 1 e
      · rfl
      · have hlit : recipSys.lit (pairClock fullClock fullClock) e 1 := by
          rcases hfull_cert e with hnot | hlit
          · exact absurd ((recipSys.boxesAt_eq_true_iff _ e 1).mp hbox) hnot
          · exact hlit
        have hlit' : (recipSys.val (pairClock fullClock fullClock) 1 (recipSys.tgt e) ^^
            recipSys.b e) = true := hlit
        change (true && (!pairClock fullClock fullClock (recipSys.clk e) (m + 1) ||
            (recipSys.val (pairClock fullClock fullClock) 1 (recipSys.tgt e) ^^ recipSys.b e))) =
          true
        rw [hlit', Bool.or_true, Bool.and_true]
  have hskip_boxes_const : ∀ n, 2 ≤ n →
      recipSys.boxesAt (pairClock fullClock (skipClock {0})) n =
      recipSys.boxesAt (pairClock fullClock (skipClock {0})) 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => rfl
    | succ m ih =>
      have ih' := ih (by omega)
      funext e
      change (recipSys.boxesAt (pairClock fullClock (skipClock {0})) (m + 2) e &&
          (!pairClock fullClock (skipClock {0}) (recipSys.clk e) (m + 2) ||
            (recipSys.evalAt (recipSys.boxesAt (pairClock fullClock (skipClock {0})) (m + 2))
              (recipSys.tgt e) ^^ recipSys.b e))) =
        recipSys.boxesAt (pairClock fullClock (skipClock {0})) 2 e
      rw [ih']
      cases hbox : recipSys.boxesAt (pairClock fullClock (skipClock {0})) 2 e
      · rfl
      · have hlit : recipSys.lit (pairClock fullClock (skipClock {0})) e 2 := by
          rcases hskip_cert e with hnot | hlit
          · exact absurd ((recipSys.boxesAt_eq_true_iff _ e 2).mp hbox) hnot
          · exact hlit
        have hlit' : (recipSys.val (pairClock fullClock (skipClock {0})) 2 (recipSys.tgt e) ^^
            recipSys.b e) = true := hlit
        change (true && (!pairClock fullClock (skipClock {0}) (recipSys.clk e) (m + 2) ||
            (recipSys.val (pairClock fullClock (skipClock {0})) 2 (recipSys.tgt e) ^^
              recipSys.b e))) = true
        rw [hlit', Bool.or_true, Bool.and_true]
  refine ⟨⟨rfl, by decide, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ m => simp [pairClock, fullClock, skipClock]
  · unfold recipFullSys recipSkipSys
    rw [msysFace_equiv_iff]
    intro n v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    rw [recipSys_val0_eq, recipSys_val0_eq]
  · intro h
    have h1 := h Unit (readVertex (1 : Fin 3)) (fun _ _ => rfl) 1
    unfold recipFullSys recipSkipSys at h1
    rw [readVertex_transcript, readVertex_transcript] at h1
    have hv : recipSys.val (pairClock fullClock fullClock) 1 1 =
        recipSys.val (pairClock fullClock (skipClock {0})) 1 1 :=
      congrArg Prod.snd h1
    revert hv
    decide
  · exact logical_reciprocity.1.1
  · rw [MSys.limit_eq_of_cert _ _ hskip_cert]; decide
  · exact logical_reciprocity.1.2
  · rw [MSys.isHole_iff_of_cert _ _ _ hskip_cert]; decide
  · intro n hn v
    unfold MSys.val
    rw [hfull_boxes_const n hn]
  · intro n hn v
    unfold MSys.val
    rw [hskip_boxes_const n hn]
  · intro V E _ _ S v
    exact ⟨S.limit_eq_of_isInfinite skipClock0_isInfinite v,
      S.isHole_iff_of_isInfinite skipClock0_isInfinite v⟩

/-! ### Section 5: Capped Stream Forwarding on `feedbackLoopFace` -/

theorem forwardCapped_run_mem (clk : Clock) (m : ℕ)
    (U : FaceSystem feedbackLoopFace) (n : ℕ) :
    (run (forwardCappedProto clk m) U n).1 = (n, min m (MSys.ticks clk n)) := by
  induction n with
  | zero =>
    simp [run, forwardCappedProto, ticks_zero]
  | succ n ih =>
    change ((run (forwardCappedProto clk m) U n).1.1 + 1,
        if clk (run (forwardCappedProto clk m) U n).1.1 &&
            decide ((run (forwardCappedProto clk m) U n).1.2 < m) then
          (run (forwardCappedProto clk m) U n).1.2 + 1
        else (run (forwardCappedProto clk m) U n).1.2) =
      (n + 1, min m (MSys.ticks clk (n + 1)))
    rw [ih, ticks_succ]
    dsimp only
    refine Prod.ext rfl ?_
    cases hclk : clk n <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false,
      add_zero]
    by_cases hlt : MSys.ticks clk n < m
    · have hmin : min m (MSys.ticks clk n) = MSys.ticks clk n := Nat.min_eq_right (Nat.le_of_lt hlt)
      rw [hmin]
      simp [hlt]
    · have hmin : min m (MSys.ticks clk n) = m := Nat.min_eq_left (Nat.le_of_not_lt hlt)
      rw [hmin]
      simp
      omega

theorem forwardCapped_query (clk : Clock) (m : ℕ)
    (U : FaceSystem feedbackLoopFace) (n : ℕ) :
    (transcript (forwardCappedProto clk m) U n).1 =
      (clk n && decide (MSys.ticks clk n < m)) := by
  change (clk (run (forwardCappedProto clk m) U n).1.1 &&
      decide ((run (forwardCappedProto clk m) U n).1.2 < m)) = _
  rw [forwardCapped_run_mem]
  by_cases hlt : MSys.ticks clk n < m
  · have hmin : min m (MSys.ticks clk n) = MSys.ticks clk n := Nat.min_eq_right (Nat.le_of_lt hlt)
    simp [hmin, hlt]
  · have hmin : min m (MSys.ticks clk n) = m := Nat.min_eq_left (Nat.le_of_not_lt hlt)
    simp [hmin, hlt]

theorem forwardCapped_drawsFrom (clk : Clock) (m : ℕ)
    (U : FaceSystem feedbackLoopFace) :
    DrawsFrom clk (forwardCappedProto clk m) U := by
  intro n hq
  rw [forwardCapped_query] at hq
  exact (Bool.and_eq_true _ _).mp hq |>.1

theorem forwardCapped_ticksSupplied (clk : Clock) (m : ℕ)
    (U : FaceSystem feedbackLoopFace) (N : ℕ) :
    ticksSupplied (forwardCappedProto clk m) U N = min m (MSys.ticks clk N) := by
  induction N with
  | zero => simp [ticksSupplied_zero, ticks_zero]
  | succ N ih =>
    rw [ticksSupplied_succ, ih, forwardCapped_query, ticks_succ]
    cases hclk : clk N
    · simp
    · by_cases hlt : MSys.ticks clk N < m
      · simp [hlt]; omega
      · simp [hlt]; omega

theorem ticksSupplied_le_ticks_of_drawsFrom {clk : Clock} {M : Type}
    {P : Protocol feedbackLoopFace M} {U : FaceSystem feedbackLoopFace}
    (hdraw : DrawsFrom clk P U) (N : ℕ) :
    ticksSupplied P U N ≤ MSys.ticks clk N := by
  unfold ticksSupplied MSys.ticks
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1, hdraw n hn.2⟩

/-- **Source-constrained adaptive lower bound:** if no prefix of `clk` offers `k + 1`
ticks, then NO adaptive protocol `P` with ANY memory `M` drawing from `clk` can ever
move `delayLoopSys k` off `(false, false)`. -/
theorem delayLoop_drawsFrom_below_starved (k : ℕ) {clk : Clock}
    (hlow : ∀ N, MSys.ticks clk N < k + 1)
    {M : Type} (P : Protocol feedbackLoopFace M) (hdraw : DrawsFrom clk P (delayLoopSys k)) :
    (∀ n, shadow P (delayLoopSys k) n = (false, false)) ∧
    ¬ LiftsPermanently P (delayLoopSys k) := by
  have hbud : ∀ N, ticksSupplied P (delayLoopSys k) N < k + 1 :=
    fun N => lt_of_le_of_lt (ticksSupplied_le_ticks_of_drawsFrom hdraw N) (hlow N)
  have hall : ∀ n, shadow P (delayLoopSys k) n = (false, false) :=
    delayLoop_below_budget_starved k P hbud
  refine ⟨hall, ?_⟩
  rintro ⟨N₀, hN₀⟩
  have h1 := hall N₀
  have h2 := hN₀ N₀ le_rfl
  rw [h1] at h2
  exact Bool.noConfusion (congrArg Prod.fst h2)

private theorem delayLoop_forwardCapped_prefix (k : ℕ) (clk : Clock)
    (T₀ : ℕ) (hT : ∀ n, n < T₀ → MSys.ticks clk n < k + 1) :
    ∀ n, n ≤ T₀ →
      (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.1 =
        (delayChainSys k).boxesAt (constClock fullClock) (MSys.ticks clk n) ∧
      (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.2 () = true := by
  intro n hn
  induction n with
  | zero =>
    rw [ticks_zero]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih (by omega)
    have hlt : MSys.ticks clk n < k + 1 := hT n (by omega)
    have hq : (forwardCappedProto clk (k + 1)).query
        (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).1 = clk n := by
      have hqt := forwardCapped_query clk (k + 1) (delayLoopSys k) n
      change (forwardCappedProto clk (k + 1)).query
          (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).1 =
        (clk n && decide (MSys.ticks clk n < k + 1)) at hqt
      simpa [hlt] using hqt
    have hvA : (delayChainSys k).evalAt
        (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.1 (Fin.last k) = false := by
      rw [hA]
      change (delayChainSys k).valBase (MSys.ticks clk n) (Fin.last k) = false
      rw [delayChainSys_valBase]
      simp [Fin.last]
      omega
    have hvB : goedel1Sys.evalAt
        (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.2 () = false := by
      rw [goedel1Sys_evalAt, hB]
      rfl
    constructor
    · change (fun e =>
          (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.1 e &&
            (!(goedel1Sys.evalAt
                (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.2 () ||
                (forwardCappedProto clk (k + 1)).query
                  (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).1) ||
              ((delayChainSys k).evalAt
                (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.1
                ((delayChainSys k).tgt e) ^^ (delayChainSys k).b e))) = _
      rw [hvB, Bool.false_or, hq, ticks_succ]
      cases hclk : clk n
      · simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ite_false,
          add_zero]
        exact hA
      · simp only [Bool.not_true, Bool.false_or, ite_true]
        rw [hA]
        rfl
    · change ((run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.2 () &&
          (!(delayChainSys k).evalAt
              (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.1 (Fin.last k) ||
            (goedel1Sys.evalAt
              (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).2.2 () ^^
              goedel1Sys.b ()))) = true
      rw [hB, hvA]
      rfl

/-- **Exact stream-forwarding characterization on `feedbackLoopFace`:**
forwarding available ticks of `clk` up to the first `k + 1` via
`forwardCappedProto clk (k + 1)` permanently lifts `delayLoopSys k` if and only if
some prefix of `clk` offers at least `k + 1` ticks. When it does, at the earliest
prefix `T₀` reaching `k + 1` ticks the protocol charges exact `ticksSupplied = k + 1`,
emits `false` from `T₀` onward, and holds `shadow = (true, true)` for all `n ≥ T₀ + 1`. -/
theorem delayLoop_forwardCapped_lifts_iff (k : ℕ) (clk : Clock) :
    (LiftsPermanently (forwardCappedProto clk (k + 1)) (delayLoopSys k) ↔
      ∃ N, k + 1 ≤ MSys.ticks clk N) ∧
    ((∃ N, k + 1 ≤ MSys.ticks clk N) →
      ∃ T₀, MSys.ticks clk T₀ = k + 1 ∧
        (∀ N, T₀ ≤ N →
          ticksSupplied (forwardCappedProto clk (k + 1)) (delayLoopSys k) N = k + 1) ∧
        (∀ n, T₀ ≤ n →
          (transcript (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).1 = false) ∧
        (∀ n, T₀ + 1 ≤ n →
          shadow (forwardCappedProto clk (k + 1)) (delayLoopSys k) n = (true, true))) := by
  have hsuff : (∃ N, k + 1 ≤ MSys.ticks clk N) →
      ∃ T₀, MSys.ticks clk T₀ = k + 1 ∧
        (∀ N, T₀ ≤ N →
          ticksSupplied (forwardCappedProto clk (k + 1)) (delayLoopSys k) N = k + 1) ∧
        (∀ n, T₀ ≤ n →
          (transcript (forwardCappedProto clk (k + 1)) (delayLoopSys k) n).1 = false) ∧
        (∀ n, T₀ + 1 ≤ n →
          shadow (forwardCappedProto clk (k + 1)) (delayLoopSys k) n = (true, true)) := by
    intro hex
    classical
    let T₀ := Nat.find hex
    have hT₀_ge : k + 1 ≤ MSys.ticks clk T₀ := Nat.find_spec hex
    have hT₀_min : ∀ n, n < T₀ → MSys.ticks clk n < k + 1 :=
      fun n hn => Nat.lt_of_not_ge (Nat.find_min hex hn)
    have hT₀_pos : 0 < T₀ := by
      by_contra h0
      have hz : T₀ = 0 := by omega
      rw [hz, ticks_zero] at hT₀_ge
      omega
    have hT₀_eq : MSys.ticks clk T₀ = k + 1 := by
      have hprev := hT₀_min (T₀ - 1) (by omega)
      have hstep : MSys.ticks clk T₀ = MSys.ticks clk (T₀ - 1 + 1) := by
        congr 1; omega
      rw [hstep, ticks_succ] at hT₀_ge ⊢
      split_ifs at hT₀_ge ⊢ <;> omega
    have hpref := delayLoop_forwardCapped_prefix k clk T₀ hT₀_min T₀ le_rfl
    have hA_T₀ : (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) T₀).2.1 =
        fun _ => false := by
      rw [hpref.1, hT₀_eq]
      funext e
      rw [delayChainSys_boxesAt_base]
      simp [show ¬ k + 1 ≤ e.val by omega]
    have hstate_after : ∀ m : ℕ,
        (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) (T₀ + 1 + m)).2 =
          (fun _ => false, fun _ => false) := by
      intro m
      induction m with
      | zero =>
        change (fun e =>
            (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) T₀).2.1 e && _,
          fun e =>
            (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) T₀).2.2 e &&
              (!(delayChainSys k).evalAt
                  (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) T₀).2.1 (Fin.last k) ||
                (goedel1Sys.evalAt
                  (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) T₀).2.2 () ^^
                  goedel1Sys.b e))) = (fun _ => false, fun _ => false)
        rw [hA_T₀]
        apply Prod.ext
        · funext e; rfl
        · funext ⟨⟩
          dsimp only
          rw [delayChainSys_evalAt, goedel1Sys_evalAt, hpref.2]
          rfl
      | succ m ih =>
        change (fun e =>
            (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) (T₀ + 1 + m)).2.1 e && _,
          fun e =>
            (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) (T₀ + 1 + m)).2.2 e && _) =
          (fun _ => false, fun _ => false)
        rw [ih]
        apply Prod.ext <;> (funext _; rfl)
    refine ⟨T₀, hT₀_eq, ?_, ?_, ?_⟩
    · intro N hN
      rw [forwardCapped_ticksSupplied]
      have hge : k + 1 ≤ MSys.ticks clk N := hT₀_ge.trans (ticks_mono clk hN)
      exact Nat.min_eq_left hge
    · intro n hn
      rw [forwardCapped_query]
      have hge : k + 1 ≤ MSys.ticks clk n := hT₀_ge.trans (ticks_mono clk hn)
      simp [show ¬ MSys.ticks clk n < k + 1 by omega]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      change ((delayChainSys k).evalAt
            (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) (T₀ + 1 + m)).2.1 (Fin.last k),
          goedel1Sys.evalAt
            (run (forwardCappedProto clk (k + 1)) (delayLoopSys k) (T₀ + 1 + m)).2.2 ()) =
        (true, true)
      rw [hstate_after m, delayChainSys_evalAt, goedel1Sys_evalAt]
      rfl
  refine ⟨⟨?_, fun hex => ?_⟩, hsuff⟩
  · intro hlift
    by_contra hno
    push Not at hno
    exact (delayLoop_drawsFrom_below_starved k hno (forwardCappedProto clk (k + 1))
      (forwardCapped_drawsFrom clk (k + 1) (delayLoopSys k))).2 hlift
  · obtain ⟨T₀, _, _, _, hsh⟩ := hsuff hex
    exact ⟨T₀ + 1, hsh⟩

/-- **Boundary case `k = 0` vs. `k ≥ 1` for the synchronous `asymCycleGraph`:**
under synchronous clocking `(fullClock, fullClock)`, repair fails at edges `0` and `1`
and `vertex0Clock` emits only a single tick at `t = 0`. That single tick already lifts
`delayLoopSys 0` permanently via `forwardCappedProto · 1` (charge `1`), whereas for
every `k ≥ 1` no adaptive protocol drawing from `vertex0Clock` can lift `delayLoopSys k`. -/
theorem asymCycle_sync_boundary_k0 :
    let Wsync := pairClock fullClock fullClock
    let clkSync := vertex0Clock asymPhaseTrueChan Wsync
    (¬ asymCycleGraph.equation ((asymCycleGraph.system asymPhaseTrueChan).limit Wsync) 0 ∧
      ¬ asymCycleGraph.equation ((asymCycleGraph.system asymPhaseTrueChan).limit Wsync) 1) ∧
    (∀ n, clkSync n = decide (n = 0)) ∧
    ((∀ N, 1 ≤ N → ticksSupplied (forwardCappedProto clkSync 1) (delayLoopSys 0) N = 1) ∧
      (∀ n, 1 ≤ n → (transcript (forwardCappedProto clkSync 1) (delayLoopSys 0) n).1 = false) ∧
      (∀ n, 2 ≤ n → shadow (forwardCappedProto clkSync 1) (delayLoopSys 0) n = (true, true)) ∧
      LiftsPermanently (forwardCappedProto clkSync 1) (delayLoopSys 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ (M : Type) (P : Protocol feedbackLoopFace M),
      DrawsFrom clkSync P (delayLoopSys k) →
      (∀ n, shadow P (delayLoopSys k) n = (false, false)) ∧
      ¬ LiftsPermanently P (delayLoopSys k)) := by
  let Wsync := pairClock fullClock fullClock
  let clkSync := vertex0Clock asymPhaseTrueChan Wsync
  have hsync_box0 : ∀ n, 1 ≤ n →
      (asymCycleGraph.system asymPhaseTrueChan).boxesAt Wsync n 0 = false := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => decide
    | succ m ih =>
      have ih' := ih (by omega)
      change ((asymCycleGraph.system asymPhaseTrueChan).boxesAt Wsync (m + 1) 0 && _) = false
      rw [ih']; rfl
  have hclk : ∀ n, clkSync n = decide (n = 0) := by
    intro n
    cases n with
    | zero => decide
    | succ m =>
      change (asymCycleGraph.system asymPhaseTrueChan).val Wsync (m + 1) 0 = false
      rw [MSys.val, asymCycleGraph.eval, hsync_box0 (m + 1) (by omega)]
      rfl
  have hticks : ∀ N, MSys.ticks clkSync N = if N = 0 then 0 else 1 := by
    intro N
    cases N with
    | zero => simp [ticks_zero]
    | succ m =>
      have hfilt : (Finset.range (m + 1)).filter (fun n => clkSync n = true) = {0} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hclk]
        constructor
        · rintro ⟨_, h⟩; simpa using h
        · rintro rfl; exact ⟨by omega, rfl⟩
      unfold MSys.ticks
      rw [hfilt]
      simp
  -- Prove directly using `T₀ = 1` via `delayLoop_forwardCapped_prefix`
  have hpref1 := delayLoop_forwardCapped_prefix 0 clkSync 1
    (fun n hn => by
      have hn0 : n = 0 := by omega
      rw [hn0, ticks_zero]
      omega) 1 le_rfl
  have hA1 : (run (forwardCappedProto clkSync 1) (delayLoopSys 0) 1).2.1 = fun _ => false := by
    rw [hpref1.1, hticks]
    funext e
    rw [delayChainSys_boxesAt_base]
    simp
  have hB1 : (run (forwardCappedProto clkSync 1) (delayLoopSys 0) 1).2.2 () = true := hpref1.2
  have hstate2 : ∀ n, 2 ≤ n →
      (run (forwardCappedProto clkSync 1) (delayLoopSys 0) n).2 =
        (fun _ => false, fun _ => false) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      change (fun e =>
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) 1).2.1 e && _,
        fun e =>
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) 1).2.2 e &&
            (!(delayChainSys 0).evalAt
                (run (forwardCappedProto clkSync 1) (delayLoopSys 0) 1).2.1 (Fin.last 0) ||
              (goedel1Sys.evalAt
                (run (forwardCappedProto clkSync 1) (delayLoopSys 0) 1).2.2 () ^^
                goedel1Sys.b e))) = (fun _ => false, fun _ => false)
      rw [hA1]
      apply Prod.ext
      · funext e; rfl
      · funext ⟨⟩
        dsimp only
        rw [delayChainSys_evalAt, goedel1Sys_evalAt, hB1]
        rfl
    | succ m ih =>
      have ih' := ih (by omega)
      change (fun e =>
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) (m + 2)).2.1 e && _,
        fun e =>
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) (m + 2)).2.2 e && _) =
        (fun _ => false, fun _ => false)
      rw [ih']
      apply Prod.ext <;> (funext _; rfl)
  refine ⟨asymCycle_sync_vs_dilated.1, hclk, ⟨?_, ?_, ?_, ⟨2, ?_⟩⟩, ?_⟩
  · intro N hN
    rw [forwardCapped_ticksSupplied, hticks]
    simp [show N ≠ 0 by omega]
  · intro n hn
    rw [forwardCapped_query, hticks]
    simp [show n ≠ 0 by omega]
  · intro n hn
    change ((delayChainSys 0).evalAt
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) n).2.1 (Fin.last 0),
        goedel1Sys.evalAt
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) n).2.2 ()) = (true, true)
    rw [hstate2 n hn, delayChainSys_evalAt, goedel1Sys_evalAt]
    rfl
  · intro n hn
    change ((delayChainSys 0).evalAt
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) n).2.1 (Fin.last 0),
        goedel1Sys.evalAt
          (run (forwardCappedProto clkSync 1) (delayLoopSys 0) n).2.2 ()) = (true, true)
    rw [hstate2 n hn, delayChainSys_evalAt, goedel1Sys_evalAt]
    rfl
  · intro k hk M P hdraw
    refine delayLoop_drawsFrom_below_starved k ?_ P hdraw
    intro N
    rw [hticks]
    split_ifs <;> omega

/-! ### Section 6: Exact Joint Repair-and-Lift Price Law on `asymCycleGraph` -/

/-- Exact correspondence between `asymPhaseVal b` on `Fin 5` and
`Parallaxis.Repair.Cycle.phase asymTwist b` on `ℕ`. -/
theorem asymPhaseVal_iff_phase (b : Bool) (i : Fin 5) :
    asymPhaseVal b i = true ↔ phase asymTwist b i.val := by
  have hc0 : count asymTwist 0 = 0 := rfl
  have hc1 : count asymTwist 1 = 1 := by unfold count; simp [asymTwist]
  have hc2 : count asymTwist 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, count_succ, hc1]
    simp [asymTwist]
  have hc3 : count asymTwist 3 = 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, count_succ, hc2]
    simp [asymTwist]
  have hc4 : count asymTwist 4 = 2 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, count_succ, hc3]
    simp [asymTwist]
  cases b <;> fin_cases i <;> simp [asymPhaseVal, phase, hc0, hc1, hc2, hc3, hc4]

/-- **Relating `asymCycleGraph` equations to the two `RepairPrice` phases:**
every vertex assignment solving all five erased equations of `asymCycleGraph` is
uniquely one of the two phases `asymPhaseVal true` or `asymPhaseVal false`. -/
theorem asymCycle_equation_iff_phase (x : Fin 5 → Bool) :
    (∀ i : Fin 5, asymCycleGraph.equation x i) ↔
      ∃! b : Bool, ∀ i : Fin 5, x i = asymPhaseVal b i := by
  constructor
  · intro heq
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h4 := heq 4
    dsimp [Graph.equation, Graph.sign, asymCycleGraph] at h0 h1 h2 h3 h4
    refine ⟨x 0, ?_, ?_⟩
    · intro i
      fin_cases i <;> cases hx0 : x 0 <;> simp_all [asymPhaseVal]
    · intro c hc
      have hc0 := hc 0
      cases c <;> simp [asymPhaseVal] at hc0 <;> exact hc0.symm
  · rintro ⟨b, hb, _⟩ i
    unfold Graph.equation Graph.sign
    rw [hb i, hb (asymCycleGraph.next i)]
    cases b <;> fin_cases i <;> decide

/-- **`asymPhaseTrueChan` cannot realize phase `false` at any fair schedule:**
edges `1` and `2` share channel `false`, so at their common first tick edge `2` has
not yet flipped and edge `1` dies irreversibly. -/
theorem asymPhaseTrueChan_cannot_realize_false (W2 : Bool → Clock)
    (hfair : Fair (Graph.ticks asymPhaseTrueChan W2)) :
    (asymCycleGraph.system asymPhaseTrueChan).limit W2 1 = false ∧
    ¬ (∀ i : Fin 5, (asymCycleGraph.system asymPhaseTrueChan).limit W2 i = asymPhaseVal false i) := by
  have hex : ∃ n, W2 false n = true := by
    obtain ⟨n, _, hn⟩ := hfair 1 0
    exact ⟨n, hn⟩
  classical
  let t := Nat.find hex
  have ht_true : W2 false t = true := Nat.find_spec hex
  have ht_min : ∀ m, m < t → W2 false m = false := by
    intro m hm
    have hne := Nat.find_min hex hm
    cases h : W2 false m
    · rfl
    · exact absurd h hne
  have hbox2_t : (asymCycleGraph.system asymPhaseTrueChan).boxesAt W2 t 2 = true := by
    suffices ∀ m, m ≤ t → (asymCycleGraph.system asymPhaseTrueChan).boxesAt W2 m 2 = true from
      this t le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have ih' := ih (by omega)
      have hm_f : W2 false m = false := ht_min m (by omega)
      change ((asymCycleGraph.system asymPhaseTrueChan).boxesAt W2 m 2 &&
          (!W2 false m || _)) = true
      rw [ih', hm_f]
      rfl
  have hbox1_dead : (asymCycleGraph.system asymPhaseTrueChan).boxesAt W2 (t + 1) 1 = false := by
    change ((asymCycleGraph.system asymPhaseTrueChan).boxesAt W2 t 1 &&
        (!W2 false t ||
          ((asymCycleGraph.system asymPhaseTrueChan).evalAt
            ((asymCycleGraph.system asymPhaseTrueChan).boxesAt W2 t) 2 ^^ true))) = false
    rw [ht_true, asymCycleGraph.eval, hbox2_t]
    simp [asymCycleGraph]
  have hdies1 : dies asymCycleGraph.next asymCycleGraph.twist
      (Graph.ticks asymPhaseTrueChan W2) 1 :=
    ⟨t + 1, (asymCycleGraph.bridge asymPhaseTrueChan W2 (t + 1) 1).mpr hbox1_dead⟩
  have hlim1 : (asymCycleGraph.system asymPhaseTrueChan).limit W2 1 = false := by
    rw [asymCycleGraph.final_value, decide_eq_true hdies1]
    rfl
  refine ⟨hlim1, ?_⟩
  intro hph
  have h1 := hph 1
  rw [hlim1] at h1
  exact Bool.noConfusion h1

/-- Complete exact behavior of `asymCycleGraph.system asymPhaseFalseChan` under
`asymPhaseFalseClocks a d` whenever `a + 4 ≤ d`. -/
theorem asymPhaseFalseClocks_behavior (a d : ℕ) (had : a + 4 ≤ d) :
    let W2 := asymPhaseFalseClocks a d
    let S := asymCycleGraph.system asymPhaseFalseChan
    Fair (Graph.ticks asymPhaseFalseChan W2) ∧
    (∀ D, Cap (Graph.ticks asymPhaseFalseChan W2) D ↔ d ≤ D) ∧
    (∀ n, S.val W2 n 0 = decide (n ≤ a)) ∧
    (∀ n, a + 4 ≤ n → ∀ i : Fin 5, S.val W2 n i = asymPhaseVal false i) ∧
    (∀ i : Fin 5, S.limit W2 i = asymPhaseVal false i) ∧
    (∀ i : Fin 5, asymCycleGraph.equation (S.limit W2) i) := by
  let W2 := asymPhaseFalseClocks a d
  let S := asymCycleGraph.system asymPhaseFalseChan
  have hfair : Fair (Graph.ticks asymPhaseFalseChan W2) := by
    intro i m
    refine ⟨max m d, le_max_left _ _, ?_⟩
    unfold Graph.ticks asymPhaseFalseChan W2 asymPhaseFalseClocks pairClock delayFromClock
    by_cases hi : i.val = 1
    · simp [hi]
    · simp [hi]; omega
  have hcap : ∀ D, Cap (Graph.ticks asymPhaseFalseChan W2) D ↔ d ≤ D := by
    intro D
    constructor
    · intro hc
      obtain ⟨n, hnD, hnt⟩ := hc 1
      change decide (d ≤ n) = true at hnt
      have hdn : d ≤ n := of_decide_eq_true hnt
      omega
    · intro hdD i
      refine ⟨d, hdD, ?_⟩
      unfold Graph.ticks asymPhaseFalseChan W2 asymPhaseFalseClocks pairClock delayFromClock
      by_cases hi : i.val = 1
      · simp [hi]
      · simp [hi]; omega
  have hboxes : ∀ n,
      S.boxesAt W2 n 0 = decide (n ≤ a) ∧
      S.boxesAt W2 n 1 = true ∧
      S.boxesAt W2 n 2 = decide (n ≤ a + 3) ∧
      S.boxesAt W2 n 3 = decide (n ≤ a + 2) ∧
      S.boxesAt W2 n 4 = decide (n ≤ a + 1) := by
    intro n
    induction n with
    | zero => simp [MSys.boxesAt]
    | succ n ih =>
      obtain ⟨h0, h1, h2, h3, h4⟩ := ih
      have heval : ∀ i : Fin 5, S.evalAt (S.boxesAt W2 n) i = S.boxesAt W2 n i := by
        intro i
        rw [asymCycleGraph.eval]
        simp [asymCycleGraph]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (S.boxesAt W2 n 0 &&
            (!delayFromClock a n || (S.evalAt (S.boxesAt W2 n) 1 ^^ true))) =
          decide (n + 1 ≤ a)
        rw [h0, heval 1, h1]
        unfold delayFromClock
        by_cases hna : n + 1 ≤ a
        · have h1' : n ≤ a := by omega
          have h2' : ¬ a ≤ n := by omega
          simp [hna, h1', h2']
        · by_cases h1' : n ≤ a
          · have h2' : a ≤ n := by omega
            simp [hna, h1', h2']
          · simp [hna, h1']
      · change (S.boxesAt W2 n 1 &&
            (!delayFromClock d n || (S.evalAt (S.boxesAt W2 n) 2 ^^ true))) = true
        rw [h1, heval 2, h2]
        unfold delayFromClock
        by_cases hdn : d ≤ n
        · have hne : ¬ n ≤ a + 3 := by omega
          simp [hdn, hne]
        · simp [hdn]
      · change (S.boxesAt W2 n 2 &&
            (!delayFromClock a n || (S.evalAt (S.boxesAt W2 n) 3 ^^ false))) =
          decide (n + 1 ≤ a + 3)
        rw [h2, heval 3, h3]
        unfold delayFromClock
        by_cases h1' : n + 1 ≤ a + 3
        · have h2' : n ≤ a + 3 := by omega
          have h3' : n ≤ a + 2 := by omega
          simp [h1', h2', h3']
        · by_cases h2' : n ≤ a + 3
          · have ha' : a ≤ n := by omega
            have h3' : ¬ n ≤ a + 2 := by omega
            simp [h1', h2', ha', h3']
          · simp [h1', h2']
      · change (S.boxesAt W2 n 3 &&
            (!delayFromClock a n || (S.evalAt (S.boxesAt W2 n) 4 ^^ false))) =
          decide (n + 1 ≤ a + 2)
        rw [h3, heval 4, h4]
        unfold delayFromClock
        by_cases h1' : n + 1 ≤ a + 2
        · have h2' : n ≤ a + 2 := by omega
          have h3' : n ≤ a + 1 := by omega
          simp [h1', h2', h3']
        · by_cases h2' : n ≤ a + 2
          · have ha' : a ≤ n := by omega
            have h3' : ¬ n ≤ a + 1 := by omega
            simp [h1', h2', ha', h3']
          · simp [h1', h2']
      · change (S.boxesAt W2 n 4 &&
            (!delayFromClock a n || (S.evalAt (S.boxesAt W2 n) 0 ^^ false))) =
          decide (n + 1 ≤ a + 1)
        rw [h4, heval 0, h0]
        unfold delayFromClock
        by_cases h1' : n + 1 ≤ a + 1
        · have h2' : n ≤ a + 1 := by omega
          have h3' : n ≤ a := by omega
          simp [h1', h2', h3']
        · by_cases h2' : n ≤ a + 1
          · have ha' : a ≤ n := by omega
            have h3' : ¬ n ≤ a := by omega
            simp [h1', h2', ha', h3']
          · simp [h1', h2']
  have hval_eq_box : ∀ n (i : Fin 5), S.val W2 n i = S.boxesAt W2 n i := by
    intro n i
    rw [MSys.val, asymCycleGraph.eval]
    simp [asymCycleGraph]
  have hval0 : ∀ n, S.val W2 n 0 = decide (n ≤ a) := fun n => by
    rw [hval_eq_box, (hboxes n).1]
  have hstab : ∀ n, a + 4 ≤ n → ∀ i : Fin 5, S.val W2 n i = asymPhaseVal false i := by
    intro n hn i
    rw [hval_eq_box]
    obtain ⟨h0, h1, h2, h3, h4⟩ := hboxes n
    fin_cases i
    · change S.boxesAt W2 n 0 = false
      rw [h0]; simp [show ¬ n ≤ a by omega]
    · exact h1
    · change S.boxesAt W2 n 2 = false
      rw [h2]; simp [show ¬ n ≤ a + 3 by omega]
    · change S.boxesAt W2 n 3 = false
      rw [h3]; simp [show ¬ n ≤ a + 2 by omega]
    · change S.boxesAt W2 n 4 = false
      rw [h4]; simp [show ¬ n ≤ a + 1 by omega]
  have hlim : ∀ i : Fin 5, S.limit W2 i = asymPhaseVal false i := by
    intro i
    obtain ⟨N, hN⟩ := S.eventually_eq_limit_vertex W2 i
    rw [← hN (max N (a + 4)) (le_max_left _ _)]
    exact hstab (max N (a + 4)) (le_max_right _ _) i
  have heq : ∀ i : Fin 5, asymCycleGraph.equation (S.limit W2) i :=
    (asymCycle_equation_iff_phase (S.limit W2)).mpr
      ⟨false, hlim, fun c hc => by
        have h0 := (hc 0).symm.trans (hlim 0)
        cases c <;> simp [asymPhaseVal] at h0 ⊢⟩
  exact ⟨hfair, hcap, hval0, hstab, hlim, heq⟩

/-- **Exact Joint Repair-and-Lift Price Law on `asymCycleGraph`:**
for every `k D : ℕ` and phase `b : Bool`, the following three conditions are equivalent:
1. Some arbitrary fair 5-edge schedule `W : Fin 5 → Clock` with `Cap D` repairs
   `asymCycleGraph.system id` in phase `b` AND some adaptive protocol `P` (with any
   memory `M`) drawing from `vertex0Clock id W` permanently lifts `delayLoopSys k`.
2. The explicit 2-clock assignment `asymPhaseChan b` admits a fair 2-clock schedule
   `W2 : Bool → Clock` with `Cap D` repairing `asymCycleGraph.system (asymPhaseChan b)`
   in phase `b` AND permanently lifting `delayLoopSys k` via
   `forwardCappedProto (vertex0Clock (asymPhaseChan b) W2) (k + 1)`.
3. `if b then 1 ≤ D else k + 4 ≤ D` (exact joint price `1` for phase `true` and
   `k + 4` for phase `false`, recovering the bare repair prices `1` and `4` at `k = 0`). -/
theorem asymCycle_joint_repair_and_lift_iff (k D : ℕ) (b : Bool) :
    ((∃ W : Fin 5 → Clock,
        Fair (Graph.ticks id W) ∧
        Cap (Graph.ticks id W) D ∧
        (∀ i : Fin 5, asymCycleGraph.equation ((asymCycleGraph.system id).limit W) i) ∧
        (∀ i : Fin 5, (asymCycleGraph.system id).limit W i = asymPhaseVal b i) ∧
        ∃ (M : Type) (P : Protocol feedbackLoopFace M),
          DrawsFrom (vertex0Clock id W) P (delayLoopSys k) ∧
          LiftsPermanently P (delayLoopSys k)) ↔
      (if b then 1 ≤ D else k + 4 ≤ D)) ∧
    ((∃ W2 : Bool → Clock,
        Fair (Graph.ticks (asymPhaseChan b) W2) ∧
        Cap (Graph.ticks (asymPhaseChan b) W2) D ∧
        (∀ i : Fin 5,
          asymCycleGraph.equation ((asymCycleGraph.system (asymPhaseChan b)).limit W2) i) ∧
        (∀ i : Fin 5,
          (asymCycleGraph.system (asymPhaseChan b)).limit W2 i = asymPhaseVal b i) ∧
        LiftsPermanently
          (forwardCappedProto (vertex0Clock (asymPhaseChan b) W2) (k + 1)) (delayLoopSys k)) ↔
      (if b then 1 ≤ D else k + 4 ≤ D)) := by
  -- Step 1: Lower bound `(1) → (3)` for arbitrary 5-edge fair schedules `W` and adaptive `P`
  have hlower :
      (∃ W : Fin 5 → Clock,
        Fair (Graph.ticks id W) ∧
        Cap (Graph.ticks id W) D ∧
        (∀ i : Fin 5, asymCycleGraph.equation ((asymCycleGraph.system id).limit W) i) ∧
        (∀ i : Fin 5, (asymCycleGraph.system id).limit W i = asymPhaseVal b i) ∧
        ∃ (M : Type) (P : Protocol feedbackLoopFace M),
          DrawsFrom (vertex0Clock id W) P (delayLoopSys k) ∧
          LiftsPermanently P (delayLoopSys k)) →
      (if b then 1 ≤ D else k + 4 ≤ D) := by
    rintro ⟨W, hfair, hcap, _, hlim, M, P, hdraw, hlift⟩
    classical
    cases b with
    | true =>
      simp only [ite_true]
      by_contra hD0
      have hDz : D = 0 := by omega
      obtain ⟨n, hn0, hnt⟩ := hcap 0
      have hnz : n = 0 := by omega
      subst hnz
      have hbox0_dead : (asymCycleGraph.system id).boxesAt W 1 0 = false := by
        change (true && (!W 0 0 ||
            ((asymCycleGraph.system id).evalAt (fun _ => true) 1 ^^ true))) = false
        have hw0 : W 0 0 = true := hnt
        rw [hw0, asymCycleGraph.eval]
        simp [asymCycleGraph]
      have hdies0 : dies asymCycleGraph.next asymCycleGraph.twist
          (Graph.ticks id W) 0 :=
        ⟨1, (asymCycleGraph.bridge id W 1 0).mpr hbox0_dead⟩
      have hlim0 : (asymCycleGraph.system id).limit W 0 = false := by
        rw [asymCycleGraph.final_value, decide_eq_true hdies0]; rfl
      have htrue0 := hlim 0
      rw [hlim0] at htrue0
      exact Bool.noConfusion htrue0
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      -- Extract `∃ N, k + 1 ≤ MSys.ticks (vertex0Clock id W) N` from `hdraw` + `hlift`
      have hex_ticks : ∃ N, k + 1 ≤ MSys.ticks (vertex0Clock id W) N := by
        by_contra hno
        push Not at hno
        exact (delayLoop_drawsFrom_below_starved k hno P hdraw).2 hlift
      -- Edge 1 survives forever in phase `false`
      have hnot_dies1 : ¬ dies asymCycleGraph.next asymCycleGraph.twist
          (Graph.ticks id W) 1 := by
        intro hd1
        have h1 := hlim 1
        rw [asymCycleGraph.final_value, decide_eq_true hd1] at h1
        exact Bool.noConfusion h1
      have hbox1_true : ∀ n, (asymCycleGraph.system id).boxesAt W n 1 = true := by
        intro n
        by_contra hne
        have hf : (asymCycleGraph.system id).boxesAt W n 1 = false := by
          cases h : (asymCycleGraph.system id).boxesAt W n 1
          · rfl
          · exact absurd h hne
        exact hnot_dies1 ⟨n, (asymCycleGraph.bridge id W n 1).mpr hf⟩
      -- Earliest tick `t₀` of edge `0`
      have h0_ex : ∃ n, W 0 n = true := by
        obtain ⟨n, _, hn⟩ := hfair 0 0
        exact ⟨n, hn⟩
      classical
      let t₀ := Nat.find h0_ex
      have ht₀_true : W 0 t₀ = true := Nat.find_spec h0_ex
      have ht₀_min : ∀ m, m < t₀ → W 0 m = false := by
        intro m hm
        have hne := Nat.find_min h0_ex hm
        cases h : W 0 m
        · rfl
        · exact absurd h hne
      -- Edge `0` has NOT flipped for any `n ≤ t₀`
      have hno_flip0 : ∀ n, n ≤ t₀ →
          ¬ Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
              (Graph.ticks id W) n 0 := by
        intro n hn
        induction n with
        | zero => exact id
        | succ n ih =>
          rintro (hprev | ⟨htick, _⟩)
          · exact ih (by omega) hprev
          · have hm := ht₀_min n (by omega)
            change W 0 n = true at htick
            rw [hm] at htick
            exact Bool.noConfusion htick
      -- Edge `0` dies at `t₀ + 1`, so `vertex0Clock id W n = false` for all `n ≥ t₀ + 1`
      have hbox0_dead : (asymCycleGraph.system id).boxesAt W (t₀ + 1) 0 = false := by
        change ((asymCycleGraph.system id).boxesAt W t₀ 0 &&
            (!W 0 t₀ || ((asymCycleGraph.system id).evalAt
              ((asymCycleGraph.system id).boxesAt W t₀) 1 ^^ true))) = false
        rw [ht₀_true, asymCycleGraph.eval, hbox1_true t₀]
        simp [asymCycleGraph]
      have hval0_false : ∀ n, t₀ + 1 ≤ n → vertex0Clock id W n = false := by
        intro n hn
        have hfl : Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
            (Graph.ticks id W) n 0 :=
          Parallaxis.Repair.stays _ _ _
            ((asymCycleGraph.bridge id W (t₀ + 1) 0).mpr hbox0_dead) hn
        have hbx : (asymCycleGraph.system id).boxesAt W n 0 = false :=
          (asymCycleGraph.bridge id W n 0).mp hfl
        unfold vertex0Clock
        rw [MSys.val, asymCycleGraph.eval, hbx]
        rfl
      -- Hence total ticks of `vertex0Clock id W` are at most `t₀ + 1`, forcing `k ≤ t₀`
      have hticks_le : ∀ N, MSys.ticks (vertex0Clock id W) N ≤ t₀ + 1 := by
        intro N
        have hsub : (Finset.range N).filter (fun m => vertex0Clock id W m = true) ⊆
            Finset.range (t₀ + 1) := by
          intro m hm
          have hmt := (Finset.mem_filter.mp hm).2
          rw [Finset.mem_range]
          by_contra hge
          have hf := hval0_false m (by omega)
          rw [hmt] at hf
          exact Bool.noConfusion hf
        exact (Finset.card_le_card hsub).trans (by simp)
      obtain ⟨N, hN⟩ := hex_ticks
      have hk_le_t₀ : k ≤ t₀ := by
        have := hticks_le N
        omega
      -- Propagation lower bounds through untwisted edges `4 → 3 → 2`
      have hno_flip_step : ∀ (i : Fin 5) (r : ℕ),
          ¬ asymCycleGraph.twist i →
          (∀ n, n ≤ r → ¬ Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
              (Graph.ticks id W) n (asymCycleGraph.next i)) →
          ∀ n, n ≤ r + 1 → ¬ Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
              (Graph.ticks id W) n i := by
        intro i r hntw hnext n hn
        induction n with
        | zero => exact id
        | succ n ih =>
          rintro (hprev | ⟨_, ⟨htw, _⟩ | ⟨_, hfn⟩⟩)
          · exact ih (by omega) hprev
          · exact hntw htw
          · exact hnext n (by omega) hfn
      have hno_flip4 : ∀ n, n ≤ t₀ + 1 →
          ¬ Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
              (Graph.ticks id W) n 4 :=
        hno_flip_step 4 t₀ (by unfold Graph.twist Graph.initial asymCycleGraph; decide) hno_flip0
      have hno_flip3 : ∀ n, n ≤ t₀ + 2 →
          ¬ Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
              (Graph.ticks id W) n 3 :=
        hno_flip_step 3 (t₀ + 1) (by unfold Graph.twist Graph.initial asymCycleGraph; decide)
          hno_flip4
      have hno_flip2 : ∀ n, n ≤ t₀ + 3 →
          ¬ Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
              (Graph.ticks id W) n 2 :=
        hno_flip_step 2 (t₀ + 2) (by unfold Graph.twist Graph.initial asymCycleGraph; decide)
          hno_flip3
      -- Edge `1` ticks by `D`; by `Parallaxis.Repair.required`, `flip n₁ 2` holds, so `t₀ + 4 ≤ n₁ ≤ D`
      obtain ⟨n₁, hn₁D, hn₁t⟩ := hcap 1
      have hflip2 : Parallaxis.Repair.flip asymCycleGraph.next asymCycleGraph.twist
          (Graph.ticks id W) n₁ 2 :=
        Parallaxis.Repair.required asymCycleGraph.next asymCycleGraph.twist
          (Graph.ticks id W) 1
          (by unfold Graph.twist Graph.initial asymCycleGraph; decide)
          hnot_dies1 n₁ hn₁t
      have ht₀4_le : t₀ + 4 ≤ n₁ := by
        by_contra hlt
        exact hno_flip2 n₁ (by omega) hflip2
      omega
  -- Step 2: Upper bound `(3) → (2)` via explicit 2-clock schedules
  have hupper :
      (if b then 1 ≤ D else k + 4 ≤ D) →
      ∃ W2 : Bool → Clock,
        Fair (Graph.ticks (asymPhaseChan b) W2) ∧
        Cap (Graph.ticks (asymPhaseChan b) W2) D ∧
        (∀ i : Fin 5,
          asymCycleGraph.equation ((asymCycleGraph.system (asymPhaseChan b)).limit W2) i) ∧
        (∀ i : Fin 5,
          (asymCycleGraph.system (asymPhaseChan b)).limit W2 i = asymPhaseVal b i) ∧
        LiftsPermanently
          (forwardCappedProto (vertex0Clock (asymPhaseChan b) W2) (k + 1)) (delayLoopSys k) := by
    intro hD
    cases b with
    | true =>
      simp only [ite_true] at hD
      refine ⟨pairClock fullClock (skipClock {0}), ?_, ?_, ?_, ?_, ?_⟩
      · intro i m
        refine ⟨m + 1, Nat.le_succ m, ?_⟩
        unfold Graph.ticks asymPhaseChan asymPhaseTrueChan pairClock fullClock skipClock
        by_cases hi : i.val = 0 <;> simp [hi]
      · intro i
        refine ⟨1, hD, ?_⟩
        unfold Graph.ticks asymPhaseChan asymPhaseTrueChan pairClock fullClock skipClock
        by_cases hi : i.val = 0 <;> simp [hi]
      · exact asymCycle_sync_vs_dilated.2.1
      · have hdil_cert : ∀ e,
            ¬ (asymCycleGraph.system asymPhaseTrueChan).boxAt
                (pairClock fullClock (skipClock {0})) e 2 ∨
              (asymCycleGraph.system asymPhaseTrueChan).lit
                (pairClock fullClock (skipClock {0})) e 2 := by
          decide
        intro i
        change (asymCycleGraph.system asymPhaseTrueChan).limit
            (pairClock fullClock (skipClock {0})) i = asymPhaseVal true i
        rw [MSys.limit_eq_of_cert _ _ hdil_cert i]
        fin_cases i <;> decide
      · rw [(delayLoop_forwardCapped_lifts_iff k _).1]
        have hclk_all : ∀ n,
            vertex0Clock (asymPhaseChan true) (pairClock fullClock (skipClock {0})) n = true :=
          (asymCycle_dilation_lifts_downstream_starvation 1 le_rfl).2.1
        refine ⟨k + 1, ?_⟩
        have hfull : vertex0Clock (asymPhaseChan true) (pairClock fullClock (skipClock {0})) =
            fullClock := funext hclk_all
        rw [hfull, ticks_fullClock]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hD
      have hbeh := asymPhaseFalseClocks_behavior k (k + 4) le_rfl
      refine ⟨asymPhaseFalseClocks k (k + 4), hbeh.1, (hbeh.2.1 D).mpr hD, hbeh.2.2.2.2.2,
        hbeh.2.2.2.2.1, ?_⟩
      rw [(delayLoop_forwardCapped_lifts_iff k _).1]
      refine ⟨k + 1, ?_⟩
      have hfilt : (Finset.range (k + 1)).filter
          (fun n => vertex0Clock (asymPhaseChan false) (asymPhaseFalseClocks k (k + 4)) n = true) =
          Finset.range (k + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hn
        have hv : vertex0Clock asymPhaseFalseChan (asymPhaseFalseClocks k (k + 4)) n =
            decide (n ≤ k) := hbeh.2.2.1 n
        change vertex0Clock asymPhaseFalseChan (asymPhaseFalseClocks k (k + 4)) n = true
        rw [hv]
        simp [show n ≤ k by omega]
      unfold MSys.ticks
      rw [hfilt, Finset.card_range]
  -- Step 3: Embedding `(2) → (1)` via `W i := W2 (asymPhaseChan b i)`
  have hembed :
      (∃ W2 : Bool → Clock,
        Fair (Graph.ticks (asymPhaseChan b) W2) ∧
        Cap (Graph.ticks (asymPhaseChan b) W2) D ∧
        (∀ i : Fin 5,
          asymCycleGraph.equation ((asymCycleGraph.system (asymPhaseChan b)).limit W2) i) ∧
        (∀ i : Fin 5,
          (asymCycleGraph.system (asymPhaseChan b)).limit W2 i = asymPhaseVal b i) ∧
        LiftsPermanently
          (forwardCappedProto (vertex0Clock (asymPhaseChan b) W2) (k + 1)) (delayLoopSys k)) →
      (∃ W : Fin 5 → Clock,
        Fair (Graph.ticks id W) ∧
        Cap (Graph.ticks id W) D ∧
        (∀ i : Fin 5, asymCycleGraph.equation ((asymCycleGraph.system id).limit W) i) ∧
        (∀ i : Fin 5, (asymCycleGraph.system id).limit W i = asymPhaseVal b i) ∧
        ∃ (M : Type) (P : Protocol feedbackLoopFace M),
          DrawsFrom (vertex0Clock id W) P (delayLoopSys k) ∧
          LiftsPermanently P (delayLoopSys k)) := by
    rintro ⟨W2, hfair, hcap, heq, hlim, hlift⟩
    let W : Fin 5 → Clock := fun i => W2 (asymPhaseChan b i)
    have hboxes_eq : ∀ n,
        (asymCycleGraph.system id).boxesAt W n =
        (asymCycleGraph.system (asymPhaseChan b)).boxesAt W2 n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        funext e
        change ((asymCycleGraph.system id).boxesAt W n e &&
            (!W e n || ((asymCycleGraph.system id).evalAt
              ((asymCycleGraph.system id).boxesAt W n) (asymCycleGraph.next e) ^^
              asymCycleGraph.b e))) =
          ((asymCycleGraph.system (asymPhaseChan b)).boxesAt W2 n e &&
            (!W2 (asymPhaseChan b e) n || ((asymCycleGraph.system (asymPhaseChan b)).evalAt
              ((asymCycleGraph.system (asymPhaseChan b)).boxesAt W2 n) (asymCycleGraph.next e) ^^
              asymCycleGraph.b e)))
        rw [ih, asymCycleGraph.eval, asymCycleGraph.eval]
    have hval_eq : ∀ n i,
        (asymCycleGraph.system id).val W n i =
        (asymCycleGraph.system (asymPhaseChan b)).val W2 n i := by
      intro n i
      unfold MSys.val
      rw [hboxes_eq n, asymCycleGraph.eval, asymCycleGraph.eval]
    have hlim_eq : ∀ i,
        (asymCycleGraph.system id).limit W i =
        (asymCycleGraph.system (asymPhaseChan b)).limit W2 i := by
      intro i
      obtain ⟨N₁, hN₁⟩ := (asymCycleGraph.system id).eventually_eq_limit_vertex W i
      obtain ⟨N₂, hN₂⟩ := (asymCycleGraph.system (asymPhaseChan b)).eventually_eq_limit_vertex W2 i
      rw [← hN₁ (max N₁ N₂) (le_max_left _ _), ← hN₂ (max N₁ N₂) (le_max_right _ _), hval_eq]
    have hclk_eq : vertex0Clock id W = vertex0Clock (asymPhaseChan b) W2 :=
      funext fun n => hval_eq n 0
    refine ⟨W, hfair, hcap, ?_, ?_, ℕ × ℕ,
      forwardCappedProto (vertex0Clock id W) (k + 1),
      forwardCapped_drawsFrom _ _ _, ?_⟩
    · intro i
      unfold Graph.equation
      rw [hlim_eq i, hlim_eq (asymCycleGraph.next i)]
      exact heq i
    · intro i
      rw [hlim_eq i]
      exact hlim i
    · rwa [hclk_eq]
  exact ⟨⟨hlower, fun hD => hembed (hupper hD)⟩, ⟨fun h2 => hlower (hembed h2), hupper⟩⟩

/-- **Discriminating equal-cap control (`a = 0, d = 5` vs. `a = 1, d = 5` on `delayLoopSys 1`):**
both 2-clock schedules on `asymCycleGraph.system asymPhaseFalseChan` have identical
least cap `5`, satisfy all five equations, reach the identical perfect phase `false`
(only vertex `1` true), and stabilize at tick `5` with equal graph values for all `n ≥ 5`.
Yet `a = 0` emits only tick `0` and leaves `delayLoopSys 1` permanently starved under
every adaptive protocol drawing from it (shadow `(false, false)` at tick `3` and forever),
whereas `a = 1` emits ticks `0` and `1`, charges `ticksSupplied = 2`, stops forwarding
from tick `2` onward, and permanently lifts `delayLoopSys 1` to `(true, true)` at tick `3`
and for all `n ≥ 3`. -/
theorem asymCycle_equal_cap_control :
    let W0 := asymPhaseFalseClocks 0 5
    let W1 := asymPhaseFalseClocks 1 5
    let S := asymCycleGraph.system asymPhaseFalseChan
    let clk0 := vertex0Clock asymPhaseFalseChan W0
    let clk1 := vertex0Clock asymPhaseFalseChan W1
    -- 1. Identical fairness, identical least cap 5, identical phase false & equations, equal values for n ≥ 5
    (Fair (Graph.ticks asymPhaseFalseChan W0) ∧
      Fair (Graph.ticks asymPhaseFalseChan W1) ∧
      (∀ D, Cap (Graph.ticks asymPhaseFalseChan W0) D ↔ 5 ≤ D) ∧
      (∀ D, Cap (Graph.ticks asymPhaseFalseChan W1) D ↔ 5 ≤ D) ∧
      (∀ i : Fin 5, S.limit W0 i = asymPhaseVal false i) ∧
      (∀ i : Fin 5, S.limit W1 i = asymPhaseVal false i) ∧
      (∀ i : Fin 5, asymCycleGraph.equation (S.limit W0) i) ∧
      (∀ i : Fin 5, asymCycleGraph.equation (S.limit W1) i) ∧
      (∀ n, 5 ≤ n → ∀ i : Fin 5, S.val W0 n i = S.val W1 n i)) ∧
    -- 2. Transient emitted vertex-0 tick streams
    ((∀ n, clk0 n = decide (n = 0)) ∧
      (∀ n, clk1 n = decide (n ≤ 1))) ∧
    -- 3. Opposite permanent feedback-loop outcomes on delayLoopSys 1 (including tick 3)
    ((∀ (M : Type) (P : Protocol feedbackLoopFace M),
        DrawsFrom clk0 P (delayLoopSys 1) →
        (∀ n, shadow P (delayLoopSys 1) n = (false, false)) ∧
        ¬ LiftsPermanently P (delayLoopSys 1)) ∧
      shadow (forwardCappedProto clk0 2) (delayLoopSys 1) 3 = (false, false) ∧
      (∀ N, 2 ≤ N → ticksSupplied (forwardCappedProto clk1 2) (delayLoopSys 1) N = 2) ∧
      (∀ n, 2 ≤ n → (transcript (forwardCappedProto clk1 2) (delayLoopSys 1) n).1 = false) ∧
      (∀ n, 3 ≤ n → shadow (forwardCappedProto clk1 2) (delayLoopSys 1) n = (true, true)) ∧
      LiftsPermanently (forwardCappedProto clk1 2) (delayLoopSys 1)) := by
  have h0 := asymPhaseFalseClocks_behavior 0 5 (by norm_num)
  have h1 := asymPhaseFalseClocks_behavior 1 5 (by norm_num)
  let W0 := asymPhaseFalseClocks 0 5
  let W1 := asymPhaseFalseClocks 1 5
  let clk0 := vertex0Clock asymPhaseFalseChan W0
  let clk1 := vertex0Clock asymPhaseFalseChan W1
  have hclk0 : ∀ n, clk0 n = decide (n = 0) := fun n => by
    have hv := h0.2.2.1 n
    change (asymCycleGraph.system asymPhaseFalseChan).val (asymPhaseFalseClocks 0 5) n 0 =
      decide (n = 0)
    rw [hv]
    cases n <;> simp
  have hclk1 : ∀ n, clk1 n = decide (n ≤ 1) := h1.2.2.1
  have hticks0 : ∀ N, MSys.ticks clk0 N < 2 := by
    intro N
    have hsub : (Finset.range N).filter (fun m => clk0 m = true) ⊆ {0} := by
      intro m hm
      have hmt := (Finset.mem_filter.mp hm).2
      rw [hclk0] at hmt
      rw [Finset.mem_singleton]
      exact of_decide_eq_true hmt
    have hle : MSys.ticks clk0 N ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hticks1 : ∀ N, MSys.ticks clk1 N = min N 2 := by
    intro N
    induction N with
    | zero => simp [ticks_zero]
    | succ N ih =>
      rw [ticks_succ, ih, hclk1]
      by_cases h : N ≤ 1 <;> simp [h] <;> omega
  have hpref1 := delayLoop_forwardCapped_prefix 1 clk1 2
    (fun n hn => by rw [hticks1]; omega) 2 le_rfl
  have hA2 : (run (forwardCappedProto clk1 2) (delayLoopSys 1) 2).2.1 = fun _ => false := by
    rw [hpref1.1, hticks1]
    funext e
    rw [delayChainSys_boxesAt_base]
    simp [show ¬ 2 ≤ e.val by omega]
  have hB2 : (run (forwardCappedProto clk1 2) (delayLoopSys 1) 2).2.2 () = true := hpref1.2
  have hstate3 : ∀ n, 3 ≤ n →
      (run (forwardCappedProto clk1 2) (delayLoopSys 1) n).2 =
        (fun _ => false, fun _ => false) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      change (fun e =>
          (run (forwardCappedProto clk1 2) (delayLoopSys 1) 2).2.1 e && _,
        fun e =>
          (run (forwardCappedProto clk1 2) (delayLoopSys 1) 2).2.2 e &&
            (!(delayChainSys 1).evalAt
                (run (forwardCappedProto clk1 2) (delayLoopSys 1) 2).2.1 (Fin.last 1) ||
              (goedel1Sys.evalAt
                (run (forwardCappedProto clk1 2) (delayLoopSys 1) 2).2.2 () ^^
                goedel1Sys.b e))) = (fun _ => false, fun _ => false)
      rw [hA2]
      apply Prod.ext
      · funext e; rfl
      · funext ⟨⟩
        dsimp only
        rw [delayChainSys_evalAt, goedel1Sys_evalAt, hB2]
        rfl
    | succ m ih =>
      have ih' := ih (by omega)
      change (fun e =>
          (run (forwardCappedProto clk1 2) (delayLoopSys 1) (m + 3)).2.1 e && _,
        fun e =>
          (run (forwardCappedProto clk1 2) (delayLoopSys 1) (m + 3)).2.2 e && _) =
        (fun _ => false, fun _ => false)
      rw [ih']
      apply Prod.ext <;> (funext _; rfl)
  have hsh3 : ∀ n, 3 ≤ n →
      shadow (forwardCappedProto clk1 2) (delayLoopSys 1) n = (true, true) := by
    intro n hn
    change ((delayChainSys 1).evalAt
          (run (forwardCappedProto clk1 2) (delayLoopSys 1) n).2.1 (Fin.last 1),
        goedel1Sys.evalAt
          (run (forwardCappedProto clk1 2) (delayLoopSys 1) n).2.2 ()) = (true, true)
    rw [hstate3 n hn, delayChainSys_evalAt, goedel1Sys_evalAt]
    rfl
  refine ⟨⟨h0.1, h1.1, h0.2.1, h1.2.1, h0.2.2.2.2.1, h1.2.2.2.2.1,
      h0.2.2.2.2.2, h1.2.2.2.2.2, ?_⟩,
    ⟨hclk0, hclk1⟩,
    ⟨fun M P hdraw => delayLoop_drawsFrom_below_starved 1 hticks0 P hdraw,
      (delayLoop_drawsFrom_below_starved 1 hticks0 (forwardCappedProto clk0 2)
        (forwardCapped_drawsFrom clk0 2 (delayLoopSys 1))).1 3,
      ?_, ?_, hsh3, ⟨3, hsh3⟩⟩⟩
  · intro n hn i
    rw [h0.2.2.2.1 n (by omega) i, h1.2.2.2.1 n (by omega) i]
  · intro N hN
    rw [forwardCapped_ticksSupplied, hticks1]
    omega
  · intro n hn
    rw [forwardCapped_query, hticks1]
    simp [show ¬ min n 2 < 2 by omega]

end Synora.ClockCatalysis
