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
3. **Periodic cycle clock-dilation thresholds (`Parallaxis.RepairPrice`,
   `asymTwist_dilation_thresholds`, `asymCycle_sync_vs_dilated`):**
   - On `asymTwist` (`k = 5`, twists at `0, 1`), `price asymTwist 5 true = 1` and
     `price asymTwist 5 false = 4`: `D = 0` admits no perfect repair, `D = 1` repairs
     phase `true` while failing phase `false`, and `D = 4` repairs both phases.
   - Realized on `msysFace (Fin 5)` by `asymCycleGraph`: synchronous `fullClock` breaks
     both twisted equations, whereas `D = 1` dilation `(fullClock, skipClock {0})` solves
     every equation and separates the two faces passively.
   - Connects directly to `Parallaxis.Repair.Cycle.period_floor` (`2 ^ n.factorization 2`,
     evaluating to `4` at `n = 12`).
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

end Synora.ClockCatalysis
