module

public import Synora.ReadMoveReciprocity

/-!
# Predictive Closed-Loop Starvation and Unframed vs. Framed Reading Invariance

Resolves D25 and D26 directly on `Synora.Face`:

1. **Predictive Solo-Trace Supply Criterion & Counterexample to Rigidity Converse (D25):**
   - `mutual_tick_invariant`: for every mutual 1-clock pair `(A, outA)` ↔ `(B, outB)`,
     `ticks (soloTrace A outA) (ticks clockFromB n) = ticks (soloTrace B outB) (ticks clockFromA n)`
     at every tick `n`.
   - `mutual_supply_iff_solo_marks`: predicts infinite supply **solely** from the solo traces
     `f := soloTrace A outA` and `g := soloTrace B outB` BEFORE running the closed loop:
     - `IsInfinite clockFromB ↔ Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks f ⊆ trueMarks g`,
     - `IsInfinite clockFromA ↔ Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks g ⊆ trueMarks f`,
     - `IsInfinite clockFromB ∧ IsInfinite clockFromA ↔ Disjoint (falseMarks f) (falseMarks g) ∧ IsInfinite f ∧ IsInfinite g`.
   - `mutual_freeze_snapshot_of_common_mark` and `mutual_freeze_snapshot_of_fewer_truths`:
     exact freeze-time and snapshot indices `(i*, j*)` in both finite-supply failure regimes
     (common false mark vs. disjoint false marks with strictly fewer solo truths in `g`).
   - `oneWay_vs_mutual_timeWarp`: exact comparison between `A` on `B`'s solo stream
     (`msysFaceSystem A (constClock (soloTrace B outB))`) and closed-loop `mutualFaceA`,
     giving the least separating `(n*, v*)` whenever the closed loop alters `A`'s transcript.
   - `oneTick_converse_counterexample`: `(true1Sys, oneTickSys)` delivers exactly one tick
     (`¬ IsInfinite clockFromB`, `clockFromB 0 = true`, `∀ n ≥ 1, clockFromB n = false`),
     yet `true1Sys` preserves every limit, every hole, and full face equivalence to `fullClock`—
     cleanly separating finite supply from loss of limit/hole or transcript change.
   - `goedel_onset_separation`: pins the exact Gödel onset times (`0`, `1`, `2`): mutual,
     `fullClock`, and one-way solo clocking all agree at tick `0`; mutual first separates from
     `fullClock` at tick `1` (while still agreeing with one-way at tick `1`); and mutual first
     separates from one-way solo clocking at tick `2`.

2. **Unframed Silence vs. Trace-Preserving Framed Separation (D26):**
   - `unframed_frameFace_equiv`: for ANY `F`, `T : F → Prop`, and `B : F` (without even assuming
     soundness of `fun _ => T B`), `FaceEquiv (UnframedProtocols F) (frameFaceSystem T B)
     (frameFaceSystem (fun _ => T B) B)`.
   - `noncanonical_unframed_silent_yet_passive_framed_splits`: for every sound noncanonical
     reading `R : L.Sound P T`, `UnframedProtocols F` cannot separate `frameFaceSystem T B` from
     the constant reading `frameFaceSystem (fun _ => T B) B` at any `B`, yet a SINGLE valid `D`
     makes the two fixed 1-state passive trace-preserving framed protocols `passiveImpProto L D`
     and `passiveConjProto L D` produce opposite shadows (`true` vs. `false`) uniformly in `B`.
   - `unframed_vs_canonical_framing_hierarchy`: pairs the unframed silence law, the noncanonical
     arithmetic passive framed split (`Rank.Reading ℕ`), and full canonical invariance across ALL
     `TracePreservingFrames Quant.levels` (`Quant.exists_reading_levels`).
-/

@[expose] public section

namespace Synora.ReadMoveReciprocity

open Parallaxis Parallaxis.MSys Synora.ClockCatalysis

/-! ### Section 1: D25 — Predictive Solo-Trace Starvation Criterion & Counterexample -/

section PredictiveStarvation

private theorem ticks_step (W : Clock) (i : ℕ) :
    ticks W (i + 1) = ticks W i + if W i = true then 1 else 0 := by
  unfold ticks
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem ticks_succ_of_true {W : Clock} {i : ℕ} (h : W i = true) :
    ticks W (i + 1) = ticks W i + 1 := by
  rw [ticks_step, ite_eq_left h]

private theorem ticks_succ_of_false {W : Clock} {i : ℕ} (h : W i = false) :
    ticks W (i + 1) = ticks W i := by
  rw [ticks_step, h]; simp

private theorem ticks_mono (W : Clock) {i j : ℕ} (h : i ≤ j) : ticks W i ≤ ticks W j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      cases hw : W j
      · rw [ticks_succ_of_false hw]; exact h1
      · rw [ticks_succ_of_true hw]; omega

private theorem ticks_le_self (W : Clock) (i : ℕ) : ticks W i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    cases hw : W i
    · rw [ticks_succ_of_false hw]; omega
    · rw [ticks_succ_of_true hw]; omega

private theorem sub_ticks_mono (W : Clock) {i j : ℕ} (h : i ≤ j) :
    i - ticks W i ≤ j - ticks W j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      have hle := ticks_le_self W j
      cases hw : W j
      · rw [ticks_succ_of_false hw]; omega
      · rw [ticks_succ_of_true hw]; omega

private theorem isInfinite_iff_ticks_unbounded (W : Clock) :
    IsInfinite W ↔ ∀ M : ℕ, ∃ n : ℕ, M ≤ ticks W n := by
  constructor
  · intro hinf M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hnk, hk⟩ := hinf n
      refine ⟨k + 1, ?_⟩
      rw [ticks_succ_of_true hk]
      have := ticks_mono W hnk
      omega
  · intro hunb k
    obtain ⟨n, hn⟩ := hunb (ticks W k + 1)
    by_contra hall
    push Not at hall
    have hconst : ∀ m ≥ k, ticks W m = ticks W k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have hmf : W m = false := Bool.eq_false_iff.mpr (hall m hm)
        rw [ticks_succ_of_false hmf, ih]
    rcases le_or_gt k n with hkn | hnk
    · rw [hconst n hkn] at hn; omega
    · have := ticks_mono W (le_of_lt hnk); omega

private theorem trueMarks_downward {f : Clock} {j m : ℕ} (h : m < ticks f j) :
    m ∈ trueMarks f := by
  induction j with
  | zero => simp [ticks] at h
  | succ j ih =>
    cases hfj : f j with
    | false =>
      rw [ticks_succ_of_false hfj] at h
      exact ih h
    | true =>
      rw [ticks_succ_of_true hfj] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
      · exact ⟨j, hfj, rfl⟩
      · exact ih hlt

private theorem isInfinite_iff_trueMarks_univ (f : Clock) :
    IsInfinite f ↔ trueMarks f = Set.univ := by
  rw [isInfinite_iff_ticks_unbounded]
  constructor
  · intro hunb
    ext m
    simp only [Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := hunb (m + 1)
    exact trueMarks_downward (j := n) (by omega)
  · intro huniv M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M _ =>
      have hm : M ∈ trueMarks f := by rw [huniv]; trivial
      obtain ⟨i, hfi, hti⟩ := hm
      refine ⟨i + 1, ?_⟩
      rw [ticks_succ_of_true hfi, hti]

private theorem discrete_ivt_step {a : ℕ → ℕ} (h0 : a 0 = 0)
    (hstep : ∀ n, a (n + 1) = a n ∨ a (n + 1) = a n + 1) {i : ℕ}
    (hgt : ∃ n, i < a n) :
    ∃ n, a n = i ∧ a (n + 1) = i + 1 := by
  classical
  let m := Nat.find hgt
  have hm_gt : i < a m := Nat.find_spec hgt
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [this, h0] at hm_gt
    omega
  let n := m - 1
  have hn_succ : n + 1 = m := Nat.sub_add_cancel hm_pos
  have hn_le : a n ≤ i := Nat.le_of_not_lt (Nat.find_min hgt (by omega))
  rcases hstep n with heq | hinc
  · rw [hn_succ] at heq; omega
  · rw [hn_succ] at hinc
    refine ⟨n, by omega, ?_⟩
    rw [hn_succ]; omega

variable {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA] [Fintype EB] [DecidableEq VB]

private theorem clockFromB_eq_solo (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) (n : ℕ) :
    clockFromB A outA B outB n = soloTrace B outB (ticks (clockFromA A outA B outB) n) :=
  (mutual_timeWarp A outA B outB n).2 outB

private theorem clockFromA_eq_solo (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) (n : ℕ) :
    clockFromA A outA B outB n = soloTrace A outA (ticks (clockFromB A outA B outB) n) :=
  (mutual_timeWarp A outA B outB n).1 outA

/-- **Mutual Solo-Tick Invariant (D25):**
at every tick `n` of a mutually clocked 1-clock pair `(A, outA) ⇌ (B, outB)`, the cumulative
solo-true count of `A` up to `ticks clockFromB n` equals the cumulative solo-true count of `B`
up to `ticks clockFromA n`. -/
theorem mutual_tick_invariant (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) (n : ℕ) :
    ticks (soloTrace A outA) (ticks (clockFromB A outA B outB) n) =
      ticks (soloTrace B outB) (ticks (clockFromA A outA B outB) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hf : soloTrace A outA (ticks (clockFromB A outA B outB) n) <;>
      cases hg : soloTrace B outB (ticks (clockFromA A outA B outB) n)
    · have hA : clockFromA A outA B outB n = false := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = false := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_false hB, ticks_succ_of_false hA]; exact ih
    · have hA : clockFromA A outA B outB n = false := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = true := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_true hB, ticks_succ_of_false hA, ticks_succ_of_false hf]; exact ih
    · have hA : clockFromA A outA B outB n = true := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = false := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_false hB, ticks_succ_of_true hA, ticks_succ_of_false hg]; exact ih
    · have hA : clockFromA A outA B outB n = true := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = true := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_true hB, ticks_succ_of_true hA, ticks_succ_of_true hf,
        ticks_succ_of_true hg, ih]

private theorem mutual_bounded_by_common_falseMark (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) {i j m : ℕ}
    (hf : soloTrace A outA i = false) (htf : ticks (soloTrace A outA) i = m)
    (hg : soloTrace B outB j = false) (htg : ticks (soloTrace B outB) j = m) (n : ℕ) :
    ticks (clockFromB A outA B outB) n ≤ i ∧ ticks (clockFromA A outA B outB) n ≤ j := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    have hinv := mutual_tick_invariant A outA B outB n
    constructor
    · cases hgb : soloTrace B outB (ticks (clockFromA A outA B outB) n) with
      | false =>
        rw [ticks_succ_of_false ((clockFromB_eq_solo A outA B outB n).trans hgb)]; exact ha
      | true =>
        rw [ticks_succ_of_true ((clockFromB_eq_solo A outA B outB n).trans hgb)]
        rcases Nat.eq_or_lt_of_le ha with heq | hlt
        · exfalso
          rw [heq, htf] at hinv
          rcases Nat.eq_or_lt_of_le hb with hbeq | hblt
          · rw [hbeq, hg] at hgb; cases hgb
          · have hmono := ticks_mono (soloTrace B outB) (Nat.succ_le_of_lt hblt)
            rw [ticks_succ_of_true hgb, ← hinv, htg] at hmono
            omega
        · exact Nat.succ_le_of_lt hlt
    · cases hfa : soloTrace A outA (ticks (clockFromB A outA B outB) n) with
      | false =>
        rw [ticks_succ_of_false ((clockFromA_eq_solo A outA B outB n).trans hfa)]; exact hb
      | true =>
        rw [ticks_succ_of_true ((clockFromA_eq_solo A outA B outB n).trans hfa)]
        rcases Nat.eq_or_lt_of_le hb with heq | hlt
        · exfalso
          rw [heq, htg] at hinv
          rcases Nat.eq_or_lt_of_le ha with haeq | halt
          · rw [haeq, hf] at hfa; cases hfa
          · have hmono := ticks_mono (soloTrace A outA) (Nat.succ_le_of_lt halt)
            rw [ticks_succ_of_true hfa, hinv, htf] at hmono
            omega
        · exact Nat.succ_le_of_lt hlt

private theorem mutual_lyapunov (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) (n : ℕ)
    (hno : ∀ k < n,
      ¬ (soloTrace A outA (ticks (clockFromB A outA B outB) k) = false ∧
         soloTrace B outB (ticks (clockFromA A outA B outB) k) = false)) :
    ticks (clockFromB A outA B outB) n + ticks (clockFromA A outA B outB) n =
      n + ticks (soloTrace A outA) (ticks (clockFromB A outA B outB) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun k hk => hno k (Nat.lt_succ_of_lt hk)
    have hkn := hno n (Nat.lt_succ_self n)
    cases hf : soloTrace A outA (ticks (clockFromB A outA B outB) n) <;>
      cases hg : soloTrace B outB (ticks (clockFromA A outA B outB) n)
    · exact absurd ⟨hf, hg⟩ hkn
    · have hA : clockFromA A outA B outB n = false := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = true := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_true hB, ticks_succ_of_false hA, ticks_succ_of_false hf]; omega
    · have hA : clockFromA A outA B outB n = true := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = false := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_false hB, ticks_succ_of_true hA]; omega
    · have hA : clockFromA A outA B outB n = true := (clockFromA_eq_solo A outA B outB n).trans hf
      have hB : clockFromB A outA B outB n = true := (clockFromB_eq_solo A outA B outB n).trans hg
      rw [ticks_succ_of_true hB, ticks_succ_of_true hA, ticks_succ_of_true hf]; omega

/-- **Predictive Solo-Trace Supply Criterion (D25):**
predicts infinite supply of `clockFromB` and `clockFromA` **purely from the solo traces**
`f := soloTrace A outA` and `g := soloTrace B outB` without running the closed loop:
1. `IsInfinite clockFromB ↔ Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks f ⊆ trueMarks g`.
2. `IsInfinite clockFromA ↔ Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks g ⊆ trueMarks f`.
3. Both clocks stay live iff `Disjoint (falseMarks f) (falseMarks g) ∧ IsInfinite f ∧ IsInfinite g`. -/
theorem mutual_supply_iff_solo_marks (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) :
    let f := soloTrace A outA
    let g := soloTrace B outB
    (IsInfinite (clockFromB A outA B outB) ↔
      Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks f ⊆ trueMarks g) ∧
    (IsInfinite (clockFromA A outA B outB) ↔
      Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks g ⊆ trueMarks f) ∧
    ((IsInfinite (clockFromB A outA B outB) ∧ IsInfinite (clockFromA A outA B outB)) ↔
      Disjoint (falseMarks f) (falseMarks g) ∧ IsInfinite f ∧ IsInfinite g) := by
  intro f g
  let a : ℕ → ℕ := ticks (clockFromB A outA B outB)
  let b : ℕ → ℕ := ticks (clockFromA A outA B outB)
  have hB : IsInfinite (clockFromB A outA B outB) ↔
      Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks f ⊆ trueMarks g := by
    rw [isInfinite_iff_ticks_unbounded]
    constructor
    · intro hunb
      constructor
      · rw [Set.disjoint_left]
        intro m ⟨i, hfi, hti⟩ ⟨j, hgj, htj⟩
        obtain ⟨n, hn⟩ := hunb (i + 1)
        have hbd := (mutual_bounded_by_common_falseMark A outA B outB hfi hti hgj htj n).1
        omega
      · intro m ⟨i, hfi, hti⟩
        have hstep : ∀ n, a (n + 1) = a n ∨ a (n + 1) = a n + 1 := fun n => by
          dsimp only [a]
          cases hc : clockFromB A outA B outB n
          · exact Or.inl (ticks_succ_of_false hc)
          · exact Or.inr (ticks_succ_of_true hc)
        obtain ⟨n, hna, hna1⟩ := discrete_ivt_step (a := a) rfl hstep
          (by obtain ⟨N, hN⟩ := hunb (i + 1); exact ⟨N, by change i < ticks _ N; omega⟩)
        have hgb : g (b n) = true := by
          cases hg' : g (b n) with
          | true => rfl
          | false =>
            have h0 : a (n + 1) = a n :=
              ticks_succ_of_false ((clockFromB_eq_solo A outA B outB n).trans hg')
            omega
        have hinv := mutual_tick_invariant A outA B outB n
        exact ⟨b n, hgb, by dsimp only [f, g, a, b] at *; rw [← hinv, hna, hti]⟩
    · rintro ⟨hdisj, hsub⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨M, hM⟩ := hnot
      have hstab : ∃ N, ∀ n ≥ N, a n = a N := by
        have hex : ∃ k ≤ M, (∃ N, a N = k) ∧ ∀ n, a n ≤ k := by
          classical
          let S : Finset ℕ := (Finset.range (M + 1)).filter fun k => ∃ n, a n = k
          have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), 0, rfl⟩⟩
          let k := S.max' hne
          have hk_mem := S.max'_mem hne
          rw [Finset.mem_filter] at hk_mem
          refine ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk_mem.1), hk_mem.2, fun n => ?_⟩
          have han_mem : a n ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (hM n)), n, rfl⟩
          exact S.le_max' (a n) han_mem
        obtain ⟨k, _, ⟨N, hN⟩, hle⟩ := hex
        refine ⟨N, fun n hn => le_antisymm (hN ▸ hle n) (ticks_mono _ hn)⟩
      obtain ⟨N, hN⟩ := hstab
      have hg_false : ∀ n ≥ N, g (b n) = false := by
        intro n hn
        cases hg' : g (b n) with
        | false => rfl
        | true =>
          have h1 : a (n + 1) = a n + 1 :=
            ticks_succ_of_true ((clockFromB_eq_solo A outA B outB n).trans hg')
          have h2 := hN (n + 1) (by omega)
          have h3 := hN n hn
          omega
      have hf_true : f (a N) = true := by
        cases hfa : f (a N) with
        | true => rfl
        | false =>
          exfalso
          have hinv := mutual_tick_invariant A outA B outB N
          exact (Set.disjoint_left.mp hdisj) ⟨a N, hfa, rfl⟩ ⟨b N, hg_false N le_rfl, hinv.symm⟩
      have hm_in_g : ticks f (a N) ∈ trueMarks g := hsub ⟨a N, hf_true, rfl⟩
      obtain ⟨j, hgj, htj⟩ := hm_in_g
      have hb_inc : ∀ k : ℕ, b (N + k) = b N + k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc]
          have hfa : clockFromA A outA B outB (N + k) = true := by
            rw [clockFromA_eq_solo]
            change f (a (N + k)) = true
            rw [hN (N + k) (by omega), hf_true]
          have h1 : b (N + k + 1) = b (N + k) + 1 := ticks_succ_of_true hfa
          omega
      have hinvN := mutual_tick_invariant A outA B outB N
      rcases le_or_gt (b N) j with hle | hgt
      · have hbn := hb_inc (j - b N)
        rw [Nat.add_sub_cancel' hle] at hbn
        have hfalse := hg_false (N + (j - b N)) (by omega)
        rw [hbn, hgj] at hfalse
        cases hfalse
      · have hmono := ticks_mono g (Nat.succ_le_of_lt hgt)
        rw [ticks_succ_of_true hgj, htj] at hmono
        change ticks f (a N) = ticks g (b N) at hinvN
        omega
  have hA : IsInfinite (clockFromA A outA B outB) ↔
      Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks g ⊆ trueMarks f := by
    rw [isInfinite_iff_ticks_unbounded]
    constructor
    · intro hunb
      constructor
      · rw [Set.disjoint_left]
        intro m ⟨i, hfi, hti⟩ ⟨j, hgj, htj⟩
        obtain ⟨n, hn⟩ := hunb (j + 1)
        have hbd := (mutual_bounded_by_common_falseMark A outA B outB hfi hti hgj htj n).2
        omega
      · intro m ⟨j, hgj, htj⟩
        have hstep : ∀ n, b (n + 1) = b n ∨ b (n + 1) = b n + 1 := fun n => by
          dsimp only [b]
          cases hc : clockFromA A outA B outB n
          · exact Or.inl (ticks_succ_of_false hc)
          · exact Or.inr (ticks_succ_of_true hc)
        obtain ⟨n, hnb, hnb1⟩ := discrete_ivt_step (a := b) rfl hstep
          (by obtain ⟨N, hN⟩ := hunb (j + 1); exact ⟨N, by change j < ticks _ N; omega⟩)
        have hfa : f (a n) = true := by
          cases hf' : f (a n) with
          | true => rfl
          | false =>
            have h0 : b (n + 1) = b n :=
              ticks_succ_of_false ((clockFromA_eq_solo A outA B outB n).trans hf')
            omega
        have hinv := mutual_tick_invariant A outA B outB n
        exact ⟨a n, hfa, by dsimp only [f, g, a, b] at *; rw [hinv, hnb, htj]⟩
    · rintro ⟨hdisj, hsub⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨M, hM⟩ := hnot
      have hstab : ∃ N, ∀ n ≥ N, b n = b N := by
        have hex : ∃ k ≤ M, (∃ N, b N = k) ∧ ∀ n, b n ≤ k := by
          classical
          let S : Finset ℕ := (Finset.range (M + 1)).filter fun k => ∃ n, b n = k
          have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), 0, rfl⟩⟩
          let k := S.max' hne
          have hk_mem := S.max'_mem hne
          rw [Finset.mem_filter] at hk_mem
          refine ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk_mem.1), hk_mem.2, fun n => ?_⟩
          have hbn_mem : b n ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (hM n)), n, rfl⟩
          exact S.le_max' (b n) hbn_mem
        obtain ⟨k, _, ⟨N, hN⟩, hle⟩ := hex
        refine ⟨N, fun n hn => le_antisymm (hN ▸ hle n) (ticks_mono _ hn)⟩
      obtain ⟨N, hN⟩ := hstab
      have hf_false : ∀ n ≥ N, f (a n) = false := by
        intro n hn
        cases hf' : f (a n) with
        | false => rfl
        | true =>
          have h1 : b (n + 1) = b n + 1 :=
            ticks_succ_of_true ((clockFromA_eq_solo A outA B outB n).trans hf')
          have h2 := hN (n + 1) (by omega)
          have h3 := hN n hn
          omega
      have hg_true : g (b N) = true := by
        cases hgb : g (b N) with
        | true => rfl
        | false =>
          exfalso
          have hinv := mutual_tick_invariant A outA B outB N
          exact (Set.disjoint_left.mp hdisj) ⟨a N, hf_false N le_rfl, rfl⟩ ⟨b N, hgb, hinv.symm⟩
      have hm_in_f : ticks g (b N) ∈ trueMarks f := hsub ⟨b N, hg_true, rfl⟩
      obtain ⟨i, hfi, hti⟩ := hm_in_f
      have ha_inc : ∀ k : ℕ, a (N + k) = a N + k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc]
          have hgb : clockFromB A outA B outB (N + k) = true := by
            rw [clockFromB_eq_solo]
            change g (b (N + k)) = true
            rw [hN (N + k) (by omega), hg_true]
          have h1 : a (N + k + 1) = a (N + k) + 1 := ticks_succ_of_true hgb
          omega
      have hinvN := mutual_tick_invariant A outA B outB N
      rcases le_or_gt (a N) i with hle | hgt
      · have han := ha_inc (i - a N)
        rw [Nat.add_sub_cancel' hle] at han
        have hfalse := hf_false (N + (i - a N)) (by omega)
        rw [han, hfi] at hfalse
        cases hfalse
      · have hmono := ticks_mono f (Nat.succ_le_of_lt hgt)
        rw [ticks_succ_of_true hfi, hti] at hmono
        change ticks f (a N) = ticks g (b N) at hinvN
        omega
  refine ⟨hB, hA, ?_⟩
  rw [hB, hA]
  constructor
  · rintro ⟨⟨hdisj, hfg⟩, ⟨_, hgf⟩⟩
    have hf_univ : trueMarks f = Set.univ := by
      ext m; simp only [Set.mem_univ, iff_true]
      by_contra hnot
      have hnot_inf_f : ¬ IsInfinite f := fun hinf => by
        obtain ⟨n, hn⟩ := (isInfinite_iff_ticks_unbounded f).mp hinf (m + 1)
        exact hnot (trueMarks_downward (j := n) (by omega))
      have hnot_inf_g : ¬ IsInfinite g := fun hinf => by
        obtain ⟨n, hn⟩ := (isInfinite_iff_ticks_unbounded g).mp hinf (m + 1)
        exact hnot (hgf (trueMarks_downward (j := n) (by omega)))
      have hev_f : ∃ N, ∀ i ≥ N, f i = false := by
        by_contra h; push Not at h
        exact hnot_inf_f fun k => by
          obtain ⟨i, hki, hfi⟩ := h k
          exact ⟨i, hki, Bool.eq_true_of_not_eq_false hfi⟩
      have hev_g : ∃ N, ∀ j ≥ N, g j = false := by
        by_contra h; push Not at h
        exact hnot_inf_g fun k => by
          obtain ⟨j, hkj, hgj⟩ := h k
          exact ⟨j, hkj, Bool.eq_true_of_not_eq_false hgj⟩
      obtain ⟨Nf, hNf⟩ := hev_f
      obtain ⟨Ng, hNg⟩ := hev_g
      have htf_eq : ticks f Nf = ticks g Ng := by
        have hle1 : ticks f Nf ≤ ticks g Ng := by
          by_contra hgt
          have hin : ticks g Ng ∈ trueMarks f := trueMarks_downward (j := Nf) (by omega)
          obtain ⟨j, hgj, htj⟩ := hfg hin
          rcases le_or_gt Ng j with hle | hlt
          · rw [hNg j hle] at hgj; cases hgj
          · have hmono := ticks_mono g (Nat.succ_le_of_lt hlt)
            rw [ticks_succ_of_true hgj, htj] at hmono; omega
        have hle2 : ticks g Ng ≤ ticks f Nf := by
          by_contra hgt
          have hin : ticks f Nf ∈ trueMarks g := trueMarks_downward (j := Ng) (by omega)
          obtain ⟨i, hfi, hti⟩ := hgf hin
          rcases le_or_gt Nf i with hle | hlt
          · rw [hNf i hle] at hfi; cases hfi
          · have hmono := ticks_mono f (Nat.succ_le_of_lt hlt)
            rw [ticks_succ_of_true hfi, hti] at hmono; omega
        omega
      exact (Set.disjoint_left.mp hdisj) ⟨Nf, hNf Nf le_rfl, rfl⟩ ⟨Ng, hNg Ng le_rfl, htf_eq.symm⟩
    have hg_univ : trueMarks g = Set.univ :=
      (Set.Subset.antisymm hfg hgf).symm.trans hf_univ
    exact ⟨hdisj, (isInfinite_iff_trueMarks_univ f).mpr hf_univ,
      (isInfinite_iff_trueMarks_univ g).mpr hg_univ⟩
  · rintro ⟨hdisj, hf_inf, hg_inf⟩
    rw [isInfinite_iff_trueMarks_univ] at hf_inf hg_inf
    rw [hf_inf, hg_inf]
    exact ⟨⟨hdisj, Set.Subset.refl _⟩, ⟨hdisj, Set.Subset.refl _⟩⟩

/-- **Exact Mutual Freeze Snapshot Under a Common Solo False Mark (D25):**
when `falseMarks (soloTrace A outA)` and `falseMarks (soloTrace B outB)` share a least common
mark `m*`, with earliest solo-false indices `i*` and `j*` at mark `m*`, BOTH sides freeze at or
before tick `N* = i* + j* - m*` with exact snapshots `A.valBase i*` and `B.valBase j*`. -/
theorem mutual_freeze_snapshot_of_common_mark (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB)
    (hcommon : ∃ m, m ∈ falseMarks (soloTrace A outA) ∧ m ∈ falseMarks (soloTrace B outB)) :
    let f := soloTrace A outA
    let g := soloTrace B outB
    ∃ m i j : ℕ,
      (f i = false ∧ ticks f i = m ∧ ∀ i' < i, ¬ (f i' = false ∧ ticks f i' = m)) ∧
      (g j = false ∧ ticks g j = m ∧ ∀ j' < j, ¬ (g j' = false ∧ ticks g j' = m)) ∧
      (∀ m' < m, ¬ (m' ∈ falseMarks f ∧ m' ∈ falseMarks g)) ∧
      (∀ n, ticks (clockFromB A outA B outB) n ≤ i ∧ ticks (clockFromA A outA B outB) n ≤ j) ∧
      (∀ n ≥ i + j - m,
        ticks (clockFromB A outA B outB) n = i ∧
        ticks (clockFromA A outA B outB) n = j ∧
        (∀ v : VA, mutualValA A outA B outB n v = A.valBase i v) ∧
        (∀ v : VB, mutualValB A outA B outB n v = B.valBase j v)) := by
  classical
  intro f g
  let m := Nat.find hcommon
  have hm_spec : m ∈ falseMarks f ∧ m ∈ falseMarks g := Nat.find_spec hcommon
  have hm_min : ∀ m' < m, ¬ (m' ∈ falseMarks f ∧ m' ∈ falseMarks g) := fun m' hm' =>
    Nat.find_min hcommon hm'
  let i := Nat.find hm_spec.1
  have hi_spec : f i = false ∧ ticks f i = m := Nat.find_spec hm_spec.1
  have hi_min : ∀ i' < i, ¬ (f i' = false ∧ ticks f i' = m) := fun i' hi' =>
    Nat.find_min hm_spec.1 hi'
  let j := Nat.find hm_spec.2
  have hj_spec : g j = false ∧ ticks g j = m := Nat.find_spec hm_spec.2
  have hj_min : ∀ j' < j, ¬ (g j' = false ∧ ticks g j' = m) := fun j' hj' =>
    Nat.find_min hm_spec.2 hj'
  have hbd : ∀ n, ticks (clockFromB A outA B outB) n ≤ i ∧
      ticks (clockFromA A outA B outB) n ≤ j :=
    mutual_bounded_by_common_falseMark A outA B outB hi_spec.1 hi_spec.2 hj_spec.1 hj_spec.2
  have hreach : ticks (clockFromB A outA B outB) (i + j - m) = i ∧
      ticks (clockFromA A outA B outB) (i + j - m) = j := by
    by_cases hex : ∃ k < i + j - m,
        f (ticks (clockFromB A outA B outB) k) = false ∧
        g (ticks (clockFromA A outA B outB) k) = false
    · obtain ⟨k, hk, hfk, hgk⟩ := hex
      have hinv := mutual_tick_invariant A outA B outB k
      have hm_le : m ≤ ticks f (ticks (clockFromB A outA B outB) k) := by
        by_contra hlt
        exact hm_min _ (by omega) ⟨⟨_, hfk, rfl⟩, ⟨_, hgk, hinv.symm⟩⟩
      have hm_ge : ticks f (ticks (clockFromB A outA B outB) k) ≤ m := by
        rw [← hi_spec.2]; exact ticks_mono f (hbd k).1
      have hmk : ticks f (ticks (clockFromB A outA B outB) k) = m := le_antisymm hm_ge hm_le
      have hki : ticks (clockFromB A outA B outB) k = i := by
        rcases Nat.eq_or_lt_of_le (hbd k).1 with heq | hlt
        · exact heq
        · exact absurd ⟨hfk, hmk⟩ (hi_min _ hlt)
      have hkj : ticks (clockFromA A outA B outB) k = j := by
        rcases Nat.eq_or_lt_of_le (hbd k).2 with heq | hlt
        · exact heq
        · exact absurd ⟨hgk, hinv.symm.trans hmk⟩ (hj_min _ hlt)
      have hi_le : i ≤ ticks (clockFromB A outA B outB) (i + j - m) := by
        calc i = ticks (clockFromB A outA B outB) k := hki.symm
          _ ≤ ticks (clockFromB A outA B outB) (i + j - m) := ticks_mono _ (le_of_lt hk)
      have hj_le : j ≤ ticks (clockFromA A outA B outB) (i + j - m) := by
        calc j = ticks (clockFromA A outA B outB) k := hkj.symm
          _ ≤ ticks (clockFromA A outA B outB) (i + j - m) := ticks_mono _ (le_of_lt hk)
      exact ⟨le_antisymm (hbd _).1 hi_le, le_antisymm (hbd _).2 hj_le⟩
    · push Not at hex
      have hly := mutual_lyapunov A outA B outB (i + j - m)
        (fun k hk ⟨hfk, hgk⟩ => (hex k hk hfk) hgk)
      have hsub_le := sub_ticks_mono (soloTrace A outA) (hbd (i + j - m)).1
      have hti_le := ticks_le_self (soloTrace A outA) i
      have hta_le := ticks_le_self (soloTrace A outA) (ticks (clockFromB A outA B outB) (i + j - m))
      have hbm := (hbd (i + j - m)).2
      have hti_eq : ticks (soloTrace A outA) i = m := hi_spec.2
      rw [hti_eq] at hsub_le hti_le
      have hbj_eq : ticks (clockFromA A outA B outB) (i + j - m) = j := by omega
      have hinv := mutual_tick_invariant A outA B outB (i + j - m)
      have htj_eq : ticks (soloTrace B outB) j = m := hj_spec.2
      rw [hbj_eq, htj_eq] at hinv
      exact ⟨by omega, hbj_eq⟩
  refine ⟨m, i, j, ⟨hi_spec.1, hi_spec.2, hi_min⟩, ⟨hj_spec.1, hj_spec.2, hj_min⟩,
    hm_min, hbd, fun n hn => ?_⟩
  have hni : ticks (clockFromB A outA B outB) n = i :=
    le_antisymm (hbd n).1 (by
      calc i = ticks (clockFromB A outA B outB) (i + j - m) := hreach.1.symm
        _ ≤ ticks (clockFromB A outA B outB) n := ticks_mono _ hn)
  have hnj : ticks (clockFromA A outA B outB) n = j :=
    le_antisymm (hbd n).2 (by
      calc j = ticks (clockFromA A outA B outB) (i + j - m) := hreach.2.symm
        _ ≤ ticks (clockFromA A outA B outB) n := ticks_mono _ hn)
  refine ⟨hni, hnj, fun v => ?_, fun v => ?_⟩
  · rw [(mutual_timeWarp A outA B outB n).1 v, hni]
  · rw [(mutual_timeWarp A outA B outB n).2 v, hnj]

/-- **Exact One-Sided Freeze Snapshot Under Disjoint False Marks & Fewer Solo Truths (D25):**
when `Disjoint (falseMarks f) (falseMarks g)` and `¬ (trueMarks f ⊆ trueMarks g)`, `clockFromB`
freezes permanently at the unique solo-true index `i*` of `f` at the least mark
`m* ∈ trueMarks f \ trueMarks g`, while `clockFromA` stays infinite. -/
theorem mutual_freeze_snapshot_of_fewer_truths (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB)
    (hdisj : Disjoint (falseMarks (soloTrace A outA)) (falseMarks (soloTrace B outB)))
    (hnsub : ¬ (trueMarks (soloTrace A outA) ⊆ trueMarks (soloTrace B outB))) :
    let f := soloTrace A outA
    let g := soloTrace B outB
    ∃ m i N : ℕ,
      (f i = true ∧ ticks f i = m ∧ m ∉ trueMarks g ∧ ∀ m' < m, m' ∈ trueMarks g) ∧
      (∀ n, ticks (clockFromB A outA B outB) n ≤ i) ∧
      (∀ n ≥ N, ticks (clockFromB A outA B outB) n = i ∧
        ∀ v : VA, mutualValA A outA B outB n v = A.valBase i v) ∧
      IsInfinite (clockFromA A outA B outB) := by
  classical
  intro f g
  have hex : ∃ m, m ∈ trueMarks f ∧ m ∉ trueMarks g := by
    by_contra h; push Not at h; exact hnsub fun m hm => h m hm
  let m := Nat.find hex
  have hm_spec : m ∈ trueMarks f ∧ m ∉ trueMarks g := Nat.find_spec hex
  have hm_min : ∀ m' < m, m' ∈ trueMarks g := by
    intro m' hm'
    have hm'f : m' ∈ trueMarks f := by
      obtain ⟨i₀, _, hti₀⟩ := hm_spec.1
      exact trueMarks_downward (j := i₀) (hti₀.symm ▸ hm')
    by_contra hnot
    exact Nat.find_min hex hm' ⟨hm'f, hnot⟩
  obtain ⟨i, hfi, hti⟩ := hm_spec.1
  have hgt_all : ∀ j, ticks g j ≤ m := by
    intro j
    by_contra hgt
    exact hm_spec.2 (trueMarks_downward (j := j) (by omega))
  -- Prove `a n ≤ i` for all `n`
  have ha_le : ∀ n, ticks (clockFromB A outA B outB) n ≤ i := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      cases hgb : g (ticks (clockFromA A outA B outB) n) with
      | false =>
        rw [ticks_succ_of_false ((clockFromB_eq_solo A outA B outB n).trans hgb)]; exact ih
      | true =>
        rw [ticks_succ_of_true ((clockFromB_eq_solo A outA B outB n).trans hgb)]
        rcases Nat.eq_or_lt_of_le ih with heq | hlt
        · exfalso
          have hinv := mutual_tick_invariant A outA B outB n
          rw [heq, hti] at hinv
          exact hm_spec.2 ⟨ticks (clockFromA A outA B outB) n, hgb, hinv.symm⟩
        · exact Nat.succ_le_of_lt hlt
  -- Since `a` is bounded by `i`, it stabilizes at some `N` with value `a N ≤ i`
  have hstab : ∃ N, ∀ n ≥ N, ticks (clockFromB A outA B outB) n =
      ticks (clockFromB A outA B outB) N := by
    let S : Finset ℕ := (Finset.range (i + 1)).filter fun k =>
      ∃ n, ticks (clockFromB A outA B outB) n = k
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), 0, rfl⟩⟩
    let k := S.max' hne
    have hk_mem := S.max'_mem hne
    rw [Finset.mem_filter] at hk_mem
    obtain ⟨N, hN⟩ := hk_mem.2
    refine ⟨N, fun n hn => le_antisymm ?_ (ticks_mono _ hn)⟩
    rw [hN]
    exact S.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_le n)), n, rfl⟩)
  obtain ⟨N, hN⟩ := hstab
  have hg_false : ∀ n ≥ N, g (ticks (clockFromA A outA B outB) n) = false := by
    intro n hn
    cases hg' : g (ticks (clockFromA A outA B outB) n) with
    | false => rfl
    | true =>
      have h1 : ticks (clockFromB A outA B outB) (n + 1) = ticks (clockFromB A outA B outB) n + 1 :=
        ticks_succ_of_true ((clockFromB_eq_solo A outA B outB n).trans hg')
      have h2 := hN (n + 1) (by omega)
      have h3 := hN n hn
      omega
  have hf_aN : f (ticks (clockFromB A outA B outB) N) = true := by
    cases hfa : f (ticks (clockFromB A outA B outB) N) with
    | true => rfl
    | false =>
      exfalso
      have hinv := mutual_tick_invariant A outA B outB N
      exact (Set.disjoint_left.mp hdisj) ⟨_, hfa, rfl⟩ ⟨_, hg_false N le_rfl, hinv.symm⟩
  -- Prove `ticks clockFromB N = i`
  have haN_eq : ticks (clockFromB A outA B outB) N = i := by
    rcases Nat.eq_or_lt_of_le (ha_le N) with heq | hlt
    · exact heq
    · exfalso
      have hlt_m : ticks f (ticks (clockFromB A outA B outB) N) < m := by
        have hmono := ticks_mono f (Nat.succ_le_of_lt hlt)
        rw [ticks_succ_of_true hf_aN, hti] at hmono
        omega
      obtain ⟨j, hgj, htj⟩ := hm_min _ hlt_m
      have hb_inc : ∀ k : ℕ, ticks (clockFromA A outA B outB) (N + k) =
          ticks (clockFromA A outA B outB) N + k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc]
          have hA : clockFromA A outA B outB (N + k) = true := by
            rw [clockFromA_eq_solo, hN (N + k) (by omega)]
            exact hf_aN
          rw [ticks_succ_of_true hA, ih]; omega
      have hinvN := mutual_tick_invariant A outA B outB N
      rcases le_or_gt (ticks (clockFromA A outA B outB) N) j with hle | hgt
      · have hbn := hb_inc (j - ticks (clockFromA A outA B outB) N)
        rw [Nat.add_sub_cancel' hle] at hbn
        have hfalse := hg_false (N + (j - ticks (clockFromA A outA B outB) N)) (by omega)
        rw [hbn, hgj] at hfalse; cases hfalse
      · have hmono := ticks_mono g (Nat.succ_le_of_lt hgt)
        rw [ticks_succ_of_true hgj, htj] at hmono
        change ticks f (ticks (clockFromB A outA B outB) N) =
          ticks g (ticks (clockFromA A outA B outB) N) at hinvN
        omega
  have hsub_gf : trueMarks g ⊆ trueMarks f := by
    intro k ⟨j, hgj, htj⟩
    have hlt : k < m := by
      have h1 := hgt_all (j + 1)
      rw [ticks_succ_of_true hgj, htj] at h1
      omega
    exact trueMarks_downward (j := i) (hti.symm ▸ hlt)
  have hinfA : IsInfinite (clockFromA A outA B outB) :=
    (mutual_supply_iff_solo_marks A outA B outB).2.1.mpr ⟨hdisj, hsub_gf⟩
  refine ⟨m, i, N, ⟨hfi, hti, hm_spec.2, hm_min⟩, ha_le, fun n hn => ?_, hinfA⟩
  have hni : ticks (clockFromB A outA B outB) n = i := (hN n hn).trans haN_eq
  exact ⟨hni, fun v => by rw [(mutual_timeWarp A outA B outB n).1 v, hni]⟩

/-- **One-Way Solo Stream vs. Closed-Loop Comparison (D25):**
compares `A` clocked by `B`'s solo stream (`msysFaceSystem A (constClock (soloTrace B outB))`)
against closed-loop `mutualFaceA A outA B outB`:
1. `FullFaceEquiv` holds iff `∀ n v, A.valBase (ticks clockFromB n) v = A.valBase (ticks (soloTrace B outB) n) v`.
2. Whenever `FullFaceEquiv` fails, there exists a **least** tick `n*` and vertex `v*` where
   `ticks clockFromB n* ≠ ticks (soloTrace B outB) n*`, separating the two passively at tick `n*`. -/
theorem oneWay_vs_mutual_timeWarp (A : MSys VA EA Unit) (outA : VA)
    (B : MSys VB EB Unit) (outB : VB) :
    (FullFaceEquiv (mutualFaceA A outA B outB)
        (msysFaceSystem A (constClock (soloTrace B outB))) ↔
      ∀ n v, A.valBase (ticks (clockFromB A outA B outB) n) v =
        A.valBase (ticks (soloTrace B outB) n) v) ∧
    (¬ FullFaceEquiv (mutualFaceA A outA B outB)
        (msysFaceSystem A (constClock (soloTrace B outB))) →
      ∃ n : ℕ,
        (∀ k < n, ∀ v, mutualValA A outA B outB k v = A.val1 (soloTrace B outB) k v) ∧
        ticks (clockFromB A outA B outB) n ≠ ticks (soloTrace B outB) n ∧
        ∃ v : VA, mutualValA A outA B outB n v ≠ A.val1 (soloTrace B outB) n v ∧
          let P : Protocol (msysFace VA) Unit := ⟨(), fun _ => v, fun _ _ => ()⟩
          PassiveProtocols (msysFace VA) Unit P ∧
          shadow P (mutualFaceA A outA B outB) n ≠
            shadow P (msysFaceSystem A (constClock (soloTrace B outB))) n) := by
  have hiff : FullFaceEquiv (mutualFaceA A outA B outB)
        (msysFaceSystem A (constClock (soloTrace B outB))) ↔
      ∀ n v, A.valBase (ticks (clockFromB A outA B outB) n) v =
        A.valBase (ticks (soloTrace B outB) n) v := by
    constructor
    · intro hfe n v
      let P : Protocol (msysFace VA) Unit := ⟨(), fun _ => v, fun _ _ => ()⟩
      have hrunM : ∀ k, run P (mutualFaceA A outA B outB) k = ((), k) := fun k => by
        induction k with | zero => rfl | succ k ih => rw [run, ih]; rfl
      have hrunS : ∀ k, run P (msysFaceSystem A (constClock (soloTrace B outB))) k = ((), k) := fun k => by
        induction k with | zero => rfl | succ k ih => rw [run, ih]; rfl
      have h0 := congrArg Prod.snd (hfe Unit P trivial n)
      dsimp only [transcript] at h0
      rw [hrunM n, hrunS n] at h0
      have h0' : mutualValA A outA B outB n v = A.val1 (soloTrace B outB) n v := h0
      rwa [(mutual_timeWarp A outA B outB n).1 v, A.val_timeWarp] at h0'
    · intro heq
      refine faceEquiv_of_bisim
        { rel := fun n₁ n₂ => n₁ = n₂
          init_rel := rfl
          shadow_eq := by
            intro n₁ n₂ hr v
            change n₁ = n₂ at hr
            subst hr
            let k : ℕ := n₁
            change mutualValA A outA B outB k v = A.val1 (soloTrace B outB) k v
            rw [(mutual_timeWarp A outA B outB k).1 v, A.val_timeWarp]
            exact heq k v
          step_rel := by
            intro n₁ n₂ hr _
            change n₁ = n₂ at hr
            subst hr; rfl }
  refine ⟨hiff, ?_⟩
  classical
  intro hnot
  have hex : ∃ n, ∃ v, mutualValA A outA B outB n v ≠ A.val1 (soloTrace B outB) n v := by
    by_contra hall; push Not at hall
    apply hnot; rw [hiff]
    intro n v
    have := hall n v
    rwa [(mutual_timeWarp A outA B outB n).1 v, A.val_timeWarp] at this
  let n := Nat.find hex
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  have hmin : ∀ k < n, ∀ w, mutualValA A outA B outB k w = A.val1 (soloTrace B outB) k w := by
    intro k hk w
    by_contra hne
    exact Nat.find_min hex hk ⟨w, hne⟩
  have hticks_ne : ticks (clockFromB A outA B outB) n ≠ ticks (soloTrace B outB) n := by
    intro heq
    apply hv
    rw [(mutual_timeWarp A outA B outB n).1 v, A.val_timeWarp, heq]
  refine ⟨n, hmin, hticks_ne, v, hv, fun _ _ => rfl, ?_⟩
  let P : Protocol (msysFace VA) Unit := ⟨(), fun _ => v, fun _ _ => ()⟩
  have hrunM : ∀ k, run P (mutualFaceA A outA B outB) k = ((), k) := fun k => by
    induction k with | zero => rfl | succ k ih => rw [run, ih]; rfl
  have hrunS : ∀ k, run P (msysFaceSystem A (constClock (soloTrace B outB))) k = ((), k) := fun k => by
    induction k with | zero => rfl | succ k ih => rw [run, ih]; rfl
  dsimp only [shadow, transcript]
  rw [hrunM n, hrunS n]
  exact hv

/-- **Counterexample to the Rigidity Converse (`true1Sys` ↔ `oneTickSys`, D25):**
`oneTickSys` emits `true` at tick `0` and `false` for all `n ≥ 1`. Paired with `true1Sys`:
- `clockFromB` supplies exactly one tick (`clockFromB 0 = true`, `∀ n ≥ 1, clockFromB n = false`),
  so `¬ IsInfinite clockFromB` and `oneTickSys.limit clockFromA () = false` (finite supply),
- while `clockFromA = fullClock` (`IsInfinite clockFromA`),
- YET `true1Sys` keeps the exact same limit (`true`), the exact same hole predicate (`¬ IsHole`),
  and `FullFaceEquiv (mutualFaceA true1Sys () oneTickSys ()) (msysFaceSystem true1Sys (constClock fullClock))`! -/
theorem oneTick_converse_counterexample :
    soloTrace oneTickSys () 0 = true ∧
    (∀ n ≥ 1, soloTrace oneTickSys () n = false) ∧
    clockFromB true1Sys () oneTickSys () 0 = true ∧
    (∀ n ≥ 1, clockFromB true1Sys () oneTickSys () n = false) ∧
    ¬ IsInfinite (clockFromB true1Sys () oneTickSys ()) ∧
    IsInfinite (clockFromA true1Sys () oneTickSys ()) ∧
    oneTickSys.limit (constClock (clockFromA true1Sys () oneTickSys ())) () = false ∧
    true1Sys.limit (constClock (clockFromB true1Sys () oneTickSys ())) () =
      true1Sys.limit (constClock fullClock) () ∧
    (true1Sys.IsHole (constClock (clockFromB true1Sys () oneTickSys ()))
        (clockFromB true1Sys () oneTickSys ()) () ↔
      true1Sys.IsHole (constClock fullClock) fullClock ()) ∧
    FullFaceEquiv (mutualFaceA true1Sys () oneTickSys ())
      (msysFaceSystem true1Sys (constClock fullClock)) := by
  have htrue_base : ∀ n, true1Sys.valBase n () = true := by
    have hboxes : ∀ n, true1Sys.boxesAt (constClock fullClock) n = fun _ => true := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        have hev : true1Sys.evalAt (fun _ => true) () = true := by decide
        simp only [MSys.boxesAt, ih, hev]; ext ⟨⟩; rfl
    intro n
    have hev : true1Sys.evalAt (fun _ => true) () = true := by decide
    unfold MSys.valBase MSys.val1 MSys.val; rw [hboxes n]; exact hev
  have hone_base0 : soloTrace oneTickSys () 0 = true := by decide
  have hone_boxes : ∀ n ≥ 1, oneTickSys.boxesAt (constClock fullClock) n = fun _ => false := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => ext ⟨⟩; decide
    | succ n _ ih =>
      simp only [MSys.boxesAt, ih]; ext ⟨⟩; rfl
  have hone_base_ge1 : ∀ n ≥ 1, soloTrace oneTickSys () n = false := by
    intro n hn
    have hev : oneTickSys.evalAt (fun _ => false) () = false := by decide
    unfold soloTrace MSys.valBase MSys.val1 MSys.val; rw [hone_boxes n hn]; exact hev
  have hmutA : ∀ n, mutualValA true1Sys () oneTickSys () n () = true := fun n => by
    rw [(mutual_timeWarp true1Sys () oneTickSys () n).1 (), htrue_base]
  have hclkA : ∀ n, clockFromA true1Sys () oneTickSys () n = true := hmutA
  have hticksA : ∀ n, ticks (clockFromA true1Sys () oneTickSys ()) n = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [ticks_succ_of_true (hclkA n), ih]
  have hclkB0 : clockFromB true1Sys () oneTickSys () 0 = true := by
    rw [clockFromB_eq_solo, hticksA 0]; exact hone_base0
  have hclkB_ge1 : ∀ n ≥ 1, clockFromB true1Sys () oneTickSys () n = false := fun n hn => by
    rw [clockFromB_eq_solo, hticksA n]; exact hone_base_ge1 n hn
  have hnot_infB : ¬ IsInfinite (clockFromB true1Sys () oneTickSys ()) := fun hinf => by
    obtain ⟨m, hm, hmt⟩ := hinf 1
    rw [hclkB_ge1 m hm] at hmt; cases hmt
  have hinfA : IsInfinite (clockFromA true1Sys () oneTickSys ()) := fun k => ⟨k, le_rfl, hclkA k⟩
  have hlimB : oneTickSys.limit (constClock (clockFromA true1Sys () oneTickSys ())) () = false :=
    (mutual_starvation_iff_and_rigidity true1Sys () oneTickSys ()).2.1.mpr ⟨1, hclkB_ge1⟩
  have hfe : FullFaceEquiv (mutualFaceA true1Sys () oneTickSys ())
      (msysFaceSystem true1Sys (constClock fullClock)) :=
    (mutualFaceA_equiv_iff true1Sys () oneTickSys ()).mpr fun n v => by
      cases v; rw [hmutA n, htrue_base n]
  have hlimA_mut : true1Sys.limit (constClock (clockFromB true1Sys () oneTickSys ())) () = true := by
    obtain ⟨N, hN⟩ := true1Sys.eventually_eq_limit_vertex
      (constClock (clockFromB true1Sys () oneTickSys ())) ()
    rw [← hN N le_rfl]
    change true1Sys.val1 (clockFromB true1Sys () oneTickSys ()) N () = true
    rw [← mutualValA_eq_val1, hmutA N]
  have hlimA_full : true1Sys.limit (constClock fullClock) () = true := by
    obtain ⟨N, hN⟩ := true1Sys.eventually_eq_limit_vertex (constClock fullClock) ()
    rw [← hN N le_rfl]
    exact htrue_base N
  have hhole_iff : true1Sys.IsHole (constClock (clockFromB true1Sys () oneTickSys ()))
      (clockFromB true1Sys () oneTickSys ()) () ↔
      true1Sys.IsHole (constClock fullClock) fullClock () := by
    have hval_all : ∀ W n, true1Sys.val (constClock W) n () = true := fun W n => by
      change true1Sys.val1 W n () = true
      rw [true1Sys.val_timeWarp, htrue_base]
    constructor <;> (intro hh; exact absurd (fun m _ => hval_all _ m) hh.2)
  exact ⟨hone_base0, hone_base_ge1, hclkB0, hclkB_ge1, hnot_infB, hinfA, hlimB,
    hlimA_mut.trans hlimA_full.symm, hhole_iff, hfe⟩

/-- **Exact Gödel Onset Separation (`0`, `1`, `2`, D25):**
on `(goedel1Sys, goedel1Sys)`:
- tick `0`: mutual, `fullClock`, and one-way solo clocking ALL agree (`false`),
- tick `1`: mutual (`false`) first separates from `fullClock` (`true`), while still agreeing with
  one-way solo clocking (`false`),
- tick `2`: mutual (`false`) first separates from one-way solo clocking (`true`),
and the solo false-mark collision occurs right at mark `0` (`0 ∈ falseMarks ∩ falseMarks`). -/
theorem goedel_onset_separation :
    (0 ∈ falseMarks (soloTrace goedel1Sys ())) ∧
    (mutualValA goedel1Sys () goedel1Sys () 0 () = false ∧
      goedel1Sys.valBase 0 () = false ∧
      goedel1Sys.val1 (soloTrace goedel1Sys ()) 0 () = false) ∧
    (mutualValA goedel1Sys () goedel1Sys () 1 () = false ∧
      goedel1Sys.valBase 1 () = true ∧
      goedel1Sys.val1 (soloTrace goedel1Sys ()) 1 () = false) ∧
    (mutualValA goedel1Sys () goedel1Sys () 2 () = false ∧
      goedel1Sys.valBase 2 () = true ∧
      goedel1Sys.val1 (soloTrace goedel1Sys ()) 2 () = true) := by
  refine ⟨⟨0, by decide, rfl⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

end PredictiveStarvation

/-! ### Section 2: D26 — Unframed Silence vs. Trace-Preserving Framed Separation -/

section UnframedVsCanonical

/-- **Unframed Silence on `frameFace` (D26):**
for ANY formula type `F`, ANY truth predicate `T : F → Prop`, and ANY base formula `B : F`
(without assuming soundness of the constant reading `fun _ => T B`), restricting `R₀` to
`UnframedProtocols F` makes `frameFaceSystem T B` indistinguishable from `frameFaceSystem
(fun _ => T B) B`. -/
theorem unframed_frameFace_equiv {F : Type} (T : F → Prop) (B : F) :
    FaceEquiv (UnframedProtocols F)
      (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B) := by
  intro M P hP n
  have hstep : ∀ m, (frameFaceSystem T B).step () (P.query m) =
      (frameFaceSystem (fun _ => T B) B).step () (P.query m) := by
    intro m
    rw [hP m]
    rfl
  have hrun : ∀ k, (run P (frameFaceSystem T B) k).1 =
      (run P (frameFaceSystem (fun _ => T B) B) k).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [run]
      have hs1 : (run P (frameFaceSystem T B) k).2 = () := rfl
      have hs2 : (run P (frameFaceSystem (fun _ => T B) B) k).2 = () := rfl
      rw [ih, hs1, hs2]
      exact congrArg (fun p => P.update (run P (frameFaceSystem (fun _ => T B) B) k).1 p.2) (hstep _)
  dsimp only [transcript]
  have hs1 : (run P (frameFaceSystem T B) n).2 = () := rfl
  have hs2 : (run P (frameFaceSystem (fun _ => T B) B) n).2 = () := rfl
  rw [hrun n, hs1, hs2]
  exact congrArg
    (fun p => (P.query (run P (frameFaceSystem (fun _ => T B) B) n).1, p.2)) (hstep _)

/-- **Noncanonical Unframed Silence vs. Uniform Passive Trace-Preserving Split (D26):**
for any sound noncanonical reading `R : L.Sound P T`, restricting to `UnframedProtocols F` is
completely silent at every `B`, whereas a SINGLE valid `D` makes the two fixed 1-state passive
trace-preserving framed protocols `passiveImpProto L D` and `passiveConjProto L D` output
opposite shadows (`true` vs. `false`) uniformly across every `B : F`. -/
theorem noncanonical_unframed_silent_yet_passive_framed_splits {F : Type}
    {L : LevelSemantics F} {P T : F → Prop}
    (R : L.Sound P T) (hn : ¬ L.Canonical P) :
    (∀ B : F, FaceEquiv (UnframedProtocols F)
      (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B)) ∧
    ∃ D : F, L.Valid D ∧ ¬ T D ∧
      PassiveProtocols (frameFace F) Unit (passiveImpProto L D) ∧
      PassiveProtocols (frameFace F) Unit (passiveConjProto L D) ∧
      TracePreservingFrames L Unit (passiveImpProto L D) ∧
      TracePreservingFrames L Unit (passiveConjProto L D) ∧
      ∀ B : F,
        shadow (passiveImpProto L D) (frameFaceSystem T B) 0 = true ∧
        shadow (passiveConjProto L D) (frameFaceSystem T B) 0 = false ∧
        ¬ FaceEquiv (TracePreservingFrames L)
          (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B) := by
  obtain ⟨D, hDv, hDf, hsame1, hsame2, hB⟩ := sound_single_D_framing_split R hn
  refine ⟨fun B => unframed_frameFace_equiv T B, D, hDv, hDf,
    fun _ _ => rfl, fun _ _ => rfl, fun _ A => hsame1 A, fun _ A => hsame2 A, fun B => ?_⟩
  obtain ⟨hT1, hT2, hne⟩ := hB B
  refine ⟨?_, ?_, hne⟩
  · dsimp only [shadow, transcript, run, frameFaceSystem, passiveImpProto]
    classical simp [hT1]
  · dsimp only [shadow, transcript, run, frameFaceSystem, passiveConjProto]
    classical simp [hT2]

/-- **Unframed vs. Canonical Framing Hierarchy (D26):**
contrasts:
1. Universal unframed silence (`UnframedProtocols F`) for ALL readings `T` and formulas `B`,
2. Concrete noncanonical arithmetic reading (`Rank.Reading ℕ`): unframed-silent, yet split
   uniformly across every `B` by the two fixed passive trace-preserving framed protocols
   `passiveImpProto` (`true`) and `passiveConjProto` (`false`) for a single valid `D`,
3. Concrete canonical reading (`Quant.exists_reading_levels`): invariant across ALL
   `TracePreservingFrames Quant.levels` (both between trace-equivalent formulas and against
   `frameFaceSystem (fun _ => R.True B) B` at every `B`). -/
theorem unframed_vs_canonical_framing_hierarchy :
    (∀ (F : Type) (T : F → Prop) (B : F),
      FaceEquiv (UnframedProtocols F)
        (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B)) ∧
    (∃ R : Rank.Reading ℕ,
      ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable ∧
      (∀ B, FaceEquiv (UnframedProtocols (Rank.Fm ℕ))
        (frameFaceSystem R.True B) (frameFaceSystem (fun _ => R.True B) B)) ∧
      ∃ D : Rank.Fm ℕ,
        (Rank.levels (ι := ℕ)).Valid D ∧ ¬ R.True D ∧
        PassiveProtocols (frameFace (Rank.Fm ℕ)) Unit (passiveImpProto (Rank.levels (ι := ℕ)) D) ∧
        PassiveProtocols (frameFace (Rank.Fm ℕ)) Unit (passiveConjProto (Rank.levels (ι := ℕ)) D) ∧
        TracePreservingFrames (Rank.levels (ι := ℕ)) Unit (passiveImpProto (Rank.levels (ι := ℕ)) D) ∧
        TracePreservingFrames (Rank.levels (ι := ℕ)) Unit (passiveConjProto (Rank.levels (ι := ℕ)) D) ∧
        ∀ B,
          shadow (passiveImpProto (Rank.levels (ι := ℕ)) D) (frameFaceSystem R.True B) 0 = true ∧
          shadow (passiveConjProto (Rank.levels (ι := ℕ)) D) (frameFaceSystem R.True B) 0 = false ∧
          ¬ FaceEquiv (TracePreservingFrames (Rank.levels (ι := ℕ)))
            (frameFaceSystem R.True B) (frameFaceSystem (fun _ => R.True B) B)) ∧
    (∃ (θ : Ordinal) (R : Quant.Reading),
      Quant.levels.Canonical R.Provable ∧
      (∀ A, R.True A ↔ Quant.Holds θ A) ∧
      (∀ A B, Quant.levels.SameTrace A B →
        FaceEquiv (TracePreservingFrames Quant.levels)
          (frameFaceSystem R.True A) (frameFaceSystem R.True B)) ∧
      (∀ B, FaceEquiv (TracePreservingFrames Quant.levels)
        (frameFaceSystem R.True B) (frameFaceSystem (fun _ => R.True B) B))) := by
  refine ⟨fun _ T B => unframed_frameFace_equiv T B, ?_, ?_⟩
  · obtain ⟨R, P, hcomp, hiff, _⟩ :=
      Rank.Reading.exists_computable_provable (Function.Embedding.refl ℕ)
    have hre : REPred P := hcomp.to_re
    let j : Fin 16 ↪ ℕ := ⟨fun k => k.val, fun a b h => Fin.ext h⟩
    have hnc : ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable :=
      (rank_re_noncanonical_splits_every_trace R j P (Or.inl hiff) (Or.inl hre)).1
    exact ⟨R, hnc, noncanonical_unframed_silent_yet_passive_framed_splits R.semantics hnc⟩
  · obtain ⟨θ, R, hcan, htrue, hinv⟩ := quant_canonical_reading_frame_invariant
    refine ⟨θ, R, hcan, htrue, hinv, fun B M Pr hPr n => ?_⟩
    have hq : ∀ m, (frameFaceSystem R.True B).step () (Pr.query m) =
        (frameFaceSystem (fun _ => R.True B) B).step () (Pr.query m) := by
      intro m
      dsimp only [frameFaceSystem]
      congr 1
      have hiff : R.True (Pr.query m B) ↔ R.True B :=
        (htrue _).trans ((hPr m B θ).symm.trans (htrue B).symm)
      classical
      by_cases hB : R.True B
      · simp [hB, hiff.mpr hB]
      · simp [hB, mt hiff.mp hB]
    have hrun : ∀ k, (run Pr (frameFaceSystem R.True B) k).1 =
        (run Pr (frameFaceSystem (fun _ => R.True B) B) k).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only [run]
        have hs1 : (run Pr (frameFaceSystem R.True B) k).2 = () := rfl
        have hs2 : (run Pr (frameFaceSystem (fun _ => R.True B) B) k).2 = () := rfl
        rw [ih, hs1, hs2]
        exact congrArg (fun p => Pr.update (run Pr (frameFaceSystem (fun _ => R.True B) B) k).1 p.2) (hq _)
    dsimp only [transcript]
    have hs1 : (run Pr (frameFaceSystem R.True B) n).2 = () := rfl
    have hs2 : (run Pr (frameFaceSystem (fun _ => R.True B) B) n).2 = () := rfl
    rw [hrun n, hs1, hs2]
    exact congrArg
      (fun p => (Pr.query (run Pr (frameFaceSystem (fun _ => R.True B) B) n).1, p.2)) (hq _)

end UnframedVsCanonical

end Synora.ReadMoveReciprocity
