module

public import Pege.ChoiceUniversal
public import Synora.AbelianCompactionDefs
public import Synora.Face

/-!
# Exact Abelian Compaction (`Synora.AbelianCompaction`)

Proves the Exact Abelian Compaction theorem unifying multi-room causal-clock
cycles (`Parallaxis.Repair`, `Parallaxis.RepairPrice`, `Parallaxis.RepairRing`)
with 1-room cyclic Bockstein gerbes (`Pege.ChoiceCycle`,
`Pege.ChoiceCycleFloor`, `Meno.orbitFloor`, `Hodos.CyclicIndex`) across
`Synora`'s interactive Face `R₀(M) ⇌ F ⇌ U`:

1. **Exact Subgroup–Period Bijection (`oddBlock_iff_exists_valid_subgroup`,
   `oddBlock_iff_bocksteinSplitsAt`)**: for every `N ≥ 1` and `k ≥ 1`,
   `Parallaxis.Repair.Cycle.OddBlock N k` holds iff `C_N = Multiplicative (ZMod N)`
   has a subgroup `H` of index `k` valid at resolution `2` for
   `Pege.windingObstruction N`, iff `H` fixes a mod-2 cochain in the winding-1
   cohomology class `bocksteinClass N true`.
2. **Exact Compaction Equivalence & Faithfulness (`causalCycle_fullFaceEquiv_bocksteinGerbe`,
   `causalCycle_fullFaceEquiv_iff`)**: on `cycleCompactionFace`, the multi-room
   `Parallaxis` cycle exterior `causalCycleSystem N hol` is bisimilar and
   `FullFaceEquiv` to the 1-room cyclic Bockstein exterior
   `bocksteinGerbeSystem N hol` for every `N ≥ 1` and `hol : Bool`. Moreover,
   `PassiveProtocols` faithfulness recovers `(N, hol)` uniquely.
3. **Four-Way Floor Unification & 2-Clock Graph Realization
   (`oddBlock_floor_eq_all_four`, `pulseCycleGraph_optimum`)**: unifies
   `Parallaxis.RepairPrice.period_floor`, `2 ^ N.factorization 2`,
   `N / Meno.coprimePart N 2`, `Pege.floor (windingObstruction N) 2`, and
   `Meno.orbitFloor` of the winding-1 class; proves exact cost–order
   conservation `cost * k = Nat.card H * H.index = N` realized by 2 letterless
   clocks on `pulseCycleGraph N k`, and `OddBlock N 1 ↔ N % 2 = 1`.
4. **Dynamic Spatial-Cover Bisimulation & 2-Clock Temporal Compaction
   (`liftCycleGraph_fullFaceEquiv_folded`, `liftCycleGraph_failures_eq`,
   `temporal_compaction_fullFaceEquiv`)**: any `r`-fold spatial cover of a
   `k`-room cycle is tick-for-tick `FullFaceEquiv` on `msysFace (Fin (r * k))`
   to the folded `k`-room system with `failures = r * failures_base` and
   `twists = r * twists_base`; any finite `Graph V` with fair clocks of cap `D`
   compacts to 2 letterless clocks preserving limits and base provability.
5. **Abelian Compaction Wall (`bockstein_zero_catalysis`,
   `bockstein_zero_lending`)**: every compacted cyclic Bockstein exterior obeys
   exact coprime multiplicativity (`floor (a * b) = floor a * floor b`) and
   zero hyperfocal lending (`μ = ν′ = ν`) at every prime `p` and `k : ℕ`.
-/

@[expose] public section

namespace Synora.AbelianCompaction

open Parallaxis Parallaxis.Repair Parallaxis.Repair.Cycle Parallaxis.Repair.Graph
open Pege Subgroup Synora.ClockCatalysis

/-! ### Section 1: Unit Winding Class & Subgroup Index Structure on `C_N` -/

theorem unitWinding_eq_winding_add_grad {N : ℕ} [NeZero N] (hN : 2 ≤ N) (e : ZMod N) :
    let f : ZMod N → ℤ := fun v => if v = 0 then -1 else 0
    unitWinding N e = Pege.winding N e + (f (e + 1) - f e) := by
  intro f
  have h1val : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  have h1ne0 : (1 : ZMod N) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [h1val, ZMod.val_zero] at this
    omega
  have hwind : Pege.winding N e = if e + 1 = 0 then 1 else 0 := by
    unfold Pege.winding Pege.carry
    rw [h1val]
    have hlt : e.val < N := ZMod.val_lt e
    by_cases hlast : e.val + 1 = N
    · have he1 : e + 1 = 0 := by
        apply ZMod.val_injective
        rw [ZMod.val_add, h1val, hlast, Nat.mod_self, ZMod.val_zero]
      rw [ite_eq_left_iff.mpr (fun h => absurd he1 h), hlast, Nat.div_self (NeZero.pos N)]
      rfl
    · have he1 : e + 1 ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_add, h1val, ZMod.val_zero,
          Nat.mod_eq_of_lt (by omega : e.val + 1 < N)] at hv
        omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h he1), Nat.div_eq_of_lt (by omega : e.val + 1 < N)]
      rfl
  rw [hwind]
  by_cases he0 : e = 0
  · subst he0
    simp [unitWinding, f, h1ne0]
  · by_cases he1 : e + 1 = 0
    · simp [unitWinding, f, he0, he1]
    · simp [unitWinding, f, he0, he1]

theorem classOf_unitWinding_eq_winding {N : ℕ} [NeZero N] (hN : 2 ≤ N) (q : ℕ) :
    (Pege.cycle N).classOf q (unitWinding N) = (Pege.cycle N).classOf q (Pege.winding N) := by
  unfold FreeGraph.classOf
  symm
  rw [FreeGraph.obs_eq_iff]
  refine ⟨fun v => if v = 0 then (-1 : ZMod q) else 0, fun e => ?_⟩
  change (unitWinding N e : ZMod q) =
    (Pege.winding N e : ZMod q) +
      ((if e + 1 = 0 then (-1 : ZMod q) else 0) - (if e = 0 then (-1 : ZMod q) else 0))
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (unitWinding_eq_winding_add_grad hN e)
  simpa only [Int.cast_add, Int.cast_sub, apply_ite (Int.cast (R := ZMod q)),
    Int.cast_neg, Int.cast_one, Int.cast_zero] using h

theorem classOf_unitWinding_ne_zero (N : ℕ) [NeZero N] :
    (Pege.cycle N).classOf 2 (unitWinding N) ≠ (Pege.cycle N).obs 2 0 := by
  intro heq
  obtain ⟨f, hf⟩ := FreeGraph.obs_eq_iff.mp heq
  have hsum : ∑ _e : ZMod N, (0 : ZMod 2) =
      ∑ e : ZMod N, (((unitWinding N e : ℤ) : ZMod 2) + (f (e + 1) - f e)) :=
    Finset.sum_congr rfl fun e _ => hf e
  rw [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hgrad : (∑ e : ZMod N, f (e + 1)) - ∑ e : ZMod N, f e = 0 := by
    have hbij : ∑ e : ZMod N, f (e + 1) = ∑ e : ZMod N, f e :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
    rw [hbij, sub_self]
  rw [hgrad, add_zero] at hsum
  have hunit : ∑ e : ZMod N, ((unitWinding N e : ℤ) : ZMod 2) = (1 : ZMod 2) := by
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp [unitWinding]
    · intro b _ hb
      simp only [unitWinding, ite_eq_right_iff.mpr (fun h => absurd h hb), Int.cast_zero]
    · intro h0
      exact absurd (Finset.mem_univ (0 : ZMod N)) h0
  rw [hunit] at hsum
  exact zero_ne_one hsum

theorem bocksteinClass_eq_zero_iff (N : ℕ) [NeZero N] (hol : Bool) :
    bocksteinClass N hol = (Pege.cycle N).obs 2 0 ↔ hol = false := by
  cases hol
  · simp [bocksteinClass]
  · simp [bocksteinClass, classOf_unitWinding_ne_zero N]

theorem card_of_index_eq {N k : ℕ} [NeZero N]
    {H : Subgroup (Multiplicative (ZMod N))} (hidx : H.index = k) :
    Nat.card H * k = N ∧ Nat.card H = N / k := by
  have hmul : Nat.card H * k = N := by
    rw [← hidx, Subgroup.card_mul_index, Pege.card_rotations]
  refine ⟨hmul, ?_⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [mul_zero] at hmul
      exact absurd hmul.symm (NeZero.ne N)
    · exact hpos
  exact (Nat.div_eq_of_eq_mul_left hkpos hmul.symm).symm

theorem exists_subgroup_index_iff (N k : ℕ) [NeZero N] :
    (∃ H : Subgroup (Multiplicative (ZMod N)), H.index = k) ↔ 0 < k ∧ k ∣ N := by
  constructor
  · rintro ⟨H, hidx⟩
    have ⟨hmul, _⟩ := card_of_index_eq hidx
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hmul
        exact absurd hmul.symm (NeZero.ne N)
      · exact hpos
    exact ⟨hkpos, ⟨Nat.card H, by linarith⟩⟩
  · rintro ⟨hkpos, r, hr⟩
    let x : Multiplicative (ZMod N) := Multiplicative.ofAdd (k : ZMod N)
    have hord : orderOf x = r := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe k (NeZero.ne N)]
      have hgcd : N.gcd k = k := Nat.gcd_eq_right ⟨r, hr⟩
      rw [hgcd, hr, Nat.mul_div_cancel_left r hkpos]
    refine ⟨Subgroup.zpowers x, ?_⟩
    have hmul : Nat.card (Subgroup.zpowers x) * (Subgroup.zpowers x).index = N := by
      rw [Subgroup.card_mul_index, Pege.card_rotations]
    rw [Nat.card_zpowers, hord] at hmul
    have hmul' : r * (Subgroup.zpowers x).index = r * k := by linarith
    have hrpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp [mul_zero] at hr
        exact absurd hr (NeZero.ne N)
      · exact hpos
    exact Nat.eq_of_mul_eq_mul_left hrpos hmul'

theorem fixes_unitWinding_iff_valid (N : ℕ) [NeZero N]
    (H : Subgroup (Multiplicative (ZMod N))) :
    (∃ s : Pege.States (ZMod N) 2,
      (Pege.cycle N).obs 2 s = (Pege.cycle N).classOf 2 (unitWinding N) ∧
      ∀ h ∈ H, h • s = s) ↔
    Pege.Valid (Pege.windingObstruction N) 2 H := by
  have hNpos : 0 < N := NeZero.pos N
  by_cases hN1 : N = 1
  · subst hN1
    constructor
    · intro _
      rw [Pege.winding_valid_iff]
      have hcard : Nat.card H ∣ 1 := by
        have := Subgroup.card_subgroup_dvd_card H
        rwa [Pege.card_rotations] at this
      rw [Nat.dvd_one.mp hcard]
      exact Nat.coprime_one_left 2
    · intro _
      refine ⟨Pege.FreeGraph.toStates 2 (unitWinding 1), rfl, fun h _ => ?_⟩
      have h1 : h = 1 := Subsingleton.elim h 1
      rw [h1, one_smul]
  · have hN2 : 2 ≤ N := by omega
    rw [classOf_unitWinding_eq_winding hN2 2]
    rw [← FreeGraph.fixes_iff_valid (Pege.winding_symmetric N) (by norm_num : (2 : ℕ) ≠ 0) H]
    constructor
    · rintro ⟨s, hs, hfix⟩
      obtain ⟨f, hf⟩ := FreeGraph.obs_eq_iff.mp hs.symm
      refine ⟨fun v => (f v).cast, fun h hh e => ?_⟩
      have heq := congrFun (hfix h hh) (h • e)
      rw [Pege.States.smul_apply, inv_smul_smul] at heq
      have hs_eq : ∀ e' : ZMod N,
          s e' = ((Pege.winding N e' + (((f (e' + 1)).cast : ℤ) - ((f e').cast : ℤ)) : ℤ) : ZMod 2) := by
        intro e'
        have := hf e'
        change s e' = (Pege.winding N e' : ZMod 2) + (f (e' + 1) - f e') at this
        push_cast [ZMod.intCast_zmod_cast]
        exact this
      rw [← ZMod.intCast_eq_intCast_iff]
      change ((Pege.winding N (h • e) + (((f ((Pege.cycle N).tgt (h • e))).cast : ℤ) -
          ((f ((Pege.cycle N).src (h • e))).cast : ℤ)) : ℤ) : ZMod 2) =
        ((Pege.winding N e + (((f ((Pege.cycle N).tgt e)).cast : ℤ) -
          ((f ((Pege.cycle N).src e)).cast : ℤ)) : ℤ) : ZMod 2)
      change ((Pege.winding N (h • e) + (((f (h • e + 1)).cast : ℤ) -
          ((f (h • e)).cast : ℤ)) : ℤ) : ZMod 2) =
        ((Pege.winding N e + (((f (e + 1)).cast : ℤ) - ((f e).cast : ℤ)) : ℤ) : ZMod 2)
      rw [← hs_eq (h • e), ← hs_eq e]
      exact heq.symm
    · rintro ⟨f, hf⟩
      refine ⟨Pege.FreeGraph.toStates 2 fun e => Pege.winding N e + (f (e + 1) - f e), ?_, ?_⟩
      · unfold FreeGraph.classOf
        symm
        rw [FreeGraph.obs_eq_iff]
        refine ⟨fun v => (f v : ZMod 2), fun e => ?_⟩
        change ((Pege.winding N e + (f (e + 1) - f e) : ℤ) : ZMod 2) =
          (Pege.winding N e : ZMod 2) + ((f (e + 1) : ZMod 2) - (f e : ZMod 2))
        push_cast; ring
      · intro h hh
        funext e
        rw [Pege.States.smul_apply]
        change ((Pege.winding N (h⁻¹ • e) + (f (h⁻¹ • e + 1) - f (h⁻¹ • e)) : ℤ) : ZMod 2) =
          ((Pege.winding N e + (f (e + 1) - f e) : ℤ) : ZMod 2)
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hf h⁻¹ (H.inv_mem hh) e)

/-! ### Section 2: Exact Subgroup–Period Bijection & Cost Conservation -/

/-- **Subgroup–Period Bijection**: an odd-twist `N`-cycle admits a `k`-periodic
realization (`Parallaxis.Repair.Cycle.OddBlock N k`) iff `C_N` has an index-`k`
subgroup valid at resolution `2` for the cyclic Bockstein obstruction
`Pege.windingObstruction N`. -/
theorem oddBlock_iff_exists_valid_subgroup (N k : ℕ) [NeZero N] :
    OddBlock N k ↔
      ∃ H : Subgroup (Multiplicative (ZMod N)),
        H.index = k ∧ Pege.Valid (Pege.windingObstruction N) 2 H := by
  by_cases hk0 : k = 0
  · subst hk0
    constructor
    · rintro ⟨r, _, _, hr, _, _, _, _⟩
      rw [mul_zero] at hr
      exact absurd hr (NeZero.ne N)
    · rintro ⟨H, hidx, _⟩
      have ⟨hmul, _⟩ := card_of_index_eq hidx
      rw [mul_zero] at hmul
      exact absurd hmul.symm (NeZero.ne N)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [odd_block_iff hkpos]
    constructor
    · rintro ⟨m, hm, hodd⟩
      obtain ⟨H, hidx⟩ := (exists_subgroup_index_iff N k).mpr ⟨hkpos, ⟨m, by linarith⟩⟩
      refine ⟨H, hidx, ?_⟩
      rw [Pege.winding_valid_iff]
      have ⟨hmul, _⟩ := card_of_index_eq hidx
      have hcard : Nat.card H = m := Nat.eq_of_mul_eq_mul_right hkpos (hmul.trans hm)
      rw [hcard]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
    · rintro ⟨H, hidx, hval⟩
      have ⟨hmul, _⟩ := card_of_index_eq hidx
      have hcop : (Nat.card H).Coprime 2 := (Pege.winding_valid_iff N 2 H).mp hval
      have hodd : Nat.card H % 2 = 1 := by
        have hndvd : ¬ 2 ∣ Nat.card H :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
        omega
      exact ⟨Nat.card H, hmul.symm, hodd⟩

/-- **Cohomological Bijection**: `OddBlock N k` iff `BocksteinSplitsAt N true k`. -/
theorem oddBlock_iff_bocksteinSplitsAt (N k : ℕ) [NeZero N] :
    OddBlock N k ↔ BocksteinSplitsAt N true k := by
  rw [oddBlock_iff_exists_valid_subgroup]
  unfold BocksteinSplitsAt bocksteinClass
  simp only [ite_true]
  exact exists_congr fun H => and_congr_right fun _ => (fixes_unitWinding_iff_valid N H).symm

theorem cycleRealizable_false_iff (N k : ℕ) [NeZero N] :
    CycleRealizable N false k ↔ 0 < k ∧ k ∣ N := by
  constructor
  · rintro ⟨r, _, _, hr, _, _, _, _⟩
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hr; exact absurd hr (NeZero.ne N)
      · exact hpos
    exact ⟨hkpos, ⟨r, by linarith⟩⟩
  · rintro ⟨_, r, hr⟩
    refine ⟨r, fun _ => False, fun _ _ => True, by linarith,
      fun _ => rfl, fun _ => rfl, fun _ m => ⟨m, le_rfl, trivial⟩, ?_⟩
    have h0 : count (fun _ => False) N = 0 := by
      unfold count
      apply Finset.sum_eq_zero
      intro i _
      simp
    simpa [Bool.toNat] using congrArg (· % 2) h0

theorem bocksteinSplitsAt_false_iff (N k : ℕ) [NeZero N] :
    BocksteinSplitsAt N false k ↔ 0 < k ∧ k ∣ N := by
  rw [← exists_subgroup_index_iff N k]
  unfold BocksteinSplitsAt bocksteinClass
  simp only [Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨H, hidx, _⟩; exact ⟨H, hidx⟩
  · rintro ⟨H, hidx⟩
    exact ⟨H, hidx, 0, rfl, fun _ _ => rfl⟩

theorem cycleRealizable_iff_bocksteinSplitsAt (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) :
    CycleRealizable N hol k ↔ BocksteinSplitsAt N hol k := by
  cases hol
  · exact (cycleRealizable_false_iff N k).trans (bocksteinSplitsAt_false_iff N k).symm
  · exact oddBlock_iff_bocksteinSplitsAt N k

theorem causalCycleShadow_false (N k : ℕ) [NeZero N] :
    causalCycleShadow N false k = if 0 < k ∧ k ∣ N then some 0 else none := by
  classical
  unfold causalCycleShadow
  rw [cycleRealizable_false_iff]
  split_ifs with h
  · rcases h with ⟨_, r, hr⟩
    congr 1
    apply Nat.eq_zero_of_le_zero
    refine Nat.sInf_le ⟨r, fun _ => False, fun _ _ => True, by linarith,
      fun _ => rfl, fun _ => rfl, fun _ m => ⟨m, le_rfl, trivial⟩, ?_, ?_⟩
    · have h0 : count (fun _ => False) N = 0 := by
        unfold count; exact Finset.sum_eq_zero fun _ _ => by simp
      simp [h0]
    · unfold cost count
      apply Finset.sum_eq_zero
      intro i _
      apply bit_no
      rw [broken_iff _ _ _ (fun _ m => ⟨m, le_rfl, trivial⟩)]
      intro hc; exact hc.1
  · rfl

theorem causalCycleShadow_true (N k : ℕ) [NeZero N] :
    causalCycleShadow N true k =
      by classical exact if OddBlock N k then some (N / k) else none := by
  classical
  unfold causalCycleShadow
  change (if OddBlock N k then some _ else none) = _
  split_ifs with h
  · congr 1
    have hkpos : 0 < k := by
      rcases h with ⟨r, _, _, hr, _, _, _, _⟩
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hr; exact absurd hr (NeZero.ne N)
      · exact hpos
    obtain ⟨m, hm, hodd⟩ := (odd_block_iff hkpos).mp h
    have hdiv : N / k = m := by rw [hm, Nat.mul_div_cancel m hkpos]
    rw [hdiv]
    apply le_antisymm
    · have ht : Repeats (pulse k) k := fun i => by simp [pulse]
      obtain ⟨s, hw, hf, _, hopt⟩ := periodic_optimum ht
      refine Nat.sInf_le ⟨m, pulse k, schedule (pulse k) s k, hm, ht, hw, hf, ?_, ?_⟩
      · rw [hm, count_laps ht, pulse_count hkpos, Nat.mul_one, hodd]; rfl
      · rw [hm, (hopt m).1, pulse_count hkpos]
        simp
    · refine le_csInf ?_ ?_
      · have ht : Repeats (pulse k) k := fun i => by simp [pulse]
        obtain ⟨s, hw, hf, _, hopt⟩ := periodic_optimum ht
        exact ⟨m, m, pulse k, schedule (pulse k) s k, hm, ht, hw, hf,
          by rw [hm, count_laps ht, pulse_count hkpos, Nat.mul_one, hodd]; rfl,
          by rw [hm, (hopt m).1, pulse_count hkpos]; simp⟩
      · rintro c ⟨r, t, w, hr, ht, hw, hf, hcount, rfl⟩
        have hrm : r = m := Nat.eq_of_mul_eq_mul_right hkpos (hr.symm.trans hm)
        subst hrm
        rw [hr] at hcount ⊢
        exact (odd_tradeoff ht hw hf hcount).2.1
  · rfl

theorem bocksteinGerbeShadow_false (N k : ℕ) [NeZero N] :
    bocksteinGerbeShadow N false k = if 0 < k ∧ k ∣ N then some 0 else none := by
  classical
  unfold bocksteinGerbeShadow
  rw [bocksteinSplitsAt_false_iff]
  by_cases h : 0 < k ∧ k ∣ N
  · simp only [h]
    apply congrArg some
    obtain ⟨H, hidx⟩ := (exists_subgroup_index_iff N k).mpr h
    apply Nat.eq_zero_of_le_zero
    refine Nat.sInf_le ⟨H, hidx, ⟨0, rfl, fun _ _ => rfl⟩, ?_⟩
    exact (ite_eq_left_iff.mpr (fun hc => absurd rfl hc)).symm
  · simp only [h, ite_false]

theorem bocksteinGerbeShadow_true (N k : ℕ) [NeZero N] :
    bocksteinGerbeShadow N true k =
      by classical exact if OddBlock N k then some (N / k) else none := by
  classical
  unfold bocksteinGerbeShadow
  rw [← oddBlock_iff_bocksteinSplitsAt]
  by_cases h : OddBlock N k
  · rw [ite_eq_left_iff.mpr (fun hc => absurd h hc), ite_eq_left_iff.mpr (fun hc => absurd h hc)]
    congr 1
    have hne : bocksteinClass N true ≠ (Pege.cycle N).obs 2 0 := by
      simpa [bocksteinClass] using classOf_unitWinding_ne_zero N
    obtain ⟨H₀, hidx₀, hval₀⟩ := (oddBlock_iff_exists_valid_subgroup N k).mp h
    obtain ⟨s₀, hs₀, hfix₀⟩ := (fixes_unitWinding_iff_valid N H₀).mpr hval₀
    have hmem : N / k ∈ {d | ∃ H : Subgroup (Multiplicative (ZMod N)),
        H.index = k ∧
        (∃ s : Pege.States (ZMod N) 2,
          (Pege.cycle N).obs 2 s = bocksteinClass N true ∧ ∀ h ∈ H, h • s = s) ∧
        d = if bocksteinClass N true = (Pege.cycle N).obs 2 0 then 0 else Nat.card H} := by
      refine ⟨H₀, hidx₀, ⟨s₀, hs₀, hfix₀⟩, ?_⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
      exact (card_of_index_eq hidx₀).2.symm
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨N / k, hmem⟩ ?_
      rintro d ⟨H, hidx, _, hd⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)] at hd
      rw [hd, (card_of_index_eq hidx).2]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h), ite_eq_right_iff.mpr (fun hc => absurd hc h)]

/-! ### Section 3: Exact Abelian Compaction (`U ≡_F K(U)`) & Faithfulness -/

theorem causalCycleShadow_eq_bocksteinGerbeShadow (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) :
    causalCycleShadow N hol k = bocksteinGerbeShadow N hol k := by
  cases hol
  · rw [causalCycleShadow_false, bocksteinGerbeShadow_false]
  · rw [causalCycleShadow_true, bocksteinGerbeShadow_true]

/-- Explicit bisimulation witnessing `causalCycleSystem N hol ≡_F bocksteinGerbeSystem N hol`
across `cycleCompactionFace`. -/
noncomputable def causalCycle_bisim_bocksteinGerbe (N : ℕ) [NeZero N] (hol : Bool) :
    Bisim (causalCycleSystem N hol) (bocksteinGerbeSystem N hol) where
  rel _ _ := True
  init_rel := trivial
  shadow_eq _ k := causalCycleShadow_eq_bocksteinGerbeShadow N hol k
  step_rel _ _ := trivial

/-- **Exact Abelian Compaction (`U ≡_F K(U)`):** for every `N ≥ 1` and twist
parity `hol : Bool`, the multi-room `Parallaxis` causal-clock cycle is
`FullFaceEquiv` across `cycleCompactionFace` to its 1-room cyclic Bockstein
gerbe compaction `bocksteinGerbeSystem N hol`. -/
theorem causalCycle_fullFaceEquiv_bocksteinGerbe (N : ℕ) [NeZero N] (hol : Bool) :
    FullFaceEquiv (causalCycleSystem N hol) (bocksteinGerbeSystem N hol) :=
  faceEquiv_of_bisim (causalCycle_bisim_bocksteinGerbe N hol)

theorem causalCycleShadow_self (N : ℕ) [NeZero N] (hol : Bool) :
    causalCycleShadow N hol N = some hol.toNat := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  cases hol
  · rw [causalCycleShadow_false, ite_eq_left_iff.mpr (fun h => absurd ⟨hNpos, dvd_refl N⟩ h)]; rfl
  · have hodd : OddBlock N N := (odd_block_iff hNpos).mpr ⟨1, (one_mul N).symm, rfl⟩
    rw [causalCycleShadow_true, ite_eq_left_iff.mpr (fun h => absurd hodd h), Nat.div_self hNpos]; rfl

theorem causalCycleShadow_eq_none_of_gt {N k : ℕ} [NeZero N] (hol : Bool) (hgt : N < k) :
    causalCycleShadow N hol k = none := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  have hndvd : ¬ k ∣ N := Nat.not_dvd_of_pos_of_lt hNpos hgt
  cases hol
  · rw [causalCycleShadow_false, ite_eq_right_iff.mpr (fun h => absurd h.2 hndvd)]
  · rw [causalCycleShadow_true, ite_eq_right_iff.mpr]
    intro hodd
    obtain ⟨m, hm, _⟩ := (odd_block_iff (by omega : 0 < k)).mp hodd
    exact absurd ⟨m, by linarith⟩ hndvd

/-- **Exact Face Faithfulness (`PassiveProtocols` recovers `(N, hol)` uniquely):**
two causal-clock cycles are passively (or fully) `FaceEquiv` across
`cycleCompactionFace` iff they have the same room count `N` and holonomy `hol`. -/
theorem causalCycle_passiveFaceEquiv_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hol₁ hol₂ : Bool) :
    FaceEquiv (PassiveProtocols cycleCompactionFace)
        (causalCycleSystem N₁ hol₁) (causalCycleSystem N₂ hol₂) ↔
      N₁ = N₂ ∧ hol₁ = hol₂ := by
  constructor
  · intro h
    have heq : ∀ k : ℕ, causalCycleShadow N₁ hol₁ k = causalCycleShadow N₂ hol₂ k := fun k => by
      have ht := h Unit (probePeriod k) (fun _ _ => rfl) 0
      exact congrArg Prod.snd ht
    have hN : N₁ = N₂ := by
      rcases lt_trichotomy N₁ N₂ with hlt | he | hgt
      · have h1 := heq N₂
        rw [causalCycleShadow_eq_none_of_gt hol₁ hlt, causalCycleShadow_self] at h1
        cases h1
      · exact he
      · have h1 := heq N₁
        rw [causalCycleShadow_self, causalCycleShadow_eq_none_of_gt hol₂ hgt] at h1
        cases h1
    subst hN
    have hhol : hol₁ = hol₂ := by
      have h1 := heq N₁
      rw [causalCycleShadow_self, causalCycleShadow_self] at h1
      have hnat : hol₁.toNat = hol₂.toNat := Option.some.inj h1
      cases hol₁ <;> cases hol₂ <;> simp at hnat <;> rfl
    exact ⟨rfl, hhol⟩
  · rintro ⟨rfl, rfl⟩
    exact faceEquiv_refl _ _

theorem causalCycle_fullFaceEquiv_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hol₁ hol₂ : Bool) :
    FullFaceEquiv (causalCycleSystem N₁ hol₁) (causalCycleSystem N₂ hol₂) ↔
      N₁ = N₂ ∧ hol₁ = hol₂ := by
  constructor
  · intro h
    exact (causalCycle_passiveFaceEquiv_iff hol₁ hol₂).mp
      (faceEquiv_of_sub (fun _ _ _ => trivial) h)
  · rintro ⟨rfl, rfl⟩
    exact faceEquiv_refl _ _

/-! ### Section 4: Four-Way `2^{v_2(N)}` Floor Unification & 2-Clock Graph Realization -/

theorem two_pow_factorization_eq_div_coprimePart (N : ℕ) [NeZero N] :
    2 ^ N.factorization 2 = N / Meno.coprimePart N 2 := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : N ≠ 0 := NeZero.ne N
  have hord : 2 ^ N.factorization 2 * ordCompl[2] N = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hcop_eq : Meno.coprimePart N 2 = ordCompl[2] N := by
    obtain ⟨hdvd, hcop, hmax⟩ := Meno.coprimePart_spec N 2 hNpos
    have hcomp_dvd : ordCompl[2] N ∣ N := Nat.ordCompl_dvd N 2
    have hcomp_cop : (ordCompl[2] N).Coprime 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (Nat.not_dvd_ordCompl Nat.prime_two hNne) |>.symm
    have hge : ordCompl[2] N ≤ Meno.coprimePart N 2 := hmax _ hcomp_dvd hcomp_cop
    have hcop2 : (Meno.coprimePart N 2).Coprime (2 ^ N.factorization 2) :=
      hcop.pow_right _
    have hle_dvd : Meno.coprimePart N 2 ∣ ordCompl[2] N := by
      have hdvd' : Meno.coprimePart N 2 ∣ 2 ^ N.factorization 2 * ordCompl[2] N := hord.symm ▸ hdvd
      exact hcop2.dvd_of_dvd_mul_left hdvd'
    have hcomp_pos : 0 < ordCompl[2] N := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, mul_zero] at hord; exact hNne hord.symm)
    exact le_antisymm (Nat.le_of_dvd hcomp_pos hle_dvd) hge
  rw [hcop_eq]
  have hcomp_pos : 0 < ordCompl[2] N := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, mul_zero] at hord; exact hNne hord.symm)
  exact (Nat.div_eq_of_eq_mul_left hcomp_pos hord.symm).symm

theorem unitWinding_orbitFloor_eq_cycle_floor (N q : ℕ) [NeZero N] [NeZero q] :
    Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs q) ((Pege.cycle N).classOf q (unitWinding N)) =
      Pege.floor (Pege.windingObstruction N) q := by
  by_cases hN1 : N = 1
  · subst hN1
    rw [Pege.cycle_floor 1 q]
    have h1 : Meno.coprimePart 1 q = 1 := by
      obtain ⟨hdvd, _, hmax⟩ := Meno.coprimePart_spec 1 q one_pos
      exact le_antisymm (Nat.le_of_dvd one_pos hdvd) (hmax 1 (dvd_refl 1) (Nat.coprime_one_left q))
    rw [h1, Nat.div_one]
    obtain ⟨x, hx, hc⟩ := Meno.orbitFloor_spec
      (Γ := Multiplicative (ZMod 1)) (p := (Pege.cycle 1).obs q)
      (y := (Pege.cycle 1).classOf q (unitWinding 1)) ⟨Pege.FreeGraph.toStates q (unitWinding 1), rfl⟩
    rw [← hc]
    have hcard : (Meno.stabOrbit (Multiplicative (ZMod 1))
        ((Pege.cycle 1).classOf q (unitWinding 1)) x).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨x, Finset.ext fun z => ?_⟩
      rw [Meno.mem_stabOrbit, Finset.mem_singleton]
      constructor
      · rintro ⟨g, _, rfl⟩
        have hg : g = 1 := Subsingleton.elim g 1
        rw [hg, one_smul]
      · rintro rfl
        exact ⟨1, Subgroup.one_mem _, one_smul _ z⟩
    exact hcard
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
    rw [classOf_unitWinding_eq_winding hN2 q, Pege.cycle_orbitFloor N q, Pege.cycle_floor N q]

/-- **Four-Way `2^{v_2(N)}` Floor Unification (`Parallaxis.RepairPrice` ≡
`Hodos.CyclicIndex` ≡ `Pege.ChoiceCycleFloor` ≡ `Meno.orbitFloor`):** -/
theorem oddBlock_floor_eq_all_four (N : ℕ) [NeZero N] :
    sInf {k | 0 < k ∧ OddBlock N k} = 2 ^ N.factorization 2 ∧
    2 ^ N.factorization 2 = N / Meno.coprimePart N 2 ∧
    N / Meno.coprimePart N 2 = Pege.floor (Pege.windingObstruction N) 2 ∧
    Pege.floor (Pege.windingObstruction N) 2 =
      Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (Pege.winding N)) ∧
    Pege.floor (Pege.windingObstruction N) 2 =
      Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (unitWinding N)) := by
  have h1 : sInf {k | 0 < k ∧ OddBlock N k} = 2 ^ N.factorization 2 :=
    (Parallaxis.Repair.Cycle.period_floor (NeZero.pos N)).csInf_eq
  have h2 : 2 ^ N.factorization 2 = N / Meno.coprimePart N 2 :=
    two_pow_factorization_eq_div_coprimePart N
  have h3 : N / Meno.coprimePart N 2 = Pege.floor (Pege.windingObstruction N) 2 :=
    (Pege.cycle_floor N 2).symm
  have h4 : Pege.floor (Pege.windingObstruction N) 2 =
      Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (Pege.winding N)) := by
    rw [Pege.cycle_floor N 2, Pege.cycle_orbitFloor N 2]
  have h5 : Pege.floor (Pege.windingObstruction N) 2 =
      Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (unitWinding N)) :=
    (unitWinding_orbitFloor_eq_cycle_floor N 2).symm
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **1-room spatial realizability iff `N` is odd**: an even-length odd-twist
causal cycle cannot be spatially folded to 1 room (`¬ OddBlock N 1`). -/
theorem oddBlock_one_iff_odd (N : ℕ) [NeZero N] :
    OddBlock N 1 ↔ N % 2 = 1 := by
  rw [odd_block_iff one_pos]
  constructor
  · rintro ⟨m, hm, hodd⟩; rw [mul_one] at hm; rw [hm]; exact hodd
  · intro hodd; exact ⟨N, (mul_one N).symm, hodd⟩

/-- Concrete 2-clock `Graph (Fin N)` realization of the exact optimal cost
`N / k = Nat.card H` on `pulseCycleGraph N k` whenever `OddBlock N k` holds,
obeying `failures * k = N`. -/
theorem pulseCycleGraph_optimum {N k : ℕ} [NeZero N] (hodd : OddBlock N k) :
    ∃ (H : Subgroup (Multiplicative (ZMod N))) (ch : Fin N → Bool),
      H.index = k ∧
      Pege.Valid (Pege.windingObstruction N) 2 H ∧
      Repeats (word (ticks ch (Parallaxis.Repair.Cycle.clocks k))) k ∧
      Fair (ticks ch (Parallaxis.Repair.Cycle.clocks k)) ∧
      Cap (ticks ch (Parallaxis.Repair.Cycle.clocks k)) k ∧
      failures (pulseCycleGraph N k)
          (((pulseCycleGraph N k).system ch).limit (Parallaxis.Repair.Cycle.clocks k)) =
        Nat.card H ∧
      failures (pulseCycleGraph N k)
          (((pulseCycleGraph N k).system ch).limit (Parallaxis.Repair.Cycle.clocks k)) * k = N := by
  obtain ⟨H, hidx, hval⟩ := (oddBlock_iff_exists_valid_subgroup N k).mp hodd
  have ⟨hmul, hcard⟩ := card_of_index_eq hidx
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
    · exact hpos
  have htw_word : word (pulseCycleGraph N k).twist = pulse k := by
    funext i
    unfold word Graph.twist Graph.initial pulseCycleGraph pulse
    have hkdvd : k ∣ N := ⟨Nat.card H, by linarith⟩
    apply propext
    simp [Nat.mod_mod_of_dvd i hkdvd]
  have hht : Repeats (word (pulseCycleGraph N k).twist) k := by
    rw [htw_word]; intro i; simp [pulse]
  have hring : ∀ j : Fin N, (pulseCycleGraph N k).next j = j + 1 := fun _ => rfl
  obtain ⟨ch, hrep, hfair, hcap, hfail⟩ :=
    ring_optimum (pulseCycleGraph N k) hring hmul.symm hht
  rw [htw_word, pulse_count hkpos] at hfail
  simp only [Nat.one_mod, Nat.mul_one] at hfail
  exact ⟨H, ch, hidx, hval, hrep, hfair, hcap, hfail, by rw [hfail, hmul]⟩

/-! ### Section 5: Dynamic Spatial-Cover Bisimulation & 2-Clock Temporal Compaction -/

theorem foldIdx_add_one (k r : ℕ) [NeZero k] [NeZero r] (i : Fin (r * k)) :
    foldIdx k r (i + 1) = foldIdx k r i + 1 := by
  apply Fin.ext
  unfold foldIdx
  have h1 : (i + 1 : Fin (r * k)).val = (i.val + 1) % (r * k) := by
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.add_mod]
  have h2 : (Fin.ofNat k i.val + 1 : Fin k).val = (i.val % k + 1) % k := by
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_one']
    simp [Nat.add_mod]
  rw [Fin.val_ofNat, h1, h2, Nat.mod_mod_of_dvd _ (dvd_mul_left k r)]
  simp [Nat.add_mod]

theorem liftCycleGraph_boxesAt {k r : ℕ} {C : Type} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin k → C) (W : C → Clock) (n : ℕ) (i : Fin (r * k)) :
    ((liftCycleGraph G r).system (liftChannel c)).boxesAt W n i =
      (G.system c).boxesAt W n (foldIdx k r i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [MSys.boxesAt, Graph.eval]
    change (((liftCycleGraph G r).system (liftChannel c)).boxesAt W n i &&
        (!W (liftChannel c i) n ||
          (((liftCycleGraph G r).ν ((liftCycleGraph G r).next i) ^^
            ((liftCycleGraph G r).a ((liftCycleGraph G r).next i) ^^
              ((liftCycleGraph G r).system (liftChannel c)).boxesAt W n ((liftCycleGraph G r).next i))) ^^
            (liftCycleGraph G r).b i))) =
      ((G.system c).boxesAt W n (foldIdx k r i) &&
        (!W (c (foldIdx k r i)) n ||
          ((G.ν (G.next (foldIdx k r i)) ^^
            (G.a (G.next (foldIdx k r i)) ^^
              (G.system c).boxesAt W n (G.next (foldIdx k r i)))) ^^
            G.b (foldIdx k r i))))
    rw [ih i, ih ((liftCycleGraph G r).next i)]
    change ((G.system c).boxesAt W n (foldIdx k r i) &&
        (!W (c (foldIdx k r i)) n ||
          ((G.ν (foldIdx k r (i + 1)) ^^
            (G.a (foldIdx k r (i + 1)) ^^
              (G.system c).boxesAt W n (foldIdx k r (i + 1)))) ^^
            G.b (foldIdx k r i)))) = _
    rw [foldIdx_add_one k r i, ring (foldIdx k r i)]

theorem liftCycleGraph_val_eq {k r : ℕ} {C : Type} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin k → C) (W : C → Clock) (n : ℕ) (i : Fin (r * k)) :
    ((liftCycleGraph G r).system (liftChannel c)).val W n i =
      (G.system c).val W n (foldIdx k r i) := by
  rw [MSys.val, MSys.val, Graph.eval, Graph.eval, liftCycleGraph_boxesAt G ring c W n i]
  rfl

/-- Explicit tick-for-tick bisimulation on `msysFace (Fin (r * k))` collapsing
the `r`-fold spatial cover `liftCycleGraph G r` onto the `k`-room base system. -/
def liftCycleGraph_bisim_folded {k r : ℕ} {C : Type} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin k → C) (W : C → Clock) :
    Bisim
      (msysFaceSystem ((liftCycleGraph G r).system (liftChannel c)) W)
      (foldedCycleSystem G c W r) where
  rel m n := m = n
  init_rel := rfl
  shadow_eq h i := by subst h; exact liftCycleGraph_val_eq G ring c W _ i
  step_rel h _ := congrArg (· + 1) h

/-- **Exact Dynamic Spatial-Cover Compaction**: an `r`-fold spatial cover of a
`k`-room causal-clock cycle is `FullFaceEquiv` on `msysFace (Fin (r * k))` to
the folded `k`-room base cycle `foldedCycleSystem G c W r`. -/
theorem liftCycleGraph_fullFaceEquiv_folded {k r : ℕ} {C : Type} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin k → C) (W : C → Clock) :
    FullFaceEquiv
      (msysFaceSystem ((liftCycleGraph G r).system (liftChannel c)) W)
      (foldedCycleSystem G c W r) :=
  faceEquiv_of_bisim (liftCycleGraph_bisim_folded G ring c W)

theorem liftCycleGraph_word_twist {k r : ℕ} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1) :
    word (liftCycleGraph G r).twist = word G.twist := by
  funext i
  unfold word Graph.twist Graph.initial liftCycleGraph
  dsimp only
  have hfold : foldIdx k r (Fin.ofNat (r * k) i) = Fin.ofNat k i := by
    apply Fin.ext
    simp only [foldIdx, Fin.val_ofNat]
    exact Nat.mod_mod_of_dvd i (dvd_mul_left k r)
  rw [foldIdx_add_one k r, hfold, ring]

theorem liftCycleGraph_twist_count {k r : ℕ} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1) :
    count (word (liftCycleGraph G r).twist) (r * k) = r * count (word G.twist) k := by
  rw [liftCycleGraph_word_twist G ring, count_laps (word_repeats G.twist)]

theorem liftCycleGraph_failures_eq {k r : ℕ} {C : Type} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin k → C) (W : C → Clock) :
    failures (liftCycleGraph G r) (((liftCycleGraph G r).system (liftChannel c)).limit W) =
      r * failures G ((G.system c).limit W) := by
  have hringN : ∀ j : Fin (r * k), (liftCycleGraph G r).next j = j + 1 := fun _ => rfl
  rw [failures_eq (liftCycleGraph G r) hringN, failures_eq G ring,
    liftCycleGraph_word_twist G ring]
  have hticks : word (ticks (liftChannel (r := r) c) W) = word (ticks c W) := by
    funext i
    unfold word ticks liftChannel
    have hfold : foldIdx k r (Fin.ofNat (r * k) i) = Fin.ofNat k i := by
      apply Fin.ext
      simp only [foldIdx, Fin.val_ofNat]
      exact Nat.mod_mod_of_dvd i (dvd_mul_left k r)
    rw [hfold]
  rw [hticks]
  unfold cost
  exact count_laps (broken_repeats (word_repeats G.twist) (word_repeats (ticks c W))) r

/-- **2-Clock Temporal Compaction on `limitProvFace V`**: any finite `Graph V`
with an arbitrary fair clock family `(c, W)` of first-tick cap `D` is
`FullFaceEquiv` on limits and full-clock base provability to the 2-clock
letterless compression `G.compressed c W` on `delayAx D`. -/
theorem temporal_compaction_fullFaceEquiv {V C : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (c : V → C) (W : C → Clock) {D : ℕ}
    (hf : Fair (ticks c W)) (hc : Cap (ticks c W) D) :
    FullFaceEquiv
      (limitProvSystem (G.system c) W)
      (limitProvSystem (G.compressed c W) (fun b => Arith.clockOfModal (delayAx D b))) := by
  refine faceEquiv_of_bisim
    { rel := fun _ _ => True
      init_rel := trivial
      shadow_eq := fun _ v => ?_
      step_rel := fun _ _ => trivial }
  classical
  change ((G.system c).limit W v, decide ((G.system c).Provable W fullClock v)) =
    ((G.compressed c W).limit (fun b => Arith.clockOfModal (delayAx D b)) v,
     decide ((G.compressed c W).Provable (fun b => Arith.clockOfModal (delayAx D b)) fullClock v))
  refine Prod.ext (G.same_limit c W hf hc v).symm ?_
  exact decide_eq_decide.mpr (G.same_base c W hf hc v).symm

/-! ### Section 6: Abelian Compaction Euler-Product & Zero-Lending Wall -/

/-- Every compacted cyclic Bockstein exterior obeys exact coprime
multiplicativity (`floor (a * b) = floor a * floor b`, zero coprime catalysis). -/
theorem bockstein_zero_catalysis (N : ℕ) [NeZero N] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) :
    Pege.floor (Pege.windingObstruction N) (a * b) =
      Pege.floor (Pege.windingObstruction N) a * Pege.floor (Pege.windingObstruction N) b :=
  Pege.floor_mul_of_coprime (Pege.complemented_of_comm (Multiplicative (ZMod N))) ha hb hab

/-- Every compacted cyclic Bockstein exterior obeys the abelian compaction wall
`μ = ν′ = ν` at every prime `p` and exponent `k : ℕ` (zero hyperfocal lending). -/
theorem bockstein_zero_lending (N p : ℕ) [NeZero N] [Fact p.Prime] (k : ℕ) :
    Pege.sylowFloor (Pege.windingObstruction N) p k =
      Pege.pPowerFloor (Pege.windingObstruction N) p k ∧
    Pege.pPowerFloor (Pege.windingObstruction N) p k =
      Pege.oPrimeFloor (Pege.windingObstruction N) p k := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := Multiplicative (ZMod N))
  have heq : Pege.sylowFloor (Pege.windingObstruction N) p k =
      Pege.oPrimeFloor (Pege.windingObstruction N) p k :=
    Pege.Universal.sylowFloor_eq_oPrimeFloor_of_isMulCommutative_hyperfocal
      (Pege.windingObstruction N) P k
  have h1 := Pege.sylowFloor_le_pPowerFloor (χ := Pege.windingObstruction N) (p := p) k
  have h2 := Pege.pPowerFloor_le_oPrimeFloor (χ := Pege.windingObstruction N) (p := p) k
  exact ⟨by omega, by omega⟩

end Synora.AbelianCompaction
