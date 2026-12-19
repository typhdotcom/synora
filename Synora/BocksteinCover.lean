module

public import Pege.ChoiceUniversal
public import Synora.AbelianCompaction

/-!
# Representative-Support Comparison & Degree-2 Bockstein Splitting Covers (`Synora.BocksteinCover`)

Completes the variable-word comparison, the genuine degree-2 Bockstein
splitting-cover theory, and the abelian compaction wall on top of
[`Synora.AbelianCompaction`](Synora/AbelianCompaction.lean):

1. **Two-Way Representative-Support Witness Comparison (`periodic_repair_to_pege_rep`,
   `pege_rep_to_sync_repair`, `varWordFixedShadow_eq_bocksteinGerbeShadow`,
   `causalCycle_fullFaceEquiv_bocksteinGerbe`):**
   - Any fair `k`-periodic repair on a fixed successor ring `G : Graph (Fin N)`
     of total parity `hol` yields a `rotSubgroup N k`-invariant cochain
     representative `s = cochainResidual (compactCycle G).twist (limitFlip G W)`
     in `bocksteinClass N hol` with `supportCard s = failures`.
   - Conversely, any `H`-invariant representative `s` of `bocksteinClass N hol`
     (`H.index = k`) yields the concrete successor ring `graphOfCochain s` whose
     shared synchronous full-clock limit has `failures = supportCard s`.
   - From this comparison, minimizing `supportCard s` over actual invariant Pege
     representatives (`bocksteinGerbeShadow`) matches BOTH `varWordFixedShadow`
     (optimizing `fixedCycleShadow` over fixed rings) AND `causalCycleShadow`,
     and derives the exact `0` / `Nat.card H = N / k` values (including zero
     parity and `N = 1`), with the `N = k = 3` (`111` vs `100` via `001`) control.
2. **Degree-2 Bockstein Splitting on Subgroups & General Finite Rotation Sets
   (`bocksteinCocycle_splits_iff`, `coverSplits_iff_stabilizers`,
   `bockstein_min_cover_degree`, `c3_bockstein_control`, `c4_bockstein_control`):**
   - Restriction of `bocksteinCocycle N 1` to `H ≤ C_N` splits iff
     `(Nat.card H).Coprime 2` iff `Pege.Valid (Pege.windingObstruction N) 2 H`
     iff `H` fixes a representative of `bocksteinClass N true`.
   - For any finite `C_N`-set `E`, `CoverSplits (bocksteinCocycle N 1) E` holds
     iff `bocksteinCocycle N 1` splits on `stabilizer C_N e` for every `e : E`,
     yielding the universal lower bound `2 ^ N.factorization 2 ≤ Fintype.card E`
     on every nonempty splitting cover and transitive attainment on
     `C_N ⧸ rotSubgroup N (2 ^ N.factorization 2)` — a Lean model of the mod-2
     result in `Hodos.CyclicIndex.bocksteinOrbitFloor`.
   - Explicit `C₃` control (`unitWinding 3 ≠ 0`, `bocksteinCocycle 3 1` splits on
     `⊤` via `x ↦ x.val % 2`, yet period-1 representative cost returns `some 3`
     vs `some 0`) and `C₄` control (`2 • bocksteinCocycle 4 1 = 0`, yet
     `¬ CocycleSplitsOn (bocksteinCocycle 4 1) (rotSubgroup 4 2)` and minimum
     splitting cover degree `= 4`).
3. **Four-Way `2^{v_2(N)}` Floor Unification, 2-Clock Graph Realization, Dynamic
   Spatial-Cover & Temporal Compaction, and Abelian Wall:**
   - Unifies `OddBlock` floor, `2 ^ N.factorization 2`, `N / Meno.coprimePart N 2`,
     `Pege.floor (windingObstruction N) 2`, `Meno.orbitFloor`, and minimum
     degree-2 `CoverSplits` cover degree (`oddBlock_floor_eq_all_five`).
   - Preserves `pulseCycleGraph_optimum`, `liftCycleGraph_fullFaceEquiv_folded`,
     `temporal_compaction_fullFaceEquiv`, `bockstein_zero_catalysis`, and
     `bockstein_zero_lending`.
-/

@[expose] public section

namespace Synora.AbelianCompaction

open Parallaxis Parallaxis.Repair Parallaxis.Repair.Cycle Parallaxis.Repair.Graph
open Pege Subgroup Synora.ClockCatalysis

/-! ### Section 1: Unit Winding Class & `Pege` Equivalence -/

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

/-- Exact characterization of `(Pege.cycle N).obs 2 s = bocksteinClass N hol` by
total mod-2 sum `holonomy s = (hol.toNat : ZMod 2)`. -/
theorem obs_eq_bocksteinClass_iff {N : ℕ} [NeZero N] (s : Pege.States (ZMod N) 2) (hol : Bool) :
    (Pege.cycle N).obs 2 s = bocksteinClass N hol ↔
      holonomy (s : ZMod N → ZMod 2) = (hol.toNat : ZMod 2) := by
  have hsum_grad : ∀ f : ZMod N → ZMod 2, ∑ e : ZMod N, (f (e + 1) - f e) = 0 := fun f => by
    rw [Finset.sum_sub_distrib]
    have hbij : ∑ e : ZMod N, f (e + 1) = ∑ e : ZMod N, f e :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
    rw [hbij, sub_self]
  have hunit_sum : holonomy (fun e : ZMod N => ((unitWinding N e : ℤ) : ZMod 2)) = 1 := by
    unfold holonomy
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp [unitWinding]
    · intro b _ hb
      simp only [unitWinding, ite_eq_right_iff.mpr (fun h => absurd h hb), Int.cast_zero]
    · intro h0; exact absurd (Finset.mem_univ (0 : ZMod N)) h0
  have hsum_zero_iff : ∀ u : ZMod N → ZMod 2,
      (∃ f : ZMod N → ZMod 2, ∀ e : ZMod N, u e = f (e + 1) - f e) ↔ holonomy u = 0 := by
    intro u
    constructor
    · rintro ⟨f, hf⟩
      unfold holonomy
      rw [Finset.sum_congr rfl fun e _ => hf e]
      exact hsum_grad f
    · intro hzero
      refine ⟨fun x => ∑ j ∈ Finset.range x.val, u (j : ZMod N), fun e => ?_⟩
      by_cases hlast : e.val + 1 = N
      · have he1 : e + 1 = 0 := by
          by_cases hN1 : N = 1
          · subst hN1; exact Subsingleton.elim _ _
          · apply ZMod.val_injective
            rw [ZMod.val_add, ZMod.val_zero]
            have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by have := NeZero.pos N; omega)
            rw [h1, hlast, Nat.mod_self]
        dsimp only
        rw [he1, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, zero_sub]
        have htot : ∑ j ∈ Finset.range N, u (j : ZMod N) = 0 := by
          rw [← hzero]
          unfold holonomy
          rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => u (j : ZMod N)) N]
          let eF : Fin N ≃ ZMod N :=
            { toFun := finToZMod N
              invFun := zmodToFin N
              left_inv := zmodToFin_finToZMod N
              right_inv := finToZMod_zmodToFin N }
          exact Fintype.sum_equiv eF (fun j : Fin N => u (j.val : ZMod N)) u fun _ => rfl
        have htot' : ∑ j ∈ Finset.range (e.val + 1), u (j : ZMod N) = 0 := by
          rw [hlast]; exact htot
        rw [Finset.sum_range_succ, ZMod.natCast_zmod_val] at htot'
        linear_combination htot'
      · have hlt : e.val + 1 < N := by have := ZMod.val_lt e; omega
        have he1 : (e + 1).val = e.val + 1 := by
          have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
          rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hlt]
        dsimp only
        rw [he1, Finset.sum_range_succ, ZMod.natCast_zmod_val, add_sub_cancel_left]
  cases hol
  · unfold bocksteinClass
    simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.cast_zero]
    rw [FreeGraph.obs_eq_iff]
    constructor
    · rintro ⟨f, hf⟩
      have hfu : ∀ e : ZMod N, s e = (-f) (e + 1) - (-f) e := fun e => by
        have h1 := hf e
        change (0 : ZMod 2) = s e + (f (e + 1) - f e) at h1
        simp only [Pi.neg_apply]
        linear_combination -h1
      exact (hsum_zero_iff s).mp ⟨-f, hfu⟩
    · intro h0
      obtain ⟨f, hf⟩ := (hsum_zero_iff s).mpr h0
      refine ⟨-f, fun e => ?_⟩
      change (0 : ZMod 2) = s e + ((-f) (e + 1) - (-f) e)
      rw [hf e]; simp only [Pi.neg_apply]; ring
  · unfold bocksteinClass FreeGraph.classOf
    simp only [ite_true, Bool.toNat_true, Nat.cast_one]
    rw [FreeGraph.obs_eq_iff]
    constructor
    · rintro ⟨f, hf⟩
      have hdiff : holonomy (fun e : ZMod N => ((unitWinding N e : ℤ) : ZMod 2) - s e) = 0 :=
        (hsum_zero_iff _).mp ⟨f, fun e => by
          have h1 := hf e
          change ((unitWinding N e : ℤ) : ZMod 2) = s e + (f (e + 1) - f e) at h1
          linear_combination h1⟩
      unfold holonomy at hdiff hunit_sum ⊢
      dsimp only at hdiff hunit_sum
      have hsub : ∑ x : ZMod N, (((unitWinding N x : ℤ) : ZMod 2) - s x) =
          (∑ x : ZMod N, ((unitWinding N x : ℤ) : ZMod 2)) - ∑ x : ZMod N, s x :=
        Finset.sum_sub_distrib (fun x => ((unitWinding N x : ℤ) : ZMod 2)) s
      rw [hsub] at hdiff
      linear_combination hunit_sum - hdiff
    · intro h1
      have hdiff0 : holonomy (fun e : ZMod N => ((unitWinding N e : ℤ) : ZMod 2) - s e) = 0 := by
        unfold holonomy at hunit_sum h1 ⊢
        dsimp only at hunit_sum ⊢
        have hsub : ∑ x : ZMod N, (((unitWinding N x : ℤ) : ZMod 2) - s x) =
            (∑ x : ZMod N, ((unitWinding N x : ℤ) : ZMod 2)) - ∑ x : ZMod N, s x :=
          Finset.sum_sub_distrib (fun x => ((unitWinding N x : ℤ) : ZMod 2)) s
        rw [hsub, hunit_sum, h1, sub_self]
      obtain ⟨f, hf⟩ := (hsum_zero_iff _).mpr hdiff0
      refine ⟨f, fun e => ?_⟩
      change ((unitWinding N e : ℤ) : ZMod 2) = s e + (f (e + 1) - f e)
      linear_combination hf e

theorem classOf_unitWinding_ne_zero (N : ℕ) [NeZero N] :
    (Pege.cycle N).classOf 2 (unitWinding N) ≠ (Pege.cycle N).obs 2 0 := by
  intro heq
  have h1 := (obs_eq_bocksteinClass_iff (N := N) (Pege.FreeGraph.toStates 2 (unitWinding N)) false).mp
    (by simpa [bocksteinClass, FreeGraph.classOf] using heq)
  have h2 := (obs_eq_bocksteinClass_iff (N := N) (Pege.FreeGraph.toStates 2 (unitWinding N)) true).mp
    (by simp [bocksteinClass, FreeGraph.classOf])
  rw [h1] at h2
  exact zero_ne_one h2

theorem fixes_unitWinding_iff_valid (N : ℕ) [NeZero N]
    (H : Subgroup (Multiplicative (ZMod N))) :
    (∃ s : Pege.States (ZMod N) 2,
      (Pege.cycle N).obs 2 s = (Pege.cycle N).classOf 2 (unitWinding N) ∧
      ∀ h ∈ H, h • s = s) ↔
    Pege.Valid (Pege.windingObstruction N) 2 H := by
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
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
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

/-! ### Section 2: Two-Way Representative-Support Comparison & Variable-Word Recovery -/

theorem compactCycle_graphOfCochain {N : ℕ} [NeZero N] (s : ZMod N → ZMod 2) :
    (compactCycle (graphOfCochain s)).twist = s := by
  funext x
  unfold compactCycle graphOfCochain Graph.initial
  simp only [Bool.false_xor, Bool.xor_true, finToZMod_zmodToFin]
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (s x) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Witness comparison, Direction 1 (periodic repair → invariant Pege representative of equal cost):**
any fair `k`-periodic repair `W` on a fixed successor ring `G` of total parity `hol`
produces `s = cochainResidual (compactCycle G).twist (limitFlip G W)` invariant under
`rotSubgroup N k` (of index `k`), lying in `bocksteinClass N hol`, with
`supportCard s = failures G ((G.system id).limit W)`. -/
theorem periodic_repair_to_pege_rep {N k : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1) {hol : Bool}
    (hpar : count (word G.twist) N % 2 = hol.toNat)
    (hadm : FixedCycleAdmissible G k)
    (W : Fin N → Clock) (hWrep : Repeats (word (ticks id W)) k) :
    let H := rotSubgroup N k
    let s : Pege.States (ZMod N) 2 := cochainResidual (compactCycle G).twist (limitFlip G W)
    H.index = k ∧
    (Pege.cycle N).obs 2 s = bocksteinClass N hol ∧
    (∀ h ∈ H, h • s = s) ∧
    supportCard s = failures G ((G.system id).limit W) := by
  classical
  intro H s
  rcases hadm with ⟨hkpos, hkdvd, htrep⟩
  have hHidx : H.index = k := (rotSubgroup_index_card hkpos hkdvd).1
  have hobs : (Pege.cycle N).obs 2 s = bocksteinClass N hol := by
    rw [obs_eq_bocksteinClass_iff]
    have hgrad : holonomy s = holonomy (compactCycle G).twist := by
      unfold holonomy s cochainResidual
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hbij : ∑ e : ZMod N, limitFlip G W (e + 1) = ∑ e : ZMod N, limitFlip G W e :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
      rw [hbij, sub_self, add_zero]
    rw [hgrad, ← count_word_twist_mod_two_eq_holonomy G]
    have hdiv := Nat.div_add_mod (count (word G.twist) N) 2
    rw [← hdiv, hpar]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  have hinv : ∀ h ∈ H, h • s = s := by
    have htinv : ∀ h ∈ H, h • asStates (compactCycle G).twist = asStates (compactCycle G).twist :=
      ((fixedCycleAdmissible_iff_interiorAdmissible G k).mp ⟨hkpos, hkdvd, htrep⟩).2.2
    have hfinv : ∀ h ∈ H, h • asStates (limitFlip G W) = asStates (limitFlip G W) := by
      have hsurv := survives_repeats htrep hWrep
      have hdies : Repeats (word (fun j => dies G.next G.twist (ticks id W) j)) k := by
        intro i
        have h1 := hsurv i
        have hlift : ∀ m, dies Nat.succ (word G.twist) (word (ticks id W)) m ↔
            dies G.next G.twist (ticks id W) (Fin.ofNat N m) := fun m =>
          exists_congr fun n => lift_flip G ring id W n m
        unfold word; dsimp only; apply propext
        rw [← hlift (i + k), ← hlift i]
        exact not_iff_not.mp (Iff.of_eq h1)
      exact (repeats_word_iff_rotSubgroup_invariant _).mp hdies
    have hts := (rotSubgroup_invariant_iff (compactCycle G).twist).mp htinv
    have hfs := (rotSubgroup_invariant_iff (limitFlip G W)).mp hfinv
    exact (rotSubgroup_invariant_iff s).mpr fun x => by
      unfold s cochainResidual
      rw [hts x, show x + (k : ZMod N) + 1 = (x + 1) + (k : ZMod N) by ring, hfs (x + 1), hfs x]
  exact ⟨hHidx, hobs, hinv, (failures_eq_supportCard_residual G ring W).symm⟩

/-- **Witness comparison, Direction 2 (invariant Pege representative → synchronous twist word of equal cost):**
any subgroup `H ≤ C_N` of index `k` and `H`-invariant representative `s` of
`bocksteinClass N hol` produces the successor ring `G = graphOfCochain s` of total
parity `hol`, admissible at period `k`, whose shared synchronous full-clock limit
has exact failure count `supportCard s`. -/
theorem pege_rep_to_sync_repair {N k : ℕ} [NeZero N] {hol : Bool}
    (H : Subgroup (Multiplicative (ZMod N))) (hidx : H.index = k)
    (s : Pege.States (ZMod N) 2)
    (hobs : (Pege.cycle N).obs 2 s = bocksteinClass N hol)
    (hfix : ∀ h ∈ H, h • s = s) :
    let G := graphOfCochain s
    (∀ j, G.next j = j + 1) ∧
    count (word G.twist) N % 2 = hol.toNat ∧
    FixedCycleAdmissible G k ∧
    Repeats (word (ticks id (fun _ : Fin N => fullClock))) k ∧
    Fair (ticks id (fun _ : Fin N => fullClock)) ∧
    failures G ((G.system id).limit (fun _ : Fin N => fullClock)) = supportCard s := by
  classical
  intro G
  have hring : ∀ j, G.next j = j + 1 := fun _ => rfl
  have ⟨hmul, _⟩ := card_of_index_eq hidx
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · rw [mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
    · exact hp
  have hkdvd : k ∣ N := ⟨Nat.card H, by linarith⟩
  have hHeq : H = rotSubgroup N k := by rw [← hidx]; exact eq_rotSubgroup_of_index H
  have hGtw : (compactCycle G).twist = s := compactCycle_graphOfCochain s
  have hpar : count (word G.twist) N % 2 = hol.toNat := by
    have hh := (obs_eq_bocksteinClass_iff s hol).mp hobs
    rw [← hGtw, ← count_word_twist_mod_two_eq_holonomy G] at hh
    have hm : count (word G.twist) N % 2 = 0 ∨ count (word G.twist) N % 2 = 1 := by omega
    have hdiv := Nat.div_add_mod (count (word G.twist) N) 2
    rcases hm with h0 | h1
    · have hz : ((count (word G.twist) N : ℕ) : ZMod 2) = 0 := by
        rw [← hdiv, h0]; push_cast; have : (2 : ZMod 2) = 0 := rfl; simp [this]
      rw [hz] at hh
      cases hol
      · exact h0
      · exact absurd hh zero_ne_one
    · have ho : ((count (word G.twist) N : ℕ) : ZMod 2) = 1 := by
        rw [← hdiv, h1]; push_cast; have : (2 : ZMod 2) = 0 := rfl; simp [this]
      rw [ho] at hh
      cases hol
      · exact absurd hh one_ne_zero
      · exact h1
  have hadm : FixedCycleAdmissible G k := by
    rw [fixedCycleAdmissible_iff_interiorAdmissible]
    refine ⟨hkpos, hkdvd, ?_⟩
    rw [hGtw]
    exact fun h hh => hfix h (hHeq ▸ hh)
  have hWrep : Repeats (word (ticks id (fun _ : Fin N => fullClock))) k := fun _ => rfl
  have hWfair : Fair (ticks id (fun _ : Fin N => fullClock)) := fun _ m => ⟨m, le_rfl, rfl⟩
  have hfail : failures G ((G.system id).limit (fun _ : Fin N => fullClock)) = supportCard s := by
    have hword_full : word (ticks id (fun _ : Fin N => fullClock)) = fun _ _ => true = true := rfl
    rw [failures_eq G hring, hword_full, shared_cost (word_repeats G.twist)
      (fun _ m => ⟨m, le_rfl, rfl⟩) (fun _ _ _ => Iff.rfl)]
    rw [count_eq_supportCard G.twist]
    have hfun : (fun x : ZMod N => if G.twist (zmodToFin N x) then (1 : ZMod 2) else 0) =
        (s : ZMod N → ZMod 2) := by
      rw [← hGtw]
      funext x
      have htw := compactCycle_twist_eq_one_iff G x
      by_cases h : G.twist (zmodToFin N x)
      · simp [h, htw.mpr h]
      · have h0 : (compactCycle G).twist x = 0 := by
          have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases h01 ((compactCycle G).twist x) with hz | ho
          · exact hz
          · exact absurd (htw.mp ho) h
        simp [h, h0]
    exact congrArg supportCard hfun
  exact ⟨hring, hpar, hadm, hWrep, hWfair, hfail⟩

/-- **Subgroup–Period Bijection**: `OddBlock N k` iff `C_N` has a valid index-`k`
subgroup for `Pege.windingObstruction N`. -/
theorem oddBlock_iff_exists_valid_subgroup (N k : ℕ) [NeZero N] :
    OddBlock N k ↔
      ∃ H : Subgroup (Multiplicative (ZMod N)),
        H.index = k ∧ Pege.Valid (Pege.windingObstruction N) 2 H := by
  by_cases hk0 : k = 0
  · subst hk0
    constructor
    · rintro ⟨r, _, _, hr, _, _, _, _⟩
      rw [mul_zero] at hr; exact absurd hr (NeZero.ne N)
    · rintro ⟨H, hidx, _⟩
      have ⟨hmul, _⟩ := card_of_index_eq hidx
      rw [mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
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

theorem oddBlock_iff_bocksteinSplitsAt (N k : ℕ) [NeZero N] :
    OddBlock N k ↔ BocksteinSplitsAt N true k := by
  rw [oddBlock_iff_exists_valid_subgroup]
  unfold BocksteinSplitsAt bocksteinClass
  simp only [ite_true]
  exact exists_congr fun H => and_congr_right fun _ => (fixes_unitWinding_iff_valid N H).symm

theorem bocksteinSplitsAt_false_iff (N k : ℕ) [NeZero N] :
    BocksteinSplitsAt N false k ↔ 0 < k ∧ k ∣ N := by
  rw [← exists_subgroup_index_iff N k]
  unfold BocksteinSplitsAt bocksteinClass
  simp only [Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨H, hidx, _⟩; exact ⟨H, hidx⟩
  · rintro ⟨H, hidx⟩; exact ⟨H, hidx, 0, rfl, fun _ _ => rfl⟩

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
      unfold count; exact Finset.sum_eq_zero fun _ _ => by simp
    simp [h0]

theorem cycleRealizable_iff_bocksteinSplitsAt (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) :
    CycleRealizable N hol k ↔ BocksteinSplitsAt N hol k := by
  cases hol
  · exact (cycleRealizable_false_iff N k).trans (bocksteinSplitsAt_false_iff N k).symm
  · exact oddBlock_iff_bocksteinSplitsAt N k

theorem varWordFixed_admissible_iff_bocksteinSplitsAt (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) :
    (∃ G : Graph (Fin N), (∀ j, G.next j = j + 1) ∧
      count (word G.twist) N % 2 = hol.toNat ∧ FixedCycleAdmissible G k) ↔
    BocksteinSplitsAt N hol k := by
  constructor
  · rintro ⟨G, hring, hpar, hadm⟩
    have hWrep : Repeats (word (ticks id (fun _ : Fin N => fullClock))) k := fun _ => rfl
    have h := periodic_repair_to_pege_rep G hring hpar hadm (fun _ => fullClock) hWrep
    exact ⟨rotSubgroup N k, h.1, _, h.2.1, h.2.2.1⟩
  · rintro ⟨H, hidx, s, hobs, hfix⟩
    have h := pege_rep_to_sync_repair H hidx s hobs hfix
    exact ⟨graphOfCochain s, h.1, h.2.1, h.2.2.1⟩

/-- **Derived Variable-Word Representative-Support Equality (`varWordFixedShadow = bocksteinGerbeShadow`)**:
derived directly from the two-way witness comparison between fixed-cycle repairs
and `H`-invariant Pege cochain representatives. -/
theorem varWordFixedShadow_eq_bocksteinGerbeShadow (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) :
    varWordFixedShadow N hol k = bocksteinGerbeShadow N hol k := by
  classical
  unfold varWordFixedShadow bocksteinGerbeShadow
  rw [varWordFixed_admissible_iff_bocksteinSplitsAt N hol k]
  by_cases hsp : BocksteinSplitsAt N hol k
  · simp only [hsp, ite_true]
    apply congrArg some
    obtain ⟨H₀, hidx₀, s₀, hobs₀, hfix₀⟩ := hsp
    have hsyn₀ := pege_rep_to_sync_repair H₀ hidx₀ s₀ hobs₀ hfix₀
    apply le_antisymm
    · refine le_csInf ⟨supportCard s₀, H₀, hidx₀, s₀, hobs₀, hfix₀, rfl⟩ ?_
      rintro d ⟨H, hidx, s, hobs, hfix, rfl⟩
      have hsyn := pege_rep_to_sync_repair H hidx s hobs hfix
      have hfixed : fixedCycleShadow (graphOfCochain s) k =
          some ((N / k) * (count (word (graphOfCochain s).twist) k % 2)) := by
        rw [fixedCycleShadow_eq (graphOfCochain s) hsyn.1 k,
          ite_eq_left_iff.mpr (fun hc => absurd hsyn.2.2.1 hc)]
      have hle_opt : (N / k) * (count (word (graphOfCochain s).twist) k % 2) ≤ supportCard s := by
        rw [← hsyn.2.2.2.2.2]
        rcases hsyn.2.2.1 with ⟨hkpos, ⟨r, hr⟩, htrep⟩
        have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hkpos]
        rw [hdiv]
        exact ring_lower (graphOfCochain s) hsyn.1 id (fun _ => fullClock)
          (by linarith) htrep hsyn.2.2.2.1 hsyn.2.2.2.2.1
      exact le_trans (Nat.sInf_le ⟨graphOfCochain s, hsyn.1, hsyn.2.1, hfixed⟩) hle_opt
    · refine le_csInf ?_ ?_
      · have hfixed₀ : fixedCycleShadow (graphOfCochain s₀) k =
            some ((N / k) * (count (word (graphOfCochain s₀).twist) k % 2)) := by
          rw [fixedCycleShadow_eq (graphOfCochain s₀) hsyn₀.1 k,
            ite_eq_left_iff.mpr (fun hc => absurd hsyn₀.2.2.1 hc)]
        exact ⟨_, graphOfCochain s₀, hsyn₀.1, hsyn₀.2.1, hfixed₀⟩
      · rintro d ⟨G, hring, hpar, hsh⟩
        rw [fixedCycleShadow_eq G hring k] at hsh
        by_cases hadm : FixedCycleAdmissible G k
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hadm hc)] at hsh
          have hd : d = (N / k) * (count (word G.twist) k % 2) := (Option.some.inj hsh).symm
          rcases hadm with ⟨hkpos, ⟨r, hr⟩, htrep⟩
          have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hkpos]
          obtain ⟨ch, hch_rep, _, _, hch_fail⟩ :=
            ring_optimum G hring (by linarith : N = r * k) htrep
          let Wopt : Fin N → Clock := fun i => Parallaxis.Repair.Cycle.clocks k (ch i)
          have hW_ticks : ticks id Wopt = ticks ch (Parallaxis.Repair.Cycle.clocks k) := rfl
          have hW_limit : (G.system id).limit Wopt =
              (G.system ch).limit (Parallaxis.Repair.Cycle.clocks k) := by
            funext i
            rw [G.final_value id Wopt i, G.final_value ch (Parallaxis.Repair.Cycle.clocks k) i, hW_ticks]
          have hrep := periodic_repair_to_pege_rep G hring hpar ⟨hkpos, ⟨r, hr⟩, htrep⟩ Wopt
            (hW_ticks ▸ hch_rep)
          refine Nat.sInf_le ⟨rotSubgroup N k, hrep.1, _, hrep.2.1, hrep.2.2.1, ?_⟩
          rw [hrep.2.2.2, hW_limit, hch_fail, hd, hdiv]
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hadm)] at hsh
          cases hsh
  · simp only [hsp, ite_false]

/-- **Derived Subgroup-Order Formula** for `bocksteinGerbeShadow N hol k`:
derived from representative support minimization (including `hol = false` and `N = 1`). -/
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
    refine Nat.sInf_le ⟨H, hidx, 0, rfl, fun _ _ => rfl, ?_⟩
    change (Finset.univ.filter (fun x : ZMod N => (0 : ZMod N → ZMod 2) x = 1)).card = 0
    simp
  · simp only [h, ite_false]

theorem bocksteinGerbeShadow_true (N k : ℕ) [NeZero N] :
    bocksteinGerbeShadow N true k =
      by classical exact (if OddBlock N k then some (N / k) else none) := by
  classical
  rw [← varWordFixedShadow_eq_bocksteinGerbeShadow N true k]
  unfold varWordFixedShadow
  rw [varWordFixed_admissible_iff_bocksteinSplitsAt N true k, ← oddBlock_iff_bocksteinSplitsAt]
  by_cases hodd : OddBlock N k
  · simp only [hodd, ite_true]
    apply congrArg some
    obtain ⟨H₀, hidx₀, hval₀⟩ := (oddBlock_iff_exists_valid_subgroup N k).mp hodd
    have ⟨hmul₀, hdiv₀⟩ := card_of_index_eq hidx₀
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · rw [mul_zero] at hmul₀; exact absurd hmul₀.symm (NeZero.ne N)
      · exact hp
    have hkdvd₀ : k ∣ N := ⟨Nat.card H₀, by linarith⟩
    have htw_word : word (pulseCycleGraph N k).twist = pulse k := by
      funext i; unfold word Graph.twist Graph.initial pulseCycleGraph pulse
      apply propext; simp [Nat.mod_mod_of_dvd i hkdvd₀]
    have htrep : Repeats (word (pulseCycleGraph N k).twist) k := by
      rw [htw_word]; intro i; simp [pulse]
    have hcntk : count (word (pulseCycleGraph N k).twist) k = 1 := by
      rw [htw_word]; exact pulse_count hkpos
    have hcntN : count (word (pulseCycleGraph N k).twist) N = Nat.card H₀ := by
      have hlap := count_laps htrep (Nat.card H₀)
      rw [hmul₀, hcntk, mul_one] at hlap
      exact hlap
    have hcard_odd : Nat.card H₀ % 2 = 1 := by
      have hcop := (Pege.winding_valid_iff N 2 H₀).mp hval₀
      have hndvd : ¬ 2 ∣ Nat.card H₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
      omega
    have hadm₀ : FixedCycleAdmissible (pulseCycleGraph N k) k :=
      ⟨hkpos, ⟨Nat.card H₀, by linarith⟩, htrep⟩
    have hsh₀ : fixedCycleShadow (pulseCycleGraph N k) k = some (N / k) := by
      rw [fixedCycleShadow_eq (pulseCycleGraph N k) (fun _ => rfl) k,
        ite_eq_left_iff.mpr (fun hc => absurd hadm₀ hc), hcntk]
      simp
    apply le_antisymm
    · exact Nat.sInf_le ⟨pulseCycleGraph N k, fun _ => rfl, by rw [hcntN]; exact hcard_odd, hsh₀⟩
    · refine le_csInf ⟨N / k, pulseCycleGraph N k, fun _ => rfl, by rw [hcntN]; exact hcard_odd, hsh₀⟩ ?_
      rintro d ⟨G, hring, hpar, hsh⟩
      rw [fixedCycleShadow_eq G hring k] at hsh
      by_cases hadm : FixedCycleAdmissible G k
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hadm hc)] at hsh
        have hd : d = (N / k) * (count (word G.twist) k % 2) := (Option.some.inj hsh).symm
        rcases hadm with ⟨_, ⟨r, hr⟩, hrepG⟩
        have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hkpos]
        have hlap : count (word G.twist) N = r * count (word G.twist) k := by
          have := count_laps hrepG r
          rwa [show r * k = N by linarith] at this
        rw [hlap, Nat.mul_mod] at hpar
        have hck_odd : count (word G.twist) k % 2 = 1 := by
          have ha : r % 2 = 0 ∨ r % 2 = 1 := by omega
          have hb : count (word G.twist) k % 2 = 0 ∨ count (word G.twist) k % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp_all
        rw [hd, hck_odd, mul_one]
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hadm)] at hsh
        cases hsh
  · simp only [hodd, ite_false]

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
      by classical exact (if OddBlock N k then some (N / k) else none) := by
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
      · rw [hm, (hopt m).1, pulse_count hkpos]; simp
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

theorem causalCycleShadow_eq_bocksteinGerbeShadow (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) :
    causalCycleShadow N hol k = bocksteinGerbeShadow N hol k := by
  cases hol
  · rw [causalCycleShadow_false, bocksteinGerbeShadow_false]
  · rw [causalCycleShadow_true, bocksteinGerbeShadow_true]

/-- **Variable-word compaction equivalence**: `causalCycleSystem N hol`,
`varWordFixedSystem N hol`, and `bocksteinGerbeSystem N hol` are all
`FullFaceEquiv` on `cycleCompactionFace`. -/
theorem causalCycle_fullFaceEquiv_bocksteinGerbe (N : ℕ) [NeZero N] (hol : Bool) :
    FullFaceEquiv (causalCycleSystem N hol) (bocksteinGerbeSystem N hol) ∧
    FullFaceEquiv (varWordFixedSystem N hol) (bocksteinGerbeSystem N hol) :=
  ⟨faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ k => causalCycleShadow_eq_bocksteinGerbeShadow N hol k
        step_rel := fun _ _ => trivial },
   faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ k => varWordFixedShadow_eq_bocksteinGerbeShadow N hol k
        step_rel := fun _ _ => trivial }⟩

/-- **Variable-word faithfulness**: on `cycleCompactionFace`, both passive and full
equivalence of `causalCycleSystem N hol` recover `(N, hol)` uniquely. -/
theorem causalCycle_passiveFaceEquiv_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hol₁ hol₂ : Bool) :
    FaceEquiv (PassiveProtocols cycleCompactionFace)
        (causalCycleSystem N₁ hol₁) (causalCycleSystem N₂ hol₂) ↔
      N₁ = N₂ ∧ hol₁ = hol₂ := by
  constructor
  · intro h
    have heq : ∀ k : ℕ, causalCycleShadow N₁ hol₁ k = causalCycleShadow N₂ hol₂ k := fun k => by
      have ht := congrArg Prod.snd (h Unit (probePeriod k) (fun _ _ => rfl) 0)
      exact ht
    have hself : ∀ (N : ℕ) [NeZero N] (hol : Bool), (causalCycleShadow N hol N).isSome := by
      intro N _ hol
      cases hol
      · rw [causalCycleShadow_false, ite_eq_left_iff.mpr (fun hc => absurd ⟨NeZero.pos N, dvd_refl N⟩ hc)]
        rfl
      · classical
        have hodd : OddBlock N N := (odd_block_iff (NeZero.pos N)).mpr ⟨1, by simp, rfl⟩
        rw [causalCycleShadow_true, ite_eq_left_iff.mpr (fun hc => absurd hodd hc)]
        rfl
    have hle : ∀ (N k : ℕ) [NeZero N] (hol : Bool), (causalCycleShadow N hol k).isSome → k ≤ N := by
      intro N k _ hol hs
      cases hol
      · rw [causalCycleShadow_false] at hs
        by_cases hc : 0 < k ∧ k ∣ N
        · exact Nat.le_of_dvd (NeZero.pos N) hc.2
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hs; cases hs
      · classical
        rw [causalCycleShadow_true] at hs
        by_cases hc : OddBlock N k
        · obtain ⟨H, hidx, _⟩ := (oddBlock_iff_exists_valid_subgroup N k).mp hc
          have ⟨hmul, _⟩ := card_of_index_eq hidx
          exact Nat.le_of_dvd (NeZero.pos N) ⟨Nat.card H, by linarith⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hs; cases hs
    have hN12 : N₁ ≤ N₂ := hle N₂ N₁ hol₂ (heq N₁ ▸ hself N₁ hol₁)
    have hN21 : N₂ ≤ N₁ := hle N₁ N₂ hol₁ ((heq N₂).symm ▸ hself N₂ hol₂)
    have hN : N₁ = N₂ := le_antisymm hN12 hN21
    subst hN
    have hhol : hol₁ = hol₂ := by
      have hN := heq N₁
      cases hol₁ <;> cases hol₂
      · rfl
      · classical
        have hodd : OddBlock N₁ N₁ := (odd_block_iff (NeZero.pos N₁)).mpr ⟨1, by simp, rfl⟩
        rw [causalCycleShadow_false, causalCycleShadow_true,
          ite_eq_left_iff.mpr (fun hc => absurd ⟨NeZero.pos N₁, dvd_refl N₁⟩ hc),
          ite_eq_left_iff.mpr (fun hc => absurd hodd hc),
          Nat.div_self (NeZero.pos N₁)] at hN
        exact absurd (Option.some.inj hN) (by omega)
      · classical
        have hodd : OddBlock N₁ N₁ := (odd_block_iff (NeZero.pos N₁)).mpr ⟨1, by simp, rfl⟩
        rw [causalCycleShadow_true, causalCycleShadow_false,
          ite_eq_left_iff.mpr (fun hc => absurd hodd hc),
          ite_eq_left_iff.mpr (fun hc => absurd ⟨NeZero.pos N₁, dvd_refl N₁⟩ hc),
          Nat.div_self (NeZero.pos N₁)] at hN
        exact absurd (Option.some.inj hN) (by omega)
      · rfl
    exact ⟨rfl, hhol⟩
  · rintro ⟨rfl, rfl⟩
    exact fun _ _ _ _ => rfl

theorem causalCycle_fullFaceEquiv_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hol₁ hol₂ : Bool) :
    FullFaceEquiv (causalCycleSystem N₁ hol₁) (causalCycleSystem N₂ hol₂) ↔
      N₁ = N₂ ∧ hol₁ = hol₂ := by
  constructor
  · intro h
    exact (causalCycle_passiveFaceEquiv_iff hol₁ hol₂).mp
      (faceEquiv_of_sub (fun _ _ _ => trivial) h)
  · rintro ⟨rfl, rfl⟩
    exact fun _ _ _ _ => rfl

/-- **Representative-cost comparison control at `N = k = 3`**: `111` and `100`
(`unitWinding 3`) lie in the same Pege class `bocksteinClass 3 true` via potential
`001`, both fixed by `⊥` (`index = 3`), with support sizes `3` and `1`, and
`bocksteinGerbeShadow 3 true 3 = some 1`. -/
theorem repCost_N3_k3_control :
    let s111 : Pege.States (ZMod 3) 2 := fun _ => 1
    let s100 : Pege.States (ZMod 3) 2 := Pege.FreeGraph.toStates 2 (unitWinding 3)
    let f001 : ZMod 3 → ZMod 2 := fun x => if x = 2 then 1 else 0
    (∀ e : ZMod 3, s111 e = s100 e + (f001 (e + 1) - f001 e)) ∧
    (Pege.cycle 3).obs 2 s111 = bocksteinClass 3 true ∧
    (Pege.cycle 3).obs 2 s100 = bocksteinClass 3 true ∧
    (⊥ : Subgroup (Multiplicative (ZMod 3))).index = 3 ∧
    (∀ h ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))), h • s111 = s111 ∧ h • s100 = s100) ∧
    supportCard s111 = 3 ∧
    supportCard s100 = 1 ∧
    bocksteinGerbeShadow 3 true 3 = some 1 := by
  intro s111 s100 f001
  have hdiff : ∀ e : ZMod 3, s111 e = s100 e + (f001 (e + 1) - f001 e) := by decide
  have hobs100 : (Pege.cycle 3).obs 2 s100 = bocksteinClass 3 true := rfl
  have hobs111 : (Pege.cycle 3).obs 2 s111 = bocksteinClass 3 true := by
    rw [← hobs100]
    symm
    exact FreeGraph.obs_eq_iff.mpr ⟨f001, hdiff⟩
  have hidx : (⊥ : Subgroup (Multiplicative (ZMod 3))).index = 3 := by
    rw [Subgroup.index_bot, Pege.card_rotations]
  have hfix : ∀ h ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))), h • s111 = s111 ∧ h • s100 = s100 := by
    intro h hh
    rw [Subgroup.mem_bot.mp hh, one_smul, one_smul]
    exact ⟨rfl, rfl⟩
  have hsh : bocksteinGerbeShadow 3 true 3 = some 1 := by
    classical
    have hodd : OddBlock 3 3 := (odd_block_iff (by omega)).mpr ⟨1, by norm_num, rfl⟩
    rw [bocksteinGerbeShadow_true 3 3, ite_eq_left_iff.mpr (fun hc => absurd hodd hc)]
  exact ⟨hdiff, hobs111, hobs100, hidx, hfix, by decide, by decide, hsh⟩

/-! ### Section 3: Genuine Degree-2 Bockstein Splitting & Finite Rotation-Set Covers -/

/-- **Degree-2 Bockstein Subgroup Splitting Theorem**: restriction of
`bocksteinCocycle N 1` to a subgroup `H ≤ C_N` splits iff `Nat.card H` is odd,
iff `Pege.Valid (Pege.windingObstruction N) 2 H`, iff `H` fixes a representative
of the mod-2 winding-1 Pege class. -/
theorem bocksteinCocycle_splits_iff (N : ℕ) [NeZero N]
    (H : Subgroup (Multiplicative (ZMod N))) :
    CocycleSplitsOn (bocksteinCocycle N 1) H ↔ (Nat.card H).Coprime 2 := by
  have ⟨hmul, hdiv⟩ := card_of_index_eq (H := H) rfl
  set k := H.index
  set r := Nat.card H
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
    · exact hp
  have hrpos : 0 < r := Nat.card_pos
  have hkdvd : k ∣ N := ⟨r, by linarith⟩
  have hHeq : H = rotSubgroup N k := eq_rotSubgroup_of_index H
  have hmem_dvd : ∀ x : H, k ∣ (Multiplicative.toAdd x.1).val := fun x => by
    have hx : x.1 ∈ rotSubgroup N k := hHeq ▸ x.2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hadd : m • (k : ZMod N) = Multiplicative.toAdd x.1 := by
      have := congrArg Multiplicative.toAdd hm; simpa using this
    have hsub : ((Multiplicative.toAdd x.1).val : ℤ) - m * (k : ℤ) ≡ 0 [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ← zsmul_eq_mul, hadd, sub_self]
    obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hsub
    have hzdvd : (k : ℤ) ∣ ((Multiplicative.toAdd x.1).val : ℤ) :=
      ⟨m + (r : ℤ) * q, by
        have hNz : (N : ℤ) = (k : ℤ) * (r : ℤ) := by exact_mod_cast (by linarith : N = k * r)
        rw [hNz] at hq; linarith⟩
    exact Int.natCast_dvd_natCast.mp hzdvd
  constructor
  · rintro ⟨φ, hφ⟩
    suffices hodd : r % 2 = 1 by
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
    by_cases hr1 : r = 1
    · omega
    · have hr2 : 2 ≤ r := by omega
      have hφ1 : φ 1 = 0 := by
        have h00 := hφ 1 1
        simp only [OneMemClass.coe_one, toAdd_one, mul_one, bocksteinCocycle_zero_left] at h00
        have hsub : φ 1 - φ 1 - φ 1 = -φ 1 := by ring
        rw [hsub] at h00
        have hneg : ∀ z : ZMod 2, -z = z := by decide
        rw [hneg] at h00
        exact h00.symm
      have hg_mem : Multiplicative.ofAdd (k : ZMod N) ∈ H := hHeq.symm ▸ Subgroup.mem_zpowers _
      let g : H := ⟨Multiplicative.ofAdd (k : ZMod N), hg_mem⟩
      have hpow_val : ∀ m : ℕ, m < r → (Multiplicative.toAdd (g ^ m).1).val = m * k := by
        intro m hm
        have hadd : Multiplicative.toAdd (g ^ m).1 = ((m * k : ℕ) : ZMod N) := by
          have : (g ^ m).1 = (Multiplicative.ofAdd (k : ZMod N)) ^ m := by
            rw [Subgroup.coe_pow]
          rw [this, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_mul]
        rw [hadd, ZMod.val_natCast_of_lt (by nlinarith)]
      have hφ_pow : ∀ m : ℕ, m < r → φ (g ^ m) = (m : ZMod 2) * φ g := by
        intro m
        induction m with
        | zero => intro _; simp [hφ1]
        | succ m ih =>
          intro hm
          have hlt : m < r := by omega
          have hstep := hφ (g ^ m) g
          have hcarry0 : bocksteinCocycle N 1 (Multiplicative.toAdd (g ^ m).1)
              (Multiplicative.toAdd g.1) = 0 := by
            unfold bocksteinCocycle Pege.carry
            have hg1 : (Multiplicative.toAdd g.1).val = k := by
              simpa using hpow_val 1 (by omega)
            rw [hpow_val m hlt, hg1]
            have hsumlt : m * k + k < N := by nlinarith
            rw [Nat.div_eq_of_lt hsumlt]; simp
          rw [hcarry0, ← pow_succ, ih hlt] at hstep
          push_cast
          linear_combination -hstep
      have hgr1 : g ^ r = 1 := by
        classical
        let _ : Fintype H := Fintype.ofFinite H
        change g ^ Nat.card H = 1
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hwrap := hφ (g ^ (r - 1)) g
      have hpow_r : g ^ (r - 1) * g = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hrpos, hgr1]
      have hcarry1 : bocksteinCocycle N 1 (Multiplicative.toAdd (g ^ (r - 1)).1)
          (Multiplicative.toAdd g.1) = 1 := by
        unfold bocksteinCocycle Pege.carry
        have hg1 : (Multiplicative.toAdd g.1).val = k := by
          simpa using hpow_val 1 (by omega)
        rw [hpow_val (r - 1) (by omega), hg1]
        have hsumN : (r - 1) * k + k = N := by
          have : (r - 1) * k + k = (r - 1 + 1) * k := by ring
          rw [this, Nat.sub_add_cancel hrpos, hmul]
        rw [hsumN, Nat.div_self (NeZero.pos N)]
        simp
      rw [hcarry1, hpow_r, hφ1, hφ_pow (r - 1) (by omega)] at hwrap
      have hcast : ((r - 1 : ℕ) : ZMod 2) + 1 = (r : ZMod 2) := by
        rw [show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl, ← Nat.cast_add, Nat.sub_add_cancel hrpos]
      have hneg : ∀ z : ZMod 2, -z = z := by decide
      have hrphi : (r : ZMod 2) * φ g = 1 := by
        have h1 : 0 - ((r - 1 : ℕ) : ZMod 2) * φ g - φ g = -(((r - 1 : ℕ) : ZMod 2) + 1) * φ g := by ring
        rw [h1, hcast, neg_mul, hneg] at hwrap
        exact hwrap.symm
      by_contra hnotodd
      have hrev : r % 2 = 0 := by omega
      have hr0 : (r : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff r 2).mpr (Nat.dvd_of_mod_eq_zero hrev)
      rw [hr0, zero_mul] at hrphi
      exact zero_ne_one hrphi
  · intro hcop
    have hndvd : ¬ 2 ∣ r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
    have hrodd : r % 2 = 1 := by omega
    have hr1 : (r : ZMod 2) = 1 := by
      have := Nat.div_add_mod r 2
      rw [← this, hrodd]; push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    refine ⟨fun x => (((Multiplicative.toAdd x.1).val / k : ℕ) : ZMod 2), fun x y => ?_⟩
    set a := Multiplicative.toAdd x.1
    set b := Multiplicative.toAdd y.1
    have ha : k ∣ a.val := hmem_dvd x
    have hb : k ∣ b.val := hmem_dvd y
    set q₁ := a.val / k
    set q₂ := b.val / k
    have hqa : q₁ * k = a.val := Nat.div_mul_cancel ha
    have hqb : q₂ * k = b.val := Nat.div_mul_cancel hb
    have hq1_lt : q₁ < r := by
      have := ZMod.val_lt a; nlinarith
    have hq2_lt : q₂ < r := by
      have := ZMod.val_lt b; nlinarith
    have hadd_eq : Multiplicative.toAdd (x * y).1 = a + b := by
      simp [a, b]
    unfold bocksteinCocycle Pege.carry
    dsimp only
    rw [one_mul, hadd_eq]
    by_cases hlt : q₁ + q₂ < r
    · have hsum_lt : a.val + b.val < N := by nlinarith
      have hval_add : (a + b).val = (q₁ + q₂) * k := by
        rw [ZMod.val_add, Nat.mod_eq_of_lt hsum_lt]; linarith
      rw [Nat.div_eq_of_lt hsum_lt, hval_add, Nat.mul_div_cancel _ hkpos]
      push_cast; ring
    · have hge : r ≤ q₁ + q₂ := by omega
      have hsum_ge : N ≤ a.val + b.val := by nlinarith
      have hsum_lt2 : a.val + b.val < 2 * N := by nlinarith
      have hdiv1 : (a.val + b.val) / N = 1 := by
        have h1 : 1 * N ≤ a.val + b.val := by linarith
        have h2 : a.val + b.val < 2 * N := hsum_lt2
        exact Nat.le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr h2))
          ((Nat.le_div_iff_mul_le (NeZero.pos N)).mpr h1)
      have hval_add : (a + b).val = (q₁ + q₂ - r) * k := by
        rw [ZMod.val_add]
        have hmod : (a.val + b.val) % N = a.val + b.val - N := by
          have := Nat.mod_add_div (a.val + b.val) N
          rw [hdiv1, mul_one] at this; omega
        rw [hmod]
        have hsub : (q₁ + q₂ - r) * k = (q₁ + q₂) * k - r * k := Nat.sub_mul _ _ _
        rw [hsub, hmul, add_mul, hqa, hqb]
      rw [hdiv1, hval_add, Nat.mul_div_cancel _ hkpos]
      have hcast_sub : ((q₁ + q₂ - r : ℕ) : ZMod 2) = (q₁ : ZMod 2) + (q₂ : ZMod 2) - (r : ZMod 2) := by
        rw [Nat.cast_sub hge, Nat.cast_add]
      rw [hcast_sub, hr1]
      have hneg : ∀ z : ZMod 2, -z = z := by decide
      have : ((q₁ : ZMod 2) + (q₂ : ZMod 2) - 1) - (q₁ : ZMod 2) - (q₂ : ZMod 2) = -1 := by ring
      rw [this, hneg]; rfl

theorem bocksteinCocycle_splits_iff_pege (N : ℕ) [NeZero N]
    (H : Subgroup (Multiplicative (ZMod N))) :
    CocycleSplitsOn (bocksteinCocycle N 1) H ↔
      Pege.Valid (Pege.windingObstruction N) 2 H ∧
      ∃ s : Pege.States (ZMod N) 2,
        (Pege.cycle N).obs 2 s = (Pege.cycle N).classOf 2 (unitWinding N) ∧
        ∀ h ∈ H, h • s = s := by
  rw [bocksteinCocycle_splits_iff N H, ← Pege.winding_valid_iff N 2 H]
  exact ⟨fun h => ⟨h, (fixes_unitWinding_iff_valid N H).mpr h⟩, fun h => h.1⟩

/-- **Orbit-wise Splitting Cover Theorem (Shapiro's Lemma for `bocksteinCocycle N 1`)**:
for any finite `C_N`-set `E`, `CoverSplits (bocksteinCocycle N 1) E` holds iff
`bocksteinCocycle N 1` splits on `stabilizer C_N e` for every `e : E`. -/
theorem coverSplits_iff_stabilizers (N : ℕ) [NeZero N]
    (E : Type) [MulAction (Multiplicative (ZMod N)) E] :
    CoverSplits (bocksteinCocycle N 1) E ↔
      ∀ e : E, CocycleSplitsOn (bocksteinCocycle N 1)
        (MulAction.stabilizer (Multiplicative (ZMod N)) e) := by
  constructor
  · rintro ⟨ψ, hψ⟩ e
    refine ⟨fun x => ψ (Multiplicative.toAdd x.1) e, fun x y => ?_⟩
    have hst : y.1 • e = e := MulAction.mem_stabilizer_iff.mp y.2
    have h1 := hψ (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) e
    have hof : Multiplicative.ofAdd (Multiplicative.toAdd y.1) = y.1 := rfl
    rw [hof, hst] at h1
    simpa using h1
  · intro hstab
    classical
    -- Construct a splitting `ψ` orbit by orbit using the `MarkedExt N 1` central extension
    let G := Multiplicative (ZMod N)
    let orbRep : MulAction.orbitRel.Quotient G E → E := Quotient.out
    have horb_mem : ∀ e : E, ∃ g : G, g • orbRep (Quotient.mk'' e) = e := fun e => by
      have hrel : MulAction.orbitRel G E (orbRep (Quotient.mk'' e)) e :=
        Quotient.exact' (Quotient.out_eq (Quotient.mk'' e))
      have hsymm : MulAction.orbitRel G E e (orbRep (Quotient.mk'' e)) :=
        (MulAction.orbitRel G E).symm hrel
      exact hsymm
    let tr : E → G := fun e => (horb_mem e).choose
    have htr : ∀ e : E, tr e • orbRep (Quotient.mk'' e) = e := fun e => (horb_mem e).choose_spec
    have hstab_split : ∀ q : MulAction.orbitRel.Quotient G E,
        ∃ φ : MulAction.stabilizer G (orbRep q) → ZMod 2,
          ∀ x y : MulAction.stabilizer G (orbRep q),
            bocksteinCocycle N 1 (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) =
              φ (x * y) - φ x - φ y := fun q => hstab (orbRep q)
    let φOf : ∀ q : MulAction.orbitRel.Quotient G E,
        MulAction.stabilizer G (orbRep q) → ZMod 2 := fun q => (hstab_split q).choose
    have hφOf : ∀ (q : MulAction.orbitRel.Quotient G E)
        (x y : MulAction.stabilizer G (orbRep q)),
        bocksteinCocycle N 1 (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) =
          φOf q (x * y) - φOf q x - φOf q y := fun q => (hstab_split q).choose_spec
    -- For any `a : ZMod N` and `e : E`, `g_stab := (tr (ofAdd a • e))⁻¹ * ofAdd a * tr e` stabilizes `orbRep q`
    have hq_eq : ∀ (a : ZMod N) (e : E),
        (Quotient.mk'' (Multiplicative.ofAdd a • e) : MulAction.orbitRel.Quotient G E) =
          Quotient.mk'' e := fun a e =>
      Quotient.sound' ⟨Multiplicative.ofAdd a, rfl⟩
    have hg_mem : ∀ (a : ZMod N) (e : E),
        (tr (Multiplicative.ofAdd a • e))⁻¹ * Multiplicative.ofAdd a * tr e ∈
          MulAction.stabilizer G (orbRep (Quotient.mk'' e)) := fun a e => by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, htr e]
      have h1 := htr (Multiplicative.ofAdd a • e)
      rw [hq_eq a e] at h1
      calc (tr (Multiplicative.ofAdd a • e))⁻¹ • (Multiplicative.ofAdd a • e)
          = (tr (Multiplicative.ofAdd a • e))⁻¹ •
              (tr (Multiplicative.ofAdd a • e) • orbRep (Quotient.mk'' e)) := by rw [h1]
        _ = orbRep (Quotient.mk'' e) := inv_smul_smul _ _
    let hElem (a : ZMod N) (e : E) : MulAction.stabilizer G (orbRep (Quotient.mk'' e)) :=
      ⟨(tr (Multiplicative.ofAdd a • e))⁻¹ * Multiplicative.ofAdd a * tr e, hg_mem a e⟩
    -- Define `ψ a e` by reading the `ZMod 2` fiber defect of the lift `(ofAdd a, 0) * (tr e, 0) = (tr (a•e), ψ a e) * (hElem, φ hElem)`
    let ψ : ZMod N → E → ZMod 2 := fun a e =>
      bocksteinCocycle N 1 a (Multiplicative.toAdd (tr e)) -
        bocksteinCocycle N 1 (Multiplicative.toAdd (tr (Multiplicative.ofAdd a • e)))
          (Multiplicative.toAdd (hElem a e).1) -
        φOf (Quotient.mk'' e) (hElem a e)
    refine ⟨ψ, fun a b e => ?_⟩
    -- Compute in `MarkedExt N 1`: lift `x ↦ ⟨x, 0⟩` and `S q h = ⟨toAdd h, φOf q h⟩`
    let L : ZMod N → MarkedExt N 1 := fun x => ⟨x, 0⟩
    have hL_mul : ∀ x y : ZMod N,
        L x * L y = MarkedExt.mk (x + y) (bocksteinCocycle N 1 x y) := fun x y => by
      change MarkedExt.mk (x + y) (0 + 0 + bocksteinCocycle N 1 x y) = _
      simp
    let S (q : MulAction.orbitRel.Quotient G E) (h : MulAction.stabilizer G (orbRep q)) :
        MarkedExt N 1 :=
      ⟨Multiplicative.toAdd h.1, φOf q h⟩
    have hS_mul : ∀ (q : MulAction.orbitRel.Quotient G E)
        (x y : MulAction.stabilizer G (orbRep q)), S q (x * y) = S q x * S q y := fun q x y => by
      change MarkedExt.mk (Multiplicative.toAdd (x * y).1) (φOf q (x * y)) =
        MarkedExt.mk (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1)
          (φOf q x + φOf q y + bocksteinCocycle N 1 (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1))
      congr 1
      have hc := hφOf q x y
      linear_combination -hc
    have hS_cast : ∀ {q₁ q₂ : MulAction.orbitRel.Quotient G E} (hq : q₁ = q₂)
        (u : MulAction.stabilizer G (orbRep q₁)), S q₁ u = S q₂ (hq ▸ u) := fun hq _ => by
      subst hq; rfl
    have hstep : ∀ (x : ZMod N) (e' : E),
        L x * L (Multiplicative.toAdd (tr e')) =
          MarkedExt.mk (Multiplicative.toAdd (tr (Multiplicative.ofAdd x • e'))) (ψ x e') *
            S (Quotient.mk'' e') (hElem x e') := fun x e' => by
      change MarkedExt.mk (x + Multiplicative.toAdd (tr e'))
          (0 + 0 + bocksteinCocycle N 1 x (Multiplicative.toAdd (tr e'))) =
        MarkedExt.mk (Multiplicative.toAdd (tr (Multiplicative.ofAdd x • e')) +
            Multiplicative.toAdd (hElem x e').1)
          (ψ x e' + φOf (Quotient.mk'' e') (hElem x e') +
            bocksteinCocycle N 1 (Multiplicative.toAdd (tr (Multiplicative.ofAdd x • e')))
              (Multiplicative.toAdd (hElem x e').1))
      congr 1
      · dsimp only [hElem, G]
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
        abel
      · dsimp only [ψ]; ring
    -- Compare `(L a * L b) * L (tr e)` with `L a * (L b * L (tr e))`!
    have hmul_ab : Multiplicative.ofAdd (a + b) • e =
        Multiplicative.ofAdd a • (Multiplicative.ofAdd b • e) := by
      rw [ofAdd_add, mul_smul]
    have hcoc_h : hElem (a + b) e =
        (hq_eq b e ▸ hElem a (Multiplicative.ofAdd b • e)) * hElem b e := by
      apply Subtype.ext
      have hcast : ∀ {q₁ q₂ : MulAction.orbitRel.Quotient G E} (hq' : q₁ = q₂)
          (u : MulAction.stabilizer G (orbRep q₁)),
          (hq' ▸ u : MulAction.stabilizer G (orbRep q₂)).1 = u.1 := fun hq' _ => by subst hq'; rfl
      rw [Subgroup.coe_mul, hcast (hq_eq b e)]
      change (tr (Multiplicative.ofAdd (a + b) • e))⁻¹ * Multiplicative.ofAdd (a + b) * tr e =
        ((tr (Multiplicative.ofAdd a • (Multiplicative.ofAdd b • e)))⁻¹ *
            Multiplicative.ofAdd a * tr (Multiplicative.ofAdd b • e)) *
          ((tr (Multiplicative.ofAdd b • e))⁻¹ * Multiplicative.ofAdd b * tr e)
      rw [hmul_ab, ofAdd_add]
      group
    -- Central element `(0, u)` commutes and adds `u` to fiber
    have hcent : ∀ (x : MarkedExt N 1) (u : ZMod 2),
        MarkedExt.mk (0 : ZMod N) u * x = MarkedExt.mk x.base (u + x.fiber) := fun x u => by
      cases x with | mk xb xf =>
      change MarkedExt.mk (0 + xb) (u + xf + bocksteinCocycle N 1 0 xb) = MarkedExt.mk xb (u + xf)
      rw [zero_add, bocksteinCocycle_zero_left, add_zero]
    have hcent_comm : ∀ (x : MarkedExt N 1) (u : ZMod 2),
        x * MarkedExt.mk (0 : ZMod N) u = MarkedExt.mk (0 : ZMod N) u * x := fun x u => by
      cases x with | mk xb xf =>
      change MarkedExt.mk (xb + 0) (xf + u + bocksteinCocycle N 1 xb 0) =
        MarkedExt.mk (0 + xb) (u + xf + bocksteinCocycle N 1 0 xb)
      rw [add_zero, zero_add, add_comm xf u, bocksteinCocycle_zero_right, bocksteinCocycle_zero_left]
    have hcent_mul : ∀ (u v : ZMod 2),
        MarkedExt.mk (0 : ZMod N) u * MarkedExt.mk (0 : ZMod N) v =
          MarkedExt.mk (0 : ZMod N) (u + v) := fun u v => by
      rw [hcent]
    have hmk_split : ∀ (x : ZMod N) (u : ZMod 2),
        MarkedExt.mk x u = MarkedExt.mk (0 : ZMod N) u * L x := fun x u => by
      rw [hcent]; simp [L]
    let Q := L (Multiplicative.toAdd (tr (Multiplicative.ofAdd (a + b) • e))) *
      S (Quotient.mk'' e) (hElem (a + b) e)
    have hLHS : (L a * L b) * L (Multiplicative.toAdd (tr e)) =
        MarkedExt.mk (0 : ZMod N) (bocksteinCocycle N 1 a b + ψ (a + b) e) * Q := by
      calc (L a * L b) * L (Multiplicative.toAdd (tr e))
          = (MarkedExt.mk (0 : ZMod N) (bocksteinCocycle N 1 a b) * L (a + b)) *
              L (Multiplicative.toAdd (tr e)) := by rw [hL_mul, hmk_split]
        _ = MarkedExt.mk (0 : ZMod N) (bocksteinCocycle N 1 a b) *
              (L (a + b) * L (Multiplicative.toAdd (tr e))) := mul_assoc _ _ _
        _ = MarkedExt.mk (0 : ZMod N) (bocksteinCocycle N 1 a b) *
              (MarkedExt.mk (0 : ZMod N) (ψ (a + b) e) * Q) := by
              rw [hstep (a + b) e, hmk_split (Multiplicative.toAdd (tr (Multiplicative.ofAdd (a + b) • e))), mul_assoc]
        _ = (MarkedExt.mk (0 : ZMod N) (bocksteinCocycle N 1 a b) *
              MarkedExt.mk (0 : ZMod N) (ψ (a + b) e)) * Q := (mul_assoc _ _ _).symm
        _ = MarkedExt.mk (0 : ZMod N) (bocksteinCocycle N 1 a b + ψ (a + b) e) * Q := by
              rw [hcent_mul]
    have hRHS : L a * (L b * L (Multiplicative.toAdd (tr e))) =
        MarkedExt.mk (0 : ZMod N) (ψ b e + ψ a (Multiplicative.ofAdd b • e)) * Q := by
      calc L a * (L b * L (Multiplicative.toAdd (tr e)))
          = L a * ((MarkedExt.mk (0 : ZMod N) (ψ b e) *
              L (Multiplicative.toAdd (tr (Multiplicative.ofAdd b • e)))) *
                S (Quotient.mk'' e) (hElem b e)) := by rw [hstep b e, hmk_split]
        _ = (L a * MarkedExt.mk (0 : ZMod N) (ψ b e)) *
              (L (Multiplicative.toAdd (tr (Multiplicative.ofAdd b • e))) *
                S (Quotient.mk'' e) (hElem b e)) := by simp only [mul_assoc]
        _ = (MarkedExt.mk (0 : ZMod N) (ψ b e) * L a) *
              (L (Multiplicative.toAdd (tr (Multiplicative.ofAdd b • e))) *
                S (Quotient.mk'' e) (hElem b e)) := by rw [hcent_comm]
        _ = MarkedExt.mk (0 : ZMod N) (ψ b e) *
              ((L a * L (Multiplicative.toAdd (tr (Multiplicative.ofAdd b • e)))) *
                S (Quotient.mk'' e) (hElem b e)) := by simp only [mul_assoc]
        _ = MarkedExt.mk (0 : ZMod N) (ψ b e) *
              (((MarkedExt.mk (0 : ZMod N) (ψ a (Multiplicative.ofAdd b • e)) *
                  L (Multiplicative.toAdd (tr (Multiplicative.ofAdd a • (Multiplicative.ofAdd b • e))))) *
                  S (Quotient.mk'' (Multiplicative.ofAdd b • e)) (hElem a (Multiplicative.ofAdd b • e))) *
                S (Quotient.mk'' e) (hElem b e)) := by
              rw [hstep a (Multiplicative.ofAdd b • e),
                hmk_split (Multiplicative.toAdd (tr (Multiplicative.ofAdd a • (Multiplicative.ofAdd b • e))))]
        _ = (MarkedExt.mk (0 : ZMod N) (ψ b e) *
              MarkedExt.mk (0 : ZMod N) (ψ a (Multiplicative.ofAdd b • e))) *
              (L (Multiplicative.toAdd (tr (Multiplicative.ofAdd a • (Multiplicative.ofAdd b • e)))) *
                (S (Quotient.mk'' e) (hq_eq b e ▸ hElem a (Multiplicative.ofAdd b • e)) *
                  S (Quotient.mk'' e) (hElem b e))) := by
              rw [hS_cast (hq_eq b e)]
              simp only [mul_assoc]
        _ = MarkedExt.mk (0 : ZMod N) (ψ b e + ψ a (Multiplicative.ofAdd b • e)) * Q := by
              rw [hcent_mul, ← hS_mul, ← hcoc_h, ← hmul_ab]
    have heq := (mul_assoc (L a) (L b) (L (Multiplicative.toAdd (tr e)))).trans hRHS
    rw [hLHS] at heq
    have hcancel := mul_right_cancel heq
    have hfib := congrArg MarkedExt.fiber hcancel
    dsimp only at hfib
    have hneg : ∀ z : ZMod 2, -z = z := by decide
    have h1 : bocksteinCocycle N 1 a b =
        ψ b e + ψ a (Multiplicative.ofAdd b • e) - ψ (a + b) e := by
      linear_combination hfib
    rw [h1, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, hneg]
    ring

/-- **Universal lower bound on every nonempty finite splitting cover**: if `E` is
a nonempty finite `C_N`-set splitting `bocksteinCocycle N 1`, then every orbit has
size divisible by `2 ^ N.factorization 2`, so `2 ^ N.factorization 2 ≤ Fintype.card E`. -/
theorem coverSplits_card_ge (N : ℕ) [NeZero N]
    (E : Type) [Fintype E] [MulAction (Multiplicative (ZMod N)) E]
    (hne : Nonempty E) (hsp : CoverSplits (bocksteinCocycle N 1) E) :
    2 ^ N.factorization 2 ≤ Fintype.card E := by
  classical
  obtain ⟨e₀⟩ := hne
  have hst := (coverSplits_iff_stabilizers N E).mp hsp e₀
  have hcop : (Nat.card (MulAction.stabilizer (Multiplicative (ZMod N)) e₀)).Coprime 2 :=
    (bocksteinCocycle_splits_iff N _).mp hst
  have ⟨hmul, _⟩ := card_of_index_eq (H := MulAction.stabilizer (Multiplicative (ZMod N)) e₀) rfl
  have h2dvd : 2 ^ N.factorization 2 ∣ (MulAction.stabilizer (Multiplicative (ZMod N)) e₀).index := by
    have h2N : 2 ^ N.factorization 2 ∣
        Nat.card (MulAction.stabilizer (Multiplicative (ZMod N)) e₀) *
          (MulAction.stabilizer (Multiplicative (ZMod N)) e₀).index := by
      rw [hmul]
      exact Nat.ordProj_dvd N 2
    exact (hcop.symm.pow_left _).dvd_of_dvd_mul_left h2N
  have hidx_pos : 0 < (MulAction.stabilizer (Multiplicative (ZMod N)) e₀).index := by
    rcases Nat.eq_zero_or_pos (MulAction.stabilizer (Multiplicative (ZMod N)) e₀).index with h0 | hp
    · rw [h0, mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
    · exact hp
  have hle_idx : 2 ^ N.factorization 2 ≤ (MulAction.stabilizer (Multiplicative (ZMod N)) e₀).index :=
    Nat.le_of_dvd hidx_pos h2dvd
  have horb_le : (MulAction.stabilizer (Multiplicative (ZMod N)) e₀).index ≤ Fintype.card E := by
    rw [Subgroup.index_eq_card]
    let f : (Multiplicative (ZMod N) ⧸ MulAction.stabilizer (Multiplicative (ZMod N)) e₀) → E :=
      fun c => (MulAction.orbitEquivQuotientStabilizer (Multiplicative (ZMod N)) e₀).symm c
    have hinj : Function.Injective f := fun c₁ c₂ h =>
      (MulAction.orbitEquivQuotientStabilizer (Multiplicative (ZMod N)) e₀).symm.injective (Subtype.ext h)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hinj
  exact le_trans hle_idx horb_le

/-- **Transitive attainment of minimum splitting cover degree**: the transitive
coset space `C_N ⧸ rotSubgroup N (2 ^ N.factorization 2)` splits
`bocksteinCocycle N 1` and has cardinality `2 ^ N.factorization 2`. -/
theorem bockstein_transitive_cover_attains (N : ℕ) [NeZero N] :
    let H := rotSubgroup N (2 ^ N.factorization 2)
    let E := Multiplicative (ZMod N) ⧸ H
    Nonempty E ∧
    MulAction.IsPretransitive (Multiplicative (ZMod N)) E ∧
    Nat.card E = 2 ^ N.factorization 2 ∧
    CoverSplits (bocksteinCocycle N 1) E := by
  intro H E
  have hpos : 0 < 2 ^ N.factorization 2 := by positivity
  have hdvd : 2 ^ N.factorization 2 ∣ N := Nat.ordProj_dvd N 2
  have ⟨hidx, hcard⟩ := rotSubgroup_index_card hpos hdvd
  have hcop : (Nat.card H).Coprime 2 := by
    rw [hcard]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (NeZero.ne N)) |>.symm
  have hsp : CoverSplits (bocksteinCocycle N 1) E := by
    rw [coverSplits_iff_stabilizers]
    intro e
    rw [bocksteinCocycle_splits_iff]
    induction e using QuotientGroup.induction_on with | H g =>
      have hstab : MulAction.stabilizer (Multiplicative (ZMod N))
          (QuotientGroup.mk (s := H) g) = H := by
        ext x
        rw [MulAction.mem_stabilizer_iff]
        change QuotientGroup.mk (s := H) (x * g) = QuotientGroup.mk g ↔ x ∈ H
        rw [QuotientGroup.eq]
        have h1 : (x * g)⁻¹ * g = x⁻¹ := by
          rw [mul_comm x g, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        rw [h1]
        exact H.inv_mem_iff
      rw [hstab]
      exact hcop
  refine ⟨⟨QuotientGroup.mk 1⟩, ?_, ?_, hsp⟩
  · exact ⟨fun x y => by
      induction x using QuotientGroup.induction_on with | H g₁ =>
      induction y using QuotientGroup.induction_on with | H g₂ =>
      exact ⟨g₂ * g₁⁻¹, by
        change QuotientGroup.mk (s := H) (g₂ * g₁⁻¹ * g₁) = QuotientGroup.mk g₂
        rw [mul_assoc, inv_mul_cancel, mul_one]⟩⟩
  · rw [← Subgroup.index_eq_card]; exact hidx

/-- **Exact minimum splitting cover degree** (Lean model of the mod-2 result in
`Hodos.CyclicIndex.bocksteinOrbitFloor`): equals `2 ^ N.factorization 2` across
all nonempty finite `C_N`-sets (and attained on a transitive cover). -/
theorem bockstein_min_cover_degree (N : ℕ) [NeZero N] :
    sInf {d | ∃ (E : Type) (_ : Fintype E) (_ : MulAction (Multiplicative (ZMod N)) E),
      Nonempty E ∧ CoverSplits (bocksteinCocycle N 1) E ∧ Fintype.card E = d} =
    2 ^ N.factorization 2 := by
  classical
  have htr := bockstein_transitive_cover_attains N
  let H := rotSubgroup N (2 ^ N.factorization 2)
  let E := Multiplicative (ZMod N) ⧸ H
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 2 ^ N.factorization 2 := by
    rw [← Nat.card_eq_fintype_card]; exact htr.2.2.1
  have hmem : 2 ^ N.factorization 2 ∈
      {d | ∃ (E : Type) (_ : Fintype E) (_ : MulAction (Multiplicative (ZMod N)) E),
        Nonempty E ∧ CoverSplits (bocksteinCocycle N 1) E ∧ Fintype.card E = d} :=
    ⟨E, inferInstance, inferInstance, htr.1, htr.2.2.2, hcard⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro d ⟨E', _, _, hne, hsp, rfl⟩
    exact coverSplits_card_ge N E' hne hsp

/-- **Transitive index-`k` cover probe equivalence**: `OddBlock N k` holds iff
there exists a subgroup `H ≤ C_N` of index `k` whose transitive degree-`k`
coset cover `C_N ⧸ H` splits the degree-2 Bockstein cocycle `bocksteinCocycle N 1`. -/
theorem oddBlock_iff_transitive_cover (N k : ℕ) [NeZero N] :
    OddBlock N k ↔
      ∃ H : Subgroup (Multiplicative (ZMod N)),
        H.index = k ∧
        MulAction.IsPretransitive (Multiplicative (ZMod N)) (Multiplicative (ZMod N) ⧸ H) ∧
        Nat.card (Multiplicative (ZMod N) ⧸ H) = k ∧
        CoverSplits (bocksteinCocycle N 1) (Multiplicative (ZMod N) ⧸ H) := by
  rw [oddBlock_iff_exists_valid_subgroup]
  constructor
  · rintro ⟨H, hidx, hval⟩
    have hsp : CoverSplits (bocksteinCocycle N 1) (Multiplicative (ZMod N) ⧸ H) := by
      rw [coverSplits_iff_stabilizers]
      intro e
      rw [bocksteinCocycle_splits_iff]
      induction e using QuotientGroup.induction_on with | H g =>
        have hstab : MulAction.stabilizer (Multiplicative (ZMod N))
            (QuotientGroup.mk (s := H) g) = H := by
          ext x
          rw [MulAction.mem_stabilizer_iff]
          change QuotientGroup.mk (s := H) (x * g) = QuotientGroup.mk g ↔ x ∈ H
          rw [QuotientGroup.eq]
          have h1 : (x * g)⁻¹ * g = x⁻¹ := by
            rw [mul_comm x g, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          rw [h1]
          exact H.inv_mem_iff
        rw [hstab]
        exact (Pege.winding_valid_iff N 2 H).mp hval
    have htr : MulAction.IsPretransitive (Multiplicative (ZMod N)) (Multiplicative (ZMod N) ⧸ H) :=
      ⟨fun x y => by
        induction x using QuotientGroup.induction_on with | H g₁ =>
        induction y using QuotientGroup.induction_on with | H g₂ =>
        exact ⟨g₂ * g₁⁻¹, by
          change QuotientGroup.mk (s := H) (g₂ * g₁⁻¹ * g₁) = QuotientGroup.mk g₂
          rw [mul_assoc, inv_mul_cancel, mul_one]⟩⟩
    exact ⟨H, hidx, htr, by rw [← Subgroup.index_eq_card]; exact hidx, hsp⟩
  · rintro ⟨H, hidx, _, _, hsp⟩
    have hst := (coverSplits_iff_stabilizers N _).mp hsp (QuotientGroup.mk 1)
    have hstab : MulAction.stabilizer (Multiplicative (ZMod N))
        (QuotientGroup.mk (s := H) 1) = H := by
      ext x
      rw [MulAction.mem_stabilizer_iff]
      change QuotientGroup.mk (s := H) (x * 1) = QuotientGroup.mk 1 ↔ x ∈ H
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact H.inv_mem_iff
    rw [hstab, bocksteinCocycle_splits_iff, ← Pege.winding_valid_iff N 2 H] at hst
    exact ⟨H, hidx, hst⟩

/-- **`C₃` control (`N = 3`)**: the marked winding-1 Pege class is nonzero, yet
`bocksteinCocycle 3 1` splits on the whole group `⊤` via `x ↦ x.val % 2`; both
parities split on `⊤`, while the period-1 representative cost returns `some 3`
(odd) vs `some 0` (even). -/
theorem c3_bockstein_control :
    (Pege.cycle 3).classOf 2 (unitWinding 3) ≠ (Pege.cycle 3).obs 2 0 ∧
    (∀ x y : (⊤ : Subgroup (Multiplicative (ZMod 3))),
      let φ : (⊤ : Subgroup (Multiplicative (ZMod 3))) → ZMod 2 :=
        fun z => (((Multiplicative.toAdd z.1).val % 2 : ℕ) : ZMod 2)
      bocksteinCocycle 3 1 (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) =
        φ (x * y) - φ x - φ y) ∧
    CocycleSplitsOn (bocksteinCocycle 3 1) (⊤ : Subgroup (Multiplicative (ZMod 3))) ∧
    bocksteinGerbeShadow 3 true 1 = some 3 ∧
    bocksteinGerbeShadow 3 false 1 = some 0 := by
  have hcb : ∀ x y : (⊤ : Subgroup (Multiplicative (ZMod 3))),
      let φ : (⊤ : Subgroup (Multiplicative (ZMod 3))) → ZMod 2 :=
        fun z => (((Multiplicative.toAdd z.1).val % 2 : ℕ) : ZMod 2)
      bocksteinCocycle 3 1 (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) =
        φ (x * y) - φ x - φ y := by
    rintro ⟨x, _⟩ ⟨y, _⟩
    change bocksteinCocycle 3 1 (Multiplicative.toAdd x) (Multiplicative.toAdd y) =
      (((Multiplicative.toAdd (x * y)).val % 2 : ℕ) : ZMod 2) -
        (((Multiplicative.toAdd x).val % 2 : ℕ) : ZMod 2) -
        (((Multiplicative.toAdd y).val % 2 : ℕ) : ZMod 2)
    have hmul : Multiplicative.toAdd (x * y) = Multiplicative.toAdd x + Multiplicative.toAdd y := rfl
    rw [hmul]
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    revert a b; decide
  have hs3 : bocksteinGerbeShadow 3 true 1 = some 3 := by
    classical
    have hodd : OddBlock 3 1 := (odd_block_iff one_pos).mpr ⟨3, by norm_num, rfl⟩
    rw [bocksteinGerbeShadow_true 3 1, ite_eq_left_iff.mpr (fun hc => absurd hodd hc)]
  have hs0 : bocksteinGerbeShadow 3 false 1 = some 0 := by
    rw [bocksteinGerbeShadow_false 3 1, ite_eq_left_iff.mpr (fun hc => absurd ⟨one_pos, one_dvd 3⟩ hc)]
  exact ⟨classOf_unitWinding_ne_zero 3, hcb,
    ⟨fun z => (((Multiplicative.toAdd z.1).val % 2 : ℕ) : ZMod 2), hcb⟩, hs3, hs0⟩

/-- **`C₄` control (`N = 4`)**: doubling annihilates `bocksteinCocycle 4 1`, yet
it fails to split on `rotSubgroup 4 2 = {0, 2}` (order 2, index 2), and every
nonempty finite splitting cover has cardinality at least `4`. -/
theorem c4_bockstein_control :
    (∀ a b : ZMod 4, bocksteinCocycle 4 1 a b + bocksteinCocycle 4 1 a b = 0) ∧
    ¬ CocycleSplitsOn (bocksteinCocycle 4 1) (rotSubgroup 4 2) ∧
    (∀ (E : Type) [Fintype E] [MulAction (Multiplicative (ZMod 4)) E],
      Nonempty E → CoverSplits (bocksteinCocycle 4 1) E → 4 ≤ Fintype.card E) := by
  refine ⟨bocksteinCocycle_two_smul 4 1, ?_, ?_⟩
  · rw [bocksteinCocycle_splits_iff 4 (rotSubgroup 4 2)]
    have ⟨_, hcard⟩ := rotSubgroup_index_card (N := 4) (k := 2) (by omega) (by decide)
    rw [hcard]
    decide
  · intro E _ _ hne hsp
    have h := coverSplits_card_ge 4 E hne hsp
    have h4 : 2 ^ (4 : ℕ).factorization 2 = 4 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rwa [h4] at h

/-! ### Section 4: Five-Way `2^{v_2(N)}` Floor Unification, 2-Clock Attainment, Covers, & Abelian Wall -/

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
    obtain ⟨x, _, hc⟩ := Meno.orbitFloor_spec
      (Γ := Multiplicative (ZMod 1)) (p := (Pege.cycle 1).obs q)
      (y := (Pege.cycle 1).classOf q (unitWinding 1)) ⟨Pege.FreeGraph.toStates q (unitWinding 1), rfl⟩
    rw [← hc]
    rw [Finset.card_eq_one]
    refine ⟨x, Finset.ext fun z => ?_⟩
    rw [Meno.mem_stabOrbit, Finset.mem_singleton]
    constructor
    · rintro ⟨g, _, rfl⟩
      have hg : g = 1 := Subsingleton.elim g 1
      rw [hg, one_smul]
    · rintro rfl
      exact ⟨1, Subgroup.one_mem _, one_smul _ z⟩
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
    rw [classOf_unitWinding_eq_winding hN2 q, Pege.cycle_orbitFloor N q, Pege.cycle_floor N q]

/-- **Five-Way `2^{v_2(N)}` Floor Unification**: unifies the variable-word odd
period floor (`Parallaxis.RepairPrice`), `2 ^ N.factorization 2`,
`N / Meno.coprimePart N 2`, `Pege.floor (windingObstruction N) 2`,
`Meno.orbitFloor`, and the minimum degree-2 `CoverSplits` cover degree. -/
theorem oddBlock_floor_eq_all_five (N : ℕ) [NeZero N] :
    sInf {k | 0 < k ∧ OddBlock N k} = 2 ^ N.factorization 2 ∧
    2 ^ N.factorization 2 = N / Meno.coprimePart N 2 ∧
    N / Meno.coprimePart N 2 = Pege.floor (Pege.windingObstruction N) 2 ∧
    Pege.floor (Pege.windingObstruction N) 2 =
      Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (Pege.winding N)) ∧
    Pege.floor (Pege.windingObstruction N) 2 =
      Meno.orbitFloor (Multiplicative (ZMod N))
        ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (unitWinding N)) ∧
    sInf {d | ∃ (E : Type) (_ : Fintype E) (_ : MulAction (Multiplicative (ZMod N)) E),
      Nonempty E ∧ CoverSplits (bocksteinCocycle N 1) E ∧ Fintype.card E = d} =
      2 ^ N.factorization 2 :=
  ⟨(Parallaxis.Repair.Cycle.period_floor (NeZero.pos N)).csInf_eq,
   two_pow_factorization_eq_div_coprimePart N,
   (Pege.cycle_floor N 2).symm,
   by rw [Pege.cycle_floor N 2, Pege.cycle_orbitFloor N 2],
   (unitWinding_orbitFloor_eq_cycle_floor N 2).symm,
   bockstein_min_cover_degree N⟩

theorem oddBlock_one_iff_odd (N : ℕ) [NeZero N] :
    OddBlock N 1 ↔ N % 2 = 1 := by
  rw [odd_block_iff one_pos]
  constructor
  · rintro ⟨m, hm, hodd⟩; rw [mul_one] at hm; rw [hm]; exact hodd
  · intro hodd; exact ⟨N, (mul_one N).symm, hodd⟩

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
  have ⟨hmul, _⟩ := card_of_index_eq hidx
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
    · exact hpos
  have hkdvd : k ∣ N := ⟨Nat.card H, by linarith⟩
  have htw_word : word (pulseCycleGraph N k).twist = pulse k := by
    funext i; unfold word Graph.twist Graph.initial pulseCycleGraph pulse
    apply propext; simp [Nat.mod_mod_of_dvd i hkdvd]
  have hht : Repeats (word (pulseCycleGraph N k).twist) k := by
    rw [htw_word]; intro i; simp [pulse]
  have hring : ∀ j : Fin N, (pulseCycleGraph N k).next j = j + 1 := fun _ => rfl
  obtain ⟨ch, hrep, hfair, hcap, hfail⟩ :=
    ring_optimum (pulseCycleGraph N k) hring hmul.symm hht
  rw [htw_word, pulse_count hkpos] at hfail
  simp only [Nat.one_mod, Nat.mul_one] at hfail
  exact ⟨H, ch, hidx, hval, hrep, hfair, hcap, hfail, by rw [hfail, hmul]⟩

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

theorem liftCycleGraph_fullFaceEquiv_folded {k r : ℕ} {C : Type} [NeZero k] [NeZero r]
    (G : Graph (Fin k)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin k → C) (W : C → Clock) :
    FullFaceEquiv
      (msysFaceSystem ((liftCycleGraph G r).system (liftChannel c)) W)
      (foldedCycleSystem G c W r) :=
  faceEquiv_of_bisim
    { rel := fun m n => m = n
      init_rel := rfl
      shadow_eq := fun h i => by subst h; exact liftCycleGraph_val_eq G ring c W _ i
      step_rel := fun h _ => congrArg (· + 1) h }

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

theorem bockstein_zero_catalysis (N : ℕ) [NeZero N] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) :
    Pege.floor (Pege.windingObstruction N) (a * b) =
      Pege.floor (Pege.windingObstruction N) a * Pege.floor (Pege.windingObstruction N) b :=
  Pege.floor_mul_of_coprime (Pege.complemented_of_comm (Multiplicative (ZMod N))) ha hb hab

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
