module

public import Synora.AbelianCompactionDefs
public import Synora.Face

/-!
# Fixed-Cycle Abelian Compaction, Marked Cyclic Extensions, & Synchronous Fiber Interior

Implements the single compaction functor `K` (`compactCycle`, `compactCoverHom`)
taking an arbitrary `N`-room causal-clock successor ring `G : Graph (Fin N)`
(`N > 0`, `∀ j, G.next j = j + 1`) to its 1-room synchronous interior
`CompactedCycle N`:

1. **Marked Cyclic Extension & Degree-2 Carry Cocycle:**
   - `signedShift_iterate_N`: the `N`-th power of `(i, u) ↦ (i + 1, u + t i)`
     adds `holonomy t = ∑ i, t i` on the fiber.
   - `signedShift_iterate_add`: lifted rotations `a ↦ (signedShift t)^[a.val]`
     compose up to `bocksteinCocycle N (holonomy t) a b = holonomy t * carry N a b`,
     which satisfies the normalized degree-2 group cocycle identities and defines
     the central extension group `MarkedExt N h`.
2. **Synchronous 1-Room Fiber Evolution & Tick-for-Tick Bisimulation:**
   - `syncInterior_fullFaceEquiv`: for *any* successor ring `G` and *any* schedule
     `(c, W)` (periodic or non-periodic, including shared-clock controls),
     `msysFaceSystem (G.system c) W` is bisimilar and `FullFaceEquiv` on
     `msysFace (Fin N)` to `syncInteriorSystem (compactCycle G) (tickMask c W)`.
3. **Functorial Action of `K` on Cyclic Covers:**
   - `compactCoverHom` maps `GraphCoverHom` to `CoverHom`, preserving `id` and
     `comp`, commuting with `signedShift`, `syncStep`, and `syncRead`, and
     satisfying `compactCycle (liftCycleGraph G r) = liftInterior (compactCycle G) r`
     with `holonomy_liftInterior : (liftInterior I r).holonomy = (r : ZMod 2) * I.holonomy`.
4. **Edge-by-Edge Residual Identity & Fixed-Cycle Compaction Equivalence:**
   - `erased_failure_iff_residual` and `failures_eq_supportCard_residual`:
     failed equations of `G` under any schedule `W` match the support of
     `cochainResidual (compactCycle G).twist (limitFlip G W)` edge by edge.
   - `fixedCycle_fullFaceEquiv_compactedInterior`: on `cycleCompactionFace`,
     `fixedCycleSystem G` (minimizing actual limit failures over fair `k`-periodic
     schedules on fixed `G`) is `FullFaceEquiv` to `compactedInteriorSystem (compactCycle G)`
     (minimizing `supportCard (t + δf)` over `rotSubgroup N k`-invariant section
     changes `f`), with closed value `(N / k) * (count (word G.twist) k % 2)` on
     admissible periods `k`.
   - `fixedCycle_passiveFaceEquiv_iff` / `fixedCycle_fullFaceEquiv_iff`: exact
     classification by `(N, leastTwistPeriod G, primitiveBlockParity G)`,
     verified on the `N = 2` (`00` vs `11`, including shared-clock traces and
     period-1 constrained-orbit obstruction) and `N = 6` (`100000` vs `101010`)
     separating controls.
-/

@[expose] public section

namespace Synora.AbelianCompaction

open Parallaxis Parallaxis.Repair Parallaxis.Repair.Cycle Parallaxis.Repair.Graph
open Pege Subgroup Synora.ClockCatalysis

/-! ### Section 1: `Fin N ↔ ZMod N` Coordinate Lemmas & `rotSubgroup` Structure -/

theorem finToZMod_zmodToFin (N : ℕ) [NeZero N] (x : ZMod N) :
    finToZMod N (zmodToFin N x) = x :=
  ZMod.natCast_zmod_val x

theorem zmodToFin_finToZMod (N : ℕ) [NeZero N] (i : Fin N) :
    zmodToFin N (finToZMod N i) = i := by
  apply Fin.ext
  exact ZMod.val_natCast_of_lt i.isLt

theorem finToZMod_add_one (N : ℕ) [NeZero N] (i : Fin N) :
    finToZMod N (i + 1) = finToZMod N i + 1 := by
  unfold finToZMod
  have hval : (i + 1 : Fin N).val = (i.val + 1) % N := by
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.add_mod]
  rw [hval, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

theorem zmodToFin_add_one (N : ℕ) [NeZero N] (x : ZMod N) :
    zmodToFin N (x + 1) = zmodToFin N x + 1 := by
  have h := finToZMod_add_one N (zmodToFin N x)
  rw [finToZMod_zmodToFin] at h
  rw [← h, zmodToFin_finToZMod]

theorem finToZMod_ofNat (N : ℕ) [NeZero N] (m : ℕ) :
    finToZMod N (Fin.ofNat N m) = (m : ZMod N) := by
  unfold finToZMod
  rw [Fin.val_ofNat, ZMod.natCast_mod]

theorem zmodToFin_natCast (N : ℕ) [NeZero N] (m : ℕ) :
    zmodToFin N (m : ZMod N) = Fin.ofNat N m := by
  apply Fin.ext
  simp [zmodToFin, ZMod.val_natCast]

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

theorem rotSubgroup_index_card {N k : ℕ} [NeZero N] (hk : 0 < k) (hdvd : k ∣ N) :
    (rotSubgroup N k).index = k ∧ Nat.card (rotSubgroup N k) = N / k := by
  rcases hdvd with ⟨r, hr⟩
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp [mul_zero] at hr; exact absurd hr (NeZero.ne N)
    · exact hpos
  have hord : orderOf (Multiplicative.ofAdd (k : ZMod N)) = r := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe k (NeZero.ne N)]
    have hgcd : N.gcd k = k := Nat.gcd_eq_right ⟨r, hr⟩
    rw [hgcd, hr, Nat.mul_div_cancel_left r hk]
  have hcard : Nat.card (rotSubgroup N k) = r := by
    unfold rotSubgroup
    rw [Nat.card_zpowers, hord]
  have hmul : Nat.card (rotSubgroup N k) * (rotSubgroup N k).index = N := by
    rw [Subgroup.card_mul_index, Pege.card_rotations]
  rw [hcard] at hmul
  have hmul' : r * (rotSubgroup N k).index = r * k := by linarith
  have hidx : (rotSubgroup N k).index = k := Nat.eq_of_mul_eq_mul_left hrpos hmul'
  have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hk]
  exact ⟨hidx, hcard.trans hdiv.symm⟩

theorem exists_subgroup_index_iff (N k : ℕ) [NeZero N] :
    (∃ H : Subgroup (Multiplicative (ZMod N)), H.index = k) ↔ 0 < k ∧ k ∣ N := by
  constructor
  · rintro ⟨H, hidx⟩
    have ⟨hmul, _⟩ := card_of_index_eq hidx
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
      · exact hpos
    exact ⟨hkpos, ⟨Nat.card H, by linarith⟩⟩
  · rintro ⟨hkpos, hdvd⟩
    exact ⟨rotSubgroup N k, (rotSubgroup_index_card hkpos hdvd).1⟩

/-- Every subgroup of `C_N = Multiplicative (ZMod N)` equals `rotSubgroup N H.index`. -/
theorem eq_rotSubgroup_of_index {N : ℕ} [NeZero N]
    (H : Subgroup (Multiplicative (ZMod N))) :
    H = rotSubgroup N H.index := by
  have ⟨hmul, _⟩ := card_of_index_eq (H := H) rfl
  have hidxpos : 0 < H.index := by
    rcases Nat.eq_zero_or_pos H.index with h0 | hpos
    · rw [h0, mul_zero] at hmul; exact absurd hmul.symm (NeZero.ne N)
    · exact hpos
  have hdvd : H.index ∣ N := ⟨Nat.card H, by linarith⟩
  have ⟨_, hcard_rot⟩ := rotSubgroup_index_card hidxpos hdvd
  have hle : H ≤ rotSubgroup N H.index := by
    classical
    let _ : Fintype H := Fintype.ofFinite H
    intro g hg
    have hpow : (⟨g, hg⟩ : H) ^ Nat.card H = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hgpow : g ^ Nat.card H = 1 := by
      have h1 := congrArg Subtype.val hpow
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using h1
    have hadd : Nat.card H • (Multiplicative.toAdd g) = 0 := by
      have := congrArg Multiplicative.toAdd hgpow
      simpa using this
    have hmul0 : ((Nat.card H * (Multiplicative.toAdd g).val : ℕ) : ZMod N) = 0 := by
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hadd
    have hNdvd : N ∣ Nat.card H * (Multiplicative.toAdd g).val :=
      (ZMod.natCast_eq_zero_iff _ N).mp hmul0
    have hcardpos : 0 < Nat.card H := Nat.card_pos
    have hkdvd : H.index ∣ (Multiplicative.toAdd g).val := by
      have hNdvd' : Nat.card H * H.index ∣ Nat.card H * (Multiplicative.toAdd g).val :=
        hmul.symm ▸ hNdvd
      exact (Nat.mul_dvd_mul_iff_left hcardpos).mp hNdvd'
    rcases hkdvd with ⟨q, hq⟩
    change g ∈ Subgroup.zpowers (Multiplicative.ofAdd (H.index : ZMod N))
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(q : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm q H.index,
      ← hq, ZMod.natCast_zmod_val]
  have hcard_eq : Nat.card (rotSubgroup N H.index) = Nat.card H := by
    rw [hcard_rot, (card_of_index_eq (H := H) rfl).2]
  exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq)

theorem rotSubgroup_le_iff {N k₁ k₂ : ℕ} [NeZero N]
    (_hk₁ : 0 < k₁) (_hd₁ : k₁ ∣ N) (_hk₂ : 0 < k₂) (hd₂ : k₂ ∣ N) :
    rotSubgroup N k₁ ≤ rotSubgroup N k₂ ↔ k₂ ∣ k₁ := by
  constructor
  · intro hle
    have hmem : Multiplicative.ofAdd (k₁ : ZMod N) ∈ rotSubgroup N k₂ :=
      hle (Subgroup.mem_zpowers _)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hadd : m • (k₂ : ZMod N) = (k₁ : ZMod N) := by
      have := congrArg Multiplicative.toAdd hm
      simpa using this
    have hsub : ((k₁ : ℤ) - m * (k₂ : ℤ) : ℤ) ≡ 0 [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [← zsmul_eq_mul, hadd, sub_self]
    obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hsub
    rcases hd₂ with ⟨r₂, hr₂⟩
    have hzdvd : (k₂ : ℤ) ∣ (k₁ : ℤ) := ⟨m + (r₂ : ℤ) * q, by
      have hr2z : (N : ℤ) = (k₂ : ℤ) * (r₂ : ℤ) := by exact_mod_cast hr₂
      rw [hr2z] at hq
      linarith⟩
    exact Int.natCast_dvd_natCast.mp hzdvd
  · rintro ⟨q, rfl⟩
    unfold rotSubgroup
    rw [Subgroup.zpowers_le]
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(q : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm]

theorem rotSubgroup_invariant_iff {N k : ℕ} [NeZero N] (f : ZMod N → ZMod 2) :
    (∀ h ∈ rotSubgroup N k, h • asStates f = asStates f) ↔
      ∀ x : ZMod N, f (x + (k : ZMod N)) = f x := by
  constructor
  · intro hinv x
    have hmem : (Multiplicative.ofAdd (k : ZMod N))⁻¹ ∈ rotSubgroup N k :=
      (rotSubgroup N k).inv_mem (Subgroup.mem_zpowers _)
    have heq := congrFun (hinv _ hmem) x
    change f (((Multiplicative.ofAdd (k : ZMod N))⁻¹)⁻¹ • x) = f x at heq
    rw [inv_inv] at heq
    change f ((k : ZMod N) + x) = f x at heq
    rwa [add_comm] at heq
  · intro hshift h hh
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have hstep : ∀ (a : ZMod N), (Multiplicative.ofAdd (k : ZMod N)) • asStates f = asStates f := by
      intro _
      funext x
      change f ((-(k : ZMod N)) + x) = f x
      have h1 := hshift (-(k : ZMod N) + x)
      rw [show (-(k : ZMod N) + x) + (k : ZMod N) = x by ring] at h1
      exact h1.symm
    have h1 : Multiplicative.ofAdd (k : ZMod N) ∈
        MulAction.stabilizer (Multiplicative (ZMod N)) (asStates f) := hstep 0
    exact (MulAction.stabilizer (Multiplicative (ZMod N)) (asStates f)).zpow_mem h1 m

theorem repeats_word_iff_rotSubgroup_invariant {N k : ℕ} [NeZero N]
    (P : Fin N → Prop) [DecidablePred P] :
    Repeats (word P) k ↔
      ∀ h ∈ rotSubgroup N k,
        h • asStates (fun x : ZMod N => if P (zmodToFin N x) then (1 : ZMod 2) else 0) =
          asStates (fun x : ZMod N => if P (zmodToFin N x) then (1 : ZMod 2) else 0) := by
  rw [rotSubgroup_invariant_iff]
  constructor
  · intro hrep x
    have h1 := hrep x.val
    unfold word at h1
    have hadd : zmodToFin N (x + (k : ZMod N)) = Fin.ofNat N (x.val + k) := by
      rw [← zmodToFin_natCast N (x.val + k), Nat.cast_add, ZMod.natCast_zmod_val]
    have hx : zmodToFin N x = Fin.ofNat N x.val := by
      rw [← zmodToFin_natCast N x.val, ZMod.natCast_zmod_val]
    rw [hadd, hx]
    by_cases hp : P (Fin.ofNat N x.val)
    · have hp' : P (Fin.ofNat N (x.val + k)) := h1.symm ▸ hp
      rw [ite_eq_left_iff.mpr (fun hc => absurd hp' hc),
        ite_eq_left_iff.mpr (fun hc => absurd hp hc)]
    · have hp' : ¬ P (Fin.ofNat N (x.val + k)) := fun h => hp (h1 ▸ h)
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hp'),
        ite_eq_right_iff.mpr (fun hc => absurd hc hp)]
  · intro hshift i
    have h1 := hshift (i : ZMod N)
    have hadd : zmodToFin N ((i : ZMod N) + (k : ZMod N)) = Fin.ofNat N (i + k) := by
      rw [← Nat.cast_add, zmodToFin_natCast]
    have hi : zmodToFin N (i : ZMod N) = Fin.ofNat N i := zmodToFin_natCast N i
    rw [hadd, hi] at h1
    unfold word
    apply propext
    by_cases hp1 : P (Fin.ofNat N (i + k)) <;> by_cases hp2 : P (Fin.ofNat N i)
    · exact iff_of_true hp1 hp2
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hp1 hc),
        ite_eq_right_iff.mpr (fun hc => absurd hc hp2)] at h1
      exact absurd h1 one_ne_zero
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hp1),
        ite_eq_left_iff.mpr (fun hc => absurd hp2 hc)] at h1
      exact absurd h1 zero_ne_one
    · exact iff_of_false hp1 hp2

/-! ### Section 2: Marked Cyclic Extension, Signed Shift, Holonomy, & Degree-2 Carry Cocycle -/

theorem signedShift_iterate {N : ℕ} [NeZero N] (t : ZMod N → ZMod 2) (m : ℕ)
    (i : ZMod N) (u : ZMod 2) :
    (signedShift t)^[m] (i, u) =
      (i + (m : ZMod N), u + ∑ j ∈ Finset.range m, t (i + (j : ZMod N))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, signedShift, Finset.sum_range_succ]
    refine Prod.ext ?_ ?_
    · push_cast; ring
    · ring

/-- **Holonomy Theorem**: the `N`-th power of `signedShift t` fixes the base
coordinate and adds `holonomy t = ∑ i, t i` on the `ZMod 2` fiber. -/
theorem signedShift_iterate_N {N : ℕ} [NeZero N] (t : ZMod N → ZMod 2)
    (i : ZMod N) (u : ZMod 2) :
    (signedShift t)^[N] (i, u) = (i, u + holonomy t) := by
  rw [signedShift_iterate]
  have h1 : i + (N : ZMod N) = i := by simp
  have h2 : ∑ j ∈ Finset.range N, t (i + (j : ZMod N)) = holonomy t := by
    unfold holonomy
    let e : Fin N ≃ ZMod N :=
      { toFun := fun j => i + finToZMod N j
        invFun := fun x => zmodToFin N (x - i)
        left_inv := fun j => by
          simp only [add_sub_cancel_left, zmodToFin_finToZMod]
        right_inv := fun x => by
          simp only [finToZMod_zmodToFin, add_sub_cancel] }
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => t (i + (j : ZMod N))) N]
    exact Fintype.sum_equiv e (fun j : Fin N => t (i + (j.val : ZMod N))) t (fun _ => rfl)
  rw [h1, h2]

theorem signedShift_iterate_mul_N {N : ℕ} [NeZero N] (t : ZMod N → ZMod 2) (q : ℕ)
    (i : ZMod N) (u : ZMod 2) :
    (signedShift t)^[q * N] (i, u) = (i, u + (q : ZMod 2) * holonomy t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, signedShift_iterate_N]
    refine Prod.ext rfl ?_
    push_cast; ring

/-- **Lifted-Rotation Composition Law**: lifted rotations `a ↦ (signedShift t)^[a.val]`
compose with exact fiber defect equal to `bocksteinCocycle N (holonomy t) a b`. -/
theorem signedShift_iterate_add {N : ℕ} [NeZero N] (t : ZMod N → ZMod 2)
    (a b i : ZMod N) (u : ZMod 2) :
    (signedShift t)^[a.val] ((signedShift t)^[b.val] (i, u)) =
      (((signedShift t)^[(a + b).val] (i, u)).1,
       ((signedShift t)^[(a + b).val] (i, u)).2 + bocksteinCocycle N (holonomy t) a b) := by
  rw [← Function.iterate_add_apply]
  have hval : a.val + b.val = (a + b).val + ((a.val + b.val) / N) * N := by
    have := Nat.mod_add_div (a.val + b.val) N
    rw [← ZMod.val_add, mul_comm] at this
    exact this.symm
  rw [hval, Nat.add_comm, Function.iterate_add_apply, signedShift_iterate_mul_N]
  refine Prod.ext rfl ?_
  unfold bocksteinCocycle Pege.carry
  rw [Int.cast_natCast, mul_comm]

/-- Normalized degree-2 cocycle identity for `Pege.carry N` on all triples `(a, b, c)`. -/
theorem carry_cocycle_general (N : ℕ) [NeZero N] (a b c : ZMod N) :
    Pege.carry N a b + Pege.carry N (a + b) c =
      Pege.carry N b c + Pege.carry N a (b + c) := by
  have h1 := Pege.val_add_carry N a b
  have h2 := Pege.val_add_carry N (a + b) c
  have h3 := Pege.val_add_carry N b c
  have h4 := Pege.val_add_carry N a (b + c)
  rw [add_assoc] at h2
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : (N : ℤ) * (Pege.carry N a b + Pege.carry N (a + b) c) =
      (N : ℤ) * (Pege.carry N b c + Pege.carry N a (b + c)) := by linarith
  exact mul_left_cancel₀ hN hmul

theorem bocksteinCocycle_zero_left (N : ℕ) [NeZero N] (h : ZMod 2) (b : ZMod N) :
    bocksteinCocycle N h 0 b = 0 := by
  unfold bocksteinCocycle Pege.carry
  simp [Nat.div_eq_of_lt (ZMod.val_lt b)]

theorem bocksteinCocycle_zero_right (N : ℕ) [NeZero N] (h : ZMod 2) (a : ZMod N) :
    bocksteinCocycle N h a 0 = 0 := by
  unfold bocksteinCocycle Pege.carry
  simp [Nat.div_eq_of_lt (ZMod.val_lt a)]

theorem bocksteinCocycle_cocycle (N : ℕ) [NeZero N] (h : ZMod 2) (a b c : ZMod N) :
    bocksteinCocycle N h a b + bocksteinCocycle N h (a + b) c =
      bocksteinCocycle N h b c + bocksteinCocycle N h a (b + c) := by
  unfold bocksteinCocycle
  rw [← mul_add, ← mul_add]
  congr 1
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) (carry_cocycle_general N a b c)
  simpa using hc

theorem bocksteinCocycle_two_smul (N : ℕ) [NeZero N] (h : ZMod 2) (a b : ZMod N) :
    bocksteinCocycle N h a b + bocksteinCocycle N h a b = 0 := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h2 _

/-- `MarkedExt N h` is a genuine central-extension group over `ZMod N` with
cocycle `bocksteinCocycle N h`. -/
instance markedExtGroup (N : ℕ) [NeZero N] (h : ZMod 2) : Group (MarkedExt N h) where
  mul := MarkedExt.mul
  one := MarkedExt.one N h
  inv := MarkedExt.inv
  mul_assoc x y z := by
    cases x with | mk xb xf =>
    cases y with | mk yb yf =>
    cases z with | mk zb zf =>
    change MarkedExt.mk (xb + yb + zb)
        (xf + yf + bocksteinCocycle N h xb yb + zf + bocksteinCocycle N h (xb + yb) zb) =
      MarkedExt.mk (xb + (yb + zb))
        (xf + (yf + zf + bocksteinCocycle N h yb zb) + bocksteinCocycle N h xb (yb + zb))
    congr 1
    · exact add_assoc xb yb zb
    · have hc := bocksteinCocycle_cocycle N h xb yb zb
      linear_combination hc
  one_mul x := by
    cases x with | mk xb xf =>
    change MarkedExt.mk (0 + xb) (0 + xf + bocksteinCocycle N h 0 xb) = MarkedExt.mk xb xf
    rw [zero_add, zero_add, bocksteinCocycle_zero_left, add_zero]
  mul_one x := by
    cases x with | mk xb xf =>
    change MarkedExt.mk (xb + 0) (xf + 0 + bocksteinCocycle N h xb 0) = MarkedExt.mk xb xf
    rw [add_zero, add_zero, bocksteinCocycle_zero_right, add_zero]
  inv_mul_cancel x := by
    cases x with | mk xb xf =>
    change MarkedExt.mk (-xb + xb)
        (-xf - bocksteinCocycle N h (-xb) xb + xf + bocksteinCocycle N h (-xb) xb) =
      MarkedExt.mk 0 0
    congr 1
    · exact neg_add_cancel xb
    · ring

/-! ### Section 3: Synchronous 1-Room Fiber Evolution & Tick-for-Tick Bisimulation -/

theorem compactCycle_twist_eq_one_iff {N : ℕ} [NeZero N] (G : Graph (Fin N)) (x : ZMod N) :
    (compactCycle G).twist x = 1 ↔ G.twist (zmodToFin N x) := by
  unfold compactCycle Graph.twist
  by_cases h : (G.initial (G.next (zmodToFin N x)) ^^ G.b (zmodToFin N x)) = false
  · simp [h]
  · simp [h]

/-- Exact step-by-step correspondence between `Parallaxis.Repair.flip` on `G`
and the 1-room synchronous fiber update `syncStep` on `compactCycle G`. -/
theorem syncStep_iterate_eq_flip {N : ℕ} {C : Type} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin N → C) (W : C → Clock) (n : ℕ) :
    let runState : ℕ → (ℕ × (ZMod N → ZMod 2)) :=
      Nat.rec (0, fun _ => 0) fun _ st =>
        (st.1 + 1, syncStep (compactCycle G) (tickMask c W st.1) st.2)
    (runState n).1 = n ∧
    ∀ x : ZMod N, (runState n).2 x = 1 ↔ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N x) := by
  intro runState
  induction n with
  | zero =>
    refine ⟨rfl, fun x => ?_⟩
    simp [runState, Repair.flip]
  | succ n ih =>
    rcases ih with ⟨hn, hflip⟩
    refine ⟨by simp [runState, hn], fun x => ?_⟩
    change syncStep (compactCycle G) (tickMask c W (runState n).1) (runState n).2 x = 1 ↔ _
    rw [hn]
    unfold syncStep signedShift tickMask
    rw [Repair.flip, ring, ← zmodToFin_add_one]
    have hfx := hflip x
    have hfx1 := hflip (x + 1)
    have htw := compactCycle_twist_eq_one_iff G x
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 ((runState n).2 x) with hx0 | hx1
    · have hnf : ¬ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N x) := by
        rw [← hfx, hx0]; decide
      rw [hx0]
      simp only [zero_ne_one, ite_false, zero_add]
      rcases h01 ((compactCycle G).twist x) with ht0 | ht1 <;>
        rcases h01 ((runState n).2 (x + 1)) with hy0 | hy1
      · have hnt : ¬ G.twist (zmodToFin N x) := by rw [← htw, ht0]; decide
        have hny : ¬ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := by
          rw [← hfx1, hy0]; decide
        simp [ht0, hy0, hnf, hnt, hny]
      · have hnt : ¬ G.twist (zmodToFin N x) := by rw [← htw, ht0]; decide
        have hpy : Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := hfx1.mp hy1
        simp only [ht0, hy1, hnf, hnt, hpy, ticks]
        cases W (c (zmodToFin N x)) n <;> simp
      · have hpt : G.twist (zmodToFin N x) := htw.mp ht1
        have hny : ¬ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := by
          rw [← hfx1, hy0]; decide
        simp only [ht1, hy0, hnf, hpt, hny, ticks]
        cases W (c (zmodToFin N x)) n <;> simp
      · have hpt : G.twist (zmodToFin N x) := htw.mp ht1
        have hpy : Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := hfx1.mp hy1
        simp [ht1, hy1, hnf, hpt, hpy]
    · have hpf : Repair.flip G.next G.twist (ticks c W) n (zmodToFin N x) := hfx.mp hx1
      simp [hx1, hpf]

/-- Explicit tick-for-tick bisimulation on `msysFace (Fin N)` between the
`N`-room `Parallaxis` system `G.system c` and its 1-room synchronous fiber
interior `syncInteriorSystem (compactCycle G) (tickMask c W)` for *any*
schedule `(c, W)`. -/
def syncInterior_bisim {N : ℕ} {C : Type} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin N → C) (W : C → Clock) :
    Bisim
      (msysFaceSystem (G.system c) W)
      (syncInteriorSystem (compactCycle G) (tickMask c W)) where
  rel n st :=
    st.1 = n ∧
    ∀ x : ZMod N, st.2 x = 1 ↔ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N x)
  init_rel := ⟨rfl, fun _ => by change (0 : ZMod 2) = 1 ↔ False; simp⟩
  shadow_eq := by
    intro n st ⟨_, hflip⟩ i
    change (G.system c).val W n i = syncRead (compactCycle G) st.2 (finToZMod N i)
    rw [G.value c W n i]
    unfold syncRead compactCycle
    simp only [zmodToFin_finToZMod]
    congr 1
    exact decide_eq_decide.mpr (by simpa [zmodToFin_finToZMod] using (hflip (finToZMod N i)).symm)
  step_rel := by
    intro (n : ℕ) (st : ℕ × (ZMod N → ZMod 2)) ⟨hn, hflip⟩ _
    refine ⟨by change st.1 + 1 = n + 1; rw [hn], fun x => ?_⟩
    change syncStep (compactCycle G) (tickMask c W st.1) st.2 x = 1 ↔
      Repair.flip G.next G.twist (ticks c W) (n + 1) (zmodToFin N x)
    rw [hn]
    unfold syncStep signedShift tickMask
    rw [Repair.flip, ring, ← zmodToFin_add_one]
    have hfx := hflip x
    have hfx1 := hflip (x + 1)
    have htw := compactCycle_twist_eq_one_iff G x
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (st.2 x) with hx0 | hx1
    · have hnf : ¬ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N x) := by
        rw [← hfx, hx0]; decide
      rw [hx0]
      simp only [zero_ne_one, ite_false, zero_add]
      rcases h01 ((compactCycle G).twist x) with ht0 | ht1 <;>
        rcases h01 (st.2 (x + 1)) with hy0 | hy1
      · have hnt : ¬ G.twist (zmodToFin N x) := by rw [← htw, ht0]; decide
        have hny : ¬ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := by
          rw [← hfx1, hy0]; decide
        simp [ht0, hy0, hnf, hnt, hny]
      · have hnt : ¬ G.twist (zmodToFin N x) := by rw [← htw, ht0]; decide
        have hpy : Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := hfx1.mp hy1
        simp only [ht0, hy1, hnf, hnt, hpy, ticks]
        cases W (c (zmodToFin N x)) n <;> simp
      · have hpt : G.twist (zmodToFin N x) := htw.mp ht1
        have hny : ¬ Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := by
          rw [← hfx1, hy0]; decide
        simp only [ht1, hy0, hnf, hpt, hny, ticks]
        cases W (c (zmodToFin N x)) n <;> simp
      · have hpt : G.twist (zmodToFin N x) := htw.mp ht1
        have hpy : Repair.flip G.next G.twist (ticks c W) n (zmodToFin N (x + 1)) := hfx1.mp hy1
        simp [ht1, hy1, hnf, hpt, hpy]
    · have hpf : Repair.flip G.next G.twist (ticks c W) n (zmodToFin N x) := hfx.mp hx1
      simp [hx1, hpf]

/-- **Tick-for-tick 1-room synchronous compaction (`U ≡_F K(U)` on `msysFace (Fin N)`):**
for every `N ≥ 1`, every successor ring `G : Graph (Fin N)`, and every schedule
`(c, W)` (periodic or non-periodic), `G` is `FullFaceEquiv` on `msysFace (Fin N)`
to its 1-room synchronous fiber interior `syncInteriorSystem (compactCycle G)`. -/
theorem syncInterior_fullFaceEquiv {N : ℕ} {C : Type} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1)
    (c : Fin N → C) (W : C → Clock) :
    FullFaceEquiv
      (msysFaceSystem (G.system c) W)
      (syncInteriorSystem (compactCycle G) (tickMask c W)) :=
  faceEquiv_of_bisim (syncInterior_bisim G ring c W)

/-! ### Section 4: Functorial Action of `K` on Cyclic Covers -/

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

/-- Action of compaction functor `K` on cyclic graph cover morphisms. -/
def compactCoverHom {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {G₁ : Graph (Fin N₁)} {G₂ : Graph (Fin N₂)}
    (ring₁ : ∀ j, G₁.next j = j + 1) (ring₂ : ∀ j, G₂.next j = j + 1)
    (φ : GraphCoverHom G₁ G₂) :
    CoverHom (compactCycle G₁) (compactCycle G₂) where
  toFun x := finToZMod N₂ (φ.toFun (zmodToFin N₁ x))
  map_add_one x := by
    rw [zmodToFin_add_one, φ.map_add_one, finToZMod_add_one]
  twist_eq x := by
    unfold compactCycle Graph.initial
    simp only [ring₁, ring₂, zmodToFin_finToZMod, ← φ.map_add_one, φ.ν_eq, φ.a_eq, φ.b_eq]
  initVal_eq x := by
    unfold compactCycle Graph.initial
    simp only [zmodToFin_finToZMod, φ.ν_eq, φ.a_eq]

theorem compactCoverHom_id {N : ℕ} [NeZero N] (G : Graph (Fin N))
    (ring : ∀ j, G.next j = j + 1) :
    compactCoverHom ring ring (GraphCoverHom.id G) = CoverHom.id (compactCycle G) := by
  cases h : compactCoverHom ring ring (GraphCoverHom.id G)
  cases h' : CoverHom.id (compactCycle G)
  have hf : ∀ x : ZMod N, finToZMod N (zmodToFin N x) = x := finToZMod_zmodToFin N
  have hfun : (compactCoverHom ring ring (GraphCoverHom.id G)).toFun =
      (CoverHom.id (compactCycle G)).toFun := funext hf
  rw [h, h'] at hfun
  simp only at hfun
  subst hfun
  rfl

theorem compactCoverHom_comp {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    {G₁ : Graph (Fin N₁)} {G₂ : Graph (Fin N₂)} {G₃ : Graph (Fin N₃)}
    (ring₁ : ∀ j, G₁.next j = j + 1) (ring₂ : ∀ j, G₂.next j = j + 1)
    (ring₃ : ∀ j, G₃.next j = j + 1)
    (g : GraphCoverHom G₂ G₃) (f : GraphCoverHom G₁ G₂) :
    compactCoverHom ring₁ ring₃ (g.comp f) =
      (compactCoverHom ring₂ ring₃ g).comp (compactCoverHom ring₁ ring₂ f) := by
  have hfun : (compactCoverHom ring₁ ring₃ (g.comp f)).toFun =
      ((compactCoverHom ring₂ ring₃ g).comp (compactCoverHom ring₁ ring₂ f)).toFun := by
    funext x
    change finToZMod N₃ (g.toFun (f.toFun (zmodToFin N₁ x))) =
      finToZMod N₃ (g.toFun (zmodToFin N₂ (finToZMod N₂ (f.toFun (zmodToFin N₁ x)))))
    rw [zmodToFin_finToZMod]
  cases hc1 : compactCoverHom ring₁ ring₃ (g.comp f)
  cases hc2 : (compactCoverHom ring₂ ring₃ g).comp (compactCoverHom ring₁ ring₂ f)
  rw [hc1, hc2] at hfun
  simp only at hfun
  subst hfun
  rfl

/-- Canonical `r`-fold cover morphism `liftCycleGraph G r → G`. -/
def liftCycleCoverHom {k : ℕ} [NeZero k] (G : Graph (Fin k)) (r : ℕ) [NeZero r] :
    GraphCoverHom (liftCycleGraph G r) G where
  toFun := foldIdx k r
  map_add_one := foldIdx_add_one k r
  ν_eq _ := rfl
  a_eq _ := rfl
  b_eq _ := rfl

theorem finToZMod_foldIdx {k r : ℕ} [NeZero k] [NeZero r] (x : ZMod (r * k)) :
    finToZMod k (foldIdx k r (zmodToFin (r * k) x)) =
      ZMod.castHom (dvd_mul_left k r) (ZMod k) x := by
  have h1 : (ZMod.castHom (dvd_mul_left k r) (ZMod k) x) = (x.val : ZMod k) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [h1]
  unfold finToZMod foldIdx zmodToFin
  rw [Fin.val_ofNat, ZMod.natCast_mod]

/-- `K` commutes with `r`-fold spatial lifts on the nose. -/
theorem compactCycle_liftCycleGraph {k : ℕ} [NeZero k] (G : Graph (Fin k))
    (ring : ∀ j, G.next j = j + 1) (r : ℕ) [NeZero r] :
    compactCycle (liftCycleGraph G r) = liftInterior (compactCycle G) r := by
  have h1 := (compactCoverHom (fun _ => rfl) ring (liftCycleCoverHom G r)).twist_eq
  have h2 := (compactCoverHom (fun _ => rfl) ring (liftCycleCoverHom G r)).initVal_eq
  cases hc : compactCycle (liftCycleGraph G r)
  cases hl : liftInterior (compactCycle G) r
  have ht : ∀ x, (compactCycle (liftCycleGraph G r)).twist x =
      (liftInterior (compactCycle G) r).twist x := fun x => by
    rw [h1 x]
    change (compactCycle G).twist (finToZMod k (foldIdx k r (zmodToFin (r * k) x))) = _
    rw [finToZMod_foldIdx]
    rfl
  have hi : ∀ x, (compactCycle (liftCycleGraph G r)).initVal x =
      (liftInterior (compactCycle G) r).initVal x := fun x => by
    rw [h2 x]
    change (compactCycle G).initVal (finToZMod k (foldIdx k r (zmodToFin (r * k) x))) = _
    rw [finToZMod_foldIdx]
    rfl
  rw [hc, hl] at ht hi
  simp only at ht hi
  congr 1
  · exact funext ht
  · exact funext hi

/-- **Transport compatibility under `CoverHom`**: `φ.onFiber` intertwines `signedShift`. -/
theorem CoverHom.signedShift_comm {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {I₁ : CompactedCycle N₁} {I₂ : CompactedCycle N₂}
    (φ : CoverHom I₁ I₂) (p : ZMod N₁ × ZMod 2) :
    φ.onFiber (signedShift I₁.twist p) = signedShift I₂.twist (φ.onFiber p) := by
  rcases p with ⟨i, u⟩
  unfold CoverHom.onFiber signedShift
  exact Prod.ext (φ.map_add_one i) (congrArg (u + ·) (φ.twist_eq i))

/-- **Synchronous update compatibility under `CoverHom`**. -/
theorem CoverHom.syncStep_comm {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {I₁ : CompactedCycle N₁} {I₂ : CompactedCycle N₂}
    (φ : CoverHom I₁ I₂) (mask₁ : ZMod N₁ → Bool) (mask₂ : ZMod N₂ → Bool)
    (hmask : ∀ i, mask₁ i = mask₂ (φ.toFun i))
    (f₁ : ZMod N₁ → ZMod 2) (f₂ : ZMod N₂ → ZMod 2)
    (hf : ∀ i, f₁ i = f₂ (φ.toFun i)) (i : ZMod N₁) :
    syncStep I₁ mask₁ f₁ i = syncStep I₂ mask₂ f₂ (φ.toFun i) := by
  unfold syncStep signedShift
  rw [hf i, hmask i, φ.twist_eq i, hf (i + 1), φ.map_add_one i]

/-- **Readout compatibility under `CoverHom`**. -/
theorem CoverHom.syncRead_comm {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {I₁ : CompactedCycle N₁} {I₂ : CompactedCycle N₂}
    (φ : CoverHom I₁ I₂) (f₁ : ZMod N₁ → ZMod 2) (f₂ : ZMod N₂ → ZMod 2)
    (hf : ∀ i, f₁ i = f₂ (φ.toFun i)) (i : ZMod N₁) :
    syncRead I₁ f₁ i = syncRead I₂ f₂ (φ.toFun i) := by
  unfold syncRead
  rw [φ.initVal_eq i, hf i]

/-- **Holonomy scaling under `r`-fold covers**: `(liftInterior I r).holonomy = r * I.holonomy`.
In particular, an even repetition (`r = 2`) kills total parity while the marked
base block keeps odd parity. -/
theorem holonomy_liftInterior {k : ℕ} [NeZero k] (I : CompactedCycle k) (r : ℕ) [NeZero r] :
    holonomy (liftInterior I r).twist = (r : ZMod 2) * holonomy I.twist := by
  unfold holonomy liftInterior
  let π : ZMod (r * k) → ZMod k := ZMod.castHom (dvd_mul_left k r) (ZMod k)
  let e : Fin r × Fin k ≃ ZMod (r * k) :=
    { toFun := fun p => ((p.1.val * k + p.2.val : ℕ) : ZMod (r * k))
      invFun := fun x =>
        (⟨x.val / k, Nat.div_lt_of_lt_mul (by linarith [ZMod.val_lt x])⟩,
         ⟨x.val % k, Nat.mod_lt _ (NeZero.pos k)⟩)
      left_inv := fun ⟨a, b⟩ => by
        have hlt : a.val * k + b.val < r * k := by
          have ha : a.val + 1 ≤ r := a.isLt
          have hb : b.val < k := b.isLt
          nlinarith
        have hv : ((a.val * k + b.val : ℕ) : ZMod (r * k)).val = a.val * k + b.val :=
          ZMod.val_natCast_of_lt hlt
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [hv, mul_comm a.val k, Nat.mul_add_div (NeZero.pos k), Nat.div_eq_of_lt b.isLt, add_zero]
        · dsimp only
          rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun x => by
        dsimp only
        rw [mul_comm (x.val / k) k, Nat.div_add_mod]
        exact ZMod.natCast_zmod_val x }
  have hsum : ∑ x : ZMod (r * k), I.twist (π x) =
      ∑ p : Fin r × Fin k, I.twist (π (e p)) :=
    (Fintype.sum_equiv e (fun p => I.twist (π (e p))) (fun x => I.twist (π x)) fun _ => rfl).symm
  rw [hsum, Fintype.sum_prod_type]
  have hπ : ∀ (a : Fin r) (b : Fin k), π (e (a, b)) = finToZMod k b := fun a b => by
    change (ZMod.castHom (dvd_mul_left k r) (ZMod k)) (((a.val * k + b.val : ℕ) : ZMod (r * k))) =
      finToZMod k b
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rfl
  simp_rw [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  let e2 : Fin k ≃ ZMod k :=
    { toFun := finToZMod k
      invFun := zmodToFin k
      left_inv := zmodToFin_finToZMod k
      right_inv := finToZMod_zmodToFin k }
  exact Fintype.sum_equiv e2 (fun b => I.twist (finToZMod k b)) I.twist fun _ => rfl

/-! ### Section 5: Edge-by-Edge Residual Identity & Fixed-Cycle Compaction Equivalence -/

/-- **Edge-by-edge residual identity**: under *any* schedule `W` on a successor
ring `G`, equation `i` fails at the limit iff `(t + δ limitFlip) i = 1`. -/
theorem erased_failure_iff_residual {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1) (W : Fin N → Clock) (x : ZMod N) :
    ¬ G.equation ((G.system id).limit W) (zmodToFin N x) ↔
      cochainResidual (compactCycle G).twist (limitFlip G W) x = 1 := by
  classical
  rw [G.erased_failure id W (zmodToFin N x)]
  unfold Broken cochainResidual limitFlip
  rw [ring, ← zmodToFin_add_one]
  have htw := compactCycle_twist_eq_one_iff G x
  by_cases ht : G.twist (zmodToFin N x) <;>
    by_cases d1 : dies G.next G.twist (ticks id W) (zmodToFin N x) <;>
    by_cases d2 : dies G.next G.twist (ticks id W) (zmodToFin N (x + 1))
  · have ht1 : (compactCycle G).twist x = 1 := htw.mpr ht
    simp [ht, ht1, d1, d2]
  · have ht1 : (compactCycle G).twist x = 1 := htw.mpr ht
    simp [ht, ht1, d1, d2]
  · have ht1 : (compactCycle G).twist x = 1 := htw.mpr ht
    simp [ht, ht1, d1, d2]
  · have ht1 : (compactCycle G).twist x = 1 := htw.mpr ht
    simp [ht, ht1, d1, d2]
  · have ht0 : (compactCycle G).twist x = 0 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 ((compactCycle G).twist x) with h0 | h1
      · exact h0
      · exact absurd (htw.mp h1) ht
    simp [ht, ht0, d1, d2]
  · have ht0 : (compactCycle G).twist x = 0 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 ((compactCycle G).twist x) with h0 | h1
      · exact h0
      · exact absurd (htw.mp h1) ht
    simp [ht, ht0, d1, d2]
  · have ht0 : (compactCycle G).twist x = 0 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 ((compactCycle G).twist x) with h0 | h1
      · exact h0
      · exact absurd (htw.mp h1) ht
    simp [ht, ht0, d1, d2]
  · have ht0 : (compactCycle G).twist x = 0 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 ((compactCycle G).twist x) with h0 | h1
      · exact h0
      · exact absurd (htw.mp h1) ht
    simp [ht, ht0, d1, d2]

theorem count_eq_supportCard {N : ℕ} [NeZero N] (P : Fin N → Prop) [DecidablePred P] :
    count (word P) N =
      supportCard (fun x : ZMod N => if P (zmodToFin N x) then (1 : ZMod 2) else 0) := by
  unfold count supportCard
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => bit (word P i)) N]
  let e : Fin N ≃ ZMod N :=
    { toFun := finToZMod N
      invFun := zmodToFin N
      left_inv := zmodToFin_finToZMod N
      right_inv := finToZMod_zmodToFin N }
  rw [Finset.card_filter]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  unfold word
  have hof : Fin.ofNat N i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change bit (P (Fin.ofNat N i.val)) =
    if (if P (zmodToFin N (finToZMod N i)) then (1 : ZMod 2) else 0) = 1 then 1 else 0
  rw [hof, zmodToFin_finToZMod]
  by_cases h : P i <;> simp [h]

/-- Exact equality between `Parallaxis` limit failures and cochain residual support. -/
theorem failures_eq_supportCard_residual {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1) (W : Fin N → Clock) :
    failures G ((G.system id).limit W) =
      supportCard (cochainResidual (compactCycle G).twist (limitFlip G W)) := by
  classical
  unfold failures
  rw [count_eq_supportCard (fun j => ¬ G.equation ((G.system id).limit W) j)]
  unfold supportCard
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he := erased_failure_iff_residual G ring W x
  by_cases h : ¬ G.equation ((G.system id).limit W) (zmodToFin N x)
  · simp [h, he.mp h]
  · have hne : cochainResidual (compactCycle G).twist (limitFlip G W) x ≠ 1 := fun h1 => h (he.mpr h1)
    simp [h, hne]

theorem count_word_twist_mod_two_eq_holonomy {N : ℕ} [NeZero N] (G : Graph (Fin N)) :
    ((count (word G.twist) N : ℕ) : ZMod 2) = holonomy (compactCycle G).twist := by
  classical
  rw [count_eq_supportCard G.twist]
  unfold supportCard holonomy
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have htw := compactCycle_twist_eq_one_iff G x
  by_cases h : G.twist (zmodToFin N x)
  · simp [h, htw.mpr h]
  · have h0 : (compactCycle G).twist x = 0 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 ((compactCycle G).twist x) with hz | ho
      · exact hz
      · exact absurd (htw.mp ho) h
    simp [h, h0]

theorem fixedCycleAdmissible_iff_interiorAdmissible {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (k : ℕ) :
    FixedCycleAdmissible G k ↔ InteriorAdmissible (compactCycle G) k := by
  classical
  unfold FixedCycleAdmissible InteriorAdmissible
  refine and_congr_right fun _ => and_congr_right fun hdvd => ?_
  have hfun : (fun x : ZMod N => if G.twist (zmodToFin N x) then (1 : ZMod 2) else 0) =
      (compactCycle G).twist := funext fun x => by
    have htw := compactCycle_twist_eq_one_iff G x
    by_cases h : G.twist (zmodToFin N x)
    · simp [h, htw.mpr h]
    · have h0 : (compactCycle G).twist x = 0 := by
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 ((compactCycle G).twist x) with hz | ho
        · exact hz
        · exact absurd (htw.mp ho) h
      simp [h, h0]
  rw [repeats_word_iff_rotSubgroup_invariant G.twist, hfun]

/-- **Constrained-orbit lower bound**: for any `rotSubgroup N k`-invariant twist
cochain `t` and section change `f` (`0 < k`, `k ∣ N`), `supportCard (t + δf)` is
at least `(N / k) * (blockParity t k)`. -/
theorem supportCard_cochainResidual_ge {N k : ℕ} [NeZero N]
    (t f : ZMod N → ZMod 2) (hk : 0 < k) (hdvd : k ∣ N)
    (ht : ∀ h ∈ rotSubgroup N k, h • asStates t = asStates t)
    (hf : ∀ h ∈ rotSubgroup N k, h • asStates f = asStates f) :
    (N / k) * (if (∑ j ∈ Finset.range k, t (j : ZMod N)) = 1 then 1 else 0) ≤
      supportCard (cochainResidual t f) := by
  rcases hdvd with ⟨r, hr⟩
  have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hk]
  rw [hdiv]
  have hts := (rotSubgroup_invariant_iff t).mp ht
  have hfs := (rotSubgroup_invariant_iff f).mp hf
  have hres_shift : ∀ x : ZMod N,
      cochainResidual t f (x + (k : ZMod N)) = cochainResidual t f x := fun x => by
    unfold cochainResidual
    rw [hts x, show x + (k : ZMod N) + 1 = (x + 1) + (k : ZMod N) by ring, hfs (x + 1), hfs x]
  have hres_laps : ∀ (m : ℕ) (x : ZMod N),
      cochainResidual t f (x + ((m * k : ℕ) : ZMod N)) = cochainResidual t f x := fun m x => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hres_shift, ih]
  -- Partition `ZMod N` into `r` blocks of length `k`
  let e : Fin r × Fin k ≃ ZMod N :=
    { toFun := fun p => ((p.1.val * k + p.2.val : ℕ) : ZMod N)
      invFun := fun x =>
        (⟨x.val / k, Nat.div_lt_of_lt_mul (by linarith [ZMod.val_lt x])⟩,
         ⟨x.val % k, Nat.mod_lt _ hk⟩)
      left_inv := fun ⟨a, b⟩ => by
        have hlt : a.val * k + b.val < N := by
          have ha : a.val + 1 ≤ r := a.isLt
          have hb : b.val < k := b.isLt
          nlinarith
        have hv : ((a.val * k + b.val : ℕ) : ZMod N).val = a.val * k + b.val :=
          ZMod.val_natCast_of_lt hlt
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [hv, mul_comm a.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt b.isLt, add_zero]
        · dsimp only
          rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun x => by
        dsimp only
        rw [mul_comm (x.val / k) k, Nat.div_add_mod]
        exact ZMod.natCast_zmod_val x }
  have hcard_eq : supportCard (cochainResidual t f) =
      r * (Finset.univ.filter fun b : Fin k => cochainResidual t f (b.val : ZMod N) = 1).card := by
    unfold supportCard
    rw [Finset.card_filter, Finset.card_filter]
    have hsum := (Fintype.sum_equiv e
      (fun p => if cochainResidual t f (e p) = 1 then 1 else 0)
      (fun x => if cochainResidual t f x = 1 then 1 else 0) fun _ => rfl).symm
    rw [hsum, Fintype.sum_prod_type]
    have hblock : ∀ (a : Fin r) (b : Fin k),
        cochainResidual t f (e (a, b)) = cochainResidual t f (b.val : ZMod N) := fun a b => by
      change cochainResidual t f (((a.val * k + b.val : ℕ) : ZMod N)) = _
      rw [Nat.cast_add, add_comm]
      exact hres_laps a.val (b.val : ZMod N)
    simp_rw [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hcard_eq]
  apply Nat.mul_le_mul_left
  by_cases hpar : (∑ j ∈ Finset.range k, t (j : ZMod N)) = 1
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hpar hc)]
    -- Block sum of `t + δf` equals block sum of `t` = 1, so at least one entry is 1!
    have htel : ∑ j ∈ Finset.range k, (f ((j : ZMod N) + 1) - f (j : ZMod N)) = 0 := by
      have h1 := Finset.sum_range_sub (fun j : ℕ => f (j : ZMod N)) k
      have h2 : ∑ j ∈ Finset.range k, (f ((j : ZMod N) + 1) - f (j : ZMod N)) =
          ∑ j ∈ Finset.range k, (f (((j + 1 : ℕ) : ZMod N)) - f (j : ZMod N)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; rfl
      rw [h2, h1, Nat.cast_zero]
      have hfk := hfs 0
      rw [zero_add] at hfk
      rw [hfk, sub_self]
    have hsum1 : ∑ j ∈ Finset.range k, cochainResidual t f (j : ZMod N) = 1 := by
      unfold cochainResidual
      rw [Finset.sum_add_distrib, htel, add_zero, hpar]
    have hex : ∃ b : Fin k, cochainResidual t f (b.val : ZMod N) = 1 := by
      by_contra hno
      push Not at hno
      have hz : ∑ j ∈ Finset.range k, cochainResidual t f (j : ZMod N) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne := hno ⟨j, Finset.mem_range.mp hj⟩
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 (cochainResidual t f (j : ZMod N)) with h0 | h1
        · exact h0
        · exact absurd h1 hne
      rw [hz] at hsum1
      exact zero_ne_one hsum1
    obtain ⟨b, hb⟩ := hex
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hpar)]
    exact Nat.zero_le _

theorem blockSum_eq_count_mod_two {N k : ℕ} [NeZero N] (G : Graph (Fin N)) (hk : k ≤ N) :
    (∑ j ∈ Finset.range k, (compactCycle G).twist (j : ZMod N)) =
      ((count (word G.twist) k : ℕ) : ZMod 2) := by
  classical
  unfold count
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  have htw := compactCycle_twist_eq_one_iff G (j : ZMod N)
  have hfin : zmodToFin N (j : ZMod N) = Fin.ofNat N j := zmodToFin_natCast N j
  rw [hfin] at htw
  unfold word
  by_cases h : G.twist (Fin.ofNat N j)
  · rw [htw.mpr h, bit_yes h, Nat.cast_one]
  · have h0 : (compactCycle G).twist (j : ZMod N) = 0 := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 ((compactCycle G).twist (j : ZMod N)) with hz | ho
      · exact hz
      · exact absurd (htw.mp ho) h
    rw [h0, bit_no h, Nat.cast_zero]

/-- Exact formula for `fixedCycleShadow G k` via `ring_lower` and `ring_optimum`. -/
theorem fixedCycleShadow_eq {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1) (k : ℕ) :
    fixedCycleShadow G k =
      by classical exact
        (if FixedCycleAdmissible G k then some ((N / k) * (count (word G.twist) k % 2)) else none) := by
  classical
  unfold fixedCycleShadow
  by_cases hadm : FixedCycleAdmissible G k
  · simp only [hadm, ite_true]
    apply congrArg some
    rcases hadm with ⟨hkpos, hdvd, hrep⟩
    rcases hdvd with ⟨r, hr⟩
    have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hkpos]
    rw [hdiv]
    have hmul : N = r * k := by linarith
    obtain ⟨ch, hch_rep, hch_fair, _, hch_fail⟩ := ring_optimum G ring hmul hrep
    let Wopt : Fin N → Clock := fun i => Parallaxis.Repair.Cycle.clocks k (ch i)
    have hW_ticks : ticks id Wopt = ticks ch (Parallaxis.Repair.Cycle.clocks k) := rfl
    have hW_limit : (G.system id).limit Wopt = (G.system ch).limit (Parallaxis.Repair.Cycle.clocks k) := by
      funext i
      rw [G.final_value id Wopt i, G.final_value ch (Parallaxis.Repair.Cycle.clocks k) i, hW_ticks]
    have hmem : r * (count (word G.twist) k % 2) ∈
        {d | ∃ W : Fin N → Clock,
          Repeats (word (ticks id W)) k ∧ Fair (ticks id W) ∧
          failures G ((G.system id).limit W) = d} :=
      ⟨Wopt, hW_ticks ▸ hch_rep, hW_ticks ▸ hch_fair, hW_limit ▸ hch_fail⟩
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨_, hmem⟩ ?_
      rintro d ⟨W, hWrep, hWfair, rfl⟩
      exact ring_lower G ring id W hmul hrep hWrep hWfair
  · simp only [hadm, ite_false]

/-- Exact formula for `compactedInteriorShadow (compactCycle G) k`, showing
the constrained-orbit minimum support equals `(N / k) * (count t k % 2)` and
is attained by a fair 2-clock schedule on `G`. -/
theorem compactedInteriorShadow_eq {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1) (k : ℕ) :
    compactedInteriorShadow (compactCycle G) k =
      by classical exact
        (if FixedCycleAdmissible G k then some ((N / k) * (count (word G.twist) k % 2)) else none) := by
  classical
  unfold compactedInteriorShadow
  rw [← fixedCycleAdmissible_iff_interiorAdmissible G k]
  by_cases hadm : FixedCycleAdmissible G k
  · simp only [hadm, ite_true]
    apply congrArg some
    have hadmI := (fixedCycleAdmissible_iff_interiorAdmissible G k).mp hadm
    rcases hadm with ⟨hkpos, hdvd, hrep⟩
    rcases hdvd with ⟨r, hr⟩
    have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hkpos]
    have hmul : N = r * k := by linarith
    -- Upper bound: attained by the actual limit flip field of `ring_optimum`'s 2-clock schedule
    obtain ⟨ch, hch_rep, hch_fair, _, hch_fail⟩ := ring_optimum G ring hmul hrep
    let Wopt : Fin N → Clock := fun i => Parallaxis.Repair.Cycle.clocks k (ch i)
    have hW_ticks : ticks id Wopt = ticks ch (Parallaxis.Repair.Cycle.clocks k) := rfl
    have hW_limit : (G.system id).limit Wopt = (G.system ch).limit (Parallaxis.Repair.Cycle.clocks k) := by
      funext i
      rw [G.final_value id Wopt i, G.final_value ch (Parallaxis.Repair.Cycle.clocks k) i, hW_ticks]
    have hf_inv : ∀ h ∈ rotSubgroup N k,
        h • asStates (limitFlip G Wopt) = asStates (limitFlip G Wopt) := by
      have hsurv := survives_repeats hrep (hW_ticks ▸ hch_rep)
      have hdies : Repeats (word (fun j => dies G.next G.twist (ticks id Wopt) j)) k := by
        intro i
        have h1 := hsurv i
        have hlift : ∀ m, dies Nat.succ (word G.twist) (word (ticks id Wopt)) m ↔
            dies G.next G.twist (ticks id Wopt) (Fin.ofNat N m) := fun m =>
          exists_congr fun n => lift_flip G ring id Wopt n m
        unfold word
        dsimp only
        apply propext
        rw [← hlift (i + k), ← hlift i]
        exact not_iff_not.mp (Iff.of_eq h1)
      have heq : (fun x : ZMod N =>
          if dies G.next G.twist (ticks id Wopt) (zmodToFin N x) then (1 : ZMod 2) else 0) =
          limitFlip G Wopt := funext fun x => rfl
      rw [← heq]
      exact (repeats_word_iff_rotSubgroup_invariant _).mp hdies
    have hmem : (N / k) * (count (word G.twist) k % 2) ∈
        {d | ∃ f : ZMod N → ZMod 2,
          (∀ h ∈ rotSubgroup N k, h • asStates f = asStates f) ∧
          supportCard (cochainResidual (compactCycle G).twist f) = d} :=
      ⟨limitFlip G Wopt, hf_inv, by
        rw [← failures_eq_supportCard_residual G ring Wopt, hW_limit, hch_fail, hdiv]⟩
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨_, hmem⟩ ?_
      rintro d ⟨f, hfinv, rfl⟩
      have hkle : k ≤ N := Nat.le_of_dvd (NeZero.pos N) ⟨r, hr⟩
      have hge := supportCard_cochainResidual_ge (compactCycle G).twist f hkpos ⟨r, hr⟩
        hadmI.2.2 hfinv
      have hpar : (if (∑ j ∈ Finset.range k, (compactCycle G).twist (j : ZMod N)) = 1 then 1 else 0) =
          count (word G.twist) k % 2 := by
        rw [blockSum_eq_count_mod_two G hkle]
        have hmod : count (word G.twist) k % 2 = 0 ∨ count (word G.twist) k % 2 = 1 := by omega
        rcases hmod with hm0 | hm1
        · have hz : ((count (word G.twist) k : ℕ) : ZMod 2) = 0 :=
            (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hm0)
          simp [hz, hm0]
        · have ho : ((count (word G.twist) k : ℕ) : ZMod 2) = 1 := by
            have := Nat.div_add_mod (count (word G.twist) k) 2
            rw [← this, hm1]; push_cast
            have : (2 : ZMod 2) = 0 := rfl
            simp [this]
          simp [ho, hm1]
      rwa [hpar] at hge
  · simp only [hadm, ite_false]

/-- **Fixed-Cycle Compaction Equivalence (`U(G) ≡_F K(G)` on `cycleCompactionFace`)**:
holding `G : Graph (Fin N)` fixed, minimizing its actual limit failures over fair
`k`-periodic schedules is bisimilar and `FullFaceEquiv` to minimizing the cochain
residual support `supportCard (t + δf)` over `rotSubgroup N k`-invariant section
changes `f` on `compactCycle G`. -/
theorem fixedCycle_fullFaceEquiv_compactedInterior {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1) :
    FullFaceEquiv (fixedCycleSystem G) (compactedInteriorSystem (compactCycle G)) := by
  refine faceEquiv_of_bisim
    { rel := fun _ _ => True
      init_rel := trivial
      shadow_eq := fun _ k => by
        change fixedCycleShadow G k = compactedInteriorShadow (compactCycle G) k
        rw [fixedCycleShadow_eq G ring k, compactedInteriorShadow_eq G ring k]
      step_rel := fun _ _ => trivial }

/-- **Fair 2-clock attainment of the constrained-orbit minimum**: for any
successor ring `G` and admissible period `k`, a fair `k`-periodic 2-clock
schedule on `G` attains `compactedInteriorShadow (compactCycle G) k` and
produces a `rotSubgroup N k`-invariant flip field `limitFlip G Wopt` realizing
the minimum cochain residual support. -/
theorem fixedCycle_attains_interior {N k : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1)
    (hadm : FixedCycleAdmissible G k) :
    ∃ ch : Fin N → Bool,
      let Wopt : Fin N → Clock := fun i => Parallaxis.Repair.Cycle.clocks k (ch i)
      Repeats (word (ticks id Wopt)) k ∧
      Fair (ticks id Wopt) ∧
      Cap (ticks id Wopt) k ∧
      (∀ h ∈ rotSubgroup N k, h • asStates (limitFlip G Wopt) = asStates (limitFlip G Wopt)) ∧
      compactedInteriorShadow (compactCycle G) k =
        some (failures G ((G.system id).limit Wopt)) ∧
      supportCard (cochainResidual (compactCycle G).twist (limitFlip G Wopt)) =
        failures G ((G.system id).limit Wopt) := by
  classical
  rcases hadm with ⟨hkpos, ⟨r, hr⟩, hrep⟩
  have hdiv : N / k = r := by rw [hr, Nat.mul_div_cancel_left r hkpos]
  have hmul : N = r * k := by linarith
  obtain ⟨ch, hch_rep, hch_fair, hch_cap, hch_fail⟩ := ring_optimum G ring hmul hrep
  refine ⟨ch, ?_⟩
  let Wopt : Fin N → Clock := fun i => Parallaxis.Repair.Cycle.clocks k (ch i)
  have hW_ticks : ticks id Wopt = ticks ch (Parallaxis.Repair.Cycle.clocks k) := rfl
  have hW_limit : (G.system id).limit Wopt = (G.system ch).limit (Parallaxis.Repair.Cycle.clocks k) := by
    funext i
    rw [G.final_value id Wopt i, G.final_value ch (Parallaxis.Repair.Cycle.clocks k) i, hW_ticks]
  have hf_inv : ∀ h ∈ rotSubgroup N k,
      h • asStates (limitFlip G Wopt) = asStates (limitFlip G Wopt) := by
    have hsurv := survives_repeats hrep (hW_ticks ▸ hch_rep)
    have hdies : Repeats (word (fun j => dies G.next G.twist (ticks id Wopt) j)) k := by
      intro i
      have h1 := hsurv i
      have hlift : ∀ m, dies Nat.succ (word G.twist) (word (ticks id Wopt)) m ↔
          dies G.next G.twist (ticks id Wopt) (Fin.ofNat N m) := fun m =>
        exists_congr fun n => lift_flip G ring id Wopt n m
      unfold word; dsimp only; apply propext
      rw [← hlift (i + k), ← hlift i]
      exact not_iff_not.mp (Iff.of_eq h1)
    exact (repeats_word_iff_rotSubgroup_invariant _).mp hdies
  have hsh : compactedInteriorShadow (compactCycle G) k =
      some (failures G ((G.system id).limit Wopt)) := by
    rw [compactedInteriorShadow_eq G ring k,
      ite_eq_left_iff.mpr (fun hc => absurd ⟨hkpos, ⟨r, hr⟩, hrep⟩ hc),
      hW_limit, hch_fail, hdiv]
  exact ⟨hW_ticks ▸ hch_rep, hW_ticks ▸ hch_fair, hW_ticks ▸ hch_cap, hf_inv, hsh,
    (failures_eq_supportCard_residual G ring Wopt).symm⟩

/-! ### Section 6: Exact Equivalence Classification & Separating Controls -/

theorem leastTwistPeriod_pos_dvd {N : ℕ} [NeZero N] (G : Graph (Fin N)) :
    0 < leastTwistPeriod G ∧ leastTwistPeriod G ∣ N := by
  have ⟨hmul, _⟩ := card_of_index_eq (H := MulAction.stabilizer (Multiplicative (ZMod N))
    (asStates (compactCycle G).twist)) rfl
  have hpos : 0 < leastTwistPeriod G := by
    rcases Nat.eq_zero_or_pos (leastTwistPeriod G) with h0 | hp
    · unfold leastTwistPeriod at h0
      rw [h0, mul_zero] at hmul
      exact absurd hmul.symm (NeZero.ne N)
    · exact hp
  exact ⟨hpos, ⟨Nat.card (MulAction.stabilizer (Multiplicative (ZMod N))
    (asStates (compactCycle G).twist)), by
    unfold leastTwistPeriod
    linarith⟩⟩

theorem fixedCycleAdmissible_iff_leastTwistPeriod {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (k : ℕ) :
    FixedCycleAdmissible G k ↔ leastTwistPeriod G ∣ k ∧ k ∣ N := by
  rw [fixedCycleAdmissible_iff_interiorAdmissible]
  unfold InteriorAdmissible
  have ⟨hp0_pos, hp0_dvd⟩ := leastTwistPeriod_pos_dvd G
  have hstab : MulAction.stabilizer (Multiplicative (ZMod N)) (asStates (compactCycle G).twist) =
      rotSubgroup N (leastTwistPeriod G) :=
    eq_rotSubgroup_of_index _
  constructor
  · rintro ⟨hkpos, hkdvd, hinv⟩
    have hle : rotSubgroup N k ≤ rotSubgroup N (leastTwistPeriod G) := by
      rw [← hstab]
      exact fun h hh => hinv h hh
    exact ⟨(rotSubgroup_le_iff hkpos hkdvd hp0_pos hp0_dvd).mp hle, hkdvd⟩
  · rintro ⟨hp0k, hkdvd⟩
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · exact absurd (zero_dvd_iff.mp hkdvd) (NeZero.ne N)
      · exact hp
    have hle : rotSubgroup N k ≤ rotSubgroup N (leastTwistPeriod G) :=
      (rotSubgroup_le_iff hkpos hkdvd hp0_pos hp0_dvd).mpr hp0k
    rw [← hstab] at hle
    exact ⟨hkpos, hkdvd, fun h hh => hle hh⟩

theorem fixedCycleShadow_of_admissible {N : ℕ} [NeZero N]
    (G : Graph (Fin N)) (ring : ∀ j, G.next j = j + 1)
    {k : ℕ} (hadm : FixedCycleAdmissible G k) :
    fixedCycleShadow G k =
      some ((N / k) * (((k / leastTwistPeriod G) % 2) * (primitiveBlockParity G).toNat)) := by
  classical
  rw [fixedCycleShadow_eq G ring k, ite_eq_left_iff.mpr (fun hc => absurd hadm hc)]
  congr 2
  have ⟨hp0k, hkdvd⟩ := (fixedCycleAdmissible_iff_leastTwistPeriod G k).mp hadm
  have ⟨hp0_pos, hp0_dvd⟩ := leastTwistPeriod_pos_dvd G
  have hrep0 : Repeats (word G.twist) (leastTwistPeriod G) :=
    ((fixedCycleAdmissible_iff_leastTwistPeriod G (leastTwistPeriod G)).mpr
      ⟨dvd_refl _, hp0_dvd⟩).2.2
  rcases hp0k with ⟨m, hm⟩
  have hdiv : k / leastTwistPeriod G = m := by rw [hm, Nat.mul_div_cancel_left m hp0_pos]
  rw [hdiv, show k = m * leastTwistPeriod G by linarith, count_laps hrep0 m, Nat.mul_mod]
  unfold primitiveBlockParity
  by_cases hodd : count (word G.twist) (leastTwistPeriod G) % 2 = 1
  · simp [hodd]
  · have hev : count (word G.twist) (leastTwistPeriod G) % 2 = 0 := by omega
    simp [hev]

/-- **Exact Fixed-Cycle Equivalence Classification**: two successor rings `G₁` and
`G₂` are passively (equivalently, fully) `FaceEquiv` on `cycleCompactionFace` iff
they share the same size `N`, least spatial twist period `leastTwistPeriod`, and
primitive-block parity `primitiveBlockParity`. -/
theorem fixedCycle_passiveFaceEquiv_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (G₁ : Graph (Fin N₁)) (ring₁ : ∀ j, G₁.next j = j + 1)
    (G₂ : Graph (Fin N₂)) (ring₂ : ∀ j, G₂.next j = j + 1) :
    FaceEquiv (PassiveProtocols cycleCompactionFace) (fixedCycleSystem G₁) (fixedCycleSystem G₂) ↔
      N₁ = N₂ ∧ leastTwistPeriod G₁ = leastTwistPeriod G₂ ∧
      primitiveBlockParity G₁ = primitiveBlockParity G₂ := by
  classical
  constructor
  · intro h
    have heq : ∀ k : ℕ, fixedCycleShadow G₁ k = fixedCycleShadow G₂ k := fun k =>
      congrArg Prod.snd (h Unit (probePeriod k) (fun _ _ => rfl) 0)
    have hN1_adm : FixedCycleAdmissible G₁ N₁ :=
      ⟨NeZero.pos N₁, dvd_refl N₁, word_repeats G₁.twist⟩
    have hN2_adm : FixedCycleAdmissible G₂ N₂ :=
      ⟨NeZero.pos N₂, dvd_refl N₂, word_repeats G₂.twist⟩
    have hN : N₁ = N₂ := by
      rcases lt_trichotomy N₁ N₂ with hlt | he | hgt
      · have h1 := heq N₂
        have hnot : ¬ FixedCycleAdmissible G₁ N₂ := fun ha =>
          Nat.not_dvd_of_pos_of_lt (NeZero.pos N₁) hlt ha.2.1
        rw [fixedCycleShadow_eq G₁ ring₁ N₂, fixedCycleShadow_eq G₂ ring₂ N₂,
          ite_eq_right_iff.mpr (fun hc => absurd hc hnot),
          ite_eq_left_iff.mpr (fun hc => absurd hN2_adm hc)] at h1
        exact absurd h1 (by simp)
      · exact he
      · have h1 := heq N₁
        have hnot : ¬ FixedCycleAdmissible G₂ N₁ := fun ha =>
          Nat.not_dvd_of_pos_of_lt (NeZero.pos N₂) hgt ha.2.1
        rw [fixedCycleShadow_eq G₁ ring₁ N₁, fixedCycleShadow_eq G₂ ring₂ N₁,
          ite_eq_left_iff.mpr (fun hc => absurd hN1_adm hc),
          ite_eq_right_iff.mpr (fun hc => absurd hc hnot)] at h1
        exact absurd h1 (by simp)
    subst hN
    have ⟨hp1_pos, hp1_dvd⟩ := leastTwistPeriod_pos_dvd G₁
    have ⟨hp2_pos, hp2_dvd⟩ := leastTwistPeriod_pos_dvd G₂
    have hadm_iff : ∀ k, FixedCycleAdmissible G₁ k ↔ FixedCycleAdmissible G₂ k := fun k => by
      have hk := heq k
      rw [fixedCycleShadow_eq G₁ ring₁ k, fixedCycleShadow_eq G₂ ring₂ k] at hk
      by_cases h1 : FixedCycleAdmissible G₁ k <;> by_cases h2 : FixedCycleAdmissible G₂ k
      · exact iff_of_true h1 h2
      · rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_right_iff.mpr (fun hc => absurd hc h2)] at hk
        exact absurd hk (by simp)
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1),
          ite_eq_left_iff.mpr (fun hc => absurd h2 hc)] at hk
        exact absurd hk (by simp)
      · exact iff_of_false h1 h2
    have hp1_adm : FixedCycleAdmissible G₂ (leastTwistPeriod G₁) :=
      (hadm_iff _).mp ((fixedCycleAdmissible_iff_leastTwistPeriod G₁ _).mpr ⟨dvd_refl _, hp1_dvd⟩)
    have hp2_adm : FixedCycleAdmissible G₁ (leastTwistPeriod G₂) :=
      (hadm_iff _).mpr ((fixedCycleAdmissible_iff_leastTwistPeriod G₂ _).mpr ⟨dvd_refl _, hp2_dvd⟩)
    have hp_eq : leastTwistPeriod G₁ = leastTwistPeriod G₂ :=
      Nat.dvd_antisymm
        ((fixedCycleAdmissible_iff_leastTwistPeriod G₁ _).mp hp2_adm).1
        ((fixedCycleAdmissible_iff_leastTwistPeriod G₂ _).mp hp1_adm).1
    have hpar : primitiveBlockParity G₁ = primitiveBlockParity G₂ := by
      have h1 := heq (leastTwistPeriod G₁)
      have ha1 : FixedCycleAdmissible G₁ (leastTwistPeriod G₁) :=
        (fixedCycleAdmissible_iff_leastTwistPeriod G₁ _).mpr ⟨dvd_refl _, hp1_dvd⟩
      have ha2 : FixedCycleAdmissible G₂ (leastTwistPeriod G₁) := (hadm_iff _).mp ha1
      rw [fixedCycleShadow_of_admissible G₁ ring₁ ha1,
        fixedCycleShadow_of_admissible G₂ ring₂ ha2, hp_eq, Nat.div_self hp2_pos] at h1
      have hnat := Option.some.inj h1
      have hpos : 0 < N₁ / leastTwistPeriod G₂ :=
        Nat.div_pos (Nat.le_of_dvd (NeZero.pos N₁) (hp_eq ▸ hp1_dvd)) hp2_pos
      have hnat' : (primitiveBlockParity G₁).toNat = (primitiveBlockParity G₂).toNat := by
        have := Nat.eq_of_mul_eq_mul_left hpos (by simpa using hnat)
        exact this
      cases hb1 : primitiveBlockParity G₁ <;> cases hb2 : primitiveBlockParity G₂ <;>
        simp [hb1, hb2] at hnat' ⊢
    exact ⟨rfl, hp_eq, hpar⟩
  · rintro ⟨rfl, hp_eq, hpar⟩
    refine faceEquiv_of_sub (fun _ _ _ => trivial) (faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ k => by
          change fixedCycleShadow G₁ k = fixedCycleShadow G₂ k
          by_cases ha1 : FixedCycleAdmissible G₁ k
          · have ha2 : FixedCycleAdmissible G₂ k := by
              rw [fixedCycleAdmissible_iff_leastTwistPeriod] at ha1 ⊢
              rwa [← hp_eq]
            rw [fixedCycleShadow_of_admissible G₁ ring₁ ha1,
              fixedCycleShadow_of_admissible G₂ ring₂ ha2, hp_eq, hpar]
          · have ha2 : ¬ FixedCycleAdmissible G₂ k := by
              rw [fixedCycleAdmissible_iff_leastTwistPeriod] at ha1 ⊢
              rwa [← hp_eq]
            rw [fixedCycleShadow_eq G₁ ring₁ k, fixedCycleShadow_eq G₂ ring₂ k,
              ite_eq_right_iff.mpr (fun hc => absurd hc ha1),
              ite_eq_right_iff.mpr (fun hc => absurd hc ha2)]
        step_rel := fun _ _ => trivial })

theorem fixedCycle_fullFaceEquiv_iff {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (G₁ : Graph (Fin N₁)) (ring₁ : ∀ j, G₁.next j = j + 1)
    (G₂ : Graph (Fin N₂)) (ring₂ : ∀ j, G₂.next j = j + 1) :
    FullFaceEquiv (fixedCycleSystem G₁) (fixedCycleSystem G₂) ↔
      N₁ = N₂ ∧ leastTwistPeriod G₁ = leastTwistPeriod G₂ ∧
      primitiveBlockParity G₁ = primitiveBlockParity G₂ := by
  constructor
  · intro h
    exact (fixedCycle_passiveFaceEquiv_iff G₁ ring₁ G₂ ring₂).mp
      (faceEquiv_of_sub (fun _ _ _ => trivial) h)
  · intro h
    have hp := (fixedCycle_passiveFaceEquiv_iff G₁ ring₁ G₂ ring₂).mpr h
    refine faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ k => by
          have ht := congrArg Prod.snd (hp Unit (probePeriod k) (fun _ _ => rfl) 0)
          exact ht
        step_rel := fun _ _ => trivial }

/-! ### Section 7: Separating Controls (`N = 2` `00` vs `11`, `N = 6` `100000` vs `101010`, Even Repetition) -/

/-- **Two-room control (`00` vs `11`)**: both have `N = 2` and even total parity `0`,
yet at period `1` every fair schedule costs `0` on `00` and `2` on `11`, separating
them passively on `cycleCompactionFace`; under shared `fullClock` on `msysFace (Fin 2)`
vertex `0` reads `T, T, T, …` vs `T, F, F, …`; and on `11`, the global potential `01`
cancels all twists while breaking `rotSubgroup 2 1`-invariance. -/
theorem twoRoom_00_vs_11_control :
    let G00 := zeroCycleGraph 2
    let G11 := pulseCycleGraph 2 1
    count (word G00.twist) 2 % 2 = 0 ∧
    count (word G11.twist) 2 % 2 = 0 ∧
    fixedCycleShadow G00 1 = some 0 ∧
    fixedCycleShadow G11 1 = some 2 ∧
    (∀ W : Fin 2 → Clock, Repeats (word (ticks id W)) 1 → Fair (ticks id W) →
      failures G00 ((G00.system id).limit W) = 0 ∧
      failures G11 ((G11.system id).limit W) = 2) ∧
    ¬ FaceEquiv (PassiveProtocols cycleCompactionFace)
        (fixedCycleSystem G00) (fixedCycleSystem G11) ∧
    (∀ n : ℕ, shadow (readVertex (0 : Fin 2)) (msysFaceSystem (G00.system id) (fun _ => fullClock)) n = true) ∧
    shadow (readVertex (0 : Fin 2)) (msysFaceSystem (G11.system id) (fun _ => fullClock)) 0 = true ∧
    (∀ n : ℕ, 1 ≤ n →
      shadow (readVertex (0 : Fin 2)) (msysFaceSystem (G11.system id) (fun _ => fullClock)) n = false) ∧
    (let f01 : ZMod 2 → ZMod 2 := fun i => if i = 1 then 1 else 0;
      supportCard (cochainResidual (compactCycle G11).twist f01) = 0 ∧
      ¬ (∀ h ∈ rotSubgroup 2 1, h • asStates f01 = asStates f01)) ∧
    (compactCycle G11 = liftInterior (compactCycle (pulseCycleGraph 1 1)) 2 ∧
      holonomy (compactCycle (pulseCycleGraph 1 1)).twist = 1 ∧
      holonomy (compactCycle G11).twist = 0) := by
  intro G00 G11
  have htw00 : word G00.twist = fun _ => False := by
    funext i; unfold word Graph.twist Graph.initial G00 zeroCycleGraph; simp
  have htw11 : word G11.twist = fun _ => True := by
    funext i; unfold word Graph.twist Graph.initial G11 pulseCycleGraph
    apply propext; simp [Nat.mod_one]
  have hc00_1 : count (word G00.twist) 1 = 0 := by rw [htw00]; simp [count]
  have hc00_2 : count (word G00.twist) 2 = 0 := by rw [htw00]; simp [count]
  have hc11_1 : count (word G11.twist) 1 = 1 := by rw [htw11]; simp [count]
  have hc11_2 : count (word G11.twist) 2 = 2 := by rw [htw11]; simp [count]
  have hadm00 : FixedCycleAdmissible G00 1 := ⟨one_pos, one_dvd 2, fun i => by rw [htw00]⟩
  have hadm11 : FixedCycleAdmissible G11 1 := ⟨one_pos, one_dvd 2, fun i => by rw [htw11]⟩
  have hs00 : fixedCycleShadow G00 1 = some 0 := by
    classical
    rw [fixedCycleShadow_eq G00 (fun _ => rfl) 1, ite_eq_left_iff.mpr (fun hc => absurd hadm00 hc),
      hc00_1]
  have hs11 : fixedCycleShadow G11 1 = some 2 := by
    classical
    rw [fixedCycleShadow_eq G11 (fun _ => rfl) 1, ite_eq_left_iff.mpr (fun hc => absurd hadm11 hc),
      hc11_1]
  refine ⟨by rw [hc00_2], by rw [hc11_2], hs00, hs11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hWrep hWfair
    have hsync : ∀ i j n, word (ticks id W) i n ↔ word (ticks id W) j n := by
      have hconst : ∀ m, word (ticks id W) m = word (ticks id W) 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => exact (hWrep m).trans ih
      intro i j n
      rw [hconst i, hconst j]
    have hfairW : Fair (word (ticks id W)) := fun i => hWfair (Fin.ofNat 2 i)
    constructor
    · rw [failures_eq G00 (fun _ => rfl), shared_cost (word_repeats G00.twist) hfairW hsync, hc00_2]
    · rw [failures_eq G11 (fun _ => rfl), shared_cost (word_repeats G11.twist) hfairW hsync, hc11_2]
  · intro hpe
    have h0 := congrArg Prod.snd (hpe Unit (probePeriod 1) (fun _ _ => rfl) 0)
    change fixedCycleShadow G00 1 = fixedCycleShadow G11 1 at h0
    rw [hs00, hs11] at h0
    cases h0
  · intro n
    classical
    have hrun : ∀ k, (run (readVertex (0 : Fin 2))
        (msysFaceSystem (G00.system id) (fun _ => fullClock)) k).2 = k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg Nat.succ ih
    change (G00.system id).val (fun _ => fullClock)
      (run (readVertex (0 : Fin 2)) (msysFaceSystem (G00.system id) (fun _ => fullClock)) n).2 0 = true
    rw [hrun n, G00.value id (fun _ => fullClock) n 0]
    have hnf : ¬ Repair.flip G00.next G00.twist (ticks id (fun _ => fullClock)) n 0 := by
      intro h
      have hnear := earliest G00.next G00.twist (ticks id (fun _ => fullClock)) n 0 h
      obtain ⟨j, _, hj⟩ := (near_iff G00.next G00.twist n 0).mp hnear
      unfold Graph.twist Graph.initial G00 zeroCycleGraph at hj
      simp at hj
    rw [decide_eq_false hnf]
    rfl
  · classical
    change (G11.system id).val (fun _ => fullClock) 0 0 = true
    rw [G11.value id (fun _ => fullClock) 0 0]
    have hnf : ¬ Repair.flip G11.next G11.twist (ticks id (fun _ => fullClock)) 0 0 := id
    rw [decide_eq_false hnf]
    rfl
  · intro n hn
    classical
    have hrun : ∀ k, (run (readVertex (0 : Fin 2))
        (msysFaceSystem (G11.system id) (fun _ => fullClock)) k).2 = k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg Nat.succ ih
    change (G11.system id).val (fun _ => fullClock)
      (run (readVertex (0 : Fin 2)) (msysFaceSystem (G11.system id) (fun _ => fullClock)) n).2 0 = false
    rw [hrun n, G11.value id (fun _ => fullClock) n 0]
    have hf1 : Repair.flip G11.next G11.twist (ticks id (fun _ => fullClock)) 1 0 := by
      right
      refine ⟨rfl, Or.inl ⟨?_, id⟩⟩
      unfold Graph.twist Graph.initial G11 pulseCycleGraph; simp
    have hfn : Repair.flip G11.next G11.twist (ticks id (fun _ => fullClock)) n 0 :=
      stays _ _ _ hf1 hn
    rw [decide_eq_true hfn]
    rfl
  · refine ⟨by decide, ?_⟩
    intro hinv
    have h1 := (rotSubgroup_invariant_iff (N := 2) (k := 1)
      (fun i : ZMod 2 => if i = 1 then (1 : ZMod 2) else 0)).mp hinv 0
    revert h1; decide
  · refine ⟨?_, ?_, ?_⟩
    · have h1 := compactCycle_liftCycleGraph (pulseCycleGraph 1 1) (fun _ => rfl) 2
      have hg : liftCycleGraph (pulseCycleGraph 1 1) 2 = G11 := by
        unfold liftCycleGraph G11 pulseCycleGraph
        congr 1; funext i; simp [foldIdx, Nat.mod_one]
      rw [← hg]
      exact h1
    · decide
    · decide

/-- **Six-room period control (`100000` vs `101010`)**: both have `N = 6` and odd
total parity `1`, yet `100000` has `leastTwistPeriod = 6` (inadmissible at `k = 2`)
while `101010` has `leastTwistPeriod = 2` (`some 3` at `k = 2`). -/
theorem sixRoom_100000_vs_101010_control :
    let G1 := pulseCycleGraph 6 6
    let G2 := pulseCycleGraph 6 2
    count (word G1.twist) 6 % 2 = 1 ∧
    count (word G2.twist) 6 % 2 = 1 ∧
    leastTwistPeriod G1 = 6 ∧
    leastTwistPeriod G2 = 2 ∧
    fixedCycleShadow G1 2 = none ∧
    fixedCycleShadow G2 2 = some 3 ∧
    ¬ FaceEquiv (PassiveProtocols cycleCompactionFace)
        (fixedCycleSystem G1) (fixedCycleSystem G2) := by
  intro G1 G2
  have htw1 : word G1.twist = pulse 6 := by
    funext i; unfold word Graph.twist Graph.initial G1 pulseCycleGraph pulse
    apply propext; simp [Nat.mod_mod_of_dvd i (dvd_refl 6)]
  have htw2 : word G2.twist = pulse 2 := by
    funext i; unfold word Graph.twist Graph.initial G2 pulseCycleGraph pulse
    apply propext; simp [Nat.mod_mod_of_dvd i (by decide : 2 ∣ 6)]
  have hc1_6 : count (word G1.twist) 6 = 1 := by rw [htw1]; exact pulse_count (by omega)
  have hc2_2 : count (word G2.twist) 2 = 1 := by rw [htw2]; exact pulse_count (by omega)
  have hrep2 : Repeats (word G2.twist) 2 := by rw [htw2]; intro i; simp [pulse]
  have hc2_6 : count (word G2.twist) 6 = 3 := by
    have hlap := count_laps hrep2 3
    simpa [hc2_2] using hlap
  have hnot1 : ¬ FixedCycleAdmissible G1 2 := by
    rintro ⟨_, _, hrep⟩
    have h0 := hrep 0
    rw [htw1] at h0
    have hp0 : pulse 6 0 := rfl
    have hp2 : ¬ pulse 6 2 := by unfold pulse; omega
    exact hp2 (h0.symm ▸ hp0)
  have hnot1_3 : ¬ FixedCycleAdmissible G1 3 := by
    rintro ⟨_, _, hrep⟩
    have h0 := hrep 0
    rw [htw1] at h0
    have hp0 : pulse 6 0 := rfl
    have hp3 : ¬ pulse 6 3 := by unfold pulse; omega
    exact hp3 (h0.symm ▸ hp0)
  have hadm2 : FixedCycleAdmissible G2 2 := ⟨by omega, by decide, hrep2⟩
  have hnot2_1 : ¬ FixedCycleAdmissible G2 1 := by
    rintro ⟨_, _, hrep⟩
    have h0 := hrep 0
    rw [htw2] at h0
    have hp0 : pulse 2 0 := rfl
    have hp1 : ¬ pulse 2 1 := by unfold pulse; omega
    exact hp1 (h0.symm ▸ hp0)
  have hlp1 : leastTwistPeriod G1 = 6 := by
    have ⟨hp_pos, hp_dvd⟩ := leastTwistPeriod_pos_dvd G1
    have hnd2 : ¬ leastTwistPeriod G1 ∣ 2 := fun h =>
      hnot1 ((fixedCycleAdmissible_iff_leastTwistPeriod G1 2).mpr ⟨h, by decide⟩)
    have hnd3 : ¬ leastTwistPeriod G1 ∣ 3 := fun h =>
      hnot1_3 ((fixedCycleAdmissible_iff_leastTwistPeriod G1 3).mpr ⟨h, by decide⟩)
    have hle : leastTwistPeriod G1 ≤ 6 := Nat.le_of_dvd (by omega) hp_dvd
    interval_cases (leastTwistPeriod G1) <;> simp_all
  have hlp2 : leastTwistPeriod G2 = 2 := by
    have ⟨hp_pos, _⟩ := leastTwistPeriod_pos_dvd G2
    have hd2 : leastTwistPeriod G2 ∣ 2 :=
      ((fixedCycleAdmissible_iff_leastTwistPeriod G2 2).mp hadm2).1
    have hnd1 : ¬ leastTwistPeriod G2 ∣ 1 := fun h =>
      hnot2_1 ((fixedCycleAdmissible_iff_leastTwistPeriod G2 1).mpr ⟨h, one_dvd 6⟩)
    have hle : leastTwistPeriod G2 ≤ 2 := Nat.le_of_dvd (by omega) hd2
    interval_cases (leastTwistPeriod G2) <;> simp_all
  have hs1 : fixedCycleShadow G1 2 = none := by
    classical
    rw [fixedCycleShadow_eq G1 (fun _ => rfl) 2, ite_eq_right_iff.mpr (fun hc => absurd hc hnot1)]
  have hs2 : fixedCycleShadow G2 2 = some 3 := by
    classical
    rw [fixedCycleShadow_eq G2 (fun _ => rfl) 2, ite_eq_left_iff.mpr (fun hc => absurd hadm2 hc),
      hc2_2]
  refine ⟨by rw [hc1_6], by rw [hc2_6], hlp1, hlp2, hs1, hs2, fun hpe => ?_⟩
  have h0 := congrArg Prod.snd (hpe Unit (probePeriod 2) (fun _ _ => rfl) 0)
  change fixedCycleShadow G1 2 = fixedCycleShadow G2 2 at h0
  rw [hs1, hs2] at h0
  cases h0

end Synora.AbelianCompaction
