module

public import Synora.CoprimeCatalysisDefs
public import Synora.Face

/-!
# Coprime-Modulus Catalysis vs. Sealed-Surplus Immunity on `Synora.Face`

Formalizes the coprime-modulus catalyst currency (`docs/proposal.md` §3.2) directly
through the single interactive face `modulusFace` (`Synora/CoprimeCatalysisDefs.lean`):

1. **Exact faithfulness of `modulusFace` (`choiceFace_equiv_iff`):** operational
   equivalence on `ModulusSubsetProtocols S` holds if and only if `(floor χ q, indexGcd χ q)`
   agrees for every `q ∈ S` (already witnessed by 1-state passive probes `probeModulus q`).
2. **Gauge stripping and catalysis calculus (`coprime_gauge_stripping_and_catalysis`):**
   for every finite group `Γ`, character `χ`, and coprime `a, b ≠ 0`, `gcdField χ` is pure
   gauge (`divDefect = 0`, exact valuation on `Bool × Bool`), subtracting it leaves
   `divDefect (priceField χ) a b = divDefect (gapField χ) a b ≥ 0`, strict catalysis
   `catalyzedCost χ a b < floor χ a` is equivalent to `0 < divDefect (priceField χ) a b`,
   and any zero-surplus catalyst (`floor χ b = indexGcd χ b`) obeys `indexGcd χ a ≤ catalyzedCost χ a b`.
3. **Complete three-tier face hierarchy across `{4} ⊂ {3, 4} ⊂ {3, 4, 12}`:**
   - **Modulus `4` alone:** `SL(2,3) ∘ C₁₆`, the immune twin `GL23Pullback` (both order 192),
     and the decoupled control `GL23Pullback × C₃` are mutually `FaceEquiv` (all return `(4, 2)`,
     surplus `gapField = log 2`).
   - **Marginal moduli `{3, 4}`:** observing `q = 3` separates the immune twin `GL23Pullback`
     (`floor 3 = 1`, `O^2 ≤ [Γ, Γ]` kills the `3`-quotient) from `SL(2,3) ∘ C₁₆`, while
     `SL(2,3) ∘ C₁₆` and `GL23Pullback × C₃` remain `FaceEquiv` (`(3, 3)` and `(4, 2)`).
   - **Joint / incremental modulus `12 = 3 * 4`:** observing `q = 12` separates genuine coprime
     catalysis (`3, 4 → 6`, `catalyzedCost 4 3 = 2`, `catalyzedCost 3 4 = 3 / 2 < indexGcd 3`)
     from the uncoupled control (`3, 4 → 12`, `catalyzedCost 4 3 = 4`, `divDefect = 0`) even
     though both share `indexGcd 12 = 6`.
-/

@[expose] public section

namespace Synora.CoprimeCatalysis

open Pege Pege.Central Pege.Immune Subgroup
open scoped commutatorElement

/-! ### Section 1: Exact Faithfulness of `modulusFace` -/

theorem probeModulus_transcript {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) (q n : ℕ) :
    transcript (probeModulus q) (choiceFaceSystem χ) n =
      (q, (Pege.floor χ q, Pege.indexGcd χ q)) := by
  rfl

theorem probeModulus_passive (q : ℕ) :
    PassiveProtocols modulusFace Unit (probeModulus q) :=
  fun _ _ => rfl

theorem probeModulus_mem {S : Set ℕ} {q : ℕ} (hq : q ∈ S) :
    ModulusSubsetProtocols S Unit (probeModulus q) :=
  fun _ => hq

/-- Operational equivalence on `ModulusSubsetProtocols S` is equivalent to pointwise
agreement of `(floor, indexGcd)` on `S`. -/
theorem choiceFace_equiv_iff {Γ₁ M₁ Γ₂ M₂ : Type*}
    [Group Γ₁] [CommGroup M₁] [Finite Γ₁] [Group Γ₂] [CommGroup M₂] [Finite Γ₂]
    (χ₁ : Γ₁ →* M₁) (χ₂ : Γ₂ →* M₂) (S : Set ℕ) :
    FaceEquiv (ModulusSubsetProtocols S) (choiceFaceSystem χ₁) (choiceFaceSystem χ₂) ↔
      ∀ q ∈ S, Pege.floor χ₁ q = Pege.floor χ₂ q ∧ Pege.indexGcd χ₁ q = Pege.indexGcd χ₂ q := by
  constructor
  · intro h q hq
    have ht := h Unit (probeModulus q) (probeModulus_mem hq) 0
    rw [probeModulus_transcript, probeModulus_transcript] at ht
    have hpair := congrArg Prod.snd ht
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · intro h M P hP n
    have hrun : ∀ k, (run P (choiceFaceSystem χ₁) k).1 = (run P (choiceFaceSystem χ₂) k).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change P.update (run P (choiceFaceSystem χ₁) k).1
            (Pege.floor χ₁ (P.query (run P (choiceFaceSystem χ₁) k).1),
             Pege.indexGcd χ₁ (P.query (run P (choiceFaceSystem χ₁) k).1)) =
          P.update (run P (choiceFaceSystem χ₂) k).1
            (Pege.floor χ₂ (P.query (run P (choiceFaceSystem χ₂) k).1),
             Pege.indexGcd χ₂ (P.query (run P (choiceFaceSystem χ₂) k).1))
        rw [ih]
        have hq := h (P.query (run P (choiceFaceSystem χ₂) k).1) (hP _)
        rw [hq.1, hq.2]
    change (P.query (run P (choiceFaceSystem χ₁) n).1,
        (Pege.floor χ₁ (P.query (run P (choiceFaceSystem χ₁) n).1),
         Pege.indexGcd χ₁ (P.query (run P (choiceFaceSystem χ₁) n).1))) =
      (P.query (run P (choiceFaceSystem χ₂) n).1,
        (Pege.floor χ₂ (P.query (run P (choiceFaceSystem χ₂) n).1),
         Pege.indexGcd χ₂ (P.query (run P (choiceFaceSystem χ₂) n).1)))
    rw [hrun n]
    have hq := h (P.query (run P (choiceFaceSystem χ₂) n).1) (hP _)
    rw [hq.1, hq.2]

/-! ### Section 2: General Gauge-Stripping & Catalysis–Defect Law -/

/-- General coprime-modulus gauge-stripping and catalysis calculus for any finite group
and character. -/
theorem coprime_gauge_stripping_and_catalysis {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    divDefect (gcdField χ) a b = 0 ∧
    (∀ x y : Bool × Bool,
      gcdField χ (resSquare a b x) + gcdField χ (resSquare a b y) =
        gcdField χ (resSquare a b (x ⊓ y)) + gcdField χ (resSquare a b (x ⊔ y))) ∧
    divDefect (priceField χ) a b = divDefect (gapField χ) a b ∧
    0 ≤ divDefect (priceField χ) a b ∧
    catalyzedCost χ a b = (Pege.floor χ a : ℝ) * Real.exp (-divDefect (priceField χ) a b) ∧
    (catalyzedCost χ a b < (Pege.floor χ a : ℝ) ↔ 0 < divDefect (priceField χ) a b) ∧
    (Pege.floor χ b = Pege.indexGcd χ b →
      (Pege.indexGcd χ a : ℝ) ≤ catalyzedCost χ a b) :=
  ⟨divDefect_gcdField_eq_zero ha hb hab,
   gcdField_valuation_on_square ha hb hab,
   divDefect_priceField_eq_divDefect_gapField ha hb hab,
   divDefect_priceField_nonneg hab,
   catalyzedCost_eq_mul_exp_neg_defect hab,
   catalyzedCost_lt_floor_iff hab,
   fun hzero => indexGcd_le_catalyzedCost_of_floor_eq_gcd ha hb hab hzero⟩

/-! ### Section 3: Exact Values on `GL23Pullback` and `GL23Pullback × C₃` -/

theorem gl23_floor_three : Pege.floor gl23Chi4 3 = 1 :=
  floor_eq_one_of_isPGroup_abelianization gl23Pullback_abelianization_isPGroup gl23Chi4 (by norm_num)

theorem gl23_indexGcd_three : Pege.indexGcd gl23Chi4 3 = 1 := by
  have hle := indexGcd_le_floor (χ := gl23Chi4) (q := 3) (by norm_num)
  have hpos := indexGcd_pos (χ := gl23Chi4) 3
  rw [gl23_floor_three] at hle
  omega

theorem gl23_floor_twelve : Pege.floor gl23Chi4 12 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (12 : ℕ) = 4 * 3 by norm_num,
    floor_mul_eq_of_isPGroup_abelianization gl23Pullback_abelianization_isPGroup gl23Chi4
      (by norm_num),
    gl23_floor_four.1, gl23_floor_three, mul_one]

theorem gl23_indexGcd_twelve : Pege.indexGcd gl23Chi4 12 = 2 := by
  rw [show (12 : ℕ) = 4 * 3 by norm_num,
    indexGcd_mul_of_coprime (by norm_num) (by norm_num) (by norm_num),
    gl23_indexGcd_four, gl23_indexGcd_three, mul_one]

theorem gl23_catalyzedCost_four_three : catalyzedCost gl23Chi4 4 3 = 4 := by
  unfold catalyzedCost
  rw [show (4 * 3 : ℕ) = 12 by norm_num, gl23_floor_twelve, gl23_floor_three]
  norm_num

/-! #### Product control `GL23Pullback × C₃` -/

private theorem commutator_prod_snd_eq_one {H : Subgroup DecoupledGroup}
    {x : DecoupledGroup} (hx : x ∈ ⁅H, H⁆) : x.2 = 1 := by
  have hle : ⁅H, H⁆ ≤ (MonoidHom.snd GL23Pullback (Multiplicative (ZMod 3))).ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    change a.2 * b.2 * a.2⁻¹ * b.2⁻¹ = 1
    rw [mul_comm a.2 b.2, mul_assoc, ← mul_assoc (b.2 * a.2), mul_inv_cancel_right, mul_inv_cancel]
  exact hle hx

private theorem valid_decoupled_prod_top {H : Subgroup GL23Pullback}
    (hH : Valid gl23Chi4 4 H) :
    Valid decoupledChar 4 (H.prod ⊤) := by
  intro x hx hpow
  have hsnd : (x ^ 4).2 = 1 := commutator_prod_snd_eq_one hpow
  have hx2 : x.2 = 1 := by
    change x.2 ^ 4 = 1 at hsnd
    have h3 : x.2 ^ 3 = 1 := by
      have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
        simp [Nat.card_eq_fintype_card]
      simpa [hcard] using pow_card_eq_one' (x := x.2)
    have hpow4 : x.2 ^ 4 = x.2 ^ 3 * x.2 := by rw [pow_succ]
    rw [hpow4, h3, one_mul] at hsnd
    exact hsnd
  have hfst : x.1 ^ 4 ∈ ⁅H, H⁆ := by
    have hmem : (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) (x ^ 4) ∈
        Subgroup.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) ⁅H.prod ⊤, H.prod ⊤⁆ :=
      Subgroup.mem_map_of_mem _ hpow
    have hproj : Subgroup.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) (H.prod ⊤) = H := by
      ext g
      simp [Subgroup.mem_map, Subgroup.mem_prod]
    rw [Subgroup.map_commutator, hproj] at hmem
    exact hmem
  have hx1 : gl23Chi4 x.1 = 1 := hH x.1 hx.1 hfst
  exact Prod.ext hx1 hx2

private theorem valid_decoupled_prod_bot {H : Subgroup GL23Pullback} {q : ℕ}
    (hH : Valid gl23Chi4 q H) :
    Valid decoupledChar q (H.prod ⊥) := by
  intro x hx hpow
  have hx2 : x.2 = 1 := hx.2
  have hfst : x.1 ^ q ∈ ⁅H, H⁆ := by
    have hmem : (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) (x ^ q) ∈
        Subgroup.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) ⁅H.prod ⊥, H.prod ⊥⁆ :=
      Subgroup.mem_map_of_mem _ hpow
    have hproj : Subgroup.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) (H.prod ⊥) = H := by
      ext g
      simp [Subgroup.mem_map, Subgroup.mem_prod]
    rw [Subgroup.map_commutator, hproj] at hmem
    exact hmem
  exact Prod.ext (hH x.1 hx.1 hfst) hx2

private theorem valid_decoupled_comap_inl {H : Subgroup DecoupledGroup} {q : ℕ}
    (hH : Valid decoupledChar q H) :
    Valid gl23Chi4 q (H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))) := by
  intro g hg hpow
  have hinl : (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3))) (g ^ q) ∈ ⁅H, H⁆ := by
    have hle : Subgroup.map (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))
        ⁅H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3))),
         H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))⁆ ≤ ⁅H, H⁆ := by
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono (Subgroup.map_comap_le _ _) (Subgroup.map_comap_le _ _)
    exact hle (Subgroup.mem_map_of_mem _ hpow)
  have h1 := hH (g, 1) hg (by simpa [map_pow] using hinl)
  exact congrArg Prod.fst h1

private theorem index_comap_inl_dvd (H : Subgroup DecoupledGroup) :
    (H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))).index ∣ H.index := by
  let inl := MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3))
  let R : Subgroup DecoupledGroup := inl.range
  have hR_norm : R.Normal := by
    constructor
    intro n hn g
    obtain ⟨a, rfl⟩ := hn
    exact ⟨g.1 * a * g.1⁻¹, by ext <;> simp [inl]⟩
  have hcard_comap : Nat.card (H.comap inl) = Nat.card (H ⊓ R : Subgroup DecoupledGroup) := by
    have e : H.comap inl ≃ (H ⊓ R : Subgroup DecoupledGroup) :=
      { toFun := fun a => ⟨inl a.1, a.2, a.1, rfl⟩
        invFun := fun b => ⟨b.1.1, by
          obtain ⟨a, ha⟩ := b.2.2
          have h1 : b.1.1 = a := congrArg Prod.fst ha.symm
          have h2 : inl b.1.1 = b.1 := by rw [h1, ha]
          change inl b.1.1 ∈ H
          rw [h2]
          exact b.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun b => by
          apply Subtype.ext
          dsimp only
          obtain ⟨a, ha⟩ := b.2.2
          have h1 : b.1.1 = a := congrArg Prod.fst ha.symm
          rw [h1, ha] }
    exact Nat.card_congr e
  have hcard_R : Nat.card R = Nat.card GL23Pullback := by
    have e : GL23Pullback ≃ R :=
      { toFun := fun a => ⟨inl a, a, rfl⟩
        invFun := fun b => b.1.1
        left_inv := fun _ => rfl
        right_inv := fun b => by
          apply Subtype.ext
          dsimp only
          obtain ⟨a, ha⟩ := b.2
          have h1 : b.1.1 = a := congrArg Prod.fst ha.symm
          rw [h1, ha] }
    exact (Nat.card_congr e).symm
  have hquot : Nat.card (R ⧸ (H.subgroupOf R)) =
      (H.comap inl).index := by
    have h1 := Subgroup.card_mul_index (H.subgroupOf R)
    rw [Subgroup.index_eq_card] at h1
    have hcard_sub : Nat.card (H.subgroupOf R) = Nat.card (H.comap inl) := by
      rw [hcard_comap]
      have e : H.subgroupOf R ≃ (H ⊓ R : Subgroup DecoupledGroup) :=
        { toFun := fun a => ⟨a.1.1, a.2, a.1.2⟩
          invFun := fun b => ⟨⟨b.1, b.2.2⟩, b.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    rw [hcard_sub, hcard_R] at h1
    have h2 := Subgroup.card_mul_index (H.comap inl)
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H.comap inl)) (h1.trans h2.symm)
  have hrel_eq : (H.comap inl).index = H.relIndex (H ⊔ R) := by
    rw [← hquot, ← Subgroup.index_eq_card]
    have e2 := QuotientGroup.quotientInfEquivProdNormalQuotient H R
    have hcard_e2 : Nat.card (H ⧸ R.subgroupOf H) =
        Nat.card ((H ⊔ R : Subgroup DecoupledGroup) ⧸ R.subgroupOf (H ⊔ R)) :=
      Nat.card_congr e2.toEquiv
    rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at hcard_e2
    have h1 := Subgroup.card_mul_index (R.subgroupOf H)
    have h2 := Subgroup.card_mul_index (R.subgroupOf (H ⊔ R))
    have h3 := Subgroup.card_mul_index (H.subgroupOf R)
    have h4 := Subgroup.card_mul_index (H.subgroupOf (H ⊔ R))
    have hcard_RH : Nat.card (R.subgroupOf H) = Nat.card (H.subgroupOf R) := by
      have e : R.subgroupOf H ≃ H.subgroupOf R :=
        { toFun := fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩
          invFun := fun b => ⟨⟨b.1.1, b.2⟩, b.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hcard_Rsup : Nat.card (R.subgroupOf (H ⊔ R)) = Nat.card R := by
      have e : R.subgroupOf (H ⊔ R) ≃ R :=
        { toFun := fun a => ⟨a.1.1, a.2⟩
          invFun := fun b => ⟨⟨b.1, Subgroup.mem_sup_right b.2⟩, b.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hcard_Hsup : Nat.card (H.subgroupOf (H ⊔ R)) = Nat.card H := by
      have e : H.subgroupOf (H ⊔ R) ≃ H :=
        { toFun := fun a => ⟨a.1.1, a.2⟩
          invFun := fun b => ⟨⟨b.1, Subgroup.mem_sup_left b.2⟩, b.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    rw [hcard_RH] at h1
    rw [hcard_Rsup, ← hcard_e2] at h2
    rw [hcard_Hsup] at h4
    have hmul_eq : Nat.card (H.subgroupOf R) * Nat.card (H ⊔ R : Subgroup DecoupledGroup) =
        Nat.card H * Nat.card R := by
      calc Nat.card (H.subgroupOf R) * Nat.card (H ⊔ R : Subgroup DecoupledGroup)
          = Nat.card (H.subgroupOf R) * (Nat.card R * (R.subgroupOf H).index) := by rw [h2]
        _ = (Nat.card (H.subgroupOf R) * (R.subgroupOf H).index) * Nat.card R := by ring
        _ = Nat.card H * Nat.card R := by rw [h1]
    have hmul2 : Nat.card H * (Nat.card (H.subgroupOf R) * (H.subgroupOf R).index) =
        Nat.card H * (Nat.card (H.subgroupOf R) * (H.subgroupOf (H ⊔ R)).index) := by
      calc Nat.card H * (Nat.card (H.subgroupOf R) * (H.subgroupOf R).index)
          = Nat.card H * Nat.card R := by rw [h3]
        _ = Nat.card (H.subgroupOf R) * Nat.card (H ⊔ R : Subgroup DecoupledGroup) := hmul_eq.symm
        _ = Nat.card (H.subgroupOf R) * (Nat.card H * (H.subgroupOf (H ⊔ R)).index) := by rw [h4]
        _ = Nat.card H * (Nat.card (H.subgroupOf R) * (H.subgroupOf (H ⊔ R)).index) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H.subgroupOf R))
      (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H)) hmul2)
  rw [hrel_eq]
  have hmul := Subgroup.relIndex_mul_index (H := H) (K := H ⊔ R) le_sup_left
  exact ⟨(H ⊔ R).index, hmul.symm⟩

private theorem index_prod_top (H : Subgroup GL23Pullback) :
    (H.prod (⊤ : Subgroup (Multiplicative (ZMod 3)))).index = H.index := by
  rw [Subgroup.index_prod, Subgroup.index_top, mul_one]

private theorem index_prod_bot (H : Subgroup GL23Pullback) :
    (H.prod (⊥ : Subgroup (Multiplicative (ZMod 3)))).index = H.index * 3 := by
  rw [Subgroup.index_prod, Subgroup.index_bot]
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard]

private theorem valid_decoupled_inf_snd_eq_bot {H : Subgroup DecoupledGroup} {q : ℕ}
    (hq : 3 ∣ q) (hH : Valid decoupledChar q H) :
    ∀ c : Multiplicative (ZMod 3), (1, c) ∈ H → c = 1 := by
  intro c hc
  obtain ⟨k, rfl⟩ := hq
  have hpow : ((1 : GL23Pullback), c) ^ (3 * k) = 1 := by
    apply Prod.ext
    · simp
    · change c ^ (3 * k) = 1
      rw [pow_mul]
      have h3 : c ^ 3 = 1 := by
        have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
          simp [Nat.card_eq_fintype_card]
        simpa [hcard] using pow_card_eq_one' (x := c)
      rw [h3, one_pow]
  have hcomm : ((1 : GL23Pullback), c) ^ (3 * k) ∈ ⁅H, H⁆ := by
    rw [hpow]
    exact Subgroup.one_mem _
  have hres := hH (1, c) hc hcomm
  exact congrArg Prod.snd hres

private theorem decoupled_index_eq_three_mul_map_fst {H : Subgroup DecoupledGroup}
    (hker : ∀ c : Multiplicative (ZMod 3), (1, c) ∈ H → c = 1) :
    H.index = 3 * (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))).index := by
  let f : H → GL23Pullback := fun a => a.1.1
  have hinj : Function.Injective f := by
    intro a b hab
    have hdiff : a.1⁻¹ * b.1 ∈ H := H.mul_mem (H.inv_mem a.2) b.2
    have h1 : (a.1⁻¹ * b.1).1 = 1 := by
      change a.1.1⁻¹ * b.1.1 = 1
      have : a.1.1 = b.1.1 := hab
      rw [this, inv_mul_cancel]
    have h2 : (a.1⁻¹ * b.1).2 = 1 := hker _ (by
      have heq : ((1 : GL23Pullback), (a.1⁻¹ * b.1).2) = a.1⁻¹ * b.1 := Prod.ext h1.symm rfl
      rw [heq]
      exact hdiff)
    have heq2 : a.1.2 = b.1.2 := inv_mul_eq_one.mp h2
    exact Subtype.ext (Prod.ext hab heq2)
  have hcardH : Nat.card H =
      Nat.card (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))) := by
    have e : H ≃ H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) :=
      Equiv.ofBijective (fun a => ⟨f a, a.1, a.2, rfl⟩)
        ⟨fun a b h => hinj (congrArg Subtype.val h),
         fun ⟨_, x, hx, hfx⟩ => ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
    exact Nat.card_congr e
  have hprod_card : Nat.card DecoupledGroup = 3 * Nat.card GL23Pullback := by
    rw [Nat.card_prod]
    have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp [Nat.card_eq_fintype_card]
    rw [h3, mul_comm]
  have h1 := Subgroup.card_mul_index H
  have h2 := Subgroup.card_mul_index (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))))
  rw [hprod_card, hcardH] at h1
  have hpos : 0 < Nat.card (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))) :=
    Nat.card_pos
  have hmul : Nat.card (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))) * H.index =
      Nat.card (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))) *
        (3 * (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))).index) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

theorem decoupled_floor_three : Pege.floor decoupledChar 3 = 3 := by
  have hle : Pege.floor decoupledChar 3 ≤ 3 := by
    have hval : Valid decoupledChar 3 ((⊤ : Subgroup GL23Pullback).prod ⊥) :=
      valid_decoupled_prod_bot
        (valid_of_isPGroup_abelianization gl23Pullback_abelianization_isPGroup gl23Chi4
          (by norm_num) ⊤)
    calc Pege.floor decoupledChar 3 ≤ ((⊤ : Subgroup GL23Pullback).prod ⊥).index := floor_le hval
      _ = 3 := by rw [index_prod_bot, Subgroup.index_top, one_mul]
  have hge : 3 ≤ Pege.floor decoupledChar 3 := by
    obtain ⟨H, hH, hidx⟩ := floor_spec (χ := decoupledChar) 3
    rw [← hidx, decoupled_index_eq_three_mul_map_fst (valid_decoupled_inf_snd_eq_bot dvd_rfl hH)]
    have hpos : 0 < (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))).index :=
      Nat.pos_of_ne_zero index_ne_zero_of_finite
    omega
  omega

theorem decoupled_indexGcd_three : Pege.indexGcd decoupledChar 3 = 3 := by
  have hdvd3 : 3 ∣ Pege.indexGcd decoupledChar 3 := by
    rw [← dvd_index_iff (by norm_num)]
    intro H hH
    rw [decoupled_index_eq_three_mul_map_fst (valid_decoupled_inf_snd_eq_bot dvd_rfl hH)]
    exact dvd_mul_right 3 _
  have hle : Pege.indexGcd decoupledChar 3 ≤ 3 := by
    have h := indexGcd_le_floor (χ := decoupledChar) (q := 3) (by norm_num)
    rwa [decoupled_floor_three] at h
  have hpos := indexGcd_pos (χ := decoupledChar) 3
  have := Nat.le_of_dvd hpos hdvd3
  omega

theorem decoupled_floor_four : Pege.floor decoupledChar 4 = 4 := by
  have hle : Pege.floor decoupledChar 4 ≤ 4 := by
    obtain ⟨H, hH, hidx⟩ := floor_spec (χ := gl23Chi4) 4
    calc Pege.floor decoupledChar 4 ≤ (H.prod ⊤).index := floor_le (valid_decoupled_prod_top hH)
      _ = H.index := index_prod_top H
      _ = 4 := by rw [hidx, gl23_floor_four.1]
  have hge : 4 ≤ Pege.floor decoupledChar 4 := by
    obtain ⟨H, hH, hidx⟩ := floor_spec (χ := decoupledChar) 4
    have hK := valid_decoupled_comap_inl hH
    have hdvd := index_comap_inl_dvd H
    have hpos : 0 < H.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    have h4 : 4 ≤ (H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))).index := by
      have hf := floor_le hK
      rwa [gl23_floor_four.1] at hf
    have hle' := Nat.le_of_dvd hpos hdvd
    omega
  omega

theorem decoupled_indexGcd_four : Pege.indexGcd decoupledChar 4 = 2 := by
  have hdvd2 : 2 ∣ Pege.indexGcd decoupledChar 4 := by
    rw [← dvd_index_iff (by norm_num)]
    intro H hH
    have hK := valid_decoupled_comap_inl hH
    have h2K : 2 ∣ (H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))).index := by
      have hg : Pege.indexGcd gl23Chi4 4 ∣
          (H.comap (MonoidHom.inl GL23Pullback (Multiplicative (ZMod 3)))).index :=
        (dvd_index_iff (by norm_num)).mpr dvd_rfl _ hK
      rwa [gl23_indexGcd_four] at hg
    exact h2K.trans (index_comap_inl_dvd H)
  have h2dvd_gcd : Pege.indexGcd decoupledChar 4 ∣ 2 := by
    have hdiv4 : Pege.indexGcd decoupledChar 4 ∣ 4 := by
      have hf := indexGcd_dvd_floor (χ := decoupledChar) (q := 4) (by norm_num)
      rwa [decoupled_floor_four] at hf
    obtain ⟨H₂, hH₂, hord⟩ :=
      exists_valid_ordProj_eq (χ := gl23Chi4) Nat.prime_two (q := 4) (by norm_num)
    have hdivH₂ : Pege.indexGcd decoupledChar 4 ∣ H₂.index := by
      have h := (dvd_index_iff (by norm_num)).mpr dvd_rfl (H₂.prod ⊤) (valid_decoupled_prod_top hH₂)
      rwa [index_prod_top] at h
    have hord2 : ordProj[2] H₂.index = 2 := by
      have hf4 : (4 : ℕ).factorization 2 = 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]
      calc ordProj[2] H₂.index = sylowFloor gl23Chi4 2 ((4 : ℕ).factorization 2) := hord
        _ = sylowFloor gl23Chi4 2 2 := by rw [hf4]
        _ = 2 := gl23_sylowFloor_four
    have hcop : Nat.gcd 4 H₂.index = 2 := by
      have h2_H₂ : 2 ∣ H₂.index := by
        have hd := Nat.ordProj_dvd H₂.index 2
        rwa [hord2] at hd
      have h4_not : ¬ 4 ∣ H₂.index := by
        intro h4
        have hposH₂ : H₂.index ≠ 0 := index_ne_zero_of_finite
        have hle2 := (Nat.factorization_le_iff_dvd (by norm_num) hposH₂).mpr h4 2
        have hf2 : (H₂.index).factorization 2 = 1 := by
          have hpow : 2 ^ (H₂.index).factorization 2 = 2 ^ 1 := by simpa using hord2
          exact Nat.pow_right_injective (by norm_num) hpow
        have hf4 : (4 : ℕ).factorization 2 = 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same]
        omega
      have hg_dvd4 : Nat.gcd 4 H₂.index ∣ 4 := Nat.gcd_dvd_left _ _
      have hg_dvdH₂ : Nat.gcd 4 H₂.index ∣ H₂.index := Nat.gcd_dvd_right _ _
      have h2_dvdg : 2 ∣ Nat.gcd 4 H₂.index := Nat.dvd_gcd (by norm_num) h2_H₂
      have hle4 := Nat.le_of_dvd (by norm_num) hg_dvd4
      have hposg : 0 < Nat.gcd 4 H₂.index := Nat.gcd_pos_of_pos_left _ (by norm_num)
      have h2leg : 2 ≤ Nat.gcd 4 H₂.index := Nat.le_of_dvd hposg h2_dvdg
      have hne3 : Nat.gcd 4 H₂.index ≠ 3 := by
        intro h3; rw [h3] at h2_dvdg; omega
      have hne4 : Nat.gcd 4 H₂.index ≠ 4 := by
        intro h4; rw [h4] at hg_dvdH₂; exact h4_not hg_dvdH₂
      omega
    have hgd := Nat.dvd_gcd hdiv4 hdivH₂
    rwa [hcop] at hgd
  exact Nat.dvd_antisymm h2dvd_gcd hdvd2

theorem decoupled_indexGcd_twelve : Pege.indexGcd decoupledChar 12 = 6 := by
  rw [show (12 : ℕ) = 4 * 3 by norm_num,
    indexGcd_mul_of_coprime (by norm_num) (by norm_num) (by norm_num),
    decoupled_indexGcd_four, decoupled_indexGcd_three]

theorem decoupled_floor_twelve : Pege.floor decoupledChar 12 = 12 := by
  have hle : Pege.floor decoupledChar 12 ≤ 12 := by
    have hmul := floor_mul_le_of_coprime (χ := decoupledChar) (a := 4) (b := 3) (by norm_num)
    rw [decoupled_floor_four, decoupled_floor_three] at hmul
    simpa using hmul
  have hge : 12 ≤ Pege.floor decoupledChar 12 := by
    obtain ⟨H, hH, hidx⟩ := floor_spec (χ := decoupledChar) 12
    have hker := valid_decoupled_inf_snd_eq_bot (show 3 ∣ 12 by norm_num) hH
    have hmap_valid : Valid gl23Chi4 4
        (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))) := by
      intro g hg hpow
      obtain ⟨x, hx, rfl⟩ := hg
      have hcomm_map : x.1 ^ 12 ∈
          Subgroup.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))) ⁅H, H⁆ := by
        rw [Subgroup.map_commutator]
        have h3 : (x.1 ^ 4) ^ 3 ∈
            ⁅H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3))),
             H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))⁆ :=
          Subgroup.pow_mem _ hpow 3
        simpa [← pow_mul] using h3
      obtain ⟨y, hy, hy1⟩ := hcomm_map
      have hy2 : y.2 = 1 := commutator_prod_snd_eq_one hy
      have hx12_2 : (x ^ 12).2 = 1 := by
        change x.2 ^ 12 = 1
        rw [show (12 : ℕ) = 3 * 4 by norm_num, pow_mul]
        have h3 : x.2 ^ 3 = 1 := by
          have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
            simp [Nat.card_eq_fintype_card]
          simpa [hcard] using pow_card_eq_one' (x := x.2)
        rw [h3, one_pow]
      have hxy : x ^ 12 = y := Prod.ext (by simpa using hy1.symm) (hx12_2.trans hy2.symm)
      have hres := hH x hx (hxy ▸ hy)
      exact congrArg Prod.fst hres
    have h4 : 4 ≤ (H.map (MonoidHom.fst GL23Pullback (Multiplicative (ZMod 3)))).index := by
      have hf := floor_le hmap_valid
      rwa [gl23_floor_four.1] at hf
    rw [← hidx, decoupled_index_eq_three_mul_map_fst hker]
    omega
  omega

theorem decoupled_divDefect_four_three :
    divDefect (priceField decoupledChar) 4 3 = 0 := by
  rw [divDefect_priceField_eq_log_div (by norm_num), decoupled_floor_four, decoupled_floor_three,
    show (4 * 3 : ℕ) = 12 by norm_num, decoupled_floor_twelve]
  norm_num

theorem decoupled_catalyzedCost_four_three :
    catalyzedCost decoupledChar 4 3 = 4 := by
  rw [catalyzedCost, show (4 * 3 : ℕ) = 12 by norm_num, decoupled_floor_twelve,
    decoupled_floor_three]
  norm_num

/-! ### Section 4: Complete Three-Tier Face Hierarchy on `modulusFace` -/

/-- **Tier 1 (`{4}`):** `SL(2,3) ∘ C₁₆`, the immune twin `GL23Pullback`, and the decoupled
control `GL23Pullback × C₃` are mutually `FaceEquiv` when only modulus `4` is queried. -/
theorem mod4_faceEquiv_all_three :
    FaceEquiv (ModulusSubsetProtocols {4}) sl23ChoiceSys immuneChoiceSys ∧
    FaceEquiv (ModulusSubsetProtocols {4}) sl23ChoiceSys decoupledChoiceSys ∧
    FaceEquiv (ModulusSubsetProtocols {4}) immuneChoiceSys decoupledChoiceSys := by
  unfold sl23ChoiceSys immuneChoiceSys decoupledChoiceSys
  refine ⟨?_, ?_, ?_⟩
  · rw [choiceFace_equiv_iff]
    intro q hq
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact ⟨by rw [sl23_floor_four, gl23_floor_four.1],
      by rw [sl23_indexGcd_four, gl23_indexGcd_four]⟩
  · rw [choiceFace_equiv_iff]
    intro q hq
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact ⟨by rw [sl23_floor_four, decoupled_floor_four],
      by rw [sl23_indexGcd_four, decoupled_indexGcd_four]⟩
  · rw [choiceFace_equiv_iff]
    intro q hq
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact ⟨by rw [gl23_floor_four.1, decoupled_floor_four],
      by rw [gl23_indexGcd_four, decoupled_indexGcd_four]⟩

/-- **Tier 2 (`{3, 4}`):** querying modulus `3` separates the immune twin `GL23Pullback`
from `SL(2,3) ∘ C₁₆` (because `O^2 ≤ [Γ, Γ]` collapses `floor 3` to `1`), while
`SL(2,3) ∘ C₁₆` and `GL23Pullback × C₃` remain completely `FaceEquiv` on `{3, 4}`. -/
theorem mod34_separates_immune_leaves_decoupled_equiv :
    ¬ FaceEquiv (ModulusSubsetProtocols {3, 4}) sl23ChoiceSys immuneChoiceSys ∧
    FaceEquiv (ModulusSubsetProtocols {3, 4}) sl23ChoiceSys decoupledChoiceSys := by
  unfold sl23ChoiceSys immuneChoiceSys decoupledChoiceSys
  constructor
  · intro h
    have h3 := (choiceFace_equiv_iff Pege.Central.chi gl23Chi4 {3, 4}).mp h 3 (by simp)
    rw [sl23_floor_three, gl23_floor_three] at h3
    omega
  · rw [choiceFace_equiv_iff]
    intro q hq
    rcases hq with rfl | rfl
    · exact ⟨by rw [sl23_floor_three, decoupled_floor_three],
        by rw [sl23_indexGcd_three, decoupled_indexGcd_three]⟩
    · exact ⟨by rw [sl23_floor_four, decoupled_floor_four],
        by rw [sl23_indexGcd_four, decoupled_indexGcd_four]⟩

/-- **Tier 3 (`{3, 4, 12}`):** observing the joint / incremental modulus `12 = 3 * 4`
separates genuine coprime catalysis (`SL(2,3) ∘ C₁₆`, `3, 4 → 6`) from the uncoupled
control (`GL23Pullback × C₃`, `3, 4 → 12`) even though both share `indexGcd 12 = 6`. -/
theorem mod3412_separates_sl23_from_decoupled :
    ¬ FaceEquiv (ModulusSubsetProtocols {3, 4, 12}) sl23ChoiceSys decoupledChoiceSys := by
  intro h
  have h12 := (choiceFace_equiv_iff Pege.Central.chi decoupledChar {3, 4, 12}).mp h 12 (by simp)
  rw [sl23_floor_twelve, decoupled_floor_twelve] at h12
  omega

/-- Combined coprime-modulus catalysis summary theorem on `modulusFace`. -/
theorem coprime_catalysis_face_hierarchy :
    -- 1. Order-192 catalyzable witness SL(2,3) ∘ C₁₆: 3, 4 → 6, gapField square, both directions
    (Nat.card Pege.Central.Γ = 192 ∧
      Pege.floor Pege.Central.chi 3 = 3 ∧ Pege.floor Pege.Central.chi 4 = 4 ∧
      Pege.floor Pege.Central.chi 12 = 6 ∧
      Pege.indexGcd Pege.Central.chi 3 = 3 ∧ Pege.indexGcd Pege.Central.chi 4 = 2 ∧
      Pege.indexGcd Pege.Central.chi 12 = 6 ∧
      divDefect (priceField Pege.Central.chi) 4 3 = Real.log 2 ∧
      divDefect (gapField Pege.Central.chi) 4 3 = Real.log 2 ∧
      gapField Pege.Central.chi (resSquare 4 3 (false, false)) = 0 ∧
      gapField Pege.Central.chi (resSquare 4 3 (true, false)) = Real.log 2 ∧
      gapField Pege.Central.chi (resSquare 4 3 (false, true)) = 0 ∧
      gapField Pege.Central.chi (resSquare 4 3 (true, true)) = 0 ∧
      catalyzedCost Pege.Central.chi 4 3 = 2 ∧
      catalyzedCost Pege.Central.chi 3 4 = 3 / 2 ∧
      catalyzedCost Pege.Central.chi 3 4 < Pege.indexGcd Pege.Central.chi 3) ∧
    -- 2. Order-192 immune-vacuum twin GL23Pullback
    (Nat.card GL23Pullback = 192 ∧
      ImmuneVacuum gl23Chi4 4 ∧ gapField gl23Chi4 4 = Real.log 2 ∧
      Pege.floor gl23Chi4 3 = 1 ∧ Pege.floor gl23Chi4 4 = 4 ∧ Pege.floor gl23Chi4 12 = 4 ∧
      Pege.indexGcd gl23Chi4 4 = 2 ∧ catalyzedCost gl23Chi4 4 3 = 4) ∧
    -- 3. Decoupled control GL23Pullback × C₃
    (Pege.floor decoupledChar 3 = 3 ∧ Pege.floor decoupledChar 4 = 4 ∧
      Pege.floor decoupledChar 12 = 12 ∧
      Pege.indexGcd decoupledChar 3 = 3 ∧ Pege.indexGcd decoupledChar 4 = 2 ∧
      Pege.indexGcd decoupledChar 12 = 6 ∧
      divDefect (priceField decoupledChar) 4 3 = 0 ∧
      catalyzedCost decoupledChar 4 3 = 4) ∧
    -- 4. Exact three-tier operational hierarchy on modulusFace
    (FaceEquiv (ModulusSubsetProtocols {4}) sl23ChoiceSys immuneChoiceSys ∧
      FaceEquiv (ModulusSubsetProtocols {4}) sl23ChoiceSys decoupledChoiceSys ∧
      ¬ FaceEquiv (ModulusSubsetProtocols {3, 4}) sl23ChoiceSys immuneChoiceSys ∧
      FaceEquiv (ModulusSubsetProtocols {3, 4}) sl23ChoiceSys decoupledChoiceSys ∧
      ¬ FaceEquiv (ModulusSubsetProtocols {3, 4, 12}) sl23ChoiceSys decoupledChoiceSys) := by
  refine ⟨⟨sl23_card, sl23_floor_three, sl23_floor_four, sl23_floor_twelve,
      sl23_indexGcd_three, sl23_indexGcd_four, sl23_indexGcd_twelve,
      sl23_divDefect,
      (divDefect_priceField_eq_divDefect_gapField (by norm_num) (by norm_num) (by norm_num)).symm.trans sl23_divDefect,
      sl23_gapField_square.1, sl23_gapField_square.2.1, sl23_gapField_square.2.2.1,
      sl23_gapField_square.2.2.2,
      sl23_catalysis_two.1, sl23_catalysis_three.1, sl23_catalysis_three.2⟩,
    ⟨card_gl23Pullback, gl23_immuneVacuum.1, gl23_immuneVacuum.2, gl23_floor_three, gl23_floor_four.1,
      gl23_floor_twelve, gl23_indexGcd_four, gl23_catalyzedCost_four_three⟩,
    ⟨decoupled_floor_three, decoupled_floor_four, decoupled_floor_twelve,
      decoupled_indexGcd_three, decoupled_indexGcd_four, decoupled_indexGcd_twelve,
      decoupled_divDefect_four_three, decoupled_catalyzedCost_four_three⟩,
    ⟨mod4_faceEquiv_all_three.1, mod4_faceEquiv_all_three.2.1,
      mod34_separates_immune_leaves_decoupled_equiv.1,
      mod34_separates_immune_leaves_decoupled_equiv.2,
      mod3412_separates_sl23_from_decoupled⟩⟩

end Synora.CoprimeCatalysis
