module

public import Synora.CliffADefs
public import Synora.CoprimeCatalysis
public import Synora.Face
public import Synora.Feedback

/-!
# Cliff A group prices and observable marked transport (`Synora.CliffA`)

Formalizes the group-theoretic half of the commutator dichotomy (`[R, R] ≠ 1`, Cliff A)
strictly across `Synora.Face`:

1. **Operational face invariance (`cliffAGaugeFace`):**
   `GaugeZeroLendingAt`, `GaugeLendingBoundedAt`, and `GaugePureAt` are invariant
   under `FaceEquiv (PassiveProtocols cliffAGaugeFace)` (and hence `FullFaceEquiv`).
2. **Universal `exp(R′)` Lending Ceiling & Abelian Compaction Wall (`[R, R] = 1`):**
   - `cliffAGauge_lending_bounded_of_exp_commutator`: for every finite group `Γ`,
     prime `p`, Sylow `p`-subgroup `P`, character `χ`, and `e` killing `⁅R_P, R_P⁆`,
     `GaugeLendingBoundedAt (cliffAGaugeSystem χ) p e` holds (`ν_p(k - e) ≤ μ_p(k) ≤ ν′_p(k) ≤ ν_p(k)`).
   - `cliffAGauge_zeroLending_of_abelian_hyperfocal`: whenever `R_P` is abelian,
     `GaugeZeroLendingAt (cliffAGaugeSystem χ) p` (`μ_p(k) = ν′_p(k) = ν_p(k)` for all `k`).
   - `cliffAGauge_abelian_compaction_wall`: whenever *every* hyperfocal subgroup
     `P ⊓ O^p(Γ)` is abelian (in particular for every abelian group `Γ` and every
     Part 1 cyclic winding group `cyclicWindingGaugeSys N`), `Complemented Γ`,
     `GaugeZeroLendingAt` at every prime `p`, `GaugePureAt`, and zero coprime
     catalysis (`divDefect (priceField χ) a b = 0`) all hold simultaneously.
3. **Non-Abelian Breaches (`[R, R] ≠ 1`) & Passive Face Separations:**
   - `TwistGamma384` (`SmallGroup(384, 5851)`, `R₂ = Q₈`, `exp(R₂′) = 2`):
     exact shadow `(4, 8, 8)` at `(2, 1)`, `oPrimeFloor twistChi8 2 k = 8` for all `k ≥ 1`,
     non-abelian `R₂` with `e = 1` tight (`GaugeLendingBoundedAt twist384GaugeSys 2 1`),
     Zarhin's `4 / 6 / 6` genus-2 theta-characteristic partition and degree-`≤ 2`
     validity law (`Pege.Twist.twist384_cohomological_gap`), and passive separation
     from every exterior with abelian Sylow-2 hyperfocal subgroup.
   - `SL(2,3) ∘ C₁₆` (`SmallGroup(192, 204)`, `R₂ = Q₈`):
     exact coprime catalysis `3, 4 → 6` (`divDefect = log 2 > 0`) together with
     exact Sylow-2 lending gap `(2, 4, 4)` at `(2, 2)`, forcing non-abelian `R₂`
     and passive separation from every abelian-hyperfocal exterior on both panels.
   - `UT₃(ℤ/9ℤ) ⋊ C₄ ∘ C₂₄₃` (`Pege.Lending.ut3Chi`, `exp(R₃′) = 3²`):
     sharp `lending = 2` (`μ₃(2) = 9 < 27 = ν₃(1)`), violating
     `GaugeLendingBoundedAt _ 3 1` while obeying `GaugeLendingBoundedAt _ 3 2`.
4. **Observable transport and price recovery.**
   The raw Cayley transition monoid is isomorphic to `Γ`, but character-only
   transcripts factor through an abelian accumulator. Adding the return bit
   makes full equivalence characterize marked isomorphism for finite generated
   groups over a nonempty label alphabet. Prices descend along this equivalence.
   Finite word tests on `twist384TransportSys` recover the quaternionic relations
   and the validity of all sixteen complement classes.
-/

@[expose] public section

namespace Synora.CliffA

open Subgroup Pege Pege.Universal Pege.Twist Pege.Lending Pege.Central
open scoped commutatorElement

/-! ### 1. Operational Face Invariance on `cliffAGaugeFace` -/

theorem probeGauge_passive (q : cliffAGaugeFace.Q) :
    PassiveProtocols cliffAGaugeFace Unit (probeGauge q) :=
  fun _ _ => rfl

theorem gaugeShadow_eq_of_passiveFaceEquiv {U V : FaceSystem cliffAGaugeFace}
    (h : FaceEquiv (PassiveProtocols cliffAGaugeFace) U V) (q : cliffAGaugeFace.Q) :
    gaugeShadow U q = gaugeShadow V q :=
  congrArg Prod.snd (h Unit (probeGauge q) (probeGauge_passive q) 0)

theorem gaugeZeroLendingAt_of_passiveFaceEquiv {U V : FaceSystem cliffAGaugeFace}
    (h : FaceEquiv (PassiveProtocols cliffAGaugeFace) U V) {p : ℕ}
    (hU : GaugeZeroLendingAt U p) : GaugeZeroLendingAt V p := by
  intro k
  rw [← gaugeShadow_eq_of_passiveFaceEquiv h (.inl (p, k))]
  exact hU k

theorem gaugeLendingBoundedAt_of_passiveFaceEquiv {U V : FaceSystem cliffAGaugeFace}
    (h : FaceEquiv (PassiveProtocols cliffAGaugeFace) U V) {p e : ℕ}
    (hU : GaugeLendingBoundedAt U p e) : GaugeLendingBoundedAt V p e := by
  intro k hk
  rw [← gaugeShadow_eq_of_passiveFaceEquiv h (.inl (p, k)),
    ← gaugeShadow_eq_of_passiveFaceEquiv h (.inl (p, k - e))]
  exact hU k hk

theorem gaugePureAt_of_passiveFaceEquiv {U V : FaceSystem cliffAGaugeFace}
    (h : FaceEquiv (PassiveProtocols cliffAGaugeFace) U V)
    (hU : GaugePureAt U) : GaugePureAt V := by
  intro q hq
  rw [← gaugeShadow_eq_of_passiveFaceEquiv h (.inr q)]
  exact hU q hq

theorem cliffAGauge_passiveFaceEquiv_iff {U V : FaceSystem cliffAGaugeFace}
    [Subsingleton U.State] [Subsingleton V.State] :
    FaceEquiv (PassiveProtocols cliffAGaugeFace) U V ↔
      ∀ q : cliffAGaugeFace.Q, gaugeShadow U q = gaugeShadow V q := by
  constructor
  · intro h q
    exact gaugeShadow_eq_of_passiveFaceEquiv h q
  · intro h M P _ n
    have hstep : ∀ s₁ s₂ q, (U.step s₁ q).2 = (V.step s₂ q).2 := by
      intro s₁ s₂ q
      rw [Subsingleton.elim s₁ U.init, Subsingleton.elim s₂ V.init]
      exact h q
    have hrun : ∀ k, (run P U k).1 = (run P V k).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [run]
        rw [ih, hstep (run P U k).2 (run P V k).2 (P.query (run P V k).1)]
    simp only [transcript]
    rw [hrun n]
    exact Prod.ext rfl (hstep _ _ _)

theorem gaugeShadow_cliffAGaugeSystem_inl {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) (p k : ℕ) :
    gaugeShadow (cliffAGaugeSystem χ) (.inl (p, k)) =
      .inl (Pege.sylowFloor χ p k, Pege.pPowerFloor χ p k, Pege.oPrimeFloor χ p k) :=
  rfl

theorem gaugeShadow_cliffAGaugeSystem_inr {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) (q : ℕ) :
    gaugeShadow (cliffAGaugeSystem χ) (.inr q) =
      .inr (Pege.floor χ q, Pege.indexGcd χ q) :=
  rfl

/-! ### 2. Universal `exp(R′)` Lending Ceiling & Abelian Compaction Wall -/

/-- **Universal `exp(R′)` lending ceiling on `cliffAGaugeFace`**:
for every finite group `Γ`, prime `p`, Sylow `p`-subgroup `P`, character `χ`, and
exponent `e` such that `p ^ e` kills `⁅R_P, R_P⁆`, the operational face shadow
satisfies `ν_p(k - e) ≤ μ_p(k) ≤ ν′_p(k) ≤ ν_p(k)` for every `k ≥ e`. -/
theorem cliffAGauge_lending_bounded_of_exp_commutator {Γ M : Type*} [Group Γ] [CommGroup M]
    [Finite Γ] (χ : Γ →* M) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p Γ) (e : ℕ)
    (he : ∀ x ∈ ⁅(oPrime Γ p).subgroupOf (P : Subgroup Γ),
      (oPrime Γ p).subgroupOf (P : Subgroup Γ)⁆, x ^ (p ^ e) = 1) :
    GaugeLendingBoundedAt (cliffAGaugeSystem χ) p e := by
  intro k hk
  have hbound := oPrimeFloor_le_sylowFloor_of_exp_commutator χ P hk he
  refine ⟨sylowFloor χ p k, pPowerFloor χ p k, oPrimeFloor χ p k,
    sylowFloor χ p (k - e), pPowerFloor χ p (k - e), oPrimeFloor χ p (k - e),
    rfl, rfl, hbound.1, sylowFloor_le_pPowerFloor (χ := χ) (p := p) k,
    pPowerFloor_le_oPrimeFloor (χ := χ) (p := p) k⟩

/-- **Per-prime Abelian Compaction Wall (`[R_P, R_P] = 1 ⇒ μ = ν′ = ν`)**:
whenever the hyperfocal subgroup `R_P = (O^p(Γ)).subgroupOf P` is abelian,
`cliffAGaugeSystem χ` exhibits identically zero lending at `p`. -/
theorem cliffAGauge_zeroLending_of_abelian_hyperfocal {Γ M : Type*} [Group Γ] [CommGroup M]
    [Finite Γ] (χ : Γ →* M) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p Γ)
    [IsMulCommutative ((oPrime Γ p).subgroupOf (P : Subgroup Γ))] :
    GaugeZeroLendingAt (cliffAGaugeSystem χ) p := by
  intro k
  have heq : sylowFloor χ p k = oPrimeFloor χ p k :=
    sylowFloor_eq_oPrimeFloor_of_isMulCommutative_hyperfocal χ P k
  have h1 : sylowFloor χ p k ≤ pPowerFloor χ p k := sylowFloor_le_pPowerFloor (χ := χ) (p := p) k
  have h2 : pPowerFloor χ p k ≤ oPrimeFloor χ p k := pPowerFloor_le_oPrimeFloor (χ := χ) (p := p) k
  have hp' : pPowerFloor χ p k = sylowFloor χ p k := by omega
  refine ⟨sylowFloor χ p k, ?_⟩
  rw [gaugeShadow_cliffAGaugeSystem_inl, hp', heq]

/-- Helper: `IsMulCommutative ↥((P : Subgroup Γ) ⊓ N)` implies
`IsMulCommutative ↥(N.subgroupOf (P : Subgroup Γ))`. -/
private theorem isMulCommutative_subgroupOf_of_inf {Γ : Type*} [Group Γ]
    (P N : Subgroup Γ) [h : IsMulCommutative ↥(P ⊓ N)] :
    IsMulCommutative ↥(N.subgroupOf P) where
  is_comm := ⟨fun a b => by
    have hmul : (a.1 : Γ) * (b.1 : Γ) = (b.1 : Γ) * (a.1 : Γ) :=
      congrArg Subtype.val
        (h.is_comm.comm ⟨a.1.1, a.1.2, a.2⟩ ⟨b.1.1, b.1.2, b.2⟩)
    exact Subtype.ext (Subtype.ext hmul)⟩

/-- When `R_P = (O^p(Γ)).subgroupOf P` is abelian, the prime-power choice floor
coincides with `sylowFloor χ p k`. -/
theorem floor_prime_pow_eq_sylowFloor_of_abelian_hyperfocal {Γ M : Type*} [Group Γ] [CommGroup M]
    [Finite Γ] (χ : Γ →* M) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p Γ)
    [IsMulCommutative ((oPrime Γ p).subgroupOf (P : Subgroup Γ))] (k : ℕ) :
    floor χ (p ^ k) = sylowFloor χ p k := by
  have hle : floor χ (p ^ k) ≤ sylowFloor χ p k :=
    calc floor χ (p ^ k) ≤ pPowerFloor χ p k := floor_le_pPowerFloor (χ := χ) (p := p) k
      _ ≤ oPrimeFloor χ p k := pPowerFloor_le_oPrimeFloor (χ := χ) (p := p) k
      _ = sylowFloor χ p k := (sylowFloor_eq_oPrimeFloor_of_isMulCommutative_hyperfocal χ P k).symm
  have hge : sylowFloor χ p k ≤ floor χ (p ^ k) := by
    obtain ⟨H, hval, hidx⟩ := floor_spec (χ := χ) (p ^ k)
    have hq0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
    have hdvd : sylowFloor χ p ((p ^ k).factorization p) ∣ H.index :=
      sylowFloor_dvd_index hp.out hval
    rw [hp.out.factorization_pow, Finsupp.single_eq_same, hidx] at hdvd
    exact Nat.le_of_dvd (floor_pos (χ := χ) (p ^ k)) hdvd
  omega

/-- When every hyperfocal subgroup `P ⊓ O^p(Γ)` is abelian, `floor χ q = indexGcd χ q`
for every nonzero modulus `q`. -/
theorem floor_eq_indexGcd_of_abelian_hyperfocal {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M)
    (hab : ∀ p : ℕ, p.Prime → ∀ P : Sylow p Γ, IsMulCommutative ↥((P : Subgroup Γ) ⊓ oPrime Γ p))
    {q : ℕ} (hq : q ≠ 0) :
    floor χ q = indexGcd χ q := by
  have hC : Complemented Γ := complemented_of_isMulCommutative hab
  rw [floor_eq_prod hC hq, indexGcd]
  have hterm : ∀ p ∈ q.primeFactors,
      floor χ (p ^ q.factorization p) = sylowFloor χ p (q.factorization p) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨P⟩ := sylow_nonempty_of_finite p Γ
    have : IsMulCommutative ↥((P : Subgroup Γ) ⊓ oPrime Γ p) := hab p hprime P
    have : IsMulCommutative ↥((oPrime Γ p).subgroupOf (P : Subgroup Γ)) :=
      isMulCommutative_subgroupOf_of_inf (P : Subgroup Γ) (oPrime Γ p)
    exact floor_prime_pow_eq_sylowFloor_of_abelian_hyperfocal χ P (q.factorization p)
  rw [Finset.prod_congr rfl hterm]
  have hq_sub : ∏ p ∈ q.primeFactors, sylowFloor χ p (q.factorization p) =
      ∏ p ∈ q.primeFactors ∪ (Nat.card Γ).primeFactors, sylowFloor χ p (q.factorization p) := by
    refine Finset.prod_subset Finset.subset_union_left fun p hp hnot => ?_
    have hprime : p.Prime := by
      rcases Finset.mem_union.mp hp with hpq | hpG
      · exact Nat.prime_of_mem_primeFactors hpq
      · exact Nat.prime_of_mem_primeFactors hpG
    have hf0 : q.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨hprime, hd, hq⟩)
    rw [hf0, sylowFloor_zero hprime]
  have hG_sub : ∏ p ∈ (Nat.card Γ).primeFactors, sylowFloor χ p (q.factorization p) =
      ∏ p ∈ q.primeFactors ∪ (Nat.card Γ).primeFactors, sylowFloor χ p (q.factorization p) := by
    refine Finset.prod_subset Finset.subset_union_right fun p hp hnot => ?_
    have hprime : p.Prime := by
      rcases Finset.mem_union.mp hp with hpq | hpG
      · exact Nat.prime_of_mem_primeFactors hpq
      · exact Nat.prime_of_mem_primeFactors hpG
    have hf0 : (Nat.card Γ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨hprime, hd, (Nat.card_pos (α := Γ)).ne'⟩)
    have hdvd := sylowFloor_dvd (χ := χ) hprime (q.factorization p)
    rw [hf0, pow_zero] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  rw [hq_sub, ← hG_sub]

/-- **Global Abelian Compaction Wall**:
whenever every hyperfocal subgroup `P ⊓ O^p(Γ)` is abelian (`[R, R] = 1`),
`Complemented Γ` holds, every prime has zero Sylow lending (`μ = ν′ = ν`),
every nonzero modulus is pure gauge (`floor = indexGcd`), and every coprime pair
has zero catalysis defect (`divDefect (priceField χ) a b = 0`). -/
theorem cliffAGauge_abelian_compaction_wall {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M)
    (hab : ∀ p : ℕ, p.Prime → ∀ P : Sylow p Γ, IsMulCommutative ↥((P : Subgroup Γ) ⊓ oPrime Γ p)) :
    Complemented Γ ∧
    (∀ p : ℕ, p.Prime → GaugeZeroLendingAt (cliffAGaugeSystem χ) p) ∧
    GaugePureAt (cliffAGaugeSystem χ) ∧
    (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b → divDefect (priceField χ) a b = 0) := by
  have hC : Complemented Γ := complemented_of_isMulCommutative hab
  refine ⟨hC, ?_, ?_, ?_⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := sylow_nonempty_of_finite p Γ
    have : IsMulCommutative ↥((P : Subgroup Γ) ⊓ oPrime Γ p) := hab p hp P
    have : IsMulCommutative ↥((oPrime Γ p).subgroupOf (P : Subgroup Γ)) :=
      isMulCommutative_subgroupOf_of_inf (P : Subgroup Γ) (oPrime Γ p)
    exact cliffAGauge_zeroLending_of_abelian_hyperfocal χ P
  · intro q hq
    refine ⟨indexGcd χ q, ?_⟩
    rw [gaugeShadow_cliffAGaugeSystem_inr, floor_eq_indexGcd_of_abelian_hyperfocal χ hab hq]
  · intro a b ha hb hab'
    exact divDefect_priceField_eq_zero_of_complemented hC ha hb hab'

/-- Every abelian group `Γ` (in particular every cyclic winding group `C_N` of a
compacted single-clock cycle) obeys the full Abelian Compaction Wall. -/
theorem cliffAGauge_commGroup_wall {Γ M : Type*} [CommGroup Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) :
    Complemented Γ ∧
    (∀ p : ℕ, p.Prime → GaugeZeroLendingAt (cliffAGaugeSystem χ) p) ∧
    GaugePureAt (cliffAGaugeSystem χ) ∧
    (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b → divDefect (priceField χ) a b = 0) :=
  cliffAGauge_abelian_compaction_wall χ fun _ _ _ => inferInstance

/-- Specialization to Part 1's cyclic winding exterior `cyclicWindingGaugeSys N`. -/
theorem cyclicWindingGaugeSys_wall (N : ℕ) [NeZero N] :
    (∀ p : ℕ, p.Prime → GaugeZeroLendingAt (cyclicWindingGaugeSys N) p) ∧
    GaugePureAt (cyclicWindingGaugeSys N) :=
  let h := cliffAGauge_commGroup_wall (Pege.windingObstruction N)
  ⟨h.2.1, h.2.2.1⟩

/-! ### 3. Non-Abelian Breach #1: `TwistGamma384` (`Q₈` Twist & Zarhin `4/6/6` Partition) -/

private lemma valid_of_dvd_resolution {Γ M : Type*} [Group Γ] [CommGroup M]
    {χ : Γ →* M} {q₁ q₂ : ℕ} {H : Subgroup Γ} (hdvd : q₁ ∣ q₂) (hval : Valid χ q₂ H) :
    Valid χ q₁ H := by
  intro g hg hpow
  obtain ⟨m, rfl⟩ := hdvd
  exact hval g hg (by rw [pow_mul]; exact ⁅H, H⁆.pow_mem hpow m)

private lemma oPrimeFloor_mono {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    oPrimeFloor χ p k₁ ≤ oPrimeFloor χ p k₂ := by
  obtain ⟨H, hO, hval, hidx⟩ := oPrimeFloor_spec (χ := χ) (p := p) k₂
  rw [← hidx]
  exact oPrimeFloor_le hO (valid_of_dvd_resolution (Nat.pow_dvd_pow p hk) hval)

/-- **`TwistGamma384` global `O²`-floor is `8` for every `k ≥ 1`**:
`ker twistChi8` has index `8 = 2³` (so it contains `O²(TwistGamma384)` and is valid
at every `2^k`), while `pPowerFloor twistChi8 2 1 = 8` bounds `oPrimeFloor` below. -/
theorem twist384_oPrimeFloor_eq_eight {k : ℕ} (hk : 1 ≤ k) :
    oPrimeFloor twistChi8 2 k = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsurj : Function.Surjective twistChi8 := fun y => by
    refine ⟨⟨Multiplicative.toAdd y, 0, 0, 0, 0⟩, ?_⟩
    change Multiplicative.ofAdd (Multiplicative.toAdd y + 4 * ((0 : ZMod 2).val : ZMod 8)) = y
    simp
  have hidx : twistChi8.ker.index = 8 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
    simp
  have hPgrp : IsPGroup 2 (TwistGamma384 ⧸ twistChi8.ker) := by
    have hcard : Nat.card (TwistGamma384 ⧸ twistChi8.ker) = 2 ^ 3 := by
      change twistChi8.ker.index = 2 ^ 3
      rw [hidx]
      norm_num
    exact IsPGroup.of_card hcard
  have hO : oPrime TwistGamma384 2 ≤ twistChi8.ker := oPrime_le hPgrp
  have hval : Valid twistChi8 (2 ^ k) twistChi8.ker := fun _ hg _ => hg
  have hle : oPrimeFloor twistChi8 2 k ≤ 8 := (oPrimeFloor_le hO hval).trans_eq hidx
  have hge : 8 ≤ oPrimeFloor twistChi8 2 k :=
    calc 8 = pPowerFloor twistChi8 2 1 := twist384_pPowerFloor.symm
      _ ≤ oPrimeFloor twistChi8 2 1 := pPowerFloor_le_oPrimeFloor (χ := twistChi8) (p := 2) 1
      _ ≤ oPrimeFloor twistChi8 2 k := oPrimeFloor_mono twistChi8 hk
  omega

/-- Every commutator in `twist384P` lies in the central order-2 subgroup `Z(Q₈)`
and hence squares to `1`, so `exp(R₂′) ∣ 2` (`e = 1`). -/
theorem twist384_hyperfocal_commutator_sq :
    ∀ x ∈ ⁅(oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384),
      (oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384)⁆,
      x ^ (2 ^ 1) = 1 := by
  let Z2 : Subgroup TwistGamma384 :=
    { carrier := {g | g.k = 0 ∧ g.j = 0 ∧ g.v = 0 ∧ g.s = 0}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · change a.k + b.k = 0; simp [ha.1, hb.1]
        · change a.j + b.j = 0; simp [ha.2.1, hb.2.1]
        · change a.v + fzAct a.s b.v = 0; simp [ha.2.2.1, hb.2.2.1, fzAct_v_zero]
        · change a.s + b.s = 0; simp [ha.2.2.2, hb.2.2.2]
      one_mem' := ⟨rfl, rfl, rfl, rfl⟩
      inv_mem' := fun {a} ha => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · change -a.k = 0; simp [ha.1]
        · change -a.j = 0; simp [ha.2.1]
        · change fzAct (-a.s) (-a.v) = 0; simp [ha.2.2.1, fzAct_v_zero]
        · change -a.s = 0; simp [ha.2.2.2] }
  have hPcomm : ⁅(twist384Sylow : Subgroup TwistGamma384),
      (twist384Sylow : Subgroup TwistGamma384)⁆ ≤ Z2 := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have has : a.s = 0 := ha
    have hbs : b.s = 0 := hb
    have hmul_s : (a * b).s = 0 := by change a.s + b.s = 0; simp [has, hbs]
    have hinv_s : ∀ g : TwistGamma384, g.s = 0 → g⁻¹.s = 0 := fun g hg => by
      change -g.s = 0; simp [hg]
    have hinv_v : ∀ g : TwistGamma384, g.s = 0 → g⁻¹.v = -g.v := fun g hg => by
      change fzAct (-g.s) (-g.v) = -g.v; simp [hg, fzAct_zero]
    have hinv_k : ∀ g : TwistGamma384, g⁻¹.k = -g.k := fun _ => rfl
    have hinv_j : ∀ g : TwistGamma384, g⁻¹.j = -g.j := fun _ => rfl
    rw [commutatorElement_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((a.k + b.k) + (-a.k)) + (-b.k) = 0; ring
    · change ((a.j + b.j) + (-a.j)) + (-b.j) = 0; ring
    · change ((a.v + fzAct a.s b.v) + fzAct (a.s + b.s) (fzAct (-a.s) (-a.v))) +
          fzAct ((a.s + b.s) + (-a.s)) (fzAct (-b.s) (-b.v)) = 0
      simp [has, hbs, fzAct_zero]
    · change ((a.s + b.s) + (-a.s)) + (-b.s) = 0; simp [has, hbs]
  intro x hx
  have hxP : x.1 ∈ ⁅(twist384Sylow : Subgroup TwistGamma384),
      (twist384Sylow : Subgroup TwistGamma384)⁆ := by
    have hle : ⁅(oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384),
        (oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384)⁆.map
        (twist384Sylow : Subgroup TwistGamma384).subtype ≤
        ⁅(twist384Sylow : Subgroup TwistGamma384),
          (twist384Sylow : Subgroup TwistGamma384)⁆ := by
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono (fun _ ⟨y, _, hy⟩ => hy ▸ y.2) (fun _ ⟨y, _, hy⟩ => hy ▸ y.2)
    exact hle ⟨x, hx, rfl⟩
  have hxZ : x.1 ∈ Z2 := hPcomm hxP
  apply Subtype.ext
  change x.1 ^ 2 = 1
  rw [sq]
  apply TwistGamma384.ext
  · change x.1.k + x.1.k = 0; simp [hxZ.1]
  · change x.1.j + x.1.j = 0; simp [hxZ.2.1]
  · change x.1.v + fzAct x.1.s x.1.v = 0; simp [hxZ.2.2.1, fzAct_v_zero]
  · change x.1.z + x.1.z + carry8 x.1.k x.1.k + q8Kappa x.1.v (fzAct x.1.s x.1.v) = 0
    simp [hxZ.1, hxZ.2.2.1, fzAct_v_zero, q8Kappa_zero_left, carry8, zmod2_add_self]
  · change x.1.s + x.1.s = 0; simp [hxZ.2.2.2]

/-- The Sylow-2 hyperfocal subgroup `R₂` of `TwistGamma384` is genuinely non-abelian
(direct consequence of `μ₂(1) = 4 ≠ 8 = ν₂(1)` against the Abelian Compaction Wall). -/
theorem twist384_hyperfocal_not_commutative :
    ¬ IsMulCommutative ((oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384)) := by
  intro hcomm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq := sylowFloor_eq_oPrimeFloor_of_isMulCommutative_hyperfocal twistChi8 twist384Sylow 1
  rw [twist384_sylowFloor, twist384_oPrimeFloor_eq_eight le_rfl] at heq
  omega

/-- **Complete operational signature of `TwistGamma384` on `cliffAGaugeFace`**:
- exact shadow `(4, 8, 8)` at `(2, 1)` (pure cohomological-twist gap `4 < 8`);
- `oPrimeFloor = 8` for all `k ≥ 1`;
- tight `e = 1` ceiling (`GaugeLendingBoundedAt twist384GaugeSys 2 1`);
- violates `GaugeZeroLendingAt twist384GaugeSys 2` and passively separates from
  *every* finite group exterior with abelian Sylow-2 hyperfocal subgroup;
- carries Zarhin's `4 / 6 / 6` genus-2 theta-characteristic partition with
  degree-`≤ 2` validity law on `H¹(C₈ × C₂, F₂²)`. -/
theorem twist384_cliffA_breach :
    gaugeShadow twist384GaugeSys (.inl (2, 1)) = .inl (4, 8, 8) ∧
    (∀ k, 1 ≤ k → oPrimeFloor twistChi8 2 k = 8) ∧
    GaugeLendingBoundedAt twist384GaugeSys 2 1 ∧
    ¬ GaugeZeroLendingAt twist384GaugeSys 2 ∧
    ¬ IsMulCommutative ((oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384)) ∧
    ((Finset.univ.filter fun x : V2 × V2 =>
        zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x = zarhinVal0 0 1 0 (0 : V2 →+ ZMod 2) 0).card = 4 ∧
      (Finset.univ.filter fun x : V2 × V2 =>
        zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x = zarhinVal1 1 0 0).card = 6 ∧
      (Finset.univ.filter fun x : V2 × V2 =>
        zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x = zarhinVal2 1 0 0).card = 6) ∧
    (∀ x : V2 × V2, Valid twistChi8 2 (compSub384 x) ↔
      zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x = zarhinVal1 1 0 0) ∧
    ¬ Valid twistChi8 2 (compSub384 0) ∧
    (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (P : Sylow 2 Γ)
      [IsMulCommutative ((oPrime Γ 2).subgroupOf (P : Subgroup Γ))],
      ¬ FaceEquiv (PassiveProtocols cliffAGaugeFace) (cliffAGaugeSystem χ) twist384GaugeSys) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hshad : gaugeShadow twist384GaugeSys (.inl (2, 1)) = .inl (4, 8, 8) := by
    rw [twist384GaugeSys, gaugeShadow_cliffAGaugeSystem_inl, twist384_sylowFloor,
      twist384_pPowerFloor, twist384_oPrimeFloor_eq_eight le_rfl]
  have hnot0 : ¬ GaugeZeroLendingAt twist384GaugeSys 2 := by
    intro h0
    obtain ⟨n, hn⟩ := h0 1
    rw [hshad] at hn
    injection hn with hpair
    have h1 : (4 : ℕ) = n := congrArg Prod.fst hpair
    have h2 : (8 : ℕ) = n := congrArg (fun p => p.2.1) hpair
    omega
  refine ⟨hshad, fun _ hk => twist384_oPrimeFloor_eq_eight hk,
    cliffAGauge_lending_bounded_of_exp_commutator twistChi8 twist384Sylow 1
      twist384_hyperfocal_commutator_sq,
    hnot0, twist384_hyperfocal_not_commutative, zarhinMap_fibers_card 0 1 0 0 0,
    twist384_valid_compSub_iff, twist384_cohomological_gap.2.2.1, ?_⟩
  intro Γ M _ _ _ χ P _ heq
  exact hnot0 (gaugeZeroLendingAt_of_passiveFaceEquiv heq
    (cliffAGauge_zeroLending_of_abelian_hyperfocal χ P))

/-! ### 4. Non-Abelian Breach #2: `SL(2,3) ∘ C₁₆` Coprime Catalysis & Sylow-2 Lending Gap -/

/-- Exact Sylow-2 lending gap `(μ, ν′, ν) = (2, 4, 4)` at `(2, 2)` on `SL(2,3) ∘ C₁₆`. -/
theorem sl23_lending_at_two_two :
    sylowFloor Pege.Central.chi 2 2 = 2 ∧
    pPowerFloor Pege.Central.chi 2 2 = 4 ∧
    oPrimeFloor Pege.Central.chi 2 2 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : Pege.Central.Γ →* Multiplicative (ZMod 16) :=
    (MonoidHom.snd (Multiplicative (ZMod 3)) (Multiplicative (ZMod 16))).comp Pege.Central.chi
  have hrange_card : Nat.card φ.range = 4 := by
    let f : Fin 4 → φ.range := fun k =>
      ⟨Multiplicative.ofAdd ((4 : ZMod 16) * (k.val : ZMod 16)),
        ⟨Pege.Central.π (1, Multiplicative.ofAdd (k.val : ZMod 16)), by
          change ((Pege.Central.chi (Pege.Central.π (1, Multiplicative.ofAdd (k.val : ZMod 16)))).2) = _
          rw [Pege.Central.chi_π]
          change (Multiplicative.ofAdd (k.val : ZMod 16)) ^ 4 = _
          rw [← ofAdd_nsmul, nsmul_eq_mul]
          rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hval : (4 : ZMod 16) * (a.val : ZMod 16) = (4 : ZMod 16) * (b.val : ZMod 16) := by
          have := congrArg (fun x : φ.range => Multiplicative.toAdd x.1) hab
          simpa [f] using this
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)
      · rintro ⟨y, ⟨g, rfl⟩⟩
        obtain ⟨⟨A, b⟩, rfl⟩ := QuotientGroup.mk'_surjective (zpowers Pege.Central.c) g
        have hφ : φ (Pege.Central.π (A, b)) = Multiplicative.ofAdd ((4 : ZMod 16) * Multiplicative.toAdd b) := by
          change (Pege.Central.chi (Pege.Central.π (A, b))).2 = _
          rw [Pege.Central.chi_π]
          change b ^ 4 = _
          rw [← ofAdd_toAdd b, ← ofAdd_nsmul, nsmul_eq_mul]
          rfl
        refine ⟨⟨(Multiplicative.toAdd b).val % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
        apply Subtype.ext
        change (f ⟨(Multiplicative.toAdd b).val % 4, _⟩).1 = φ (Pege.Central.π (A, b))
        rw [hφ]
        dsimp only [f]
        apply congrArg Multiplicative.ofAdd
        generalize Multiplicative.toAdd b = z
        fin_cases z <;> decide
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
    simp
  have hker_idx : φ.ker.index = 4 := by
    rw [Subgroup.index_ker, hrange_card]
  have hPgrp : IsPGroup 2 (Pege.Central.Γ ⧸ φ.ker) := by
    have hcard : Nat.card (Pege.Central.Γ ⧸ φ.ker) = 2 ^ 2 := by
      change φ.ker.index = 2 ^ 2
      rw [hker_idx]
      norm_num
    exact IsPGroup.of_card hcard
  have hO : oPrime Pege.Central.Γ 2 ≤ φ.ker := oPrime_le hPgrp
  have hval : Valid Pege.Central.chi (2 ^ 2) φ.ker := by
    intro g hg hpow
    have hcomm_ker : ⁅φ.ker, φ.ker⁆ ≤ Pege.Central.chi.ker :=
      Subgroup.commutator_le.mpr fun a _ b _ => by
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
        rw [mul_comm (Pege.Central.chi a) (Pege.Central.chi b)]
        group
    have h1 : (Pege.Central.chi g) ^ 4 = 1 := by
      rw [← map_pow]
      exact hcomm_ker hpow
    have hfst4 : (Pege.Central.chi g).1 ^ 4 = 1 := congrArg Prod.fst h1
    have hfst3 : (Pege.Central.chi g).1 ^ 3 = 1 := by
      have : ∀ x : Multiplicative (ZMod 3), x ^ 3 = 1 := by decide
      exact this _
    have hfst : (Pege.Central.chi g).1 = 1 := by
      calc (Pege.Central.chi g).1 = (Pege.Central.chi g).1 ^ 4 * ((Pege.Central.chi g).1 ^ 3)⁻¹ := by
              rw [show (4 : ℕ) = 1 + 3 by norm_num, pow_add, pow_one, mul_inv_cancel_right]
        _ = 1 := by rw [hfst4, hfst3, inv_one, mul_one]
    have hsnd : (Pege.Central.chi g).2 = 1 := hg
    exact Prod.ext hfst hsnd
  have ho_le : oPrimeFloor Pege.Central.chi 2 2 ≤ 4 := hker_idx ▸ oPrimeFloor_le hO hval
  have hp_ge : 4 ≤ pPowerFloor Pege.Central.chi 2 2 := by
    calc 4 = floor Pege.Central.chi 4 := sl23_floor_four.symm
      _ = floor Pege.Central.chi (2 ^ 2) := rfl
      _ ≤ pPowerFloor Pege.Central.chi 2 2 := floor_le_pPowerFloor (χ := Pege.Central.chi) (p := 2) 2
  have hp_le : pPowerFloor Pege.Central.chi 2 2 ≤ oPrimeFloor Pege.Central.chi 2 2 :=
    pPowerFloor_le_oPrimeFloor (χ := Pege.Central.chi) (p := 2) 2
  exact ⟨sl23_sylowFloor_two, by omega, by omega⟩

/-- **Complete operational signature of `SL(2,3) ∘ C₁₆` on `cliffAGaugeFace`**:
- simultaneous breach of BOTH walls: Sylow-2 lending `(2, 4, 4)` at `(2, 2)` AND
  coprime catalysis `(3, 3), (4, 2), (6, 6)` at `3, 4, 12` (`divDefect = log 2 > 0`);
- every Sylow-2 hyperfocal subgroup is non-abelian;
- passively separated from every abelian-hyperfocal exterior on `cliffAGaugeFace`. -/
theorem sl23_cliffA_breach :
    gaugeShadow sl23GaugeSys (.inl (2, 2)) = .inl (2, 4, 4) ∧
    gaugeShadow sl23GaugeSys (.inr 3) = .inr (3, 3) ∧
    gaugeShadow sl23GaugeSys (.inr 4) = .inr (4, 2) ∧
    gaugeShadow sl23GaugeSys (.inr 12) = .inr (6, 6) ∧
    divDefect (priceField Pege.Central.chi) 4 3 = Real.log 2 ∧
    ¬ GaugeZeroLendingAt sl23GaugeSys 2 ∧
    ¬ GaugePureAt sl23GaugeSys ∧
    (∀ P : Sylow 2 Pege.Central.Γ,
      ¬ IsMulCommutative ((oPrime Pege.Central.Γ 2).subgroupOf (P : Subgroup Pege.Central.Γ))) ∧
    (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (P : Sylow 2 Γ)
      [IsMulCommutative ((oPrime Γ 2).subgroupOf (P : Subgroup Γ))],
      ¬ FaceEquiv (PassiveProtocols cliffAGaugeFace) (cliffAGaugeSystem χ) sl23GaugeSys) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hμ, hν', hν⟩ := sl23_lending_at_two_two
  have hshadL : gaugeShadow sl23GaugeSys (.inl (2, 2)) = .inl (2, 4, 4) := by
    rw [sl23GaugeSys, gaugeShadow_cliffAGaugeSystem_inl, hμ, hν', hν]
  have hshad3 : gaugeShadow sl23GaugeSys (.inr 3) = .inr (3, 3) := by
    rw [sl23GaugeSys, gaugeShadow_cliffAGaugeSystem_inr, sl23_floor_three, sl23_indexGcd_three]
  have hshad4 : gaugeShadow sl23GaugeSys (.inr 4) = .inr (4, 2) := by
    rw [sl23GaugeSys, gaugeShadow_cliffAGaugeSystem_inr, sl23_floor_four, sl23_indexGcd_four]
  have hshad12 : gaugeShadow sl23GaugeSys (.inr 12) = .inr (6, 6) := by
    rw [sl23GaugeSys, gaugeShadow_cliffAGaugeSystem_inr, sl23_floor_twelve, sl23_indexGcd_twelve]
  have hnot0 : ¬ GaugeZeroLendingAt sl23GaugeSys 2 := by
    intro h0
    obtain ⟨n, hn⟩ := h0 2
    rw [hshadL] at hn
    injection hn with hpair
    have h1 : (2 : ℕ) = n := congrArg Prod.fst hpair
    have h2 : (4 : ℕ) = n := congrArg (fun p => p.2.1) hpair
    omega
  have hnotPure : ¬ GaugePureAt sl23GaugeSys := by
    intro hp
    obtain ⟨n, hn⟩ := hp 4 (by norm_num)
    rw [hshad4] at hn
    injection hn with hpair
    have h1 : (4 : ℕ) = n := congrArg Prod.fst hpair
    have h2 : (2 : ℕ) = n := congrArg Prod.snd hpair
    omega
  have hnoncomm : ∀ P : Sylow 2 Pege.Central.Γ,
      ¬ IsMulCommutative ((oPrime Pege.Central.Γ 2).subgroupOf (P : Subgroup Pege.Central.Γ)) := by
    intro P hcomm
    have heq := sylowFloor_eq_oPrimeFloor_of_isMulCommutative_hyperfocal Pege.Central.chi P 2
    rw [hμ, hν] at heq
    omega
  refine ⟨hshadL, hshad3, hshad4, hshad12, sl23_divDefect, hnot0, hnotPure, hnoncomm, ?_⟩
  intro Γ M _ _ _ χ P _ heq
  exact hnot0 (gaugeZeroLendingAt_of_passiveFaceEquiv heq
    (cliffAGauge_zeroLending_of_abelian_hyperfocal χ P))

/-! ### 5. Sharp `exp(R′)` Ladder Separation: `lending = 2` on `UT₃(ℤ/9ℤ) ⋊ C₄ ∘ C₂₄₃` -/

/-- **Tightness of the `exp(R′)` ceiling (`e = 0 < e = 1 < e = 2`) on `cliffAGaugeFace`**:
`ut3GaugeSys` (`UT₃(ℤ/9ℤ) ⋊ C₄ ∘ C₂₄₃`) obeys `GaugeLendingBoundedAt _ 3 2` yet
strictly violates `GaugeLendingBoundedAt _ 3 1` (`μ₃(2) = 9 < 27 = ν₃(1)`),
separating `exp(R′) = 3²` from every group whose Sylow-3 hyperfocal commutator
has exponent dividing `3`. -/
theorem ut3_lending_two_separation :
    oPrimeFloor ut3Chi 3 1 = 27 ∧
    sylowFloor ut3Chi 3 1 = 3 ∧
    sylowFloor ut3Chi 3 2 = 9 ∧
    sylowFloor ut3Chi 3 3 = 27 ∧
    GaugeLendingBoundedAt ut3GaugeSys 3 2 ∧
    ¬ GaugeLendingBoundedAt ut3GaugeSys 3 1 ∧
    (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (P : Sylow 3 Γ),
      (∀ x ∈ ⁅(oPrime Γ 3).subgroupOf (P : Subgroup Γ),
        (oPrime Γ 3).subgroupOf (P : Subgroup Γ)⁆, x ^ 3 = 1) →
      ¬ FaceEquiv (PassiveProtocols cliffAGaugeFace) (cliffAGaugeSystem χ) ut3GaugeSys) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hν1, hμ1, hμ2, hμ3, -, hbound2⟩ := ut3_lending_eq_two
  have hG2 : GaugeLendingBoundedAt ut3GaugeSys 3 2 := by
    intro k hk
    refine ⟨sylowFloor ut3Chi 3 k, pPowerFloor ut3Chi 3 k, oPrimeFloor ut3Chi 3 k,
      sylowFloor ut3Chi 3 (k - 2), pPowerFloor ut3Chi 3 (k - 2), oPrimeFloor ut3Chi 3 (k - 2),
      rfl, rfl, (hbound2 k hk).1, sylowFloor_le_pPowerFloor (χ := ut3Chi) (p := 3) k,
      pPowerFloor_le_oPrimeFloor (χ := ut3Chi) (p := 3) k⟩
  have hnot1 : ¬ GaugeLendingBoundedAt ut3GaugeSys 3 1 := by
    intro h1
    obtain ⟨μ2, ν'2, ν2, μ1, ν'1, ν1, hs2, hs1, hle, -, -⟩ := h1 2 (by norm_num)
    rw [ut3GaugeSys, gaugeShadow_cliffAGaugeSystem_inl] at hs2 hs1
    injection hs2 with hp2
    injection hs1 with hp1
    have hμ2_eq : μ2 = 9 := (congrArg Prod.fst hp2).symm.trans hμ2
    have hν1_eq : ν1 = 27 := (congrArg (fun p => p.2.2) hp1).symm.trans hν1
    omega
  refine ⟨hν1, hμ1, hμ2, hμ3, hG2, hnot1, ?_⟩
  intro Γ M _ _ _ χ P hexp heq
  have hG1 : GaugeLendingBoundedAt (cliffAGaugeSystem χ) 3 1 :=
    cliffAGauge_lending_bounded_of_exp_commutator χ P 1 (by simpa using hexp)
  exact hnot1 (gaugeLendingBoundedAt_of_passiveFaceEquiv heq hG1)

/-! ### 6. Cayley Group-Transport Non-Aperiodicity (Positive Counterpart) -/

/-- Left-multiplication homomorphism `Γ →* transitionSubmonoid (cayleyTransportSystem χ)`. -/
def cayleyLeftHom {Γ M : Type} [Group Γ] [CommGroup M] (χ : Γ →* M) :
    Γ →* transitionSubmonoid (cayleyTransportSystem χ) where
  toFun g := ⟨stepEnd (cayleyTransportSystem χ) g, Submonoid.subset_closure ⟨g, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    funext (s : Γ)
    exact one_mul s
  map_mul' a b := by
    apply Subtype.ext
    funext (s : Γ)
    exact mul_assoc a b s

/-- **Faithful realization of `Γ` as the transition monoid of `cayleyTransportSystem χ`**:
`Γ ≃* transitionSubmonoid (cayleyTransportSystem χ)`. -/
noncomputable def cayley_transitionSubmonoid_equiv {Γ M : Type} [Group Γ] [CommGroup M]
    (χ : Γ →* M) :
    Γ ≃* transitionSubmonoid (cayleyTransportSystem χ) :=
  MulEquiv.ofBijective (cayleyLeftHom χ) <| by
    constructor
    · intro a b hab
      have h1 := congrArg (fun f : transitionSubmonoid (cayleyTransportSystem χ) => f.1 (1 : Γ)) hab
      change a * 1 = b * 1 at h1
      simpa using h1
    · rintro ⟨f, hf⟩
      induction hf using Submonoid.closure_induction with
      | mem g hg =>
        obtain ⟨a, rfl⟩ := hg
        exact ⟨a, rfl⟩
      | one =>
        exact ⟨1, map_one (cayleyLeftHom χ)⟩
      | mul f₁ f₂ _ _ ih₁ ih₂ =>
        obtain ⟨a, ha⟩ := ih₁
        obtain ⟨b, hb⟩ := ih₂
        refine ⟨a * b, ?_⟩
        rw [map_mul, ha, hb]
        rfl

/-- Every group `Γ` divides the transition monoid of its own Cayley transport `FaceSystem`. -/
theorem cayley_dividesByGroup_self {Γ M : Type} [Group Γ] [CommGroup M] (χ : Γ →* M) :
    DividesByGroup (transitionSubmonoid (cayleyTransportSystem χ)) Γ := by
  let e := cayley_transitionSubmonoid_equiv χ
  refine ⟨⊤, ⟨fun x => e.symm x.1, fun x y => map_mul e.symm x.1 y.1⟩, ?_⟩
  intro g
  exact ⟨⟨e g, trivial⟩, e.symm_apply_apply g⟩

/-- Any nontrivial group `Γ` yields a strictly non-aperiodic Cayley transport `FaceSystem`
(covering `C_N` for `N ≥ 2`, `TwistGamma384`, `SL(2,3) ∘ C₁₆`, and `UT3Mod9`). -/
theorem cayley_not_isAperiodic_of_nontrivial {Γ M : Type} [Group Γ] [CommGroup M]
    (χ : Γ →* M) [Nontrivial Γ] :
    ¬ IsAperiodic (transitionSubmonoid (cayleyTransportSystem χ)) := by
  intro hap
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  obtain ⟨k, hk⟩ := hap (cayleyLeftHom χ g).1 (cayleyLeftHom χ g).2
  have hpow : (cayleyLeftHom χ g) ^ (k + 1) = (cayleyLeftHom χ g) ^ k := Subtype.ext hk
  have hgpow : g ^ (k + 1) = g ^ k := by
    apply (cayley_transitionSubmonoid_equiv χ).injective
    change cayleyLeftHom χ (g ^ (k + 1)) = cayleyLeftHom χ (g ^ k)
    rw [map_pow, map_pow, hpow]
  rw [pow_succ'] at hgpow
  exact hg (mul_right_cancel (hgpow.trans (one_mul (g ^ k)).symm))

/-! ### 7. Character-Only Blindness Controls and Directional Wall Control -/

/-- Character-only Cayley transport factors completely through the abelian accumulator
`cayleyAbelianAccum χ` via `rel s x := χ s = x`. -/
theorem cayley_fullFaceEquiv_abelianAccum {Γ M : Type} [Group Γ] [CommGroup M] (χ : Γ →* M) :
    FullFaceEquiv (cayleyTransportSystem χ) (cayleyAbelianAccum χ) :=
  faceEquiv_of_bisim
    { rel := fun (s : Γ) (x : M) => χ s = x
      init_rel := map_one χ
      shadow_eq := fun {s x} h g => by
        let s' : Γ := s; let x' : M := x; let g' : Γ := g
        change χ (g' * s') = χ g' * x'
        rw [map_mul]; exact congrArg (χ g' * ·) h
      step_rel := fun {s x} h g => by
        let s' : Γ := s; let x' : M := x; let g' : Γ := g
        change χ (g' * s') = χ g' * x'
        rw [map_mul]; exact congrArg (χ g' * ·) h }

/-- With trivial character `1`, even a nontrivial Cayley system is `FullFaceEquiv` to
the constant 1-state system `cayleyConstSystem`. -/
theorem cayley_trivial_char_equiv_const (Γ M : Type) [Group Γ] [CommGroup M] :
    FullFaceEquiv (cayleyTransportSystem (1 : Γ →* M)) (cayleyConstSystem Γ M) :=
  faceEquiv_of_bisim
    { rel := fun _ _ => True
      init_rel := trivial
      shadow_eq := fun _ _ => rfl
      step_rel := fun _ _ => trivial }

/-- Character-only marked transport factors completely through `abelianAccumSystem`. -/
theorem markedCharOnly_fullFaceEquiv_abelianAccum {L A Γ : Type} [Group Γ] [CommGroup A]
    (gen : L → Γ) (χ : Γ →* A) :
    FullFaceEquiv (markedCharOnlySystem gen χ) (abelianAccumSystem gen χ) :=
  faceEquiv_of_bisim
    { rel := fun (s : Γ) (x : A) => χ s = x
      init_rel := map_one χ
      shadow_eq := fun {s x} h l => by
        let s' : Γ := s; let x' : A := x; let l' : L := l
        change χ (s' * gen l') = x' * χ (gen l')
        rw [map_mul]; exact congrArg (· * χ (gen l')) h
      step_rel := fun {s x} h l => by
        let s' : Γ := s; let x' : A := x; let l' : L := l
        change χ (s' * gen l') = x' * χ (gen l')
        rw [map_mul]; exact congrArg (· * χ (gen l')) h }

/-- **Common-alphabet character-only price counterexample**:
labeling by `TwistGamma384` itself, acting by `id` on `TwistGamma384` (with `twistChi8`)
and by `twistChi8` on `C₈ = Multiplicative (ZMod 8)` (with `id` character), both markings
generate their groups and are `FullFaceEquiv` on `markedCharOnlyFace`, yet `C₈` has zero
Sylow-2 lending while `TwistGamma384` returns `(4, 8, 8)` at `(2, 1)`. -/
theorem charOnly_twist384_vs_c8_control :
    Subgroup.closure (Set.range (id : TwistGamma384 → TwistGamma384)) = ⊤ ∧
    Subgroup.closure (Set.range (twistChi8 : TwistGamma384 → Multiplicative (ZMod 8))) = ⊤ ∧
    FullFaceEquiv
      (markedCharOnlySystem (id : TwistGamma384 → TwistGamma384) twistChi8)
      (markedCharOnlySystem (fun g : TwistGamma384 => twistChi8 g)
        (MonoidHom.id (Multiplicative (ZMod 8)))) ∧
    GaugeZeroLendingAt (cliffAGaugeSystem (MonoidHom.id (Multiplicative (ZMod 8)))) 2 ∧
    gaugeShadow twist384GaugeSys (.inl (2, 1)) = .inl (4, 8, 8) ∧
    ¬ GaugeZeroLendingAt twist384GaugeSys 2 := by
  have hgen1 : Subgroup.closure (Set.range (id : TwistGamma384 → TwistGamma384)) = ⊤ := by
    rw [Set.range_id, Subgroup.closure_univ]
  have hsurj : Function.Surjective twistChi8 := fun y => by
    refine ⟨⟨Multiplicative.toAdd y, 0, 0, 0, 0⟩, ?_⟩
    change Multiplicative.ofAdd (Multiplicative.toAdd y + 4 * ((0 : ZMod 2).val : ZMod 8)) = y
    simp
  have hgen2 : Subgroup.closure (Set.range (twistChi8 : TwistGamma384 → Multiplicative (ZMod 8))) = ⊤ := by
    rw [hsurj.range_eq, Subgroup.closure_univ]
  have heq : FullFaceEquiv
      (markedCharOnlySystem (id : TwistGamma384 → TwistGamma384) twistChi8)
      (markedCharOnlySystem (fun g : TwistGamma384 => twistChi8 g)
        (MonoidHom.id (Multiplicative (ZMod 8)))) :=
    faceEquiv_of_bisim
      { rel := fun (s : TwistGamma384) (x : Multiplicative (ZMod 8)) => twistChi8 s = x
        init_rel := map_one twistChi8
        shadow_eq := fun {s x} h g => by
          let s' : TwistGamma384 := s
          let x' : Multiplicative (ZMod 8) := x
          let g' : TwistGamma384 := g
          change twistChi8 (s' * g') = x' * twistChi8 g'
          rw [map_mul]; exact congrArg (· * twistChi8 g') h
        step_rel := fun {s x} h g => by
          let s' : TwistGamma384 := s
          let x' : Multiplicative (ZMod 8) := x
          let g' : TwistGamma384 := g
          change twistChi8 (s' * g') = x' * twistChi8 g'
          rw [map_mul]; exact congrArg (· * twistChi8 g') h }
  have hc8 : GaugeZeroLendingAt (cliffAGaugeSystem (MonoidHom.id (Multiplicative (ZMod 8)))) 2 :=
    (cliffAGauge_commGroup_wall (MonoidHom.id (Multiplicative (ZMod 8)))).2.1 2 Nat.prime_two
  exact ⟨hgen1, hgen2, heq, hc8, twist384_cliffA_breach.1, twist384_cliffA_breach.2.2.2.1⟩

/-- **Directional-implication control**: even on `TwistGamma384` (where `R₂` is non-abelian),
the trivial character `1` admits the entire group `⊤` as valid at every modulus, so zero
lending `(1, 1, 1)` and pure gauge `(1, 1)` hold everywhere. -/
theorem twist384_trivial_char_zero_lending :
    ¬ IsMulCommutative ((oPrime TwistGamma384 2).subgroupOf (twist384Sylow : Subgroup TwistGamma384)) ∧
    (∀ q : ℕ, Valid (1 : TwistGamma384 →* Multiplicative (ZMod 8)) q ⊤) ∧
    (∀ (p k : ℕ), p.Prime →
      gaugeShadow (cliffAGaugeSystem (1 : TwistGamma384 →* Multiplicative (ZMod 8))) (.inl (p, k)) =
        .inl (1, 1, 1)) ∧
    GaugeZeroLendingAt (cliffAGaugeSystem (1 : TwistGamma384 →* Multiplicative (ZMod 8))) 2 ∧
    GaugePureAt (cliffAGaugeSystem (1 : TwistGamma384 →* Multiplicative (ZMod 8))) := by
  let χ0 : TwistGamma384 →* Multiplicative (ZMod 8) := 1
  have hval : ∀ q : ℕ, Valid χ0 q ⊤ := fun _ _ _ _ => rfl
  have hfl : ∀ q : ℕ, floor χ0 q = 1 := fun q => by
    have hle : floor χ0 q ≤ (⊤ : Subgroup TwistGamma384).index := floor_le (hval q)
    rw [Subgroup.index_top] at hle
    have hpos := floor_pos (χ := χ0) q
    omega
  have htri : ∀ (p k : ℕ), p.Prime →
      sylowFloor χ0 p k = 1 ∧ pPowerFloor χ0 p k = 1 ∧ oPrimeFloor χ0 p k = 1 := by
    intro p k hp
    have : Fact p.Prime := ⟨hp⟩
    have ho_le : oPrimeFloor χ0 p k ≤ 1 := by
      have := oPrimeFloor_le (χ := χ0) (p := p) (k := k) le_top (hval (p ^ k))
      rwa [Subgroup.index_top] at this
    have hμ_le : sylowFloor χ0 p k ≤ pPowerFloor χ0 p k := sylowFloor_le_pPowerFloor k
    have hν'_le : pPowerFloor χ0 p k ≤ oPrimeFloor χ0 p k := pPowerFloor_le_oPrimeFloor k
    have hμ_pos : 0 < sylowFloor χ0 p k := by
      obtain ⟨P, Q, _, -, hidx⟩ := sylowFloor_spec (χ := χ0) (p := p) k
      rw [← hidx, Subgroup.relIndex]
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    omega
  refine ⟨twist384_hyperfocal_not_commutative, hval, ?_, ?_, ?_⟩
  · intro p k hp
    obtain ⟨h1, h2, h3⟩ := htri p k hp
    rw [gaugeShadow_cliffAGaugeSystem_inl, h1, h2, h3]
  · intro k
    obtain ⟨h1, h2, h3⟩ := htri 2 k Nat.prime_two
    exact ⟨1, by rw [gaugeShadow_cliffAGaugeSystem_inl, h1, h2, h3]⟩
  · intro q hq
    have hg : indexGcd χ0 q = 1 := by
      have hle := indexGcd_le_floor (χ := χ0) hq
      have hpos := indexGcd_pos (χ := χ0) q
      rw [hfl q] at hle
      omega
    exact ⟨1, by rw [gaugeShadow_cliffAGaugeSystem_inr, hfl q, hg]⟩

/-! ### 8. Finite Word Clocks and Transport Rigidity (`transportFace L A`) -/

/-- `wordClock` coincides definitionally with `Synora.Feedback.clock`. -/
theorem wordClock_eq_feedback_clock {F : Face} (q : ℕ → F.Q) (n : ℕ) :
    wordClock q n = Synora.Feedback.clock q n :=
  rfl

theorem stepWord_append {F : Face} (U : FaceSystem F) (u v : List F.Q) (s : U.State) :
    stepWord U (u ++ v) s = stepWord U v (stepWord U u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons q qs ih => exact ih (U.step s q).1

theorem walk_getD_eq_stepWord {F : Face} (U : FaceSystem F) (l₀ : F.Q) (w : List F.Q) :
    ∀ i, i ≤ w.length →
      Synora.Feedback.walk U (fun j => w.getD j l₀) i = stepWord U (w.take i) U.init := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [Synora.Feedback.walk, ih (by omega), List.take_add_one, stepWord_append]
    have hget : w[i]? = some (w.getD i l₀) := by
      rw [List.getD_eq_getElem?_getD]
      have hlt : i < w.length := by omega
      simp [List.getElem?_eq_getElem hlt]
    rw [hget]
    rfl

/-- Running `testWordClock l₀ w` for `w.length` ticks reads the shadow of `U` at
`stepWord U w U.init` on pulse `l₀`. -/
theorem wordTestShadow_eq_stepWord {L A : Type} (U : FaceSystem (transportFace L A))
    (l₀ : L) (w : List L) :
    wordTestShadow U l₀ w = (U.step (stepWord U w U.init) l₀).2 := by
  let w' : List (transportFace L A).Q := w
  let l₀' : (transportFace L A).Q := l₀
  change (transcript (Synora.Feedback.clock (fun i => w'.getD i l₀') w'.length) U w'.length).2 =
    (U.step (stepWord U w' U.init) l₀').2
  rw [Synora.Feedback.clock_output,
    walk_getD_eq_stepWord U l₀' w' w'.length (Nat.le_refl _), List.take_length]
  have hget : w'.getD w'.length l₀' = l₀' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _), Option.getD_none]
  rw [hget]

theorem stepWord_markedTransport {L A Γ : Type} [Group Γ] [CommGroup A]
    (gen : L → Γ) (χ : Γ →* A) (w : List L) (s : Γ) :
    stepWord (markedTransportSystem gen χ) w s = s * wordProd gen w := by
  induction w generalizing s with
  | nil =>
    change s = s * 1
    exact (mul_one s).symm
  | cons l ls ih =>
    change stepWord (markedTransportSystem gen χ) ls (s * gen l) = s * (gen l * wordProd gen ls)
    rw [ih, mul_assoc]

theorem wordTestShadow_markedTransport {L A Γ : Type} [Group Γ] [CommGroup A]
    (gen : L → Γ) (χ : Γ →* A) (l₀ : L) (w : List L) :
    wordTestShadow (markedTransportSystem gen χ) l₀ w =
      (by classical exact decide (wordProd gen w = 1), χ (wordProd gen w)) := by
  rw [wordTestShadow_eq_stepWord]
  have hst : stepWord (markedTransportSystem gen χ) w (markedTransportSystem gen χ).init =
      wordProd gen w := by
    have h := stepWord_markedTransport gen χ w 1
    simpa [markedTransportSystem] using h
  rw [hst]
  rfl

theorem wordProd_append {L Γ : Type} [Monoid Γ] (gen : L → Γ) (u v : List L) :
    wordProd gen (u ++ v) = wordProd gen u * wordProd gen v := by
  simp [wordProd]

theorem wordProd_replicate_flatten {L Γ : Type} [Monoid Γ] (gen : L → Γ) (n : ℕ) (w : List L) :
    wordProd gen (List.replicate n w).flatten = (wordProd gen w) ^ n := by
  induction n with
  | zero => simp [wordProd]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, wordProd_append, ih, pow_succ']

/-- In any finite group `Γ` generated by `Set.range gen`, every element is a positive
word product `wordProd gen w` (using `g⁻¹ = g ^ (orderOf g - 1)`). -/
theorem exists_wordProd_eq_of_closure_top {L Γ : Type} [Group Γ] [Finite Γ]
    (gen : L → Γ) (hgen : Subgroup.closure (Set.range gen) = ⊤) (g : Γ) :
    ∃ w : List L, wordProd gen w = g := by
  have hg : g ∈ Subgroup.closure (Set.range gen) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨[l], by simp [wordProd]⟩
  | one =>
    exact ⟨[], by simp [wordProd]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨wx, rfl⟩ := ihx
    obtain ⟨wy, rfl⟩ := ihy
    exact ⟨wx ++ wy, wordProd_append gen wx wy⟩
  | inv x _ ihx =>
    obtain ⟨wx, rfl⟩ := ihx
    have hpos : 0 < orderOf (wordProd gen wx) := orderOf_pos (wordProd gen wx)
    refine ⟨(List.replicate (orderOf (wordProd gen wx) - 1) wx).flatten, ?_⟩
    rw [wordProd_replicate_flatten]
    have hpow : (wordProd gen wx) ^ (orderOf (wordProd gen wx) - 1) * wordProd gen wx = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    exact eq_inv_of_mul_eq_one_left hpow

/-- **Transport Rigidity Theorem on `transportFace L A`**:
for finite generated groups `(Γ₁, gen₁, χ₁)` and `(Γ₂, gen₂, χ₂)` over a nonempty
label alphabet `L`, full operational equivalence on `transportFace L A` is equivalent
to a label- and character-preserving group isomorphism `e : Γ₁ ≃* Γ₂`. -/
theorem markedTransport_fullFaceEquiv_iff_iso {L A Γ₁ Γ₂ : Type} [Nonempty L]
    [Group Γ₁] [Finite Γ₁] [Group Γ₂] [Finite Γ₂] [CommGroup A]
    (gen₁ : L → Γ₁) (χ₁ : Γ₁ →* A) (hgen₁ : Subgroup.closure (Set.range gen₁) = ⊤)
    (gen₂ : L → Γ₂) (χ₂ : Γ₂ →* A) (hgen₂ : Subgroup.closure (Set.range gen₂) = ⊤) :
    FullFaceEquiv (markedTransportSystem gen₁ χ₁) (markedTransportSystem gen₂ χ₂) ↔
      ∃ e : Γ₁ ≃* Γ₂, (∀ l : L, e (gen₁ l) = gen₂ l) ∧ (∀ g : Γ₁, χ₂ (e g) = χ₁ g) := by
  constructor
  · intro heq
    obtain ⟨l₀⟩ := ‹Nonempty L›
    have htest : ∀ w : List L,
        (wordProd gen₁ w = 1 ↔ wordProd gen₂ w = 1) ∧
        χ₁ (wordProd gen₁ w) = χ₂ (wordProd gen₂ w) := by
      intro w
      have hsh : wordTestShadow (markedTransportSystem gen₁ χ₁) l₀ w =
          wordTestShadow (markedTransportSystem gen₂ χ₂) l₀ w :=
        congrArg Prod.snd (heq _ (testWordClock l₀ w) trivial w.length)
      rw [wordTestShadow_markedTransport, wordTestShadow_markedTransport] at hsh
      have h1 := congrArg Prod.fst hsh
      have h2 := congrArg Prod.snd hsh
      exact ⟨by
        classical
        simpa [decide_eq_decide] using h1, h2⟩
    have hword_iff : ∀ u v : List L, wordProd gen₁ u = wordProd gen₁ v ↔ wordProd gen₂ u = wordProd gen₂ v := by
      intro u v
      obtain ⟨c, hc⟩ := exists_wordProd_eq_of_closure_top gen₁ hgen₁ (wordProd gen₁ v)⁻¹
      have hv1 : wordProd gen₁ (v ++ c) = 1 := by rw [wordProd_append, hc, mul_inv_cancel]
      have hv2 : wordProd gen₂ (v ++ c) = 1 := (htest (v ++ c)).1.mp hv1
      have hc2 : wordProd gen₂ c = (wordProd gen₂ v)⁻¹ := by
        rw [wordProd_append] at hv2
        exact eq_inv_of_mul_eq_one_right hv2
      have huc := (htest (u ++ c)).1
      rw [wordProd_append, wordProd_append, hc, hc2, mul_inv_eq_one, mul_inv_eq_one] at huc
      exact huc
    let pickWord₁ : Γ₁ → List L := fun g =>
      Classical.choose (exists_wordProd_eq_of_closure_top gen₁ hgen₁ g)
    have hpick₁ : ∀ g : Γ₁, wordProd gen₁ (pickWord₁ g) = g := fun g =>
      Classical.choose_spec (exists_wordProd_eq_of_closure_top gen₁ hgen₁ g)
    let toFun : Γ₁ → Γ₂ := fun g => wordProd gen₂ (pickWord₁ g)
    have htoFun_word : ∀ w : List L, toFun (wordProd gen₁ w) = wordProd gen₂ w := fun w =>
      (hword_iff _ _).mp (hpick₁ (wordProd gen₁ w))
    have hhom : ∀ x y : Γ₁, toFun (x * y) = toFun x * toFun y := by
      intro x y
      obtain ⟨wx, rfl⟩ := exists_wordProd_eq_of_closure_top gen₁ hgen₁ x
      obtain ⟨wy, rfl⟩ := exists_wordProd_eq_of_closure_top gen₁ hgen₁ y
      rw [← wordProd_append, htoFun_word, htoFun_word, htoFun_word, wordProd_append]
    let φ : Γ₁ →* Γ₂ :=
      { toFun := toFun
        map_one' := by
          have := htoFun_word []
          simpa [wordProd] using this
        map_mul' := hhom }
    have hinj : Function.Injective φ := by
      intro x y hxy
      obtain ⟨wx, rfl⟩ := exists_wordProd_eq_of_closure_top gen₁ hgen₁ x
      obtain ⟨wy, rfl⟩ := exists_wordProd_eq_of_closure_top gen₁ hgen₁ y
      have h2 : wordProd gen₂ wx = wordProd gen₂ wy := by
        simpa [φ, htoFun_word] using hxy
      exact (hword_iff wx wy).mpr h2
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨w, rfl⟩ := exists_wordProd_eq_of_closure_top gen₂ hgen₂ y
      exact ⟨wordProd gen₁ w, htoFun_word w⟩
    refine ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, ?_, ?_⟩
    · intro l
      change toFun (gen₁ l) = gen₂ l
      have := htoFun_word [l]
      simpa [wordProd] using this
    · intro g
      obtain ⟨w, rfl⟩ := exists_wordProd_eq_of_closure_top gen₁ hgen₁ g
      change χ₂ (toFun (wordProd gen₁ w)) = χ₁ (wordProd gen₁ w)
      rw [htoFun_word]
      exact (htest w).2.symm
  · rintro ⟨e, hgen, hχ⟩
    refine faceEquiv_of_bisim
      { rel := fun (s₁ : Γ₁) (s₂ : Γ₂) => e s₁ = s₂
        init_rel := map_one e
        shadow_eq := fun {s₁ s₂} h _ => by
          let a₁ : Γ₁ := s₁; let a₂ : Γ₂ := s₂
          have ha : e a₁ = a₂ := h
          change (by classical exact decide (a₁ = 1), χ₁ a₁) =
            (by classical exact decide (a₂ = 1), χ₂ a₂)
          refine Prod.ext ?_ ?_
          · classical
            simp only [decide_eq_decide]
            constructor
            · rintro rfl; rw [← ha, map_one]
            · intro h2; exact e.injective (ha.trans (h2.trans (map_one e).symm))
          · rw [← ha, hχ a₁]
        step_rel := fun {s₁ s₂} h l => by
          let a₁ : Γ₁ := s₁; let a₂ : Γ₂ := s₂; let l' : L := l
          have ha : e a₁ = a₂ := h
          change e (a₁ * gen₁ l') = a₂ * gen₂ l'
          rw [map_mul, ha, hgen l'] }

/-! ### 9. Presentation-Independent Pege Price Invariance -/

private lemma valid_map_mulEquiv_iff {Γ₁ Γ₂ M : Type*} [Group Γ₁] [Group Γ₂] [CommGroup M]
    (e : Γ₁ ≃* Γ₂) {χ₁ : Γ₁ →* M} {χ₂ : Γ₂ →* M} (hχ : ∀ g, χ₂ (e g) = χ₁ g)
    (q : ℕ) (H : Subgroup Γ₁) :
    Valid χ₂ q (H.map e.toMonoidHom) ↔ Valid χ₁ q H := by
  have hcomm : ⁅H.map e.toMonoidHom, H.map e.toMonoidHom⁆ = ⁅H, H⁆.map e.toMonoidHom :=
    (Subgroup.map_commutator H H e.toMonoidHom).symm
  constructor
  · intro h2 g hg hpow
    rw [← hχ g]
    apply h2 (e g) ⟨g, hg, rfl⟩
    rw [hcomm, ← map_pow]
    exact ⟨g ^ q, hpow, rfl⟩
  · intro h1 y hy hpow
    obtain ⟨g, hg, rfl⟩ := hy
    change χ₂ (e g) = 1
    rw [hχ g]
    apply h1 g hg
    rw [hcomm, ← map_pow] at hpow
    obtain ⟨z, hz, hz_eq⟩ := hpow
    exact (e.injective hz_eq) ▸ hz

private lemma oPrime_map_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) (p : ℕ) :
    (oPrime Γ₁ p).map e.toMonoidHom = oPrime Γ₂ p := by
  apply le_antisymm
  · exact map_oPrime_le e.toMonoidHom p
  · have h := map_oPrime_le e.symm.toMonoidHom p
    intro y hy
    have hy' : e.symm y ∈ oPrime Γ₁ p := h ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hy', e.apply_symm_apply y⟩

private lemma index_map_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) (H : Subgroup Γ₁) :
    (H.map e.toMonoidHom).index = H.index := by
  rw [Subgroup.index, Subgroup.index]
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := Quotient.map' e fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        refine ⟨a⁻¹ * b, hab, ?_⟩
        simp [map_mul, map_inv]
      invFun := Quotient.map' e.symm fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        obtain ⟨x, hx, hx_eq⟩ := hab
        have h : (e.symm a)⁻¹ * e.symm b = x := by
          apply e.injective
          rw [map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]
          exact hx_eq.symm
        rw [h]
        exact hx
      left_inv := fun x => Quotient.inductionOn' x fun a => by
        change Quotient.mk'' (e.symm (e a)) = Quotient.mk'' a
        rw [e.symm_apply_apply]
      right_inv := fun y => Quotient.inductionOn' y fun b => by
        change Quotient.mk'' (e (e.symm b)) = Quotient.mk'' b
        rw [e.apply_symm_apply] }

private lemma relIndex_map_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) (Q P : Subgroup Γ₁) (hQP : Q ≤ P) :
    (Q.map e.toMonoidHom).relIndex (P.map e.toMonoidHom) = Q.relIndex P := by
  let eP : P ≃* P.map e.toMonoidHom := P.equivMapOfInjective e.toMonoidHom e.injective
  have hsub : (Q.subgroupOf P).map eP.toMonoidHom =
      (Q.map e.toMonoidHom).subgroupOf (P.map e.toMonoidHom) := by
    ext ⟨y, hyP⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨⟨x, hxP⟩, hxQ, hxy⟩
      refine ⟨x, hxQ, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hxQ, rfl⟩
      exact ⟨⟨x, hQP hxQ⟩, hxQ, rfl⟩
  rw [Subgroup.relIndex, Subgroup.relIndex, ← hsub]
  exact index_map_mulEquiv eP (Q.subgroupOf P)

private def mapSylowMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {p : ℕ}
    (f : G₁ ≃* G₂) (P : Sylow p G₁) : Sylow p G₂ where
  toSubgroup := (P : Subgroup G₁).map f.toMonoidHom
  maximal_isPGroup :=
    ⟨P.isPGroup.map f.toMonoidHom, fun Q hQ hle => by
      have hP_le : (P : Subgroup G₁) ≤ Q.map f.symm.toMonoidHom := by
        intro x hx
        refine ⟨f x, hle ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩
      have hQ_le : Q.map f.symm.toMonoidHom ≤ (P : Subgroup G₁) :=
        P.maximal_isPGroup.2 (hQ.map f.symm.toMonoidHom) hP_le
      intro y hy
      exact ⟨f.symm y, hQ_le ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩⟩

private lemma sylowSet_sub_of_mulEquiv {G₁ G₂ M : Type*} [Group G₁] [Group G₂] [CommGroup M]
    (f : G₁ ≃* G₂) {ψ₁ : G₁ →* M} {ψ₂ : G₂ →* M} (hψ : ∀ g, ψ₂ (f g) = ψ₁ g) (p k : ℕ) :
    {n | ∃ (P : Sylow p G₁) (Q : Subgroup G₁), Q ≤ P ∧ Valid ψ₁ (p ^ k) Q ∧ Q.relIndex P = n} ⊆
    {n | ∃ (P : Sylow p G₂) (Q : Subgroup G₂), Q ≤ P ∧ Valid ψ₂ (p ^ k) Q ∧ Q.relIndex P = n} := by
  rintro n ⟨P, Q, hQP, hval, hidx⟩
  refine ⟨mapSylowMulEquiv f P, Q.map f.toMonoidHom, Subgroup.map_mono hQP,
    (valid_map_mulEquiv_iff f hψ (p ^ k) Q).mpr hval, ?_⟩
  rw [← hidx]
  exact relIndex_map_mulEquiv f Q (P : Subgroup G₁) hQP

private lemma pPowerSet_sub_of_mulEquiv {G₁ G₂ M : Type*} [Group G₁] [Group G₂] [CommGroup M]
    (f : G₁ ≃* G₂) {ψ₁ : G₁ →* M} {ψ₂ : G₂ →* M} (hψ : ∀ g, ψ₂ (f g) = ψ₁ g) (p k : ℕ) :
    {n | ∃ H : Subgroup G₁, Valid ψ₁ (p ^ k) H ∧ (∃ m, H.index = p ^ m) ∧ H.index = n} ⊆
    {n | ∃ H : Subgroup G₂, Valid ψ₂ (p ^ k) H ∧ (∃ m, H.index = p ^ m) ∧ H.index = n} := by
  rintro n ⟨H, hval, ⟨m, hm⟩, hidx⟩
  refine ⟨H.map f.toMonoidHom, (valid_map_mulEquiv_iff f hψ (p ^ k) H).mpr hval,
    ⟨m, (index_map_mulEquiv f H).trans hm⟩, (index_map_mulEquiv f H).trans hidx⟩

private lemma oPrimeSet_sub_of_mulEquiv {G₁ G₂ M : Type*} [Group G₁] [Group G₂] [CommGroup M]
    (f : G₁ ≃* G₂) {ψ₁ : G₁ →* M} {ψ₂ : G₂ →* M} (hψ : ∀ g, ψ₂ (f g) = ψ₁ g) (p k : ℕ) :
    {n | ∃ H : Subgroup G₁, oPrime G₁ p ≤ H ∧ Valid ψ₁ (p ^ k) H ∧ H.index = n} ⊆
    {n | ∃ H : Subgroup G₂, oPrime G₂ p ≤ H ∧ Valid ψ₂ (p ^ k) H ∧ H.index = n} := by
  rintro n ⟨H, hO, hval, hidx⟩
  refine ⟨H.map f.toMonoidHom, oPrime_map_mulEquiv f p ▸ Subgroup.map_mono hO,
    (valid_map_mulEquiv_iff f hψ (p ^ k) H).mpr hval, (index_map_mulEquiv f H).trans hidx⟩

private lemma floorSet_sub_of_mulEquiv {G₁ G₂ M : Type*} [Group G₁] [Group G₂] [CommGroup M]
    (f : G₁ ≃* G₂) {ψ₁ : G₁ →* M} {ψ₂ : G₂ →* M} (hψ : ∀ g, ψ₂ (f g) = ψ₁ g) (q : ℕ) :
    {n | ∃ H : Subgroup G₁, Valid ψ₁ q H ∧ H.index = n} ⊆
    {n | ∃ H : Subgroup G₂, Valid ψ₂ q H ∧ H.index = n} := by
  rintro n ⟨H, hval, hidx⟩
  refine ⟨H.map f.toMonoidHom, (valid_map_mulEquiv_iff f hψ q H).mpr hval,
    (index_map_mulEquiv f H).trans hidx⟩

/-- **Isomorphism invariance of all Pege prices**:
a character-preserving group isomorphism `e : Γ₁ ≃* Γ₂` preserves `sylowFloor`,
`pPowerFloor`, `oPrimeFloor`, `floor`, `indexGcd`, and `divDefect (priceField)` identically. -/
theorem pege_invariants_of_mulEquiv {Γ₁ Γ₂ M : Type*} [Group Γ₁] [Finite Γ₁]
    [Group Γ₂] [Finite Γ₂] [CommGroup M]
    (e : Γ₁ ≃* Γ₂) {χ₁ : Γ₁ →* M} {χ₂ : Γ₂ →* M} (hχ : ∀ g, χ₂ (e g) = χ₁ g) :
    (∀ p k, sylowFloor χ₁ p k = sylowFloor χ₂ p k) ∧
    (∀ p k, pPowerFloor χ₁ p k = pPowerFloor χ₂ p k) ∧
    (∀ p k, oPrimeFloor χ₁ p k = oPrimeFloor χ₂ p k) ∧
    (∀ q, floor χ₁ q = floor χ₂ q) ∧
    (∀ q, indexGcd χ₁ q = indexGcd χ₂ q) ∧
    (∀ a b, divDefect (priceField χ₁) a b = divDefect (priceField χ₂) a b) := by
  have hχ_symm : ∀ g, χ₁ (e.symm g) = χ₂ g := fun g => by
    rw [← hχ (e.symm g), e.apply_symm_apply]
  have hsylow : ∀ p k, sylowFloor χ₁ p k = sylowFloor χ₂ p k := fun p k => by
    unfold sylowFloor
    congr 1
    exact Set.Subset.antisymm (sylowSet_sub_of_mulEquiv e hχ p k)
      (sylowSet_sub_of_mulEquiv e.symm hχ_symm p k)
  have hpp : ∀ p k, pPowerFloor χ₁ p k = pPowerFloor χ₂ p k := fun p k => by
    unfold pPowerFloor
    congr 1
    exact Set.Subset.antisymm (pPowerSet_sub_of_mulEquiv e hχ p k)
      (pPowerSet_sub_of_mulEquiv e.symm hχ_symm p k)
  have ho : ∀ p k, oPrimeFloor χ₁ p k = oPrimeFloor χ₂ p k := fun p k => by
    unfold oPrimeFloor
    congr 1
    exact Set.Subset.antisymm (oPrimeSet_sub_of_mulEquiv e hχ p k)
      (oPrimeSet_sub_of_mulEquiv e.symm hχ_symm p k)
  have hfl : ∀ q, floor χ₁ q = floor χ₂ q := fun q => by
    unfold floor
    congr 1
    exact Set.Subset.antisymm (floorSet_sub_of_mulEquiv e hχ q)
      (floorSet_sub_of_mulEquiv e.symm hχ_symm q)
  have hgcd : ∀ q, indexGcd χ₁ q = indexGcd χ₂ q := fun q => by
    unfold indexGcd
    rw [Nat.card_congr e.toEquiv]
    exact Finset.prod_congr rfl fun p _ => hsylow p (q.factorization p)
  have hdef : ∀ a b, divDefect (priceField χ₁) a b = divDefect (priceField χ₂) a b := fun a b => by
    simp only [divDefect, priceField, hfl]
  exact ⟨hsylow, hpp, ho, hfl, hgcd, hdef⟩

/-- **Presentation-independent price invariance on `transportFace L A`**:
any two finite generated marked transports that are `FullFaceEquiv` on `transportFace L A`
have identical `(μ, ν′, ν)` at every `(p, k)`, identical `(floor, indexGcd)` at every `q`,
identical `divDefect (priceField)` at every `(a, b)`, and `FullFaceEquiv` gauge summaries
on `cliffAGaugeFace`. -/
theorem markedTransport_fullFaceEquiv_prices_eq {L A Γ₁ Γ₂ : Type} [Nonempty L]
    [Group Γ₁] [Finite Γ₁] [Group Γ₂] [Finite Γ₂] [CommGroup A]
    (gen₁ : L → Γ₁) (χ₁ : Γ₁ →* A) (hgen₁ : Subgroup.closure (Set.range gen₁) = ⊤)
    (gen₂ : L → Γ₂) (χ₂ : Γ₂ →* A) (hgen₂ : Subgroup.closure (Set.range gen₂) = ⊤)
    (heq : FullFaceEquiv (markedTransportSystem gen₁ χ₁) (markedTransportSystem gen₂ χ₂)) :
    (∀ p k, sylowFloor χ₁ p k = sylowFloor χ₂ p k) ∧
    (∀ p k, pPowerFloor χ₁ p k = pPowerFloor χ₂ p k) ∧
    (∀ p k, oPrimeFloor χ₁ p k = oPrimeFloor χ₂ p k) ∧
    (∀ q, floor χ₁ q = floor χ₂ q) ∧
    (∀ q, indexGcd χ₁ q = indexGcd χ₂ q) ∧
    (∀ a b, divDefect (priceField χ₁) a b = divDefect (priceField χ₂) a b) ∧
    FullFaceEquiv (cliffAGaugeSystem χ₁) (cliffAGaugeSystem χ₂) := by
  obtain ⟨e, -, hχ⟩ := (markedTransport_fullFaceEquiv_iff_iso gen₁ χ₁ hgen₁ gen₂ χ₂ hgen₂).mp heq
  obtain ⟨hμ, hν', hν, hfl, hgcd, hdef⟩ := pege_invariants_of_mulEquiv e hχ
  refine ⟨hμ, hν', hν, hfl, hgcd, hdef, ?_⟩
  refine faceEquiv_of_bisim
    { rel := fun _ _ => True
      init_rel := trivial
      shadow_eq := fun _ q => by
        cases q with
        | inl pk =>
          dsimp only [cliffAGaugeSystem]
          rw [hμ, hν', hν]
        | inr m =>
          dsimp only [cliffAGaugeSystem]
          rw [hfl, hgcd]
      step_rel := fun _ _ => trivial }

/-! ### 10. Generating Sets and Direct Word-Test Recovery of `Q₈` & Zarhin `4 / 6 / 6` -/

/-- The five marked labels `twist384Gen : Fin 5 → TwistGamma384` generate `TwistGamma384`. -/
theorem twist384Gen_generates : Subgroup.closure (Set.range twist384Gen) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : ∀ i : Fin 5, twist384Gen i ∈ Subgroup.closure (Set.range twist384Gen) := fun i =>
    Subgroup.subset_closure ⟨i, rfl⟩
  have ha : (⟨1, 0, (0, 0), 0, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := hmem 0
  have hb : (⟨0, 1, (0, 0), 0, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := hmem 1
  have hr1 : (⟨0, 0, (1, 0), 0, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := hmem 2
  have hr2 : (⟨0, 0, (0, 1), 0, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := hmem 3
  have hs : (⟨0, 0, (0, 0), 0, 1⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := hmem 4
  have hz : (⟨0, 0, (0, 0), 1, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := by
    have hsq : (⟨0, 0, (1, 0), 0, 0⟩ : TwistGamma384) * ⟨0, 0, (1, 0), 0, 0⟩ = ⟨0, 0, (0, 0), 1, 0⟩ := by
      decide
    rw [← hsq]
    exact Subgroup.mul_mem _ hr1 hr1
  have hv_mem : ∀ v : V2, (⟨0, 0, v, 0, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := by
    rintro ⟨x, y⟩
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one y with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hr2
    · exact hr1
    · have h12 : (⟨0, 0, (1, 0), 0, 0⟩ : TwistGamma384) * ⟨0, 0, (0, 1), 0, 0⟩ = ⟨0, 0, (1, 1), 0, 0⟩ := by
        decide
      rw [← h12]
      exact Subgroup.mul_mem _ hr1 hr2
  have hk_mem : ∀ k : ZMod 8, ∃ z : ZMod 2,
      (⟨k, 0, (0, 0), z, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := by
    intro k
    refine ⟨((⟨1, 0, (0, 0), 0, 0⟩ : TwistGamma384) ^ k.val).z, ?_⟩
    have hpow_eq : (⟨1, 0, (0, 0), 0, 0⟩ : TwistGamma384) ^ k.val =
        ⟨k, 0, (0, 0), ((⟨1, 0, (0, 0), 0, 0⟩ : TwistGamma384) ^ k.val).z, 0⟩ := by
      revert k; decide
    rw [← hpow_eq]
    exact Subgroup.pow_mem _ ha k.val
  have hj_mem : ∀ j : ZMod 2, (⟨0, j, (0, 0), 0, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := by
    intro j
    rcases zmod2_eq_zero_or_one j with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hb
  have hs_mem : ∀ s : ZMod 3, (⟨0, 0, (0, 0), 0, s⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := by
    intro s
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by revert s; decide
    rcases hcases with rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact hs
    · have h2 : (⟨0, 0, (0, 0), 0, 1⟩ : TwistGamma384) * ⟨0, 0, (0, 0), 0, 1⟩ = ⟨0, 0, (0, 0), 0, 2⟩ := by
        decide
      rw [← h2]
      exact Subgroup.mul_mem _ hs hs
  have hz_mem : ∀ z : ZMod 2, (⟨0, 0, (0, 0), z, 0⟩ : TwistGamma384) ∈ Subgroup.closure (Set.range twist384Gen) := by
    intro z
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hz
  obtain ⟨z0, hkz⟩ := hk_mem g.k
  have hprod :
      (⟨g.k, 0, (0, 0), z0, 0⟩ : TwistGamma384) * ⟨0, g.j, (0, 0), 0, 0⟩ *
        ⟨0, 0, g.v, 0, 0⟩ * ⟨0, 0, (0, 0), 0, g.s⟩ * ⟨0, 0, (0, 0), g.z - z0, 0⟩ = g := by
    apply TwistGamma384.ext
    · change (((g.k + 0) + 0) + 0) + 0 = g.k; simp
    · change (((0 + g.j) + 0) + 0) + 0 = g.j; simp
    · change (((0 + fzAct 0 0) + fzAct (0 + 0) g.v) + fzAct ((0 + 0) + 0) 0) +
          fzAct (((0 + 0) + 0) + g.s) 0 = g.v
      simp [fzAct_zero, fzAct_v_zero]
    · change ((((z0 + 0 + carry8 g.k 0 + q8Kappa 0 (fzAct 0 0)) + 0 + carry8 (g.k + 0) 0 +
          q8Kappa (0 + fzAct 0 0) (fzAct (0 + 0) g.v)) + 0 + carry8 ((g.k + 0) + 0) 0 +
          q8Kappa ((0 + fzAct 0 0) + fzAct (0 + 0) g.v) (fzAct ((0 + 0) + 0) 0)) + (g.z - z0) +
          carry8 (((g.k + 0) + 0) + 0) 0 +
          q8Kappa (((0 + fzAct 0 0) + fzAct (0 + 0) g.v) + fzAct ((0 + 0) + 0) 0)
            (fzAct (((0 + 0) + 0) + g.s) 0)) = g.z
      have hc0 : ∀ k : ZMod 8, carry8 k 0 = 0 := fun k => by fin_cases k <;> decide
      simp [fzAct_zero, fzAct_v_zero, q8Kappa_zero_left, q8Kappa_zero_right, hc0]
    · change (((0 + 0) + 0) + g.s) + 0 = g.s; simp
  rw [← hprod]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ hkz (hj_mem g.j)) (hv_mem g.v))
      (hs_mem g.s))
    (hz_mem (g.z - z0))

/-- The three marked labels `sl23Gen : Fin 3 → Pege.Central.Γ` generate `SL(2,3) ∘ C₁₆`. -/
theorem sl23Gen_generates : Subgroup.closure (Set.range sl23Gen) = ⊤ := by
  have hbruhat : ∀ A : Pege.Central.SL23,
      ∃ (a : Fin 4) (b : Fin 3) (c : Fin 2) (d : Fin 3),
        A = (Pege.Central.sl 0 2 1 0) ^ a.val * (Pege.Central.sl 1 1 0 1) ^ b.val *
            (Pege.Central.sl 0 2 1 0) ^ c.val * (Pege.Central.sl 1 1 0 1) ^ d.val := by
    decide +kernel
  have hS : Pege.Central.π (Pege.Central.sl 0 2 1 0, 1) ∈ Subgroup.closure (Set.range sl23Gen) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have hT : Pege.Central.π (Pege.Central.sl 1 1 0 1, 1) ∈ Subgroup.closure (Set.range sl23Gen) :=
    Subgroup.subset_closure ⟨1, rfl⟩
  have hC : Pege.Central.π (1, Multiplicative.ofAdd 1) ∈ Subgroup.closure (Set.range sl23Gen) :=
    Subgroup.subset_closure ⟨2, rfl⟩
  have hA_mem : ∀ A : Pege.Central.SL23,
      Pege.Central.π (A, 1) ∈ Subgroup.closure (Set.range sl23Gen) := by
    intro A
    obtain ⟨a, b, c, d, rfl⟩ := hbruhat A
    have hprod : Pege.Central.π
        ((Pege.Central.sl 0 2 1 0) ^ a.val * (Pege.Central.sl 1 1 0 1) ^ b.val *
          (Pege.Central.sl 0 2 1 0) ^ c.val * (Pege.Central.sl 1 1 0 1) ^ d.val, 1) =
        (Pege.Central.π (Pege.Central.sl 0 2 1 0, 1)) ^ a.val *
        (Pege.Central.π (Pege.Central.sl 1 1 0 1, 1)) ^ b.val *
        (Pege.Central.π (Pege.Central.sl 0 2 1 0, 1)) ^ c.val *
        (Pege.Central.π (Pege.Central.sl 1 1 0 1, 1)) ^ d.val := by
      simp only [← map_pow, ← map_mul, Prod.mk_mul_mk, Prod.pow_mk, one_pow, mul_one]
    rw [hprod]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.pow_mem _ hS a.val) (Subgroup.pow_mem _ hT b.val))
        (Subgroup.pow_mem _ hS c.val))
      (Subgroup.pow_mem _ hT d.val)
  rw [eq_top_iff]
  intro g _
  obtain ⟨⟨A, b⟩, rfl⟩ := QuotientGroup.mk'_surjective (zpowers Pege.Central.c) g
  have hπ_split : Pege.Central.π (A, b) = Pege.Central.π (A, 1) * Pege.Central.π (1, b) := by
    rw [← map_mul]; simp
  rw [hπ_split]
  apply Subgroup.mul_mem _ (hA_mem A)
  have hb : Pege.Central.π (1, b) =
      (Pege.Central.π (1, Multiplicative.ofAdd 1)) ^ (Multiplicative.toAdd b).val := by
    rw [← map_pow]
    congr 1
    apply Prod.ext
    · simp
    · change b = (Multiplicative.ofAdd (1 : ZMod 16)) ^ (Multiplicative.toAdd b).val
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [hb]
  exact Subgroup.pow_mem _ hC _

private def twist384Q8Sub : Subgroup TwistGamma384 where
  carrier := {g | g.k = 0 ∧ g.j = 0 ∧ g.s = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · change a.k + b.k = 0; simp [ha.1, hb.1]
    · change a.j + b.j = 0; simp [ha.2.1, hb.2.1]
    · change a.s + b.s = 0; simp [ha.2.2, hb.2.2]
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' {a} ha := by
    refine ⟨?_, ?_, ?_⟩
    · change -a.k = 0; simp [ha.1]
    · change -a.j = 0; simp [ha.2.1]
    · change -a.s = 0; simp [ha.2.2]

private lemma twist384_q8_eq_sub :
    Subgroup.closure ({twist384Gen 2, twist384Gen 3} : Set TwistGamma384) = twist384Q8Sub := by
  let Q8 := Subgroup.closure ({twist384Gen 2, twist384Gen 3} : Set TwistGamma384)
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨k, j, v, z, s⟩ ⟨hk, hj, hs⟩
    change k = 0 at hk; change j = 0 at hj; change s = 0 at hs
    subst hk; subst hj; subst hs
    have hr1 : twist384Gen 2 ∈ Q8 := Subgroup.subset_closure (by simp)
    have hr2 : twist384Gen 3 ∈ Q8 := Subgroup.subset_closure (by simp)
    have hz : (⟨0, 0, (0, 0), 1, 0⟩ : TwistGamma384) ∈ Q8 := by
      have hsq : twist384Gen 2 * twist384Gen 2 = ⟨0, 0, (0, 0), 1, 0⟩ := by decide
      rw [← hsq]; exact Subgroup.mul_mem _ hr1 hr1
    rcases v with ⟨x, y⟩
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hz
    · exact hr2
    · have : twist384Gen 3 * (twist384Gen 2 * twist384Gen 2) = ⟨0, 0, (0, 1), 1, 0⟩ := by decide
      rw [← this]; exact Subgroup.mul_mem _ hr2 (Subgroup.mul_mem _ hr1 hr1)
    · exact hr1
    · have : twist384Gen 2 * (twist384Gen 2 * twist384Gen 2) = ⟨0, 0, (1, 0), 1, 0⟩ := by decide
      rw [← this]; exact Subgroup.mul_mem _ hr1 (Subgroup.mul_mem _ hr1 hr1)
    · have : twist384Gen 2 * twist384Gen 3 = ⟨0, 0, (1, 1), 0, 0⟩ := by decide
      rw [← this]; exact Subgroup.mul_mem _ hr1 hr2
    · have : twist384Gen 3 * twist384Gen 2 = ⟨0, 0, (1, 1), 1, 0⟩ := by decide
      rw [← this]; exact Subgroup.mul_mem _ hr2 hr1

private lemma twist384_q8_eq_inf :
    twist384Q8Sub = (twist384Sylow : Subgroup TwistGamma384) ⊓ oPrime TwistGamma384 2 := by
  have hs_mem : twist384Gen 4 ∈ oPrime TwistGamma384 2 := by
    have hord : orderOf (twist384Gen 4) = 3 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm0 hm3 => ?_⟩
      interval_cases m <;> decide
    exact Subgroup.subset_normalClosure (by rw [Set.mem_ofPred_eq, hord]; norm_num)
  have hQ8_le_o2 : twist384Q8Sub ≤ oPrime TwistGamma384 2 := by
    rw [← twist384_q8_eq_sub, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · have hcomm : twist384Gen 4 * (twist384Gen 3 * (twist384Gen 4)⁻¹ * (twist384Gen 3)⁻¹) =
          twist384Gen 2 := by decide
      rw [← hcomm]
      exact (oPrime TwistGamma384 2).mul_mem hs_mem
        ((inferInstance : (oPrime TwistGamma384 2).Normal).conj_mem _
          ((oPrime TwistGamma384 2).inv_mem hs_mem) _)
    · have hcomm : twist384Gen 4 *
          ((twist384Gen 2 * twist384Gen 3) * (twist384Gen 4)⁻¹ * (twist384Gen 2 * twist384Gen 3)⁻¹) =
          twist384Gen 3 := by decide
      rw [← hcomm]
      exact (oPrime TwistGamma384 2).mul_mem hs_mem
        ((inferInstance : (oPrime TwistGamma384 2).Normal).conj_mem _
          ((oPrime TwistGamma384 2).inv_mem hs_mem) _)
  have hQ8_le_P : twist384Q8Sub ≤ (twist384Sylow : Subgroup TwistGamma384) := fun _ h => h.2.2
  apply le_antisymm (le_inf hQ8_le_P hQ8_le_o2)
  · let πkj : TwistGamma384 →* Multiplicative (ZMod 8) × Multiplicative (ZMod 2) :=
      { toFun := fun g => (Multiplicative.ofAdd g.k, Multiplicative.ofAdd g.j)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsurj : Function.Surjective πkj := fun ⟨a, b⟩ =>
      ⟨⟨Multiplicative.toAdd a, Multiplicative.toAdd b, 0, 0, 0⟩, by simp [πkj]⟩
    have hidx : πkj.ker.index = 2 ^ 4 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
        Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      decide
    have hPgrp : IsPGroup 2 (TwistGamma384 ⧸ πkj.ker) := IsPGroup.of_card hidx
    have ho_le_ker : oPrime TwistGamma384 2 ≤ πkj.ker := oPrime_le hPgrp
    intro g ⟨hgP, hgO⟩
    have hkj : πkj g = 1 := ho_le_ker hgO
    have hk0 : g.k = 0 :=
      congrArg (fun p : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) =>
        Multiplicative.toAdd p.1) hkj
    have hj0 : g.j = 0 :=
      congrArg (fun p : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) =>
        Multiplicative.toAdd p.2) hkj
    exact ⟨hk0, hj0, hgP⟩

/-- **Quaternionic hyperfocal subgroup identification (`Q₈ = P ⊓ O²(TwistGamma384)`)**:
the subgroup generated by labels `2, 3` (`r₁, r₂`) equals `twist384P ⊓ O²(TwistGamma384)`,
has order `8`, and satisfies the observable `Q₈` word relations (`r₁² = r₂² = (r₁r₂)² = [r₁,r₂] = z ≠ 1`,
`z² = 1`) on every system `FullFaceEquiv` to `twist384TransportSys`. -/
theorem twist384_q8_word_identification :
    let Q8 := Subgroup.closure ({twist384Gen 2, twist384Gen 3} : Set TwistGamma384)
    Q8 = (twist384Sylow : Subgroup TwistGamma384) ⊓ oPrime TwistGamma384 2 ∧
    Nat.card Q8 = 8 ∧
    (∀ U : FaceSystem (transportFace (Fin 5) (Multiplicative (ZMod 8))),
      FullFaceEquiv U twist384TransportSys →
      returnBit U 0 [2, 2] = false ∧
      returnBit U 0 [3, 3] = false ∧
      returnBit U 0 [2, 3, 2, 3] = false ∧
      returnBit U 0 [2, 2, 2, 2] = true ∧
      returnBit U 0 [2, 3, 2, 2, 2, 3, 3, 3] = false ∧
      returnBit U 0 [2, 2, 3, 3] = true) := by
  have hQ8_card : Nat.card twist384Q8Sub = 8 := by
    let e : twist384Q8Sub ≃ V2 × ZMod 2 :=
      { toFun := fun g => (g.1.v, g.1.z)
        invFun := fun p => ⟨⟨0, 0, p.1, p.2, 0⟩, rfl, rfl, rfl⟩
        left_inv := fun ⟨⟨k, j, v, z, s⟩, hk, hj, hs⟩ => by
          change k = 0 at hk; change j = 0 at hj; change s = 0 at hs
          subst hk; subst hj; subst hs; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  refine ⟨twist384_q8_eq_sub.trans twist384_q8_eq_inf, twist384_q8_eq_sub ▸ hQ8_card, fun U heq => ?_⟩
  have hrb : ∀ w : List (Fin 5), returnBit U 0 w = returnBit twist384TransportSys 0 w := fun w =>
    congrArg (fun p => p.2.1) (heq _ (testWordClock 0 w) trivial w.length)
  have hrb_t : ∀ w : List (Fin 5), returnBit twist384TransportSys 0 w =
      decide (wordProd twist384Gen w = 1) := fun w => by
    unfold returnBit
    rw [twist384TransportSys, wordTestShadow_markedTransport]
    simp
  simp only [hrb, hrb_t]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma twist384_liftA_prod (x : V2 × V2) :
    wordProd twist384Gen (liftAWord x) = ⟨1, 0, x.1, 0, 0⟩ := by
  revert x; decide

private lemma twist384_liftB_prod (x : V2 × V2) :
    wordProd twist384Gen (liftBWord x) = ⟨0, 1, x.2, 0, 0⟩ := by
  revert x; decide

private lemma twist384_liftA_pow8 (x : V2 × V2) :
    (wordProd twist384Gen (liftAWord x)) ^ 8 = ⟨0, 0, (0, 0), 1, 0⟩ := by
  revert x; decide

private lemma twist384_powA_fields (u : V2) (k : ZMod 8) :
    let g : TwistGamma384 := (⟨1, 0, u, 0, 0⟩ : TwistGamma384) ^ k.val
    g.k = k ∧ g.j = 0 ∧ g.v = mod2 k • u ∧ g.s = 0 := by
  revert u k; decide

private lemma twist384_powB_fields (w : V2) (j : ZMod 2) :
    let g : TwistGamma384 := (⟨0, 1, w, 0, 0⟩ : TwistGamma384) ^ j.val
    g.k = 0 ∧ g.j = j ∧ g.v = j • w ∧ g.s = 0 := by
  revert w j; decide

private lemma twist384_liftAB_prod (x : V2 × V2) (k : ZMod 8) (j : ZMod 2) :
    (wordProd twist384Gen (liftAWord x)) ^ k.val * (wordProd twist384Gen (liftBWord x)) ^ j.val =
      ⟨k, j, mod2 k • x.1 + j • x.2,
        ((wordProd twist384Gen (liftAWord x)) ^ k.val *
          (wordProd twist384Gen (liftBWord x)) ^ j.val).z, 0⟩ := by
  rw [twist384_liftA_prod, twist384_liftB_prod]
  obtain ⟨hkA, hjA, hvA, hsA⟩ := twist384_powA_fields x.1 k
  obtain ⟨hkB, hjB, hvB, hsB⟩ := twist384_powB_fields x.2 j
  apply TwistGamma384.ext
  · change _ + _ = k; rw [hkA, hkB, add_zero]
  · change _ + _ = j; rw [hjA, hjB, zero_add]
  · change _ + fzAct _ _ = mod2 k • x.1 + j • x.2; rw [hvA, hsA, fzAct_zero, hvB]
  · rfl
  · change _ + _ = 0; rw [hsA, hsB, add_zero]

private lemma twist384_carry8_zero (k : ZMod 8) : carry8 k 0 = 0 := by
  revert k; decide

/-- **Direct word-test recovery of Zarhin's `4 / 6 / 6` partition and validity locus**:
1. For every `x = (u, w) ∈ V2 × V2`, the marked lifts `liftAWord x` and `liftBWord x`
   generate the complement `compSub384 x`.
2. For *every* `FaceSystem U` on `transportFace (Fin 5) (Multiplicative (ZMod 8))` that is
   `FullFaceEquiv` to `twist384TransportSys`, the finite `wordClock` return bits of
   `(commWord x, pow8Word x, sqBWord x)` (`zarhinWordRead U x`) coincide identically
   with `zarhinMap 0 1 0 0 0 x` across all 16 complement classes, recovering the exact
   `4 / 6 / 6` fibers, the exact validity locus `Valid twistChi8 2 (compSub384 x)`,
   and the invalid Hall class `0`. -/
theorem twist384_word_tests_recover_zarhin :
    (∀ x : V2 × V2,
      wordProd twist384Gen (liftAWord x) ∈ compSub384 x ∧
      wordProd twist384Gen (liftBWord x) ∈ compSub384 x ∧
      Subgroup.closure {wordProd twist384Gen (liftAWord x), wordProd twist384Gen (liftBWord x)} =
        compSub384 x) ∧
    (∀ (U : FaceSystem (transportFace (Fin 5) (Multiplicative (ZMod 8)))),
      FullFaceEquiv U twist384TransportSys →
      (∀ x : V2 × V2, zarhinWordRead U x = zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x) ∧
      (∀ x : V2 × V2, Valid twistChi8 2 (compSub384 x) ↔ zarhinWordRead U x = zarhinVal1 1 0 0) ∧
      ((Finset.univ.filter fun x : V2 × V2 =>
          zarhinWordRead U x = zarhinVal0 0 1 0 (0 : V2 →+ ZMod 2) 0).card = 4 ∧
        (Finset.univ.filter fun x : V2 × V2 =>
          zarhinWordRead U x = zarhinVal1 1 0 0).card = 6 ∧
        (Finset.univ.filter fun x : V2 × V2 =>
          zarhinWordRead U x = zarhinVal2 1 0 0).card = 6) ∧
      zarhinWordRead U 0 ≠ zarhinVal1 1 0 0) := by
  have hlift_mem : ∀ x : V2 × V2,
      wordProd twist384Gen (liftAWord x) ∈ compSub384 x ∧
      wordProd twist384Gen (liftBWord x) ∈ compSub384 x := by
    intro x
    constructor
    · refine ⟨⟨1, 0, x.1, 0⟩, ?_, (twist384_liftA_prod x).symm⟩
      change x.1 = mod2 1 • x.1 + (0 : ZMod 2) • x.2
      simp [mod2]
    · refine ⟨⟨0, 1, x.2, 0⟩, ?_, (twist384_liftB_prod x).symm⟩
      change x.2 = mod2 0 • x.1 + (1 : ZMod 2) • x.2
      simp [mod2]
  have hlift_gen : ∀ x : V2 × V2,
      Subgroup.closure {wordProd twist384Gen (liftAWord x), wordProd twist384Gen (liftBWord x)} =
        compSub384 x := by
    intro x
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact (hlift_mem x).1
      · exact (hlift_mem x).2
    · rintro g ⟨⟨k, j, v, z⟩, hv, rfl⟩
      change v = mod2 k • x.1 + j • x.2 at hv
      have hA : wordProd twist384Gen (liftAWord x) ∈
          Subgroup.closure {wordProd twist384Gen (liftAWord x), wordProd twist384Gen (liftBWord x)} :=
        Subgroup.subset_closure (by simp)
      have hB : wordProd twist384Gen (liftBWord x) ∈
          Subgroup.closure {wordProd twist384Gen (liftAWord x), wordProd twist384Gen (liftBWord x)} :=
        Subgroup.subset_closure (by simp)
      have hz_mem : (⟨0, 0, (0, 0), 1, 0⟩ : TwistGamma384) ∈
          Subgroup.closure {wordProd twist384Gen (liftAWord x), wordProd twist384Gen (liftBWord x)} := by
        rw [← twist384_liftA_pow8 x]; exact Subgroup.pow_mem _ hA 8
      have hkj := twist384_liftAB_prod x k j
      generalize ((wordProd twist384Gen (liftAWord x)) ^ k.val *
          (wordProd twist384Gen (liftBWord x)) ^ j.val).z = z1 at hkj
      have htarget : inlTwist384 ⟨k, j, v, z⟩ =
          ((wordProd twist384Gen (liftAWord x)) ^ k.val *
            (wordProd twist384Gen (liftBWord x)) ^ j.val) *
          (if z = z1 then 1 else ⟨0, 0, (0, 0), 1, 0⟩) := by
        rw [hkj, hv]
        by_cases hzz : z = z1
        · subst hzz; simp [inlTwist384]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hzz)]
          have hz_ne : z = z1 + 1 := by
            rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one z1 with rfl | rfl <;>
              first | exact absurd rfl hzz | decide
          apply TwistGamma384.ext
          · change k = k + 0; simp
          · change j = j + 0; simp
          · change mod2 k • x.1 + j • x.2 = (mod2 k • x.1 + j • x.2) + fzAct 0 0
            simp [fzAct_zero]
          · change z = z1 + 1 + carry8 k 0 + q8Kappa (mod2 k • x.1 + j • x.2) (fzAct 0 0)
            simp [fzAct_zero, q8Kappa_zero_right, twist384_carry8_zero, hz_ne]
          · rfl
      rw [htarget]
      apply Subgroup.mul_mem
      · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hA k.val) (Subgroup.pow_mem _ hB j.val)
      · split_ifs
        · exact Subgroup.one_mem _
        · exact hz_mem
  have hcomm_prod : ∀ x : V2 × V2,
      wordProd twist384Gen (commWord x) =
        wordProd twist384Gen (liftAWord x) * wordProd twist384Gen (liftBWord x) *
          (wordProd twist384Gen (liftAWord x)) ^ 15 * (wordProd twist384Gen (liftBWord x)) ^ 3 := by
    intro x
    simp only [commWord, invLiftAWord, invLiftBWord, wordProd_append, wordProd_replicate_flatten]
  have hpow8_prod : ∀ x : V2 × V2,
      wordProd twist384Gen (pow8Word x) = (wordProd twist384Gen (liftAWord x)) ^ 8 := fun x =>
    wordProd_replicate_flatten twist384Gen 8 (liftAWord x)
  have hsqB_prod : ∀ x : V2 × V2,
      wordProd twist384Gen (sqBWord x) =
        wordProd twist384Gen (liftBWord x) * wordProd twist384Gen (liftBWord x) := fun x =>
    wordProd_append twist384Gen (liftBWord x) (liftBWord x)
  have hzarhin_t : ∀ x : V2 × V2,
      zarhinWordRead twist384TransportSys x = zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x := by
    have hrb_t : ∀ w : List (Fin 5), returnBit twist384TransportSys 0 w =
        decide (wordProd twist384Gen w = 1) := fun w => by
      unfold returnBit
      rw [twist384TransportSys, wordTestShadow_markedTransport]
      simp
    intro x
    unfold zarhinWordRead
    rw [hrb_t, hrb_t, hrb_t, hcomm_prod, hpow8_prod, hsqB_prod]
    revert x
    decide
  refine ⟨fun x => ⟨(hlift_mem x).1, (hlift_mem x).2, hlift_gen x⟩, fun U heq => ?_⟩
  have hread : ∀ x : V2 × V2, zarhinWordRead U x = zarhinMap 0 1 0 (0 : V2 →+ ZMod 2) 0 x := by
    intro x
    have hrb : ∀ w : List (Fin 5), returnBit U 0 w = returnBit twist384TransportSys 0 w := fun w =>
      congrArg (fun p => p.2.1) (heq _ (testWordClock 0 w) trivial w.length)
    unfold zarhinWordRead
    rw [hrb, hrb, hrb]
    exact hzarhin_t x
  refine ⟨hread, fun x => by rw [hread x]; exact twist384_valid_compSub_iff x, ?_, ?_⟩
  · simp only [hread]
    exact zarhinMap_fibers_card 0 1 0 0 0
  · rw [hread 0]
    decide

end Synora.CliffA
