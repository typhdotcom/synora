module

public import Synora.CliffADefs
public import Synora.CoprimeCatalysis
public import Synora.Face

/-!
# Cliff A: The Commutator Dichotomy on `cliffAGaugeFace` (`Synora.CliffA`)

Formalizes the group-theoretic half of Pillar III, Part 2 (Cliff A, `[R, R] ≠ 1`)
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
4. **Cayley Group-Transport Non-Aperiodicity:**
   `cayley_transitionSubmonoid_equiv` shows `Γ ≃* transitionSubmonoid (cayleyTransportSystem χ)`,
   so every nontrivial finite group (including `C_N` for `N ≥ 2`, `TwistGamma384`,
   `SL(2,3) ∘ C₁₆`, and `UT3Mod9`) divides its own transition monoid and breaks
   aperiodicity—the exact positive counterpart to the causal-graph aperiodicity wall
   in `Synora/CliffACausal.lean`.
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

end Synora.CliffA
