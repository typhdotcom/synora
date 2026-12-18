module

public import Synora.QuantumCatalysisCert
public import Synora.QuantumGainKD
public import Synora.QuantumGainLieb
public import Synora.QuantumGainSOS

/-!
# Certified Mechanism Separation, Two-Way Level vs. Price Separation, and `SO(9)₂` Refutation

Certifies all concrete witness separations for Pillar II, Part 2 using pure kernel arithmetic
(fixed-scale integer interval arithmetic `IV` at `S = 10^10` and rational entropy bounds `Q`):

1. **Mechanism 1 (`cliffU` + `cliffRefWitness`):**
   - `cliffRefWitness_renyi2_lt_vonNeumann`: `H₂(ρ_B) < S(ρ_B)` (non-flat reference).
   - `cliffRefWitness_keeps_branchwise_6`: preserves the branch-wise bound `(f)₆`.
   - `cliffRefWitness_breaks_refLadder_6`: breaks the reference level-6 bound `(g)₆`.
   - `cliffRefWitness_keeps_refLadder_4`: preserves `(g)₄` even while beating `unassistedPrice cliffU`.
   - `cliffRefWitness_comm_entry`: explicit non-commutativity `([ρ_B, τ₀])_{0,1} = -9298839/254562025`.
   - `cliffRefWitness_refAccess_mechanism`: for every unitary `V`, `dephaseRightDensity V hV cliffRefWitness`
     is `diagRefAlg V`-indistinguishable, loses price gain, satisfies `(g)₆`, and separates under `fullRefAlg`.
2. **Mechanism 2 (`so3_5_S` + `doubleTrineState`):**
   - `doubleTrineState_traceLeft_val`: `ρ_B = I/2` (flat reference, `H₂(ρ_B) = S(ρ_B) = log 2`).
   - `doubleTrineState_refBudget_eq`: exact closed form `2 log 3 - 2 log 2`.
   - `doubleTrine_beats_unassistedPrice`: strictly beats `ladderLevel so3_5_S 3 ≤ unassistedPrice so3_5_S`.
   - `doubleTrine_breaks_branchwise_6`: breaks the branch-wise bound `(f)₆` (via `saving_le_renyi2_gap_of_branchwise`).
   - `doubleTrine_level2_refutes_omitting_price_gap`: satisfies `(f)₂` with zero Rényi gap yet strictly beats `P`.
   - `doubleTrine_refAccess_mechanism`: for every unitary `V`, `dephaseRightDensity V hV doubleTrineState`
     is `diagRefAlg V`-indistinguishable, loses price gain, satisfies `(g)₆`, and separates under `fullRefAlg`.
   - `doubleTrine_comm_and_refLadder_violation`: `ρ_B` commutes with every `2 × 2` matrix, yet
     `ladderConst so3_5_S 3 < refLadderVal so3_5_S σ τ 3` and `([τ₀, τ₁])_{0,1} = √3 / 36 ≠ 0`.
3. **Two-way level-witness vs. price-gain separation:**
   - `cliffLevelOnlyWitness_breaks_refLadder_6_without_price_gain`: breaks `(g)₆` yet
     `unassistedPrice cliffU < refBudget cliffU cliffLevelOnlyWitness`.
   - `cliffRefWitness_beats_price_within_level4`: beats `unassistedPrice cliffU` yet keeps `(g)₄`.
4. **`SO(9)₂` non-tight level-6 & KD-independence refutation:**
   - `so9_2_spinorState_isKDIndependent` and `so9_2_spinorState_noRefBudget`: `|X⟩⟨X|` is
     KD-independent with unassisted budget `2 log 2`.
   - `so9_2_level6_dist_val` & `so9_2_ladderLevel_3_lt`: `ladderVal = 192097/746496 > 1/4`,
     so `ladderLevel so9_2_S 3 < 2 log 2`.
   - `so9_2_qubitWitness_beats_spinor`: `refBudget so9_2_S so9_2_qubitWitness < 2 log 2`.
-/

@[expose] public section

open Matrix Anamnesis Pege
open scoped ComplexOrder Kronecker MatrixOrder

namespace Synora

/-! ### Fixed-Scale Integer Interval Arithmetic (`S = 10^10`) -/

section IntervalArith

/-- Fixed-scale denominator `10^10` for certified interval arithmetic. -/
def ivScale : ℤ := 10000000000

private theorem ivScale_pos : (0 : ℤ) < ivScale := by norm_num [ivScale]
private theorem ivScale_real_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]

/-- Closed interval `[lo / ivScale, hi / ivScale] ⊂ ℝ`. -/
structure IV where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Membership `x ∈ [I.lo / ivScale, I.hi / ivScale]`. -/
def IV.Mem (I : IV) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (ivScale : ℝ)

/-- Floor division `⌊a / b⌋` for `b > 0`. -/
def idivFloor (a b : ℤ) : ℤ := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def idivCeil (a b : ℤ) : ℤ := -((-a) / b)

private theorem idivFloor_le_div {a b : ℤ} (hb : 0 < b) :
    ((idivFloor a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  have h : (a / b) * b ≤ a := by
    have hmod := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast h

private theorem div_le_idivCeil {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((idivCeil a b : ℤ) : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have h : a ≤ (-((-a) / b)) * b := by
    have hmod := Int.emod_nonneg (-a) (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod (-a) b
    linarith
  exact_mod_cast h

def ivZero : IV := ⟨0, 0⟩

def ivConst (num den : ℤ) : IV :=
  ⟨idivFloor (num * ivScale) den, idivCeil (num * ivScale) den⟩

def ivAdd (I J : IV) : IV := ⟨I.lo + J.lo, I.hi + J.hi⟩

def ivSub (I J : IV) : IV := ⟨I.lo - J.hi, I.hi - J.lo⟩

def ivNeg (I : IV) : IV := ⟨-I.hi, -I.lo⟩

def ivMul (I J : IV) : IV :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨idivFloor (min (min p1 p2) (min p3 p4)) ivScale,
   idivCeil (max (max p1 p2) (max p3 p4)) ivScale⟩

def ivDiv (I J : IV) : IV :=
  let q1 := idivFloor (I.lo * ivScale) J.lo
  let q2 := idivFloor (I.lo * ivScale) J.hi
  let r1 := idivCeil (I.hi * ivScale) J.lo
  let r2 := idivCeil (I.hi * ivScale) J.hi
  ⟨min q1 q2, max r1 r2⟩

def ivDivNat (I : IV) (n : ℤ) : IV :=
  ⟨idivFloor I.lo n, idivCeil I.hi n⟩

theorem ivZero_mem : ivZero.Mem 0 := by
  simp [IV.Mem, ivZero]

theorem ivConst_mem {num den : ℤ} (hden : 0 < den) :
    (ivConst num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hS := ivScale_real_pos
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  constructor
  · rw [div_le_iff₀ hS]
    calc ((idivFloor (num * ivScale) den : ℤ) : ℝ)
        ≤ ((num * ivScale : ℤ) : ℝ) / (den : ℝ) := idivFloor_le_div hden
      _ = (num : ℝ) / (den : ℝ) * (ivScale : ℝ) := by push_cast; ring
  · rw [le_div_iff₀ hS]
    calc (num : ℝ) / (den : ℝ) * (ivScale : ℝ)
        = ((num * ivScale : ℤ) : ℝ) / (den : ℝ) := by push_cast; ring
      _ ≤ ((idivCeil (num * ivScale) den : ℤ) : ℝ) := div_le_idivCeil hden

theorem ivAdd_mem {I J : IV} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (ivAdd I J).Mem (x + y) := by
  constructor <;> (simp only [ivAdd, Int.cast_add, add_div]; linarith [hx.1, hx.2, hy.1, hy.2])

theorem ivSub_mem {I J : IV} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (ivSub I J).Mem (x - y) := by
  constructor <;> (simp only [ivSub, Int.cast_sub, sub_div]; linarith [hx.1, hx.2, hy.1, hy.2])

theorem ivNeg_mem {I : IV} {x : ℝ} (hx : I.Mem x) :
    (ivNeg I).Mem (-x) := by
  constructor <;> (simp only [ivNeg, Int.cast_neg, neg_div]; linarith [hx.1, hx.2])

theorem ivDivNat_mem {I : IV} {x : ℝ} {n : ℤ} (hn : 0 < n) (hx : I.Mem x) :
    (ivDivNat I n).Mem (x / (n : ℝ)) := by
  have hS := ivScale_real_pos
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · have h1 := idivFloor_le_div (a := I.lo) hn
    have h2 : ((idivFloor I.lo n : ℤ) : ℝ) / (ivScale : ℝ)
        ≤ ((I.lo : ℝ) / (n : ℝ)) / (ivScale : ℝ) :=
      div_le_div_of_nonneg_right h1 hS.le
    calc ((idivFloor I.lo n : ℤ) : ℝ) / (ivScale : ℝ)
        ≤ ((I.lo : ℝ) / (ivScale : ℝ)) / (n : ℝ) := by rwa [div_right_comm] at h2
      _ ≤ x / (n : ℝ) := div_le_div_of_nonneg_right hx.1 hnr.le
  · have h1 := div_le_idivCeil (a := I.hi) hn
    have h2 : ((I.hi : ℝ) / (n : ℝ)) / (ivScale : ℝ)
        ≤ ((idivCeil I.hi n : ℤ) : ℝ) / (ivScale : ℝ) :=
      div_le_div_of_nonneg_right h1 hS.le
    calc x / (n : ℝ)
        ≤ ((I.hi : ℝ) / (ivScale : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hx.2 hnr.le
      _ ≤ ((idivCeil I.hi n : ℤ) : ℝ) / (ivScale : ℝ) := by rwa [div_right_comm]

theorem ivMul_mem {I J : IV} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (ivMul I J).Mem (x * y) := by
  have hS := ivScale_real_pos
  set X : ℝ := x * (ivScale : ℝ)
  set Y : ℝ := y * (ivScale : ℝ)
  have hX : (I.lo : ℝ) ≤ X ∧ X ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hY : (J.lo : ℝ) ≤ Y ∧ Y ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  -- Bilinear bounds on a rectangle: min corners ≤ X * Y ≤ max corners
  have hXY_lo : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) ≤ X * Y := by
    have h1 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
        ≤ (I.lo : ℝ) * (J.lo : ℝ) := by
      have h : min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) ≤ I.lo * J.lo :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      exact_mod_cast h
    have h2 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
        ≤ (I.lo : ℝ) * (J.hi : ℝ) := by
      have h : min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) ≤ I.lo * J.hi :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      exact_mod_cast h
    have h3 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
        ≤ (I.hi : ℝ) * (J.lo : ℝ) := by
      have h : min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) ≤ I.hi * J.lo :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      exact_mod_cast h
    have h4 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
        ≤ (I.hi : ℝ) * (J.hi : ℝ) := by
      have h : min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) ≤ I.hi * J.hi :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      exact_mod_cast h
    set m : ℝ := ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
    have hlo_Y : m ≤ (I.lo : ℝ) * Y := by
      by_cases hs : 0 ≤ (I.lo : ℝ) <;> nlinarith
    have hhi_Y : m ≤ (I.hi : ℝ) * Y := by
      by_cases hs : 0 ≤ (I.hi : ℝ) <;> nlinarith
    by_cases hy0 : 0 ≤ Y <;> nlinarith
  have hXY_hi : X * Y ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
    have h1 : (I.lo : ℝ) * (J.lo : ℝ)
        ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      have h : I.lo * J.lo ≤ max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      exact_mod_cast h
    have h2 : (I.lo : ℝ) * (J.hi : ℝ)
        ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      have h : I.lo * J.hi ≤ max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact_mod_cast h
    have h3 : (I.hi : ℝ) * (J.lo : ℝ)
        ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      have h : I.hi * J.lo ≤ max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact_mod_cast h
    have h4 : (I.hi : ℝ) * (J.hi : ℝ)
        ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      have h : I.hi * J.hi ≤ max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      exact_mod_cast h
    set M : ℝ := ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
    have hlo_Y : (I.lo : ℝ) * Y ≤ M := by
      by_cases hs : 0 ≤ (I.lo : ℝ) <;> nlinarith
    have hhi_Y : (I.hi : ℝ) * Y ≤ M := by
      by_cases hs : 0 ≤ (I.hi : ℝ) <;> nlinarith
    by_cases hy0 : 0 ≤ Y <;> nlinarith
  have hxy_eq : x * y = (X * Y) / ((ivScale : ℝ) * (ivScale : ℝ)) := by
    simp only [X, Y]; field_simp [hS.ne']
  constructor
  · simp only [ivMul]
    have hfl := (le_div_iff₀ hS).mp (idivFloor_le_div
      (a := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) ivScale_pos)
    rw [hxy_eq, div_le_div_iff₀ hS (mul_pos hS hS)]
    nlinarith
  · simp only [ivMul]
    have hce := (div_le_iff₀ hS).mp (div_le_idivCeil
      (a := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) ivScale_pos)
    rw [hxy_eq, div_le_div_iff₀ (mul_pos hS hS) hS]
    nlinarith

theorem ivDiv_mem {I J : IV} {x y : ℝ} (hJ : 0 < J.lo) (hx : I.Mem x) (hy : J.Mem y) :
    (ivDiv I J).Mem (x / y) := by
  have hS := ivScale_real_pos
  have hJlo : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hJlo hS) hy.1
  have hJhi_pos : 0 < J.hi := by
    have : (J.lo : ℝ) / (ivScale : ℝ) ≤ (J.hi : ℝ) / (ivScale : ℝ) := le_trans hy.1 hy.2
    have : (J.lo : ℝ) ≤ (J.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    have : J.lo ≤ J.hi := by exact_mod_cast this
    omega
  have hJhi : (0 : ℝ) < (J.hi : ℝ) := by exact_mod_cast hJhi_pos
  constructor
  · simp only [ivDiv]
    have hq1 : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ)
        ≤ (I.lo : ℝ) * (ivScale : ℝ) / (J.lo : ℝ) := by
      have h1 : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ)
          ≤ ((idivFloor (I.lo * ivScale) J.lo : ℤ) : ℝ) := by exact_mod_cast min_le_left _ _
      have h2 := idivFloor_le_div (a := I.lo * ivScale) hJ
      rw [Int.cast_mul] at h2; linarith
    have hq2 : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ)
        ≤ (I.lo : ℝ) * (ivScale : ℝ) / (J.hi : ℝ) := by
      have h1 : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ)
          ≤ ((idivFloor (I.lo * ivScale) J.hi : ℤ) : ℝ) := by exact_mod_cast min_le_right _ _
      have h2 := idivFloor_le_div (a := I.lo * ivScale) hJhi_pos
      rw [Int.cast_mul] at h2; linarith
    have h1 : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ) / (ivScale : ℝ)
        ≤ (I.lo : ℝ) / (ivScale : ℝ) / y := by
      rw [le_div_iff₀ hy_pos]
      have hlo : (J.lo : ℝ) ≤ y * (ivScale : ℝ) := (div_le_iff₀ hS).mp hy.1
      have hhi : y * (ivScale : ℝ) ≤ (J.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
      have hq1' : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ) * (J.lo : ℝ)
          ≤ (I.lo : ℝ) * (ivScale : ℝ) := (le_div_iff₀ hJlo).mp hq1
      have hq2' : ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ) * (J.hi : ℝ)
          ≤ (I.lo : ℝ) * (ivScale : ℝ) := (le_div_iff₀ hJhi).mp hq2
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      set m : ℝ := ((min (idivFloor (I.lo * ivScale) J.lo) (idivFloor (I.lo * ivScale) J.hi) : ℤ) : ℝ)
      have hm : m * (y * (ivScale : ℝ)) ≤ (I.lo : ℝ) * (ivScale : ℝ) := by
        by_cases hm0 : 0 ≤ m <;> nlinarith
      nlinarith
    exact h1.trans (div_le_div_of_nonneg_right hx.1 hy_pos.le)
  · simp only [ivDiv]
    have hr1 : (I.hi : ℝ) * (ivScale : ℝ) / (J.lo : ℝ)
        ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) := by
      have h1 : ((idivCeil (I.hi * ivScale) J.lo : ℤ) : ℝ)
          ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) := by
        exact_mod_cast le_max_left _ _
      have h2 := div_le_idivCeil (a := I.hi * ivScale) hJ
      rw [Int.cast_mul] at h2; linarith
    have hr2 : (I.hi : ℝ) * (ivScale : ℝ) / (J.hi : ℝ)
        ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) := by
      have h1 : ((idivCeil (I.hi * ivScale) J.hi : ℤ) : ℝ)
          ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      have h2 := div_le_idivCeil (a := I.hi * ivScale) hJhi_pos
      rw [Int.cast_mul] at h2; linarith
    have h2 : (I.hi : ℝ) / (ivScale : ℝ) / y
        ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) / (ivScale : ℝ) := by
      rw [div_le_iff₀ hy_pos]
      have hlo : (J.lo : ℝ) ≤ y * (ivScale : ℝ) := (div_le_iff₀ hS).mp hy.1
      have hhi : y * (ivScale : ℝ) ≤ (J.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
      have hr1' : (I.hi : ℝ) * (ivScale : ℝ)
          ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) * (J.lo : ℝ) :=
        (div_le_iff₀ hJlo).mp hr1
      have hr2' : (I.hi : ℝ) * (ivScale : ℝ)
          ≤ ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ) * (J.hi : ℝ) :=
        (div_le_iff₀ hJhi).mp hr2
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      set M : ℝ := ((max (idivCeil (I.hi * ivScale) J.lo) (idivCeil (I.hi * ivScale) J.hi) : ℤ) : ℝ)
      have hM : (I.hi : ℝ) * (ivScale : ℝ) ≤ M * (y * (ivScale : ℝ)) := by
        by_cases hM0 : 0 ≤ M <;> nlinarith
      nlinarith
    exact (div_le_div_of_nonneg_right hx.2 hy_pos.le).trans h2

/-- Strict `2 × 2` interval matrix (avoids lazy thunk blowup during kernel `decide`). -/
structure IVMat2 where
  a00 : IV
  a01 : IV
  a10 : IV
  a11 : IV
  deriving DecidableEq, Repr

def IVMat2.get (M : IVMat2) (i j : Fin 2) : IV :=
  match i.val, j.val with
  | 0, 0 => M.a00
  | 0, 1 => M.a01
  | 1, 0 => M.a10
  | _, _ => M.a11

/-- Strict `4 × 4` interval matrix indexed by `Fin 2 × Fin 2` in lexicographic order
`(0,0), (0,1), (1,0), (1,1)`. -/
structure IVMat4 where
  m00 : IV
  m01 : IV
  m02 : IV
  m03 : IV
  m10 : IV
  m11 : IV
  m12 : IV
  m13 : IV
  m20 : IV
  m21 : IV
  m22 : IV
  m23 : IV
  m30 : IV
  m31 : IV
  m32 : IV
  m33 : IV
  deriving DecidableEq, Repr

def IVMat4.get (M : IVMat4) (p q : Fin 2 × Fin 2) : IV :=
  match p.1.val, p.2.val, q.1.val, q.2.val with
  | 0, 0, 0, 0 => M.m00 | 0, 0, 0, 1 => M.m01 | 0, 0, 1, 0 => M.m02 | 0, 0, 1, 1 => M.m03
  | 0, 1, 0, 0 => M.m10 | 0, 1, 0, 1 => M.m11 | 0, 1, 1, 0 => M.m12 | 0, 1, 1, 1 => M.m13
  | 1, 0, 0, 0 => M.m20 | 1, 0, 0, 1 => M.m21 | 1, 0, 1, 0 => M.m22 | 1, 0, 1, 1 => M.m23
  | _, _, 0, 0 => M.m30 | _, _, 0, 1 => M.m31 | _, _, 1, 0 => M.m32 | _, _, _, _ => M.m33

/-- Interval matrix membership for a `2 × 2` real matrix lifted to `ℂ`. -/
def IVMat2Mem (I : IVMat2) (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ i j, ∃ r : ℝ, A i j = (r : ℂ) ∧ (I.get i j).Mem r

/-- Interval matrix membership for a `4 × 4` real matrix lifted to `ℂ`. -/
def IVMat4Mem (I : IVMat4) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ p q, ∃ r : ℝ, A p q = (r : ℂ) ∧ (I.get p q).Mem r

/-- Strict interval `2 × 2` matrix product. -/
def ivMatMul2 (A B : IVMat2) : IVMat2 where
  a00 := ivAdd (ivMul A.a00 B.a00) (ivMul A.a01 B.a10)
  a01 := ivAdd (ivMul A.a00 B.a01) (ivMul A.a01 B.a11)
  a10 := ivAdd (ivMul A.a10 B.a00) (ivMul A.a11 B.a10)
  a11 := ivAdd (ivMul A.a10 B.a01) (ivMul A.a11 B.a11)

theorem ivMatMul2_mem {A B : IVMat2} {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IVMat2Mem A X) (hY : IVMat2Mem B Y) :
    IVMat2Mem (ivMatMul2 A B) (X * Y) := by
  intro i j
  obtain ⟨x0, hx0, hmx0⟩ := hX i 0
  obtain ⟨x1, hx1, hmx1⟩ := hX i 1
  obtain ⟨y0, hy0, hmy0⟩ := hY 0 j
  obtain ⟨y1, hy1, hmy1⟩ := hY 1 j
  refine ⟨x0 * y0 + x1 * y1, by simp [Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1, hy0, hy1], ?_⟩
  fin_cases i <;> fin_cases j <;>
    exact ivAdd_mem (ivMul_mem hmx0 hmy0) (ivMul_mem hmx1 hmy1)

/-- Strict interval `4 × 4` matrix product. -/
def ivDot4 (a0 a1 a2 a3 b0 b1 b2 b3 : IV) : IV :=
  ivAdd (ivAdd (ivMul a0 b0) (ivMul a1 b1)) (ivAdd (ivMul a2 b2) (ivMul a3 b3))

def ivMatMul4 (A B : IVMat4) : IVMat4 where
  m00 := ivDot4 A.m00 A.m01 A.m02 A.m03 B.m00 B.m10 B.m20 B.m30
  m01 := ivDot4 A.m00 A.m01 A.m02 A.m03 B.m01 B.m11 B.m21 B.m31
  m02 := ivDot4 A.m00 A.m01 A.m02 A.m03 B.m02 B.m12 B.m22 B.m32
  m03 := ivDot4 A.m00 A.m01 A.m02 A.m03 B.m03 B.m13 B.m23 B.m33
  m10 := ivDot4 A.m10 A.m11 A.m12 A.m13 B.m00 B.m10 B.m20 B.m30
  m11 := ivDot4 A.m10 A.m11 A.m12 A.m13 B.m01 B.m11 B.m21 B.m31
  m12 := ivDot4 A.m10 A.m11 A.m12 A.m13 B.m02 B.m12 B.m22 B.m32
  m13 := ivDot4 A.m10 A.m11 A.m12 A.m13 B.m03 B.m13 B.m23 B.m33
  m20 := ivDot4 A.m20 A.m21 A.m22 A.m23 B.m00 B.m10 B.m20 B.m30
  m21 := ivDot4 A.m20 A.m21 A.m22 A.m23 B.m01 B.m11 B.m21 B.m31
  m22 := ivDot4 A.m20 A.m21 A.m22 A.m23 B.m02 B.m12 B.m22 B.m32
  m23 := ivDot4 A.m20 A.m21 A.m22 A.m23 B.m03 B.m13 B.m23 B.m33
  m30 := ivDot4 A.m30 A.m31 A.m32 A.m33 B.m00 B.m10 B.m20 B.m30
  m31 := ivDot4 A.m30 A.m31 A.m32 A.m33 B.m01 B.m11 B.m21 B.m31
  m32 := ivDot4 A.m30 A.m31 A.m32 A.m33 B.m02 B.m12 B.m22 B.m32
  m33 := ivDot4 A.m30 A.m31 A.m32 A.m33 B.m03 B.m13 B.m23 B.m33

theorem ivMatMul4_mem {A B : IVMat4}
    {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hX : IVMat4Mem A X) (hY : IVMat4Mem B Y) :
    IVMat4Mem (ivMatMul4 A B) (X * Y) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  obtain ⟨x00, hx00, hmx00⟩ := hX (a1, b1) (0, 0)
  obtain ⟨x01, hx01, hmx01⟩ := hX (a1, b1) (0, 1)
  obtain ⟨x10, hx10, hmx10⟩ := hX (a1, b1) (1, 0)
  obtain ⟨x11, hx11, hmx11⟩ := hX (a1, b1) (1, 1)
  obtain ⟨y00, hy00, hmy00⟩ := hY (0, 0) (a2, b2)
  obtain ⟨y01, hy01, hmy01⟩ := hY (0, 1) (a2, b2)
  obtain ⟨y10, hy10, hmy10⟩ := hY (1, 0) (a2, b2)
  obtain ⟨y11, hy11, hmy11⟩ := hY (1, 1) (a2, b2)
  refine ⟨(x00 * y00 + x01 * y01) + (x10 * y10 + x11 * y11),
    by simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hx00, hx01, hx10, hx11, hy00, hy01, hy10, hy11], ?_⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    exact ivAdd_mem (ivAdd_mem (ivMul_mem hmx00 hmy00) (ivMul_mem hmx01 hmy01))
      (ivAdd_mem (ivMul_mem hmx10 hmy10) (ivMul_mem hmx11 hmy11))

/-- Strict interval `4 × 4` block diagonal from two `2 × 2` interval matrices. -/
def ivBlockDiag2 (B0 B1 : IVMat2) : IVMat4 :=
  { m00 := B0.a00, m01 := B0.a01, m02 := ivZero, m03 := ivZero
    m10 := B0.a10, m11 := B0.a11, m12 := ivZero, m13 := ivZero
    m20 := ivZero, m21 := ivZero, m22 := B1.a00, m23 := B1.a01
    m30 := ivZero, m31 := ivZero, m32 := B1.a10, m33 := B1.a11 }

theorem ivBlockDiag2_mem {B0 B1 : IVMat2} {A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : IVMat2Mem B0 (A 0)) (h1 : IVMat2Mem B1 (A 1)) :
    IVMat4Mem (ivBlockDiag2 B0 B1) (blockDiagCQ A) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases a2
  · obtain ⟨r, hr, hmr⟩ := h0 b1 b2
    refine ⟨r, by simpa [blockDiagCQ] using hr, ?_⟩
    fin_cases b1 <;> fin_cases b2 <;> exact hmr
  · refine ⟨0, by simp [blockDiagCQ], ?_⟩
    fin_cases b1 <;> fin_cases b2 <;> exact ivZero_mem
  · refine ⟨0, by simp [blockDiagCQ], ?_⟩
    fin_cases b1 <;> fin_cases b2 <;> exact ivZero_mem
  · obtain ⟨r, hr, hmr⟩ := h1 b1 b2
    refine ⟨r, by simpa [blockDiagCQ] using hr, ?_⟩
    fin_cases b1 <;> fin_cases b2 <;> exact hmr

/-- Strict interval trace of a `4 × 4` matrix. -/
def ivTrace4 (A : IVMat4) : IV :=
  ivAdd (ivAdd A.m00 A.m11) (ivAdd A.m22 A.m33)

theorem ivTrace4_mem {A : IVMat4}
    {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hX : IVMat4Mem A X) :
    (ivTrace4 A).Mem X.trace.re := by
  obtain ⟨r00, hr00, hm00⟩ := hX (0, 0) (0, 0)
  obtain ⟨r01, hr01, hm01⟩ := hX (0, 1) (0, 1)
  obtain ⟨r10, hr10, hm10⟩ := hX (1, 0) (1, 0)
  obtain ⟨r11, hr11, hm11⟩ := hX (1, 1) (1, 1)
  have htr : X.trace.re = (r00 + r01) + (r10 + r11) := by
    simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, hr00, hr01, hr10, hr11]
  rw [htr]
  exact ivAdd_mem (ivAdd_mem hm00 hm01) (ivAdd_mem hm10 hm11)

/-- Strict interval matrix for `cliffU ⊗ₖ 1` on `Fin 2 × Fin 2`. -/
def cliffU4IV : IVMat4 :=
  let c3 := ivConst 3 5
  let c4 := ivConst 4 5
  let cm3 := ivConst (-3) 5
  { m00 := c3,     m01 := ivZero, m02 := c4,     m03 := ivZero
    m10 := ivZero, m11 := c3,     m12 := ivZero, m13 := c4
    m20 := c4,     m21 := ivZero, m22 := cm3,    m23 := ivZero
    m30 := ivZero, m31 := c4,     m32 := ivZero, m33 := cm3 }

theorem cliffU4IV_mem :
    IVMat4Mem cliffU4IV (cliffU ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2
  · exact ⟨3 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := 3) (den := 5) (by norm_num)⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨3 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := 3) (den := 5) (by norm_num)⟩
  · exact ⟨4 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := 4) (den := 5) (by norm_num)⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨4 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := 4) (den := 5) (by norm_num)⟩
  · exact ⟨4 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := 4) (den := 5) (by norm_num)⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨4 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := 4) (den := 5) (by norm_num)⟩
  · exact ⟨-3 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := -3) (den := 5) (by norm_num)⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨0, by simp [cliffU], ivZero_mem⟩
  · exact ⟨-3 / 5, by simp [cliffU]; norm_num, by simpa [cliffU4IV, IVMat4.get] using ivConst_mem (num := -3) (den := 5) (by norm_num)⟩

end IntervalArith

/-! ### `2 × 2` Spectral Functional Calculus and General Block/Gram Entropy Helpers -/

section Spectral2x2

/-- Exact `2 × 2` real-symmetric matrix power formula: for PSD `A = [[a, b], [b, d]]` with
distinct positive eigenvalues `0 < l2 < l1`, `matPow A r = c1 • A + c0 • 1`. -/
theorem matPow_real_fin2 {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef)
    {a b d r : ℝ} (ha : A 0 0 = (a : ℂ)) (hb01 : A 0 1 = (b : ℂ))
    (hb10 : A 1 0 = (b : ℂ)) (hd : A 1 1 = (d : ℂ))
    (hdet_pos : 0 < a * d - b ^ 2) (hdisc_pos : 0 < (a - d) ^ 2 + 4 * b ^ 2) :
    let D : ℝ := (a - d) ^ 2 + 4 * b ^ 2
    let l1 : ℝ := (a + d + Real.sqrt D) / 2
    let l2 : ℝ := (a + d - Real.sqrt D) / 2
    let c1 : ℝ := (l1 ^ r - l2 ^ r) / (l1 - l2)
    let c0 : ℝ := (l1 * l2 ^ r - l2 * l1 ^ r) / (l1 - l2)
    matPow A r = (c1 : ℂ) • A + (c0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro D l1 l2 c1 c0
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc_pos.le
  have hrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hdisc_pos
  have hl_diff : l1 - l2 = Real.sqrt D := by simp only [l1, l2]; ring
  have hl_prod : l1 * l2 = a * d - b ^ 2 := by
    simp only [l1, l2]; nlinarith [hsq]
  have hl_sum : l1 + l2 = a + d := by simp only [l1, l2]; ring
  have hsum_pos : 0 < a + d := by
    have htr : 0 ≤ A.trace.re := by
      have := hA.trace_nonneg
      exact (RCLike.nonneg_iff.mp this).1
    have htr_eq : A.trace.re = a + d := by
      simp [Matrix.trace, Fin.sum_univ_two, ha, hd]
    have hnn : 0 ≤ a + d := htr_eq ▸ htr
    have hneq : a + d ≠ 0 := by intro h0; nlinarith [hdet_pos, sq_nonneg b]
    exact lt_of_le_of_ne hnn hneq.symm
  have hl1_pos : 0 < l1 := by simp only [l1]; linarith
  have hl2_pos : 0 < l2 := by nlinarith [hl_prod, hdet_pos, hl1_pos]
  -- Eigenvalues of A lie in {l1, l2}
  have hchar : A.charpoly
      = (Polynomial.X - Polynomial.C (l1 : ℂ)) * (Polynomial.X - Polynomial.C (l2 : ℂ)) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      ha, hb01, hb10, hd]
    have h1 : (a : ℂ) + (d : ℂ) = (l1 : ℂ) + (l2 : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, hl_sum]
    have h2 : (a : ℂ) * (d : ℂ) - (b : ℂ) * (b : ℂ) = (l1 : ℂ) * (l2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1; nlinarith [hl_prod]
    rw [h1, h2, Polynomial.C_add, Polynomial.C_mul]; ring
  have hroots : A.charpoly.roots = {(l1 : ℂ), (l2 : ℂ)} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have heig_mem : ∀ i : Fin 2, hA.1.eigenvalues i = l1 ∨ hA.1.eigenvalues i = l2 := by
    intro i
    have hmem : ((hA.1.eigenvalues i : ℝ) : ℂ) ∈ A.charpoly.roots := by
      rw [hA.1.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hroots] at hmem
    rcases Multiset.mem_cons.mp hmem with h1 | h2
    · exact Or.inl (Complex.ofReal_inj.mp h1)
    · exact Or.inr (Complex.ofReal_inj.mp (Multiset.mem_singleton.mp h2))
  -- Spectral theorem expansion for matPow A r and for A
  let U : Matrix (Fin 2) (Fin 2) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_unit : U * Uᴴ = 1 := by
    have h := hA.1.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hspec_A : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hA.1.spectral_theorem
  have hpow_eq : matPow A r
      = U * Matrix.diagonal (fun i =>
          (((if 0 < hA.1.eigenvalues i then (hA.1.eigenvalues i) ^ r else 0 : ℝ) : ℂ))) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using matPow_eq_conj_diagonal hA.1 r
  have hdiag : Matrix.diagonal (fun i =>
        (((if 0 < hA.1.eigenvalues i then (hA.1.eigenvalues i) ^ r else 0 : ℝ) : ℂ)))
      = (c1 : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
        + (c0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have hne : l1 - l2 ≠ 0 := by linarith
      rcases heig_mem i with h | h <;> rw [h]
      · rw [ite_eq_left hl1_pos]
        simp only [c1, c0]; field_simp [hne]; ring
      · rw [ite_eq_left hl2_pos]
        simp only [c1, c0]; field_simp [hne]; ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hpow_eq, hdiag, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU_unit, ← hspec_A]

/-- Computable interval `2 × 2` matrix for `matPow ([[a,b],[b,d]] / sc) r` given brackets
`sqD`, `f1`, `f2` at scale `ivScale`. -/
def mat2PowIV (a b d sc : ℤ) (sqD f1 f2 : IV) : IVMat2 :=
  let sIV := ivConst (a + d) sc
  let l1 := ivDivNat (ivAdd sIV sqD) 2
  let l2 := ivDivNat (ivSub sIV sqD) 2
  let den := ivSub l1 l2
  let c1 := ivDiv (ivSub f1 f2) den
  let c0 := ivDiv (ivSub (ivMul l1 f2) (ivMul l2 f1)) den
  let m00 := ivAdd (ivMul c1 (ivConst a sc)) c0
  let m01 := ivMul c1 (ivConst b sc)
  let m11 := ivAdd (ivMul c1 (ivConst d sc)) c0
  { a00 := m00, a01 := m01, a10 := m01, a11 := m11 }

/-- Soundness of `mat2PowIV` for `r = 1 / k` (`k ≥ 1`). -/
theorem mat2PowIV_pos_sound {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef)
    (a b d sc : ℤ) {k : ℕ} (hk : 0 < k) (hsc : 0 < sc)
    (ha : A 0 0 = (((a : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hb01 : A 0 1 = (((b : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hb10 : A 1 0 = (((b : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hd : A 1 1 = (((d : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hdet : 0 < a * d - b ^ 2) (hdisc : 0 < (a - d) ^ 2 + 4 * b ^ 2)
    (sqD f1 f2 : IV)
    (hsq_lo_nn : 0 ≤ sqD.lo) (hsq_hi_nn : 0 ≤ sqD.hi)
    (hsq_lo : (sqD.lo * sc) ^ 2 ≤ ((a - d) ^ 2 + 4 * b ^ 2) * ivScale ^ 2)
    (hsq_hi : ((a - d) ^ 2 + 4 * b ^ 2) * ivScale ^ 2 ≤ (sqD.hi * sc) ^ 2)
    (hden_pos : 0 < (ivSub (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2)
        (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2)).lo)
    (hf1_lo_nn : 0 ≤ f1.lo) (hf1_hi_nn : 0 ≤ f1.hi)
    (hf2_lo_nn : 0 ≤ f2.lo) (hf2_hi_nn : 0 ≤ f2.hi)
    (hf1_lo : f1.lo ^ k ≤ (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).lo * ivScale ^ (k - 1))
    (hf1_hi : (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).hi * ivScale ^ (k - 1) ≤ f1.hi ^ k)
    (hf2_lo : f2.lo ^ k ≤ (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).lo * ivScale ^ (k - 1))
    (hf2_hi : (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).hi * ivScale ^ (k - 1) ≤ f2.hi ^ k) :
    IVMat2Mem (mat2PowIV a b d sc sqD f1 f2) (matPow A ((1 : ℝ) / (k : ℝ))) := by
  have hscr : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
  have hS := ivScale_real_pos
  have hdet_r : 0 < ((a : ℝ) / sc) * ((d : ℝ) / sc) - ((b : ℝ) / sc) ^ 2 := by
    have h1 : (0 : ℝ) < (a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2 := by exact_mod_cast hdet
    have heq : ((a : ℝ) / sc) * ((d : ℝ) / sc) - ((b : ℝ) / sc) ^ 2
        = ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2) / (sc : ℝ) ^ 2 := by ring
    rw [heq]; positivity
  have hdisc_r : 0 < (((a : ℝ) / sc) - ((d : ℝ) / sc)) ^ 2 + 4 * ((b : ℝ) / sc) ^ 2 := by
    have h1 : (0 : ℝ) < ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2 := by exact_mod_cast hdisc
    have heq : (((a : ℝ) / sc) - ((d : ℝ) / sc)) ^ 2 + 4 * ((b : ℝ) / sc) ^ 2
        = (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) / (sc : ℝ) ^ 2 := by ring
    rw [heq]; positivity
  have hpow := matPow_real_fin2 hA ha hb01 hb10 hd hdet_r hdisc_r (r := (1 : ℝ) / (k : ℝ))
  set D : ℝ := (((a : ℝ) / sc) - ((d : ℝ) / sc)) ^ 2 + 4 * ((b : ℝ) / sc) ^ 2
  set l1 : ℝ := ((a : ℝ) / sc + (d : ℝ) / sc + Real.sqrt D) / 2
  set l2 : ℝ := ((a : ℝ) / sc + (d : ℝ) / sc - Real.sqrt D) / 2
  change matPow A ((1 : ℝ) / (k : ℝ))
      = ((((l1 ^ ((1 : ℝ) / (k : ℝ)) - l2 ^ ((1 : ℝ) / (k : ℝ))) / (l1 - l2) : ℝ) : ℂ)) • A
        + ((((l1 * l2 ^ ((1 : ℝ) / (k : ℝ)) - l2 * l1 ^ ((1 : ℝ) / (k : ℝ))) / (l1 - l2) : ℝ) : ℂ))
          • (1 : Matrix (Fin 2) (Fin 2) ℂ) at hpow
  have hsqD_mem : sqD.Mem (Real.sqrt D) := by
    have hD_eq : D = (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) / (sc : ℝ) ^ 2 := by
      simp only [D]; ring
    constructor
    · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hsq_lo_nn) hS.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [hD_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : ((sqD.lo : ℝ) * (sc : ℝ)) ^ 2 ≤ (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (ivScale : ℝ) ^ 2 := by
        exact_mod_cast hsq_lo
      linarith [show (sqD.lo : ℝ) ^ 2 * (sc : ℝ) ^ 2 = ((sqD.lo : ℝ) * (sc : ℝ)) ^ 2 by ring]
    · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hsq_hi_nn) hS.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [hD_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (ivScale : ℝ) ^ 2 ≤ ((sqD.hi : ℝ) * (sc : ℝ)) ^ 2 := by
        exact_mod_cast hsq_hi
      linarith [show (sqD.hi : ℝ) ^ 2 * (sc : ℝ) ^ 2 = ((sqD.hi : ℝ) * (sc : ℝ)) ^ 2 by ring]
  have hs_mem : (ivConst (a + d) sc).Mem ((a : ℝ) / sc + (d : ℝ) / sc) := by
    have := ivConst_mem (num := a + d) hsc
    push_cast at this; rwa [add_div] at this
  have hl1_mem : (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).Mem l1 := by
    simpa [l1] using ivDivNat_mem (n := 2) (by norm_num) (ivAdd_mem hs_mem hsqD_mem)
  have hl2_mem : (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).Mem l2 := by
    simpa [l2] using ivDivNat_mem (n := 2) (by norm_num) (ivSub_mem hs_mem hsqD_mem)
  have hrpow_mem : ∀ {x : ℝ} {Ix If : IV}, 0 ≤ x → Ix.Mem x → 0 ≤ If.lo → 0 ≤ If.hi →
      If.lo ^ k ≤ Ix.lo * ivScale ^ (k - 1) → Ix.hi * ivScale ^ (k - 1) ≤ If.hi ^ k →
      If.Mem (x ^ ((1 : ℝ) / (k : ℝ))) := by
    intro x Ix If hx_nn hIx hlo_nn hhi_nn hlo hhi
    have hpow_k : (x ^ ((1 : ℝ) / (k : ℝ))) ^ k = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn, one_div_mul_cancel (by positivity), Real.rpow_one]
    have hxr_nn : 0 ≤ x ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_nonneg hx_nn _
    have hSk : (ivScale : ℝ) ^ k = (ivScale : ℝ) * (ivScale : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    constructor
    · by_contra hlt; push Not at hlt
      have hpow_lt : (x ^ ((1 : ℝ) / (k : ℝ))) ^ k < ((If.lo : ℝ) / (ivScale : ℝ)) ^ k :=
        pow_lt_pow_left₀ hlt hxr_nn (by omega)
      rw [hpow_k, div_pow, lt_div_iff₀ (by positivity)] at hpow_lt
      have hlo_r : (If.lo : ℝ) ^ k ≤ (Ix.lo : ℝ) * (ivScale : ℝ) ^ (k - 1) := by exact_mod_cast hlo
      have hx_lo : (Ix.lo : ℝ) ≤ x * (ivScale : ℝ) := (div_le_iff₀ hS).mp hIx.1
      have h1 : (If.lo : ℝ) ^ k ≤ x * (ivScale : ℝ) ^ k := by
        rw [hSk]; nlinarith [pow_nonneg hS.le (k - 1)]
      linarith
    · by_contra hlt; push Not at hlt
      have hpow_lt : ((If.hi : ℝ) / (ivScale : ℝ)) ^ k < (x ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
        pow_lt_pow_left₀ hlt (div_nonneg (by exact_mod_cast hhi_nn) hS.le) (by omega)
      rw [hpow_k, div_pow, div_lt_iff₀ (by positivity)] at hpow_lt
      have hhi_r : (Ix.hi : ℝ) * (ivScale : ℝ) ^ (k - 1) ≤ (If.hi : ℝ) ^ k := by exact_mod_cast hhi
      have hx_hi : x * (ivScale : ℝ) ≤ (Ix.hi : ℝ) := (le_div_iff₀ hS).mp hIx.2
      have h1 : x * (ivScale : ℝ) ^ k ≤ (If.hi : ℝ) ^ k := by
        rw [hSk]; nlinarith [pow_nonneg hS.le (k - 1)]
      linarith
  have hl1_pos : 0 < l1 := by
    have htr : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp hA.trace_nonneg).1
    have htr_eq : A.trace.re = (a : ℝ) / sc + (d : ℝ) / sc := by
      simp [Matrix.trace, Fin.sum_univ_two, ha, hd]
    have hrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hdisc_r
    simp only [l1]; linarith
  have hl2_pos : 0 < l2 := by
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc_r.le
    have hprod : l1 * l2 = ((a : ℝ) / sc) * ((d : ℝ) / sc) - ((b : ℝ) / sc) ^ 2 := by
      simp only [l1, l2]; nlinarith [hsq]
    nlinarith
  have hf1_mem := hrpow_mem hl1_pos.le hl1_mem hf1_lo_nn hf1_hi_nn hf1_lo hf1_hi
  have hf2_mem := hrpow_mem hl2_pos.le hl2_mem hf2_lo_nn hf2_hi_nn hf2_lo hf2_hi
  have hden_mem := ivSub_mem hl1_mem hl2_mem
  have hc1_mem := ivDiv_mem hden_pos (ivSub_mem hf1_mem hf2_mem) hden_mem
  have hc0_mem := ivDiv_mem hden_pos
    (ivSub_mem (ivMul_mem hl1_mem hf2_mem) (ivMul_mem hl2_mem hf1_mem)) hden_mem
  intro i j
  rw [hpow]
  fin_cases i <;> fin_cases j
  · refine ⟨_, ?_, ivAdd_mem (ivMul_mem hc1_mem (ivConst_mem hsc)) hc0_mem⟩
    change _ * A 0 0 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = _
    rw [ha, Matrix.one_apply_eq]; push_cast; ring
  · refine ⟨_, ?_, ivMul_mem hc1_mem (ivConst_mem hsc)⟩
    change _ * A 0 1 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = _
    rw [hb01, Matrix.one_apply_ne (by decide)]; push_cast; ring
  · refine ⟨_, ?_, ivMul_mem hc1_mem (ivConst_mem hsc)⟩
    change _ * A 1 0 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _
    rw [hb10, Matrix.one_apply_ne (by decide)]; push_cast; ring
  · refine ⟨_, ?_, ivAdd_mem (ivMul_mem hc1_mem (ivConst_mem hsc)) hc0_mem⟩
    change _ * A 1 1 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = _
    rw [hd, Matrix.one_apply_eq]; push_cast; ring

/-- Soundness of `mat2PowIV` for `r = -(1 / (2 * k))` (`k ≥ 1`). -/
theorem mat2PowIV_neg_sound {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef)
    (a b d sc : ℤ) {k : ℕ} (hk : 0 < k) (hsc : 0 < sc)
    (ha : A 0 0 = (((a : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hb01 : A 0 1 = (((b : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hb10 : A 1 0 = (((b : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hd : A 1 1 = (((d : ℝ) / (sc : ℝ) : ℝ) : ℂ))
    (hdet : 0 < a * d - b ^ 2) (hdisc : 0 < (a - d) ^ 2 + 4 * b ^ 2)
    (sqD f1 f2 : IV)
    (hsq_lo_nn : 0 ≤ sqD.lo) (hsq_hi_nn : 0 ≤ sqD.hi)
    (hsq_lo : (sqD.lo * sc) ^ 2 ≤ ((a - d) ^ 2 + 4 * b ^ 2) * ivScale ^ 2)
    (hsq_hi : ((a - d) ^ 2 + 4 * b ^ 2) * ivScale ^ 2 ≤ (sqD.hi * sc) ^ 2)
    (hden_pos : 0 < (ivSub (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2)
        (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2)).lo)
    (hl2_lo_pos : 0 < (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).lo)
    (hf1_lo_nn : 0 ≤ f1.lo) (hf1_hi_nn : 0 ≤ f1.hi)
    (hf2_lo_nn : 0 ≤ f2.lo) (hf2_hi_nn : 0 ≤ f2.hi)
    (hf1_lo : f1.lo ^ (2 * k) * (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).hi ≤ ivScale ^ (2 * k + 1))
    (hf1_hi : ivScale ^ (2 * k + 1) ≤ f1.hi ^ (2 * k) * (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).lo)
    (hf2_lo : f2.lo ^ (2 * k) * (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).hi ≤ ivScale ^ (2 * k + 1))
    (hf2_hi : ivScale ^ (2 * k + 1) ≤ f2.hi ^ (2 * k) * (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).lo) :
    IVMat2Mem (mat2PowIV a b d sc sqD f1 f2) (matPow A (-(1 : ℝ) / (2 * (k : ℝ)))) := by
  have hscr : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
  have hS := ivScale_real_pos
  have hdet_r : 0 < ((a : ℝ) / sc) * ((d : ℝ) / sc) - ((b : ℝ) / sc) ^ 2 := by
    have h1 : (0 : ℝ) < (a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2 := by exact_mod_cast hdet
    have heq : ((a : ℝ) / sc) * ((d : ℝ) / sc) - ((b : ℝ) / sc) ^ 2
        = ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2) / (sc : ℝ) ^ 2 := by ring
    rw [heq]; positivity
  have hdisc_r : 0 < (((a : ℝ) / sc) - ((d : ℝ) / sc)) ^ 2 + 4 * ((b : ℝ) / sc) ^ 2 := by
    have h1 : (0 : ℝ) < ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2 := by exact_mod_cast hdisc
    have heq : (((a : ℝ) / sc) - ((d : ℝ) / sc)) ^ 2 + 4 * ((b : ℝ) / sc) ^ 2
        = (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) / (sc : ℝ) ^ 2 := by ring
    rw [heq]; positivity
  have hpow := matPow_real_fin2 hA ha hb01 hb10 hd hdet_r hdisc_r (r := -(1 : ℝ) / (2 * (k : ℝ)))
  set D : ℝ := (((a : ℝ) / sc) - ((d : ℝ) / sc)) ^ 2 + 4 * ((b : ℝ) / sc) ^ 2
  set l1 : ℝ := ((a : ℝ) / sc + (d : ℝ) / sc + Real.sqrt D) / 2
  set l2 : ℝ := ((a : ℝ) / sc + (d : ℝ) / sc - Real.sqrt D) / 2
  change matPow A (-(1 : ℝ) / (2 * (k : ℝ)))
      = ((((l1 ^ (-(1 : ℝ) / (2 * (k : ℝ))) - l2 ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / (l1 - l2) : ℝ) : ℂ)) • A
        + ((((l1 * l2 ^ (-(1 : ℝ) / (2 * (k : ℝ))) - l2 * l1 ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / (l1 - l2) : ℝ) : ℂ))
          • (1 : Matrix (Fin 2) (Fin 2) ℂ) at hpow
  have hsqD_mem : sqD.Mem (Real.sqrt D) := by
    have hD_eq : D = (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) / (sc : ℝ) ^ 2 := by
      simp only [D]; ring
    constructor
    · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hsq_lo_nn) hS.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [hD_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : ((sqD.lo : ℝ) * (sc : ℝ)) ^ 2 ≤ (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (ivScale : ℝ) ^ 2 := by
        exact_mod_cast hsq_lo
      linarith [show (sqD.lo : ℝ) ^ 2 * (sc : ℝ) ^ 2 = ((sqD.lo : ℝ) * (sc : ℝ)) ^ 2 by ring]
    · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hsq_hi_nn) hS.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [hD_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (ivScale : ℝ) ^ 2 ≤ ((sqD.hi : ℝ) * (sc : ℝ)) ^ 2 := by
        exact_mod_cast hsq_hi
      linarith [show (sqD.hi : ℝ) ^ 2 * (sc : ℝ) ^ 2 = ((sqD.hi : ℝ) * (sc : ℝ)) ^ 2 by ring]
  have hs_mem : (ivConst (a + d) sc).Mem ((a : ℝ) / sc + (d : ℝ) / sc) := by
    have := ivConst_mem (num := a + d) hsc
    push_cast at this; rwa [add_div] at this
  have hl1_mem : (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).Mem l1 := by
    simpa [l1] using ivDivNat_mem (n := 2) (by norm_num) (ivAdd_mem hs_mem hsqD_mem)
  have hl2_mem : (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).Mem l2 := by
    simpa [l2] using ivDivNat_mem (n := 2) (by norm_num) (ivSub_mem hs_mem hsqD_mem)
  have hrpow_mem : ∀ {x : ℝ} {Ix If : IV}, 0 < x → Ix.Mem x → 0 < Ix.lo → 0 ≤ If.lo → 0 ≤ If.hi →
      If.lo ^ (2 * k) * Ix.hi ≤ ivScale ^ (2 * k + 1) →
      ivScale ^ (2 * k + 1) ≤ If.hi ^ (2 * k) * Ix.lo →
      If.Mem (x ^ (-(1 : ℝ) / (2 * (k : ℝ)))) := by
    intro x Ix If hx_pos hIx hIx_pos hlo_nn hhi_nn hlo hhi
    have hpow_2k : (x ^ (-(1 : ℝ) / (2 * (k : ℝ)))) ^ (2 * k) * x = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      have hexp : -(1 : ℝ) / (2 * (k : ℝ)) * ((2 * k : ℕ) : ℝ) = -1 := by
        push_cast; field_simp [(show (k : ℝ) ≠ 0 by positivity)]
      rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hx_pos.ne']
    have hxr_nn : 0 ≤ x ^ (-(1 : ℝ) / (2 * (k : ℝ))) := Real.rpow_nonneg hx_pos.le _
    constructor
    · by_contra hlt; push Not at hlt
      have hpow_lt : (x ^ (-(1 : ℝ) / (2 * (k : ℝ)))) ^ (2 * k) < ((If.lo : ℝ) / (ivScale : ℝ)) ^ (2 * k) :=
        pow_lt_pow_left₀ hlt hxr_nn (by omega)
      have hmul_lt : 1 < ((If.lo : ℝ) / (ivScale : ℝ)) ^ (2 * k) * x := by
        rw [← hpow_2k]; exact mul_lt_mul_of_pos_right hpow_lt hx_pos
      rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hmul_lt
      have hlo_r : (If.lo : ℝ) ^ (2 * k) * (Ix.hi : ℝ) ≤ (ivScale : ℝ) ^ (2 * k + 1) := by
        exact_mod_cast hlo
      have hx_hi : x * (ivScale : ℝ) ≤ (Ix.hi : ℝ) := (le_div_iff₀ hS).mp hIx.2
      have h1 : (If.lo : ℝ) ^ (2 * k) * (x * (ivScale : ℝ)) ≤ (ivScale : ℝ) ^ (2 * k + 1) := by
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (If.lo : ℝ) by exact_mod_cast hlo_nn) (2 * k)]
      rw [pow_succ] at h1
      nlinarith
    · by_contra hlt; push Not at hlt
      have hpow_lt : ((If.hi : ℝ) / (ivScale : ℝ)) ^ (2 * k) < (x ^ (-(1 : ℝ) / (2 * (k : ℝ)))) ^ (2 * k) :=
        pow_lt_pow_left₀ hlt (div_nonneg (by exact_mod_cast hhi_nn) hS.le) (by omega)
      have hmul_lt : ((If.hi : ℝ) / (ivScale : ℝ)) ^ (2 * k) * x < 1 := by
        rw [← hpow_2k]; exact mul_lt_mul_of_pos_right hpow_lt hx_pos
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hmul_lt
      have hhi_r : (ivScale : ℝ) ^ (2 * k + 1) ≤ (If.hi : ℝ) ^ (2 * k) * (Ix.lo : ℝ) := by
        exact_mod_cast hhi
      have hx_lo : (Ix.lo : ℝ) ≤ x * (ivScale : ℝ) := (div_le_iff₀ hS).mp hIx.1
      have h1 : (ivScale : ℝ) ^ (2 * k + 1) ≤ (If.hi : ℝ) ^ (2 * k) * (x * (ivScale : ℝ)) := by
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (If.hi : ℝ) by exact_mod_cast hhi_nn) (2 * k)]
      rw [pow_succ] at h1
      nlinarith
  have hl1_pos : 0 < l1 := by
    have htr : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp hA.trace_nonneg).1
    have htr_eq : A.trace.re = (a : ℝ) / sc + (d : ℝ) / sc := by
      simp [Matrix.trace, Fin.sum_univ_two, ha, hd]
    have hrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hdisc_r
    simp only [l1]; linarith
  have hl2_pos : 0 < l2 := by
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc_r.le
    have hprod : l1 * l2 = ((a : ℝ) / sc) * ((d : ℝ) / sc) - ((b : ℝ) / sc) ^ 2 := by
      simp only [l1, l2]; nlinarith [hsq]
    nlinarith
  have hl1_lo_pos : 0 < (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).lo := by
    have hden' : 0 < (ivDivNat (ivAdd (ivConst (a + d) sc) sqD) 2).lo
        - (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).hi := hden_pos
    have hl2_le : (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).lo
        ≤ (ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).hi := by
      have h1 : ((ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).lo : ℝ) / (ivScale : ℝ)
          ≤ ((ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).hi : ℝ) / (ivScale : ℝ) :=
        le_trans hl2_mem.1 hl2_mem.2
      have h2 : ((ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).lo : ℝ)
          ≤ ((ivDivNat (ivSub (ivConst (a + d) sc) sqD) 2).hi : ℝ) :=
        (div_le_div_iff_of_pos_right hS).mp h1
      exact_mod_cast h2
    linarith [hden', hl2_le, hl2_lo_pos]
  have hf1_mem := hrpow_mem hl1_pos hl1_mem hl1_lo_pos hf1_lo_nn hf1_hi_nn hf1_lo hf1_hi
  have hf2_mem := hrpow_mem hl2_pos hl2_mem hl2_lo_pos hf2_lo_nn hf2_hi_nn hf2_lo hf2_hi
  have hden_mem := ivSub_mem hl1_mem hl2_mem
  have hc1_mem := ivDiv_mem hden_pos (ivSub_mem hf1_mem hf2_mem) hden_mem
  have hc0_mem := ivDiv_mem hden_pos
    (ivSub_mem (ivMul_mem hl1_mem hf2_mem) (ivMul_mem hl2_mem hf1_mem)) hden_mem
  intro i j
  rw [hpow]
  fin_cases i <;> fin_cases j
  · refine ⟨_, ?_, ivAdd_mem (ivMul_mem hc1_mem (ivConst_mem hsc)) hc0_mem⟩
    change _ * A 0 0 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = _
    rw [ha, Matrix.one_apply_eq]; push_cast; ring
  · refine ⟨_, ?_, ivMul_mem hc1_mem (ivConst_mem hsc)⟩
    change _ * A 0 1 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = _
    rw [hb01, Matrix.one_apply_ne (by decide)]; push_cast; ring
  · refine ⟨_, ?_, ivMul_mem hc1_mem (ivConst_mem hsc)⟩
    change _ * A 1 0 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _
    rw [hb10, Matrix.one_apply_ne (by decide)]; push_cast; ring
  · refine ⟨_, ?_, ivAdd_mem (ivMul_mem hc1_mem (ivConst_mem hsc)) hc0_mem⟩
    change _ * A 1 1 + _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = _
    rw [hd, Matrix.one_apply_eq]; push_cast; ring

/-- Positive-definiteness of a `2 × 2` real symmetric matrix with `a > 0` and `a * d - b ^ 2 > 0`. -/
theorem posDef_real_fin2 {A : Matrix (Fin 2) (Fin 2) ℂ} {a b d : ℝ}
    (ha_eq : A 0 0 = (a : ℂ)) (hb01 : A 0 1 = (b : ℂ))
    (hb10 : A 1 0 = (b : ℂ)) (hd_eq : A 1 1 = (d : ℂ))
    (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) : A.PosDef := by
  have hH : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha_eq, hb01, hb10, hd_eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have hv : star x ⬝ᵥ A.mulVec x
      = ((a * ‖x 0‖ ^ 2 + d * ‖x 1‖ ^ 2 + 2 * b * (star (x 0) * x 1).re : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ha_eq, hb01, hb10, hd_eq,
      Pi.star_apply, Complex.star_def]
    have h0 : (starRingEnd ℂ) (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : (starRingEnd ℂ) (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcross : (starRingEnd ℂ) (x 0) * x 1 + (starRingEnd ℂ) (x 1) * x 0
        = ((2 * ((starRingEnd ℂ) (x 0) * x 1).re : ℝ) : ℂ) := by
      have hc : (starRingEnd ℂ) (x 1) * x 0 = (starRingEnd ℂ) ((starRingEnd ℂ) (x 0) * x 1) := by
        simp [mul_comm]
      rw [hc, Complex.add_conj]
    push_cast at hcross
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (a : ℂ) * h0 + (d : ℂ) * h1 + (b : ℂ) * hcross
  rw [hv, Complex.zero_lt_real]
  have hcs : |(star (x 0) * x 1).re| ≤ ‖x 0‖ * ‖x 1‖ := by
    calc |(star (x 0) * x 1).re| ≤ ‖star (x 0) * x 1‖ := Complex.abs_re_le_norm _
      _ = ‖x 0‖ * ‖x 1‖ := by simp
  have hre_ge : -(‖x 0‖ * ‖x 1‖) ≤ (star (x 0) * x 1).re ∧
      (star (x 0) * x 1).re ≤ ‖x 0‖ * ‖x 1‖ := abs_le.mp hcs
  have hnorm_pos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    by_contra h0; push Not at h0
    have hn0 : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have hn1 : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    apply hx; ext i; fin_cases i
    · exact norm_eq_zero.mp hn0
    · exact norm_eq_zero.mp hn1
  have hquad : a * (a * ‖x 0‖ ^ 2 + d * ‖x 1‖ ^ 2 + 2 * b * (star (x 0) * x 1).re)
      ≥ (a * ‖x 0‖ - |b| * ‖x 1‖) ^ 2 + (a * d - b ^ 2) * ‖x 1‖ ^ 2 := by
    have hmul : b * (star (x 0) * x 1).re ≥ -(|b| * (‖x 0‖ * ‖x 1‖)) := by
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb]; nlinarith
      · rw [abs_of_neg hb]; nlinarith
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have hpos_num : 0 < (a * ‖x 0‖ - |b| * ‖x 1‖) ^ 2 + (a * d - b ^ 2) * ‖x 1‖ ^ 2 := by
    by_cases hx1 : ‖x 1‖ = 0
    · have hx0 : 0 < ‖x 0‖ := by
        have : 0 < ‖x 0‖ ^ 2 := by nlinarith [hx1]
        nlinarith [norm_nonneg (x 0)]
      rw [hx1]; nlinarith [mul_pos ha hx0]
    · have hx1p : 0 < ‖x 1‖ ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (a * ‖x 0‖ - |b| * ‖x 1‖)]
  nlinarith

/-- General block-diagonal `dephaseLeft` entropy for any finite `α` and `β`. -/
theorem vonNeumannEntropy_dephaseLeft_sum {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Density (α × β)) :
    vonNeumannEntropy (dephaseLeftDensity ρ)
      = ∑ a : α, -((Matrix.of fun b₁ b₂ => ρ.val (a, b₁) (a, b₂))
            * matLog (Matrix.of fun b₁ b₂ => ρ.val (a, b₁) (a, b₂))).trace.re := by
  let A : α → Matrix β β ℂ := fun a => Matrix.of fun b₁ b₂ => ρ.val (a, b₁) (a, b₂)
  have hA : ∀ a, (A a).IsHermitian := fun a => by
    ext b₁ b₂; simpa [A] using congrFun (congrFun ρ.isHermitian.eq (a, b₁)) (a, b₂)
  have hEq : (dephaseLeftDensity ρ).val = blockDiagCQ A := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h : a₁ = a₂ <;> simp [dephaseLeftDensity, dephaseLeft, blockDiagCQ, A, h]
  have hlog : matLog (blockDiagCQ A) = blockDiagCQ (fun a => matLog (A a)) := by
    exact matLog_blockDiagCQ hA
  rw [vonNeumannEntropy_eq_neg_trace, hEq, hlog]
  have hmul : blockDiagCQ A * blockDiagCQ (fun a => matLog (A a))
      = blockDiagCQ (fun a => A a * matLog (A a)) := blockDiagCQ_mul _ _
  rw [hmul]
  have htr : (blockDiagCQ (fun a => A a * matLog (A a))).trace
      = ∑ a : α, (A a * matLog (A a)).trace := by
    simp [Matrix.trace, Fintype.sum_prod_type, blockDiagCQ]
  rw [htr, Complex.re_sum, ← Finset.sum_neg_distrib]

/-- General rank-2 Gram entropy lemma: `S(c • (L * Lᴴ)) = -Tr((c • (Lᴴ * L)) log (c • (Lᴴ * L)))`
for any `n ≥ 1` (`Fintype α` with `2 ≤ Fintype.card (α × Fin 2)`). -/
theorem vonNeumannEntropy_gram_general {α : Type} [Fintype α] [DecidableEq α]
    (a0 : α) (L : Matrix (α × Fin 2) (Fin 2) ℂ) {c : ℝ} (hc : 0 < c)
    (ρ : Density (α × Fin 2)) (hval : ρ.val = (c : ℂ) • (L * Lᴴ)) :
    vonNeumannEntropy ρ = -(((c : ℂ) • (Lᴴ * L)) * matLog ((c : ℂ) • (Lᴴ * L))).trace.re := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • (Lᴴ * L)
  have hGpsd : G.PosSemidef := by
    have hsm : G = c • (Lᴴ * (1 : Matrix (α × Fin 2) (α × Fin 2) ℂ) * (Lᴴ)ᴴ) := by
      ext i j; simp [G, Complex.real_smul, Matrix.mul_one]
    rw [hsm]; exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same Lᴴ).smul hc.le
  let A : Matrix (α × Fin 2) (α × Fin 2) ℂ :=
    Matrix.of fun p q => if q.1 = a0 then (c : ℂ) * L p q.2 else 0
  let B : Matrix (α × Fin 2) (α × Fin 2) ℂ :=
    Matrix.of fun p q => if p.1 = a0 then Lᴴ p.2 q else 0
  have hAB : A * B = ρ.val := by
    rw [hval]; ext p q
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a0]
    · simp only [ite_true, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    · intro a _ ha; exact Finset.sum_eq_zero fun k _ => by simp [ha]
    · simp
  have hBA : B * A = blockDiagCQ (fun a : α => if a = a0 then G else 0) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases h1 : a₁ = a0 <;> by_cases h2 : a₂ = a0
    · subst h1; subst h2
      simp [A, B, G, blockDiagCQ, Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
    · simp [A, B, blockDiagCQ, Matrix.mul_apply, h1, h2, Ne.symm h2]
    · simp [A, B, blockDiagCQ, Matrix.mul_apply, h1, h2]
    · by_cases h12 : a₁ = a₂
      · subst h12; simp [A, B, blockDiagCQ, Matrix.mul_apply, h1]
      · simp [A, B, blockDiagCQ, Matrix.mul_apply, h1, h12]
  let rest := {a : α // a ≠ a0} × Fin 2
  let e : (α × Fin 2) ≃ (Fin 2 ⊕ rest) :=
    { toFun := fun p => if h : p.1 = a0 then Sum.inl p.2 else Sum.inr (⟨p.1, h⟩, p.2)
      invFun := fun s => match s with | Sum.inl b => (a0, b) | Sum.inr (⟨a, _⟩, b) => (a, b)
      left_inv := fun ⟨a, b⟩ => by by_cases h : a = a0 <;> simp [h]
      right_inv := fun s => by
        rcases s with b | ⟨⟨a, ha⟩, b⟩
        · simp
        · simp [ha] }
  have hchar : ρ.val.charpoly = Polynomial.X ^ (Fintype.card rest) * G.charpoly := by
    rw [← hAB, Matrix.charpoly_mul_comm, hBA]
    have hre : Matrix.reindex e e (blockDiagCQ (fun a : α => if a = a0 then G else 0))
        = Matrix.fromBlocks G 0 0 (0 : Matrix rest rest ℂ) := by
      ext s t
      rcases s with b₁ | ⟨⟨a₁, ha₁⟩, b₁⟩ <;> rcases t with b₂ | ⟨⟨a₂, ha₂⟩, b₂⟩
      · simp [e, blockDiagCQ]
      · simp [e, blockDiagCQ, ha₂.symm]
      · simp [e, blockDiagCQ, ha₁]
      · by_cases h12 : a₁ = a₂
        · subst h12; simp [e, blockDiagCQ, ha₁]
        · simp [e, blockDiagCQ, h12]
    rw [← Matrix.charpoly_reindex e, hre, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero, mul_comm]
  have hroots : ρ.val.charpoly.roots = G.charpoly.roots + Multiset.replicate (Fintype.card rest) 0 := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) G.charpoly_monic.ne_zero),
      Polynomial.roots_pow, Polynomial.roots_X, add_comm]
    simp [Multiset.nsmul_singleton]
  have heig : Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues)
      (Finset.univ : Finset (α × Fin 2)).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ hGpsd.1.eigenvalues)
          (Finset.univ : Finset (Fin 2)).val + Multiset.replicate (Fintype.card rest) 0 := by
    rw [← ρ.isHermitian.roots_charpoly_eq_eigenvalues, ← hGpsd.1.roots_charpoly_eq_eigenvalues,
      hroots]
  have hmap := congrArg (Multiset.sum ∘ Multiset.map (fun w : ℂ => Real.negMulLog w.re)) heig
  simp only [Function.comp_apply, Multiset.map_map, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Complex.zero_re, Real.negMulLog_zero, Multiset.sum_replicate,
    nsmul_zero, add_zero] at hmap
  rw [vonNeumannEntropy, trace_mul_matLog_self hGpsd.1, ← Complex.ofReal_sum, Complex.ofReal_re,
    ← Finset.sum_neg_distrib]
  have hfn1 : ∀ i : α × Fin 2, Real.negMulLog (ρ.isHermitian.eigenvalues i)
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues)) i :=
    fun i => by simp
  have hfn2 : ∀ i : Fin 2, -(hGpsd.1.eigenvalues i * Real.log (hGpsd.1.eigenvalues i))
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ hGpsd.1.eigenvalues)) i :=
    fun i => by simp [Real.negMulLog]
  simp_rw [hfn1, hfn2]
  exact hmap

/-- Local copy of `witnessEntQ_posDen` (to leave Piece 1 `QuantumCatalysisCert.lean` untouched). -/
private theorem witnessEntQ_posDen' {a d scale tn td : ℤ} {hi : Bool}
    (hs : 0 < scale) (htd : 0 < td)
    (hl1_0 : 0 < (a + d) * td + tn) (hl1_1 : (a + d) * td + tn ≤ 2 * scale * td)
    (hl2_0 : 0 < (a + d) * td - tn) (hl2_1 : (a + d) * td - tn ≤ 2 * scale * td) :
    (witnessEntQ a d scale tn td hi).posDen := by
  have hd : (0 : ℤ) < 2 * scale * td := by positivity
  unfold witnessEntQ
  cases hi
  · exact Q.posDen_add (Q.posDen_mul hd (Q.posDen_negLogLo hl1_0 hl1_1))
      (Q.posDen_mul hd (Q.posDen_negLogLo hl2_0 hl2_1))
  · exact Q.posDen_add (Q.posDen_mul hd (Q.posDen_negLogHi hl1_0 hl1_1))
      (Q.posDen_mul hd (Q.posDen_negLogHi hl2_0 hl2_1))

/-- Local copy of `block_ent_le` for `2 × 2` integer blocks. -/
private theorem block_ent_le' {a b d scale tn td : ℤ} (hs : 0 < scale) (htd : 0 < td)
    (htn : 0 ≤ tn) (hlo_sq : tn ^ 2 ≤ ((a - d) ^ 2 + 4 * b ^ 2) * td ^ 2)
    (hstrict : (a - d) ^ 2 + 4 * b ^ 2 < (a + d) ^ 2)
    (hl1_0 : 0 < (a + d) * td + tn) (hl1_1 : (a + d) * td + tn ≤ 2 * scale * td)
    (hl2_0 : 0 < (a + d) * td - tn) (hl2_1 : (a + d) * td - tn ≤ 2 * scale * td) :
    Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2)
      + Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2)
      ≤ (witnessEntQ a d scale tn td true).toReal := by
  have hsr : (0 : ℝ) < scale := by exact_mod_cast hs
  have htdr : (0 : ℝ) < td := by exact_mod_cast htd
  set D : ℝ := ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2
  have hsqrt_scale : Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)
      = Real.sqrt D / (scale : ℝ) := by
    have hEq : ((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2 = D / (scale : ℝ) ^ 2 := by
      simp only [D]; field_simp [hsr.ne']
    rw [hEq, Real.sqrt_div (by positivity), Real.sqrt_sq hsr.le]
  rw [hsqrt_scale]
  have hapd_pos : (0 : ℝ) < (a : ℝ) + (d : ℝ) := by
    have hsum : (0 : ℤ) < 2 * (a + d) * td := by nlinarith
    have hsumr : (0 : ℝ) < 2 * ((a : ℝ) + (d : ℝ)) * (td : ℝ) := by exact_mod_cast hsum
    nlinarith
  have hsum_pos : 0 < ((a : ℝ) + (d : ℝ)) / (scale : ℝ) := div_pos hapd_pos hsr
  have ht_le_sqrt : (tn : ℝ) / (td : ℝ) ≤ Real.sqrt D := by
    have ht0 : 0 ≤ (tn : ℝ) / (td : ℝ) := div_nonneg (by exact_mod_cast htn) htdr.le
    rw [← Real.sqrt_sq ht0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h : (tn : ℝ) ^ 2 ≤ (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (td : ℝ) ^ 2 := by
      exact_mod_cast hlo_sq
    exact h
  have hsqrt_lt : Real.sqrt D < (a : ℝ) + (d : ℝ) := by
    rw [← Real.sqrt_sq hapd_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h : ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2 < ((a : ℝ) + (d : ℝ)) ^ 2 := by
      exact_mod_cast hstrict
    exact h
  have hmono := pair_negMulLog_antitone hsum_pos
    (div_nonneg (div_nonneg (by exact_mod_cast htn) htdr.le) hsr.le)
    (div_le_div_of_nonneg_right ht_le_sqrt hsr.le)
    (div_lt_div_of_pos_right hsqrt_lt hsr)
  have h1r : ((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2 := by ring
  have h2r : ((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2 := by ring
  rw [h1r, h2r]
  refine hmono.trans ?_
  set l1 : Q := ⟨(a + d) * td + tn, 2 * scale * td⟩
  set l2 : Q := ⟨(a + d) * td - tn, 2 * scale * td⟩
  have hl1d : l1.posDen := by show 0 < 2 * scale * td; positivity
  have hl2d : l2.posDen := by show 0 < 2 * scale * td; positivity
  have hhi1 := Q.negLogHi_ge (q := l1) hl1_0 hl1_1
  have hhi2 := Q.negLogHi_ge (q := l2) hl2_0 hl2_1
  have hl1_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l1.toReal := by
    simp only [l1, Q.toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl2_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l2.toReal := by
    simp only [l2, Q.toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl1_nn : 0 ≤ l1.toReal := div_nonneg (by exact_mod_cast hl1_0.le) (by exact_mod_cast hl1d.le)
  have hl2_nn : 0 ≤ l2.toReal := div_nonneg (by exact_mod_cast hl2_0.le) (by exact_mod_cast hl2d.le)
  rw [hl1_eq, hl2_eq, Real.negMulLog, Real.negMulLog]
  change _ ≤ (Q.add (Q.mul l1 (Q.negLogHi l1)) (Q.mul l2 (Q.negLogHi l2))).toReal
  rw [Q.toReal_add (Q.posDen_mul hl1d (Q.posDen_negLogHi hl1_0 hl1_1))
      (Q.posDen_mul hl2d (Q.posDen_negLogHi hl2_0 hl2_1)), Q.toReal_mul, Q.toReal_mul]
  nlinarith

/-- Local copy of `block_ent_ge` for `2 × 2` integer blocks. -/
private theorem block_ent_ge' {a b d scale tn td : ℤ} (hs : 0 < scale) (htd : 0 < td)
    (htn : 0 ≤ tn) (hhi_sq : ((a - d) ^ 2 + 4 * b ^ 2) * td ^ 2 ≤ tn ^ 2)
    (hstrict : tn < (a + d) * td)
    (hl1_0 : 0 < (a + d) * td + tn) (hl1_1 : (a + d) * td + tn ≤ 2 * scale * td)
    (hl2_0 : 0 < (a + d) * td - tn) (hl2_1 : (a + d) * td - tn ≤ 2 * scale * td) :
    (witnessEntQ a d scale tn td false).toReal
      ≤ Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2)
        + Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2) := by
  have hsr : (0 : ℝ) < scale := by exact_mod_cast hs
  have htdr : (0 : ℝ) < td := by exact_mod_cast htd
  set D : ℝ := ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2
  have hsqrt_scale : Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)
      = Real.sqrt D / (scale : ℝ) := by
    have hEq : ((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2 = D / (scale : ℝ) ^ 2 := by
      simp only [D]; field_simp [hsr.ne']
    rw [hEq, Real.sqrt_div (by positivity), Real.sqrt_sq hsr.le]
  rw [hsqrt_scale]
  have hstrict_r : (tn : ℝ) / (td : ℝ) < (a : ℝ) + (d : ℝ) := by
    rw [div_lt_iff₀ htdr]; exact_mod_cast hstrict
  have hapd_pos : (0 : ℝ) < (a : ℝ) + (d : ℝ) := by
    have : 0 ≤ (tn : ℝ) / (td : ℝ) := div_nonneg (by exact_mod_cast htn) htdr.le
    linarith
  have hsum_pos : 0 < ((a : ℝ) + (d : ℝ)) / (scale : ℝ) := div_pos hapd_pos hsr
  have hsqrt_le : Real.sqrt D ≤ (tn : ℝ) / (td : ℝ) := by
    have ht0 : 0 ≤ (tn : ℝ) / (td : ℝ) := div_nonneg (by exact_mod_cast htn) htdr.le
    rw [← Real.sqrt_sq ht0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h : (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (td : ℝ) ^ 2 ≤ (tn : ℝ) ^ 2 := by
      exact_mod_cast hhi_sq
    exact h
  have hmono := pair_negMulLog_antitone hsum_pos
    (div_nonneg (Real.sqrt_nonneg D) hsr.le)
    (div_le_div_of_nonneg_right hsqrt_le hsr.le)
    (div_lt_div_of_pos_right hstrict_r hsr)
  have h1r : ((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2 := by ring
  have h2r : ((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2 := by ring
  rw [h1r, h2r]
  refine le_trans ?_ hmono
  set l1 : Q := ⟨(a + d) * td + tn, 2 * scale * td⟩
  set l2 : Q := ⟨(a + d) * td - tn, 2 * scale * td⟩
  have hl1d : l1.posDen := by show 0 < 2 * scale * td; positivity
  have hl2d : l2.posDen := by show 0 < 2 * scale * td; positivity
  have hlo1 := Q.negLogLo_le (q := l1) hl1_0 hl1_1
  have hlo2 := Q.negLogLo_le (q := l2) hl2_0 hl2_1
  have hl1_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l1.toReal := by
    simp only [l1, Q.toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl2_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l2.toReal := by
    simp only [l2, Q.toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl1_nn : 0 ≤ l1.toReal := div_nonneg (by exact_mod_cast hl1_0.le) (by exact_mod_cast hl1d.le)
  have hl2_nn : 0 ≤ l2.toReal := div_nonneg (by exact_mod_cast hl2_0.le) (by exact_mod_cast hl2d.le)
  rw [hl1_eq, hl2_eq, Real.negMulLog, Real.negMulLog]
  change (Q.add (Q.mul l1 (Q.negLogLo l1)) (Q.mul l2 (Q.negLogLo l2))).toReal ≤ _
  rw [Q.toReal_add (Q.posDen_mul hl1d (Q.posDen_negLogLo hl1_0 hl1_1))
      (Q.posDen_mul hl2d (Q.posDen_negLogLo hl2_0 hl2_1)), Q.toReal_mul, Q.toReal_mul]
  nlinarith

/-- Simple monotonic upper bound `Real.negMulLog x ≤ hi * (Q.negLogHi lo).toReal` for
`0 < lo ≤ x ≤ hi ≤ 1`. -/
private theorem negMulLog_le_iv {I : IV} {x : ℝ} (hx : I.Mem x) (hlo : 0 < I.lo) (hhi : I.hi ≤ ivScale) :
    Real.negMulLog x ≤ (Q.mul ⟨I.hi, ivScale⟩ (Q.negLogHi ⟨I.lo, ivScale⟩)).toReal := by
  have hS := ivScale_real_pos
  have hlo_r : (0 : ℝ) < (I.lo : ℝ) / (ivScale : ℝ) := div_pos (by exact_mod_cast hlo) hS
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_r hx.1
  have hx_le1 : x ≤ 1 := hx.2.trans ((div_le_one hS).mpr (by exact_mod_cast hhi))
  have hlog : -Real.log x ≤ -Real.log ((I.lo : ℝ) / (ivScale : ℝ)) :=
    neg_le_neg (Real.log_le_log hlo_r hx.1)
  have hlog_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx_le1)
  have hq : (Q.negLogHi ⟨I.lo, ivScale⟩).toReal ≥ -Real.log ((⟨I.lo, ivScale⟩ : Q).toReal) :=
    Q.negLogHi_ge hlo (by
      have h1 : (I.lo : ℝ) / (ivScale : ℝ) ≤ (I.hi : ℝ) / (ivScale : ℝ) := le_trans hx.1 hx.2
      have h2 : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp h1
      have h3 : I.lo ≤ I.hi := by exact_mod_cast h2
      exact le_trans h3 hhi)
  rw [Q.toReal_mul]
  simp only [Q.toReal] at hq ⊢
  rw [Real.negMulLog]
  nlinarith [hx.2]

end Spectral2x2

/-! ### Mechanism 1 (`cliffRefWitness`) & Two-Way Level vs. Price Separation -/

section CliffMechanismAndSeparation

theorem cliffRefWitness_traceLeft_posDef : (traceLeftDensity cliffRefWitness).val.PosDef :=
  posDef_real_fin2 (a := 2073 / 3191) (b := -1453 / 3191) (d := 1118 / 3191)
    (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
          Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
          Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
          Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
          Fin.sum_univ_two, map_ofNat]; norm_num)
    (by norm_num) (by norm_num)

theorem cliffRefWitness_traceLeft_sq_trace :
    ((traceLeftDensity cliffRefWitness).val * (traceLeftDensity cliffRefWitness).val).trace.re
      = 9769671 / 10182481 := by
  have h00 : (traceLeftDensity cliffRefWitness).val 0 0 = ((2073 / 3191 : ℝ) : ℂ) := by
    simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
      Fin.sum_univ_two, map_ofNat]; norm_num
  have h01 : (traceLeftDensity cliffRefWitness).val 0 1 = ((-1453 / 3191 : ℝ) : ℂ) := by
    simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
      Fin.sum_univ_two, map_ofNat]; norm_num
  have h10 : (traceLeftDensity cliffRefWitness).val 1 0 = ((-1453 / 3191 : ℝ) : ℂ) := by
    simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
      Fin.sum_univ_two, map_ofNat]; norm_num
  have h11 : (traceLeftDensity cliffRefWitness).val 1 1 = ((1118 / 3191 : ℝ) : ℂ) := by
    simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
      Fin.sum_univ_two, map_ofNat]; norm_num
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  norm_num

/-- **Mechanism 1 non-flatness:** `H₂(ρ_B) < S(ρ_B)` on `cliffRefWitness`. -/
theorem cliffRefWitness_renyi2_lt_vonNeumann :
    renyi2Entropy (traceLeftDensity cliffRefWitness)
      < vonNeumannEntropy (traceLeftDensity cliffRefWitness) := by
  have hH2 : renyi2Entropy (traceLeftDensity cliffRefWitness) < 5 / 100 := by
    rw [renyi2Entropy, cliffRefWitness_traceLeft_sq_trace]
    have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9769671 / 10182481 by norm_num)
    linarith
  have hSB : (1 / 10 : ℝ) < vonNeumannEntropy (traceLeftDensity cliffRefWitness) := by
    rw [vonNeumannEntropy_eq_neg_trace]
    rw [neg_trace_matLog_fin2 (traceLeftDensity cliffRefWitness).posSemidef
      (a := 2073 / 3191) (b := -1453 / 3191) (d := 1118 / 3191)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)]
    have hge := block_ent_ge' (a := 2073) (b := -1453) (d := 1118) (scale := 3191)
      (tn := 3058899) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hdB := witnessEntQ_posDen' (a := 2073) (d := 1118) (scale := 3191) (tn := 3058899)
      (td := 1000) (hi := false) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hgt : Q.ltB ⟨1, 10⟩ (witnessEntQ 2073 1118 3191 3058899 1000 false) = true := by decide
    have hr := Q.ltB_sound (by norm_num [Q.posDen]) hdB hgt
    have h10 : (⟨1, 10⟩ : Q).toReal = 1 / 10 := by simp [Q.toReal]
    rw [h10] at hr
    refine lt_of_lt_of_le hr ?_
    convert hge using 1
    norm_num
  linarith

-- Computable IV evaluations for cliffRefWitness (k = 2 and k = 3) and cliffLevelOnlyWitness (k = 3)

private def cliffRef_k2_R_iv : IV :=
  let sBi := mat2PowIV 2073 (-1453) 1118 3191 ⟨9586018984, 9586018985⟩ ⟨10052427651, 10052427652⟩ ⟨26364066134, 26364066167⟩
  let sp0 := mat2PowIV 1685 (-1357) 1093 3191 ⟨8705157281, 8705157282⟩ ⟨9330298001, 9330298003⟩ ⟨53739929, 53740116⟩
  let sp1 := mat2PowIV 388 (-96) 25 3191 ⟨1286899045, 1286899046⟩ ⟨3592467232, 3592467236⟩ ⟨191912401, 191912428⟩
  let tp0 := mat2PowIV 4045 (-4917) 7213 79775 ⟨1295103497, 1295103498⟩ ⟨3678534049, 3678534051⟩ ⟨761956540, 761956554⟩
  let tp1 := mat2PowIV 47780 (-31408) 20737 79775 ⟨8572844313, 8572844314⟩ ⟨9263267581, 9263267583⟩ ⟨282282057, 282282076⟩
  let G := ivBlockDiag2 (ivMatMul2 (ivMatMul2 sBi sp0) sBi) (ivMatMul2 (ivMatMul2 sBi sp1) sBi)
  let T := ivMatMul4 (ivMatMul4 cliffU4IV (ivBlockDiag2 tp0 tp1)) cliffU4IV
  let M := ivMatMul4 G T
  ivTrace4 (ivMatMul4 M M)

private def cliffRef_k3_T_def : IVMat4 :=
  let tp0 := mat2PowIV 4045 (-4917) 7213 79775 ⟨1295103497, 1295103498⟩ ⟨5133928943, 5133928946⟩ ⟨1797298179, 1797298200⟩
  let tp1 := mat2PowIV 47780 (-31408) 20737 79775 ⟨8572844313, 8572844314⟩ ⟨9502607826, 9502607828⟩ ⟨927090611, 927090650⟩
  ivMatMul4 (ivMatMul4 cliffU4IV (ivBlockDiag2 tp0 tp1)) cliffU4IV

private def cliffRef_k3_T_lit : IVMat4 :=
  {
    m00 := ⟨5486073811, 5486073886⟩, m01 := ⟨-3092174678, -3092174654⟩, m02 := ⟨-1899011235, -1899011164⟩, m03 := ⟨1128167818, 1128167840⟩,
    m10 := ⟨-3092174678, -3092174654⟩, m11 := ⟨3684174895, 3684174964⟩, m12 := ⟨1128167818, 1128167840⟩, m13 := ⟨219744930, 219744998⟩,
    m20 := ⟨-1899011236, -1899011164⟩, m21 := ⟨1128167818, 1128167840⟩, m22 := ⟨4378317279, 4378317352⟩, m23 := ⟨-2434076776, -2434076754⟩,
    m30 := ⟨1128167818, 1128167840⟩, m31 := ⟨219744929, 219744998⟩, m32 := ⟨-2434076776, -2434076754⟩, m33 := ⟨3812359455, 3812359529⟩ }

private theorem cliffRef_k3_T_eq : cliffRef_k3_T_def = cliffRef_k3_T_lit := by decide

private def cliffRef_k3_R_G_def : IVMat4 :=
  let sBi := mat2PowIV 2073 (-1453) 1118 3191 ⟨9586018984, 9586018985⟩ ⟨10034921298, 10034921299⟩ ⟨19084242581, 19084242597⟩
  let sp0 := mat2PowIV 1685 (-1357) 1093 3191 ⟨8705157281, 8705157282⟩ ⟨9548394265, 9548394267⟩ ⟨306806620, 306807329⟩
  let sp1 := mat2PowIV 388 (-96) 25 3191 ⟨1286899045, 1286899046⟩ ⟨5053534214, 5053534218⟩ ⟨716806652, 716806718⟩
  ivBlockDiag2 (ivMatMul2 (ivMatMul2 sBi sp0) sBi) (ivMatMul2 (ivMatMul2 sBi sp1) sBi)

private def cliffRef_k3_R_G_lit : IVMat4 :=
  {
    m00 := ⟨5844977979, 5844980634⟩, m01 := ⟨-4266064040, -4266061824⟩, m02 := ⟨0, 0⟩, m03 := ⟨0, 0⟩,
    m10 := ⟨-4266064035, -4266061828⟩, m11 := ⟨4951850819, 4951854129⟩, m12 := ⟨0, 0⟩, m13 := ⟨0, 0⟩,
    m20 := ⟨0, 0⟩, m21 := ⟨0, 0⟩, m22 := ⟨7332851324, 7332851707⟩, m23 := ⟨1062341360, 1062341602⟩,
    m30 := ⟨0, 0⟩, m31 := ⟨0, 0⟩, m32 := ⟨1062341366, 1062341596⟩, m33 := ⟨1965672039, 1965672355⟩ }

private theorem cliffRef_k3_R_G_eq : cliffRef_k3_R_G_def = cliffRef_k3_R_G_lit := by decide

private def cliffRef_k3_R_M_lit : IVMat4 :=
  {
    m00 := ⟨4525738885, 4525741083⟩, m01 := ⟨-3379062745, -3379061062⟩, m02 := ⟨-1591252016, -1591251208⟩, m03 := ⟨565666981, 565667373⟩,
    m10 := ⟨-3871594045, -3871591766⟩, m11 := ⟨3143489272, 3143491220⟩, m12 := ⟨1368781776, 1368782612⟩, m13 := ⟨-372469214, -372468848⟩,
    m20 := ⟨-1272666846, -1272666688⟩, m21 := ⟨850613099, 850613174⟩, m22 := ⟨2951972862, 2951973147⟩, m23 := ⟨-1379869693, -1379869481⟩,
    m30 := ⟨20020930, 20021023⟩, m31 := ⟨163044580, 163044630⟩, m32 := ⟨-13332988, -13332796⟩, m33 := ⟨490802737, 490802932⟩ }

private theorem cliffRef_k3_R_M_eq : ivMatMul4 cliffRef_k3_R_G_def cliffRef_k3_T_def = cliffRef_k3_R_M_lit := by
  rw [cliffRef_k3_R_G_eq, cliffRef_k3_T_eq]; decide

private def cliffRef_k3_R_M2_lit : IVMat4 :=
  {
    m00 := ⟨3560111500, 3560115050⟩, m01 := ⟨-2717612817, -2717610032⟩, m02 := ⟨-1653167224, -1653165696⟩, m03 := ⟨629200590, 629201257⟩,
    m10 := ⟨-3144161559, -3144158071⟩, m11 := ⟨2406744437, 2406747178⟩, m12 := ⟨1450899859, 1450901361⟩, m13 := ⟨-543243879, -543243236⟩,
    m20 := ⟨-1283749430, -1283748757⟩, m21 := ⟨926031803, 926032320⟩, m22 := ⟨1192197738, 1192198148⟩, m23 := ⟨-578731574, -578731337⟩,
    m30 := ⟨-51383860, -51383724⟩, m31 := ⟨51355808, 51355917⟩, m32 := ⟨14541144, 14541252⟩, m33 := ⟨20988089, 20988153⟩ }

private theorem cliffRef_k3_R_M2_eq : ivMatMul4 cliffRef_k3_R_M_lit cliffRef_k3_R_M_lit = cliffRef_k3_R_M2_lit := by decide

private def cliffRef_k3_R_iv : IV :=
  let M := ivMatMul4 cliffRef_k3_R_G_def cliffRef_k3_T_def
  ivTrace4 (ivMatMul4 (ivMatMul4 M M) M)

private def cliffRef_k3_B_G_def : IVMat4 :=
  let sp0 := mat2PowIV 1685 (-1357) 1093 3191 ⟨8705157281, 8705157282⟩ ⟨9548394265, 9548394267⟩ ⟨306806620, 306807329⟩
  let sp1 := mat2PowIV 388 (-96) 25 3191 ⟨1286899045, 1286899046⟩ ⟨5053534214, 5053534218⟩ ⟨716806652, 716806718⟩
  ivBlockDiag2 sp0 sp1

private def cliffRef_k3_B_G_lit : IVMat4 :=
  {
    m00 := ⟨5912370146, 5912371297⟩, m01 := ⟨-4514638784, -4514638433⟩, m02 := ⟨0, 0⟩, m03 := ⟨0, 0⟩,
    m10 := ⟨-4514638784, -4514638433⟩, m11 := ⟨3942830019, 3942831017⟩, m12 := ⟨0, 0⟩, m13 := ⟨0, 0⟩,
    m20 := ⟨0, 0⟩, m21 := ⟨0, 0⟩, m22 := ⟨4801929249, 4801929411⟩, m23 := ⟨-1013822888, -1013822865⟩,
    m30 := ⟨0, 0⟩, m31 := ⟨0, 0⟩, m32 := ⟨-1013822888, -1013822865⟩, m33 := ⟨968411529, 968411620⟩ }

private theorem cliffRef_k3_B_G_eq : cliffRef_k3_B_G_def = cliffRef_k3_B_G_lit := by decide

private def cliffRef_k3_B_M_lit : IVMat4 :=
  {
    m00 := ⟨4639574954, 4639575751⟩, m01 := ⟨-3491480400, -3491479868⟩, m02 := ⟨-1632092981, -1632092670⟩, m03 := ⟨567807642, 567807826⟩,
    m10 := ⟨-3695956418, -3695955871⟩, m11 := ⟨2848612590, 2848613106⟩, m12 := ⟨1302152271, 1302152494⟩, m13 := ⟨-422685339, -422685239⟩,
    m20 := ⟨-1026268029, -1026267957⟩, m21 := ⟨519459953, 519459991⟩, m22 := ⟨2349209246, 2349209362⟩, m23 := ⟨-1555332221, -1555332153⟩,
    m30 := ⟨301779165, 301779191⟩, m31 := ⟨-93095886, -93095871⟩, m32 := ⟨-679602659, -679602615⟩, m33 := ⟨615965550, 615965602⟩ }

private theorem cliffRef_k3_B_M_eq : ivMatMul4 cliffRef_k3_B_G_def cliffRef_k3_T_def = cliffRef_k3_B_M_lit := by
  rw [cliffRef_k3_B_G_eq, cliffRef_k3_T_eq]; decide

private def cliffRef_k3_B_M2_lit : IVMat4 :=
  {
    m00 := ⟨3627632818, 3627633999⟩, m01 := ⟨-2704553222, -2704552336⟩, m02 := ⟨-1633867077, -1633866544⟩, m03 := ⟨699837925, 699838191⟩,
    m10 := ⟨-2913993480, -2913992545⟩, m11 := ⟨2173471539, 2173472243⟩, m12 := ⟨1308775597, 1308776012⟩, m13 := ⟨-558829935, -558829730⟩,
    m20 := ⟨-956163513, -956163316⟩, m21 := ⟨642804919, 642805057⟩, m22 := ⟨892717223, 892717353⟩, m23 := ⟨-541412332, -541412252⟩,
    m30 := ⟨262754522, 262754586⟩, m31 := ⟨-172922058, -172922012⟩, m32 := ⟨-262889755, -262889708⟩, m33 := ⟨164712410, 164712441⟩ }

private theorem cliffRef_k3_B_M2_eq : ivMatMul4 cliffRef_k3_B_M_lit cliffRef_k3_B_M_lit = cliffRef_k3_B_M2_lit := by decide

private def cliffRef_k3_B_iv : IV :=
  let M := ivMatMul4 cliffRef_k3_B_G_def cliffRef_k3_T_def
  ivTrace4 (ivMatMul4 (ivMatMul4 M M) M)

private def cliffLevelOnly_k3_G_def : IVMat4 :=
  let sBi := mat2PowIV 2022 (-1430) 1107 3129 ⟨9596685386, 9596685387⟩ ⟨10034010763, 10034010764⟩ ⟨19167450019, 19167450036⟩
  let sp0 := mat2PowIV 1682 (-1354) 1090 3129 ⟨8858912827, 8858912828⟩ ⟨9604203387, 9604203388⟩ ⟨194682366, 194683247⟩
  let sp1 := mat2PowIV 340 (-76) 17 3129 ⟨1140867978, 1140867979⟩ ⟨4850088618, 4850088622⟩ ⟨152990359, 152991784⟩
  ivBlockDiag2 (ivMatMul2 (ivMatMul2 sBi sp0) sBi) (ivMatMul2 (ivMatMul2 sBi sp1) sBi)

private def cliffLevelOnly_k3_G_lit : IVMat4 :=
  {
    m00 := ⟨5757246047, 5757249357⟩, m01 := ⟨-4477505893, -4477503129⟩, m02 := ⟨0, 0⟩, m03 := ⟨0, 0⟩,
    m10 := ⟨-4477505886, -4477503135⟩, m11 := ⟨4683526507, 4683530611⟩, m12 := ⟨0, 0⟩, m13 := ⟨0, 0⟩,
    m20 := ⟨0, 0⟩, m21 := ⟨0, 0⟩, m22 := ⟨6994666781, 6994672437⟩, m23 := ⟨618395766, 618399211⟩,
    m30 := ⟨0, 0⟩, m31 := ⟨0, 0⟩, m32 := ⟨618395773, 618399204⟩, m33 := ⟨447067576, 447072476⟩ }

private theorem cliffLevelOnly_k3_G_eq : cliffLevelOnly_k3_G_def = cliffLevelOnly_k3_G_lit := by decide

private def cliffLevelOnly_k3_T_def : IVMat4 :=
  let tp0 := mat2PowIV 2962 (-4366) 6938 78225 ⟨1226539168, 1226539169⟩ ⟨4994740619, 4994740622⟩ ⟨1249769429, 1249769451⟩
  let tp1 := mat2PowIV 47588 (-31384) 20737 78225 ⟨8727393740, 8727393741⟩ ⟨9557693914, 9557693915⟩ ⟨705608012, 705608147⟩
  ivMatMul4 (ivMatMul4 cliffU4IV (ivBlockDiag2 tp0 tp1)) cliffU4IV

private def cliffLevelOnly_k3_T_lit : IVMat4 :=
  {
    m00 := ⟨5243028176, 5243028354⟩, m01 := ⟨-3217866708, -3217866656⟩, m02 := ⟨-2172548034, -2172547887⟩, m03 := ⟨1135295143, 1135295188⟩,
    m10 := ⟨-3217866708, -3217866656⟩, m11 := ⟨3573508557, 3573508705⟩, m12 := ⟨1135295143, 1135295188⟩, m13 := ⟨243527767, 243527894⟩,
    m20 := ⟨-2172548034, -2172547888⟩, m21 := ⟨1135295143, 1135295188⟩, m22 := ⟨3975708557, 3975708684⟩, m23 := ⟨-2555611189, -2555611149⟩,
    m30 := ⟨1135295143, 1135295188⟩, m31 := ⟨243527768, 243527894⟩, m32 := ⟨-2555611189, -2555611149⟩, m33 := ⟨3715566475, 3715566591⟩ }

private theorem cliffLevelOnly_k3_T_eq : cliffLevelOnly_k3_T_def = cliffLevelOnly_k3_T_lit := by decide

private def cliffLevelOnly_k3_M_lit : IVMat4 :=
  {
    m00 := ⟨4459341126, 4459343877⟩, m01 := ⟨-3452646733, -3452644582⟩, m02 := ⟨-1759119168, -1759118028⟩, m03 := ⟨544577588, 544578117⟩,
    m10 := ⟨-3854666755, -3854663886⟩, m11 := ⟨3114463008, 3114465454⟩, m12 := ⟨1504477486, 1504478638⟩, m13 := ⟨-394272214, -394271721⟩,
    m20 := ⟨-1449420016, -1449418289⟩, m21 := ⟨809160776, 809161542⟩, m22 := ⟨2622836862, 2622840084⟩, m23 := ⟨-1557797258, -1557794495⟩,
    m30 := ⟨-83594834, -83593519⟩, m31 := ⟨81093507, 81094027⟩, m32 := ⟨131601793, 131604421⟩, m33 := ⟨8072136, 8074843⟩ }

private theorem cliffLevelOnly_k3_M_eq : ivMatMul4 cliffLevelOnly_k3_G_def cliffLevelOnly_k3_T_def = cliffLevelOnly_k3_M_lit := by
  rw [cliffLevelOnly_k3_G_eq, cliffLevelOnly_k3_T_eq]; decide

private def cliffLevelOnly_k3_M2_lit : IVMat4 :=
  {
    m00 := ⟨3569868157, 3569872979⟩, m01 := ⟨-2752893793, -2752890106⟩, m02 := ⟨-1758117145, -1758114411⟩, m03 := ⟨653447763, 653449219⟩,
    m10 := ⟨-3134217395, -3134212732⟩, m11 := ⟨2419405524, 2419409104⟩, m12 := ⟨1536055923, 1536058495⟩, m13 := ⟨-567397075, -567395760⟩,
    m20 := ⟨-1325388578, -1325385730⟩, m21 := ⟨952039615, 952041528⟩, m22 := ⟨1044132220, 1044135037⟩, m23 := ⟨-520678442, -520676546⟩,
    m30 := ⟨-87679368, -87678103⟩, m31 := ⟨64832302, 64833206⟩, m32 := ⟨61528654, 61529757⟩, m33 := ⟨-28244491, -28243935⟩ }

private theorem cliffLevelOnly_k3_M2_eq : ivMatMul4 cliffLevelOnly_k3_M_lit cliffLevelOnly_k3_M_lit = cliffLevelOnly_k3_M2_lit := by decide

private def cliffLevelOnly_k3_R_iv : IV :=
  let M := ivMatMul4 cliffLevelOnly_k3_G_def cliffLevelOnly_k3_T_def
  ivTrace4 (ivMatMul4 (ivMatMul4 M M) M)

private theorem cliffRef_k2_R_iv_hi : cliffRef_k2_R_iv.hi * 31250 < 17273 * ivScale := by decide
private theorem cliffRef_k3_R_iv_lo : 548 * ivScale < cliffRef_k3_R_iv.lo * 1000 := by
  dsimp only [cliffRef_k3_R_iv]
  rw [cliffRef_k3_R_M_eq, cliffRef_k3_R_M2_eq]; decide
private theorem cliffRef_k3_B_iv_hi :
    cliffRef_k3_B_iv.hi * (1265625 * 10182481) < (690896 * 9769671) * ivScale := by
  dsimp only [cliffRef_k3_B_iv]
  rw [cliffRef_k3_B_M_eq, cliffRef_k3_B_M2_eq]; decide
private theorem cliffLevelOnly_k3_R_iv_lo : 548 * ivScale < cliffLevelOnly_k3_R_iv.lo * 1000 := by
  dsimp only [cliffLevelOnly_k3_R_iv]
  rw [cliffLevelOnly_k3_M_eq, cliffLevelOnly_k3_M2_eq]; decide

private theorem cliffU_conjTranspose_eq : cliffUᴴ = cliffU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffU, Matrix.conjTranspose, map_ofNat]

private theorem cliffRef_blocks_entries :
    let hB := cliffRefWitness_traceLeft_posDef
    let σ := cqBlockOfX cliffRefWitness hB
    let τ := cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness hB
    (σ.marginal 0 0 = ((((2073 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ) : ℂ) ∧ σ.marginal 0 1 = (((((-1453 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     σ.marginal 1 0 = (((((-1453 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ σ.marginal 1 1 = ((((1118 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (σ.blocks 0 0 0 = ((((1685 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ) : ℂ) ∧ σ.blocks 0 0 1 = (((((-1357 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     σ.blocks 0 1 0 = (((((-1357 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ σ.blocks 0 1 1 = ((((1093 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (σ.blocks 1 0 0 = ((((388 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ) : ℂ) ∧ σ.blocks 1 0 1 = (((((-96 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     σ.blocks 1 1 0 = (((((-96 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ σ.blocks 1 1 1 = ((((25 : ℤ) : ℝ) / ((3191 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (τ.blocks 0 0 0 = ((((4045 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ) : ℂ) ∧ τ.blocks 0 0 1 = (((((-4917 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     τ.blocks 0 1 0 = (((((-4917 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ τ.blocks 0 1 1 = ((((7213 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (τ.blocks 1 0 0 = ((((47780 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ) : ℂ) ∧ τ.blocks 1 0 1 = (((((-31408 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     τ.blocks 1 1 0 = (((((-31408 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ τ.blocks 1 1 1 = ((((20737 : ℤ) : ℝ) / ((79775 : ℤ) : ℝ) : ℝ) : ℂ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp [CQBlock.marginal, cqBlockOfX, cqBlockOfY, conjLeftDensity, cliffU, cliffRefWitness,
      cliffRefL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
    norm_num

/-- **Two-way separation (direction 2):** `cliffRefWitness` beats `unassistedPrice cliffU`
yet stays strictly below the level-4 memoryless constant `ladderConst cliffU 2`. -/
theorem cliffRefWitness_keeps_refLadder_4 :
    refLadderVal cliffU
        (cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef)
        (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef) 2
      < ladderConst cliffU 2 := by
  set hB := cliffRefWitness_traceLeft_posDef
  set σ := cqBlockOfX cliffRefWitness hB
  set τ := cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness hB
  obtain ⟨⟨hsB00, hsB01, hsB10, hsB11⟩, ⟨hs000, hs001, hs010, hs011⟩,
    ⟨hs100, hs101, hs110, hs111⟩, ⟨ht000, ht001, ht010, ht011⟩,
    ⟨ht100, ht101, ht110, ht111⟩⟩ := cliffRef_blocks_entries
  have hsBi := mat2PowIV_neg_sound σ.sumPosDef.posSemidef 2073 (-1453) 1118 3191 (k := 2) (by norm_num) (by norm_num)
    hsB00 hsB01 hsB10 hsB11
    (by norm_num) (by norm_num)
    ⟨9586018984, 9586018985⟩ ⟨10052427651, 10052427652⟩ ⟨26364066134, 26364066167⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsp0 := mat2PowIV_pos_sound (σ.posSemidef 0) 1685 (-1357) 1093 3191 (k := 2) (by norm_num) (by norm_num)
    hs000 hs001 hs010 hs011
    (by norm_num) (by norm_num)
    ⟨8705157281, 8705157282⟩ ⟨9330298001, 9330298003⟩ ⟨53739929, 53740116⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsp1 := mat2PowIV_pos_sound (σ.posSemidef 1) 388 (-96) 25 3191 (k := 2) (by norm_num) (by norm_num)
    hs100 hs101 hs110 hs111
    (by norm_num) (by norm_num)
    ⟨1286899045, 1286899046⟩ ⟨3592467232, 3592467236⟩ ⟨191912401, 191912428⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htp0 := mat2PowIV_pos_sound (τ.posSemidef 0) 4045 (-4917) 7213 79775 (k := 2) (by norm_num) (by norm_num)
    ht000 ht001 ht010 ht011
    (by norm_num) (by norm_num)
    ⟨1295103497, 1295103498⟩ ⟨3678534049, 3678534051⟩ ⟨761956540, 761956554⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htp1 := mat2PowIV_pos_sound (τ.posSemidef 1) 47780 (-31408) 20737 79775 (k := 2) (by norm_num) (by norm_num)
    ht100 ht101 ht110 ht111
    (by norm_num) (by norm_num)
    ⟨8572844313, 8572844314⟩ ⟨9263267581, 9263267583⟩ ⟨282282057, 282282076⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hG := ivBlockDiag2_mem (A := fun x =>
      matPow σ.marginal (-(1 : ℝ) / (2 * (2 : ℕ))) * matPow (σ.blocks x) ((1 : ℝ) / (2 : ℕ))
        * matPow σ.marginal (-(1 : ℝ) / (2 * (2 : ℕ))))
    (ivMatMul2_mem (ivMatMul2_mem hsBi hsp0) hsBi)
    (ivMatMul2_mem (ivMatMul2_mem hsBi hsp1) hsBi)
  have hT := ivMatMul4_mem
    (ivMatMul4_mem (cliffU_conjTranspose_eq.symm ▸ cliffU4IV_mem)
      (ivBlockDiag2_mem (A := fun y => matPow (τ.blocks y) ((1 : ℝ) / (2 : ℕ))) htp0 htp1))
    cliffU4IV_mem
  have hM := ivMatMul4_mem hG hT
  have hM2 := ivMatMul4_mem hM hM
  have htr : cliffRef_k2_R_iv.Mem (refLadderVal cliffU σ τ 2) := by
    simpa [refLadderVal, cliffRef_k2_R_iv, sq, cliffU_conjTranspose_eq] using ivTrace4_mem hM2
  have hhi : (cliffRef_k2_R_iv.hi : ℝ) / (ivScale : ℝ) < 17273 / 31250 := by
    rw [div_lt_div_iff₀ ivScale_real_pos (by norm_num)]
    exact_mod_cast cliffRef_k2_R_iv_hi
  exact lt_of_le_of_lt htr.2 (lt_of_lt_of_le hhi cliffU_ladderConst_2_ge)

/-- **Mechanism 1 (`cliffRefWitness`):** breaks `(g)₆` (`ladderConst cliffU 3 < R₆`)
while keeping the branch-wise bound `(f)₆` (`B₆ < ladderConst cliffU 3 * Tr(ρ_B²)`). -/
theorem cliffRefWitness_breaks_refLadder_6_and_keeps_branchwise_6 :
    ladderConst cliffU 3
      < refLadderVal cliffU
          (cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef)
          (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef) 3 ∧
    branchLadderVal cliffU
        (cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef)
        (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef) 3
      < ladderConst cliffU 3
          * ((traceLeftDensity cliffRefWitness).val * (traceLeftDensity cliffRefWitness).val).trace.re := by
  set hB := cliffRefWitness_traceLeft_posDef
  set σ := cqBlockOfX cliffRefWitness hB
  set τ := cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness hB
  obtain ⟨⟨hsB00, hsB01, hsB10, hsB11⟩, ⟨hs000, hs001, hs010, hs011⟩,
    ⟨hs100, hs101, hs110, hs111⟩, ⟨ht000, ht001, ht010, ht011⟩,
    ⟨ht100, ht101, ht110, ht111⟩⟩ := cliffRef_blocks_entries
  have hsBi := mat2PowIV_neg_sound σ.sumPosDef.posSemidef 2073 (-1453) 1118 3191 (k := 3) (by norm_num) (by norm_num)
    hsB00 hsB01 hsB10 hsB11
    (by norm_num) (by norm_num)
    ⟨9586018984, 9586018985⟩ ⟨10034921298, 10034921299⟩ ⟨19084242581, 19084242597⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsp0 := mat2PowIV_pos_sound (σ.posSemidef 0) 1685 (-1357) 1093 3191 (k := 3) (by norm_num) (by norm_num)
    hs000 hs001 hs010 hs011
    (by norm_num) (by norm_num)
    ⟨8705157281, 8705157282⟩ ⟨9548394265, 9548394267⟩ ⟨306806620, 306807329⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsp1 := mat2PowIV_pos_sound (σ.posSemidef 1) 388 (-96) 25 3191 (k := 3) (by norm_num) (by norm_num)
    hs100 hs101 hs110 hs111
    (by norm_num) (by norm_num)
    ⟨1286899045, 1286899046⟩ ⟨5053534214, 5053534218⟩ ⟨716806652, 716806718⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htp0 := mat2PowIV_pos_sound (τ.posSemidef 0) 4045 (-4917) 7213 79775 (k := 3) (by norm_num) (by norm_num)
    ht000 ht001 ht010 ht011
    (by norm_num) (by norm_num)
    ⟨1295103497, 1295103498⟩ ⟨5133928943, 5133928946⟩ ⟨1797298179, 1797298200⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htp1 := mat2PowIV_pos_sound (τ.posSemidef 1) 47780 (-31408) 20737 79775 (k := 3) (by norm_num) (by norm_num)
    ht100 ht101 ht110 ht111
    (by norm_num) (by norm_num)
    ⟨8572844313, 8572844314⟩ ⟨9502607826, 9502607828⟩ ⟨927090611, 927090650⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT := ivMatMul4_mem
    (ivMatMul4_mem (cliffU_conjTranspose_eq.symm ▸ cliffU4IV_mem)
      (ivBlockDiag2_mem (A := fun y => matPow (τ.blocks y) ((1 : ℝ) / (3 : ℕ))) htp0 htp1))
    cliffU4IV_mem
  constructor
  · have hG := ivBlockDiag2_mem (A := fun x =>
        matPow σ.marginal (-(1 : ℝ) / (2 * (3 : ℕ))) * matPow (σ.blocks x) ((1 : ℝ) / (3 : ℕ))
          * matPow σ.marginal (-(1 : ℝ) / (2 * (3 : ℕ))))
      (ivMatMul2_mem (ivMatMul2_mem hsBi hsp0) hsBi)
      (ivMatMul2_mem (ivMatMul2_mem hsBi hsp1) hsBi)
    have hM := ivMatMul4_mem hG hT
    have hM3 := ivMatMul4_mem (ivMatMul4_mem hM hM) hM
    have htr : cliffRef_k3_R_iv.Mem (refLadderVal cliffU σ τ 3) := by
      simpa [refLadderVal, cliffRef_k3_R_iv, cliffRef_k3_R_G_def, cliffRef_k3_T_def,
          pow_succ, pow_zero, one_mul, cliffU_conjTranspose_eq]
        using ivTrace4_mem hM3
    have hlo : (548 / 1000 : ℝ) < (cliffRef_k3_R_iv.lo : ℝ) / (ivScale : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) ivScale_real_pos]
      exact_mod_cast cliffRef_k3_R_iv_lo
    exact lt_of_le_of_lt cliffU_ladderConst_3_le (lt_of_lt_of_le hlo htr.1)
  · have hGB := ivBlockDiag2_mem (A := fun x => matPow (σ.blocks x) ((1 : ℝ) / (3 : ℕ))) hsp0 hsp1
    have hM := ivMatMul4_mem hGB hT
    have hM3 := ivMatMul4_mem (ivMatMul4_mem hM hM) hM
    have htr : cliffRef_k3_B_iv.Mem (branchLadderVal cliffU σ τ 3) := by
      simpa [branchLadderVal, cliffRef_k3_B_iv, cliffRef_k3_B_G_def, cliffRef_k3_T_def,
          pow_succ, pow_zero, one_mul, cliffU_conjTranspose_eq]
        using ivTrace4_mem hM3
    rw [cliffRefWitness_traceLeft_sq_trace]
    have hhi : (cliffRef_k3_B_iv.hi : ℝ) / (ivScale : ℝ)
        < (690896 / 1265625 : ℝ) * (9769671 / 10182481 : ℝ) := by
      rw [show (690896 / 1265625 : ℝ) * (9769671 / 10182481 : ℝ)
          = ((690896 * 9769671 : ℤ) : ℝ) / ((1265625 * 10182481 : ℤ) : ℝ) by push_cast; ring,
        div_lt_div_iff₀ ivScale_real_pos (by norm_num)]
      exact_mod_cast cliffRef_k3_B_iv_hi
    have hrhs : (690896 / 1265625 : ℝ) * (9769671 / 10182481 : ℝ)
        ≤ ladderConst cliffU 3 * (9769671 / 10182481 : ℝ) :=
      mul_le_mul_of_nonneg_right cliffU_ladderConst_3_ge (by norm_num)
    exact lt_of_le_of_lt htr.2 (lt_of_lt_of_le hhi hrhs)

theorem cliffLevelOnlyWitness_traceLeft_posDef : (traceLeftDensity cliffLevelOnlyWitness).val.PosDef :=
  posDef_real_fin2 (a := 2022 / 3129) (b := -1430 / 3129) (d := 1107 / 3129)
    (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
          Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
          Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
          Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
          Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by norm_num) (by norm_num)

private theorem cliffLevelOnly_blocks_entries :
    let hB := cliffLevelOnlyWitness_traceLeft_posDef
    let σ := cqBlockOfX cliffLevelOnlyWitness hB
    let τ := cqBlockOfY cliffU cliffU_isUnitary cliffLevelOnlyWitness hB
    (σ.marginal 0 0 = ((((2022 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ) : ℂ) ∧ σ.marginal 0 1 = (((((-1430 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     σ.marginal 1 0 = (((((-1430 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ σ.marginal 1 1 = ((((1107 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (σ.blocks 0 0 0 = ((((1682 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ) : ℂ) ∧ σ.blocks 0 0 1 = (((((-1354 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     σ.blocks 0 1 0 = (((((-1354 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ σ.blocks 0 1 1 = ((((1090 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (σ.blocks 1 0 0 = ((((340 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ) : ℂ) ∧ σ.blocks 1 0 1 = (((((-76 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     σ.blocks 1 1 0 = (((((-76 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ σ.blocks 1 1 1 = ((((17 : ℤ) : ℝ) / ((3129 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (τ.blocks 0 0 0 = ((((2962 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ) : ℂ) ∧ τ.blocks 0 0 1 = (((((-4366 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     τ.blocks 0 1 0 = (((((-4366 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ τ.blocks 0 1 1 = ((((6938 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ) : ℂ)) ∧
    (τ.blocks 1 0 0 = ((((47588 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ) : ℂ) ∧ τ.blocks 1 0 1 = (((((-31384 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ)) : ℂ) ∧
     τ.blocks 1 1 0 = (((((-31384 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ)) : ℂ) ∧ τ.blocks 1 1 1 = ((((20737 : ℤ) : ℝ) / ((78225 : ℤ) : ℝ) : ℝ) : ℂ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp [CQBlock.marginal, cqBlockOfX, cqBlockOfY, conjLeftDensity, cliffU,
      cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, map_ofNat]
    norm_num

private theorem cliffUnassistedOpt_rat_lt :
    Q.ltB
      (Q.sub
        (Q.add
          (Q.add (Q.mul ⟨171, 200⟩ (Q.negLogHi ⟨171, 200⟩))
                 (Q.mul ⟨29, 200⟩ (Q.negLogHi ⟨29, 200⟩)))
          (Q.add (Q.mul ⟨4269, 5000⟩ (Q.negLogHi ⟨4269, 5000⟩))
                 (Q.mul ⟨731, 5000⟩ (Q.negLogHi ⟨731, 5000⟩))))
        (witnessEntQ 171 29 200 177201 1000 false))
      ⟨6115, 10000⟩ = true := by
  decide

private theorem cliffLevelOnly_rat_gt :
    Q.ltB
      ⟨6115, 10000⟩
      (Q.sub (Q.sub
        (Q.add (Q.add (witnessEntQ 1682 1090 3129 2771954 1000 false)
                      (witnessEntQ 340 17 3129 356978 1000 false))
               (Q.add (witnessEntQ 2962 6938 78225 9594603 1000 false)
                      (witnessEntQ 47588 20737 78225 68270038 1000 false)))
        (witnessEntQ 2022 1107 3129 3002802 1000 true))
        (witnessEntQ 3110 19 3129 3091002 1000 true)) = true := by
  decide

/-- Upper bound `noRefBudget cliffU cliffUnassistedOptWitness < 6115 / 10000`. -/
theorem cliffUnassistedOptWitness_noRefBudget_lt :
    noRefBudget cliffU cliffU_isUnitary cliffUnassistedOptWitness < (6115 / 10000 : ℝ) := by
  have hSX : vonNeumannEntropy (dephased cliffUnassistedOptWitness)
      ≤ (Q.add (Q.mul ⟨171, 200⟩ (Q.negLogHi ⟨171, 200⟩))
               (Q.mul ⟨29, 200⟩ (Q.negLogHi ⟨29, 200⟩))).toReal := by
    have h0 : (cliffUnassistedOptWitness.val 0 0).re = 171 / 200 := by
      simp [cliffUnassistedOptWitness]
    have h1 : (cliffUnassistedOptWitness.val 1 1).re = 29 / 200 := by
      simp [cliffUnassistedOptWitness]
    rw [vonNeumannEntropy_dephased, Fin.sum_univ_two, h0, h1, Real.negMulLog, Real.negMulLog]
    rw [Q.toReal_add (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
        (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num))),
      Q.toReal_mul, Q.toReal_mul]
    have hg0 := Q.negLogHi_ge (q := ⟨171, 200⟩) (by norm_num) (by norm_num)
    have hg1 := Q.negLogHi_ge (q := ⟨29, 200⟩) (by norm_num) (by norm_num)
    simp only [Q.toReal] at hg0 hg1 ⊢
    nlinarith
  have hSY : vonNeumannEntropy (dephased (conjDensity cliffU cliffU_isUnitary cliffUnassistedOptWitness))
      ≤ (Q.add (Q.mul ⟨4269, 5000⟩ (Q.negLogHi ⟨4269, 5000⟩))
               (Q.mul ⟨731, 5000⟩ (Q.negLogHi ⟨731, 5000⟩))).toReal := by
    have h0 : ((conjDensity cliffU cliffU_isUnitary cliffUnassistedOptWitness).val 0 0).re = 731 / 5000 := by
      change ((cliffU * cliffUnassistedOptWitness.val * cliffUᴴ) 0 0).re = 731 / 5000
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [cliffU, cliffUnassistedOptWitness]; norm_num
    have h1 : ((conjDensity cliffU cliffU_isUnitary cliffUnassistedOptWitness).val 1 1).re = 4269 / 5000 := by
      change ((cliffU * cliffUnassistedOptWitness.val * cliffUᴴ) 1 1).re = 4269 / 5000
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [cliffU, cliffUnassistedOptWitness]; norm_num
    rw [vonNeumannEntropy_dephased, Fin.sum_univ_two, h0, h1, Real.negMulLog, Real.negMulLog]
    rw [Q.toReal_add (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
        (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num))),
      Q.toReal_mul, Q.toReal_mul]
    have hg0 := Q.negLogHi_ge (q := ⟨4269, 5000⟩) (by norm_num) (by norm_num)
    have hg1 := Q.negLogHi_ge (q := ⟨731, 5000⟩) (by norm_num) (by norm_num)
    simp only [Q.toReal] at hg0 hg1 ⊢
    nlinarith
  have hSρ : (witnessEntQ 171 29 200 177201 1000 false).toReal
      ≤ vonNeumannEntropy cliffUnassistedOptWitness := by
    rw [vonNeumannEntropy_eq_neg_trace]
    rw [neg_trace_matLog_fin2 cliffUnassistedOptWitness.posSemidef
      (a := 171 / 200) (b := -53 / 200) (d := 29 / 200)
      (by simp [cliffUnassistedOptWitness]) (by simp [cliffUnassistedOptWitness])
      (by simp [cliffUnassistedOptWitness]) (by simp [cliffUnassistedOptWitness])]
    simpa using block_ent_ge' (a := 171) (b := -53) (d := 29) (scale := 200)
      (tn := 177201) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX : (Q.add (Q.mul ⟨171, 200⟩ (Q.negLogHi ⟨171, 200⟩))
      (Q.mul ⟨29, 200⟩ (Q.negLogHi ⟨29, 200⟩))).posDen := Q.posDen_add
    (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
    (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
  have hdY : (Q.add (Q.mul ⟨4269, 5000⟩ (Q.negLogHi ⟨4269, 5000⟩))
      (Q.mul ⟨731, 5000⟩ (Q.negLogHi ⟨731, 5000⟩))).posDen := Q.posDen_add
    (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
    (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
  have hdρ := witnessEntQ_posDen' (a := 171) (d := 29) (scale := 200) (tn := 177201) (td := 1000)
    (hi := false) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrat := Q.ltB_sound (Q.posDen_sub (Q.posDen_add hdX hdY) hdρ)
    (by norm_num [Q.posDen]) cliffUnassistedOpt_rat_lt
  rw [Q.toReal_sub (Q.posDen_add hdX hdY) hdρ, Q.toReal_add hdX hdY] at hrat
  have htarget : (⟨6115, 10000⟩ : Q).toReal = 6115 / 10000 := by simp [Q.toReal]
  rw [htarget] at hrat
  rw [noRefBudget]
  linarith

/-- Lower bound `6115 / 10000 < refBudget cliffU cliffLevelOnlyWitness`. -/
theorem cliffLevelOnlyWitness_refBudget_gt :
    (6115 / 10000 : ℝ) < refBudget cliffU cliffU_isUnitary cliffLevelOnlyWitness := by
  have hblk_psd : ∀ (ρ : Density (Fin 2 × Fin 2)) (a : Fin 2),
      (Matrix.of fun b₁ b₂ : Fin 2 => ρ.val (a, b₁) (a, b₂)).PosSemidef := fun ρ a => by
    let E : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun b q => if q = (a, b) then 1 else 0
    have hEq : (Matrix.of fun b₁ b₂ : Fin 2 => ρ.val (a, b₁) (a, b₂)) = E * ρ.val * Eᴴ := by
      ext b₁ b₂
      simp only [E, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (a, b₂)]
      · rw [Finset.sum_eq_single (a, b₁)]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hEq]; exact ρ.posSemidef.mul_mul_conjTranspose_same E
  have hSAB : vonNeumannEntropy cliffLevelOnlyWitness
      ≤ (witnessEntQ 3110 19 3129 3091002 1000 true).toReal := by
    rw [vonNeumannEntropy_gram_fin2 cliffLevelOnlyL (by norm_num : (0 : ℝ) < (3129 : ℝ)⁻¹)
      cliffLevelOnlyWitness (by simp [cliffLevelOnlyWitness])]
    have hGpsd : ((((3129 : ℝ)⁻¹ : ℝ) : ℂ) • (cliffLevelOnlyLᴴ * cliffLevelOnlyL)).PosSemidef := by
      have hsm : ((((3129 : ℝ)⁻¹ : ℝ) : ℂ) • (cliffLevelOnlyLᴴ * cliffLevelOnlyL))
          = (3129 : ℝ)⁻¹ • (cliffLevelOnlyLᴴ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (cliffLevelOnlyLᴴ)ᴴ) := by
        ext i j; simp [Complex.real_smul, Matrix.mul_one]
      rw [hsm]; exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same cliffLevelOnlyLᴴ).smul (by positivity)
    rw [neg_trace_matLog_fin2 hGpsd (a := 3110 / 3129) (b := 2 / 3129) (d := 19 / 3129)
      (by simp [cliffLevelOnlyL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)
      (by simp [cliffLevelOnlyL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)
      (by simp [cliffLevelOnlyL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)
      (by simp [cliffLevelOnlyL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)]
    simpa using block_ent_le' (a := 3110) (b := 2) (d := 19) (scale := 3129)
      (tn := 3091002) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSB : vonNeumannEntropy (traceLeftDensity cliffLevelOnlyWitness)
      ≤ (witnessEntQ 2022 1107 3129 3002802 1000 true).toReal := by
    rw [vonNeumannEntropy_eq_neg_trace]
    rw [neg_trace_matLog_fin2 (traceLeftDensity cliffLevelOnlyWitness).posSemidef
      (a := 2022 / 3129) (b := -1430 / 3129) (d := 1107 / 3129)
      (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
            Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
            Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
            Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffLevelOnlyWitness, cliffLevelOnlyL,
            Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)]
    simpa using block_ent_le' (a := 2022) (b := -1430) (d := 1107) (scale := 3129)
      (tn := 3002802) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSX : (witnessEntQ 1682 1090 3129 2771954 1000 false).toReal
        + (witnessEntQ 340 17 3129 356978 1000 false).toReal
      ≤ vonNeumannEntropy (measXDensity cliffLevelOnlyWitness) := by
    rw [measXDensity, vonNeumannEntropy_dephaseLeft_fin2]
    rw [neg_trace_matLog_fin2 (hblk_psd cliffLevelOnlyWitness 0)
        (a := 1682 / 3129) (b := -1354 / 3129) (d := 1090 / 3129)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num),
      neg_trace_matLog_fin2 (hblk_psd cliffLevelOnlyWitness 1)
        (a := 340 / 3129) (b := -76 / 3129) (d := 17 / 3129)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)]
    refine add_le_add ?_ ?_
    · simpa using block_ent_ge' (a := 1682) (b := -1354) (d := 1090) (scale := 3129)
        (tn := 2771954) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa using block_ent_ge' (a := 340) (b := -76) (d := 17) (scale := 3129)
        (tn := 356978) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSY : (witnessEntQ 2962 6938 78225 9594603 1000 false).toReal
        + (witnessEntQ 47588 20737 78225 68270038 1000 false).toReal
      ≤ vonNeumannEntropy (measYDensity cliffU cliffU_isUnitary cliffLevelOnlyWitness) := by
    rw [measYDensity, vonNeumannEntropy_dephaseLeft_fin2]
    set ρY := conjLeftDensity cliffU cliffU_isUnitary cliffLevelOnlyWitness
    rw [neg_trace_matLog_fin2 (hblk_psd ρY 0)
        (a := 2962 / 78225) (b := -4366 / 78225) (d := 6938 / 78225)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num),
      neg_trace_matLog_fin2 (hblk_psd ρY 1)
        (a := 47588 / 78225) (b := -31384 / 78225) (d := 20737 / 78225)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
        (by simp [ρY, conjLeftDensity, cliffU, cliffLevelOnlyWitness, cliffLevelOnlyL, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)]
    refine add_le_add ?_ ?_
    · simpa using block_ent_ge' (a := 2962) (b := -4366) (d := 6938) (scale := 78225)
        (tn := 9594603) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa using block_ent_ge' (a := 47588) (b := -31384) (d := 20737) (scale := 78225)
        (tn := 68270038) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX0 := witnessEntQ_posDen' (a := 1682) (d := 1090) (scale := 3129) (tn := 2771954) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX1 := witnessEntQ_posDen' (a := 340) (d := 17) (scale := 3129) (tn := 356978) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdY0 := witnessEntQ_posDen' (a := 2962) (d := 6938) (scale := 78225) (tn := 9594603) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdY1 := witnessEntQ_posDen' (a := 47588) (d := 20737) (scale := 78225) (tn := 68270038) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdB := witnessEntQ_posDen' (a := 2022) (d := 1107) (scale := 3129) (tn := 3002802) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdAB := witnessEntQ_posDen' (a := 3110) (d := 19) (scale := 3129) (tn := 3091002) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrat := Q.ltB_sound (by norm_num [Q.posDen])
    (Q.posDen_sub (Q.posDen_sub (Q.posDen_add (Q.posDen_add hdX0 hdX1) (Q.posDen_add hdY0 hdY1)) hdB) hdAB)
    cliffLevelOnly_rat_gt
  rw [Q.toReal_sub (Q.posDen_sub (Q.posDen_add (Q.posDen_add hdX0 hdX1) (Q.posDen_add hdY0 hdY1)) hdB) hdAB,
    Q.toReal_sub (Q.posDen_add (Q.posDen_add hdX0 hdX1) (Q.posDen_add hdY0 hdY1)) hdB,
    Q.toReal_add (Q.posDen_add hdX0 hdX1) (Q.posDen_add hdY0 hdY1),
    Q.toReal_add hdX0 hdX1, Q.toReal_add hdY0 hdY1] at hrat
  have htarget : (⟨6115, 10000⟩ : Q).toReal = 6115 / 10000 := by simp [Q.toReal]
  rw [htarget] at hrat
  rw [refBudget]
  linarith

/-- **Two-way separation (direction 1):** `cliffLevelOnlyWitness` breaks `(g)₆`
(`ladderConst cliffU 3 < R₆`) yet strictly fails to beat `unassistedPrice cliffU`. -/
theorem cliffLevelOnlyWitness_breaks_refLadder_6_without_price_gain :
    ladderConst cliffU 3
      < refLadderVal cliffU
          (cqBlockOfX cliffLevelOnlyWitness cliffLevelOnlyWitness_traceLeft_posDef)
          (cqBlockOfY cliffU cliffU_isUnitary cliffLevelOnlyWitness cliffLevelOnlyWitness_traceLeft_posDef) 3 ∧
    unassistedPrice cliffU cliffU_isUnitary
      < refBudget cliffU cliffU_isUnitary cliffLevelOnlyWitness := by
  constructor
  · set hB := cliffLevelOnlyWitness_traceLeft_posDef
    set σ := cqBlockOfX cliffLevelOnlyWitness hB
    set τ := cqBlockOfY cliffU cliffU_isUnitary cliffLevelOnlyWitness hB
    obtain ⟨⟨hsB00, hsB01, hsB10, hsB11⟩, ⟨hs000, hs001, hs010, hs011⟩,
      ⟨hs100, hs101, hs110, hs111⟩, ⟨ht000, ht001, ht010, ht011⟩,
      ⟨ht100, ht101, ht110, ht111⟩⟩ := cliffLevelOnly_blocks_entries
    have hsBi := mat2PowIV_neg_sound σ.sumPosDef.posSemidef 2022 (-1430) 1107 3129 (k := 3) (by norm_num) (by norm_num)
      hsB00 hsB01 hsB10 hsB11
      (by norm_num) (by norm_num)
      ⟨9596685386, 9596685387⟩ ⟨10034010763, 10034010764⟩ ⟨19167450019, 19167450036⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsp0 := mat2PowIV_pos_sound (σ.posSemidef 0) 1682 (-1354) 1090 3129 (k := 3) (by norm_num) (by norm_num)
      hs000 hs001 hs010 hs011
      (by norm_num) (by norm_num)
      ⟨8858912827, 8858912828⟩ ⟨9604203387, 9604203388⟩ ⟨194682366, 194683247⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsp1 := mat2PowIV_pos_sound (σ.posSemidef 1) 340 (-76) 17 3129 (k := 3) (by norm_num) (by norm_num)
      hs100 hs101 hs110 hs111
      (by norm_num) (by norm_num)
      ⟨1140867978, 1140867979⟩ ⟨4850088618, 4850088622⟩ ⟨152990359, 152991784⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have htp0 := mat2PowIV_pos_sound (τ.posSemidef 0) 2962 (-4366) 6938 78225 (k := 3) (by norm_num) (by norm_num)
      ht000 ht001 ht010 ht011
      (by norm_num) (by norm_num)
      ⟨1226539168, 1226539169⟩ ⟨4994740619, 4994740622⟩ ⟨1249769429, 1249769451⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have htp1 := mat2PowIV_pos_sound (τ.posSemidef 1) 47588 (-31384) 20737 78225 (k := 3) (by norm_num) (by norm_num)
      ht100 ht101 ht110 ht111
      (by norm_num) (by norm_num)
      ⟨8727393740, 8727393741⟩ ⟨9557693914, 9557693915⟩ ⟨705608012, 705608147⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hG := ivBlockDiag2_mem (A := fun x =>
        matPow σ.marginal (-(1 : ℝ) / (2 * (3 : ℕ))) * matPow (σ.blocks x) ((1 : ℝ) / (3 : ℕ))
          * matPow σ.marginal (-(1 : ℝ) / (2 * (3 : ℕ))))
      (ivMatMul2_mem (ivMatMul2_mem hsBi hsp0) hsBi)
      (ivMatMul2_mem (ivMatMul2_mem hsBi hsp1) hsBi)
    have hT := ivMatMul4_mem
      (ivMatMul4_mem (cliffU_conjTranspose_eq.symm ▸ cliffU4IV_mem)
        (ivBlockDiag2_mem (A := fun y => matPow (τ.blocks y) ((1 : ℝ) / (3 : ℕ))) htp0 htp1))
      cliffU4IV_mem
    have hM := ivMatMul4_mem hG hT
    have hM3 := ivMatMul4_mem (ivMatMul4_mem hM hM) hM
    have htr : cliffLevelOnly_k3_R_iv.Mem (refLadderVal cliffU σ τ 3) := by
      simpa [refLadderVal, cliffLevelOnly_k3_R_iv, cliffLevelOnly_k3_G_def, cliffLevelOnly_k3_T_def,
          pow_succ, pow_zero, one_mul, cliffU_conjTranspose_eq]
        using ivTrace4_mem hM3
    have hlo : (548 / 1000 : ℝ) < (cliffLevelOnly_k3_R_iv.lo : ℝ) / (ivScale : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) ivScale_real_pos]
      exact_mod_cast cliffLevelOnly_k3_R_iv_lo
    exact lt_of_le_of_lt cliffU_ladderConst_3_le (lt_of_lt_of_le hlo htr.1)
  · exact lt_of_le_of_lt
      (unassistedPrice_le_noRefBudget cliffU cliffU_isUnitary cliffUnassistedOptWitness)
      (lt_trans cliffUnassistedOptWitness_noRefBudget_lt cliffLevelOnlyWitness_refBudget_gt)

/-- **Mechanism 1 commutator witness (`cliffU` + `cliffRefWitness`):**
the reference marginal `ρ_B` fails to commute with the `Y`-block `τ₀`, with exact `(0, 1)` entry
`([ρ_B, τ₀])_{0, 1} = -9298839 / 254562025`. -/
theorem cliffRefWitness_comm_entry :
    let hB := cliffRefWitness_traceLeft_posDef
    let σ := cqBlockOfX cliffRefWitness hB
    let τ := cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness hB
    (σ.marginal * τ.blocks 0 - τ.blocks 0 * σ.marginal) 0 1
        = -((9298839 : ℂ) / 254562025) ∧
      σ.marginal * τ.blocks 0 ≠ τ.blocks 0 * σ.marginal := by
  dsimp only
  obtain ⟨⟨hsB00, hsB01, _, hsB11⟩, _, _, ⟨ht000, ht001, _, ht011⟩, _⟩ :=
    cliffRef_blocks_entries
  have hent : ((cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef).marginal
        * (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef).blocks 0
      - (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef).blocks 0
        * (cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef).marginal) 0 1
      = -((9298839 : ℂ) / 254562025) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hsB00, hsB01, hsB11, ht000, ht001, ht011]
    push_cast
    norm_num
  refine ⟨hent, fun hEq => ?_⟩
  have h0 : ((cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef).marginal
        * (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef).blocks 0
      - (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness cliffRefWitness_traceLeft_posDef).blocks 0
        * (cqBlockOfX cliffRefWitness cliffRefWitness_traceLeft_posDef).marginal) 0 1 = 0 := by
    rw [hEq, sub_self, Matrix.zero_apply]
  rw [hent] at h0
  norm_num at h0

/-- **Mechanism 1 face-observability (`cliffU` + `cliffRefWitness`):**
in every fixed reference basis `V`, dephasing `cliffRefWitness` produces a state with identical
`diagRefAlg V` transcripts that loses price gain, satisfies the level-6 reference inequality `(g)₆`
by Theorem 29, and is distinguished by full reference access `fullRefAlg (Fin 2)`. -/
theorem cliffRefWitness_refAccess_mechanism (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnitary V) :
    FaceEquiv (RefAlgebraProtocols (α := Fin 2) (diagRefAlg V))
      (refAccessSystem cliffRefWitness)
      (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)) ∧
    unassistedPrice cliffU cliffU_isUnitary ≤
      refBudget cliffU cliffU_isUnitary (dephaseRightDensity V hV cliffRefWitness) ∧
    (∃ hBV : (traceLeftDensity (dephaseRightDensity V hV cliffRefWitness)).val.PosDef,
      refLadderVal cliffU
        (cqBlockOfX (dephaseRightDensity V hV cliffRefWitness) hBV)
        (cqBlockOfY cliffU cliffU_isUnitary (dephaseRightDensity V hV cliffRefWitness) hBV) 3
        ≤ ladderConst cliffU 3) ∧
    ¬ FaceEquiv (RefAlgebraProtocols (α := Fin 2) (fullRefAlg (Fin 2)))
      (refAccessSystem cliffRefWitness)
      (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)) := by
  have ⟨hdiag, _, hprice, hfull⟩ := cliffU_refAccess_noncommuting_separation V hV
  exact ⟨hdiag, hprice,
    dephaseRightDensity_satisfies_refLadder cliffU cliffU_isUnitary
      cliffRefWitness cliffRefWitness_traceLeft_posDef V hV 3 (by omega),
    hfull⟩

end CliffMechanismAndSeparation

/-! ### Mechanism 2 (`SO(3)₅` + Closed-Form `doubleTrineState`) -/

section DoubleTrineMechanism2

theorem doubleTrineState_traceLeft_val :
    (traceLeftDensity doubleTrineState).val = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h3 : (((Real.sqrt 3 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (3 : ℂ)⁻¹ := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs3 : ((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul]
    have : Real.sqrt 3 * (1 / 2) * (Real.sqrt 3 * (1 / 2)) = 3 / 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [this]; norm_num
  have hs34 : ((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ) ^ 4 = (9 / 16 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs3]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext b1 b2
  fin_cases b1 <;> fin_cases b2 <;>
    simp only [traceLeftDensity, traceLeft_apply, doubleTrineState, doubleTrineL,
      phasedTrineVec, trineVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.mk_zero, Fin.mk_one,
      Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_div₀,
      map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  all_goals ring_nf
  all_goals try rw [h3]
  all_goals try rw [hs3]
  all_goals try rw [hs34]
  all_goals try rw [hI2]
  all_goals norm_num

theorem doubleTrineState_traceLeft_posDef : (traceLeftDensity doubleTrineState).val.PosDef := by
  rw [doubleTrineState_traceLeft_val]
  exact posDef_real_fin2 (a := 1 / 2) (b := 0) (d := 1 / 2)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)

theorem doubleTrineState_traceLeft_ent :
    vonNeumannEntropy (traceLeftDensity doubleTrineState) = Real.log 2 ∧
    renyi2Entropy (traceLeftDensity doubleTrineState) = Real.log 2 := by
  have hval := doubleTrineState_traceLeft_val
  constructor
  · rw [vonNeumannEntropy_eq_neg_trace]
    rw [neg_trace_matLog_fin2 (traceLeftDensity doubleTrineState).posSemidef
      (a := 1 / 2) (b := 0) (d := 1 / 2)
      (by rw [hval]; simp) (by rw [hval]; simp) (by rw [hval]; simp) (by rw [hval]; simp)]
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, sub_zero,
      Real.sqrt_zero, Real.negMulLog]
    have h1 : ((1 / 2 : ℝ) + 1 / 2) / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.log_inv]; ring
  · rw [renyi2Entropy, hval]
    have htr : (((((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        * (((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))).trace.re = (2 : ℝ)⁻¹ := by
      simp [Matrix.trace]
    rw [htr, Real.log_inv, neg_neg]

theorem doubleTrineState_vonNeumann :
    vonNeumannEntropy doubleTrineState = Real.log 2 := by
  have hgram : doubleTrineLᴴ * doubleTrineL = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h3 : (((Real.sqrt 3 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (3 : ℂ)⁻¹ := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs3 : ((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
      rw [sq, ← Complex.ofReal_mul]
      have : Real.sqrt 3 * (1 / 2) * (Real.sqrt 3 * (1 / 2)) = 3 / 4 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [this]; norm_num
    have hs34 : ((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ) ^ 4 = (9 / 16 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs3]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ext k1 k2
    fin_cases k1 <;> fin_cases k2 <;>
      simp only [doubleTrineL, phasedTrineVec, trineVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.mk_zero, Fin.mk_one,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_div₀, map_one, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
    all_goals ring_nf
    all_goals try rw [h3]
    all_goals try rw [hs3]
    all_goals try rw [hs34]
    all_goals try rw [hI2]
    all_goals norm_num
  rw [vonNeumannEntropy_gram_general (0 : Fin 3) doubleTrineL (c := 1) (by norm_num)
    doubleTrineState (by simp [doubleTrineState]), Complex.ofReal_one, one_smul, hgram]
  have hpsd : (((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    have : (((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [this]; exact Matrix.PosSemidef.one.smul (by positivity)
  rw [neg_trace_matLog_fin2 hpsd (a := 1 / 2) (b := 0) (d := 1 / 2)
    (by simp) (by simp) (by simp) (by simp)]
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, sub_zero,
    Real.sqrt_zero, Real.negMulLog]
  have h1 : ((1 / 2 : ℝ) + 1 / 2) / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_inv]; ring

/-- Closed-form rank-1 `2 × 2` block entropy: if `M = [[a, b], [b, d]]` is PSD with
`a + d = 1 / 3` and `a * d - b ^ 2 = 0`, then `-Tr(M log M) = (1 / 3) * Real.log 3`. -/
private theorem neg_trace_matLog_rank1_third {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef)
    {a b d : ℝ} (ha : M 0 0 = (a : ℂ)) (hb01 : M 0 1 = (b : ℂ))
    (hb10 : M 1 0 = (b : ℂ)) (hd : M 1 1 = (d : ℂ))
    (htr : a + d = 1 / 3) (hdet : a * d - b ^ 2 = 0) :
    -(M * matLog M).trace.re = (1 / 3 : ℝ) * Real.log 3 := by
  rw [neg_trace_matLog_fin2 hM ha hb01 hb10 hd]
  have hD : (a - d) ^ 2 + 4 * b ^ 2 = (1 / 3 : ℝ) ^ 2 := by nlinarith
  rw [hD, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), htr]
  have h1 : ((1 / 3 : ℝ) + 1 / 3) / 2 = (3 : ℝ)⁻¹ := by norm_num
  have h2 : ((1 / 3 : ℝ) - 1 / 3) / 2 = 0 := by norm_num
  rw [h1, h2, Real.negMulLog_zero, add_zero, Real.negMulLog, Real.log_inv]
  ring

theorem doubleTrineState_measX_ent :
    vonNeumannEntropy (measXDensity doubleTrineState) = Real.log 3 := by
  rw [measXDensity, vonNeumannEntropy_dephaseLeft_sum, Fin.sum_univ_three]
  have hblk_psd : ∀ x : Fin 3,
      (Matrix.of fun b₁ b₂ : Fin 2 => doubleTrineState.val (x, b₁) (x, b₂)).PosSemidef := fun x =>
    (cqBlockOfX doubleTrineState doubleTrineState_traceLeft_posDef).posSemidef x
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq33 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [pow_succ, hsq3]
  have hsq34 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq3]; norm_num
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = (3 : ℂ)⁻¹ := by
    rw [inv_pow, hsq3]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h0 : -(Matrix.of (fun b₁ b₂ => doubleTrineState.val (0, b₁) (0, b₂))
      * matLog (Matrix.of fun b₁ b₂ => doubleTrineState.val (0, b₁) (0, b₂))).trace.re
      = (1 / 3 : ℝ) * Real.log 3 := by
    refine neg_trace_matLog_rank1_third (hblk_psd 0) (a := 1 / 3) (b := 0) (d := 0) ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num)
    all_goals
      simp [doubleTrineState, doubleTrineL, phasedTrineVec, trineVec, Matrix.mul_apply,
        Fin.sum_univ_two]
    ring_nf; rw [h3, hI2]; norm_num
  have h1 : -(Matrix.of (fun b₁ b₂ => doubleTrineState.val (1, b₁) (1, b₂))
      * matLog (Matrix.of fun b₁ b₂ => doubleTrineState.val (1, b₁) (1, b₂))).trace.re
      = (1 / 3 : ℝ) * Real.log 3 := by
    refine neg_trace_matLog_rank1_third (hblk_psd 1) (a := 1 / 12) (b := -Real.sqrt 3 / 12) (d := 1 / 4)
      ?_ ?_ ?_ ?_ (by norm_num) (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
    all_goals
      simp only [doubleTrineState, doubleTrineL, phasedTrineVec, trineVec, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_div₀,
        map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring_nf
      rw [h3]
      try rw [hsq3]
      try rw [hsq33]
      try rw [hsq34]
      rw [hI2]
      ring_nf
  have h2 : -(Matrix.of (fun b₁ b₂ => doubleTrineState.val (2, b₁) (2, b₂))
      * matLog (Matrix.of fun b₁ b₂ => doubleTrineState.val (2, b₁) (2, b₂))).trace.re
      = (1 / 3 : ℝ) * Real.log 3 := by
    refine neg_trace_matLog_rank1_third (hblk_psd 2) (a := 1 / 12) (b := Real.sqrt 3 / 12) (d := 1 / 4)
      ?_ ?_ ?_ ?_ (by norm_num) (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
    all_goals
      simp only [doubleTrineState, doubleTrineL, phasedTrineVec, trineVec, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_div₀,
        map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring_nf
      rw [h3]
      try rw [hsq3]
      try rw [hsq33]
      try rw [hsq34]
      rw [hI2]
      ring_nf
  rw [h0, h1, h2]; ring

/-- Algebraic row identities for `so3Real` (`u² + v² + w² = 1` and `vw - uv - uw = 0`). -/
private theorem so3_5_row_identities :
    so3SVal 0 ^ 2 + so3SVal 1 ^ 2 + so3SVal 2 ^ 2 = 1 ∧
    so3SVal 1 * so3SVal 2 - so3SVal 0 * so3SVal 1 - so3SVal 0 * so3SVal 2 = 0 := by
  have hunit := so3_5_isUnitary.1
  have hsym : so3_5_Sᴴ = so3_5_S := by
    ext i j; simp [so3_5_S_eq_so3Real, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsym] at hunit
  constructor
  · have h00 := congrFun (congrFun hunit 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, so3_5_S_eq_so3Real, so3Real,
      Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith
  · have h01 := congrFun (congrFun hunit 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, so3_5_S_eq_so3Real, so3Real,
      Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide),
      ← Complex.ofReal_mul, ← Complex.ofReal_add] at h01
    have hre := congrArg Complex.re h01
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    linarith

/-- Closed-form entries of the `Y`-basis block `τ_y` of `doubleTrineState` under `so3_5_S`. -/
private theorem doubleTrine_Y_block_entry (y : Fin 3) (b1 b2 : Fin 2) :
    let u := so3Real y 0
    let v := so3Real y 1
    let w := so3Real y 2
    let a00 : ℝ := -u + (v + w) / 4
    let a01 : ℝ := (Real.sqrt 3 / 4) * (w - v)
    let a11 : ℝ := (3 / 4 : ℝ) * (v + w)
    (conjLeftDensity so3_5_S so3_5_isUnitary doubleTrineState).val (y, b1) (y, b2)
      = ((((if b1 = 0 ∧ b2 = 0 then (a00 ^ 2 + a01 ^ 2) / 3
            else if b1 = 1 ∧ b2 = 1 then (a01 ^ 2 + a11 ^ 2) / 3
            else (a00 * a01 + a01 * a11) / 3) : ℝ)) : ℂ) := by
  dsimp only
  set u := so3Real y 0
  set v := so3Real y 1
  set w := so3Real y 2
  set a00 : ℝ := -u + (v + w) / 4
  set a01 : ℝ := (Real.sqrt 3 / 4) * (w - v)
  set a11 : ℝ := (3 / 4 : ℝ) * (v + w)
  have hfac : (conjLeftDensity so3_5_S so3_5_isUnitary doubleTrineState).val
      = ((so3_5_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * doubleTrineL)
        * ((so3_5_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * doubleTrineL)ᴴ := by
    simp [conjLeftDensity, doubleTrineState, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hSL : ∀ b k : Fin 2,
      ((so3_5_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * doubleTrineL) (y, b) k
        = Complex.I * (((Real.sqrt 3 : ℝ)⁻¹ : ℝ) : ℂ)
          * ((if b = 0 ∧ k = 0 then a00 else if b = 1 ∧ k = 1 then a11 else a01 : ℝ) : ℂ) := by
    intro b k
    have hsq3c : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    fin_cases b <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        Matrix.kroneckerMap_apply, so3_5_S_eq_so3Real, Matrix.one_apply, doubleTrineL,
        phasedTrineVec, trineVec, a00, a01, a11, u, v, w]
    all_goals ring_nf
    rw [hsq3c]; ring
  rw [hfac, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply, hSL b1 0, hSL b1 1, hSL b2 0, hSL b2 1]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = (3 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases b1 <;> fin_cases b2 <;>
    simp [Complex.conj_I, Complex.conj_ofReal]
  all_goals
    ring_nf
    rw [h3, Complex.I_sq]; ring

/-- Exact closed-form `Y`-measurement entropy `S(measYDensity so3_5_S doubleTrineState) = Real.log 3`
proved purely algebraically from `so3_5_isUnitary` (`u² + v² + w² = 1` and `vw - uv - uw = 0`). -/
theorem doubleTrineState_measY_ent :
    vonNeumannEntropy (measYDensity so3_5_S so3_5_isUnitary doubleTrineState) = Real.log 3 := by
  rw [measYDensity, vonNeumannEntropy_dephaseLeft_sum, Fin.sum_univ_three]
  set ρY := conjLeftDensity so3_5_S so3_5_isUnitary doubleTrineState
  have hblk_psd : ∀ y : Fin 3,
      (Matrix.of fun b₁ b₂ : Fin 2 => ρY.val (y, b₁) (y, b₂)).PosSemidef := fun y =>
    (cqBlockOfY so3_5_S so3_5_isUnitary doubleTrineState doubleTrineState_traceLeft_posDef).posSemidef y
  obtain ⟨hnorm, horth⟩ := so3_5_row_identities
  -- General rank-1 third lemma for any y : Fin 3 given row (u, v, w) of so3Real
  have hy_ent : ∀ y : Fin 3,
      let u := so3Real y 0
      let v := so3Real y 1
      let w := so3Real y 2
      u ^ 2 + v ^ 2 + w ^ 2 = 1 → v * w - u * v - u * w = 0 →
      -(Matrix.of (fun b₁ b₂ => ρY.val (y, b₁) (y, b₂))
        * matLog (Matrix.of fun b₁ b₂ => ρY.val (y, b₁) (y, b₂))).trace.re
      = (1 / 3 : ℝ) * Real.log 3 := by
    intro y u v w hrow hoff
    set a00 : ℝ := -u + (v + w) / 4
    set a01 : ℝ := (Real.sqrt 3 / 4) * (w - v)
    set a11 : ℝ := (3 / 4 : ℝ) * (v + w)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdetA : a00 * a11 - a01 ^ 2 = 0 := by
      simp only [a00, a01, a11]
      nlinarith [hsq3, hoff]
    have htrA2 : a00 ^ 2 + 2 * a01 ^ 2 + a11 ^ 2 = 1 := by
      simp only [a00, a01, a11]
      nlinarith [hsq3, hrow, hoff]
    have hent := doubleTrine_Y_block_entry y
    refine neg_trace_matLog_rank1_third (hblk_psd y)
      (a := (a00 ^ 2 + a01 ^ 2) / 3)
      (b := (a00 * a01 + a01 * a11) / 3)
      (d := (a01 ^ 2 + a11 ^ 2) / 3)
      (by simpa [ρY, a00, a01, a11, u, v, w] using hent 0 0)
      (by simpa [ρY, a00, a01, a11, u, v, w] using hent 0 1)
      (by simpa [ρY, a00, a01, a11, u, v, w] using hent 1 0)
      (by simpa [ρY, a00, a01, a11, u, v, w] using hent 1 1)
      (by linarith [htrA2])
      (by
        have hdet2 : ((a00 ^ 2 + a01 ^ 2) / 3) * ((a01 ^ 2 + a11 ^ 2) / 3)
            - ((a00 * a01 + a01 * a11) / 3) ^ 2 = (a00 * a11 - a01 ^ 2) ^ 2 / 9 := by ring
        rw [hdet2, hdetA]; norm_num)
  have h0 := hy_ent 0 (by simpa [so3Real] using hnorm) (by simpa [so3Real] using horth)
  have h1 := hy_ent 1 (by simp only [so3Real]; nlinarith [hnorm])
    (by simp only [so3Real]; linarith [horth])
  have h2 := hy_ent 2 (by simp only [so3Real]; nlinarith [hnorm])
    (by simp only [so3Real]; linarith [horth])
  rw [h0, h1, h2]; ring

/-- Exact closed form `refBudget so3_5_S so3_5_isUnitary doubleTrineState = 2 log 3 - 2 log 2`. -/
theorem doubleTrineState_refBudget_eq :
    refBudget so3_5_S so3_5_isUnitary doubleTrineState = 2 * Real.log 3 - 2 * Real.log 2 := by
  rw [refBudget, doubleTrineState_measX_ent, doubleTrineState_measY_ent,
    doubleTrineState_traceLeft_ent.1, doubleTrineState_vonNeumann]
  ring

/-- **Mechanism 2 (`SO(3)₅` + `doubleTrineState`):** strictly beats `ladderLevel so3_5_S 3`
and therefore strictly beats `unassistedPrice so3_5_S`, with maximally mixed reference `ρ_B = I/2`. -/
theorem doubleTrine_beats_unassistedPrice :
    refBudget so3_5_S so3_5_isUnitary doubleTrineState < ladderLevel so3_5_S 3 ∧
    ladderLevel so3_5_S 3 ≤ unassistedPrice so3_5_S so3_5_isUnitary := by
  have hlt : refBudget so3_5_S so3_5_isUnitary doubleTrineState < ladderLevel so3_5_S 3 := by
    rw [doubleTrineState_refBudget_eq, ladderLevel]
    have hEq : 2 * Real.log 3 - 2 * Real.log 2 = -Real.log (4 / 9 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hEq]
    exact neg_lt_neg (Real.log_lt_log (ladderConst_pos so3_5_S so3_5_isUnitary 3 (by omega))
      so3_5_ladderConst_3_lt_four_ninths)
  exact ⟨hlt, ladderLevel_le_unassistedPrice so3_5_S so3_5_isUnitary 3 (by omega)⟩

/-- **Mechanism 2 breaks the branch-wise bound `(f)₆`:** immediate contrapositive of
`saving_le_renyi2_gap_of_branchwise` because `S(ρ_B) - H₂(ρ_B) = 0`. -/
theorem doubleTrine_breaks_branchwise_6 :
    ladderConst so3_5_S 3
        * ((traceLeftDensity doubleTrineState).val * (traceLeftDensity doubleTrineState).val).trace.re
      < branchLadderVal so3_5_S
          (cqBlockOfX doubleTrineState doubleTrineState_traceLeft_posDef)
          (cqBlockOfY so3_5_S so3_5_isUnitary doubleTrineState doubleTrineState_traceLeft_posDef) 3 := by
  by_contra hle; push Not at hle
  have hcap := saving_le_renyi2_gap_of_branchwise so3_5_S so3_5_isUnitary doubleTrineState
    doubleTrineState_traceLeft_posDef 3 (by omega)
    (ladderConst_pos so3_5_S so3_5_isUnitary 3 (by omega)) hle
  have ⟨hSB, hH2⟩ := doubleTrineState_traceLeft_ent
  have ⟨hbeat, _⟩ := doubleTrine_beats_unassistedPrice
  rw [ladderLevel] at hbeat
  linarith

/-- **Finite-level price-gap control (`doubleTrineState` at level 2):**
at level `k = 1`, `doubleTrineState` satisfies `(f)₂` (by `branchLadderVal_one_le`) and has zero
Rényi gap `S(ρ_B) - H₂(ρ_B) = 0`, yet strictly beats `unassistedPrice so3_5_S` — refuting any
finite-level price cap that omits the ladder-to-price gap `P - L_{2k}`. -/
theorem doubleTrine_level2_refutes_omitting_price_gap :
    branchLadderVal so3_5_S
        (cqBlockOfX doubleTrineState doubleTrineState_traceLeft_posDef)
        (cqBlockOfY so3_5_S so3_5_isUnitary doubleTrineState doubleTrineState_traceLeft_posDef) 1
      ≤ ladderConst so3_5_S 1
        * ((traceLeftDensity doubleTrineState).val * (traceLeftDensity doubleTrineState).val).trace.re ∧
    vonNeumannEntropy (traceLeftDensity doubleTrineState)
      - renyi2Entropy (traceLeftDensity doubleTrineState) = 0 ∧
    refBudget so3_5_S so3_5_isUnitary doubleTrineState
      < unassistedPrice so3_5_S so3_5_isUnitary := by
  refine ⟨branchLadderVal_one_le so3_5_S so3_5_isUnitary doubleTrineState
      doubleTrineState_traceLeft_posDef, ?_, ?_⟩
  · have ⟨hSB, hH2⟩ := doubleTrineState_traceLeft_ent
    linarith
  · have ⟨h1, h2⟩ := doubleTrine_beats_unassistedPrice
    exact lt_of_lt_of_le h1 h2

/-- **Mechanism 2 face-observability (`so3_5_S` + `doubleTrineState`):**
in every fixed reference basis `V`, dephasing `doubleTrineState` produces a state with identical
`diagRefAlg V` transcripts that loses price gain, satisfies the level-6 reference inequality `(g)₆`
by Theorem 29, and is distinguished by full reference access `fullRefAlg (Fin 2)`. -/
theorem doubleTrine_refAccess_mechanism (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnitary V) :
    FaceEquiv (RefAlgebraProtocols (α := Fin 3) (diagRefAlg V))
      (refAccessSystem doubleTrineState)
      (refAccessSystem (dephaseRightDensity V hV doubleTrineState)) ∧
    unassistedPrice so3_5_S so3_5_isUnitary ≤
      refBudget so3_5_S so3_5_isUnitary (dephaseRightDensity V hV doubleTrineState) ∧
    (∃ hBV : (traceLeftDensity (dephaseRightDensity V hV doubleTrineState)).val.PosDef,
      refLadderVal so3_5_S
        (cqBlockOfX (dephaseRightDensity V hV doubleTrineState) hBV)
        (cqBlockOfY so3_5_S so3_5_isUnitary (dephaseRightDensity V hV doubleTrineState) hBV) 3
        ≤ ladderConst so3_5_S 3) ∧
    ¬ FaceEquiv (RefAlgebraProtocols (α := Fin 3) (fullRefAlg (Fin 2)))
      (refAccessSystem doubleTrineState)
      (refAccessSystem (dephaseRightDensity V hV doubleTrineState)) := by
  have hdiag := refAccess_diag_equiv_dephaseRight V hV doubleTrineState
  have hprice := unassistedPrice_le_refBudget_dephaseRight so3_5_S so3_5_isUnitary V hV doubleTrineState
  have hlad := dephaseRightDensity_satisfies_refLadder so3_5_S so3_5_isUnitary
    doubleTrineState doubleTrineState_traceLeft_posDef V hV 3 (by omega)
  refine ⟨hdiag, hprice, hlad, fun hEq => ?_⟩
  have hst := (refAccess_full_faceEquiv_iff doubleTrineState
    (dephaseRightDensity V hV doubleTrineState)).mp hEq
  rw [← hst] at hprice
  have ⟨h1, h2⟩ := doubleTrine_beats_unassistedPrice
  linarith

/-- **Mechanism 2 commutator & `(g)₆` witness (`so3_5_S` + `doubleTrineState`):**
the reference marginal `ρ_B = I/2` commutes with every `2 × 2` matrix, yet `doubleTrineState`
violates `(g)₆` (`ladderConst so3_5_S 3 < refLadderVal so3_5_S σ τ 3`, exposed via
`refLadderVal_eq_card_mul_branchLadderVal`) and its `Y`-blocks fail to commute with exact entry
`([τ₀, τ₁])_{0, 1} = √3 / 36 ≠ 0`. -/
theorem doubleTrine_comm_and_refLadder_violation :
    let hB := doubleTrineState_traceLeft_posDef
    let σ := cqBlockOfX doubleTrineState hB
    let τ := cqBlockOfY so3_5_S so3_5_isUnitary doubleTrineState hB
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, σ.marginal * M = M * σ.marginal) ∧
    ladderConst so3_5_S 3 < refLadderVal so3_5_S σ τ 3 ∧
    (τ.blocks 0 * τ.blocks 1 - τ.blocks 1 * τ.blocks 0) 0 1 = (((Real.sqrt 3 / 36 : ℝ) : ℂ)) ∧
    τ.blocks 0 * τ.blocks 1 ≠ τ.blocks 1 * τ.blocks 0 := by
  dsimp only
  set hB := doubleTrineState_traceLeft_posDef
  set σ := cqBlockOfX doubleTrineState hB
  set τ := cqBlockOfY so3_5_S so3_5_isUnitary doubleTrineState hB
  have hσm : σ.marginal = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 : σ.marginal = (traceLeftDensity doubleTrineState).val := by
      ext b₁ b₂; simp [σ, cqBlockOfX, CQBlock.marginal, traceLeftDensity, traceLeft_apply]
    rw [h1, doubleTrineState_traceLeft_val]
  have hcomm_ent : (τ.blocks 0 * τ.blocks 1 - τ.blocks 1 * τ.blocks 0) 0 1
      = (((Real.sqrt 3 / 36 : ℝ) : ℂ)) := by
    obtain ⟨hnorm, horth⟩ := so3_5_row_identities
    have h0 := doubleTrine_Y_block_entry 0
    have h1 := doubleTrine_Y_block_entry 1
    set s0 := so3SVal 0
    set s1 := so3SVal 1
    set s2 := so3SVal 2
    set a00_0 : ℝ := -s0 + (s1 + s2) / 4
    set a01_0 : ℝ := (Real.sqrt 3 / 4) * (s2 - s1)
    set a11_0 : ℝ := (3 / 4 : ℝ) * (s1 + s2)
    set a00_1 : ℝ := -s1 + (-s2 + s0) / 4
    set a01_1 : ℝ := (Real.sqrt 3 / 4) * (s0 - (-s2))
    set a11_1 : ℝ := (3 / 4 : ℝ) * (-s2 + s0)
    have ht0_00 : τ.blocks 0 0 0 = (((a00_0 ^ 2 + a01_0 ^ 2) / 3 : ℝ) : ℂ) := by
      simpa [τ, cqBlockOfY, cqBlockOfX, so3Real, s0, s1, s2, a00_0, a01_0, a11_0] using h0 0 0
    have ht0_01 : τ.blocks 0 0 1 = (((a00_0 * a01_0 + a01_0 * a11_0) / 3 : ℝ) : ℂ) := by
      simpa [τ, cqBlockOfY, cqBlockOfX, so3Real, s0, s1, s2, a00_0, a01_0, a11_0] using h0 0 1
    have ht0_11 : τ.blocks 0 1 1 = (((a01_0 ^ 2 + a11_0 ^ 2) / 3 : ℝ) : ℂ) := by
      simpa [τ, cqBlockOfY, cqBlockOfX, so3Real, s0, s1, s2, a00_0, a01_0, a11_0] using h0 1 1
    have ht1_00 : τ.blocks 1 0 0 = (((a00_1 ^ 2 + a01_1 ^ 2) / 3 : ℝ) : ℂ) := by
      simpa [τ, cqBlockOfY, cqBlockOfX, so3Real, s0, s1, s2, a00_1, a01_1, a11_1] using h1 0 0
    have ht1_01 : τ.blocks 1 0 1 = (((a00_1 * a01_1 + a01_1 * a11_1) / 3 : ℝ) : ℂ) := by
      simpa [τ, cqBlockOfY, cqBlockOfX, so3Real, s0, s1, s2, a00_1, a01_1, a11_1] using h1 0 1
    have ht1_11 : τ.blocks 1 1 1 = (((a01_1 ^ 2 + a11_1 ^ 2) / 3 : ℝ) : ℂ) := by
      simpa [τ, cqBlockOfY, cqBlockOfX, so3Real, s0, s1, s2, a00_1, a01_1, a11_1] using h1 1 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      ht0_00, ht0_01, ht0_11, ht1_00, ht1_01, ht1_11,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    refine congrArg ((↑) : ℝ → ℂ) ?_
    have hfac :
        ((a00_0 ^ 2 + a01_0 ^ 2) / 3 * ((a00_1 * a01_1 + a01_1 * a11_1) / 3) +
          (a00_0 * a01_0 + a01_0 * a11_0) / 3 * ((a01_1 ^ 2 + a11_1 ^ 2) / 3)) -
        ((a00_1 ^ 2 + a01_1 ^ 2) / 3 * ((a00_0 * a01_0 + a01_0 * a11_0) / 3) +
          (a00_1 * a01_1 + a01_1 * a11_1) / 3 * ((a01_0 ^ 2 + a11_0 ^ 2) / 3))
        = -((s1 + s2 - s0) ^ 2) * (Real.sqrt 3 / 36)
          * (-(s0 ^ 2 + s1 ^ 2 + s2 ^ 2) + (s1 * s2 - s0 * s1 - s0 * s2)) := by
      simp only [a00_0, a01_0, a11_0, a00_1, a01_1, a11_1]
      ring
    have ht0sq : (s1 + s2 - s0) ^ 2 = 1 := by
      have : (s1 + s2 - s0) ^ 2 = (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) + 2 * (s1 * s2 - s0 * s1 - s0 * s2) := by
        ring
      rw [this, hnorm, horth]; ring
    rw [hfac, ht0sq, hnorm, horth]
    ring
  refine ⟨fun M => by rw [hσm, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one],
    ?_, hcomm_ent, ?_⟩
  · have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    have href := refLadderVal_eq_card_mul_branchLadderVal so3_5_S σ τ 3 (by omega) (by
      rw [hσm, hcard, Complex.ofReal_inv, Complex.ofReal_ofNat])
    rw [href, hcard]
    have htr2 : ((traceLeftDensity doubleTrineState).val
        * (traceLeftDensity doubleTrineState).val).trace.re = 1 / 2 := by
      rw [doubleTrineState_traceLeft_val]
      simp [Matrix.trace]
    have hbr := doubleTrine_breaks_branchwise_6
    rw [htr2] at hbr
    linarith
  · intro hEq
    have h0 : (τ.blocks 0 * τ.blocks 1 - τ.blocks 1 * τ.blocks 0) 0 1 = 0 := by
      rw [hEq, sub_self, Matrix.zero_apply]
    rw [hcomm_ent] at h0
    have hr : Real.sqrt 3 / 36 = 0 := Complex.ofReal_eq_zero.mp h0
    have hpos : (0 : ℝ) < Real.sqrt 3 / 36 := by positivity
    linarith

end DoubleTrineMechanism2

/-! ### `SO(9)₂` Non-Tight Level-6 and KD-Independence Refutation -/

section SO9Refutation

/-- `so9_2_spinorState = |X⟩⟨X|` (index 6) is KD-independent on `so9_2_S`. -/
theorem so9_2_spinorState_isKDIndependent :
    IsKDIndependent so9_2_S so9_2_isUnitary so9_2_spinorState := by
  intro x y
  have hS_sym : so9_2_Sᴴ = so9_2_S := by
    ext i j
    simp only [Matrix.conjTranspose_apply, so9_2_S, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    fin_cases i <;> fin_cases j <;> rfl
  have hval : ∀ i j : Fin 8, so9_2_spinorState.val i j = if i = 6 ∧ j = 6 then 1 else 0 := by
    intro i j
    simp [so9_2_spinorState, sectorDensity, pureDensity]
    by_cases hi : i = 6 <;> by_cases hj : j = 6 <;> simp [hi, hj]
  have hkd : kdDist so9_2_S so9_2_spinorState x y
      = if x = 6 then so9_2_S y 6 * so9_2_S 6 y else 0 := by
    rw [kdDist, hS_sym, Matrix.mul_apply, Finset.sum_eq_single (6 : Fin 8)]
    · rw [hval]; by_cases hx : x = 6 <;> simp [hx]
    · intro k _ hk; rw [hval]; simp [hk]
    · simp
  have hconj : (conjDensity so9_2_S so9_2_isUnitary so9_2_spinorState).val y y
      = so9_2_S y 6 * so9_2_S 6 y := by
    simp only [conjDensity, hS_sym]
    rw [Matrix.mul_apply, Finset.sum_eq_single (6 : Fin 8)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (6 : Fin 8)]
      · rw [hval]; simp
      · intro k _ hk; rw [hval]; simp [hk]
      · simp
    · intro k _ hk
      have : (so9_2_S * so9_2_spinorState.val) y k = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ => by rw [hval]; simp [hk]
      rw [this, zero_mul]
    · simp
  have hSreal : ∀ i j : Fin 8, (so9_2_S i j).im = 0 := by
    intro i j; simp [so9_2_S]
  rw [hkd, hconj, hval]
  by_cases hx : x = 6
  · subst hx
    simp only [ite_true, and_self, Complex.one_re, Complex.ofReal_one, one_mul]
    apply Complex.ext
    · simp
    · simp [Complex.mul_im, hSreal]
  · simp [hx]

/-- `so9_2_spinorState` has exact unassisted budget `2 * Real.log 2`. -/
theorem so9_2_spinorState_noRefBudget :
    noRefBudget so9_2_S so9_2_isUnitary so9_2_spinorState = 2 * Real.log 2 := by
  have hpure : vonNeumannEntropy so9_2_spinorState = 0 := by
    have hdiag : so9_2_spinorState.val = Matrix.diagonal (fun i : Fin 8 => (((if i = 6 then (1 : ℝ) else 0 : ℝ) : ℂ))) := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h : i = 6 <;> simp [so9_2_spinorState, sectorDensity, pureDensity, h]
      · simp [so9_2_spinorState, sectorDensity, pureDensity, Matrix.diagonal_apply_ne _ hij]
        intro hj hi; exact hij (hi.trans hj.symm)
    rw [vonNeumannEntropy_eq_neg_trace, hdiag]
    have hlog : matLog (Matrix.diagonal (fun i : Fin 8 => (((if i = 6 then (1 : ℝ) else 0 : ℝ) : ℂ)))) = 0 := by
      rw [matLog_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h : i = 6 <;> simp [h]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hlog, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero]
  have hSX : vonNeumannEntropy (dephased so9_2_spinorState) = 0 := by
    rw [vonNeumannEntropy_dephased, Finset.sum_eq_single (6 : Fin 8)]
    · simp [so9_2_spinorState, sectorDensity, pureDensity]
    · intro i _ hi; simp [so9_2_spinorState, sectorDensity, pureDensity, hi]
    · simp
  have hSY : vonNeumannEntropy (dephased (conjDensity so9_2_S so9_2_isUnitary so9_2_spinorState))
      = 2 * Real.log 2 := by
    have hS_sym : so9_2_Sᴴ = so9_2_S := by
      ext i j; simp only [Matrix.conjTranspose_apply, so9_2_S, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal]
      fin_cases i <;> fin_cases j <;> rfl
    have hval : ∀ i j : Fin 8, so9_2_spinorState.val i j = if i = 6 ∧ j = 6 then 1 else 0 := by
      intro i j; simp [so9_2_spinorState, sectorDensity, pureDensity]
      by_cases hi : i = 6 <;> by_cases hj : j = 6 <;> simp [hi, hj]
    have hdiagY : ∀ y : Fin 8,
        ((conjDensity so9_2_S so9_2_isUnitary so9_2_spinorState).val y y).re
          = (so9_2_S y 6 * so9_2_S 6 y).re := fun y => by
      simp only [conjDensity, hS_sym]
      congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single (6 : Fin 8)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (6 : Fin 8)]
        · rw [hval]; simp
        · intro k _ hk; rw [hval]; simp [hk]
        · simp
      · intro k _ hk
        have : (so9_2_S * so9_2_spinorState.val) y k = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ => by rw [hval]; simp [hk]
        rw [this, zero_mul]
      · simp
    have hcol6 : ∀ y : Fin 8, (so9_2_S y 6 * so9_2_S 6 y).re =
        if y = 0 ∨ y = 1 ∨ y = 6 ∨ y = 7 then (4 : ℝ)⁻¹ else 0 := by
      intro y; fin_cases y <;> simp [so9_2_S, so9_2_mat] <;> norm_num
    rw [vonNeumannEntropy_dephased]
    simp_rw [hdiagY, hcol6]
    rw [Fin.sum_univ_eight]
    norm_num [Real.negMulLog]
    have h14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [h14]; ring
  rw [noRefBudget, hSX, hSY, hpure]; ring

/-- Integer matrix `18 * (Sᴴ D S)` where `D = diag(1, 1, 1, 1, 3, 1, 0, 0)` — completely
independent of `cos(2kπ/9)` because `D = I + 2 E₄₄ - E₆₆ - E₇₇` and columns `4, 6, 7` of
`so9_2_S` are purely rational! -/
private def so9_R18 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 13 | 0, 1 => 13 | 0, 2 => -4 | 0, 3 => -4 | 0, 4 => 8  | 0, 5 => -4
    | 1, 0 => 13 | 1, 1 => 13 | 1, 2 => -4 | 1, 3 => -4 | 1, 4 => 8  | 1, 5 => -4
    | 2, 0 => -4 | 2, 1 => -4 | 2, 2 => 22 | 2, 3 => 4  | 2, 4 => -8 | 2, 5 => 4
    | 3, 0 => -4 | 3, 1 => -4 | 3, 2 => 4  | 3, 3 => 22 | 3, 4 => -8 | 3, 5 => 4
    | 4, 0 => 8  | 4, 1 => 8  | 4, 2 => -8 | 4, 3 => -8 | 4, 4 => 34 | 4, 5 => -8
    | 5, 0 => -4 | 5, 1 => -4 | 5, 2 => 4  | 5, 3 => 4  | 5, 4 => -8 | 5, 5 => 22
    | 6, 6 => 9  | 6, 7 => 9
    | 7, 6 => 9  | 7, 7 => 9
    | _, _ => 0

private def so9_dVec (i : Fin 8) : ℤ :=
  match i.val with | 4 => 3 | 6 => 0 | 7 => 0 | _ => 1

private def so9_DR18 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => so9_dVec i * so9_R18 i j

private theorem so9_DR18_cube_trace :
    (so9_DR18 * so9_DR18 * so9_DR18).trace = 1536776 := by
  decide

/-- **Exact rational evaluation on `SO(9)₂`:**
`ladderVal so9_2_S so9_2_level6_dist so9_2_level6_dist 3 = 192097 / 746496 > 1 / 4`,
hence `ladderLevel so9_2_S 3 < 2 * Real.log 2`. -/
theorem so9_2_level6_dist_val :
    ladderVal so9_2_S so9_2_level6_dist so9_2_level6_dist 3 = 192097 / 746496 := by
  set s : ℝ := (1 / 32 : ℝ) ^ ((1 : ℝ) / 3)
  have hs3 : s ^ 3 = 1 / 32 := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hs6 : s ^ 6 = 1 / 1024 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hs3]; norm_num
  have h27 : (27 / 32 : ℝ) ^ ((1 : ℝ) / 3) = 3 * s := by
    rw [show (27 / 32 : ℝ) = 27 * (1 / 32) by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have h3 : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
      rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h3]
  let D : Matrix (Fin 8) (Fin 8) ℂ := Matrix.diagonal fun i => ((so9_dVec i : ℝ) : ℂ)
  have hDp : (Matrix.diagonal fun i : Fin 8 => (((so9_2_level6_dist.val i) ^ ((1 : ℝ) / (3 : ℕ)) : ℝ) : ℂ))
      = (s : ℂ) • D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp [D, so9_2_level6_dist, so9_dVec, s]
      · simp [D, so9_2_level6_dist, so9_dVec, s]
      · simp [D, so9_2_level6_dist, so9_dVec, s]
      · simp [D, so9_2_level6_dist, so9_dVec, s]
      · simp only [D, so9_2_level6_dist, so9_dVec, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        change (((27 / 32 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) = (s : ℂ) * ((3 : ℝ) : ℂ)
        rw [h27]; push_cast; ring
      · simp [D, so9_2_level6_dist, so9_dVec, s]
      · simp [D, so9_2_level6_dist, so9_dVec, s]
      · simp [D, so9_2_level6_dist, so9_dVec, s]
    · simp [D, Matrix.diagonal_apply_ne _ hij]
  -- Key rank-3 reduction: D = 1 + 2 E_44 - E_66 - E_77 => Sᴴ D S = (1/18) • so9_R18
  have hSDS : so9_2_Sᴴ * D * so9_2_S = (((18 : ℝ)⁻¹ : ℝ) : ℂ) • (so9_R18.map (Int.cast : ℤ → ℂ)) := by
    have hD_decomp : D = 1 + (2 : ℂ) • Matrix.diagonal (fun i : Fin 8 => if i = 4 then 1 else 0)
        - Matrix.diagonal (fun i : Fin 8 => if i = 6 then 1 else 0)
        - Matrix.diagonal (fun i : Fin 8 => if i = 7 then 1 else 0) := by
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [D, so9_dVec]; norm_num
      · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hE : ∀ k : Fin 8,
        so9_2_Sᴴ * Matrix.diagonal (fun i : Fin 8 => if i = k then (1 : ℂ) else 0) * so9_2_S
          = Matrix.of fun i j => so9_2_Sᴴ i k * so9_2_S k j := fun k => by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [Matrix.mul_diagonal]; simp
      · intro m _ hm; rw [Matrix.mul_diagonal]; simp [hm]
      · simp
    rw [hD_decomp, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_one, so9_2_isUnitary.2, Matrix.mul_smul, Matrix.smul_mul,
      hE 4, hE 6, hE 7]
    have hS_sym : so9_2_Sᴴ = so9_2_S := by
      ext i j; simp only [Matrix.conjTranspose_apply, so9_2_S, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hS_sym]
    let c4 : Fin 8 → ℤ := fun k => match k.val with
      | 0 => 2 | 1 => 2 | 2 => -2 | 3 => -2 | 4 => 4 | 5 => -2 | _ => 0
    let c6 : Fin 8 → ℤ := fun k => match k.val with
      | 0 => 1 | 1 => -1 | 6 => 1 | 7 => -1 | _ => 0
    let c7 : Fin 8 → ℤ := fun k => match k.val with
      | 0 => 1 | 1 => -1 | 6 => -1 | 7 => 1 | _ => 0
    have hcol4 : ∀ k : Fin 8, so9_2_S k 4 = ((c4 k : ℂ) / 6) := by
      intro k; fin_cases k <;> simp [so9_2_S, so9_2_mat, c4] <;> norm_num
    have hcol6 : ∀ k : Fin 8, so9_2_S k 6 = ((c6 k : ℂ) / 2) := by
      intro k; fin_cases k <;> simp [so9_2_S, so9_2_mat, c6]
    have hcol7 : ∀ k : Fin 8, so9_2_S k 7 = ((c7 k : ℂ) / 2) := by
      intro k; fin_cases k <;> simp [so9_2_S, so9_2_mat, c7]
    have hrow4 : ∀ k : Fin 8, so9_2_S 4 k = so9_2_S k 4 := fun k => by
      have := congrFun (congrFun hS_sym 4) k
      simpa [Matrix.conjTranspose_apply, so9_2_S] using this.symm
    have hrow6 : ∀ k : Fin 8, so9_2_S 6 k = so9_2_S k 6 := fun k => by
      have := congrFun (congrFun hS_sym 6) k
      simpa [Matrix.conjTranspose_apply, so9_2_S] using this.symm
    have hrow7 : ∀ k : Fin 8, so9_2_S 7 k = so9_2_S k 7 := fun k => by
      have := congrFun (congrFun hS_sym 7) k
      simpa [Matrix.conjTranspose_apply, so9_2_S] using this.symm
    have hint : ∀ i j : Fin 8,
        (if i = j then (36 : ℤ) else 0) + 2 * (c4 i * c4 j) - 9 * (c6 i * c6 j) - 9 * (c7 i * c7 j)
          = 2 * so9_R18 i j := by decide
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.map_apply, hrow4, hrow6, hrow7, hcol4, hcol6, hcol7]
    have hcast : (((if i = j then (36 : ℤ) else 0) + 2 * (c4 i * c4 j) - 9 * (c6 i * c6 j)
        - 9 * (c7 i * c7 j) : ℤ) : ℂ) = ((2 * so9_R18 i j : ℤ) : ℂ) := by
      exact_mod_cast hint i j
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] at hcast ⊢ <;> push_cast at hcast ⊢ <;>
      linear_combination (1 / 36 : ℂ) * hcast
  have hDR : D * (so9_2_Sᴴ * D * so9_2_S)
      = (((18 : ℝ)⁻¹ : ℝ) : ℂ) • (so9_DR18.map (Int.cast : ℤ → ℂ)) := by
    rw [hSDS, Matrix.mul_smul]
    congr 1
    ext i j
    simp [D, so9_DR18, Matrix.diagonal_mul]
  unfold ladderVal
  simp only [hDp, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hDR]
  have hpow3 : (((s : ℂ) * ((s : ℂ) * (((18 : ℝ)⁻¹ : ℝ) : ℂ))) • (so9_DR18.map (Int.cast : ℤ → ℂ))) ^ 3
      = (((s ^ 6 * (18 : ℝ)⁻¹ ^ 3 : ℝ) : ℂ))
        • ((so9_DR18 * so9_DR18 * so9_DR18).map (Int.cast : ℤ → ℂ)) := by
    have hmap_mul : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ,
        A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map (Int.cast : ℤ → ℂ) := by
      intro A B; ext i j; simp [Matrix.mul_apply]
    simp only [pow_succ, pow_zero, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmap_mul]
    congr 1
    push_cast; ring
  rw [hpow3, Matrix.trace_smul, smul_eq_mul]
  have htr_map : ((so9_DR18 * so9_DR18 * so9_DR18).map (Int.cast : ℤ → ℂ)).trace
      = (((so9_DR18 * so9_DR18 * so9_DR18).trace : ℝ) : ℂ) := by
    simp [Matrix.trace]
  rw [htr_map, so9_DR18_cube_trace, ← Complex.ofReal_mul, Complex.ofReal_re, hs6]
  norm_num

theorem so9_2_ladderLevel_3_lt : ladderLevel so9_2_S 3 < 2 * Real.log 2 := by
  have hge : (192097 / 746496 : ℝ) ≤ ladderConst so9_2_S 3 := by
    rw [← so9_2_level6_dist_val]
    exact le_csSup (ladderVal_bddAbove so9_2_S so9_2_isUnitary 3 (by omega))
      ⟨(so9_2_level6_dist, so9_2_level6_dist), rfl⟩
  have hgt : (1 / 4 : ℝ) < ladderConst so9_2_S 3 := lt_of_lt_of_le (by norm_num) hge
  rw [ladderLevel]
  have h2log2 : 2 * Real.log 2 = -Real.log (1 / 4 : ℝ) := by
    rw [one_div, Real.log_inv, neg_neg, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [h2log2]
  exact neg_lt_neg (Real.log_lt_log (by norm_num) hgt)

/-- Purely algebraic cubic-root interval brackets for `cos(2π/9), cos(4π/9), cos(8π/9)` via
`t³ - 3t + 1 = 0`. -/
private theorem so9_2_cos_iv :
    let t1IV : IV := ⟨15320888862, 15320888863⟩
    let t2IV : IV := ivSub (ivMul t1IV t1IV) (ivConst 2 1)
    let t4IV : IV := ivNeg (ivAdd t1IV t2IV)
    (ivDivNat t1IV 2).Mem (Real.cos (2 * Real.pi / 9)) ∧
    (ivDivNat t2IV 2).Mem (Real.cos (4 * Real.pi / 9)) ∧
    (ivDivNat t4IV 2).Mem (Real.cos (8 * Real.pi / 9)) := by
  intro t1IV t2IV t4IV
  set t1 : ℝ := 2 * Real.cos (2 * Real.pi / 9)
  set t2 : ℝ := 2 * Real.cos (4 * Real.pi / 9)
  set t4 : ℝ := 2 * Real.cos (8 * Real.pi / 9)
  have ht12 : t1 ^ 2 - 2 = t2 := by
    have h := Real.cos_two_mul (2 * Real.pi / 9)
    rw [show 2 * (2 * Real.pi / 9) = 4 * Real.pi / 9 by ring] at h
    simp only [t1, t2]; nlinarith
  have hsum : t1 + t2 + t4 = 0 := by
    have h1 : 4 * Real.pi / 9 = -(2 * Real.pi / 9 + 4 * Real.pi / 3) + 2 * Real.pi := by ring
    have h2 : 8 * Real.pi / 9 = 2 * Real.pi / 9 + 2 * Real.pi / 3 := by ring
    simp only [t1, t2, t4]
    rw [h1, Real.cos_add_two_pi, Real.cos_neg, h2, Real.cos_add, Real.cos_add]
    have hc1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hc2 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hc1, hs1, hc2, hs2]; ring
  have hcub : t1 ^ 3 - 3 * t1 + 1 = 0 := by
    have h := Real.cos_three_mul (2 * Real.pi / 9)
    have harg : 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three] at h
    simp only [t1]; linarith
  have ht1_gt1 : 1 < t1 := by
    have hlt : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 9) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hlt
    simp only [t1]; linarith
  have ht1_lo : (15320888862 : ℝ) / (ivScale : ℝ) ≤ t1 := by
    by_contra hlt; push Not at hlt
    have hfac : ((15320888862 : ℝ) / (ivScale : ℝ)) ^ 3 - 3 * ((15320888862 : ℝ) / (ivScale : ℝ)) + 1
          - (t1 ^ 3 - 3 * t1 + 1)
        = ((15320888862 : ℝ) / (ivScale : ℝ) - t1)
          * (((15320888862 : ℝ) / (ivScale : ℝ)) ^ 2 + ((15320888862 : ℝ) / (ivScale : ℝ)) * t1 + t1 ^ 2 - 3) := by
      ring
    have hpos : 0 < ((15320888862 : ℝ) / (ivScale : ℝ)) ^ 2
        + ((15320888862 : ℝ) / (ivScale : ℝ)) * t1 + t1 ^ 2 - 3 := by
      norm_num [ivScale] at hlt ⊢; nlinarith
    have hneg : ((15320888862 : ℝ) / (ivScale : ℝ)) ^ 3
        - 3 * ((15320888862 : ℝ) / (ivScale : ℝ)) + 1 < 0 := by norm_num [ivScale]
    nlinarith
  have ht1_hi : t1 ≤ (15320888863 : ℝ) / (ivScale : ℝ) := by
    by_contra hlt; push Not at hlt
    have hfac : (t1 ^ 3 - 3 * t1 + 1)
          - (((15320888863 : ℝ) / (ivScale : ℝ)) ^ 3 - 3 * ((15320888863 : ℝ) / (ivScale : ℝ)) + 1)
        = (t1 - (15320888863 : ℝ) / (ivScale : ℝ))
          * (t1 ^ 2 + t1 * ((15320888863 : ℝ) / (ivScale : ℝ)) + ((15320888863 : ℝ) / (ivScale : ℝ)) ^ 2 - 3) := by
      ring
    have hpos : 0 < t1 ^ 2 + t1 * ((15320888863 : ℝ) / (ivScale : ℝ))
        + ((15320888863 : ℝ) / (ivScale : ℝ)) ^ 2 - 3 := by
      norm_num [ivScale] at hlt ⊢; nlinarith
    have hpos2 : 0 < ((15320888863 : ℝ) / (ivScale : ℝ)) ^ 3
        - 3 * ((15320888863 : ℝ) / (ivScale : ℝ)) + 1 := by norm_num [ivScale]
    nlinarith
  have hm1 : t1IV.Mem t1 := ⟨ht1_lo, ht1_hi⟩
  have hm2 : t2IV.Mem t2 := by
    rw [← ht12, sq]; exact ivSub_mem (ivMul_mem hm1 hm1) (by simpa using ivConst_mem (num := 2) (den := 1) (by norm_num))
  have hm4 : t4IV.Mem t4 := by
    rw [show t4 = -(t1 + t2) by linarith [hsum]]; exact ivNeg_mem (ivAdd_mem hm1 hm2)
  exact ⟨by simpa [t1] using ivDivNat_mem (n := 2) (by norm_num) hm1,
    by simpa [t2] using ivDivNat_mem (n := 2) (by norm_num) hm2,
    by simpa [t4] using ivDivNat_mem (n := 2) (by norm_num) hm4⟩

/-- Helper: computes the `IV` eigenvalue intervals `(l1, l2)` for `Y[2], Y[3], Y[5]` of
`so9_2_qubitWitness` given `sq_iv` bracketing `√((a - d)² + 4 b²)`. -/
private def so9_Y_sl_iv (p0 p1 p2 : IV) (b k : Fin 2) : IV :=
  let base : IV := if b = 0 ∧ k = 1 then ivConst 3 1 else if b = 1 ∧ k = 0 then ivConst (-9) 1 else ivZero
  let c2 : ℤ := match b.val, k.val with | 0, 0 => -12 | 0, 1 => -20 | 1, 0 => -26 | _, _ => -32
  let c3 : ℤ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 6   | 1, 0 => 0   | _, _ => 4
  let c5 : ℤ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 2   | 1, 0 => 30  | _, _ => 16
  ivDivNat
    (ivAdd (ivAdd base (ivMul (ivConst c2 1) p0))
      (ivAdd (ivMul (ivConst c3 1) p1) (ivMul (ivConst c5 1) p2))) 3

private def so9_Y_blk_iv (p0 p1 p2 : IV) : IV × IV × IV :=
  let s00 := so9_Y_sl_iv p0 p1 p2 0 0
  let s01 := so9_Y_sl_iv p0 p1 p2 0 1
  let s10 := so9_Y_sl_iv p0 p1 p2 1 0
  let s11 := so9_Y_sl_iv p0 p1 p2 1 1
  let a := ivDivNat (ivAdd (ivMul s00 s00) (ivMul s01 s01)) 896
  let b := ivDivNat (ivAdd (ivMul s00 s10) (ivMul s01 s11)) 896
  let d := ivDivNat (ivAdd (ivMul s10 s10) (ivMul s11 s11)) 896
  (a, b, d)

private def so9_Y_disc_iv (p0 p1 p2 : IV) : IV :=
  let (a, b, d) := so9_Y_blk_iv p0 p1 p2
  let diff := ivSub a d
  ivAdd (ivMul diff diff) (ivMul (ivConst 4 1) (ivMul b b))

private def so9_Y_eigs_iv (p0 p1 p2 sqIV : IV) : IV × IV :=
  let (a, _, d) := so9_Y_blk_iv p0 p1 p2
  let s := ivAdd a d
  (ivDivNat (ivAdd s sqIV) 2, ivDivNat (ivSub s sqIV) 2)

private def so9_c1IV : IV := ivDivNat ⟨15320888862, 15320888863⟩ 2
private def so9_c2IV : IV :=
  ivDivNat (ivSub (ivMul ⟨15320888862, 15320888863⟩ ⟨15320888862, 15320888863⟩) (ivConst 2 1)) 2
private def so9_c4IV : IV :=
  ivDivNat (ivNeg (ivAdd ⟨15320888862, 15320888863⟩
    (ivSub (ivMul ⟨15320888862, 15320888863⟩ ⟨15320888862, 15320888863⟩) (ivConst 2 1)))) 2

private def so9_Y2_sqIV : IV := ⟨6218510349, 6218510973⟩
private def so9_Y3_sqIV : IV := ⟨126583806, 126584044⟩
private def so9_Y5_sqIV : IV := ⟨3222844692, 3222845054⟩

private def so9_Y2_eigs : IV × IV := so9_Y_eigs_iv so9_c1IV so9_c2IV so9_c4IV so9_Y2_sqIV
private def so9_Y3_eigs : IV × IV := so9_Y_eigs_iv so9_c2IV so9_c4IV so9_c1IV so9_Y3_sqIV
private def so9_Y5_eigs : IV × IV := so9_Y_eigs_iv so9_c4IV so9_c1IV so9_c2IV so9_Y5_sqIV

private def ivEntHiQ (p : IV × IV) : Q :=
  Q.add (Q.mul ⟨p.1.hi, ivScale⟩ (Q.negLogHi ⟨p.1.lo, ivScale⟩))
    (Q.mul ⟨p.2.hi, ivScale⟩ (Q.negLogHi ⟨p.2.lo, ivScale⟩))

private theorem so9_qubitWitness_rat_lt :
    let eX0 := Q.add (Q.mul ⟨1, 896⟩ (Q.negLogHi ⟨1, 896⟩)) (Q.mul ⟨9, 896⟩ (Q.negLogHi ⟨9, 896⟩))
    let sX := Q.add (Q.add (Q.add eX0 (Q.add eX0 eX0)) (witnessEntQ 136 425 896 556863 1000 true))
        (Q.add (witnessEntQ 10 4 896 13416 1000 true) (witnessEntQ 2 289 896 290663 1000 true))
    let eY0 := witnessEntQ 52 40 8064 57271 1000 true
    let sY := Q.add (Q.add (Q.add eY0 (Q.add eY0 eY0)) (ivEntHiQ so9_Y2_eigs))
        (Q.add (ivEntHiQ so9_Y3_eigs) (ivEntHiQ so9_Y5_eigs))
    let sB := witnessEntQ 151 745 896 798745 1000 false
    let sAB := witnessEntQ 459 437 896 784309 1000 false
    Q.ltB (Q.sub (Q.sub (Q.add sX sY) sB) sAB) ⟨1386294, 1000000⟩ = true := by
  decide

private theorem so9_Y_disc_sq_ok :
    (0 ≤ so9_Y2_sqIV.lo ∧ 0 ≤ so9_Y2_sqIV.hi ∧ so9_Y2_sqIV.lo ^ 2 ≤ (so9_Y_disc_iv so9_c1IV so9_c2IV so9_c4IV).lo * ivScale ∧
      (so9_Y_disc_iv so9_c1IV so9_c2IV so9_c4IV).hi * ivScale ≤ so9_Y2_sqIV.hi ^ 2 ∧
      0 < so9_Y2_eigs.1.lo ∧ so9_Y2_eigs.1.hi ≤ ivScale ∧ 0 < so9_Y2_eigs.2.lo ∧ so9_Y2_eigs.2.hi ≤ ivScale) ∧
    (0 ≤ so9_Y3_sqIV.lo ∧ 0 ≤ so9_Y3_sqIV.hi ∧ so9_Y3_sqIV.lo ^ 2 ≤ (so9_Y_disc_iv so9_c2IV so9_c4IV so9_c1IV).lo * ivScale ∧
      (so9_Y_disc_iv so9_c2IV so9_c4IV so9_c1IV).hi * ivScale ≤ so9_Y3_sqIV.hi ^ 2 ∧
      0 < so9_Y3_eigs.1.lo ∧ so9_Y3_eigs.1.hi ≤ ivScale ∧ 0 < so9_Y3_eigs.2.lo ∧ so9_Y3_eigs.2.hi ≤ ivScale) ∧
    (0 ≤ so9_Y5_sqIV.lo ∧ 0 ≤ so9_Y5_sqIV.hi ∧ so9_Y5_sqIV.lo ^ 2 ≤ (so9_Y_disc_iv so9_c4IV so9_c1IV so9_c2IV).lo * ivScale ∧
      (so9_Y_disc_iv so9_c4IV so9_c1IV so9_c2IV).hi * ivScale ≤ so9_Y5_sqIV.hi ^ 2 ∧
      0 < so9_Y5_eigs.1.lo ∧ so9_Y5_eigs.1.hi ≤ ivScale ∧ 0 < so9_Y5_eigs.2.lo ∧ so9_Y5_eigs.2.hi ≤ ivScale) := by
  decide

/-- Helper: bridges an `IV`-bracketed `2 × 2` real block `((S ⊗ I) L)_y` to `ivEntHiQ`. -/
private theorem so9_Y_blk_ent_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef)
    {r0 r1 r2 : ℝ} {p0 p1 p2 sqIV : IV}
    (hr0 : p0.Mem r0) (hr1 : p1.Mem r1) (hr2 : p2.Mem r2)
    (hSL : ∀ b1 b2 : Fin 2,
      let sl : Fin 2 → Fin 2 → ℝ := fun b k =>
        let base : ℝ := if b = 0 ∧ k = 1 then 3 else if b = 1 ∧ k = 0 then -9 else 0
        let c2 : ℝ := match b.val, k.val with | 0, 0 => -12 | 0, 1 => -20 | 1, 0 => -26 | _, _ => -32
        let c3 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 6   | 1, 0 => 0   | _, _ => 4
        let c5 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 2   | 1, 0 => 30  | _, _ => 16
        (base + c2 * r0 + (c3 * r1 + c5 * r2)) / 3
      M b1 b2 = (((sl b1 0 * sl b2 0 + sl b1 1 * sl b2 1) / 896 : ℝ) : ℂ))
    (hsq_nn : 0 ≤ sqIV.lo) (hsq_hi_nn : 0 ≤ sqIV.hi)
    (hsq_lo : sqIV.lo ^ 2 ≤ (so9_Y_disc_iv p0 p1 p2).lo * ivScale)
    (hsq_hi : (so9_Y_disc_iv p0 p1 p2).hi * ivScale ≤ sqIV.hi ^ 2)
    (he1_lo : 0 < (so9_Y_eigs_iv p0 p1 p2 sqIV).1.lo)
    (he1_hi : (so9_Y_eigs_iv p0 p1 p2 sqIV).1.hi ≤ ivScale)
    (he2_lo : 0 < (so9_Y_eigs_iv p0 p1 p2 sqIV).2.lo)
    (he2_hi : (so9_Y_eigs_iv p0 p1 p2 sqIV).2.hi ≤ ivScale) :
    -(M * matLog M).trace.re ≤ (ivEntHiQ (so9_Y_eigs_iv p0 p1 p2 sqIV)).toReal := by
  let sl : Fin 2 → Fin 2 → ℝ := fun b k =>
    let base : ℝ := if b = 0 ∧ k = 1 then 3 else if b = 1 ∧ k = 0 then -9 else 0
    let c2 : ℝ := match b.val, k.val with | 0, 0 => -12 | 0, 1 => -20 | 1, 0 => -26 | _, _ => -32
    let c3 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 6   | 1, 0 => 0   | _, _ => 4
    let c5 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 2   | 1, 0 => 30  | _, _ => 16
    (base + c2 * r0 + (c3 * r1 + c5 * r2)) / 3
  have hsl_mem : ∀ b k : Fin 2, (so9_Y_sl_iv p0 p1 p2 b k).Mem (sl b k) := by
    intro b k
    fin_cases b <;> fin_cases k
    · change (ivDivNat (ivAdd (ivAdd ivZero (ivMul (ivConst (-12) 1) p0))
          (ivAdd (ivMul (ivConst 2 1) p1) (ivMul (ivConst 2 1) p2))) 3).Mem
          ((0 + (-12) * r0 + (2 * r1 + 2 * r2)) / 3)
      exact ivDivNat_mem (n := 3) (by norm_num)
        (ivAdd_mem (ivAdd_mem ivZero_mem (ivMul_mem (by simpa using ivConst_mem (num := -12) (den := 1) (by norm_num)) hr0))
          (ivAdd_mem (ivMul_mem (by simpa using ivConst_mem (num := 2) (den := 1) (by norm_num)) hr1)
            (ivMul_mem (by simpa using ivConst_mem (num := 2) (den := 1) (by norm_num)) hr2)))
    · change (ivDivNat (ivAdd (ivAdd (ivConst 3 1) (ivMul (ivConst (-20) 1) p0))
          (ivAdd (ivMul (ivConst 6 1) p1) (ivMul (ivConst 2 1) p2))) 3).Mem
          ((3 + (-20) * r0 + (6 * r1 + 2 * r2)) / 3)
      exact ivDivNat_mem (n := 3) (by norm_num)
        (ivAdd_mem (ivAdd_mem (by simpa using ivConst_mem (num := 3) (den := 1) (by norm_num))
            (ivMul_mem (by simpa using ivConst_mem (num := -20) (den := 1) (by norm_num)) hr0))
          (ivAdd_mem (ivMul_mem (by simpa using ivConst_mem (num := 6) (den := 1) (by norm_num)) hr1)
            (ivMul_mem (by simpa using ivConst_mem (num := 2) (den := 1) (by norm_num)) hr2)))
    · change (ivDivNat (ivAdd (ivAdd (ivConst (-9) 1) (ivMul (ivConst (-26) 1) p0))
          (ivAdd (ivMul (ivConst 0 1) p1) (ivMul (ivConst 30 1) p2))) 3).Mem
          ((-9 + (-26) * r0 + (0 * r1 + 30 * r2)) / 3)
      exact ivDivNat_mem (n := 3) (by norm_num)
        (ivAdd_mem (ivAdd_mem (by simpa using ivConst_mem (num := -9) (den := 1) (by norm_num))
            (ivMul_mem (by simpa using ivConst_mem (num := -26) (den := 1) (by norm_num)) hr0))
          (ivAdd_mem (ivMul_mem (by simpa using ivConst_mem (num := 0) (den := 1) (by norm_num)) hr1)
            (ivMul_mem (by simpa using ivConst_mem (num := 30) (den := 1) (by norm_num)) hr2)))
    · change (ivDivNat (ivAdd (ivAdd ivZero (ivMul (ivConst (-32) 1) p0))
          (ivAdd (ivMul (ivConst 4 1) p1) (ivMul (ivConst 16 1) p2))) 3).Mem
          ((0 + (-32) * r0 + (4 * r1 + 16 * r2)) / 3)
      exact ivDivNat_mem (n := 3) (by norm_num)
        (ivAdd_mem (ivAdd_mem ivZero_mem (ivMul_mem (by simpa using ivConst_mem (num := -32) (den := 1) (by norm_num)) hr0))
          (ivAdd_mem (ivMul_mem (by simpa using ivConst_mem (num := 4) (den := 1) (by norm_num)) hr1)
            (ivMul_mem (by simpa using ivConst_mem (num := 16) (den := 1) (by norm_num)) hr2)))
  set a : ℝ := (sl 0 0 * sl 0 0 + sl 0 1 * sl 0 1) / 896
  set b : ℝ := (sl 0 0 * sl 1 0 + sl 0 1 * sl 1 1) / 896
  set d : ℝ := (sl 1 0 * sl 1 0 + sl 1 1 * sl 1 1) / 896
  have ha_mem : (so9_Y_blk_iv p0 p1 p2).1.Mem a :=
    ivDivNat_mem (n := 896) (by norm_num)
      (ivAdd_mem (ivMul_mem (hsl_mem 0 0) (hsl_mem 0 0)) (ivMul_mem (hsl_mem 0 1) (hsl_mem 0 1)))
  have hb_mem : (so9_Y_blk_iv p0 p1 p2).2.1.Mem b :=
    ivDivNat_mem (n := 896) (by norm_num)
      (ivAdd_mem (ivMul_mem (hsl_mem 0 0) (hsl_mem 1 0)) (ivMul_mem (hsl_mem 0 1) (hsl_mem 1 1)))
  have hd_mem : (so9_Y_blk_iv p0 p1 p2).2.2.Mem d :=
    ivDivNat_mem (n := 896) (by norm_num)
      (ivAdd_mem (ivMul_mem (hsl_mem 1 0) (hsl_mem 1 0)) (ivMul_mem (hsl_mem 1 1) (hsl_mem 1 1)))
  have hD_mem : (so9_Y_disc_iv p0 p1 p2).Mem ((a - d) ^ 2 + 4 * b ^ 2) := by
    have hdiff := ivSub_mem ha_mem hd_mem
    have hsq1 : (ivMul (ivSub (so9_Y_blk_iv p0 p1 p2).1 (so9_Y_blk_iv p0 p1 p2).2.2)
        (ivSub (so9_Y_blk_iv p0 p1 p2).1 (so9_Y_blk_iv p0 p1 p2).2.2)).Mem ((a - d) ^ 2) := by
      rw [sq]; exact ivMul_mem hdiff hdiff
    have hsq2 : (ivMul (ivConst 4 1) (ivMul (so9_Y_blk_iv p0 p1 p2).2.1 (so9_Y_blk_iv p0 p1 p2).2.1)).Mem (4 * b ^ 2) := by
      rw [sq]; exact ivMul_mem (by simpa using ivConst_mem (num := 4) (den := 1) (by norm_num))
        (ivMul_mem hb_mem hb_mem)
    exact ivAdd_mem hsq1 hsq2
  have hsq_mem : sqIV.Mem (Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) := by
    have hS := ivScale_real_pos
    constructor
    · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hsq_nn) hS.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hlo_r : (sqIV.lo : ℝ) ^ 2 ≤ ((so9_Y_disc_iv p0 p1 p2).lo : ℝ) * (ivScale : ℝ) := by exact_mod_cast hsq_lo
      have hD_lo : ((so9_Y_disc_iv p0 p1 p2).lo : ℝ) ≤ ((a - d) ^ 2 + 4 * b ^ 2) * (ivScale : ℝ) :=
        (div_le_iff₀ hS).mp hD_mem.1
      nlinarith
    · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hsq_hi_nn) hS.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [show ((sqIV.hi : ℝ) / (ivScale : ℝ)) ^ 2 = (sqIV.hi : ℝ) ^ 2 / (ivScale : ℝ) ^ 2 from div_pow _ _ _,
        le_div_iff₀ (by positivity)]
      have hhi_r : ((so9_Y_disc_iv p0 p1 p2).hi : ℝ) * (ivScale : ℝ) ≤ (sqIV.hi : ℝ) ^ 2 := by exact_mod_cast hsq_hi
      have hD_hi : ((a - d) ^ 2 + 4 * b ^ 2) * (ivScale : ℝ) ≤ ((so9_Y_disc_iv p0 p1 p2).hi : ℝ) :=
        (le_div_iff₀ hS).mp hD_mem.2
      nlinarith
  set e := so9_Y_eigs_iv p0 p1 p2 sqIV
  have hl1_mem : e.1.Mem ((a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) :=
    ivDivNat_mem (n := 2) (by norm_num) (ivAdd_mem (ivAdd_mem ha_mem hd_mem) hsq_mem)
  have hl2_mem : e.2.Mem ((a + d - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) :=
    ivDivNat_mem (n := 2) (by norm_num) (ivSub_mem (ivAdd_mem ha_mem hd_mem) hsq_mem)
  have h10 : M 1 0 = (b : ℂ) := by
    have h := hSL 1 0
    change M 1 0 = (((sl 1 0 * sl 0 0 + sl 1 1 * sl 0 1) / 896 : ℝ) : ℂ) at h
    rw [h]; congr 1; simp only [b]; ring
  rw [neg_trace_matLog_fin2 hM (a := a) (b := b) (d := d) (hSL 0 0) (hSL 0 1) h10 (hSL 1 1)]
  have h1 := negMulLog_le_iv hl1_mem he1_lo he1_hi
  have h2 := negMulLog_le_iv hl2_mem he2_lo he2_hi
  have he1_le : e.1.lo ≤ e.1.hi := by
    have hS := ivScale_real_pos
    have : (e.1.lo : ℝ) ≤ (e.1.hi : ℝ) :=
      (div_le_div_iff_of_pos_right hS).mp (le_trans hl1_mem.1 hl1_mem.2)
    exact_mod_cast this
  have he2_le : e.2.lo ≤ e.2.hi := by
    have hS := ivScale_real_pos
    have : (e.2.lo : ℝ) ≤ (e.2.hi : ℝ) :=
      (div_le_div_iff_of_pos_right hS).mp (le_trans hl2_mem.1 hl2_mem.2)
    exact_mod_cast this
  have hd1 : (Q.mul ⟨e.1.hi, ivScale⟩ (Q.negLogHi ⟨e.1.lo, ivScale⟩)).posDen :=
    Q.posDen_mul ivScale_pos (Q.posDen_negLogHi he1_lo (le_trans he1_le he1_hi))
  have hd2 : (Q.mul ⟨e.2.hi, ivScale⟩ (Q.negLogHi ⟨e.2.lo, ivScale⟩)).posDen :=
    Q.posDen_mul ivScale_pos (Q.posDen_negLogHi he2_lo (le_trans he2_le he2_hi))
  unfold ivEntHiQ
  rw [Q.toReal_add hd1 hd2]
  linarith

private theorem so9_blk_psd (ρ : Density (Fin 8 × Fin 2)) (a : Fin 8) :
    (Matrix.of fun b₁ b₂ : Fin 2 => ρ.val (a, b₁) (a, b₂)).PosSemidef := by
  let E : Matrix (Fin 2) (Fin 8 × Fin 2) ℂ := Matrix.of fun b q => if q = (a, b) then 1 else 0
  have hEq : (Matrix.of fun b₁ b₂ : Fin 2 => ρ.val (a, b₁) (a, b₂)) = E * ρ.val * Eᴴ := by
    ext b₁ b₂
    simp only [E, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (a, b₂)]
    · rw [Finset.sum_eq_single (a, b₁)]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro y _ hy; simp [hy]
    · simp
  rw [hEq]; exact ρ.posSemidef.mul_mul_conjTranspose_same E

private theorem so9_zero_ent {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M = 0) :
    -(M * matLog M).trace.re = 0 := by
  rw [hM, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, neg_zero]

private def so9_eX0Q : Q :=
  Q.add (Q.mul ⟨1, 896⟩ (Q.negLogHi ⟨1, 896⟩)) (Q.mul ⟨9, 896⟩ (Q.negLogHi ⟨9, 896⟩))

private theorem so9_2_qubitWitness_S_AB_ge :
    (witnessEntQ 459 437 896 784309 1000 false).toReal ≤ vonNeumannEntropy so9_2_qubitWitness := by
  rw [vonNeumannEntropy_gram_general (0 : Fin 8) so9_2_qubitL (by norm_num : (0 : ℝ) < (896 : ℝ)⁻¹)
    so9_2_qubitWitness (by simp [so9_2_qubitWitness])]
  have hGpsd : ((((896 : ℝ)⁻¹ : ℝ) : ℂ) • (so9_2_qubitLᴴ * so9_2_qubitL)).PosSemidef := by
    have hsm : ((((896 : ℝ)⁻¹ : ℝ) : ℂ) • (so9_2_qubitLᴴ * so9_2_qubitL))
        = (896 : ℝ)⁻¹ • (so9_2_qubitLᴴ * (1 : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℂ) * (so9_2_qubitLᴴ)ᴴ) := by
      ext i j; simp [Complex.real_smul, Matrix.mul_one]
    rw [hsm]; exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same so9_2_qubitLᴴ).smul (by positivity)
  rw [neg_trace_matLog_fin2 hGpsd (a := 459 / 896) (b := 392 / 896) (d := 437 / 896)
    (by simp [so9_2_qubitL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [so9_2_qubitL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [so9_2_qubitL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [so9_2_qubitL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)]
  simpa using block_ent_ge' (a := 459) (b := 392) (d := 437) (scale := 896)
    (tn := 784309) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem so9_2_qubitWitness_S_B_ge :
    (witnessEntQ 151 745 896 798745 1000 false).toReal
      ≤ vonNeumannEntropy (traceLeftDensity so9_2_qubitWitness) := by
  rw [vonNeumannEntropy_eq_neg_trace]
  rw [neg_trace_matLog_fin2 (traceLeftDensity so9_2_qubitWitness).posSemidef
    (a := 151 / 896) (b := 267 / 896) (d := 745 / 896)
    (by simp [traceLeftDensity, traceLeft_apply, so9_2_qubitWitness, so9_2_qubitL,
          Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, so9_2_qubitWitness, so9_2_qubitL,
          Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, so9_2_qubitWitness, so9_2_qubitL,
          Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)
    (by simp [traceLeftDensity, traceLeft_apply, so9_2_qubitWitness, so9_2_qubitL,
          Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two, map_ofNat]; norm_num)]
  simpa using block_ent_ge' (a := 151) (b := 267) (d := 745) (scale := 896)
    (tn := 798745) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem so9_2_qubitL_star (p : Fin 8 × Fin 2) (k : Fin 2) :
    star (so9_2_qubitL p k) = so9_2_qubitL p k := by
  rcases p with ⟨x, b⟩
  fin_cases x <;> fin_cases b <;> fin_cases k <;> simp [so9_2_qubitL]

private theorem so9_2_qubitWitness_entry (x : Fin 8) (b₁ b₂ : Fin 2) :
    so9_2_qubitWitness.val (x, b₁) (x, b₂)
      = (896 : ℂ)⁻¹ * (so9_2_qubitL (x, b₁) 0 * so9_2_qubitL (x, b₂) 0
        + so9_2_qubitL (x, b₁) 1 * so9_2_qubitL (x, b₂) 1) := by
  simp [so9_2_qubitWitness, Matrix.mul_apply, Fin.sum_univ_two, so9_2_qubitL_star]

private theorem so9_2_qubitWitness_S_X_le :
    vonNeumannEntropy (measXDensity so9_2_qubitWitness)
      ≤ so9_eX0Q.toReal + (so9_eX0Q.toReal + so9_eX0Q.toReal)
        + (witnessEntQ 136 425 896 556863 1000 true).toReal
        + ((witnessEntQ 10 4 896 13416 1000 true).toReal
          + (witnessEntQ 2 289 896 290663 1000 true).toReal) := by
  have hXdiag_le : ∀ x : Fin 8,
      (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (x, b₁) (x, b₂)) 0 0 = ((1 / 896 : ℝ) : ℂ) →
      (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (x, b₁) (x, b₂)) 0 1 = ((0 : ℝ) : ℂ) →
      (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (x, b₁) (x, b₂)) 1 0 = ((0 : ℝ) : ℂ) →
      (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (x, b₁) (x, b₂)) 1 1 = ((9 / 896 : ℝ) : ℂ) →
      -((Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (x, b₁) (x, b₂))
        * matLog (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (x, b₁) (x, b₂))).trace.re
      ≤ so9_eX0Q.toReal := fun x h00 h01 h10 h11 => by
    rw [neg_trace_matLog_fin2 (so9_blk_psd so9_2_qubitWitness x) h00 h01 h10 h11]
    have hD : ((1 / 896 : ℝ) - 9 / 896) ^ 2 + 4 * (0 : ℝ) ^ 2 = (8 / 896 : ℝ) ^ 2 := by norm_num
    rw [hD, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 896)]
    have ha : ((1 / 896 : ℝ) + 9 / 896 + 8 / 896) / 2 = 9 / 896 := by norm_num
    have hb : ((1 / 896 : ℝ) + 9 / 896 - 8 / 896) / 2 = 1 / 896 := by norm_num
    rw [ha, hb, Real.negMulLog, Real.negMulLog]
    have hg1 := Q.negLogHi_ge (q := ⟨1, 896⟩) (by norm_num) (by norm_num)
    have hg9 := Q.negLogHi_ge (q := ⟨9, 896⟩) (by norm_num) (by norm_num)
    simp only [so9_eX0Q]
    rw [Q.toReal_add (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
        (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num))),
      Q.toReal_mul, Q.toReal_mul]
    simp only [Q.toReal] at hg1 hg9 ⊢
    nlinarith
  rw [measXDensity, vonNeumannEntropy_dephaseLeft_sum, Fin.sum_univ_eight]
  have hX0 := hXdiag_le 0
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
  have hX1 := hXdiag_le 1
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
  have hX4 := hXdiag_le 4
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL])
    (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
  have hX2 : -((Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (2, b₁) (2, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (2, b₁) (2, b₂))).trace.re
      ≤ (witnessEntQ 136 425 896 556863 1000 true).toReal := by
    rw [neg_trace_matLog_fin2 (so9_blk_psd so9_2_qubitWitness 2)
      (a := 136 / 896) (b := 238 / 896) (d := 425 / 896)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)]
    simpa using block_ent_le' (a := 136) (b := 238) (d := 425) (scale := 896)
      (tn := 556863) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hX3 : -((Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (3, b₁) (3, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (3, b₁) (3, b₂))).trace.re
      ≤ (witnessEntQ 10 4 896 13416 1000 true).toReal := by
    rw [neg_trace_matLog_fin2 (so9_blk_psd so9_2_qubitWitness 3)
      (a := 10 / 896) (b := 6 / 896) (d := 4 / 896)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)]
    simpa using block_ent_le' (a := 10) (b := 6) (d := 4) (scale := 896)
      (tn := 13416) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hX5 : -((Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (5, b₁) (5, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (5, b₁) (5, b₂))).trace.re
      ≤ (witnessEntQ 2 289 896 290663 1000 true).toReal := by
    rw [neg_trace_matLog_fin2 (so9_blk_psd so9_2_qubitWitness 5)
      (a := 2 / 896) (b := 23 / 896) (d := 289 / 896)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)
      (by simp [so9_2_qubitWitness_entry, so9_2_qubitL]; norm_num)]
    simpa using block_ent_le' (a := 2) (b := 23) (d := 289) (scale := 896)
      (tn := 290663) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hX6 : -((Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (6, b₁) (6, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (6, b₁) (6, b₂))).trace.re = 0 :=
    so9_zero_ent (by ext b1 b2; fin_cases b1 <;> fin_cases b2 <;>
      simp [so9_2_qubitWitness_entry, so9_2_qubitL])
  have hX7 : -((Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (7, b₁) (7, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 => so9_2_qubitWitness.val (7, b₁) (7, b₂))).trace.re = 0 :=
    so9_zero_ent (by ext b1 b2; fin_cases b1 <;> fin_cases b2 <;>
      simp [so9_2_qubitWitness_entry, so9_2_qubitL])
  linarith

private theorem so9_2_qubitWitness_Y_fac :
    (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val
      = (((896 : ℝ)⁻¹ : ℝ) : ℂ)
        • (((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL)
          * ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL)ᴴ) := by
  simp [conjLeftDensity, so9_2_qubitWitness, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem so9_2_qubitWitness_SL_entry (y : Fin 8) (b k : Fin 2) :
    ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL) (y, b) k
      = ∑ x : Fin 8, so9_2_S y x * so9_2_qubitL (x, b) k := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · simp

private theorem so9_2_qubitWitness_Y2_le :
    -((Matrix.of fun b₁ b₂ : Fin 2 =>
        (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val (2, b₁) (2, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 =>
        (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val (2, b₁) (2, b₂))).trace.re
    ≤ (ivEntHiQ so9_Y2_eigs).toReal := by
  set ρY := conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness
  obtain ⟨hc1_mem, hc2_mem, hc4_mem⟩ := so9_2_cos_iv
  obtain ⟨⟨h2_nn, h2_hnn, h2_lo, h2_hi, h2_e1l, h2_e1h, h2_e2l, h2_e2h⟩, _, _⟩ := so9_Y_disc_sq_ok
  refine so9_Y_blk_ent_le (so9_blk_psd ρY 2) hc1_mem hc2_mem hc4_mem ?_
    h2_nn h2_hnn h2_lo h2_hi h2_e1l h2_e1h h2_e2l h2_e2h
  intro b1 b2
  have hSL2 : ∀ b k : Fin 2,
      ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL) (2, b) k
        = (((let base : ℝ := if b = 0 ∧ k = 1 then 3 else if b = 1 ∧ k = 0 then -9 else 0
             let c2 : ℝ := match b.val, k.val with | 0, 0 => -12 | 0, 1 => -20 | 1, 0 => -26 | _, _ => -32
             let c3 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 6   | 1, 0 => 0   | _, _ => 4
             let c5 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 2   | 1, 0 => 30  | _, _ => 16
             (base + c2 * Real.cos (2 * Real.pi / 9)
               + (c3 * Real.cos (4 * Real.pi / 9) + c5 * Real.cos (8 * Real.pi / 9))) / 3 : ℝ) : ℂ)) := by
    intro b k
    rw [so9_2_qubitWitness_SL_entry, Fin.sum_univ_eight]
    fin_cases b <;> fin_cases k <;> simp [so9_2_S, so9_2_mat, so9_2_qubitL] <;> ring
  simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSL2, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

private theorem so9_2_qubitWitness_Y3_le :
    -((Matrix.of fun b₁ b₂ : Fin 2 =>
        (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val (3, b₁) (3, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 =>
        (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val (3, b₁) (3, b₂))).trace.re
    ≤ (ivEntHiQ so9_Y3_eigs).toReal := by
  set ρY := conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness
  obtain ⟨hc1_mem, hc2_mem, hc4_mem⟩ := so9_2_cos_iv
  obtain ⟨_, ⟨h3_nn, h3_hnn, h3_lo, h3_hi, h3_e1l, h3_e1h, h3_e2l, h3_e2h⟩, _⟩ := so9_Y_disc_sq_ok
  refine so9_Y_blk_ent_le (so9_blk_psd ρY 3) hc2_mem hc4_mem hc1_mem ?_
    h3_nn h3_hnn h3_lo h3_hi h3_e1l h3_e1h h3_e2l h3_e2h
  intro b1 b2
  have hSL3 : ∀ b k : Fin 2,
      ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL) (3, b) k
        = (((let base : ℝ := if b = 0 ∧ k = 1 then 3 else if b = 1 ∧ k = 0 then -9 else 0
             let c2 : ℝ := match b.val, k.val with | 0, 0 => -12 | 0, 1 => -20 | 1, 0 => -26 | _, _ => -32
             let c3 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 6   | 1, 0 => 0   | _, _ => 4
             let c5 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 2   | 1, 0 => 30  | _, _ => 16
             (base + c2 * Real.cos (4 * Real.pi / 9)
               + (c3 * Real.cos (8 * Real.pi / 9) + c5 * Real.cos (2 * Real.pi / 9))) / 3 : ℝ) : ℂ)) := by
    intro b k
    rw [so9_2_qubitWitness_SL_entry, Fin.sum_univ_eight]
    fin_cases b <;> fin_cases k <;> simp [so9_2_S, so9_2_mat, so9_2_qubitL] <;> ring
  simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSL3, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

private theorem so9_2_qubitWitness_Y5_le :
    -((Matrix.of fun b₁ b₂ : Fin 2 =>
        (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val (5, b₁) (5, b₂))
      * matLog (Matrix.of fun b₁ b₂ : Fin 2 =>
        (conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness).val (5, b₁) (5, b₂))).trace.re
    ≤ (ivEntHiQ so9_Y5_eigs).toReal := by
  set ρY := conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness
  obtain ⟨hc1_mem, hc2_mem, hc4_mem⟩ := so9_2_cos_iv
  obtain ⟨_, _, ⟨h5_nn, h5_hnn, h5_lo, h5_hi, h5_e1l, h5_e1h, h5_e2l, h5_e2h⟩⟩ := so9_Y_disc_sq_ok
  refine so9_Y_blk_ent_le (so9_blk_psd ρY 5) hc4_mem hc1_mem hc2_mem ?_
    h5_nn h5_hnn h5_lo h5_hi h5_e1l h5_e1h h5_e2l h5_e2h
  intro b1 b2
  have hSL5 : ∀ b k : Fin 2,
      ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL) (5, b) k
        = (((let base : ℝ := if b = 0 ∧ k = 1 then 3 else if b = 1 ∧ k = 0 then -9 else 0
             let c2 : ℝ := match b.val, k.val with | 0, 0 => -12 | 0, 1 => -20 | 1, 0 => -26 | _, _ => -32
             let c3 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 6   | 1, 0 => 0   | _, _ => 4
             let c5 : ℝ := match b.val, k.val with | 0, 0 => 2   | 0, 1 => 2   | 1, 0 => 30  | _, _ => 16
             (base + c2 * Real.cos (8 * Real.pi / 9)
               + (c3 * Real.cos (2 * Real.pi / 9) + c5 * Real.cos (4 * Real.pi / 9))) / 3 : ℝ) : ℂ)) := by
    intro b k
    rw [so9_2_qubitWitness_SL_entry, Fin.sum_univ_eight]
    fin_cases b <;> fin_cases k <;> simp [so9_2_S, so9_2_mat, so9_2_qubitL] <;> ring
  simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSL5, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

private theorem so9_2_qubitWitness_S_Y_le :
    vonNeumannEntropy (measYDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness)
      ≤ (witnessEntQ 52 40 8064 57271 1000 true).toReal
        + ((witnessEntQ 52 40 8064 57271 1000 true).toReal
          + (witnessEntQ 52 40 8064 57271 1000 true).toReal)
        + (ivEntHiQ so9_Y2_eigs).toReal
        + ((ivEntHiQ so9_Y3_eigs).toReal + (ivEntHiQ so9_Y5_eigs).toReal) := by
  set ρY := conjLeftDensity so9_2_S so9_2_isUnitary so9_2_qubitWitness
  have hY014 : ∀ y ∈ ({0, 1, 4} : Finset (Fin 8)),
      -((Matrix.of fun b₁ b₂ : Fin 2 => ρY.val (y, b₁) (y, b₂))
        * matLog (Matrix.of fun b₁ b₂ : Fin 2 => ρY.val (y, b₁) (y, b₂))).trace.re
      ≤ (witnessEntQ 52 40 8064 57271 1000 true).toReal := by
    intro y hy
    have hSLy : ∀ b k : Fin 2,
        ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL) (y, b) k
          = (if y = 4 then (-1 : ℂ) else 1)
            * (if b = 0 ∧ k = 0 then -4 / 3
               else if b = 0 ∧ k = 1 then -2
               else if b = 1 ∧ k = 0 then 2 / 3
               else -2) := by
      intro b k
      rw [so9_2_qubitWitness_SL_entry, Fin.sum_univ_eight]
      fin_cases y <;> simp at hy <;> fin_cases b <;> fin_cases k <;>
        simp [so9_2_S, so9_2_mat, so9_2_qubitL] <;> norm_num
    rw [neg_trace_matLog_fin2 (so9_blk_psd ρY y) (a := 52 / 8064) (b := 28 / 8064) (d := 40 / 8064)
      (by
        simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSLy]
        by_cases hy4 : y = 4 <;> simp [hy4] <;> norm_num)
      (by
        simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSLy]
        by_cases hy4 : y = 4 <;> simp [hy4] <;> norm_num)
      (by
        simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSLy]
        by_cases hy4 : y = 4 <;> simp [hy4] <;> norm_num)
      (by
        simp only [Matrix.of_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSLy]
        by_cases hy4 : y = 4 <;> simp [hy4] <;> norm_num)]
    simpa using block_ent_le' (a := 52) (b := 28) (d := 40) (scale := 8064)
      (tn := 57271) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY67 : ∀ y ∈ ({6, 7} : Finset (Fin 8)),
      -((Matrix.of fun b₁ b₂ : Fin 2 => ρY.val (y, b₁) (y, b₂))
        * matLog (Matrix.of fun b₁ b₂ : Fin 2 => ρY.val (y, b₁) (y, b₂))).trace.re = 0 := by
    intro y hy
    refine so9_zero_ent ?_
    have hSLy : ∀ b k : Fin 2,
        ((so9_2_S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * so9_2_qubitL) (y, b) k = 0 := by
      intro b k
      rw [so9_2_qubitWitness_SL_entry, Fin.sum_univ_eight]
      fin_cases y <;> simp at hy <;> fin_cases b <;> fin_cases k <;>
        simp [so9_2_S, so9_2_mat, so9_2_qubitL] <;> norm_num
    ext b1 b2
    simp only [Matrix.of_apply, Matrix.zero_apply, ρY, so9_2_qubitWitness_Y_fac, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hSLy]
    norm_num
  rw [measYDensity, vonNeumannEntropy_dephaseLeft_sum, Fin.sum_univ_eight]
  have h0 := hY014 0 (by simp)
  have h1 := hY014 1 (by simp)
  have h2 := so9_2_qubitWitness_Y2_le
  have h3 := so9_2_qubitWitness_Y3_le
  have h4 := hY014 4 (by simp)
  have h5 := so9_2_qubitWitness_Y5_le
  have h6 := hY67 6 (by simp)
  have h7 := hY67 7 (by simp)
  linarith

/-- **`SO(9)₂` qubit witness beats the flat KD-independent spinor state:**
`refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness < 2 * Real.log 2 = noRefBudget so9_2_S so9_2_spinorState`. -/
theorem so9_2_qubitWitness_beats_spinor :
    refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness
      < noRefBudget so9_2_S so9_2_isUnitary so9_2_spinorState := by
  rw [so9_2_spinorState_noRefBudget]
  have hSAB := so9_2_qubitWitness_S_AB_ge
  have hSB := so9_2_qubitWitness_S_B_ge
  have hSX := so9_2_qubitWitness_S_X_le
  have hSY := so9_2_qubitWitness_S_Y_le
  obtain ⟨⟨_, _, _, _, h2_e1l, _, h2_e2l, _⟩,
    ⟨_, _, _, _, h3_e1l, _, h3_e2l, _⟩,
    ⟨_, _, _, _, h5_e1l, _, h5_e2l, _⟩⟩ := so9_Y_disc_sq_ok
  have hdX0 : so9_eX0Q.posDen := Q.posDen_add
    (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
    (Q.posDen_mul (by norm_num [Q.posDen]) (Q.posDen_negLogHi (by norm_num) (by norm_num)))
  have hdX2 := witnessEntQ_posDen' (a := 136) (d := 425) (scale := 896) (tn := 556863) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX3 := witnessEntQ_posDen' (a := 10) (d := 4) (scale := 896) (tn := 13416) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX5 := witnessEntQ_posDen' (a := 2) (d := 289) (scale := 896) (tn := 290663) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdY0 := witnessEntQ_posDen' (a := 52) (d := 40) (scale := 8064) (tn := 57271) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdY2 : (ivEntHiQ so9_Y2_eigs).posDen := by
    refine Q.posDen_add (Q.posDen_mul ivScale_pos (Q.posDen_negLogHi h2_e1l (by decide)))
      (Q.posDen_mul ivScale_pos (Q.posDen_negLogHi h2_e2l (by decide)))
  have hdY3 : (ivEntHiQ so9_Y3_eigs).posDen := by
    refine Q.posDen_add (Q.posDen_mul ivScale_pos (Q.posDen_negLogHi h3_e1l (by decide)))
      (Q.posDen_mul ivScale_pos (Q.posDen_negLogHi h3_e2l (by decide)))
  have hdY5 : (ivEntHiQ so9_Y5_eigs).posDen := by
    refine Q.posDen_add (Q.posDen_mul ivScale_pos (Q.posDen_negLogHi h5_e1l (by decide)))
      (Q.posDen_mul ivScale_pos (Q.posDen_negLogHi h5_e2l (by decide)))
  have hdB := witnessEntQ_posDen' (a := 151) (d := 745) (scale := 896) (tn := 798745) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdAB := witnessEntQ_posDen' (a := 459) (d := 437) (scale := 896) (tn := 784309) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdSX := Q.posDen_add (Q.posDen_add (Q.posDen_add hdX0 (Q.posDen_add hdX0 hdX0)) hdX2) (Q.posDen_add hdX3 hdX5)
  have hdSY := Q.posDen_add (Q.posDen_add (Q.posDen_add hdY0 (Q.posDen_add hdY0 hdY0)) hdY2) (Q.posDen_add hdY3 hdY5)
  have hrat := Q.ltB_sound (Q.posDen_sub (Q.posDen_sub (Q.posDen_add hdSX hdSY) hdB) hdAB)
    (by norm_num [Q.posDen]) so9_qubitWitness_rat_lt
  rw [Q.toReal_sub (Q.posDen_sub (Q.posDen_add hdSX hdSY) hdB) hdAB,
    Q.toReal_sub (Q.posDen_add hdSX hdSY) hdB,
    Q.toReal_add hdSX hdSY,
    Q.toReal_add (Q.posDen_add (Q.posDen_add hdX0 (Q.posDen_add hdX0 hdX0)) hdX2) (Q.posDen_add hdX3 hdX5),
    Q.toReal_add (Q.posDen_add hdX0 (Q.posDen_add hdX0 hdX0)) hdX2,
    Q.toReal_add hdX0 (Q.posDen_add hdX0 hdX0), Q.toReal_add hdX0 hdX0, Q.toReal_add hdX3 hdX5,
    Q.toReal_add (Q.posDen_add (Q.posDen_add hdY0 (Q.posDen_add hdY0 hdY0)) hdY2) (Q.posDen_add hdY3 hdY5),
    Q.toReal_add (Q.posDen_add hdY0 (Q.posDen_add hdY0 hdY0)) hdY2,
    Q.toReal_add hdY0 (Q.posDen_add hdY0 hdY0), Q.toReal_add hdY0 hdY0, Q.toReal_add hdY3 hdY5] at hrat
  have htarget : (⟨1386294, 1000000⟩ : Q).toReal = 1386294 / 1000000 := by simp [Q.toReal]
  rw [htarget] at hrat
  have h2log2 : (1386294 / 1000000 : ℝ) ≤ 2 * Real.log 2 := by linarith [log_two_bounds.1]
  rw [refBudget]
  linarith

end SO9Refutation

end Synora
