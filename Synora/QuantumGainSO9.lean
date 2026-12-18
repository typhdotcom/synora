module

public import Synora.QuantumGainSO9Data
public import Synora.QuantumGainWitnesses
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global `SO(9)₂` Unassisted Price, Strict Qubit Catalysis, and Minimizer Classification (D18)

Establishes the global optimization and quantifier-resolution results on the rank-8 modular
`S`-matrix `so9_2_S` of metaplectic `SO(9)₂`:

1. **`V₅ ⊕ V₃` block reduction (`so9_2_ladderVal_le_V5_V3`):**
   Pinching both distributions by the `ℤ₂` symmetry swapping `(0 ↔ 1, 6 ↔ 7)` (via
   `carlen_lieb_unitary_pinch_le`) splits `so9_2_S` orthogonally into a 5-dimensional
   reduced block `s5Mat` and a 3-dimensional block whose exact trace contribution is
   bounded by `(1 - λ_p λ_q) / 4`, where `λ_p = 1 - (p₆ + p₇)`.
2. **Certified level-32 (`k = 16`) `V₅` bound (`so9_2_ladder5_16_le`):**
   Connects the kernel-verified pure-`Nat` BSP certificate `SO9Cert.fullTree_ok` to prove
   `∀ u v ∈ Δ₅, ladder5 u v 16 ≤ 24998 / 100000 < 1 / 4`.
3. **Global price equality and separations:**
   - `so9_2_unassistedPrice_eq`: `unassistedPrice so9_2_S so9_2_isUnitary = 2 * Real.log 2`,
   - `so9_2_level6_lt_unassistedPrice`: `ladderLevel so9_2_S 3 < unassistedPrice so9_2_S so9_2_isUnitary`,
   - `so9_2_assistedPrice_lt_unassistedPrice`:
     `assistedPrice so9_2_S so9_2_isUnitary (Fin 2) ≤ refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness`
     and `refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness < unassistedPrice so9_2_S so9_2_isUnitary`.
4. **Global minimizer classification (`so9_2_minimizer_isKDIndependent`):**
   Every complex mixed state `ρ : Density (Fin 8)` achieving `noRefBudget so9_2_S ρ = 2 * Real.log 2`
   satisfies `λ_p(ρ) * λ_q(ρ) = 0`, reducing by `S`-symmetry to a qubit supported on `{6, 7}`;
   strict concavity of `gEnt(u) = phi(√u)` forces every such minimizer to be Kirkwood–Dirac
   independent (`IsKDIndependent so9_2_S so9_2_isUnitary ρ`).
-/

@[expose] public section

open Matrix Anamnesis Pege Filter Topology
open scoped ComplexOrder MatrixOrder

namespace Synora

/-! ### Section 1: `S₅` Matrix, `10⁻¹²` Rational Brackets, and `V₅ ⊕ V₃` Reduction -/

section S5Reduction

/-- Exact rational `10⁻¹³` bracket on `t₁ = 2 cos(2π/9)` from the cubic `t³ - 3 t + 1 = 0`. -/
private theorem so9_t1_bounds_13 :
    (15320888862379 : ℝ) / (10000000000000 : ℝ) ≤ 2 * Real.cos (2 * Real.pi / 9) ∧
    2 * Real.cos (2 * Real.pi / 9) ≤ (15320888862380 : ℝ) / (10000000000000 : ℝ) := by
  set t1 : ℝ := 2 * Real.cos (2 * Real.pi / 9)
  have hcubic : t1 ^ 3 - 3 * t1 + 1 = 0 := by
    have h3 : Real.cos (3 * (2 * Real.pi / 9)) = -(1 / 2) := by
      rw [show 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 by ring,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have htri := Real.cos_three_mul (2 * Real.pi / 9)
    have hEq : 4 * (Real.cos (2 * Real.pi / 9)) ^ 3 - 3 * Real.cos (2 * Real.pi / 9) = -(1 / 2) := by
      linarith
    have : t1 ^ 3 - 3 * t1 + 1
        = 2 * (4 * (Real.cos (2 * Real.pi / 9)) ^ 3 - 3 * Real.cos (2 * Real.pi / 9) + 1 / 2) := by
      simp only [t1]; ring
    linarith
  have ht1_gt1 : 1 < t1 := by
    have hcos : 1 / 2 < Real.cos (2 * Real.pi / 9) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    simp only [t1]; linarith
  have ht1_lt2 : t1 < 2 := by
    have hcos : Real.cos (2 * Real.pi / 9) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    simp only [t1]; linarith
  constructor
  · by_contra hlt; push Not at hlt
    set a : ℝ := (15320888862379 : ℝ) / (10000000000000 : ℝ)
    have hfac : (a ^ 3 - 3 * a + 1) - (t1 ^ 3 - 3 * t1 + 1)
        = (a - t1) * (a ^ 2 + a * t1 + t1 ^ 2 - 3) := by ring
    have hpos : 0 < a ^ 2 + a * t1 + t1 ^ 2 - 3 := by
      have ha1 : (3 / 2 : ℝ) < a := by norm_num [a]
      nlinarith
    have hneg : a ^ 3 - 3 * a + 1 < 0 := by norm_num [a]
    nlinarith [hfac, hpos, hneg, hcubic]
  · by_contra hlt; push Not at hlt
    generalize hb_eq : (15320888862380 : ℝ) / (10000000000000 : ℝ) = b
    rw [hb_eq] at hlt
    have hfac : (t1 ^ 3 - 3 * t1 + 1) - (b ^ 3 - 3 * b + 1)
        = (t1 - b) * (t1 ^ 2 + t1 * b + b ^ 2 - 3) := by ring
    have hb1 : (3 / 2 : ℝ) < b := by rw [← hb_eq]; norm_num
    have hpos : 0 < t1 ^ 2 + t1 * b + b ^ 2 - 3 := by nlinarith
    have hpos2 : 0 < b ^ 3 - 3 * b + 1 := by rw [← hb_eq]; norm_num
    have hprod : 0 < (t1 - b) * (t1 ^ 2 + t1 * b + b ^ 2 - 3) := mul_pos (sub_pos.mpr hlt) hpos
    linarith

/-- Exact `10⁻¹²` rational brackets on `(2/3) c₁`, `(2/3) c₂`, `(2/3) c₄`, and `√2 / 3`. -/
private theorem so9_s5_entries_approx :
    |2 / 3 * Real.cos (2 * Real.pi / 9) - (510696295413 : ℝ) / (SO9Cert.SC : ℝ)|
      ≤ 1 / (SO9Cert.SC : ℝ) ∧
    |2 / 3 * Real.cos (4 * Real.pi / 9) - (115765451778 : ℝ) / (SO9Cert.SC : ℝ)|
      ≤ 1 / (SO9Cert.SC : ℝ) ∧
    |2 / 3 * Real.cos (8 * Real.pi / 9) - (-(626461747191 : ℝ)) / (SO9Cert.SC : ℝ)|
      ≤ 1 / (SO9Cert.SC : ℝ) ∧
    |Real.sqrt 2 / 3 - (471404520791 : ℝ) / (SO9Cert.SC : ℝ)|
      ≤ 1 / (SO9Cert.SC : ℝ) := by
  obtain ⟨hlo, hhi⟩ := so9_t1_bounds_13
  set t1 : ℝ := 2 * Real.cos (2 * Real.pi / 9)
  have ht2 : 2 * Real.cos (4 * Real.pi / 9) = t1 ^ 2 - 2 := by
    have h := Real.cos_two_mul (2 * Real.pi / 9)
    rw [show 2 * (2 * Real.pi / 9) = 4 * Real.pi / 9 by ring] at h
    simp only [t1]; linarith
  have ht4 : 2 * Real.cos (8 * Real.pi / 9) = -(t1 + (t1 ^ 2 - 2)) := by
    have hsum : Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9)
        + Real.cos (8 * Real.pi / 9) = 0 := by
      have h1 : 4 * Real.pi / 9 = -(2 * Real.pi / 9 + 4 * Real.pi / 3) + 2 * Real.pi := by ring
      have h2 : 8 * Real.pi / 9 = 2 * Real.pi / 9 + 2 * Real.pi / 3 := by ring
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
    simp only [t1] at ht2 ⊢; linarith
  have hc1_eq : 2 / 3 * Real.cos (2 * Real.pi / 9) = t1 / 3 := by simp only [t1]; ring
  have hc2_eq : 2 / 3 * Real.cos (4 * Real.pi / 9) = (t1 ^ 2 - 2) / 3 := by linarith
  have hc4_eq : 2 / 3 * Real.cos (8 * Real.pi / 9) = -(t1 + (t1 ^ 2 - 2)) / 3 := by linarith
  have hs2_bounds : (471404520790 : ℝ) / (SO9Cert.SC : ℝ) ≤ Real.sqrt 2 / 3 ∧
      Real.sqrt 2 / 3 ≤ (471404520792 : ℝ) / (SO9Cert.SC : ℝ) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hlo2 : ((471404520790 : ℝ) / (SO9Cert.SC : ℝ) * 3) ^ 2 ≤ 2 := by norm_num [SO9Cert.SC]
    have hhi2 : 2 ≤ ((471404520792 : ℝ) / (SO9Cert.SC : ℝ) * 3) ^ 2 := by norm_num [SO9Cert.SC]
    have h1 : (471404520790 : ℝ) / (SO9Cert.SC : ℝ) * 3 ≤ Real.sqrt 2 := by
      have hpos : 0 ≤ (471404520790 : ℝ) / (SO9Cert.SC : ℝ) * 3 := by norm_num [SO9Cert.SC]
      nlinarith
    have h2 : Real.sqrt 2 ≤ (471404520792 : ℝ) / (SO9Cert.SC : ℝ) * 3 := by
      have hpos : 0 ≤ (471404520792 : ℝ) / (SO9Cert.SC : ℝ) * 3 := by norm_num [SO9Cert.SC]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have ht1_sq_lo : ((15320888862379 : ℝ) / (10000000000000 : ℝ)) ^ 2 ≤ t1 ^ 2 := by
    nlinarith
  have ht1_sq_hi : t1 ^ 2 ≤ ((15320888862380 : ℝ) / (10000000000000 : ℝ)) ^ 2 := by
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc1_eq, abs_le]; norm_num [SO9Cert.SC] at hlo hhi ⊢; constructor <;> linarith
  · rw [hc2_eq, abs_le]; norm_num [SO9Cert.SC] at ht1_sq_lo ht1_sq_hi ⊢; constructor <;> linarith
  · rw [hc4_eq, abs_le]; norm_num [SO9Cert.SC] at hlo hhi ht1_sq_lo ht1_sq_hi ⊢; constructor <;> linarith
  · rw [abs_le]; norm_num [SO9Cert.SC] at hs2_bounds ⊢; constructor <;> linarith

/-- Parametrized `5 × 5` real matrix for the `V₅` block of `SO(9)₂`. -/
noncomputable def s5RealParam (c1 c2 c4 s2 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / 3
    | 0, _ => s2 / 3
    | _, 0 => s2 / 3
    | 1, 1 => 2 / 3 * c1 | 1, 2 => 2 / 3 * c2 | 1, 3 => -1 / 3 | 1, 4 => 2 / 3 * c4
    | 2, 1 => 2 / 3 * c2 | 2, 2 => 2 / 3 * c4 | 2, 3 => -1 / 3 | 2, 4 => 2 / 3 * c1
    | 3, 1 => -1 / 3     | 3, 2 => -1 / 3     | 3, 3 => 2 / 3  | 3, 4 => -1 / 3
    | 4, 1 => 2 / 3 * c4 | 4, 2 => 2 / 3 * c1 | 4, 3 => -1 / 3 | 4, 4 => 2 / 3 * c2
    | _, _ => 0

/-- Reduced real symmetric orthogonal `5 × 5` block `S₅` of `SO(9)₂` on `V₅`. -/
noncomputable def s5Real : Matrix (Fin 5) (Fin 5) ℝ :=
  s5RealParam (Real.cos (2 * Real.pi / 9)) (Real.cos (4 * Real.pi / 9))
    (Real.cos (8 * Real.pi / 9)) (Real.sqrt 2)

/-- Complex lift of `s5Real`. -/
noncomputable def s5Mat : Matrix (Fin 5) (Fin 5) ℂ :=
  s5Real.map ((↑) : ℝ → ℂ)

/-- Real multiplicity weights `w₅ = (2, 1, 1, 1, 1)` on `Fin 5` (`u_i = w₅ i * a_i^k`). -/
def w5 (i : Fin 5) : ℝ :=
  (SO9Cert.wOf i.val : ℝ)

private theorem w5_pos (i : Fin 5) : 0 < w5 i := by
  fin_cases i <;> norm_num [w5, SO9Cert.wOf]

/-- Extract entry `(i, j)` of a symmetric `SO9Cert.Sym5` table. -/
def sym5Get (M : SO9Cert.Sym5) (i j : Fin 5) : Nat :=
  match i.val, j.val with
  | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02 | 0, 3 => M.m03 | 0, 4 => M.m04
  | 1, 0 => M.m01 | 1, 1 => M.m11 | 1, 2 => M.m12 | 1, 3 => M.m13 | 1, 4 => M.m14
  | 2, 0 => M.m02 | 2, 1 => M.m12 | 2, 2 => M.m22 | 2, 3 => M.m23 | 2, 4 => M.m24
  | 3, 0 => M.m03 | 3, 1 => M.m13 | 3, 2 => M.m23 | 3, 3 => M.m33 | 3, 4 => M.m34
  | 4, 0 => M.m04 | 4, 1 => M.m14 | 4, 2 => M.m24 | 4, 3 => M.m34 | 4, 4 => M.m44
  | _, _ => 0

private theorem s5Shifted_approx (i j : Fin 5) :
    |(((sym5Get SO9Cert.s5Shifted i j : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)) - s5Real i j|
      ≤ 1 / (SO9Cert.SC : ℝ) := by
  obtain ⟨h1, h2, h4, hs2⟩ := so9_s5_entries_approx
  rw [abs_sub_comm]
  fin_cases i <;> fin_cases j <;>
    (simp only [sym5Get, SO9Cert.s5Shifted, s5Real, s5RealParam, Matrix.of_apply];
     dsimp;
     first
     | (norm_num [SO9Cert.SC]; done)
     | (have := h1; norm_num [SO9Cert.SC] at this ⊢; exact this)
     | (have := h2; norm_num [SO9Cert.SC] at this ⊢; exact this)
     | (have := h4; norm_num [SO9Cert.SC] at this ⊢; exact this)
     | (have := hs2; norm_num [SO9Cert.SC] at this ⊢; exact this))

private theorem m1Hi_sound (i j : Fin 5) :
    (s5Real i j) ^ 2 / (w5 i * w5 j) ≤ (SO9Cert.m1Hi i.val j.val : ℝ) / (SO9Cert.SC : ℝ) := by
  obtain ⟨h1, h2, h4, _⟩ := so9_s5_entries_approx
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h4' := abs_le.mp h4
  have h1sq : (2 / 3 * Real.cos (2 * Real.pi / 9)) ^ 2 ≤ ((510696295414 : ℝ) / (SO9Cert.SC : ℝ)) ^ 2 := by
    have : |2 / 3 * Real.cos (2 * Real.pi / 9)| ≤ (510696295414 : ℝ) / (SO9Cert.SC : ℝ) := by
      rw [abs_le]; norm_num [SO9Cert.SC] at h1' ⊢; constructor <;> linarith
    nlinarith [sq_abs (2 / 3 * Real.cos (2 * Real.pi / 9)), abs_nonneg (2 / 3 * Real.cos (2 * Real.pi / 9))]
  have h2sq : (2 / 3 * Real.cos (4 * Real.pi / 9)) ^ 2 ≤ ((115765451779 : ℝ) / (SO9Cert.SC : ℝ)) ^ 2 := by
    have : |2 / 3 * Real.cos (4 * Real.pi / 9)| ≤ (115765451779 : ℝ) / (SO9Cert.SC : ℝ) := by
      rw [abs_le]; norm_num [SO9Cert.SC] at h2' ⊢; constructor <;> linarith
    nlinarith [sq_abs (2 / 3 * Real.cos (4 * Real.pi / 9)), abs_nonneg (2 / 3 * Real.cos (4 * Real.pi / 9))]
  have h4sq : (2 / 3 * Real.cos (8 * Real.pi / 9)) ^ 2 ≤ ((626461747192 : ℝ) / (SO9Cert.SC : ℝ)) ^ 2 := by
    have : |2 / 3 * Real.cos (8 * Real.pi / 9)| ≤ (626461747192 : ℝ) / (SO9Cert.SC : ℝ) := by
      rw [abs_le]; norm_num [SO9Cert.SC] at h4' ⊢; constructor <;> linarith
    nlinarith [sq_abs (2 / 3 * Real.cos (8 * Real.pi / 9)), abs_nonneg (2 / 3 * Real.cos (8 * Real.pi / 9))]
  have hsq2_div : (Real.sqrt 2 / 3) ^ 2 = 2 / 9 := by
    rw [div_pow, hsq2]; norm_num
  fin_cases i <;> fin_cases j <;>
    (simp only [s5Real, s5RealParam, Matrix.of_apply, w5, SO9Cert.wOf, SO9Cert.m1Hi];
     dsimp;
     first
     | (norm_num [SO9Cert.SC]; done)
     | (rw [hsq2_div]; norm_num [SO9Cert.SC])
     | (norm_num [SO9Cert.SC] at h1sq ⊢; linarith)
     | (norm_num [SO9Cert.SC] at h2sq ⊢; linarith)
     | (norm_num [SO9Cert.SC] at h4sq ⊢; linarith))

private theorem s5Real_symm : s5Realᵀ = s5Real := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Reduced `V₅` ALT functional `Tr((D_a S₅ D_b S₅)^k)` as a function of root vector `a : Fin 5 → ℝ`
and simplex vector `v : Fin 5 → ℝ` (`b_j = (v_j / w₅ j)^{1/k}`). -/
noncomputable def ladder5A (a v : Fin 5 → ℝ) (k : ℕ) : ℝ :=
  let Da : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal a
  let Db : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.diagonal fun j => (v j / w5 j) ^ ((1 : ℝ) / (k : ℝ))
  ((Da * s5Real * Db * s5Real) ^ k).trace

/-- Reduced `V₅` ALT functional `ladder5 u v k` for `u, v : Fin 5 → ℝ` (`a_i = (u_i / w₅ i)^{1/k}`). -/
noncomputable def ladder5 (u v : Fin 5 → ℝ) (k : ℕ) : ℝ :=
  ladder5A (fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) v k

private theorem s5RealParam_mul_self {c1 c2 c4 s2 : ℝ}
    (h0 : c1 + c2 + c4 = 0) (h2 : c1 ^ 2 + c2 ^ 2 + c4 ^ 2 = 3 / 2)
    (hc : c1 * c2 + c2 * c4 + c4 * c1 = -(3 / 4)) (hs : s2 ^ 2 = 2) :
    s5RealParam c1 c2 c4 s2 * s5RealParam c1 c2 c4 s2 = 1 := by
  have h0s : s2 * c1 + s2 * c2 + s2 * c4 = 0 := by
    calc s2 * c1 + s2 * c2 + s2 * c4 = s2 * (c1 + c2 + c4) := by ring
      _ = 0 := by rw [h0, mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_five, s5RealParam];
     first
     | ring1
     | linear_combination (4 / 9 : ℝ) * hs
     | linear_combination (2 / 9 : ℝ) * h0s
     | linear_combination (1 / 9 : ℝ) * hs
     | linear_combination (1 / 9 : ℝ) * hs + (4 / 9 : ℝ) * h2
     | linear_combination (1 / 9 : ℝ) * hs + (4 / 9 : ℝ) * hc
     | linear_combination (1 / 9 : ℝ) * hs - (2 / 9 : ℝ) * h0)

/-- `s5Real * s5Real = 1` (orthogonality of the reduced `5 × 5` block). -/
theorem s5Real_mul_self : s5Real * s5Real = 1 := by
  have hsum : Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9)
      + Real.cos (8 * Real.pi / 9) = 0 := by
    have h1 : 4 * Real.pi / 9 = -(2 * Real.pi / 9 + 4 * Real.pi / 3) + 2 * Real.pi := by ring
    have h2 : 8 * Real.pi / 9 = 2 * Real.pi / 9 + 2 * Real.pi / 3 := by ring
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
  have hsq_sum : Real.cos (2 * Real.pi / 9) ^ 2 + Real.cos (4 * Real.pi / 9) ^ 2
      + Real.cos (8 * Real.pi / 9) ^ 2 = 3 / 2 := by
    have h1 := Real.cos_two_mul (2 * Real.pi / 9)
    have h2 := Real.cos_two_mul (4 * Real.pi / 9)
    have h3 := Real.cos_two_mul (8 * Real.pi / 9)
    rw [show 2 * (2 * Real.pi / 9) = 4 * Real.pi / 9 by ring] at h1
    rw [show 2 * (4 * Real.pi / 9) = 8 * Real.pi / 9 by ring] at h2
    rw [show 2 * (8 * Real.pi / 9) = -(2 * Real.pi / 9) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg] at h3
    linarith
  have hcross : Real.cos (2 * Real.pi / 9) * Real.cos (4 * Real.pi / 9)
      + Real.cos (4 * Real.pi / 9) * Real.cos (8 * Real.pi / 9)
      + Real.cos (8 * Real.pi / 9) * Real.cos (2 * Real.pi / 9) = -(3 / 4) := by
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9) + Real.cos (8 * Real.pi / 9))]
  exact s5RealParam_mul_self hsum hsq_sum hcross (Real.sq_sqrt (by norm_num))

theorem s5Mat_isUnitary : IsUnitary s5Mat := by
  have hH : s5Matᴴ = s5Mat := by
    ext i j
    simp only [Matrix.conjTranspose_apply, s5Mat, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun s5Real_symm i) j)
  have hmul : s5Mat * s5Mat = 1 := by
    have hmap : s5Mat * s5Mat = (s5Real * s5Real).map ((↑) : ℝ → ℂ) := by
      ext i j; simp [s5Mat, Matrix.mul_apply]
    rw [hmap, s5Real_mul_self]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  exact ⟨by rw [hH]; exact hmul, by rw [hH]; exact hmul⟩

/-- `ℤ₃` cyclic permutation `(1 ↦ 2 ↦ 4 ↦ 1)` on `Fin 5` preserving `s5Real` and `w5`. -/
def z3Perm : Equiv.Perm (Fin 5) where
  toFun i := match i.val with | 1 => 2 | 2 => 4 | 4 => 1 | _ => i
  invFun i := match i.val with | 2 => 1 | 4 => 2 | 1 => 4 | _ => i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem s5Real_z3 (i j : Fin 5) : s5Real (z3Perm i) (z3Perm.symm j) = s5Real i j := by
  have hparam : ∀ c1 c2 c4 s2 : ℝ,
      s5RealParam c1 c2 c4 s2 (z3Perm i) (z3Perm.symm j) = s5RealParam c1 c2 c4 s2 i j := by
    intro c1 c2 c4 s2
    fin_cases i <;> fin_cases j <;> rfl
  exact hparam _ _ _ _

private theorem w5_z3 (i : Fin 5) : w5 (z3Perm i) = w5 i := by
  fin_cases i <;> rfl

private theorem w5_z3_symm (i : Fin 5) : w5 (z3Perm.symm i) = w5 i := by
  fin_cases i <;> rfl

/-- `ladder5` is symmetric in `u` and `v`. -/
theorem ladder5_symm (u v : Fin 5 → ℝ) (k : ℕ) : ladder5 u v k = ladder5 v u k := by
  simp only [ladder5, ladder5A]
  set Da : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))
  set Db : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun j => (v j / w5 j) ^ ((1 : ℝ) / (k : ℝ))
  have hcyc : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ) (n : ℕ),
      ((A * B) ^ n).trace = ((B * A) ^ n).trace := by
    intro A B n
    cases n with
    | zero => simp
    | succ m =>
      have hshift : ∀ r : ℕ, (A * B) ^ (r + 1) = A * (B * A) ^ r * B := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
      rw [hshift m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
  calc ((Da * s5Real * Db * s5Real) ^ k).trace
      = ((Da * (s5Real * Db * s5Real)) ^ k).trace := by simp only [Matrix.mul_assoc]
    _ = (((s5Real * Db * s5Real) * Da) ^ k).trace := hcyc _ _ k
    _ = ((s5Real * (Db * s5Real * Da * s5Real) * s5Real) ^ k).trace := by
        congr 2; simp only [Matrix.mul_assoc, s5Real_mul_self, Matrix.mul_one]
    _ = ((Db * s5Real * Da * s5Real) ^ k).trace := by
        have hpow : ∀ n : ℕ, (s5Real * (Db * s5Real * Da * s5Real) * s5Real) ^ n
            = s5Real * (Db * s5Real * Da * s5Real) ^ n * s5Real := by
          intro n; induction n with
          | zero => simp [s5Real_mul_self]
          | succ n ih =>
            rw [pow_succ, ih, pow_succ]
            calc s5Real * (Db * s5Real * Da * s5Real) ^ n * s5Real
                  * (s5Real * (Db * s5Real * Da * s5Real) * s5Real)
                = s5Real * (Db * s5Real * Da * s5Real) ^ n * (s5Real * s5Real)
                  * (Db * s5Real * Da * s5Real) * s5Real := by simp only [Matrix.mul_assoc]
              _ = s5Real * ((Db * s5Real * Da * s5Real) ^ n * (Db * s5Real * Da * s5Real)) * s5Real := by
                  rw [s5Real_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hpow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, s5Real_mul_self, Matrix.one_mul]

/-- `ladder5` is invariant under the contravariant `ℤ₃` symmetry `(u, v) ↦ (u ∘ z3Perm, v ∘ z3Perm.symm)`. -/
theorem ladder5_z3 (u v : Fin 5 → ℝ) (k : ℕ) :
    ladder5 (u ∘ z3Perm) (v ∘ z3Perm.symm) k = ladder5 u v k := by
  let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if z3Perm i = j then 1 else 0
  have hPPt : P * Pᵀ = 1 := by
    ext i j; simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (z3Perm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : z3Perm j ≠ z3Perm i := fun h => hij (z3Perm.injective h.symm)
        simp [hij, hne]
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  have hPtP : Pᵀ * P = 1 := by
    ext i j; simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (z3Perm.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro l _ hl
      have hne : z3Perm l ≠ i := fun h => hl (by rw [← h]; exact (z3Perm.symm_apply_apply l).symm)
      simp [hne]
    · simp
  have hPS : P * s5Real * P = s5Real := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (z3Perm.symm j)]
    · rw [Finset.sum_eq_single (z3Perm i)]
      · simp [s5Real_z3]
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro l _ hl
      have hne : z3Perm l ≠ j := fun h => hl (by rw [← h]; exact (z3Perm.symm_apply_apply l).symm)
      simp [hne]
    · simp
  have hPtS : Pᵀ * s5Real * Pᵀ = s5Real := by
    have h := congrArg Matrix.transpose hPS
    simpa [Matrix.transpose_mul, s5Real_symm, Matrix.mul_assoc] using h
  have hPdiag : ∀ f : Fin 5 → ℝ, P * Matrix.diagonal f * Pᵀ = Matrix.diagonal (f ∘ z3Perm) := by
    intro f; ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (z3Perm j)]
    · rw [Finset.sum_eq_single (z3Perm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : z3Perm i ≠ z3Perm j := fun h => hij (z3Perm.injective h)
          simp [hij, hne]
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro l _ hl
      have hne : z3Perm j ≠ l := Ne.symm hl
      simp [hne]
    · simp
  have hPtdiag : ∀ f : Fin 5 → ℝ, Pᵀ * Matrix.diagonal f * P = Matrix.diagonal (f ∘ z3Perm.symm) := by
    intro f; ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (z3Perm.symm j)]
    · rw [Finset.sum_eq_single (z3Perm.symm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : z3Perm.symm i ≠ z3Perm.symm j := fun h => hij (z3Perm.symm.injective h)
          simp [hij, hne]
      · intro l _ hl
        have hne : z3Perm l ≠ i := fun h => hl (by rw [← h]; exact (z3Perm.symm_apply_apply l).symm)
        simp [hne]
      · simp
    · intro l _ hl
      have hne : z3Perm l ≠ j := fun h => hl (by rw [← h]; exact (z3Perm.symm_apply_apply l).symm)
      simp [hne]
    · simp
  simp only [ladder5, ladder5A]
  have hDa : Matrix.diagonal (fun i => ((u ∘ z3Perm) i / w5 i) ^ ((1 : ℝ) / (k : ℝ)))
      = P * Matrix.diagonal (fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) * Pᵀ := by
    rw [hPdiag]; congr 1; funext i; simp [w5_z3]
  have hDb : Matrix.diagonal (fun j => ((v ∘ z3Perm.symm) j / w5 j) ^ ((1 : ℝ) / (k : ℝ)))
      = Pᵀ * Matrix.diagonal (fun j => (v j / w5 j) ^ ((1 : ℝ) / (k : ℝ))) * P := by
    rw [hPtdiag]; congr 1; funext j; simp [w5_z3_symm]
  rw [hDa, hDb]
  set A := Matrix.diagonal (fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ)))
  set B := Matrix.diagonal (fun j => (v j / w5 j) ^ ((1 : ℝ) / (k : ℝ)))
  have hinner : P * A * Pᵀ * s5Real * (Pᵀ * B * P) * s5Real = P * (A * s5Real * B * s5Real) * Pᵀ := by
    calc P * A * Pᵀ * s5Real * (Pᵀ * B * P) * s5Real
        = P * A * (Pᵀ * s5Real * Pᵀ) * B * (P * s5Real * P) * Pᵀ := by
          simp only [Matrix.mul_assoc, hPPt, Matrix.mul_one]
      _ = P * (A * s5Real * B * s5Real) * Pᵀ := by rw [hPtS, hPS]; simp only [Matrix.mul_assoc]
  rw [hinner]
  have hpow : ∀ n : ℕ, (P * (A * s5Real * B * s5Real) * Pᵀ) ^ n
      = P * (A * s5Real * B * s5Real) ^ n * Pᵀ := by
    intro n; induction n with
    | zero => simp [hPPt]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc P * (A * s5Real * B * s5Real) ^ n * Pᵀ * (P * (A * s5Real * B * s5Real) * Pᵀ)
          = P * (A * s5Real * B * s5Real) ^ n * (Pᵀ * P) * (A * s5Real * B * s5Real) * Pᵀ := by
            simp only [Matrix.mul_assoc]
        _ = P * ((A * s5Real * B * s5Real) ^ n * (A * s5Real * B * s5Real)) * Pᵀ := by
            rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPtP, Matrix.one_mul]

/-- `ladder5` is nonincreasing in `k` (direct corollary of `ladderVal_mono s5Mat`). -/
theorem ladder5_mono {u v : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ladder5 u v m ≤ ladder5 u v k := by
  have hm1 : 1 ≤ m := le_trans hk hkm
  set su : ℝ := ∑ i : Fin 5, u i / w5 i
  set sv : ℝ := ∑ j : Fin 5, v j / w5 j
  have hsu_nn : 0 ≤ su := Finset.sum_nonneg fun i _ => div_nonneg (hu i) (w5_pos i).le
  have hsv_nn : 0 ≤ sv := Finset.sum_nonneg fun j _ => div_nonneg (hv j) (w5_pos j).le
  rcases eq_or_lt_of_le hsu_nn with hsu0 | hsu_pos
  · have hu0 : ∀ i, u i = 0 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => div_nonneg (hu l) (w5_pos l).le).mp
        hsu0.symm i (Finset.mem_univ i)
      exact (div_eq_zero_iff.mp hi).resolve_right (w5_pos i).ne'
    have hzero : ∀ n, 1 ≤ n → ladder5 u v n = 0 := fun n hn => by
      simp only [ladder5, ladder5A, hu0, zero_div, Real.zero_rpow (by positivity : (1 : ℝ) / (n : ℝ) ≠ 0)]
      rw [show (Matrix.diagonal fun _ : Fin 5 => (0 : ℝ)) = 0 from Matrix.diagonal_zero]
      simp [zero_pow (by omega : n ≠ 0)]
    rw [hzero m hm1, hzero k hk]
  rcases eq_or_lt_of_le hsv_nn with hsv0 | hsv_pos
  · have hv0 : ∀ j, v j = 0 := fun j => by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => div_nonneg (hv l) (w5_pos l).le).mp
        hsv0.symm j (Finset.mem_univ j)
      exact (div_eq_zero_iff.mp hj).resolve_right (w5_pos j).ne'
    have hzero : ∀ n, 1 ≤ n → ladder5 u v n = 0 := fun n hn => by
      simp only [ladder5, ladder5A, hv0, zero_div, Real.zero_rpow (by positivity : (1 : ℝ) / (n : ℝ) ≠ 0)]
      rw [show (Matrix.diagonal fun _ : Fin 5 => (0 : ℝ)) = 0 from Matrix.diagonal_zero]
      simp [zero_pow (by omega : n ≠ 0)]
    rw [hzero m hm1, hzero k hk]
  let p : Anamnesis.Dist (Fin 5) :=
    ⟨fun i => (u i / w5 i) / su, fun i => div_nonneg (div_nonneg (hu i) (w5_pos i).le) hsu_pos.le,
     by rw [← Finset.sum_div, div_self hsu_pos.ne']⟩
  let q : Anamnesis.Dist (Fin 5) :=
    ⟨fun j => (v j / w5 j) / sv, fun j => div_nonneg (div_nonneg (hv j) (w5_pos j).le) hsv_pos.le,
     by rw [← Finset.sum_div, div_self hsv_pos.ne']⟩
  have hscale : ∀ n, 1 ≤ n → ladder5 u v n = (su * sv) * ladderVal s5Mat p q n := fun n hn => by
    simp only [ladder5, ladder5A, ladderVal]
    have hH : s5Matᴴ = s5Mat := by
      ext i j; simp only [Matrix.conjTranspose_apply, s5Mat, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
      exact congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun s5Real_symm i) j)
    rw [hH]
    set DaR := Matrix.diagonal fun i : Fin 5 => (u i / w5 i) ^ ((1 : ℝ) / (n : ℝ))
    set DbR := Matrix.diagonal fun j : Fin 5 => (v j / w5 j) ^ ((1 : ℝ) / (n : ℝ))
    have hDp : Matrix.diagonal (fun x : Fin 5 => (((p.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ))
        = ((((su ^ ((1 : ℝ) / (n : ℝ)))⁻¹ : ℝ) : ℂ)) • DaR.map ((↑) : ℝ → ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.map_apply, DaR, p,
          smul_eq_mul, ← Complex.ofReal_mul]
        congr 1
        rw [Real.div_rpow (div_nonneg (hu i) (w5_pos i).le) hsu_pos.le, div_eq_inv_mul]
      · simp [hij, DaR]
    have hDq : Matrix.diagonal (fun y : Fin 5 => (((q.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ))
        = ((((sv ^ ((1 : ℝ) / (n : ℝ)))⁻¹ : ℝ) : ℂ)) • DbR.map ((↑) : ℝ → ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.map_apply, DbR, q,
          smul_eq_mul, ← Complex.ofReal_mul]
        congr 1
        rw [Real.div_rpow (div_nonneg (hv i) (w5_pos i).le) hsv_pos.le, div_eq_inv_mul]
      · simp [hij, DbR]
    rw [hDp, hDq]
    have hmap_mul : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ),
        A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = (A * B).map ((↑) : ℝ → ℂ) := fun A B => by
      ext i j; simp [Matrix.mul_apply]
    have hmap_pow : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : ℕ),
        (A.map ((↑) : ℝ → ℂ)) ^ r = (A ^ r).map ((↑) : ℝ → ℂ) := fun A r => by
      induction r with
      | zero => ext i j; by_cases h : i = j <;> simp [h]
      | succ r ih => rw [pow_succ, pow_succ, ih, hmap_mul]
    have hprod : ((((su ^ ((1 : ℝ) / (n : ℝ)))⁻¹ : ℝ) : ℂ) • DaR.map ((↑) : ℝ → ℂ))
          * (s5Mat * ((((sv ^ ((1 : ℝ) / (n : ℝ)))⁻¹ : ℝ) : ℂ) • DbR.map ((↑) : ℝ → ℂ)) * s5Mat)
        = ((((su ^ ((1 : ℝ) / (n : ℝ)))⁻¹ * (sv ^ ((1 : ℝ) / (n : ℝ)))⁻¹ : ℝ) : ℂ))
          • (DaR * s5Real * DbR * s5Real).map ((↑) : ℝ → ℂ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, s5Mat]
      congr 1
      · exact congrArg ((↑) : ℝ → ℂ) (mul_comm _ _)
      · rw [hmap_mul, hmap_mul, hmap_mul]; congr 1; simp only [Matrix.mul_assoc]
    rw [hprod, smul_pow, hmap_pow, Matrix.trace_smul, smul_eq_mul]
    have htr_map : (((DaR * s5Real * DbR * s5Real) ^ n).map ((↑) : ℝ → ℂ)).trace
        = ((((DaR * s5Real * DbR * s5Real) ^ n).trace : ℝ) : ℂ) := by
      simp [Matrix.trace]
    rw [htr_map, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hinv : (((su ^ ((1 : ℝ) / (n : ℝ)))⁻¹ * (sv ^ ((1 : ℝ) / (n : ℝ)))⁻¹) ^ n) = (su * sv)⁻¹ := by
      rw [mul_pow, inv_pow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hsu_pos.le, ← Real.rpow_mul hsv_pos.le,
        one_div_mul_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one, mul_inv]
    rw [hinv]; field_simp [hsu_pos.ne', hsv_pos.ne']
  rw [hscale m hm1, hscale k hk]
  exact mul_le_mul_of_nonneg_left (ladderVal_mono s5Mat s5Mat_isUnitary p q hk hkm)
    (mul_nonneg hsu_pos.le hsv_pos.le)

/-- `ℤ₂` permutation unitary swapping `(0 ↔ 1)` and `(6 ↔ 7)` on `Fin 8`. -/
private def so9_P : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    let pi : Fin 8 := match i.val with | 0 => 1 | 1 => 0 | 6 => 7 | 7 => 6 | _ => i
    if pi = j then 1 else 0

/-- Diagonal sign unitary `diag(1, 1, 1, 1, 1, 1, -1, -1)` on `Fin 8`. -/
private def so9_DJ : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal fun i : Fin 8 => if i.val < 6 then 1 else -1

private theorem so9_P_H : so9_Pᴴ = so9_P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so9_P]

private theorem so9_P_isUnitary : IsUnitary so9_P := by
  have hsq : so9_P * so9_P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so9_P, Matrix.mul_apply, Fin.sum_univ_eight]
  exact ⟨by rw [so9_P_H]; exact hsq, by rw [so9_P_H]; exact hsq⟩

private theorem so9_P_mul_mat (c1 c2 c4 : ℝ) :
    so9_P * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) = (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * so9_DJ := by
  ext i j
  have hL : (so9_P * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ)) i j
      = ((so9_2_mat c1 c2 c4) (match i.val with | 0 => 1 | 1 => 0 | 6 => 7 | 7 => 6 | _ => i) j : ℂ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (match i.val with | 0 => 1 | 1 => 0 | 6 => 7 | 7 => 6 | _ => i)]
    · simp [so9_P]
    · intro k _ hk; simp [so9_P, Ne.symm hk]
    · simp
  have hR : ((so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * so9_DJ) i j
      = ((so9_2_mat c1 c2 c4) i j : ℂ) * (if j.val < 6 then 1 else -1) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [so9_DJ]
    · intro k _ hk; simp [so9_DJ, hk]
    · simp
  rw [hL, hR]
  have hreal : (so9_2_mat c1 c2 c4) (match i.val with | 0 => 1 | 1 => 0 | 6 => 7 | 7 => 6 | _ => i) j
      = (so9_2_mat c1 c2 c4) i j * (if j.val < 6 then 1 else -1) := by
    fin_cases i <;> fin_cases j <;> (dsimp only [so9_2_mat, Matrix.of_apply]; norm_num)
  have hc := congrArg ((↑) : ℝ → ℂ) hreal
  rw [Complex.ofReal_mul] at hc
  by_cases hj : j.val < 6 <;> simp [hj] at hc ⊢ <;> exact hc

private theorem so9_P_mul_S : so9_P * so9_2_S = so9_2_S * so9_DJ :=
  so9_P_mul_mat _ _ _

private theorem so9_S_H : so9_2_Sᴴ = so9_2_S := by
  have hsym : ∀ c1 c2 c4 : ℝ, ((so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ))ᴴ = (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) := by
    intro c1 c2 c4; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, so9_2_mat, Matrix.map_apply, Matrix.of_apply,
        Complex.star_def, Complex.conj_ofReal]
  exact hsym _ _ _

private theorem so9_S_mul_P : so9_2_S * so9_P = so9_DJ * so9_2_S := by
  have h := congrArg Matrix.conjTranspose so9_P_mul_S
  have hDH : so9_DJᴴ = so9_DJ := by
    ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [so9_DJ]
    · simp [so9_DJ, hij, Ne.symm hij]
  simpa [Matrix.conjTranspose_mul, so9_S_H, so9_P_H, hDH] using h

/-- Parametrized orthogonal block-diagonalizing matrix `U_red(s)` with `s = 1/√2`. -/
private def so9_UredParam (s : ℝ) : Matrix (Fin 5 ⊕ Fin 3) (Fin 8) ℂ :=
  Matrix.of fun r j =>
    match r with
    | Sum.inl i => match i.val, j.val with
      | 0, 0 => (s : ℂ) | 0, 1 => (s : ℂ)
      | 1, 2 => 1 | 2, 3 => 1 | 3, 4 => 1 | 4, 5 => 1
      | _, _ => 0
    | Sum.inr i => match i.val, j.val with
      | 0, 0 => (s : ℂ) | 0, 1 => -(s : ℂ)
      | 1, 6 => (s : ℂ) | 1, 7 => (s : ℂ)
      | 2, 6 => (s : ℂ) | 2, 7 => -(s : ℂ)
      | _, _ => 0

private noncomputable def so9_Ured : Matrix (Fin 5 ⊕ Fin 3) (Fin 8) ℂ :=
  so9_UredParam (Real.sqrt 2)⁻¹

private theorem so9_inv_sqrt2_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Fast row-action lemma for `so9_UredParam s * M`: each row has at most 2 nonzero entries. -/
private theorem so9_UredParam_mul_apply (s : ℝ) (M : Matrix (Fin 8) (Fin 8) ℂ)
    (r : Fin 5 ⊕ Fin 3) (j : Fin 8) :
    (so9_UredParam s * M) r j =
      match r with
      | Sum.inl i => match i.val with
        | 0 => (s : ℂ) * M 0 j + (s : ℂ) * M 1 j
        | 1 => M 2 j | 2 => M 3 j | 3 => M 4 j | _ => M 5 j
      | Sum.inr i => match i.val with
        | 0 => (s : ℂ) * M 0 j - (s : ℂ) * M 1 j
        | 1 => (s : ℂ) * M 6 j + (s : ℂ) * M 7 j
        | _ => (s : ℂ) * M 6 j - (s : ℂ) * M 7 j := by
  rcases r with i | i <;> fin_cases i <;>
    simp [so9_UredParam, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

/-- Fast column-action lemma for `N * (so9_UredParam s)ᴴ`: each column has at most 2 nonzero entries. -/
private theorem mul_so9_UredParam_conjTranspose_apply (s : ℝ)
    (N : Matrix (Fin 5 ⊕ Fin 3) (Fin 8) ℂ) (r1 r2 : Fin 5 ⊕ Fin 3) :
    (N * (so9_UredParam s)ᴴ) r1 r2 =
      match r2 with
      | Sum.inl i => match i.val with
        | 0 => N r1 0 * (s : ℂ) + N r1 1 * (s : ℂ)
        | 1 => N r1 2 | 2 => N r1 3 | 3 => N r1 4 | _ => N r1 5
      | Sum.inr i => match i.val with
        | 0 => N r1 0 * (s : ℂ) - N r1 1 * (s : ℂ)
        | 1 => N r1 6 * (s : ℂ) + N r1 7 * (s : ℂ)
        | _ => N r1 6 * (s : ℂ) - N r1 7 * (s : ℂ) := by
  rcases r2 with i | i <;> fin_cases i <;>
    simp [so9_UredParam, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_eight] <;> ring

private theorem so9_UredParam_mul_conjTranspose {s : ℝ} (hs : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹) :
    so9_UredParam s * (so9_UredParam s)ᴴ = 1 := by
  ext r1 r2
  rw [mul_so9_UredParam_conjTranspose_apply]
  rcases r1 with i1 | i1 <;> rcases r2 with i2 | i2 <;>
    fin_cases i1 <;> fin_cases i2 <;>
    simp [so9_UredParam] <;> linear_combination (2 : ℂ) * hs

private theorem so9_UredParam_conjTranspose_mul {s : ℝ} (hs : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹) :
    (so9_UredParam s)ᴴ * so9_UredParam s = 1 := by
  ext j1 j2
  fin_cases j1 <;> fin_cases j2 <;>
    simp [so9_UredParam, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three] <;>
    linear_combination (2 : ℂ) * hs

private theorem so9_Ured_mul_conjTranspose : so9_Ured * so9_Uredᴴ = 1 :=
  so9_UredParam_mul_conjTranspose so9_inv_sqrt2_sq

private theorem so9_Ured_conjTranspose_mul : so9_Uredᴴ * so9_Ured = 1 :=
  so9_UredParam_conjTranspose_mul so9_inv_sqrt2_sq

/-- Simple `3 × 3` swap matrix on `V₃`: `|0⟩ ↔ |1⟩`, `|2⟩ ↦ |2⟩`. -/
private def s3Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1 | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0

private theorem so9_UredParam_conj_mat_11 (c1 c2 c4 s s2 : ℝ)
    (hs2 : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹) (hs_eq : (2 : ℂ) * (s : ℂ) = (s2 : ℂ))
    (i1 i2 : Fin 5) :
    (so9_UredParam s * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * (so9_UredParam s)ᴴ) (Sum.inl i1) (Sum.inl i2)
      = ((s5RealParam c1 c2 c4 s2 i1 i2 : ℝ) : ℂ) := by
  rw [mul_so9_UredParam_conjTranspose_apply]
  simp only [so9_UredParam_mul_apply]
  fin_cases i1 <;> fin_cases i2 <;>
    simp [so9_2_mat, s5RealParam, -mul_eq_zero] <;>
    first
    | linear_combination (2 / 3 : ℂ) * hs2
    | linear_combination (1 / 3 : ℂ) * hs_eq

private theorem so9_UredParam_conj_mat_12 (c1 c2 c4 s : ℝ) (i1 : Fin 5) (i2 : Fin 3) :
    (so9_UredParam s * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * (so9_UredParam s)ᴴ) (Sum.inl i1) (Sum.inr i2) = 0 := by
  rw [mul_so9_UredParam_conjTranspose_apply]
  simp only [so9_UredParam_mul_apply]
  fin_cases i1 <;> fin_cases i2 <;> simp [so9_2_mat, -mul_eq_zero]; ring1

private theorem so9_UredParam_conj_mat_21 (c1 c2 c4 s : ℝ) (i1 : Fin 3) (i2 : Fin 5) :
    (so9_UredParam s * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * (so9_UredParam s)ᴴ) (Sum.inr i1) (Sum.inl i2) = 0 := by
  rw [mul_so9_UredParam_conjTranspose_apply]
  simp only [so9_UredParam_mul_apply]
  fin_cases i1 <;> fin_cases i2 <;> simp [so9_2_mat, -mul_eq_zero]; ring1

private theorem so9_UredParam_conj_mat_22 (c1 c2 c4 s : ℝ)
    (hs2 : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹) (i1 i2 : Fin 3) :
    (so9_UredParam s * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * (so9_UredParam s)ᴴ) (Sum.inr i1) (Sum.inr i2)
      = s3Mat i1 i2 := by
  rw [mul_so9_UredParam_conjTranspose_apply]
  simp only [so9_UredParam_mul_apply]
  fin_cases i1 <;> fin_cases i2 <;>
    simp [s3Mat, so9_2_mat, -mul_eq_zero] <;>
    first
    | ring1
    | linear_combination (2 : ℂ) * hs2

private theorem so9_UredParam_conj_mat (c1 c2 c4 s s2 : ℝ)
    (hs2 : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹) (hs_eq : (2 : ℂ) * (s : ℂ) = (s2 : ℂ)) :
    so9_UredParam s * (so9_2_mat c1 c2 c4).map ((↑) : ℝ → ℂ) * (so9_UredParam s)ᴴ
      = Matrix.fromBlocks ((s5RealParam c1 c2 c4 s2).map ((↑) : ℝ → ℂ)) 0 0 s3Mat := by
  ext r1 r2
  rcases r1 with i1 | i1 <;> rcases r2 with i2 | i2
  · exact so9_UredParam_conj_mat_11 c1 c2 c4 s s2 hs2 hs_eq i1 i2
  · exact so9_UredParam_conj_mat_12 c1 c2 c4 s i1 i2
  · exact so9_UredParam_conj_mat_21 c1 c2 c4 s i1 i2
  · exact so9_UredParam_conj_mat_22 c1 c2 c4 s hs2 i1 i2

private theorem so9_Ured_conj_S :
    so9_Ured * so9_2_S * so9_Uredᴴ = Matrix.fromBlocks s5Mat 0 0 s3Mat := by
  have hs_eq : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact_mod_cast (by field_simp [h2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
      (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2)
  exact so9_UredParam_conj_mat _ _ _ _ _ so9_inv_sqrt2_sq hs_eq

private theorem so9_UredParam_conj_diag (s : ℝ) (hs : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹)
    (a0 a2 a3 a4 a5 a6 : ℂ) :
    so9_UredParam s * Matrix.diagonal (fun x : Fin 8 =>
        match x.val with | 0 => a0 | 1 => a0 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6)
      * (so9_UredParam s)ᴴ
      = Matrix.fromBlocks
          (Matrix.diagonal fun i : Fin 5 => match i.val with | 0 => a0 | 1 => a2 | 2 => a3 | 3 => a4 | _ => a5)
          0 0
          (Matrix.diagonal fun i : Fin 3 => match i.val with | 0 => a0 | _ => a6) := by
  ext r1 r2
  rw [mul_so9_UredParam_conjTranspose_apply]
  simp only [so9_UredParam_mul_apply]
  rcases r1 with i1 | i1 <;> rcases r2 with i2 | i2 <;>
    fin_cases i1 <;> fin_cases i2 <;>
    simp [-mul_eq_zero] <;>
    first
    | linear_combination (2 * a0) * hs
    | linear_combination (2 * a6) * hs

private theorem diag_s3_diag_s3 (x0 x6 y0 y6 : ℂ) :
    Matrix.diagonal (fun i : Fin 3 => if i = 0 then x0 else x6) * s3Mat
      * Matrix.diagonal (fun i : Fin 3 => if i = 0 then y0 else y6) * s3Mat
      = Matrix.diagonal fun i : Fin 3 => if i = 0 then x0 * y6 else if i = 1 then x6 * y0 else x6 * y6 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s3Mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- `ℤ₂` pinch of a `Fin 8` distribution averaging `(0, 1)` and `(6, 7)`. -/
private noncomputable def so9PinchDist (r : Anamnesis.Dist (Fin 8)) : Anamnesis.Dist (Fin 8) where
  val i := if i = 0 ∨ i = 1 then (r.val 0 + r.val 1) / 2
           else if i = 6 ∨ i = 7 then (r.val 6 + r.val 7) / 2
           else r.val i
  nonneg i := by
    fin_cases i <;>
      (simp; linarith [r.nonneg 0, r.nonneg 1, r.nonneg 2, r.nonneg 3, r.nonneg 4, r.nonneg 5, r.nonneg 6, r.nonneg 7])
  sum_eq_one := by
    have hs := r.sum_eq_one; simp only [Fin.sum_univ_eight] at hs ⊢; simp; linarith

private theorem so9_2_ladderVal_pinch_left {k : ℕ} (hk : 1 ≤ k) (r s : Anamnesis.Dist (Fin 8)) :
    ladderVal so9_2_S r s k ≤ ladderVal so9_2_S (so9PinchDist r) s k := by
  have hSH : so9_2_Sᴴ = so9_2_S := so9_S_H
  let Dr : Matrix (Fin 8) (Fin 8) ℂ := Matrix.diagonal fun x => ((r.val x : ℝ) : ℂ)
  let Dpr : Matrix (Fin 8) (Fin 8) ℂ := Matrix.diagonal fun x => (((so9PinchDist r).val x : ℝ) : ℂ)
  let C : Matrix (Fin 8) (Fin 8) ℂ :=
    so9_2_S * Matrix.diagonal (fun y => (((s.val y) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)) * so9_2_S
  have hCH : Cᴴ = C := by
    simp only [C, Matrix.conjTranspose_mul, hSH, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hC2 : C * C = so9_2_S * Matrix.diagonal (fun y => (((s.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) * so9_2_S := by
    simp only [C, Matrix.mul_assoc]
    have hS2 : so9_2_S * so9_2_S = 1 := by simpa [hSH] using so9_2_isUnitary.1
    rw [← Matrix.mul_assoc so9_2_S so9_2_S, hS2, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le (s.nonneg i) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
      · rw [← Real.rpow_add hpos]; congr 1; ring
    · simp [hij]
  have hval_eq : ∀ t : Anamnesis.Dist (Fin 8),
      ladderVal so9_2_S t s k
        = ((Cᴴ * matPow (Matrix.diagonal fun x => ((t.val x : ℝ) : ℂ)) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
    intro t
    have hmp : matPow (Matrix.diagonal fun x => ((t.val x : ℝ) : ℂ)) ((1 : ℝ) / (k : ℝ))
        = Matrix.diagonal fun x => (((t.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
      rw [matPow_diagonal_ofReal]; congr 1; funext x
      rcases eq_or_lt_of_le (t.nonneg x) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]; simp
      · simp [hpos]
    rw [hmp, hCH]
    simp only [ladderVal, hSH, ← hC2]
    set A := Matrix.diagonal fun x : Fin 8 => (((t.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    congr 1
    cases k with
    | zero => omega
    | succ m =>
      have hshift : ∀ n : ℕ, (C * A * C) ^ (n + 1) = C * ((A * (C * C)) ^ n * (A * C)) := by
        intro n; induction n with
        | zero => simp [Matrix.mul_assoc]
        | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
      rw [hshift m, Matrix.trace_mul_comm C]
      congr 1
      calc (A * (C * C)) ^ (m + 1)
          = (A * (C * C)) ^ m * (A * (C * C)) := pow_succ _ m
        _ = (A * (C * C)) ^ m * (A * C) * C := by simp only [Matrix.mul_assoc]
  have hDr_psd : Dr.PosSemidef := Matrix.PosSemidef.diagonal fun x =>
    Complex.zero_le_real.mpr (r.nonneg x)
  let W : Bool → Matrix (Fin 8) (Fin 8) ℂ := fun b => if b then so9_P else 1
  have hW : ∀ b, IsUnitary (W b) := fun b => by
    cases b <;> [exact isUnitary_one; exact so9_P_isUnitary]
  have hcomm : ∀ b, W b * C = C * W b := fun b => by
    cases b
    · simp [W]
    · simp only [W, C]
      set Ds : Matrix (Fin 8) (Fin 8) ℂ :=
        Matrix.diagonal fun y => (((s.val y) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)
      have hDJ_diag : so9_DJ * Ds = Ds * so9_DJ := by
        simp only [so9_DJ, Ds, Matrix.diagonal_mul_diagonal]; congr 1; funext y; ring
      calc so9_P * (so9_2_S * Ds * so9_2_S)
          = (so9_P * so9_2_S) * Ds * so9_2_S := by simp only [Matrix.mul_assoc]
        _ = (so9_2_S * so9_DJ) * Ds * so9_2_S := by rw [so9_P_mul_S]
        _ = so9_2_S * (so9_DJ * Ds) * so9_2_S := by simp only [Matrix.mul_assoc]
        _ = so9_2_S * (Ds * so9_DJ) * so9_2_S := by rw [hDJ_diag]
        _ = so9_2_S * Ds * (so9_DJ * so9_2_S) := by simp only [Matrix.mul_assoc]
        _ = so9_2_S * Ds * (so9_2_S * so9_P) := by rw [← so9_S_mul_P]
        _ = (so9_2_S * Ds * so9_2_S) * so9_P := by simp only [Matrix.mul_assoc]
  have havg : ((((Fintype.card Bool : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : Bool, W b * Dr * (W b)ᴴ) = Dpr := by
    let perm : Fin 8 → Fin 8 := fun i => match i.val with | 0 => 1 | 1 => 0 | 6 => 7 | 7 => 6 | _ => i
    have hPDr : so9_P * Dr * so9_Pᴴ = Matrix.diagonal fun i : Fin 8 => ((r.val (perm i) : ℝ) : ℂ) := by
      rw [so9_P_H]
      ext i j
      have h1 : ∀ l, (so9_P * Dr) i l = if perm i = l then ((r.val l : ℝ) : ℂ) else 0 := fun l => by
        rw [Matrix.mul_apply, Finset.sum_eq_single l]
        · simp [so9_P, Dr, perm]
        · intro m _ hm; simp [Dr, hm]
        · simp
      rw [Matrix.mul_apply]
      simp_rw [h1]
      rw [Finset.sum_eq_single (perm i)]
      · simp only [ite_true, so9_P, Matrix.of_apply, Matrix.diagonal_apply]
        have hinv : (match (perm i).val with | 0 => (1 : Fin 8) | 1 => 0 | 6 => 7 | 7 => 6 | _ => perm i) = i := by
          fin_cases i <;> rfl
        rw [hinv]
        by_cases hij : i = j <;> simp [hij]
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    ext i j
    rw [Fintype.sum_bool]
    have hWfalse : W false * Dr * (W false)ᴴ = Dr := by simp [W]
    have hWtrue : W true * Dr * (W true)ᴴ = so9_P * Dr * so9_Pᴴ := rfl
    rw [hWfalse, hWtrue, hPDr]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
    by_cases hij : i = j
    · subst hij
      simp only [Dr, Dpr, Matrix.diagonal_apply_eq]
      fin_cases i <;> (simp [so9PinchDist, perm]; ring)
    · simp [Dr, Dpr, hij]
  rw [hval_eq r, hval_eq (so9PinchDist r)]
  simpa only [havg] using carlen_lieb_unitary_pinch_le hDr_psd C W hW hcomm hk

private theorem so9_2_ladderVal_symm {k : ℕ} (hk : 1 ≤ k) (r s : Anamnesis.Dist (Fin 8)) :
    ladderVal so9_2_S r s k = ladderVal so9_2_S s r k := by
  have hSH : so9_2_Sᴴ = so9_2_S := so9_S_H
  simp only [ladderVal, hSH]
  set Dr := Matrix.diagonal fun x : Fin 8 => (((r.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  set Ds := Matrix.diagonal fun y : Fin 8 => (((s.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  have hS2 : so9_2_S * so9_2_S = 1 := by simpa [hSH] using so9_2_isUnitary.1
  congr 1
  cases k with
  | zero => omega
  | succ m =>
    have hcyc : ∀ (A B : Matrix (Fin 8) (Fin 8) ℂ), ((A * B) ^ (m + 1)).trace = ((B * A) ^ (m + 1)).trace := by
      intro A B
      have hs : ∀ n : ℕ, (A * B) ^ (n + 1) = A * (B * A) ^ n * B := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
      rw [hs m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
    calc ((Dr * (so9_2_S * Ds * so9_2_S)) ^ (m + 1)).trace
        = (((so9_2_S * Ds * so9_2_S) * Dr) ^ (m + 1)).trace := hcyc _ _
      _ = ((so9_2_S * (Ds * (so9_2_S * Dr * so9_2_S)) * so9_2_S) ^ (m + 1)).trace := by
          congr 2; simp only [Matrix.mul_assoc, hS2, Matrix.mul_one]
      _ = ((Ds * (so9_2_S * Dr * so9_2_S)) ^ (m + 1)).trace := by
          have hp : ∀ n : ℕ, (so9_2_S * (Ds * (so9_2_S * Dr * so9_2_S)) * so9_2_S) ^ n
              = so9_2_S * (Ds * (so9_2_S * Dr * so9_2_S)) ^ n * so9_2_S := by
            intro n; induction n with
            | zero => simp [hS2]
            | succ n ih =>
              rw [pow_succ, ih, pow_succ]
              calc so9_2_S * (Ds * (so9_2_S * Dr * so9_2_S)) ^ n * so9_2_S
                    * (so9_2_S * (Ds * (so9_2_S * Dr * so9_2_S)) * so9_2_S)
                  = so9_2_S * (Ds * (so9_2_S * Dr * so9_2_S)) ^ n * (so9_2_S * so9_2_S)
                    * (Ds * (so9_2_S * Dr * so9_2_S)) * so9_2_S := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hp (m + 1), Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS2, Matrix.one_mul]

/-- **`V₅ ⊕ V₃` block reduction for `SO(9)₂`:**
If `ladder5 u v k ≤ c5` for all `u, v ∈ Δ₅` (`0 ≤ u, v`, `∑ u = ∑ v = 1`), then for every pair of
distributions `p, q : Anamnesis.Dist (Fin 8)`:
`ladderVal so9_2_S p q k ≤ c5 * λ_p * λ_q + (1 - λ_p * λ_q) / 4`,
where `λ_p = 1 - (p 6 + p 7)` and `λ_q = 1 - (q 6 + q 7)`. -/
theorem so9_2_ladderVal_le_V5_V3 {k : ℕ} (hk : 1 ≤ k) {c5 : ℝ}
    (h5 : ∀ u v : Fin 5 → ℝ, (∀ i, 0 ≤ u i) → (∑ i, u i = 1) →
      (∀ j, 0 ≤ v j) → (∑ j, v j = 1) → ladder5 u v k ≤ c5)
    (p q : Anamnesis.Dist (Fin 8)) :
    let lp : ℝ := 1 - (p.val 6 + p.val 7)
    let lq : ℝ := 1 - (q.val 6 + q.val 7)
    ladderVal so9_2_S p q k ≤ c5 * lp * lq + (1 - lp * lq) / 4 := by
  intro lp lq
  have hSH : so9_2_Sᴴ = so9_2_S := so9_S_H
  have hpinch : ladderVal so9_2_S p q k ≤ ladderVal so9_2_S (so9PinchDist p) (so9PinchDist q) k := by
    calc ladderVal so9_2_S p q k
        ≤ ladderVal so9_2_S (so9PinchDist p) q k := so9_2_ladderVal_pinch_left hk p q
      _ = ladderVal so9_2_S q (so9PinchDist p) k := so9_2_ladderVal_symm hk _ _
      _ ≤ ladderVal so9_2_S (so9PinchDist q) (so9PinchDist p) k := so9_2_ladderVal_pinch_left hk q _
      _ = ladderVal so9_2_S (so9PinchDist p) (so9PinchDist q) k := so9_2_ladderVal_symm hk _ _
  let p' := so9PinchDist p
  let q' := so9PinchDist q
  let up : Fin 5 → ℝ := fun i =>
    if i = 0 then p.val 0 + p.val 1 else if i = 1 then p.val 2
    else if i = 2 then p.val 3 else if i = 3 then p.val 4 else p.val 5
  let uq : Fin 5 → ℝ := fun i =>
    if i = 0 then q.val 0 + q.val 1 else if i = 1 then q.val 2
    else if i = 2 then q.val 3 else if i = 3 then q.val 4 else q.val 5
  have hup_nn : ∀ i, 0 ≤ up i := fun i => by
    fin_cases i <;> (simp [up]; linarith [p.nonneg 0, p.nonneg 1, p.nonneg 2, p.nonneg 3, p.nonneg 4, p.nonneg 5])
  have huq_nn : ∀ j, 0 ≤ uq j := fun j => by
    fin_cases j <;> (simp [uq]; linarith [q.nonneg 0, q.nonneg 1, q.nonneg 2, q.nonneg 3, q.nonneg 4, q.nonneg 5])
  have hup_sum : ∑ i : Fin 5, up i = lp := by
    have hs := p.sum_eq_one; simp only [Fin.sum_univ_eight] at hs
    simp only [Fin.sum_univ_five, up, lp]; simp; linarith
  have huq_sum : ∑ j : Fin 5, uq j = lq := by
    have hs := q.sum_eq_one; simp only [Fin.sum_univ_eight] at hs
    simp only [Fin.sum_univ_five, uq, lq]; simp; linarith
  have hlp_nn : 0 ≤ lp := hup_sum ▸ Finset.sum_nonneg fun i _ => hup_nn i
  have hlq_nn : 0 ≤ lq := huq_sum ▸ Finset.sum_nonneg fun j _ => huq_nn j
  have hUred_diag : ∀ r : Anamnesis.Dist (Fin 8),
      so9_Ured * Matrix.diagonal (fun x : Fin 8 => (((so9PinchDist r).val x ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) * so9_Uredᴴ
        = Matrix.fromBlocks
            (Matrix.diagonal fun i : Fin 5 =>
              ((((if i = 0 then r.val 0 + r.val 1 else if i = 1 then r.val 2
                  else if i = 2 then r.val 3 else if i = 3 then r.val 4 else r.val 5)
                / w5 i) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
            0 0
            (Matrix.diagonal fun i : Fin 3 =>
              (((if i = 0 then (r.val 0 + r.val 1) / 2 else (r.val 6 + r.val 7) / 2)
                ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
    intro r
    have hmat_eq : (Matrix.diagonal fun x : Fin 8 => (((so9PinchDist r).val x ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
        = Matrix.diagonal (fun x : Fin 8 =>
            match x.val with
            | 0 => ((((r.val 0 + r.val 1) / 2) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
            | 1 => ((((r.val 0 + r.val 1) / 2) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
            | 2 => (((r.val 2) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
            | 3 => (((r.val 3) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
            | 4 => (((r.val 4) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
            | 5 => (((r.val 5) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
            | _ => ((((r.val 6 + r.val 7) / 2) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
      congr 1; funext x; fin_cases x <;> simp [so9PinchDist]
    rw [hmat_eq, so9_Ured, so9_UredParam_conj_diag _ so9_inv_sqrt2_sq]
    congr 1
    · congr 1; funext i; fin_cases i <;> simp [w5, SO9Cert.wOf]
    · congr 1; funext i; fin_cases i <;> simp
  have hsplit : ladderVal so9_2_S p' q' k
      = ladder5 up uq k
        + (((p.val 0 + p.val 1) / 2) * ((q.val 6 + q.val 7) / 2)
           + ((p.val 6 + p.val 7) / 2) * ((q.val 0 + q.val 1) / 2)
           + ((p.val 6 + p.val 7) / 2) * ((q.val 6 + q.val 7) / 2)) := by
    simp only [ladderVal, hSH]
    set Dp' := Matrix.diagonal fun x : Fin 8 => (((p'.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    set Dq' := Matrix.diagonal fun y : Fin 8 => (((q'.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    set M := Dp' * (so9_2_S * Dq' * so9_2_S)
    have htr_conj : (M ^ k).trace = ((so9_Ured * M * so9_Uredᴴ) ^ k).trace := by
      have hp : ∀ n : ℕ, (so9_Ured * M * so9_Uredᴴ) ^ n = so9_Ured * M ^ n * so9_Uredᴴ := by
        intro n; induction n with
        | zero => simp [so9_Ured_mul_conjTranspose]
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          calc so9_Ured * M ^ n * so9_Uredᴴ * (so9_Ured * M * so9_Uredᴴ)
              = so9_Ured * M ^ n * (so9_Uredᴴ * so9_Ured) * M * so9_Uredᴴ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [so9_Ured_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hp k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, so9_Ured_conjTranspose_mul, Matrix.one_mul]
    set Dp5 : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.diagonal fun i : Fin 5 => (((up i / w5 i) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    set Dq5 : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.diagonal fun j : Fin 5 => (((uq j / w5 j) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    set Dp3 : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal fun i : Fin 3 =>
        (((if i = 0 then (p.val 0 + p.val 1) / 2 else (p.val 6 + p.val 7) / 2)
          ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    set Dq3 : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal fun i : Fin 3 =>
        (((if i = 0 then (q.val 0 + q.val 1) / 2 else (q.val 6 + q.val 7) / 2)
          ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
    have hUM : so9_Ured * M * so9_Uredᴴ
        = Matrix.fromBlocks (Dp5 * s5Mat * Dq5 * s5Mat) 0 0 (Dp3 * s3Mat * Dq3 * s3Mat) := by
      have hstep : so9_Ured * M * so9_Uredᴴ
          = (so9_Ured * Dp' * so9_Uredᴴ) * (so9_Ured * so9_2_S * so9_Uredᴴ)
            * (so9_Ured * Dq' * so9_Uredᴴ) * (so9_Ured * so9_2_S * so9_Uredᴴ) := by
        simp only [M, Matrix.mul_assoc]
        conv_rhs =>
          rw [← Matrix.mul_assoc so9_Uredᴴ so9_Ured, so9_Ured_conjTranspose_mul, Matrix.one_mul]
          rw [← Matrix.mul_assoc so9_Uredᴴ so9_Ured, so9_Ured_conjTranspose_mul, Matrix.one_mul]
          rw [← Matrix.mul_assoc so9_Uredᴴ so9_Ured, so9_Ured_conjTranspose_mul, Matrix.one_mul]
      rw [hstep, hUred_diag p, hUred_diag q, so9_Ured_conj_S]
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rfl
    have hpow_blk : ∀ (A : Matrix (Fin 5) (Fin 5) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (n : ℕ),
        (Matrix.fromBlocks A 0 0 B) ^ n = Matrix.fromBlocks (A ^ n) 0 0 (B ^ n) := by
      intro A B n; induction n with
      | zero => simp [Matrix.fromBlocks_one]
      | succ n ih =>
        rw [pow_succ, ih, Matrix.fromBlocks_multiply]
        simp [pow_succ]
    rw [htr_conj, hUM, hpow_blk, Matrix.trace_fromBlocks, Complex.add_re]
    have hV5 : ((Dp5 * s5Mat * Dq5 * s5Mat) ^ k).trace.re = ladder5 up uq k := by
      set DaR := Matrix.diagonal fun i : Fin 5 => (up i / w5 i) ^ ((1 : ℝ) / (k : ℝ))
      set DbR := Matrix.diagonal fun j : Fin 5 => (uq j / w5 j) ^ ((1 : ℝ) / (k : ℝ))
      have hDp5 : Dp5 = DaR.map ((↑) : ℝ → ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Dp5, DaR, h]
      have hDq5 : Dq5 = DbR.map ((↑) : ℝ → ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Dq5, DbR, h]
      have hmap_mul : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ),
          A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = (A * B).map ((↑) : ℝ → ℂ) := fun A B => by
        ext i j; simp [Matrix.mul_apply]
      have hmap_pow : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : ℕ),
          (A.map ((↑) : ℝ → ℂ)) ^ r = (A ^ r).map ((↑) : ℝ → ℂ) := fun A r => by
        induction r with
        | zero => ext i j; by_cases h : i = j <;> simp [h]
        | succ r ih => rw [pow_succ, pow_succ, ih, hmap_mul]
      rw [hDp5, hDq5, s5Mat, hmap_mul, hmap_mul, hmap_mul, hmap_pow]
      simp only [ladder5, ladder5A, Matrix.trace, Matrix.diag_apply, DaR, DbR,
        Matrix.map_apply, Complex.re_sum, Complex.ofReal_re]
    set a0 : ℝ := (p.val 0 + p.val 1) / 2
    set a6 : ℝ := (p.val 6 + p.val 7) / 2
    set b0 : ℝ := (q.val 0 + q.val 1) / 2
    set b6 : ℝ := (q.val 6 + q.val 7) / 2
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith [p.nonneg 0, p.nonneg 1]
    have ha6 : 0 ≤ a6 := by dsimp [a6]; linarith [p.nonneg 6, p.nonneg 7]
    have hb0 : 0 ≤ b0 := by dsimp [b0]; linarith [q.nonneg 0, q.nonneg 1]
    have hb6 : 0 ≤ b6 := by dsimp [b6]; linarith [q.nonneg 6, q.nonneg 7]
    have hDp3_eq : Dp3 = Matrix.diagonal fun i : Fin 3 =>
        if i = 0 then ((a0 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) else ((a6 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
      dsimp only [Dp3, a0, a6]; congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
    have hDq3_eq : Dq3 = Matrix.diagonal fun i : Fin 3 =>
        if i = 0 then ((b0 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) else ((b6 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
      dsimp only [Dq3, b0, b6]; congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
    have hV3 : ((Dp3 * s3Mat * Dq3 * s3Mat) ^ k).trace.re = a0 * b6 + a6 * b0 + a6 * b6 := by
      rw [hDp3_eq, hDq3_eq, diag_s3_diag_s3, Matrix.diagonal_pow]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.diagonal_apply_eq,
        Complex.add_re, Fin.isValue]
      change (((((a0 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) * ((b6 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) ^ k).re
        + ((((a6 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) * ((b0 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) ^ k).re)
        + ((((a6 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) * ((b6 ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) ^ k).re = _
      have hpow_re : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
          (((((x ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) * ((y ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) ^ k).re) = x * y :=
        fun hx hy => by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re, mul_pow,
            ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hx, ← Real.rpow_mul hy,
            one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one]
      rw [hpow_re ha0 hb6, hpow_re ha6 hb0, hpow_re ha6 hb6]
    rw [hV5, hV3]
  have hV5_le : ladder5 up uq k ≤ c5 * lp * lq := by
    rcases eq_or_lt_of_le hlp_nn with hlp0 | hlp_pos
    · have hup0 : ∀ i, up i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hup_nn l).mp (hup_sum.trans hlp0.symm) i (Finset.mem_univ i)
      have h0 : ladder5 up uq k = 0 := by
        simp only [ladder5, ladder5A, hup0, zero_div, Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]
        rw [show (Matrix.diagonal fun _ : Fin 5 => (0 : ℝ)) = 0 from Matrix.diagonal_zero]
        simp [zero_pow (by omega : k ≠ 0)]
      rw [h0, ← hlp0]; simp
    rcases eq_or_lt_of_le hlq_nn with hlq0 | hlq_pos
    · have huq0 : ∀ j, uq j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ => huq_nn l).mp (huq_sum.trans hlq0.symm) j (Finset.mem_univ j)
      have h0 : ladder5 up uq k = 0 := by
        simp only [ladder5, ladder5A, huq0, zero_div, Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]
        rw [show (Matrix.diagonal fun _ : Fin 5 => (0 : ℝ)) = 0 from Matrix.diagonal_zero]
        simp [zero_pow (by omega : k ≠ 0)]
      rw [h0, ← hlq0]; simp
    have hhom : ladder5 up uq k = (lp * lq) * ladder5 (fun i => up i / lp) (fun j => uq j / lq) k := by
      simp only [ladder5, ladder5A]
      have hDa : Matrix.diagonal (fun i : Fin 5 => ((up i / lp) / w5 i) ^ ((1 : ℝ) / (k : ℝ)))
          = (lp ^ ((1 : ℝ) / (k : ℝ)))⁻¹ • Matrix.diagonal (fun i : Fin 5 => (up i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) := by
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          rw [div_right_comm, Real.div_rpow (div_nonneg (hup_nn i) (w5_pos i).le) hlp_pos.le, div_eq_inv_mul]
        · simp [h]
      have hDb : Matrix.diagonal (fun j : Fin 5 => ((uq j / lq) / w5 j) ^ ((1 : ℝ) / (k : ℝ)))
          = (lq ^ ((1 : ℝ) / (k : ℝ)))⁻¹ • Matrix.diagonal (fun j : Fin 5 => (uq j / w5 j) ^ ((1 : ℝ) / (k : ℝ))) := by
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          rw [div_right_comm, Real.div_rpow (div_nonneg (huq_nn i) (w5_pos i).le) hlq_pos.le, div_eq_inv_mul]
        · simp [h]
      rw [hDa, hDb]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul]
      have hinv : ((lp ^ ((1 : ℝ) / (k : ℝ)))⁻¹ * (lq ^ ((1 : ℝ) / (k : ℝ)))⁻¹) ^ k = (lp * lq)⁻¹ := by
        rw [mul_pow, inv_pow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hlp_pos.le, ← Real.rpow_mul hlq_pos.le,
          one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one, mul_inv]
      rw [mul_comm ((lq ^ ((1 : ℝ) / (k : ℝ)))⁻¹), hinv]; field_simp [hlp_pos.ne', hlq_pos.ne']
    rw [hhom]
    have hbd := h5 (fun i => up i / lp) (fun j => uq j / lq)
      (fun i => div_nonneg (hup_nn i) hlp_pos.le) (by rw [← Finset.sum_div, hup_sum, div_self hlp_pos.ne'])
      (fun j => div_nonneg (huq_nn j) hlq_pos.le) (by rw [← Finset.sum_div, huq_sum, div_self hlq_pos.ne'])
    nlinarith [mul_nonneg hlp_pos.le hlq_pos.le]
  have hV3_le : ((p.val 0 + p.val 1) / 2) * ((q.val 6 + q.val 7) / 2)
      + ((p.val 6 + p.val 7) / 2) * ((q.val 0 + q.val 1) / 2)
      + ((p.val 6 + p.val 7) / 2) * ((q.val 6 + q.val 7) / 2)
      ≤ (1 - lp * lq) / 4 := by
    have hp01 : p.val 0 + p.val 1 ≤ lp := by
      have hs := p.sum_eq_one; simp only [Fin.sum_univ_eight] at hs
      linarith [p.nonneg 2, p.nonneg 3, p.nonneg 4, p.nonneg 5]
    have hq01 : q.val 0 + q.val 1 ≤ lq := by
      have hs := q.sum_eq_one; simp only [Fin.sum_univ_eight] at hs
      linarith [q.nonneg 2, q.nonneg 3, q.nonneg 4, q.nonneg 5]
    have hp67 : 0 ≤ p.val 6 + p.val 7 := add_nonneg (p.nonneg 6) (p.nonneg 7)
    have hq67 : 0 ≤ q.val 6 + q.val 7 := add_nonneg (q.nonneg 6) (q.nonneg 7)
    have heq : (1 - lp * lq) / 4
        = (lp / 2) * ((q.val 6 + q.val 7) / 2)
          + ((p.val 6 + p.val 7) / 2) * (lq / 2)
          + ((p.val 6 + p.val 7) / 2) * ((q.val 6 + q.val 7) / 2) := by
      simp only [lp, lq]; ring
    rw [heq]; nlinarith
  linarith [hpinch, hsplit, hV5_le, hV3_le]

end S5Reduction

/-! ### Section 2: Soundness of the Pure-`Nat` `SO(9)₂` `V₅` BSP Certificate (`SO9Cert`) -/

section CertSoundness

private lemma powK_eq_pow (x k : ℕ) : SO9Cert.powK x k = x ^ k := by
  unfold SO9Cert.powK
  split <;> ring

private lemma powKm1_eq_pow (x k : ℕ) : SO9Cert.powKm1 x k = x ^ (k - 1) := by
  unfold SO9Cert.powKm1
  split <;> ring

private lemma cdiv_spec (a b : ℕ) (hb : 0 < b) : a ≤ SO9Cert.cdiv a b * b := by
  unfold SO9Cert.cdiv
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  omega

private lemma leB_eq_true {a b : ℕ} : SO9Cert.leB a b = true ↔ a ≤ b := by
  simp [SO9Cert.leB]

private lemma ltB_eq_true {a b : ℕ} : SO9Cert.ltB a b = true ↔ a < b := by
  simp [SO9Cert.ltB]

private lemma eqB_eq_true {a b : ℕ} : SO9Cert.eqB a b = true ↔ a = b := by
  simp [SO9Cert.eqB]

private lemma nmax_eq_max (a b : ℕ) : SO9Cert.nmax a b = max a b := by
  unfold SO9Cert.nmax; split_ifs <;> omega

private lemma nmin_eq_min (a b : ℕ) : SO9Cert.nmin a b = min a b := by
  unfold SO9Cert.nmin; split_ifs <;> omega

private lemma v5_sum_eq (v : SO9Cert.V5) :
    (v.sum : ℝ) = ∑ i : Fin 5, (v.get i.val : ℝ) := by
  simp [SO9Cert.V5.sum, SO9Cert.V5.get, Fin.sum_univ_five]

private lemma v5_get_le_max5 (v : SO9Cert.V5) (i : Fin 5) : v.get i.val ≤ v.max5 := by
  simp only [SO9Cert.V5.max5, nmax_eq_max]
  fin_cases i <;> simp [SO9Cert.V5.get]

private lemma v5_set_get_eq (v : SO9Cert.V5) (i : Fin 5) (x : ℕ) :
    (v.set i.val x).get i.val = x := by
  fin_cases i <;> rfl

private lemma v5_set_get_ne (v : SO9Cert.V5) {i j : Fin 5} (hij : i ≠ j) (x : ℕ) :
    (v.set i.val x).get j.val = v.get j.val := by
  fin_cases i <;> fin_cases j <;> simp_all [SO9Cert.V5.set, SO9Cert.V5.get]

private lemma v5_get_0 (v : SO9Cert.V5) : v.get 0 = v.a0 := rfl
private lemma v5_get_1 (v : SO9Cert.V5) : v.get 1 = v.a1 := rfl
private lemma v5_get_2 (v : SO9Cert.V5) : v.get 2 = v.a2 := rfl
private lemma v5_get_3 (v : SO9Cert.V5) : v.get 3 = v.a3 := rfl
private lemma v5_get_4 (v : SO9Cert.V5) : v.get 4 = v.a4 := rfl

private lemma v5_mk_get (f : ℕ → ℕ) (j : Fin 5) :
    (SO9Cert.V5.mk (f 0) (f 1) (f 2) (f 3) (f 4)).get j.val = f j.val := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

private lemma v5_beq_eq_true (u v : SO9Cert.V5) : SO9Cert.V5.beq u v = true ↔ u = v := by
  cases u; cases v
  simp [SO9Cert.V5.beq, eqB_eq_true, and_assoc]

private lemma memV5_eq_true (v : SO9Cert.V5) (L : List SO9Cert.V5) :
    SO9Cert.memV5 v L = true ↔ v ∈ L := by
  induction L with
  | nil => simp [SO9Cert.memV5]
  | cons x xs ih =>
    simp only [SO9Cert.memV5, List.mem_cons]
    by_cases h : SO9Cert.V5.beq v x = true
    · simp only [h, ↓reduceIte, true_iff]
      exact Or.inl ((v5_beq_eq_true v x).mp h)
    · have hf : SO9Cert.V5.beq v x = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
      have hne : v ≠ x := fun heq => h ((v5_beq_eq_true v x).mpr heq)
      exact ⟨fun hm => Or.inr hm, fun hm => hm.resolve_left hne⟩

private lemma tendsto_fin5_sum {f : Fin 5 → ℕ → ℝ} {L : Fin 5 → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i : Fin 5, f i n) atTop (𝓝 (∑ i : Fin 5, L i)) := by
  simp only [Fin.sum_univ_five]
  exact ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)

private lemma mem_addUniq_self (v : SO9Cert.V5) (acc : List SO9Cert.V5) :
    v ∈ SO9Cert.addUniq v acc := by
  unfold SO9Cert.addUniq
  split_ifs with h
  · exact (memV5_eq_true v acc).mp h
  · exact List.mem_cons_self

private lemma mem_addUniq_of_mem {w v : SO9Cert.V5} {acc : List SO9Cert.V5} (hw : w ∈ acc) :
    w ∈ SO9Cert.addUniq v acc := by
  unfold SO9Cert.addUniq
  split_ifs
  · exact hw
  · exact List.mem_cons_of_mem v hw

private lemma s5Real_symm_entry (i j : Fin 5) : s5Real i j = s5Real j i :=
  congrFun (congrFun s5Real_symm j) i

private lemma s5Mat_conjTranspose : s5Matᴴ = s5Mat := by
  ext i j
  simp only [Matrix.conjTranspose_apply, s5Mat, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, s5Real_symm_entry j i]

private lemma diagonal_map_ofReal (d : Fin 5 → ℝ) :
    (Matrix.diagonal d).map ((↑) : ℝ → ℂ) = Matrix.diagonal fun i => (d i : ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma mat_mul_map_ofReal (A B : Matrix (Fin 5) (Fin 5) ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := by
  ext i j; simp [Matrix.mul_apply]

/-- Symmetric real matrix representation of `ladder5A a v k` as a complex trace `Re Tr((Cᴴ D_a C)^k)`. -/
private lemma ladder5A_eq_complex_trace (a v : Fin 5 → ℝ) (hv : ∀ j, 0 ≤ v j) {k : ℕ} (hk : 1 ≤ k) :
    let C : Matrix (Fin 5) (Fin 5) ℂ :=
      s5Mat * Matrix.diagonal fun j : Fin 5 =>
        ((((v j / w5 j) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ))
    let DaC : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun i : Fin 5 => (a i : ℂ)
    ladder5A a v k = ((Cᴴ * DaC * C) ^ k).trace.re := by
  intro C DaC
  have hS5_h : s5Matᴴ = s5Mat := s5Mat_conjTranspose
  have hCC : C * Cᴴ = s5Mat * Matrix.diagonal (fun j : Fin 5 =>
      ((((v j / w5 j) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))) * s5Mat := by
    simp only [C, Matrix.conjTranspose_mul, hS5_h, Matrix.diagonal_conjTranspose]
    have hD2 : (Matrix.diagonal fun j : Fin 5 => ((((v j / w5 j) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)))
        * (Matrix.diagonal (star fun j : Fin 5 => ((((v j / w5 j) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ))))
        = Matrix.diagonal fun j : Fin 5 => ((((v j / w5 j) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      refine congrArg ((↑) : ℝ → ℂ) ?_
      have hnn : 0 ≤ v j / w5 j := div_nonneg (hv j) (w5_pos j).le
      by_cases hpos : 0 < v j / w5 j
      · rw [← Real.rpow_add hpos]; congr 1; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      · have h0 : v j / w5 j = 0 := le_antisymm (not_lt.mp hpos) hnn
        rw [h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
    rw [Matrix.mul_assoc s5Mat, ← Matrix.mul_assoc (Matrix.diagonal _), hD2, ← Matrix.mul_assoc]
  have hcyc : ((Cᴴ * DaC * C) ^ k).trace = ((DaC * (C * Cᴴ)) ^ k).trace := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsh : ∀ n : ℕ, (Cᴴ * DaC * C) ^ (n + 1) = Cᴴ * ((DaC * (C * Cᴴ)) ^ n * (DaC * C)) := fun n => by
      induction n with
      | zero => simp [Matrix.mul_assoc]
      | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
    rw [hsh m, Matrix.trace_mul_comm Cᴴ]
    congr 1
    calc (DaC * (C * Cᴴ)) ^ m * (DaC * C) * Cᴴ
        = (DaC * (C * Cᴴ)) ^ m * (DaC * (C * Cᴴ)) := by simp only [Matrix.mul_assoc]
      _ = (DaC * (C * Cᴴ)) ^ (m + 1) := (pow_succ _ m).symm
  rw [hcyc, hCC]
  set DaR : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal a
  set DbR : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun j => (v j / w5 j) ^ ((1 : ℝ) / (k : ℝ))
  have hDaC : DaC = DaR.map ((↑) : ℝ → ℂ) := by
    ext i j; by_cases h : i = j <;> simp [DaC, DaR, h]
  have hDbC : (Matrix.diagonal fun j : Fin 5 => ((((v j / w5 j) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)))
      = DbR.map ((↑) : ℝ → ℂ) := by
    ext i j; by_cases h : i = j <;> simp [DbR, h]
  have hmap_mul : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ),
      A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = (A * B).map ((↑) : ℝ → ℂ) := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  have hmap_pow : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : ℕ),
      (A.map ((↑) : ℝ → ℂ)) ^ r = (A ^ r).map ((↑) : ℝ → ℂ) := fun A r => by
    induction r with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ r ih => rw [pow_succ, pow_succ, ih, hmap_mul]
  rw [hDaC, hDbC, s5Mat]
  simp only [← Matrix.mul_assoc, hmap_mul, hmap_pow]
  simp [ladder5A, Matrix.trace, DaR, DbR]

/-- Monotonicity of `ladder5A a v k` in `a ≥ 0`. -/
private theorem ladder5A_mono_a {a a' v : Fin 5 → ℝ} (ha : ∀ i, 0 ≤ a i) (haa' : ∀ i, a i ≤ a' i)
    (hv : ∀ j, 0 ≤ v j) {k : ℕ} (hk : 1 ≤ k) :
    ladder5A a v k ≤ ladder5A a' v k := by
  rw [ladder5A_eq_complex_trace a v hv hk, ladder5A_eq_complex_trace a' v hv hk]
  set C : Matrix (Fin 5) (Fin 5) ℂ :=
    s5Mat * Matrix.diagonal fun j : Fin 5 =>
      ((((v j / w5 j) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ))
  set Da : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun i => (a i : ℂ)
  set Da' : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun i => (a' i : ℂ)
  have hDa : Da.PosSemidef := Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (ha i)
  have hDa' : Da'.PosSemidef := Matrix.PosSemidef.diagonal fun i =>
    Complex.zero_le_real.mpr ((ha i).trans (haa' i))
  have hsub : (Da' - Da).PosSemidef := by
    have hEq : Da' - Da = Matrix.diagonal fun i => ((a' i - a i : ℝ) : ℂ) := by
      ext i j; by_cases h : i = j
      · subst h; simp [Da, Da']
      · simp [Da, Da', h]
    rw [hEq]
    exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (haa' i))
  have hdiff : (Cᴴ * Da' * C - Cᴴ * Da * C).PosSemidef := by
    have hEq : Cᴴ * Da' * C - Cᴴ * Da * C = Cᴴ * (Da' - Da) * C := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hEq]; exact hsub.conjTranspose_mul_mul_same C
  exact trace_pow_mono (hDa.conjTranspose_mul_mul_same C) (hDa'.conjTranspose_mul_mul_same C) hdiff hk

/-- Convexity of `ladder5A a v k` in `a ≥ 0` (via Schatten-`k` Minkowski inequality `trace_pow_add_le`). -/
private theorem ladder5A_convex_a {a₁ a₂ v : Fin 5 → ℝ} (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ i, 0 ≤ a₂ i)
    (hv : ∀ j, 0 ≤ v j) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ladder5A (fun i => (1 - s) * a₁ i + s * a₂ i) v k
      ≤ (1 - s) * ladder5A a₁ v k + s * ladder5A a₂ v k := by
  rw [ladder5A_eq_complex_trace _ v hv hk, ladder5A_eq_complex_trace a₁ v hv hk,
    ladder5A_eq_complex_trace a₂ v hv hk]
  set C : Matrix (Fin 5) (Fin 5) ℂ :=
    s5Mat * Matrix.diagonal fun j : Fin 5 =>
      ((((v j / w5 j) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ))
  set M₁ : Matrix (Fin 5) (Fin 5) ℂ := Cᴴ * (Matrix.diagonal fun i => (a₁ i : ℂ)) * C
  set M₂ : Matrix (Fin 5) (Fin 5) ℂ := Cᴴ * (Matrix.diagonal fun i => (a₂ i : ℂ)) * C
  have hM₁ : M₁.PosSemidef := (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (ha₁ i)).conjTranspose_mul_mul_same C
  have hM₂ : M₂.PosSemidef := (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (ha₂ i)).conjTranspose_mul_mul_same C
  have hMs : Cᴴ * (Matrix.diagonal fun i => (((1 - s) * a₁ i + s * a₂ i : ℝ) : ℂ)) * C
      = ((1 - s : ℝ) : ℂ) • M₁ + ((s : ℝ) : ℂ) • M₂ := by
    have hD : (Matrix.diagonal fun i : Fin 5 => (((1 - s) * a₁ i + s * a₂ i : ℝ) : ℂ))
        = ((1 - s : ℝ) : ℂ) • (Matrix.diagonal fun i => (a₁ i : ℂ))
          + ((s : ℝ) : ℂ) • (Matrix.diagonal fun i => (a₂ i : ℂ)) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [hMs]
  have hA1 : (((1 - s : ℝ) : ℂ) • M₁).PosSemidef := by
    have h : (((1 - s : ℝ) : ℂ) • M₁) = (1 - s) • M₁ := by ext i j; simp [Complex.real_smul]
    rw [h]; exact hM₁.smul (by linarith)
  have hA2 : (((s : ℝ) : ℂ) • M₂).PosSemidef := by
    have h : (((s : ℝ) : ℂ) • M₂) = s • M₂ := by ext i j; simp [Complex.real_smul]
    rw [h]; exact hM₂.smul hs0
  have hmink := trace_pow_add_le hA1 hA2 hk
  have hscale : ∀ (c : ℝ) (M : Matrix (Fin 5) (Fin 5) ℂ), 0 ≤ c → M.PosSemidef →
      ((((((c : ℝ) : ℂ) • M) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)))
        = c * (((M ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))) := fun c M hc hM => by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnn : 0 ≤ (M ^ k).trace.re := by
      have htr : (M ^ k).trace = ∑ i : Fin 5, (((hM.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
        rw [← matPow_natCast hM k hk, matPow, trace_cfc hM.1]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hp : 0 < hM.1.eigenvalues i
        · simp only [hp, ↓reduceIte, Real.rpow_natCast, Complex.ofReal_pow]
        · have h0 : hM.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg i)
          simp only [h0, lt_irrefl, ↓reduceIte, zero_pow (by omega : k ≠ 0), Complex.ofReal_zero]
      rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ => pow_nonneg (hM.eigenvalues_nonneg i) k
    rw [Real.mul_rpow (pow_nonneg hc k) hnn, ← Real.rpow_natCast, ← Real.rpow_mul hc,
      mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
  rw [hscale (1 - s) M₁ (by linarith) hM₁, hscale s M₂ hs0 hM₂] at hmink
  have htr_nn : ∀ (M : Matrix (Fin 5) (Fin 5) ℂ), M.PosSemidef → 0 ≤ (M ^ k).trace.re := fun M hM => by
    have htr : (M ^ k).trace = ∑ i : Fin 5, (((hM.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
      rw [← matPow_natCast hM k hk, matPow, trace_cfc hM.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp : 0 < hM.1.eigenvalues i
      · simp [hp]
      · have h0 : hM.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg i)
        simp [h0, zero_pow (by omega : k ≠ 0)]
    rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => pow_nonneg (hM.eigenvalues_nonneg i) k
  set t1 : ℝ := ((M₁ ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
  set t2 : ℝ := ((M₂ ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
  have ht1 : 0 ≤ t1 := Real.rpow_nonneg (htr_nn M₁ hM₁) _
  have ht2 : 0 ≤ t2 := Real.rpow_nonneg (htr_nn M₂ hM₂) _
  have hsum_nn := htr_nn _ (hA1.add hA2)
  have hpow1 : (((((1 - s : ℝ) : ℂ) • M₁ + ((s : ℝ) : ℂ) • M₂) ^ k).trace.re)
      ≤ ((1 - s) * t1 + s * t2) ^ k := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hsum_nn _) hmink k
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn,
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hp
  have hconv := (convexOn_pow k).2 (Set.mem_Ici.mpr ht1) (Set.mem_Ici.mpr ht2)
    (by linarith : 0 ≤ 1 - s) hs0 (by ring)
  simp only [smul_eq_mul] at hconv
  have ht1k : t1 ^ k = (M₁ ^ k).trace.re := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (htr_nn M₁ hM₁),
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
  have ht2k : t2 ^ k = (M₂ ^ k).trace.re := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (htr_nn M₂ hM₂),
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
  rw [ht1k, ht2k] at hconv
  exact hpow1.trans hconv

/-- **Carlen–Lieb tangent upper bound on `ladder5A a v k`:**
Given `a ≥ 0`, `b > 0`, `k ≥ 1`, let `M₀ = s5Real * diag(a) * s5Real`, `B₀ = diag(b)`,
`D_j = ((M₀ * B₀)^{k-1} * M₀) j j`, `val = ∑_j b_j * D_j > 0`, and `S_v = ∑_j w₅ j * b_j^k`.
Then for every `v ≥ 0` on `Fin 5`:
`ladder5A a v k ≤ ((k - 1) * val + ∑_j (S_v * D_j / (w₅ j * b_j^{k-1})) * v_j)^k / (k^k * val^{k-1} * S_v)`. -/
private theorem ladder5A_le_carlen_lieb_tangent (a b v : Fin 5 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j) (hv : ∀ j, 0 ≤ v j) {k : ℕ} (hk : 1 ≤ k)
    (hval_pos : 0 < ∑ j : Fin 5,
      b j * (((s5Real * Matrix.diagonal a * s5Real * Matrix.diagonal b) ^ (k - 1)
        * (s5Real * Matrix.diagonal a * s5Real)) j j)) :
    let M0 : Matrix (Fin 5) (Fin 5) ℝ := s5Real * Matrix.diagonal a * s5Real
    let B0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal b
    let D : Fin 5 → ℝ := fun j => (((M0 * B0) ^ (k - 1) * M0) j j)
    let val : ℝ := ∑ j : Fin 5, b j * D j
    let Sv : ℝ := ∑ j : Fin 5, w5 j * b j ^ k
    ladder5A a v k
      ≤ (((k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * v j) ^ k)
        / ((k : ℝ) ^ k * val ^ (k - 1) * Sv) := by
  intro M0 B0 D val Sv
  have hSv_pos : 0 < Sv := Finset.sum_pos (fun j _ => mul_pos (w5_pos j) (pow_pos (hb j) k)) Finset.univ_nonempty
  have hD_nn : ∀ j : Fin 5, 0 ≤ D j := fun j => by
    -- D_j = ((M0 * B0)^{k-1} * M0) j j ≥ 0 because B0^{1/2} M0 B0^{1/2} is PSD
    set B0h : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun l => Real.sqrt (b l)
    set B0hi : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun l => (Real.sqrt (b l))⁻¹
    have hB0h_sq : B0h * B0h = B0 := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; exact Real.mul_self_sqrt (hb l).le
    have hB0hi_mul : B0hi * B0h = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hb i)).ne']
      · simp [h]
    have hB0h_mul : B0h * B0hi = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb i)).ne']
      · simp [h]
    have hpow_sand : ∀ n : ℕ, (M0 * B0) ^ n * M0 = B0hi * ((B0h * M0 * B0h) ^ (n + 1)) * B0hi := fun n => by
      induction n with
      | zero =>
        simp only [pow_zero, Matrix.one_mul, Nat.zero_add, pow_one]
        calc M0 = (B0hi * B0h) * M0 * (B0h * B0hi) := by rw [hB0hi_mul, hB0h_mul, Matrix.one_mul, Matrix.mul_one]
          _ = B0hi * (B0h * M0 * B0h) * B0hi := by simp only [Matrix.mul_assoc]
      | succ n ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, pow_succ]
        calc (M0 * B0) * (B0hi * (B0h * M0 * B0h) ^ (n + 1) * B0hi)
            = (B0hi * B0h) * M0 * (B0h * B0h) * B0hi * (B0h * M0 * B0h) ^ (n + 1) * B0hi := by
              rw [hB0hi_mul, Matrix.one_mul, hB0h_sq]; simp only [Matrix.mul_assoc]
          _ = B0hi * (B0h * M0 * B0h) * (B0h * B0hi) * (B0h * M0 * B0h) ^ (n + 1) * B0hi := by
              simp only [Matrix.mul_assoc]
          _ = B0hi * ((B0h * M0 * B0h) * (B0h * M0 * B0h) ^ (n + 1)) * B0hi := by
              rw [hB0h_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = B0hi * ((B0h * M0 * B0h) ^ (n + 1) * (B0h * M0 * B0h)) * B0hi := by
              rw [← pow_succ', pow_succ]
    have hS5_h : s5Matᴴ = s5Mat := s5Mat_conjTranspose
    have hM0C : (M0.map ((↑) : ℝ → ℂ)).PosSemidef := by
      have hEq : M0.map ((↑) : ℝ → ℂ) = s5Matᴴ * (Matrix.diagonal fun i => (a i : ℂ)) * s5Mat := by
        rw [hS5_h, show M0 = s5Real * Matrix.diagonal a * s5Real from rfl,
          mat_mul_map_ofReal, mat_mul_map_ofReal, diagonal_map_ofReal]; rfl
      rw [hEq]
      exact (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (ha i)).conjTranspose_mul_mul_same s5Mat
    have hB0hC : (B0h.map ((↑) : ℝ → ℂ))ᴴ = B0h.map ((↑) : ℝ → ℂ) := by
      ext i l
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, B0h, Complex.star_def, Complex.conj_ofReal]
      by_cases h : i = l
      · subst h; simp
      · simp [h, Ne.symm h]
    have hG_psd : ((B0h * M0 * B0h).map ((↑) : ℝ → ℂ)).PosSemidef := by
      have hEq : (B0h * M0 * B0h).map ((↑) : ℝ → ℂ)
          = (B0h.map ((↑) : ℝ → ℂ))ᴴ * (M0.map ((↑) : ℝ → ℂ)) * (B0h.map ((↑) : ℝ → ℂ)) := by
        rw [hB0hC]; ext i l; simp [Matrix.mul_apply]
      rw [hEq]; exact hM0C.conjTranspose_mul_mul_same _
    have hGk_psd : (((B0h * M0 * B0h) ^ k).map ((↑) : ℝ → ℂ)).PosSemidef := by
      have hmap_pow : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : ℕ),
          (A ^ r).map ((↑) : ℝ → ℂ) = (A.map ((↑) : ℝ → ℂ)) ^ r := fun A r => by
        induction r with
        | zero => ext i l; by_cases h : i = l <;> simp [h]
        | succ r ih => rw [pow_succ, pow_succ, ← ih]; ext i l; simp [Matrix.mul_apply]
      rw [hmap_pow, ← matPow_natCast hG_psd k hk]
      exact matPow_posSemidef hG_psd (k : ℝ)
    have hdiag_nn : 0 ≤ (((B0h * M0 * B0h) ^ k) j j) := by
      have hd := hGk_psd.diag_nonneg (i := j)
      simpa using Complex.zero_le_real.mp hd
    have hD_eq : D j = (Real.sqrt (b j))⁻¹ * (((B0h * M0 * B0h) ^ k) j j) * (Real.sqrt (b j))⁻¹ := by
      dsimp only [D]
      rw [hpow_sand (k - 1), Nat.sub_add_cancel hk]
      simp [B0hi, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hD_eq]
    exact mul_nonneg (mul_nonneg (by positivity) hdiag_nn) (by positivity)
  -- First prove the bound for strictly positive w : Fin 5 → ℝ via Carlen-Lieb concavity + derivative at s = 0
  have hpos_case : ∀ w : Fin 5 → ℝ, (∀ j, 0 < w j) →
      ladder5A a w k
        ≤ (((k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * w j) ^ k)
          / ((k : ℝ) ^ k * val ^ (k - 1) * Sv) := by
    intro w hw
    let v0 : Fin 5 → ℝ := fun j => w5 j * b j ^ k / Sv
    have hv0_pos : ∀ j, 0 < v0 j := fun j => div_pos (mul_pos (w5_pos j) (pow_pos (hb j) k)) hSv_pos
    let x : ℝ → Fin 5 → ℝ := fun s j => (1 - s) * v0 j + s * w j
    have hx_pos : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ j, 0 < x s j := fun hs0 hs1 j => by
      dsimp only [x]
      rcases eq_or_lt_of_le hs0 with rfl | hsp
      · simpa using hv0_pos j
      · rcases eq_or_lt_of_le hs1 with rfl | hsl
        · simpa using hw j
        · exact add_pos (mul_pos (by linarith) (hv0_pos j)) (mul_pos hsp (hw j))
    let g : ℝ → ℝ := fun s => ladder5A a (x s) k
    -- Identify g s = Re Tr((Cᴴ * X(s)^{1/k} * C)^k) with C = s5Mat * Da^{1/2} and X(s) = diag(x s j / w5 j)
    set C : Matrix (Fin 5) (Fin 5) ℂ :=
      s5Mat * Matrix.diagonal fun i : Fin 5 => ((Real.sqrt (a i) : ℝ) : ℂ)
    have hS5_h : s5Matᴴ = s5Mat := s5Mat_conjTranspose
    have hCC : C * Cᴴ = M0.map ((↑) : ℝ → ℂ) := by
      have hD2 : (Matrix.diagonal fun i : Fin 5 => ((Real.sqrt (a i) : ℝ) : ℂ))
          * (Matrix.diagonal (star fun i : Fin 5 => ((Real.sqrt (a i) : ℝ) : ℂ)))
          = Matrix.diagonal fun i : Fin 5 => (a i : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (ha i)]
      have h1 : C * Cᴴ = s5Mat * (Matrix.diagonal fun i : Fin 5 => (a i : ℂ)) * s5Mat := by
        simp only [C, Matrix.conjTranspose_mul, hS5_h, Matrix.diagonal_conjTranspose]
        rw [Matrix.mul_assoc s5Mat, ← Matrix.mul_assoc (Matrix.diagonal _), hD2, ← Matrix.mul_assoc]
      rw [h1, show M0 = s5Real * Matrix.diagonal a * s5Real from rfl,
        mat_mul_map_ofReal, mat_mul_map_ofReal, diagonal_map_ofReal]; rfl
    have hg_eq_cl : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
        let Xs : Matrix (Fin 5) (Fin 5) ℂ :=
          Matrix.diagonal fun j : Fin 5 => ((x s j / w5 j : ℝ) : ℂ)
        g s = ((Cᴴ * matPow Xs ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := fun {s} hs0 hs1 => by
      intro Xs
      have hXs_pow : matPow Xs ((1 : ℝ) / (k : ℝ))
          = Matrix.diagonal fun j : Fin 5 => ((((x s j / w5 j) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
        rw [show Xs = _ from rfl, matPow_diagonal_ofReal]
        congr 1; funext j; simp [div_pos (hx_pos hs0 hs1 j) (w5_pos j)]
      rw [hXs_pow]
      set DbC : Matrix (Fin 5) (Fin 5) ℂ :=
        Matrix.diagonal fun j : Fin 5 => ((((x s j / w5 j) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
      have hcyc : ((Cᴴ * DbC * C) ^ k).trace = ((DbC * (C * Cᴴ)) ^ k).trace := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hsh : ∀ n : ℕ, (Cᴴ * DbC * C) ^ (n + 1) = Cᴴ * ((DbC * (C * Cᴴ)) ^ n * (DbC * C)) := fun n => by
          induction n with
          | zero => simp [Matrix.mul_assoc]
          | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
        rw [hsh m, Matrix.trace_mul_comm Cᴴ]
        congr 1
        calc (DbC * (C * Cᴴ)) ^ m * (DbC * C) * Cᴴ
            = (DbC * (C * Cᴴ)) ^ m * (DbC * (C * Cᴴ)) := by simp only [Matrix.mul_assoc]
          _ = (DbC * (C * Cᴴ)) ^ (m + 1) := (pow_succ _ m).symm
      rw [hcyc, hCC]
      set DbR : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal fun j => (x s j / w5 j) ^ ((1 : ℝ) / (k : ℝ))
      have hDbC : DbC = DbR.map ((↑) : ℝ → ℂ) := by
        ext i j; by_cases h : i = j <;> simp [DbC, DbR, h]
      have hmap_mul : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ),
          A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = (A * B).map ((↑) : ℝ → ℂ) := fun A B => by
        ext i j; simp [Matrix.mul_apply]
      have hmap_pow : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (r : ℕ),
          (A.map ((↑) : ℝ → ℂ)) ^ r = (A ^ r).map ((↑) : ℝ → ℂ) := fun A r => by
        induction r with
        | zero => ext i j; by_cases h : i = j <;> simp [h]
        | succ r ih => rw [pow_succ, pow_succ, ih, hmap_mul]
      rw [hDbC, hmap_mul, hmap_pow]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.re_sum, Complex.ofReal_re]
      -- Show ((DbR * M0)^k).trace = ((Da * s5Real * DbR * s5Real)^k).trace = g s
      have htr_real : ((DbR * M0) ^ k).trace = g s := by
        simp only [g, ladder5A, M0]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hS2 : s5Real * s5Real = 1 := s5Real_mul_self
        have hcyc2 : ∀ (A B : Matrix (Fin 5) (Fin 5) ℝ),
            ((A * B) ^ (m + 1)).trace = ((B * A) ^ (m + 1)).trace := fun A B => by
          have hs : ∀ n : ℕ, (A * B) ^ (n + 1) = A * (B * A) ^ n * B := fun n => by
            induction n with
            | zero => simp
            | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
          rw [hs m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
        have hconj : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (n : ℕ),
            (s5Real * A * s5Real) ^ n = s5Real * A ^ n * s5Real := fun A n => by
          induction n with
          | zero => simp [hS2]
          | succ n ih =>
            rw [pow_succ, ih, pow_succ]
            calc s5Real * A ^ n * s5Real * (s5Real * A * s5Real)
                = s5Real * A ^ n * (s5Real * s5Real) * A * s5Real := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        calc ((DbR * (s5Real * Matrix.diagonal a * s5Real)) ^ (m + 1)).trace
            = (((s5Real * Matrix.diagonal a * s5Real) * DbR) ^ (m + 1)).trace := hcyc2 _ _
          _ = ((s5Real * (Matrix.diagonal a * s5Real * DbR * s5Real) * s5Real) ^ (m + 1)).trace := by
              congr 2; simp only [Matrix.mul_assoc, hS2, Matrix.mul_one]
          _ = ((Matrix.diagonal a * s5Real * DbR * s5Real) ^ (m + 1)).trace := by
              rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS2, Matrix.one_mul]
      exact htr_real.symm
    -- Concavity of φ(s) = (g s)^(1/k) on [0, 1] from carlen_lieb_concavity!
    let φ : ℝ → ℝ := fun s => (g s) ^ ((1 : ℝ) / (k : ℝ))
    have hφ_secant : ∀ {s : ℝ}, 0 < s → s ≤ 1 → φ 1 ≤ φ 0 + (φ s - φ 0) / s := by
      intro s hs0 hs1
      set X0 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun j => ((v0 j / w5 j : ℝ) : ℂ)
      set X1 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun j => ((w j / w5 j : ℝ) : ℂ)
      have hX0 : X0.PosDef := Matrix.PosDef.diagonal fun j => Complex.zero_lt_real.mpr (div_pos (hv0_pos j) (w5_pos j))
      have hX1 : X1.PosDef := Matrix.PosDef.diagonal fun j => Complex.zero_lt_real.mpr (div_pos (hw j) (w5_pos j))
      have hcl := carlen_lieb_concavity hX0 hX1 C hk hs0.le hs1
      have hcomb : ((1 - s : ℝ) : ℂ) • X0 + ((s : ℝ) : ℂ) • X1
          = Matrix.diagonal fun j => ((x s j / w5 j : ℝ) : ℂ) := by
        ext i j; by_cases h : i = j
        · subst h; simp only [X0, X1, x, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          exact congrArg ((↑) : ℝ → ℂ) (by ring)
        · simp [X0, X1, h]
      rw [hcomb] at hcl
      have hX0_eq : (Matrix.diagonal fun j : Fin 5 => ((x 0 j / w5 j : ℝ) : ℂ)) = X0 := by
        congr 1; funext j; simp only [x, sub_zero, one_mul, zero_mul, add_zero]
      have hX1_eq : (Matrix.diagonal fun j : Fin 5 => ((x 1 j / w5 j : ℝ) : ℂ)) = X1 := by
        congr 1; funext j; simp only [x, sub_self, zero_mul, one_mul, zero_add]
      have hg0 : g 0 = ((Cᴴ * matPow X0 ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
        have h := hg_eq_cl (le_refl 0) zero_le_one
        dsimp only at h
        rwa [hX0_eq] at h
      have hg1 : g 1 = ((Cᴴ * matPow X1 ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
        have h := hg_eq_cl zero_le_one (le_refl 1)
        dsimp only at h
        rwa [hX1_eq] at h
      have hgs : g s = ((Cᴴ * matPow (Matrix.diagonal fun j => ((x s j / w5 j : ℝ) : ℂ)) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re :=
        hg_eq_cl hs0.le hs1
      rw [← hg0, ← hg1, ← hgs] at hcl
      have hdiff : s * (φ 1 - φ 0) ≤ φ s - φ 0 := by dsimp only [φ]; linarith
      have hdiv := (le_div_iff₀ hs0).mpr (by linarith : (φ 1 - φ 0) * s ≤ φ s - φ 0)
      linarith
    -- Compute g 0 = val / Sv and HasDerivAt g g' 0
    have hg_mat : ∀ s : ℝ, g s = ((M0 * Matrix.diagonal fun j : Fin 5 => (x s j / w5 j) ^ ((1 : ℝ) / (k : ℝ))) ^ k).trace := by
      intro s
      simp only [g, ladder5A, M0]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hS2 : s5Real * s5Real = 1 := s5Real_mul_self
      have hconj : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (n : ℕ),
          (s5Real * A * s5Real) ^ n = s5Real * A ^ n * s5Real := fun A n => by
        induction n with
        | zero => simp [hS2]
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          calc s5Real * A ^ n * s5Real * (s5Real * A * s5Real)
              = s5Real * A ^ n * (s5Real * s5Real) * A * s5Real := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      set DbR := Matrix.diagonal fun j : Fin 5 => (x s j / w5 j) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
      calc ((Matrix.diagonal a * s5Real * DbR * s5Real) ^ (m + 1)).trace
          = ((s5Real * (Matrix.diagonal a * s5Real * DbR * s5Real) * s5Real) ^ (m + 1)).trace := by
            rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS2, Matrix.one_mul]
        _ = ((s5Real * Matrix.diagonal a * s5Real * DbR) ^ (m + 1)).trace := by
            congr 2; simp only [Matrix.mul_assoc, hS2, Matrix.mul_one]
    have hD0_eq : (Matrix.diagonal fun j : Fin 5 => (x 0 j / w5 j) ^ ((1 : ℝ) / (k : ℝ)))
        = (Sv ^ (-(1 : ℝ) / (k : ℝ))) • B0 := by
      ext i j; by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, B0, x, sub_zero,
          one_mul, zero_mul, add_zero, v0]
        have hdiv : w5 i * b i ^ k / Sv / w5 i = b i ^ k / Sv := by
          field_simp [(w5_pos i).ne', hSv_pos.ne']
        rw [hdiv, Real.div_rpow (pow_nonneg (hb i).le k) hSv_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (hb i).le, mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one,
          div_eq_inv_mul, ← Real.rpow_neg hSv_pos.le]
        congr 2; ring
      · simp [B0, h]
    have hg0_eq : g 0 = val / Sv := by
      rw [hg_mat 0, hD0_eq, Matrix.mul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul]
      have hSv_pow : (Sv ^ (-(1 : ℝ) / (k : ℝ))) ^ k = Sv⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSv_pos.le,
          show -(1 : ℝ) / (k : ℝ) * (k : ℝ) = -1 by field_simp [(by positivity : (k : ℝ) ≠ 0)],
          Real.rpow_neg_one]
      have htr_val : ((M0 * B0) ^ k).trace = val := by
        have hk1 : (M0 * B0) ^ k = (M0 * B0) ^ (k - 1) * (M0 * B0) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [hk1, ← Matrix.mul_assoc]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, B0, val, D]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hSv_pow, htr_val, div_eq_inv_mul]
    have hg0_pos : 0 < g 0 := by rw [hg0_eq]; exact div_pos hval_pos hSv_pos
    -- Derivative of D(s) at s = 0
    let D'0_diag : Fin 5 → ℝ := fun j =>
      ((1 : ℝ) / (k : ℝ)) * (Sv ^ (1 - 1 / (k : ℝ))) * (w j - v0 j) / (w5 j * b j ^ (k - 1))
    let D'0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal D'0_diag
    have hD_deriv : ∀ j : Fin 5,
        HasDerivAt (fun s : ℝ => (x s j / w5 j) ^ ((1 : ℝ) / (k : ℝ))) (D'0_diag j) 0 := fun j => by
      have hx_lin : HasDerivAt (fun s : ℝ => x s j / w5 j) ((w j - v0 j) / w5 j) 0 := by
        have h1 : (fun s : ℝ => x s j / w5 j) = fun s => v0 j / w5 j + s * ((w j - v0 j) / w5 j) := by
          funext s; simp only [x]; ring
        rw [h1]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((w j - v0 j) / w5 j)).const_add (v0 j / w5 j)
      have hbase_pos : 0 < x 0 j / w5 j := div_pos (hx_pos (le_refl 0) zero_le_one j) (w5_pos j)
      have hpow := HasDerivAt.rpow_const hx_lin (p := (1 : ℝ) / (k : ℝ)) (Or.inl hbase_pos.ne')
      convert hpow using 1
      have hbase_eq : x 0 j / w5 j = b j ^ k / Sv := by
        simp only [x, sub_zero, one_mul, zero_mul, add_zero, v0]
        field_simp [(w5_pos j).ne', hSv_pos.ne']
      rw [hbase_eq, Real.div_rpow (pow_nonneg (hb j).le k) hSv_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul (hb j).le]
      have hexp1 : (k : ℝ) * ((1 : ℝ) / (k : ℝ) - 1) = -((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      have hexp2 : (1 : ℝ) / (k : ℝ) - 1 = -(1 - 1 / (k : ℝ)) := by ring
      rw [hexp1, Real.rpow_neg (hb j).le, Real.rpow_natCast, hexp2, Real.rpow_neg hSv_pos.le]
      dsimp only [D'0_diag]
      field_simp [(hb j).ne', (w5_pos j).ne', hSv_pos.ne', (by positivity : (k : ℝ) ≠ 0)]
    have hMD_deriv : ∀ i j : Fin 5,
        HasDerivAt (fun s : ℝ => (M0 * Matrix.diagonal fun l => (x s l / w5 l) ^ ((1 : ℝ) / (k : ℝ))) i j)
          ((M0 * D'0) i j) 0 := fun i j => by
      simp only [Matrix.mul_diagonal, D'0]
      exact (hD_deriv j).const_mul (M0 i j)
    let As : ℝ → Matrix (Fin 5) (Fin 5) ℝ :=
      fun s => M0 * Matrix.diagonal fun l => (x s l / w5 l) ^ ((1 : ℝ) / (k : ℝ))
    have hAs_pow_deriv : ∀ (n : ℕ) (i j : Fin 5),
        HasDerivAt (fun s => (As s ^ n) i j)
          (∑ r ∈ Finset.range n, (As 0 ^ r * (M0 * D'0) * As 0 ^ (n - 1 - r)) i j) 0 := by
      intro n
      induction n with
      | zero =>
        intro i j
        simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
        exact hasDerivAt_const 0 ((1 : Matrix (Fin 5) (Fin 5) ℝ) i j)
      | succ n ih =>
        intro i j
        have heq : (fun s => (As s ^ (n + 1)) i j)
            = fun s => ∑ l : Fin 5, (As s ^ n) i l * As s l j := by
          funext s; rw [pow_succ, Matrix.mul_apply]
        rw [heq]
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (ih i l).mul (hMD_deriv l j)
        convert hsum using 1
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
        have h1 : (∑ l : Fin 5,
              ((∑ r ∈ Finset.range n, (As 0 ^ r * (M0 * D'0) * As 0 ^ (n - 1 - r)) i l) * As 0 l j
                + (As 0 ^ n) i l * (M0 * D'0) l j))
            = (∑ r ∈ Finset.range n, (As 0 ^ r * (M0 * D'0) * As 0 ^ (n - r)) i j)
              + (As 0 ^ n * (M0 * D'0)) i j := by
          rw [Finset.sum_add_distrib]
          congr 1
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrn : r < n := Finset.mem_range.mp hr
            have hpow_sub : n - r = (n - 1 - r) + 1 := by omega
            rw [hpow_sub, pow_succ, ← Matrix.mul_assoc (As 0 ^ r * (M0 * D'0)), Matrix.mul_apply]
        exact h1.symm
    have hg_deriv : HasDerivAt g
        (∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * (w j - v0 j)) 0 := by
      have hg_sum : g = fun s => ∑ i : Fin 5, (As s ^ k) i i := by
        funext s; exact hg_mat s
      rw [hg_sum]
      have htr_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hAs_pow_deriv k i i
      convert htr_deriv using 1
      rw [Finset.sum_comm]
      have hterm_cyc : ∀ r ∈ Finset.range k,
          (∑ i : Fin 5, (As 0 ^ r * (M0 * D'0) * As 0 ^ (k - 1 - r)) i i)
          = (As 0 ^ (k - 1) * (M0 * D'0)).trace := fun r hr => by
        have hrk : r < k := Finset.mem_range.mp hr
        change (As 0 ^ r * (M0 * D'0) * As 0 ^ (k - 1 - r)).trace = _
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
          show k - 1 - r + r = k - 1 by omega]
      rw [Finset.sum_congr rfl hterm_cyc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hAs0 : As 0 = (Sv ^ (-(1 : ℝ) / (k : ℝ))) • (M0 * B0) := by
        dsimp only [As]; rw [hD0_eq, Matrix.mul_smul]
      rw [hAs0, smul_pow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, D'0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [D, D'0_diag]
      have hSv_cancel : (Sv ^ (-(1 : ℝ) / (k : ℝ))) ^ (k - 1) * Sv ^ (1 - 1 / (k : ℝ)) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSv_pos.le, ← Real.rpow_add hSv_pos]
        have h0 : -(1 : ℝ) / (k : ℝ) * ((k - 1 : ℕ) : ℝ) + (1 - 1 / (k : ℝ)) = 0 := by
          rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
        rw [h0, Real.rpow_zero]
      symm
      calc (k : ℝ) * ((Sv ^ (-(1 : ℝ) / (k : ℝ))) ^ (k - 1) *
              (((M0 * B0) ^ (k - 1) * M0) j j *
                (1 / (k : ℝ) * Sv ^ (1 - 1 / (k : ℝ)) * (w j - v0 j) / (w5 j * b j ^ (k - 1)))))
          = ((k : ℝ) * (1 / (k : ℝ)))
              * ((Sv ^ (-(1 : ℝ) / (k : ℝ))) ^ (k - 1) * Sv ^ (1 - 1 / (k : ℝ)))
              * ((((M0 * B0) ^ (k - 1) * M0) j j / (w5 j * b j ^ (k - 1))) * (w j - v0 j)) := by ring
        _ = _ := by rw [mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), hSv_cancel, one_mul, one_mul]
    -- Chain rule on φ(s) = (g s)^(1/k) at s = 0
    have hφ_deriv : HasDerivAt φ
        (((1 : ℝ) / (k : ℝ)) * (g 0) ^ ((1 : ℝ) / (k : ℝ) - 1)
          * ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * (w j - v0 j)) 0 := by
      have h := HasDerivAt.rpow_const hg_deriv (p := (1 : ℝ) / (k : ℝ)) (Or.inl hg0_pos.ne')
      convert h using 1; ring
    -- Pass to limit s → 0⁺ in hφ_secant to get φ 1 ≤ φ 0 + φ'(0)
    have htend : Tendsto (fun n : ℕ => φ 0 + (φ ((n + 1 : ℕ) : ℝ)⁻¹ - φ 0) / ((n + 1 : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (φ 0 + ((1 : ℝ) / (k : ℝ)) * (g 0) ^ ((1 : ℝ) / (k : ℝ) - 1)
          * ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * (w j - v0 j))) := by
      have hslope := hφ_deriv.tendsto_slope_zero_right
      have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          (Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity))
      have hcomp := hslope.comp hinv
      simpa only [Function.comp_def, smul_eq_mul, inv_mul_eq_div, div_eq_mul_inv, inv_inv, zero_add] using
        (tendsto_const_nhds (x := φ 0)).add hcomp
    have hφ1_le : φ 1 ≤ φ 0 + ((1 : ℝ) / (k : ℝ)) * (g 0) ^ ((1 : ℝ) / (k : ℝ) - 1)
        * ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * (w j - v0 j) := by
      refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hs0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hs1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      exact hφ_secant hs0 hs1
    -- Simplify the tangent RHS and raise both sides to the k-th power
    have hv0_sum : ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * v0 j = val / Sv := by
      simp only [val, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hbk : b j ^ k = b j * b j ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      dsimp only [v0]
      rw [hbk]
      field_simp [(w5_pos j).ne', (pow_pos (hb j) (k - 1)).ne', hSv_pos.ne']
    have hdiff_sum : ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * (w j - v0 j)
        = (∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * w j) - val / Sv := by
      rw [← hv0_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hrhs_simpl : φ 0 + ((1 : ℝ) / (k : ℝ)) * (g 0) ^ ((1 : ℝ) / (k : ℝ) - 1)
          * ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * (w j - v0 j)
        = (g 0) ^ ((1 : ℝ) / (k : ℝ) - 1)
          * (((k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * w j)
            / ((k : ℝ) * Sv)) := by
      have hφ0_fac : φ 0 = (g 0) ^ ((1 : ℝ) / (k : ℝ) - 1) * g 0 := by
        dsimp only [φ]
        rw [← Real.rpow_add_one hg0_pos.ne']
        congr 1; ring
      have hsum_Sv : ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * w j
          = Sv * ∑ j : Fin 5, (D j / (w5 j * b j ^ (k - 1))) * w j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hφ0_fac, hdiff_sum, hsum_Sv, hg0_eq]
      field_simp [(by positivity : (k : ℝ) ≠ 0), hSv_pos.ne']
      ring
    rw [hrhs_simpl] at hφ1_le
    have hg1_nn : 0 ≤ g 1 := by
      have h1 := hg_eq_cl zero_le_one (le_refl 1)
      rw [h1]
      set X1 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun j => ((x 1 j / w5 j : ℝ) : ℂ)
      have hM : (Cᴴ * matPow X1 ((1 : ℝ) / (k : ℝ)) * C).PosSemidef :=
        (matPow_posSemidef (Matrix.PosSemidef.diagonal fun j =>
          Complex.zero_le_real.mpr (div_pos (hx_pos zero_le_one (le_refl 1) j) (w5_pos j)).le) _).conjTranspose_mul_mul_same C
      have htr : ((Cᴴ * matPow X1 ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace
          = ∑ i : Fin 5, (((hM.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
        rw [← matPow_natCast hM k hk, matPow, trace_cfc hM.1]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hp : 0 < hM.1.eigenvalues i
        · simp only [hp, ↓reduceIte, Real.rpow_natCast, Complex.ofReal_pow]
        · have h0 : hM.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg i)
          simp only [h0, lt_irrefl, ↓reduceIte, zero_pow (by omega : k ≠ 0), Complex.ofReal_zero]
      rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ => pow_nonneg (hM.eigenvalues_nonneg i) k
    have hφ1_nn : 0 ≤ φ 1 := Real.rpow_nonneg hg1_nn _
    have hpow_le := pow_le_pow_left₀ hφ1_nn hφ1_le k
    have hlhs_pow : (φ 1) ^ k = ladder5A a w k := by
      dsimp only [φ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg1_nn,
        one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
      simp [g, x]
    rw [hlhs_pow, mul_pow, div_pow, mul_pow] at hpow_le
    have hg0_pow : ((g 0) ^ ((1 : ℝ) / (k : ℝ) - 1)) ^ k = Sv ^ (k - 1) / val ^ (k - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg0_pos.le,
        show ((1 : ℝ) / (k : ℝ) - 1) * (k : ℝ) = -((k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring,
        Real.rpow_neg hg0_pos.le, Real.rpow_natCast, hg0_eq, div_pow, inv_div]
    rw [hg0_pow] at hpow_le
    refine hpow_le.trans_eq ?_
    have hSvk : Sv ^ k = Sv ^ (k - 1) * Sv := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hSvk]
    field_simp [(pow_pos hSv_pos (k - 1)).ne', hSv_pos.ne', (pow_pos hval_pos (k - 1)).ne',
      (by positivity : ((k : ℝ) ^ k) ≠ 0)]
  -- Extend from strictly positive w to arbitrary v ≥ 0 by taking w_n j = v j + (n+1)⁻¹ → v j
  let wn : ℕ → Fin 5 → ℝ := fun n j => v j + ((n + 1 : ℕ) : ℝ)⁻¹
  have hwn_pos : ∀ n j, 0 < wn n j := fun n j => add_pos_of_nonneg_of_pos (hv j) (by positivity)
  have hstep : ∀ n : ℕ, ladder5A a (wn n) k
      ≤ (((k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * wn n j) ^ k)
        / ((k : ℝ) ^ k * val ^ (k - 1) * Sv) := fun n => hpos_case (wn n) (hwn_pos n)
  have hδ0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htend_lhs : Tendsto (fun n : ℕ => ladder5A a (wn n) k) atTop (𝓝 (ladder5A a v k)) := by
    have hDb_tend : ∀ i j : Fin 5, Tendsto
        (fun n : ℕ => (Matrix.diagonal fun l : Fin 5 => (wn n l / w5 l) ^ ((1 : ℝ) / (k : ℝ))) i j)
        atTop (𝓝 ((Matrix.diagonal fun l : Fin 5 => (v l / w5 l) ^ ((1 : ℝ) / (k : ℝ))) i j)) := fun i j => by
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]
        have h1 : Tendsto (fun n : ℕ => wn n i / w5 i) atTop (𝓝 (v i / w5 i)) := by
          have hv0 : v i = v i + 0 := (add_zero _).symm
          conv_rhs => rw [hv0]
          exact (tendsto_const_nhds.add hδ0).div_const (w5 i)
        exact h1.rpow_const (Or.inr (by positivity))
      · simp [h]
    have hmul_tend : ∀ (A B : ℕ → Matrix (Fin 5) (Fin 5) ℝ) (A0 B0 : Matrix (Fin 5) (Fin 5) ℝ),
        (∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (A0 i j))) →
        (∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (B0 i j))) →
        ∀ i j, Tendsto (fun n => (A n * B n) i j) atTop (𝓝 ((A0 * B0) i j)) := fun A B A0 B0 hA hB i j => by
      simp only [Matrix.mul_apply]
      exact tendsto_fin5_sum fun l => (hA i l).mul (hB l j)
    have hpow_tend : ∀ (A : ℕ → Matrix (Fin 5) (Fin 5) ℝ) (A0 : Matrix (Fin 5) (Fin 5) ℝ) (m : ℕ),
        (∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (A0 i j))) →
        ∀ i j, Tendsto (fun n => (A n ^ m) i j) atTop (𝓝 ((A0 ^ m) i j)) := fun A A0 m hA => by
      induction m with
      | zero => intro i j; simp
      | succ m ih => intro i j; simp only [pow_succ]; exact hmul_tend _ A _ A0 ih hA i j
    have h1 := hmul_tend (fun _ => Matrix.diagonal a * s5Real) _ _ _ (fun _ _ => tendsto_const_nhds) hDb_tend
    have h2 := hmul_tend _ (fun _ => s5Real) _ _ h1 (fun _ _ => tendsto_const_nhds)
    have h3 := hpow_tend _ _ k h2
    simp only [ladder5A, Matrix.trace, Matrix.diag_apply]
    exact tendsto_fin5_sum fun i => h3 i i
  have htend_rhs : Tendsto (fun n : ℕ =>
      (((k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * wn n j) ^ k)
        / ((k : ℝ) ^ k * val ^ (k - 1) * Sv))
      atTop (𝓝 ((((k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * v j) ^ k)
        / ((k : ℝ) ^ k * val ^ (k - 1) * Sv))) := by
    have hsum_t : Tendsto (fun n : ℕ => ∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * wn n j)
        atTop (𝓝 (∑ j : Fin 5, (Sv * D j / (w5 j * b j ^ (k - 1))) * v j)) :=
      tendsto_fin5_sum fun j => by
        have hv0 : v j = v j + 0 := (add_zero _).symm
        conv_rhs => rw [hv0]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.add hδ0)
    exact ((tendsto_const_nhds.add hsum_t).pow k).div_const _
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hstep)

private lemma list_sum_map_mul (t : ℝ) (l : List ℝ) : (l.map (t * ·)).sum = t * l.sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; ring

private lemma list_zip_map_mul (t : ℝ) :
    ∀ (as : List (ℕ × ℕ)) (bs : List ℝ), bs.length = as.length →
      ((as.zip (bs.map (t * ·))).map fun p => (p.1.1 : ℝ) * p.2).sum
        = t * ((as.zip bs).map fun p => (p.1.1 : ℝ) * p.2).sum
  | [], [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons,
      list_zip_map_mul t as bs (by simpa using h)]
    ring

/-- General greedy fractional knapsack bound for descending `(val, cap)` items with real weights `ws`. -/
private lemma knapGen_sound :
    ∀ (items : List (ℕ × ℕ)), List.Pairwise (· ≥ ·) (items.map Prod.fst) →
      ∀ (ws : List ℝ) (hlen : ws.length = items.length),
      (∀ i (hi : i < items.length),
        0 ≤ ws.get ⟨i, by omega⟩ ∧ ws.get ⟨i, by omega⟩ ≤ ((items.get ⟨i, hi⟩).2 : ℝ)) →
      ∀ (rem : ℕ), ws.sum ≤ (rem : ℝ) →
        ((items.zip ws).map fun p => (p.1.1 : ℝ) * p.2).sum
          ≤ (items.foldr (fun p (f : ℕ → ℕ) r =>
                p.1 * SO9Cert.nmin p.2 r + f (r - SO9Cert.nmin p.2 r)) (fun _ => 0) rem : ℝ) := by
  intro items
  induction items with
  | nil =>
    intro _ ws hlen _ _ _
    cases ws with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons hd tl ih =>
    rcases hd with ⟨c, cap⟩
    intro hpair ws hlen hbd rem hsum
    cases ws with
    | nil => simp at hlen
    | cons w wtl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.pairwise_cons] at hpair
      obtain ⟨hge, hpair_tl⟩ := hpair
      have hhd : 0 ≤ w ∧ w ≤ (cap : ℝ) := hbd 0 (Nat.zero_lt_succ _)
      have htl : ∀ i (hi : i < tl.length),
          0 ≤ wtl.get ⟨i, by omega⟩ ∧ wtl.get ⟨i, by omega⟩ ≤ ((tl.get ⟨i, hi⟩).2 : ℝ) :=
        fun i hi => hbd (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hsum ⊢
      set S : ℝ := wtl.sum
      have hS_nn : 0 ≤ S := by
        have : ∀ (l : List ℝ), (∀ i (hi : i < l.length), 0 ≤ l.get ⟨i, hi⟩) → 0 ≤ l.sum := by
          intro l hl; induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.sum_cons]
            exact add_nonneg (hl 0 (Nat.zero_lt_succ _)) (iha fun i hi => hl (i + 1) (Nat.succ_lt_succ hi))
        exact this wtl fun i hi => (htl i (by omega)).1
      have htl_le_cS : ((tl.zip wtl).map fun p => (p.1.1 : ℝ) * p.2).sum ≤ (c : ℝ) * S := by
        have hgen : ∀ (as : List (ℕ × ℕ)) (bs : List ℝ), bs.length = as.length →
            (∀ x ∈ as, x.1 ≤ c) → (∀ b ∈ bs, 0 ≤ b) →
            ((as.zip bs).map fun p => (p.1.1 : ℝ) * p.2).sum ≤ (c : ℝ) * bs.sum := by
          intro as bs; induction as generalizing bs with
          | nil => intro hl _ _; cases bs with | nil => simp | cons _ _ => simp at hl
          | cons a as' iha =>
            cases bs with
            | nil => intro hl; simp at hl
            | cons b bs' =>
              intro hl ha hb
              simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, mul_add]
              have ha1 : a.1 ≤ c := ha a List.mem_cons_self
              have hb1 : 0 ≤ b := hb b List.mem_cons_self
              have hrec := iha bs' (by simpa using hl)
                (fun x hx => ha x (List.mem_cons_of_mem _ hx))
                (fun y hy => hb y (List.mem_cons_of_mem _ hy))
              nlinarith [show (a.1 : ℝ) ≤ (c : ℝ) by exact_mod_cast ha1]
        refine hgen tl wtl hlen
          (fun x hx => hge x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩))
          (fun b hb => ?_)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
        exact (htl i.val (by omega)).1
      by_cases hrc : rem ≤ cap
      · have hmin : SO9Cert.nmin cap rem = rem := by rw [nmin_eq_min, min_eq_right hrc]
        rw [hmin, Nat.sub_self]
        have h0 : 0 ≤ (List.foldr (fun (p : ℕ × ℕ) (f : ℕ → ℕ) r =>
            p.1 * SO9Cert.nmin p.2 r + f (r - SO9Cert.nmin p.2 r)) (fun _ => 0) tl 0 : ℝ) := by positivity
        push_cast
        nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
      · have hcr : cap ≤ rem := by omega
        have hmin : SO9Cert.nmin cap rem = cap := by rw [nmin_eq_min, min_eq_left hcr]
        rw [hmin]
        push_cast
        by_cases hS_le : S ≤ ((rem - cap : ℕ) : ℝ)
        · have hih := ih hpair_tl wtl hlen htl (rem - cap) hS_le
          nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity, hhd.2]
        · have hS_pos : 0 < S := lt_of_le_of_lt (by positivity) (not_le.mp hS_le)
          set t : ℝ := ((rem - cap : ℕ) : ℝ) / S
          have ht0 : 0 ≤ t := by positivity
          have ht1 : t ≤ 1 := (div_le_one hS_pos).mpr (le_of_lt (not_le.mp hS_le))
          let wtl' : List ℝ := wtl.map (t * ·)
          have hlen' : wtl'.length = tl.length := by simp [wtl', hlen]
          have htl' : ∀ i (hi : i < tl.length),
              0 ≤ wtl'.get ⟨i, by omega⟩ ∧ wtl'.get ⟨i, by omega⟩ ≤ ((tl.get ⟨i, hi⟩).2 : ℝ) := by
            intro i hi
            have hget : wtl'.get ⟨i, by omega⟩ = t * wtl.get ⟨i, by omega⟩ := by simp [wtl']
            rw [hget]
            refine ⟨mul_nonneg ht0 (htl i hi).1, ?_⟩
            exact (mul_le_of_le_one_left (htl i hi).1 ht1).trans (htl i hi).2
          have hsum' : wtl'.sum ≤ ((rem - cap : ℕ) : ℝ) := by
            rw [show wtl'.sum = t * S from list_sum_map_mul t wtl]
            dsimp only [t]; rw [div_mul_cancel₀ _ hS_pos.ne']
          have hih := ih hpair_tl wtl' hlen' htl' (rem - cap) hsum'
          have hscale : ((tl.zip wtl').map fun p => (p.1.1 : ℝ) * p.2).sum
              = t * ((tl.zip wtl).map fun p => (p.1.1 : ℝ) * p.2).sum :=
            list_zip_map_mul t tl wtl hlen
          rw [hscale] at hih
          have hrem_cast : ((rem - cap : ℕ) : ℝ) = (rem : ℝ) - (cap : ℝ) := Nat.cast_sub hcr
          have h1mt : (1 - t) * S = S - ((rem - cap : ℕ) : ℝ) := by
            dsimp only [t]; field_simp [hS_pos.ne']
          have h1mt_le : (1 - t) * S ≤ (cap : ℝ) - w := by linarith
          have h1mt_nn : 0 ≤ 1 - t := by linarith
          have hdiff : ((tl.zip wtl).map fun p => (p.1.1 : ℝ) * p.2).sum
              = t * ((tl.zip wtl).map fun p => (p.1.1 : ℝ) * p.2).sum
                + (1 - t) * ((tl.zip wtl).map fun p => (p.1.1 : ℝ) * p.2).sum := by ring
          nlinarith [mul_le_mul_of_nonneg_left htl_le_cS h1mt_nn,
            show (0 : ℝ) ≤ (c : ℝ) by positivity]

/-- Helper: `insDesc` preserves descending order and is a permutation. -/
private lemma insDesc_pairwise (x : ℕ) {L : List ℕ} (h : List.Pairwise (· ≥ ·) L) :
    List.Pairwise (· ≥ ·) (SO9Cert.insDesc x L) := by
  induction L with
  | nil => simp [SO9Cert.insDesc]
  | cons y ys ih =>
    simp only [SO9Cert.insDesc]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact le_trans ((List.pairwise_cons.mp h).1 z hzs) hxy
    · refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp h).2⟩
      intro z hz
      have hmem : z = x ∨ z ∈ ys := by
        clear ih h
        induction ys with
        | nil => simp [SO9Cert.insDesc] at hz; left; exact hz
        | cons u us ihu =>
          simp only [SO9Cert.insDesc] at hz
          split_ifs at hz
          · rcases List.mem_cons.mp hz with rfl | h1
            · left; rfl
            · right; exact h1
          · rcases List.mem_cons.mp hz with rfl | h1
            · right; exact List.mem_cons_self
            · rcases ihu h1 with rfl | h2
              · left; rfl
              · right; exact List.mem_cons_of_mem _ h2
      rcases hmem with rfl | hzs
      · omega
      · exact (List.pairwise_cons.mp h).1 z hzs

private lemma insPairDesc_mem (p : ℕ × ℕ) (L : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (hx : x ∈ SO9Cert.insPairDesc p L) : x = p ∨ x ∈ L := by
  induction L with
  | nil => simp [SO9Cert.insPairDesc] at hx; exact Or.inl hx
  | cons u us ihu =>
    simp only [SO9Cert.insPairDesc] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr h1
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inr List.mem_cons_self
      · rcases ihu h1 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Helper: `insPairDesc` preserves descending order on `.1`. -/
private lemma insPairDesc_pairwise (p : ℕ × ℕ) {L : List (ℕ × ℕ)}
    (h : List.Pairwise (· ≥ ·) (L.map Prod.fst)) :
    List.Pairwise (· ≥ ·) ((SO9Cert.insPairDesc p L).map Prod.fst) := by
  induction L with
  | nil => simp [SO9Cert.insPairDesc]
  | cons q qs ih =>
    simp only [SO9Cert.insPairDesc]
    split_ifs with hpq
    · simp only [List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hpq
      · exact le_trans ((List.pairwise_cons.mp h).1 z hzs) hpq
    · simp only [List.map_cons] at h ⊢
      refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp h).2⟩
      intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      rcases insPairDesc_mem p qs r hr with rfl | hqs
      · omega
      · exact (List.pairwise_cons.mp h).1 r.1 (List.mem_map.mpr ⟨r, hqs, rfl⟩)

/-- Unimodal endpoint bound: for `k ≥ 2`, `G ≥ 0`, and `0 < y_lo ≤ y ≤ y_hi`,
`((k - 1) * y + G)^k / y^(k - 1)` attains its maximum on `[y_lo, y_hi]` at `{y_lo, y_hi}`. -/
private theorem f_endpoint_max {k : ℕ} (hk : 2 ≤ k) {G yLo yHi y B : ℝ}
    (hG : 0 ≤ G) (hyLo_pos : 0 < yLo) (hlo : yLo ≤ y) (hhi : y ≤ yHi)
    (hB_lo : (((k - 1 : ℝ) * yLo + G) ^ k) / yLo ^ (k - 1) ≤ B)
    (hB_hi : (((k - 1 : ℝ) * yHi + G) ^ k) / yHi ^ (k - 1) ≤ B) :
    (((k - 1 : ℝ) * y + G) ^ k) / y ^ (k - 1) ≤ B := by
  let f : ℝ → ℝ := fun t => (((k - 1 : ℝ) * t + G) ^ k) / t ^ (k - 1)
  have hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f
        (((k - 1 : ℝ) * ((k - 1 : ℝ) * t + G) ^ (k - 1) * (t - G)) / t ^ k) t := fun t ht => by
    have hnum : HasDerivAt (fun s => ((k - 1 : ℝ) * s + G) ^ k)
        ((k : ℝ) * ((k - 1 : ℝ) * t + G) ^ (k - 1) * (k - 1 : ℝ)) t := by
      have hlin : HasDerivAt (fun s => (k - 1 : ℝ) * s + G) (k - 1 : ℝ) t := by
        simpa using ((hasDerivAt_id t).const_mul (k - 1 : ℝ)).add_const G
      simpa [mul_assoc] using HasDerivAt.fun_pow hlin k
    have hden : HasDerivAt (fun s => s ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * t ^ (k - 2)) t := by
      have h1 := HasDerivAt.fun_pow (hasDerivAt_id t) (k - 1)
      simpa [Nat.sub_sub] using h1
    have hq := hnum.div hden (pow_pos ht (k - 1)).ne'
    convert hq using 1
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hpow_num : ((k - 1 : ℝ) * t + G) ^ k = ((k - 1 : ℝ) * t + G) ^ (k - 1) * ((k - 1 : ℝ) * t + G) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hpow_t1 : t ^ (k - 1) = t ^ (k - 2) * t := by
      rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    have hpow_t2 : t ^ k = t ^ (k - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [hkm1, hpow_num, hpow_t2]
    field_simp [ht.ne', (pow_pos ht (k - 1)).ne', (pow_pos ht (k - 2)).ne']
    rw [hpow_t1]
    ring
  have hanti : AntitoneOn f (Set.Ioc 0 G) := by
    have hconv : Convex ℝ (Set.Ioc (0 : ℝ) G) := convex_Ioc 0 G
    refine antitoneOn_of_deriv_nonpos hconv ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hf_deriv t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hf_deriv t ht.1).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg ht.1.le k)
      have h1 : (0 : ℝ) ≤ (k - 1 : ℝ) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h2 : (0 : ℝ) ≤ ((k - 1 : ℝ) * t + G) ^ (k - 1) :=
        pow_nonneg (by nlinarith [ht.1]) (k - 1)
      have h3 : t - G ≤ 0 := by linarith [ht.2]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
  have hmono : MonotoneOn f (Set.Ioi 0 ∩ Set.Ici G) := by
    have hconv : Convex ℝ (Set.Ioi (0 : ℝ) ∩ Set.Ici G) := (convex_Ioi 0).inter (convex_Ici G)
    refine monotoneOn_of_deriv_nonneg hconv ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      have hmem : t ∈ Set.Ioi (0 : ℝ) ∩ Set.Ici G := interior_subset ht
      exact (hf_deriv t hmem.1).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Ioi (0 : ℝ) ∩ Set.Ici G := interior_subset ht
      have ht0 : 0 < t := hmem.1
      have htG : G ≤ t := hmem.2
      rw [(hf_deriv t ht0).deriv]
      refine div_nonneg ?_ (pow_nonneg ht0.le k)
      have h1 : (0 : ℝ) ≤ (k - 1 : ℝ) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h2 : (0 : ℝ) ≤ ((k - 1 : ℝ) * t + G) ^ (k - 1) :=
        pow_nonneg (by nlinarith) (k - 1)
      have h3 : 0 ≤ t - G := by linarith
      exact mul_nonneg (mul_nonneg h1 h2) h3
  by_cases hyG : y ≤ G
  · exact (hanti ⟨hyLo_pos, hlo.trans hyG⟩ ⟨lt_of_lt_of_le hyLo_pos hlo, hyG⟩ hlo).trans hB_lo
  · have hGy : G ≤ y := le_of_not_ge hyG
    exact (hmono ⟨lt_of_lt_of_le hyLo_pos hlo, hGy⟩
      ⟨lt_of_lt_of_le hyLo_pos (hlo.trans hhi), hGy.trans hhi⟩ hhi).trans hB_hi

private def insPairR (p : ℕ × ℝ) : List (ℕ × ℝ) → List (ℕ × ℝ)
  | [] => [p]
  | q :: qs => if q.1 ≤ p.1 then p :: q :: qs else q :: insPairR p qs

private lemma insPairR_fst (p : ℕ × ℝ) (L : List (ℕ × ℝ)) :
    (insPairR p L).map Prod.fst = SO9Cert.insDesc p.1 (L.map Prod.fst) := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [insPairR, List.map_cons, SO9Cert.insDesc]
    split_ifs <;> simp [ih]

private lemma insPairR_sum_snd (p : ℕ × ℝ) (L : List (ℕ × ℝ)) :
    ((insPairR p L).map Prod.snd).sum = p.2 + (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [insPairR]
  | cons q qs ih =>
    simp only [insPairR, List.map_cons, List.sum_cons]
    split_ifs
    · simp
    · simp [ih]; ring

private lemma insPairR_sum_mul (p : ℕ × ℝ) (L : List (ℕ × ℝ)) :
    ((insPairR p L).map fun q => (q.1 : ℝ) * q.2).sum
      = (p.1 : ℝ) * p.2 + (L.map fun q => (q.1 : ℝ) * q.2).sum := by
  induction L with
  | nil => simp [insPairR]
  | cons q qs ih =>
    simp only [insPairR, List.map_cons, List.sum_cons]
    split_ifs
    · simp
    · simp [ih]; ring

private lemma insPairR_mem (p : ℕ × ℝ) (L : List (ℕ × ℝ)) (x : ℕ × ℝ)
    (hx : x ∈ insPairR p L) : x = p ∨ x ∈ L := by
  induction L with
  | nil => simp [insPairR] at hx; exact Or.inl hx
  | cons q qs ih =>
    simp only [insPairR] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr h1
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inr List.mem_cons_self
      · rcases ih h1 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Soundness of `knapsackCap g cap` for any `v : Fin 5 → ℝ` with `0 ≤ v j ≤ cap / UScale` and `∑ v j = 1`. -/
private theorem knapsackCap_sound (g : SO9Cert.V5) (cap : ℕ) (v : Fin 5 → ℝ)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1) (hv_cap : ∀ j, v j ≤ (cap : ℝ) / (SO9Cert.UScale : ℝ)) :
    ∑ j : Fin 5, (g.get j.val : ℝ) * v j ≤ (SO9Cert.knapsackCap g cap : ℝ) / (SO9Cert.UScale : ℝ) := by
  have hU_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  let w0 : ℕ × ℝ := (g.a0, (SO9Cert.UScale : ℝ) * v 0)
  let w1 : ℕ × ℝ := (g.a1, (SO9Cert.UScale : ℝ) * v 1)
  let w2 : ℕ × ℝ := (g.a2, (SO9Cert.UScale : ℝ) * v 2)
  let w3 : ℕ × ℝ := (g.a3, (SO9Cert.UScale : ℝ) * v 3)
  let w4 : ℕ × ℝ := (g.a4, (SO9Cert.UScale : ℝ) * v 4)
  let L : List (ℕ × ℝ) := insPairR w0 (insPairR w1 (insPairR w2 (insPairR w3 [w4])))
  have hLfst : L.map Prod.fst = SO9Cert.sort5Desc g := by
    simp only [L, SO9Cert.sort5Desc, insPairR_fst, List.map_cons, List.map_nil, w0, w1, w2, w3, w4]
  have hLpair : List.Pairwise (· ≥ ·) (L.map Prod.fst) := by
    rw [hLfst]; exact insDesc_pairwise _ (insDesc_pairwise _ (insDesc_pairwise _ (insDesc_pairwise _ (by simp))))
  have hLsum : (L.map Prod.snd).sum = (SO9Cert.UScale : ℝ) := by
    simp only [L, insPairR_sum_snd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      w0, w1, w2, w3, w4]
    have hs := hv_sum; simp only [Fin.sum_univ_five] at hs
    calc (SO9Cert.UScale : ℝ) * v 0 + ((SO9Cert.UScale : ℝ) * v 1 + ((SO9Cert.UScale : ℝ) * v 2
          + ((SO9Cert.UScale : ℝ) * v 3 + (SO9Cert.UScale : ℝ) * v 4)))
        = (SO9Cert.UScale : ℝ) * (v 0 + v 1 + v 2 + v 3 + v 4) := by ring
      _ = (SO9Cert.UScale : ℝ) := by rw [hs, mul_one]
  have hLmul : (L.map fun q => (q.1 : ℝ) * q.2).sum
      = (SO9Cert.UScale : ℝ) * ∑ j : Fin 5, (g.get j.val : ℝ) * v j := by
    simp only [L, insPairR_sum_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl,
      v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4, w0, w1, w2, w3, w4]
    ring
  have hLbd : ∀ q ∈ L, 0 ≤ q.2 ∧ q.2 ≤ (cap : ℝ) := by
    intro q hq
    have hcases : q = w0 ∨ q = w1 ∨ q = w2 ∨ q = w3 ∨ q = w4 := by
      rcases insPairR_mem _ _ _ hq with rfl | h1
      · exact Or.inl rfl
      · rcases insPairR_mem _ _ _ h1 with rfl | h2
        · exact Or.inr (Or.inl rfl)
        · rcases insPairR_mem _ _ _ h2 with rfl | h3
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases insPairR_mem _ _ _ h3 with rfl | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · simp at h4; exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    have hscale_bd : ∀ j : Fin 5, 0 ≤ (SO9Cert.UScale : ℝ) * v j ∧ (SO9Cert.UScale : ℝ) * v j ≤ (cap : ℝ) := fun j =>
      ⟨mul_nonneg hU_pos.le (hv_nn j), by
        have := mul_le_mul_of_nonneg_left (hv_cap j) hU_pos.le
        rwa [mul_div_cancel₀ _ hU_pos.ne'] at this⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hscale_bd 0
    · exact hscale_bd 1
    · exact hscale_bd 2
    · exact hscale_bd 3
    · exact hscale_bd 4
  let items : List (ℕ × ℕ) := (L.map Prod.fst).map fun c => (c, cap)
  let ws : List ℝ := L.map Prod.snd
  have hitems_fst : items.map Prod.fst = L.map Prod.fst := by simp [items, Function.comp_def]
  have hgen := knapGen_sound items (by rw [hitems_fst]; exact hLpair) ws (by simp [items, ws])
    (fun i hi => by
      have hiL : i < L.length := by simpa [items] using hi
      have h1 : ws.get ⟨i, by simp [ws]; exact hiL⟩ = (L.get ⟨i, hiL⟩).2 := by simp [ws]
      have h2 : (items.get ⟨i, hi⟩).2 = cap := by simp [items]
      rw [h1, h2]
      exact hLbd (L.get ⟨i, hiL⟩) (List.get_mem L ⟨i, hiL⟩))
    SO9Cert.UScale (le_of_eq hLsum)
  have hzip_eq : ∀ (M : List (ℕ × ℝ)),
      ((((M.map Prod.fst).map fun c => (c, cap)).zip (M.map Prod.snd)).map fun p => (p.1.1 : ℝ) * p.2).sum
        = (M.map fun q => (q.1 : ℝ) * q.2).sum := by
    intro M; induction M with
    | nil => simp
    | cons a as iha => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, iha]
  have hfold_eq : ∀ (xs : List ℕ) (r : ℕ),
      (xs.map fun c => (c, cap)).foldr (fun p (f : ℕ → ℕ) r =>
        p.1 * SO9Cert.nmin p.2 r + f (r - SO9Cert.nmin p.2 r)) (fun _ => 0) r
      = SO9Cert.knapAux cap r xs := fun xs r => by
    induction xs generalizing r with
    | nil => rfl
    | cons x xs ihx => simp only [List.map_cons, List.foldr_cons, SO9Cert.knapAux, ihx]
  rw [hzip_eq L, hLmul] at hgen
  have hrhs := hfold_eq (L.map Prod.fst) SO9Cert.UScale
  rw [hLfst] at hrhs
  dsimp only [items] at hgen
  rw [hLfst] at hgen
  rw [hrhs] at hgen
  unfold SO9Cert.knapsackCap
  exact (le_div_iff₀ hU_pos).mpr (by linarith)

private lemma k1ColMax_sound (lo hi : SO9Cert.V5) (j : Fin 5)
    (u : Fin 5 → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hu_lo : ∀ i, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i)
    (hu_hi : ∀ i, u i ≤ (hi.get i.val : ℝ) / (SO9Cert.UScale : ℝ))
    (hlo_sum_le : lo.sum ≤ SO9Cert.UScale) :
    ∑ i : Fin 5, (s5Real i j ^ 2 / (w5 i * w5 j)) * u i
      ≤ (SO9Cert.k1ColMax lo hi j.val : ℝ) / (SO9Cert.SC : ℝ) := by
  have hU_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have hm1 : ∑ i : Fin 5, (s5Real i j ^ 2 / (w5 i * w5 j)) * u i
      ≤ (∑ i : Fin 5, (SO9Cert.m1Hi i.val j.val : ℝ) * u i) / (SO9Cert.SC : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (s5Real i j ^ 2 / (w5 i * w5 j)) * u i
        ≤ ((SO9Cert.m1Hi i.val j.val : ℝ) / (SO9Cert.SC : ℝ)) * u i :=
          mul_le_mul_of_nonneg_right (m1Hi_sound i j) (hu_nn i)
      _ = (SO9Cert.m1Hi i.val j.val : ℝ) * u i / (SO9Cert.SC : ℝ) := div_mul_eq_mul_div ..
  refine hm1.trans ?_
  refine div_le_div_of_nonneg_right ?_ hSC_pos.le
  let δ : Fin 5 → ℝ := fun i => (SO9Cert.UScale : ℝ) * u i - (lo.get i.val : ℝ)
  have hδ_nn : ∀ i, 0 ≤ δ i := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (hu_lo i) hU_pos.le
    rw [mul_div_cancel₀ _ hU_pos.ne'] at h1; dsimp only [δ]; linarith only [h1]
  have hδ_hi : ∀ i, δ i ≤ ((hi.get i.val - lo.get i.val : ℕ) : ℝ) := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (hu_lo i) hU_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hu_hi i) hU_pos.le
    rw [mul_div_cancel₀ _ hU_pos.ne'] at h1 h2
    have hle : lo.get i.val ≤ hi.get i.val := by exact_mod_cast (h1.trans h2)
    rw [Nat.cast_sub hle]; dsimp only [δ]; linarith only [h2]
  have hδ_sum : ∑ i : Fin 5, δ i = ((SO9Cert.UScale - lo.sum : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlo_sum_le, v5_sum_eq]
    simp only [δ, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, mul_one]
  have hsplit : (SO9Cert.UScale : ℝ) * ∑ i : Fin 5, (SO9Cert.m1Hi i.val j.val : ℝ) * u i
      = ((SO9Cert.m1Hi 0 j.val * lo.a0 + SO9Cert.m1Hi 1 j.val * lo.a1
          + SO9Cert.m1Hi 2 j.val * lo.a2 + SO9Cert.m1Hi 3 j.val * lo.a3
          + SO9Cert.m1Hi 4 j.val * lo.a4 : ℕ) : ℝ)
        + ∑ i : Fin 5, (SO9Cert.m1Hi i.val j.val : ℝ) * δ i := by
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl,
      v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4, δ]
    push_cast; ring
  let ps : List (ℕ × ℕ) :=
    SO9Cert.insPairDesc (SO9Cert.m1Hi 0 j.val, 0)
      (SO9Cert.insPairDesc (SO9Cert.m1Hi 1 j.val, 1)
        (SO9Cert.insPairDesc (SO9Cert.m1Hi 2 j.val, 2)
          (SO9Cert.insPairDesc (SO9Cert.m1Hi 3 j.val, 3) [(SO9Cert.m1Hi 4 j.val, 4)])))
  have hps_pair : List.Pairwise (· ≥ ·) (ps.map Prod.fst) :=
    insPairDesc_pairwise _ (insPairDesc_pairwise _ (insPairDesc_pairwise _ (insPairDesc_pairwise _ (by simp))))
  have hins_sum_fn : ∀ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)),
      ((SO9Cert.insPairDesc p L).map f).sum = f p + (L.map f).sum := by
    intro f p L; induction L with
    | nil => simp [SO9Cert.insPairDesc]
    | cons q qs ih =>
      simp only [SO9Cert.insPairDesc]
      split_ifs
      · simp
      · simp [ih]; ring
  have hps_lt : ∀ p ∈ ps, p.2 < 5 := by
    intro p hp
    have hcases : p = (SO9Cert.m1Hi 0 j.val, 0) ∨ p = (SO9Cert.m1Hi 1 j.val, 1) ∨
        p = (SO9Cert.m1Hi 2 j.val, 2) ∨ p = (SO9Cert.m1Hi 3 j.val, 3) ∨
        p = (SO9Cert.m1Hi 4 j.val, 4) := by
      rcases insPairDesc_mem _ _ _ hp with rfl | h1
      · exact Or.inl rfl
      · rcases insPairDesc_mem _ _ _ h1 with rfl | h2
        · exact Or.inr (Or.inl rfl)
        · rcases insPairDesc_mem _ _ _ h2 with rfl | h3
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases insPairDesc_mem _ _ _ h3 with rfl | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · simp at h4; exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  let δNat : ℕ → ℝ := fun n => if h : n < 5 then δ ⟨n, h⟩ else 0
  let items : List (ℕ × ℕ) := ps.map fun p => (p.1, hi.get p.2 - lo.get p.2)
  let ws : List ℝ := ps.map fun p => δNat p.2
  have hitems_fst : items.map Prod.fst = ps.map Prod.fst := by simp [items, Function.comp_def]
  have hws_sum : ws.sum = ((SO9Cert.UScale - lo.sum : ℕ) : ℝ) := by
    rw [← hδ_sum]
    simp only [ws, ps, hins_sum_fn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Fin.sum_univ_five, δNat,
      show (0 : ℕ) < 5 by omega, show (1 : ℕ) < 5 by omega, show (2 : ℕ) < 5 by omega,
      show (3 : ℕ) < 5 by omega, show (4 : ℕ) < 5 by omega, ↓reduceDIte]
    change δ 0 + (δ 1 + (δ 2 + (δ 3 + δ 4))) = δ 0 + δ 1 + δ 2 + δ 3 + δ 4
    ring
  have hgen := knapGen_sound items (by rw [hitems_fst]; exact hps_pair) ws (by simp [items, ws])
    (fun idx hidx => by
      have hidxp : idx < ps.length := by simpa [items] using hidx
      have hlt : (ps.get ⟨idx, hidxp⟩).2 < 5 := hps_lt _ (List.get_mem ps ⟨idx, hidxp⟩)
      have h1 : ws.get ⟨idx, by simp [ws]; exact hidxp⟩ = δ ⟨(ps.get ⟨idx, hidxp⟩).2, hlt⟩ := by
        have hlt' : ps[idx].2 < 5 := by simpa [List.get_eq_getElem] using hlt
        simp only [ws, List.get_eq_getElem, List.getElem_map, δNat, hlt', ↓reduceDIte]
      have h2 : (items.get ⟨idx, hidx⟩).2 = hi.get (ps.get ⟨idx, hidxp⟩).2 - lo.get (ps.get ⟨idx, hidxp⟩).2 := by
        simp only [items, List.get_eq_getElem, List.getElem_map]
      rw [h1, h2]
      exact ⟨hδ_nn _, hδ_hi _⟩)
    (SO9Cert.UScale - lo.sum) (le_of_eq hws_sum)
  have hzip_eq : ((items.zip ws).map fun p => (p.1.1 : ℝ) * p.2).sum
      = ∑ i : Fin 5, (SO9Cert.m1Hi i.val j.val : ℝ) * δ i := by
    have h1 : ∀ (L : List (ℕ × ℕ)),
        (((L.map fun p => (p.1, hi.get p.2 - lo.get p.2)).zip (L.map fun p => δNat p.2)).map
          fun p => (p.1.1 : ℝ) * p.2).sum
        = (L.map fun p => (p.1 : ℝ) * δNat p.2).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as iha => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, iha]
    rw [h1 ps]
    simp only [ps, hins_sum_fn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl, δNat,
      show (0 : ℕ) < 5 by omega, show (1 : ℕ) < 5 by omega, show (2 : ℕ) < 5 by omega,
      show (3 : ℕ) < 5 by omega, show (4 : ℕ) < 5 by omega, ↓reduceDIte]
    change (SO9Cert.m1Hi 0 j.val : ℝ) * δ 0 + ((SO9Cert.m1Hi 1 j.val : ℝ) * δ 1
      + ((SO9Cert.m1Hi 2 j.val : ℝ) * δ 2 + ((SO9Cert.m1Hi 3 j.val : ℝ) * δ 3
      + (SO9Cert.m1Hi 4 j.val : ℝ) * δ 4)))
      = (SO9Cert.m1Hi 0 j.val : ℝ) * δ 0 + (SO9Cert.m1Hi 1 j.val : ℝ) * δ 1
      + (SO9Cert.m1Hi 2 j.val : ℝ) * δ 2 + (SO9Cert.m1Hi 3 j.val : ℝ) * δ 3
      + (SO9Cert.m1Hi 4 j.val : ℝ) * δ 4
    ring
  have hfold_eq : ∀ (L : List (ℕ × ℕ)) (r : ℕ),
      (L.map fun p => (p.1, hi.get p.2 - lo.get p.2)).foldr (fun p (f : ℕ → ℕ) r =>
        p.1 * SO9Cert.nmin p.2 r + f (r - SO9Cert.nmin p.2 r)) (fun _ => 0) r
      = SO9Cert.k1Go lo hi r L := by
    intro L r; induction L generalizing r with
    | nil => rfl
    | cons p qs ihq =>
      rcases p with ⟨c, idx⟩
      simp only [List.map_cons, List.foldr_cons, SO9Cert.k1Go, ihq]
  rw [hzip_eq] at hgen
  dsimp only [items] at hgen
  rw [hfold_eq ps (SO9Cert.UScale - lo.sum)] at hgen
  have hcdiv : ((SO9Cert.m1Hi 0 j.val * lo.a0 + SO9Cert.m1Hi 1 j.val * lo.a1
        + SO9Cert.m1Hi 2 j.val * lo.a2 + SO9Cert.m1Hi 3 j.val * lo.a3
        + SO9Cert.m1Hi 4 j.val * lo.a4 + SO9Cert.k1Go lo hi (SO9Cert.UScale - lo.sum) ps : ℕ) : ℝ)
      ≤ (SO9Cert.k1ColMax lo hi j.val : ℝ) * (SO9Cert.UScale : ℝ) := by
    unfold SO9Cert.k1ColMax
    have hnat := cdiv_spec
      (SO9Cert.m1Hi 0 j.val * lo.a0 + SO9Cert.m1Hi 1 j.val * lo.a1
        + SO9Cert.m1Hi 2 j.val * lo.a2 + SO9Cert.m1Hi 3 j.val * lo.a3
        + SO9Cert.m1Hi 4 j.val * lo.a4 + SO9Cert.k1Go lo hi (SO9Cert.UScale - lo.sum) ps)
      SO9Cert.UScale (by norm_num [SO9Cert.UScale])
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul] using hr
  have htot : (SO9Cert.UScale : ℝ) * ∑ i : Fin 5, (SO9Cert.m1Hi i.val j.val : ℝ) * u i
      ≤ (SO9Cert.k1ColMax lo hi j.val : ℝ) * (SO9Cert.UScale : ℝ) := by
    rw [hsplit]; push_cast at hcdiv ⊢; linarith only [hgen, hcdiv]
  exact le_of_mul_le_mul_left (by linarith only [htot]) hU_pos

private lemma ladder5_one_eq (u v : Fin 5 → ℝ) :
    ladder5 u v 1 = ∑ j : Fin 5, (∑ i : Fin 5, (s5Real i j ^ 2 / (w5 i * w5 j)) * u i) * v j := by
  simp only [ladder5, ladder5A, Nat.cast_one, div_one, Real.rpow_one, pow_one, Matrix.trace,
    Matrix.diag_apply]
  have hmul_entry : ∀ i : Fin 5,
      ((Matrix.diagonal (fun x => u x / w5 x) * s5Real * Matrix.diagonal (fun x => v x / w5 x) * s5Real) i i)
      = ∑ j : Fin 5, (s5Real i j ^ 2 / (w5 i * w5 j)) * u i * v j := fun i => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, s5Real_symm_entry j i]
    ring
  simp_rw [hmul_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm

/-- Soundness of `checkK1 lo hi`: if `checkK1 lo hi = true`, then for every `u ∈ Δ₅` in `[lo, hi]`
and every `v ∈ Δ₅` with `v j ≤ hi.max5 / UScale`, `ladder5 u v 1 ≤ TargetNum / TargetDen`. -/
private theorem checkK1_sound (lo hi : SO9Cert.V5) (hok : SO9Cert.checkK1 lo hi = true)
    (u v : Fin 5 → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1)
    (hu_lo : ∀ i, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i)
    (hu_hi : ∀ i, u i ≤ (hi.get i.val : ℝ) / (SO9Cert.UScale : ℝ))
    (hv_cap : ∀ j, v j ≤ (hi.max5 : ℝ) / (SO9Cert.UScale : ℝ)) :
    ladder5 u v 1 ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
  have hU_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have hTD_pos : (0 : ℝ) < (SO9Cert.TargetDen : ℝ) := by norm_num [SO9Cert.TargetDen]
  have hlo_sum_le : lo.sum ≤ SO9Cert.UScale := by
    have hs : (lo.sum : ℝ) ≤ (SO9Cert.UScale : ℝ) := by
      rw [v5_sum_eq]
      have h1 : ∑ i : Fin 5, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ ∑ i : Fin 5, u i :=
        Finset.sum_le_sum fun i _ => hu_lo i
      rw [← Finset.sum_div, hu_sum, div_le_one hU_pos] at h1
      exact h1
    exact Nat.cast_le.mp hs
  -- Combine column bounds via knapsackCap_sound (generalize g so kernel never unfolds k1ColMax!)
  generalize hg_def : (⟨SO9Cert.k1ColMax lo hi 0, SO9Cert.k1ColMax lo hi 1, SO9Cert.k1ColMax lo hi 2,
     SO9Cert.k1ColMax lo hi 3, SO9Cert.k1ColMax lo hi 4⟩ : SO9Cert.V5) = g
  have hok_nat : SO9Cert.knapsackCap g hi.max5 * SO9Cert.TargetDen
      ≤ SO9Cert.UScale * SO9Cert.SC * SO9Cert.TargetNum := by
    rw [← hg_def]
    unfold SO9Cert.checkK1 at hok
    have hnot_lt : SO9Cert.ltB SO9Cert.UScale lo.sum = false := by
      rw [Bool.eq_false_iff]; intro h; exact absurd (ltB_eq_true.mp h) (not_lt.mpr hlo_sum_le)
    rw [hnot_lt] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, leB_eq_true] at hok
    exact hok
  have hstep1 : ladder5 u v 1 ≤ (∑ j : Fin 5, (g.get j.val : ℝ) * v j) / (SO9Cert.SC : ℝ) := by
    rw [ladder5_one_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have hg_eq : g.get j.val = SO9Cert.k1ColMax lo hi j.val := by
      rw [← hg_def]; exact v5_mk_get (SO9Cert.k1ColMax lo hi) j
    rw [hg_eq, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (k1ColMax_sound lo hi j u hu_nn hu_sum hu_lo hu_hi hlo_sum_le) (hv_nn j)
  have hknap := knapsackCap_sound g hi.max5 v hv_nn hv_sum hv_cap
  have hstep2 : (∑ j : Fin 5, (g.get j.val : ℝ) * v j) / (SO9Cert.SC : ℝ)
      ≤ (SO9Cert.knapsackCap g hi.max5 : ℝ) / ((SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ)) :=
    (div_le_div_of_nonneg_right hknap hSC_pos.le).trans_eq (div_div _ _ _)
  have hok_real : (SO9Cert.knapsackCap g hi.max5 : ℝ) * (SO9Cert.TargetDen : ℝ)
      ≤ (SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ) * (SO9Cert.TargetNum : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hok_nat
    simpa only [Nat.cast_mul] using h
  have hstep3 : (SO9Cert.knapsackCap g hi.max5 : ℝ) / ((SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ))
      ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hU_pos hSC_pos) hTD_pos]
    exact hok_real.trans_eq (mul_comm _ _)
  exact hstep1.trans (hstep2.trans hstep3)

/-- 3-line entrywise bound: for any real symmetric matrix `Q` with `0 ≤ Q ≤ I` (in the complex PSD
order on `Q.map Complex.ofReal`), every entry satisfies `|Q i j| ≤ 1`. -/
private lemma real_symm_entry_abs_le_one {Q : Matrix (Fin 5) (Fin 5) ℝ}
    (hQ_psd : (Q.map ((↑) : ℝ → ℂ)).PosSemidef)
    (hQ_le1 : ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Q.map ((↑) : ℝ → ℂ)).PosSemidef)
    (i j : Fin 5) : |Q i j| ≤ 1 := by
  have hsym : Q j i = Q i j := by
    have h := congrFun (congrFun hQ_psd.1.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  have hdiag_le : ∀ l : Fin 5, Q l l ≤ 1 := fun l => by
    have hd := hQ_le1.diag_nonneg (i := l)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.map_apply] at hd
    have hre := (Complex.nonneg_iff.mp hd).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hquad : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ Q i i + Q j j + 2 * s * Q i j := fun s hs => by
    let v : Fin 5 → ℂ := fun l => (if l = i then 1 else 0) + (if l = j then (s : ℂ) else 0)
    have hnn := (Complex.nonneg_iff.mp (hQ_psd.dotProduct_mulVec_nonneg v)).1
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heval : (star v ⬝ᵥ (Q.map ((↑) : ℝ → ℂ) *ᵥ v)).re = Q i i + Q j j + 2 * s * Q i j := by
      have hC : star v ⬝ᵥ (Q.map ((↑) : ℝ → ℂ) *ᵥ v)
          = ((Q i i + Q j j + 2 * s * Q i j : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, v, Pi.star_apply, star_add, Matrix.map_apply]
        have hst : ∀ l : Fin 5, star (if l = i then (1 : ℂ) else 0) + star (if l = j then (s : ℂ) else 0)
            = (if l = i then 1 else 0) + (if l = j then (s : ℂ) else 0) := fun l => by
          split_ifs <;> simp
        simp_rw [hst]
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
          mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsym]
        push_cast
        linear_combination ((Q j j : ℂ)) * (by exact_mod_cast hs2 : (s : ℂ) * (s : ℂ) = 1)
      rw [hC, Complex.ofReal_re]
    linarith
  rw [abs_le]
  have hp := hquad 1 (Or.inl rfl)
  have hm := hquad (-1) (Or.inr rfl)
  constructor <;> linarith [hdiag_le i, hdiag_le j]

private theorem sym5Get_symm (S : SO9Cert.Sym5) (i j : Fin 5) :
    sym5Get S i j = sym5Get S j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem sym5Get_00 (S : SO9Cert.Sym5) : sym5Get S ⟨0, by omega⟩ ⟨0, by omega⟩ = S.m00 := rfl
private theorem sym5Get_01 (S : SO9Cert.Sym5) : sym5Get S ⟨0, by omega⟩ ⟨1, by omega⟩ = S.m01 := rfl
private theorem sym5Get_02 (S : SO9Cert.Sym5) : sym5Get S ⟨0, by omega⟩ ⟨2, by omega⟩ = S.m02 := rfl
private theorem sym5Get_03 (S : SO9Cert.Sym5) : sym5Get S ⟨0, by omega⟩ ⟨3, by omega⟩ = S.m03 := rfl
private theorem sym5Get_04 (S : SO9Cert.Sym5) : sym5Get S ⟨0, by omega⟩ ⟨4, by omega⟩ = S.m04 := rfl
private theorem sym5Get_11 (S : SO9Cert.Sym5) : sym5Get S ⟨1, by omega⟩ ⟨1, by omega⟩ = S.m11 := rfl
private theorem sym5Get_12 (S : SO9Cert.Sym5) : sym5Get S ⟨1, by omega⟩ ⟨2, by omega⟩ = S.m12 := rfl
private theorem sym5Get_13 (S : SO9Cert.Sym5) : sym5Get S ⟨1, by omega⟩ ⟨3, by omega⟩ = S.m13 := rfl
private theorem sym5Get_14 (S : SO9Cert.Sym5) : sym5Get S ⟨1, by omega⟩ ⟨4, by omega⟩ = S.m14 := rfl
private theorem sym5Get_22 (S : SO9Cert.Sym5) : sym5Get S ⟨2, by omega⟩ ⟨2, by omega⟩ = S.m22 := rfl
private theorem sym5Get_23 (S : SO9Cert.Sym5) : sym5Get S ⟨2, by omega⟩ ⟨3, by omega⟩ = S.m23 := rfl
private theorem sym5Get_24 (S : SO9Cert.Sym5) : sym5Get S ⟨2, by omega⟩ ⟨4, by omega⟩ = S.m24 := rfl
private theorem sym5Get_33 (S : SO9Cert.Sym5) : sym5Get S ⟨3, by omega⟩ ⟨3, by omega⟩ = S.m33 := rfl
private theorem sym5Get_34 (S : SO9Cert.Sym5) : sym5Get S ⟨3, by omega⟩ ⟨4, by omega⟩ = S.m34 := rfl
private theorem sym5Get_44 (S : SO9Cert.Sym5) : sym5Get S ⟨4, by omega⟩ ⟨4, by omega⟩ = S.m44 := rfl

private def sym5Row (Q : SO9Cert.Sym5) (l : Fin 5) : SO9Cert.V5 :=
  ⟨sym5Get Q l 0, sym5Get Q l 1, sym5Get Q l 2, sym5Get Q l 3, sym5Get Q l 4⟩

private theorem sym5Row_0 (Q : SO9Cert.Sym5) : sym5Row Q ⟨0, by omega⟩ = ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ := rfl
private theorem sym5Row_1 (Q : SO9Cert.Sym5) : sym5Row Q ⟨1, by omega⟩ = ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ := rfl
private theorem sym5Row_2 (Q : SO9Cert.Sym5) : sym5Row Q ⟨2, by omega⟩ = ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ := rfl
private theorem sym5Row_3 (Q : SO9Cert.Sym5) : sym5Row Q ⟨3, by omega⟩ = ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ := rfl
private theorem sym5Row_4 (Q : SO9Cert.Sym5) : sym5Row Q ⟨4, by omega⟩ = ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ := rfl

private theorem qStep_m00 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m00 =
      (SO9Cert.wdot ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m01 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m01 =
      (SO9Cert.wdot ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m02 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m02 =
      (SO9Cert.wdot ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m03 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m03 =
      (SO9Cert.wdot ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m04 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m04 =
      (SO9Cert.wdot ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m00, Q.m01, Q.m02, Q.m03, Q.m04⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m11 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m11 =
      (SO9Cert.wdot ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m12 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m12 =
      (SO9Cert.wdot ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m13 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m13 =
      (SO9Cert.wdot ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m14 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m14 =
      (SO9Cert.wdot ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m01, Q.m11, Q.m12, Q.m13, Q.m14⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m22 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m22 =
      (SO9Cert.wdot ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m23 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m23 =
      (SO9Cert.wdot ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m24 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m24 =
      (SO9Cert.wdot ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m02, Q.m12, Q.m22, Q.m23, Q.m24⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m33 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m33 =
      (SO9Cert.wdot ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m34 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m34 =
      (SO9Cert.wdot ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m03, Q.m13, Q.m23, Q.m33, Q.m34⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b)) / SO9Cert.SC2 := rfl
private theorem qStep_m44 (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) :
    (SO9Cert.qStep Q err b).1.m44 =
      (SO9Cert.wdot ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b
        + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b
          + SO9Cert.SC * SO9Cert.wsum ⟨Q.m04, Q.m14, Q.m24, Q.m34, Q.m44⟩ b)) / SO9Cert.SC2 := rfl

private theorem qStep_entry_eq (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5) (i j : Fin 5) :
    sym5Get (SO9Cert.qStep Q err b).1 i j =
      (SO9Cert.wdot (sym5Row Q i) (sym5Row Q j) b + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum (sym5Row Q i) b
          + SO9Cert.SC * SO9Cert.wsum (sym5Row Q j) b)) / SO9Cert.SC2 := by
  have hwdot_sym : ∀ u v, SO9Cert.wdot u v b = SO9Cert.wdot v u b := fun u v => by
    simp only [SO9Cert.wdot]; ring
  have hsym_entry : ∀ u v : SO9Cert.V5,
      (SO9Cert.wdot u v b + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum u b + SO9Cert.SC * SO9Cert.wsum v b)) / SO9Cert.SC2
      = (SO9Cert.wdot v u b + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
        - (SO9Cert.SC * SO9Cert.wsum v b + SO9Cert.SC * SO9Cert.wsum u b)) / SO9Cert.SC2 := fun u v => by
    rw [hwdot_sym u v, add_comm (SO9Cert.SC * SO9Cert.wsum u b)]
  have hentry_le : ∀ (i' j' : Fin 5), i'.val ≤ j'.val →
      sym5Get (SO9Cert.qStep Q err b).1 i' j' =
        (SO9Cert.wdot (sym5Row Q i') (sym5Row Q j') b + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
          - (SO9Cert.SC * SO9Cert.wsum (sym5Row Q i') b
            + SO9Cert.SC * SO9Cert.wsum (sym5Row Q j') b)) / SO9Cert.SC2 := by
    intro i' j' hij
    match i', j' with
    | ⟨0, _⟩, ⟨0, _⟩ => rw [sym5Get_00, sym5Row_0]; exact qStep_m00 Q err b
    | ⟨0, _⟩, ⟨1, _⟩ => rw [sym5Get_01, sym5Row_0, sym5Row_1]; exact qStep_m01 Q err b
    | ⟨0, _⟩, ⟨2, _⟩ => rw [sym5Get_02, sym5Row_0, sym5Row_2]; exact qStep_m02 Q err b
    | ⟨0, _⟩, ⟨3, _⟩ => rw [sym5Get_03, sym5Row_0, sym5Row_3]; exact qStep_m03 Q err b
    | ⟨0, _⟩, ⟨4, _⟩ => rw [sym5Get_04, sym5Row_0, sym5Row_4]; exact qStep_m04 Q err b
    | ⟨1, _⟩, ⟨1, _⟩ => rw [sym5Get_11, sym5Row_1]; exact qStep_m11 Q err b
    | ⟨1, _⟩, ⟨2, _⟩ => rw [sym5Get_12, sym5Row_1, sym5Row_2]; exact qStep_m12 Q err b
    | ⟨1, _⟩, ⟨3, _⟩ => rw [sym5Get_13, sym5Row_1, sym5Row_3]; exact qStep_m13 Q err b
    | ⟨1, _⟩, ⟨4, _⟩ => rw [sym5Get_14, sym5Row_1, sym5Row_4]; exact qStep_m14 Q err b
    | ⟨2, _⟩, ⟨2, _⟩ => rw [sym5Get_22, sym5Row_2]; exact qStep_m22 Q err b
    | ⟨2, _⟩, ⟨3, _⟩ => rw [sym5Get_23, sym5Row_2, sym5Row_3]; exact qStep_m23 Q err b
    | ⟨2, _⟩, ⟨4, _⟩ => rw [sym5Get_24, sym5Row_2, sym5Row_4]; exact qStep_m24 Q err b
    | ⟨3, _⟩, ⟨3, _⟩ => rw [sym5Get_33, sym5Row_3]; exact qStep_m33 Q err b
    | ⟨3, _⟩, ⟨4, _⟩ => rw [sym5Get_34, sym5Row_3, sym5Row_4]; exact qStep_m34 Q err b
    | ⟨4, _⟩, ⟨4, _⟩ => rw [sym5Get_44, sym5Row_4]; exact qStep_m44 Q err b
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ => dsimp at hij; omega
  by_cases hij : i.val ≤ j.val
  · exact hentry_le i j hij
  · rw [sym5Get_symm (SO9Cert.qStep Q err b).1 i j, hentry_le j i (by omega)]
    exact hsym_entry (sym5Row Q j) (sym5Row Q i)

/-- Exact error propagation for one shifted-`Nat` step `qStep Q err b`:
if `Q_real` is symmetric with `|Q_real i j| ≤ 1`, `|(sym5Get Q i j - SC)/SC - Q_real i j| ≤ err/SC`,
and `b_real l = b.get l / SC ∈ [0, 1]`, and the next matrix `Q_next = Q_real * diag(b_real) * Q_real`
also has `|Q_next i j| ≤ 1`, then `qStep Q err b = (Q2, e2)` satisfies
`|(sym5Get Q2 i j - SC)/SC - Q_next i j| ≤ e2 / SC`. -/
private theorem qStep_sound (Q : SO9Cert.Sym5) (err : ℕ) (b : SO9Cert.V5)
    (Q_real : Matrix (Fin 5) (Fin 5) ℝ)
    (hQ_sym : ∀ i j, Q_real i j = Q_real j i)
    (hQ_le1 : ∀ i j, |Q_real i j| ≤ 1)
    (hQ_err : ∀ i j, |(((sym5Get Q i j : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)) - Q_real i j|
      ≤ (err : ℝ) / (SO9Cert.SC : ℝ))
    (_hb_le : ∀ l : Fin 5, b.get l.val ≤ SO9Cert.SC)
    (hnext_le1 : ∀ i j : Fin 5,
      |(Q_real * Matrix.diagonal (fun l : Fin 5 => (b.get l.val : ℝ) / (SO9Cert.SC : ℝ)) * Q_real) i j| ≤ 1) :
    let res := SO9Cert.qStep Q err b
    let Q_next := Q_real * Matrix.diagonal (fun l : Fin 5 => (b.get l.val : ℝ) / (SO9Cert.SC : ℝ)) * Q_real
    ∀ i j : Fin 5,
      |(((sym5Get res.1 i j : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)) - Q_next i j|
        ≤ (res.2 : ℝ) / (SO9Cert.SC : ℝ) := by
  intro res Q_next i j
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have hSC2_eq : (SO9Cert.SC2 : ℝ) = (SO9Cert.SC : ℝ) * (SO9Cert.SC : ℝ) := by
    norm_num [SO9Cert.SC, SO9Cert.SC2]
  -- Define shifted real approximation Qhat l m = (sym5Get Q l m - SC) / SC
  let Qhat : Fin 5 → Fin 5 → ℝ := fun l m => ((sym5Get Q l m : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)
  have hQhat_sym : ∀ l m, Qhat l m = Qhat m l := fun l m => by
    dsimp only [Qhat]; congr 3; fin_cases l <;> fin_cases m <;> rfl
  let breal : Fin 5 → ℝ := fun l => (b.get l.val : ℝ) / (SO9Cert.SC : ℝ)
  have hbreal_nn : ∀ l, 0 ≤ breal l := fun l => by positivity
  -- Exact sum S_hat = ∑ l, breal l * Qhat i l * Qhat j l
  set Shat : ℝ := ∑ l : Fin 5, breal l * Qhat i l * Qhat j l
  -- Step 1: |Shat - Q_next i j| ≤ (2 * err * b.sum / SC + err^2 * b.sum / SC^2) / SC
  have hShat_err : |Shat - Q_next i j|
      ≤ ((SO9Cert.cdiv (2 * err * b.sum + SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC) SO9Cert.SC : ℝ))
        / (SO9Cert.SC : ℝ) := by
    have hQn_eq : Q_next i j = ∑ l : Fin 5, breal l * Q_real i l * Q_real j l := by
      dsimp only [Q_next, breal]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_diagonal, hQ_sym l j]
      ring
    have hdiff : Shat - Q_next i j
        = ∑ l : Fin 5, breal l * ((Qhat i l - Q_real i l) * Q_real j l
            + Q_real i l * (Qhat j l - Q_real j l)
            + (Qhat i l - Q_real i l) * (Qhat j l - Q_real j l)) := by
      rw [hQn_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hdiff]
    have htri : |∑ l : Fin 5, breal l * ((Qhat i l - Q_real i l) * Q_real j l
          + Q_real i l * (Qhat j l - Q_real j l)
          + (Qhat i l - Q_real i l) * (Qhat j l - Q_real j l))|
        ≤ ∑ l : Fin 5, breal l * (2 * ((err : ℝ) / (SO9Cert.SC : ℝ))
            + ((err : ℝ) / (SO9Cert.SC : ℝ)) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (hbreal_nn l)]
      refine mul_le_mul_of_nonneg_left ?_ (hbreal_nn l)
      have h1 := hQ_err i l
      have h2 := hQ_err j l
      have h3 := hQ_le1 j l
      have h4 := hQ_le1 i l
      calc |(Qhat i l - Q_real i l) * Q_real j l + Q_real i l * (Qhat j l - Q_real j l)
              + (Qhat i l - Q_real i l) * (Qhat j l - Q_real j l)|
          ≤ |(Qhat i l - Q_real i l) * Q_real j l + Q_real i l * (Qhat j l - Q_real j l)|
            + |(Qhat i l - Q_real i l) * (Qhat j l - Q_real j l)| := abs_add_le _ _
        _ ≤ |(Qhat i l - Q_real i l) * Q_real j l| + |Q_real i l * (Qhat j l - Q_real j l)|
            + |(Qhat i l - Q_real i l) * (Qhat j l - Q_real j l)| := by linarith [abs_add_le ((Qhat i l - Q_real i l) * Q_real j l) (Q_real i l * (Qhat j l - Q_real j l))]
        _ = |Qhat i l - Q_real i l| * |Q_real j l| + |Q_real i l| * |Qhat j l - Q_real j l|
            + |Qhat i l - Q_real i l| * |Qhat j l - Q_real j l| := by rw [abs_mul, abs_mul, abs_mul]
        _ ≤ ((err : ℝ) / (SO9Cert.SC : ℝ)) * 1 + 1 * ((err : ℝ) / (SO9Cert.SC : ℝ))
            + ((err : ℝ) / (SO9Cert.SC : ℝ)) * ((err : ℝ) / (SO9Cert.SC : ℝ)) := by
              have ha := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
              have hb' := mul_le_mul h4 h2 (abs_nonneg _) (by norm_num)
              have hc := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              linarith
        _ = 2 * ((err : ℝ) / (SO9Cert.SC : ℝ)) + ((err : ℝ) / (SO9Cert.SC : ℝ)) ^ 2 := by ring
    refine htri.trans ?_
    rw [← Finset.sum_mul]
    have hsum_b : ∑ l : Fin 5, breal l = (b.sum : ℝ) / (SO9Cert.SC : ℝ) := by
      simp only [breal, ← Finset.sum_div, v5_sum_eq]
    rw [hsum_b]
    have hc1 : ((err * err * b.sum : ℕ) : ℝ)
        ≤ (SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC : ℝ) * (SO9Cert.SC : ℝ) := by
      exact_mod_cast cdiv_spec _ SO9Cert.SC (by norm_num [SO9Cert.SC])
    have hc2 : ((2 * err * b.sum + SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC : ℕ) : ℝ)
        ≤ (SO9Cert.cdiv (2 * err * b.sum + SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC) SO9Cert.SC : ℝ)
          * (SO9Cert.SC : ℝ) := by
      exact_mod_cast cdiv_spec _ SO9Cert.SC (by norm_num [SO9Cert.SC])
    push_cast at hc1 hc2
    have hdiv1 : (err : ℝ) * (err : ℝ) * (b.sum : ℝ) / (SO9Cert.SC : ℝ)
        ≤ (SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC : ℝ) := (div_le_iff₀ hSC_pos).mpr hc1
    have hdiv2 : (2 * (err : ℝ) * (b.sum : ℝ) + (SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC : ℝ))
        / (SO9Cert.SC : ℝ)
        ≤ (SO9Cert.cdiv (2 * err * b.sum + SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC) SO9Cert.SC : ℝ) :=
      (div_le_iff₀ hSC_pos).mpr hc2
    have hkey : (b.sum : ℝ) / (SO9Cert.SC : ℝ) * (2 * ((err : ℝ) / (SO9Cert.SC : ℝ))
          + ((err : ℝ) / (SO9Cert.SC : ℝ)) ^ 2)
        = (2 * (err : ℝ) * (b.sum : ℝ) + (err : ℝ) * (err : ℝ) * (b.sum : ℝ) / (SO9Cert.SC : ℝ))
          / (SO9Cert.SC : ℝ) / (SO9Cert.SC : ℝ) := by
      field_simp [hSC_pos.ne']
    rw [hkey]
    refine div_le_div_of_nonneg_right ?_ hSC_pos.le
    exact (div_le_div_of_nonneg_right (by linarith) hSC_pos.le).trans hdiv2
  -- Step 2: Connect integer formula sym5Get res.1 i j to Shat (including clamping at 0!)
  let rowV : Fin 5 → SO9Cert.V5 := sym5Row Q
  let A : ℕ := SO9Cert.wdot (rowV i) (rowV j) b + SO9Cert.SC2 * (b.sum + SO9Cert.SC)
  let B : ℕ := SO9Cert.SC * SO9Cert.wsum (rowV i) b + SO9Cert.SC * SO9Cert.wsum (rowV j) b
  have hentry_eq : sym5Get res.1 i j = (A - B) / SO9Cert.SC2 :=
    qStep_entry_eq Q err b i j
  -- Exact algebraic identity: (A : ℝ) - (B : ℝ) = SC^3 * (Shat + 1)
  have hAB_real : (A : ℝ) - (B : ℝ) = (SO9Cert.SC : ℝ) ^ 3 * (Shat + 1) := by
    have hrow_get : ∀ (l m : Fin 5), (rowV l).get m.val = sym5Get Q l m := fun l m => by
      fin_cases m <;> rfl
    have hwdot_eq : (SO9Cert.wdot (rowV i) (rowV j) b : ℝ)
        = ∑ l : Fin 5, (b.get l.val : ℝ) * (sym5Get Q i l : ℝ) * (sym5Get Q j l : ℝ) := by
      simp only [SO9Cert.wdot, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl,
        v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4, rowV, sym5Row]
      push_cast; ring
    have hwsum_eq : ∀ r : Fin 5, (SO9Cert.wsum (rowV r) b : ℝ)
        = ∑ l : Fin 5, (b.get l.val : ℝ) * (sym5Get Q r l : ℝ) := fun r => by
      simp only [SO9Cert.wsum, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl,
        v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4, rowV, sym5Row]
      push_cast; ring
    have hA_r : (A : ℝ) = (∑ l : Fin 5, (b.get l.val : ℝ) * (sym5Get Q i l : ℝ) * (sym5Get Q j l : ℝ))
        + (SO9Cert.SC : ℝ) ^ 2 * ((∑ l : Fin 5, (b.get l.val : ℝ)) + (SO9Cert.SC : ℝ)) := by
      simp only [A, Nat.cast_add, Nat.cast_mul, hwdot_eq, hSC2_eq, v5_sum_eq]; ring
    have hB_r : (B : ℝ) = (SO9Cert.SC : ℝ) * (∑ l : Fin 5, (b.get l.val : ℝ) * (sym5Get Q i l : ℝ))
        + (SO9Cert.SC : ℝ) * (∑ l : Fin 5, (b.get l.val : ℝ) * (sym5Get Q j l : ℝ)) := by
      simp only [B, Nat.cast_add, Nat.cast_mul, hwsum_eq]
    rw [hA_r, hB_r]
    have hShat_r : (SO9Cert.SC : ℝ) ^ 3 * Shat
        = ∑ l : Fin 5, (b.get l.val : ℝ) * ((sym5Get Q i l : ℝ) - (SO9Cert.SC : ℝ))
            * ((sym5Get Q j l : ℝ) - (SO9Cert.SC : ℝ)) := by
      simp only [Shat, breal, Qhat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by field_simp [hSC_pos.ne']
    rw [show (SO9Cert.SC : ℝ) ^ 3 * (Shat + 1) = (SO9Cert.SC : ℝ) ^ 3 * Shat + (SO9Cert.SC : ℝ) ^ 3 by ring,
      hShat_r]
    have hsum_expand : ∑ l : Fin 5, (b.get l.val : ℝ) * ((sym5Get Q i l : ℝ) - (SO9Cert.SC : ℝ))
          * ((sym5Get Q j l : ℝ) - (SO9Cert.SC : ℝ))
        = ∑ l : Fin 5, ((b.get l.val : ℝ) * (sym5Get Q i l : ℝ) * (sym5Get Q j l : ℝ)
            + (SO9Cert.SC : ℝ) ^ 2 * (b.get l.val : ℝ)
            - (SO9Cert.SC : ℝ) * ((b.get l.val : ℝ) * (sym5Get Q i l : ℝ))
            - (SO9Cert.SC : ℝ) * ((b.get l.val : ℝ) * (sym5Get Q j l : ℝ))) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [hsum_expand]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Now split on B ≤ A vs A < B (clamping case)!
  have he2_eq : (res.2 : ℝ) / (SO9Cert.SC : ℝ)
      = 1 / (SO9Cert.SC : ℝ)
        + (SO9Cert.cdiv (2 * err * b.sum + SO9Cert.cdiv (err * err * b.sum) SO9Cert.SC) SO9Cert.SC : ℝ)
          / (SO9Cert.SC : ℝ) := by
    simp only [res, SO9Cert.qStep, SO9Cert.qStepErr, Nat.cast_add, Nat.cast_one, add_div]
  rw [hentry_eq, he2_eq]
  by_cases hBA : B ≤ A
  · -- Non-clamping case: 0 ≤ (A - B) - SC2 * ((A - B) / SC2) < SC2
    have hdiv_le : (((A - B) / SO9Cert.SC2 : ℕ) : ℝ) * (SO9Cert.SC2 : ℝ) ≤ ((A - B : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (A - B) SO9Cert.SC2
    have hdiv_gt : ((A - B : ℕ) : ℝ) < ((((A - B) / SO9Cert.SC2 : ℕ) : ℝ) + 1) * (SO9Cert.SC2 : ℝ) := by
      have h := Nat.lt_div_mul_add (a := A - B) (b := SO9Cert.SC2) (by norm_num [SO9Cert.SC2])
      have h' : ((A - B : ℕ) : ℝ) < (((A - B) / SO9Cert.SC2 : ℕ) : ℝ) * (SO9Cert.SC2 : ℝ) + (SO9Cert.SC2 : ℝ) := by
        exact_mod_cast h
      linarith
    rw [Nat.cast_sub hBA, hAB_real, hSC2_eq] at hdiv_le hdiv_gt
    have hround : |((((A - B) / SO9Cert.SC2 : ℕ) : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ) - Shat|
        ≤ 1 / (SO9Cert.SC : ℝ) := by
      rw [abs_le]
      have h1 : (((A - B) / SO9Cert.SC2 : ℕ) : ℝ) ≤ (SO9Cert.SC : ℝ) * (Shat + 1) := by
        nlinarith [sq_pos_of_pos hSC_pos]
      have h2 : (SO9Cert.SC : ℝ) * (Shat + 1) - 1 < (((A - B) / SO9Cert.SC2 : ℕ) : ℝ) := by
        nlinarith [sq_pos_of_pos hSC_pos]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hSC_pos]
        have hmul : (-(1 / (SO9Cert.SC : ℝ)) + Shat) * (SO9Cert.SC : ℝ) = (SO9Cert.SC : ℝ) * Shat - 1 := by
          field_simp [hSC_pos.ne']; ring
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hSC_pos]
        have hmul : (1 / (SO9Cert.SC : ℝ) + Shat) * (SO9Cert.SC : ℝ) = (SO9Cert.SC : ℝ) * Shat + 1 := by
          field_simp [hSC_pos.ne']; ring
        linarith
    calc |((((A - B) / SO9Cert.SC2 : ℕ) : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ) - Q_next i j|
        = |((((((A - B) / SO9Cert.SC2 : ℕ) : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ) - Shat)
            + (Shat - Q_next i j))| := by ring_nf
      _ ≤ |((((A - B) / SO9Cert.SC2 : ℕ) : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ) - Shat|
          + |Shat - Q_next i j| := abs_add_le _ _
      _ ≤ _ := add_le_add hround hShat_err
  · -- Clamping case: A < B, so Shat + 1 < 0 ⇒ Shat < -1 ≤ Q_next i j!
    -- Clamping sets estimate to -1, which is strictly closer to Q_next i j ∈ [-1, 1] than Shat is!
    have hAB_neg : (A : ℝ) - (B : ℝ) < 0 := by
      have : A < B := not_le.mp hBA
      have : (A : ℝ) < (B : ℝ) := by exact_mod_cast this
      linarith
    have hShat_lt : Shat < -1 := by
      have hSC3 : (0 : ℝ) < (SO9Cert.SC : ℝ) ^ 3 := by positivity
      by_contra hge
      have hge' : -1 ≤ Shat := not_lt.mp hge
      have hnn : 0 ≤ (SO9Cert.SC : ℝ) ^ 3 * (Shat + 1) := mul_nonneg hSC3.le (by linarith)
      linarith [hAB_real]
    have h0 : ((A - B) / SO9Cert.SC2 : ℕ) = 0 := by
      rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hBA)), Nat.zero_div]
    rw [h0, Nat.cast_zero, zero_sub, neg_div, div_self hSC_pos.ne']
    have hQn_ge : -1 ≤ Q_next i j := (abs_le.mp (hnext_le1 i j)).1
    have hdist : |-1 - Q_next i j| ≤ |Shat - Q_next i j| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    linarith [hdist, hShat_err, show (0 : ℝ) ≤ 1 / (SO9Cert.SC : ℝ) by positivity]

/-- Iterated `qSteps` soundness: after `n` steps from `Q_0 = M_0 = s5Real * diag(a) * s5Real`,
the true matrix `Q_n = (M_0 * B_0)^{2^n - 1} * M_0` satisfies `0 ≤ Q_n ≤ I` (hence `|Q_n i j| ≤ 1`)
and `|(sym5Get Q i j - SC)/SC - Q_n i j| ≤ err / SC`. -/
private theorem qSteps_sound (a b : SO9Cert.V5)
    (ha_le : ∀ i : Fin 5, a.get i.val ≤ SO9Cert.SC)
    (hb_le : ∀ j : Fin 5, b.get j.val ≤ SO9Cert.SC) :
    let aR : Fin 5 → ℝ := fun i => (a.get i.val : ℝ) / (SO9Cert.SC : ℝ)
    let bR : Fin 5 → ℝ := fun j => (b.get j.val : ℝ) / (SO9Cert.SC : ℝ)
    let M0 : Matrix (Fin 5) (Fin 5) ℝ := s5Real * Matrix.diagonal aR * s5Real
    let B0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal bR
    ∀ n : ℕ,
      let q1 := SO9Cert.qStep SO9Cert.s5Shifted 1 a
      let res := SO9Cert.qSteps n q1.1 q1.2 b
      let Qn := (M0 * B0) ^ (2 ^ n - 1) * M0
      (∀ i j, Qn i j = Qn j i) ∧
      (∀ i j, |Qn i j| ≤ 1) ∧
      (∀ i j, |(((sym5Get res.1 i j : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)) - Qn i j|
        ≤ (res.2 : ℝ) / (SO9Cert.SC : ℝ)) := by
  intro aR bR M0 B0
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have haR_nn : ∀ i, 0 ≤ aR i := fun i => by positivity
  have haR_le1 : ∀ i, aR i ≤ 1 := fun i => (div_le_one hSC_pos).mpr (by exact_mod_cast ha_le i)
  have hbR_nn : ∀ j, 0 ≤ bR j := fun j => by positivity
  have hbR_le1 : ∀ j, bR j ≤ 1 := fun j => (div_le_one hSC_pos).mpr (by exact_mod_cast hb_le j)
  have hS5_sym : ∀ i j : Fin 5, s5Real i j = s5Real j i := s5Real_symm_entry
  have hS5_h : s5Matᴴ = s5Mat := s5Mat_conjTranspose
  -- Helper: if 0 ≤ Q ≤ I (complex PSD) and 0 ≤ D ≤ I (diagonal), then 0 ≤ Q * D * Q ≤ I!
  have hstep_psd_le1 : ∀ (Q : Matrix (Fin 5) (Fin 5) ℝ) (d : Fin 5 → ℝ),
      (Q.map ((↑) : ℝ → ℂ)).PosSemidef →
      ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Q.map ((↑) : ℝ → ℂ)).PosSemidef →
      (∀ l, 0 ≤ d l) → (∀ l, d l ≤ 1) →
      ((Q * Matrix.diagonal d * Q).map ((↑) : ℝ → ℂ)).PosSemidef ∧
      ((1 : Matrix (Fin 5) (Fin 5) ℂ) - (Q * Matrix.diagonal d * Q).map ((↑) : ℝ → ℂ)).PosSemidef := by
    intro Q d hQ_psd hQ_le1 hd0 hd1
    set QC := Q.map ((↑) : ℝ → ℂ)
    set DC := Matrix.diagonal fun l : Fin 5 => (d l : ℂ)
    have hQC_h : QCᴴ = QC := hQ_psd.1.eq
    have hprod : (Q * Matrix.diagonal d * Q).map ((↑) : ℝ → ℂ) = QCᴴ * DC * QC := by
      rw [hQC_h, mat_mul_map_ofReal, mat_mul_map_ofReal, diagonal_map_ofReal]
    rw [hprod]
    have hD_psd : DC.PosSemidef := Matrix.PosSemidef.diagonal fun l => Complex.zero_le_real.mpr (hd0 l)
    have hD_le1 : ((1 : Matrix (Fin 5) (Fin 5) ℂ) - DC).PosSemidef := by
      have hEq : (1 : Matrix (Fin 5) (Fin 5) ℂ) - DC = Matrix.diagonal fun l => ((1 - d l : ℝ) : ℂ) := by
        ext i j; by_cases h : i = j
        · subst h; simp [DC]
        · simp [DC, h]
      rw [hEq]; exact Matrix.PosSemidef.diagonal fun l => Complex.zero_le_real.mpr (by linarith [hd1 l])
    refine ⟨hD_psd.conjTranspose_mul_mul_same QC, ?_⟩
    set Qhalf := matPow QC (1 / 2)
    have hQh_h : Qhalfᴴ = Qhalf := (matPow_isHermitian QC _).eq
    have hQh_sq : Qhalf * Qhalf = QC := by
      rw [show Qhalf = matPow QC (1 / 2) from rfl, ← matPow_add hQ_psd,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matPow_one hQ_psd]
    have hQh_comm : Qhalf * QC = QC * Qhalf := by
      rw [← hQh_sq, Matrix.mul_assoc]
    have hQh_mul_QC_mul_Qh : Qhalf * QC * Qhalf = QC * QC := by
      calc Qhalf * QC * Qhalf = Qhalf * (QC * Qhalf) := by rw [Matrix.mul_assoc]
        _ = Qhalf * (Qhalf * QC) := by rw [hQh_comm]
        _ = (Qhalf * Qhalf) * QC := by rw [Matrix.mul_assoc]
        _ = QC * QC := by rw [hQh_sq]
    have h1mQ2 : ((1 : Matrix (Fin 5) (Fin 5) ℂ) - QCᴴ * QC).PosSemidef := by
      have hdecomp : (1 : Matrix (Fin 5) (Fin 5) ℂ) - QCᴴ * QC
          = ((1 : Matrix (Fin 5) (Fin 5) ℂ) - QC)
            + Qhalfᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) - QC) * Qhalf := by
        rw [hQC_h, hQh_h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQh_sq, hQh_mul_QC_mul_Qh]
        abel
      rw [hdecomp]
      exact hQ_le1.add (hQ_le1.conjTranspose_mul_mul_same Qhalf)
    have hdecomp2 : (1 : Matrix (Fin 5) (Fin 5) ℂ) - QCᴴ * DC * QC
        = ((1 : Matrix (Fin 5) (Fin 5) ℂ) - QCᴴ * QC)
          + QCᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) - DC) * QC := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
    rw [hdecomp2]
    exact h1mQ2.add (hD_le1.conjTranspose_mul_mul_same QC)
  -- Base case: M0 satisfies 0 ≤ M0 ≤ I
  have hM0_psd_le1 : (M0.map ((↑) : ℝ → ℂ)).PosSemidef ∧
      ((1 : Matrix (Fin 5) (Fin 5) ℂ) - M0.map ((↑) : ℝ → ℂ)).PosSemidef := by
    have hM0_eq : M0.map ((↑) : ℝ → ℂ) = s5Matᴴ * (Matrix.diagonal fun i => (aR i : ℂ)) * s5Mat := by
      rw [hS5_h, show M0 = s5Real * Matrix.diagonal aR * s5Real from rfl,
        mat_mul_map_ofReal, mat_mul_map_ofReal, diagonal_map_ofReal]; rfl
    have h1_eq : (1 : Matrix (Fin 5) (Fin 5) ℂ) = s5Matᴴ * (1 : Matrix (Fin 5) (Fin 5) ℂ) * s5Mat := by
      rw [Matrix.mul_one, s5Mat_isUnitary.2]
    rw [hM0_eq]
    refine ⟨(Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (haR_nn i)).conjTranspose_mul_mul_same s5Mat, ?_⟩
    have hsub_eq : (1 : Matrix (Fin 5) (Fin 5) ℂ) - s5Matᴴ * (Matrix.diagonal fun i => (aR i : ℂ)) * s5Mat
        = s5Matᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Matrix.diagonal fun i => (aR i : ℂ)) * s5Mat := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← h1_eq]
    rw [hsub_eq]
    have hsub : ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Matrix.diagonal fun i => (aR i : ℂ)).PosSemidef := by
      have hEq : (1 : Matrix (Fin 5) (Fin 5) ℂ) - (Matrix.diagonal fun i => (aR i : ℂ))
          = Matrix.diagonal fun i => ((1 - aR i : ℝ) : ℂ) := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [hEq]; exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (by linarith [haR_le1 i])
    exact hsub.conjTranspose_mul_mul_same s5Mat
  -- Prove invariant by induction on n for arbitrary initial (Q0, e0) approximating M0!
  have hinv_gen : ∀ (Q0 : SO9Cert.Sym5) (e0 : ℕ),
      (∀ i j, |(((sym5Get Q0 i j : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)) - M0 i j|
        ≤ (e0 : ℝ) / (SO9Cert.SC : ℝ)) →
      ∀ n : ℕ,
        let res := SO9Cert.qSteps n Q0 e0 b
        let Qn := (M0 * B0) ^ (2 ^ n - 1) * M0
        (Qn.map ((↑) : ℝ → ℂ)).PosSemidef ∧
        ((1 : Matrix (Fin 5) (Fin 5) ℂ) - Qn.map ((↑) : ℝ → ℂ)).PosSemidef ∧
        (∀ i j, |(((sym5Get res.1 i j : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)) - Qn i j|
          ≤ (res.2 : ℝ) / (SO9Cert.SC : ℝ)) := by
    intro Q0 e0 hQ0_err n
    induction n with
    | zero =>
      have h0_eq : (M0 * B0) ^ (2 ^ 0 - 1) * M0 = M0 := by simp
      refine ⟨by rw [h0_eq]; exact hM0_psd_le1.1, by rw [h0_eq]; exact hM0_psd_le1.2, ?_⟩
      intro i j
      rw [h0_eq]
      exact hQ0_err i j
    | succ n ih =>
      have hiter_comm : ∀ {α β : Type} (f : α → β → α × β) (m : ℕ) (x : α) (y : β),
          SO9Cert.iterPair f (m + 1) x y = f (SO9Cert.iterPair f m x y).1 (SO9Cert.iterPair f m x y).2 := by
        intro α β f m; induction m with
        | zero => intro x y; rfl
        | succ m ihm => intro x y; exact ihm (f x y).1 (f x y).2
      have hcomm : ∀ (m : ℕ) (Q : SO9Cert.Sym5) (e : ℕ),
          SO9Cert.qSteps (m + 1) Q e b
            = SO9Cert.qStep (SO9Cert.qSteps m Q e b).1 (SO9Cert.qSteps m Q e b).2 b :=
        fun m Q e => hiter_comm (fun Q e => SO9Cert.qStep Q e b) m Q e
      obtain ⟨hpsd, hle1, herr⟩ := ih
      set Qn := (M0 * B0) ^ (2 ^ n - 1) * M0
      have hQnext_eq : Qn * B0 * Qn = (M0 * B0) ^ (2 ^ (n + 1) - 1) * M0 := by
        have hexp : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 1 + (2 ^ n - 1) := by
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        calc Qn * B0 * Qn
            = ((M0 * B0) ^ (2 ^ n - 1) * (M0 * B0)) * ((M0 * B0) ^ (2 ^ n - 1) * M0) := by
              simp only [Qn, Matrix.mul_assoc]
          _ = (M0 * B0) ^ ((2 ^ n - 1) + 1) * (M0 * B0) ^ (2 ^ n - 1) * M0 := by
              rw [← pow_succ]; simp only [Matrix.mul_assoc]
          _ = (M0 * B0) ^ (2 ^ (n + 1) - 1) * M0 := by rw [← pow_add, hexp]
      obtain ⟨hpsd', hle1'⟩ := hstep_psd_le1 Qn bR hpsd hle1 hbR_nn hbR_le1
      rw [hQnext_eq] at hpsd' hle1'
      have hsym_n : ∀ i j, Qn i j = Qn j i := fun i j => by
        have h := congrFun (congrFun hpsd.1.eq j) i
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at h
        exact Complex.ofReal_injective h
      have hstep := qStep_sound
        (SO9Cert.qSteps n Q0 e0 b).1 (SO9Cert.qSteps n Q0 e0 b).2
        b Qn hsym_n (fun i j => real_symm_entry_abs_le_one hpsd hle1 i j) herr hb_le
        (fun i j => by rw [show Qn * Matrix.diagonal _ * Qn = (M0 * B0) ^ (2 ^ (n + 1) - 1) * M0 from hQnext_eq]; exact real_symm_entry_abs_le_one hpsd' hle1' i j)
      refine ⟨hpsd', hle1', ?_⟩
      intro i j
      rw [hcomm, ← hQnext_eq]
      exact hstep i j
  have hM0_le1 : ∀ i j, |M0 i j| ≤ 1 := fun i j =>
    real_symm_entry_abs_le_one hM0_psd_le1.1 hM0_psd_le1.2 i j
  have hS5_le1 : ∀ i j : Fin 5, |s5Real i j| ≤ 1 := fun i j => by
    have hS5_col : (s5Real * s5Real) i i = 1 := by rw [s5Real_mul_self]; simp
    have hsq : s5Real i j ^ 2 ≤ 1 := by
      have hsum : ∑ l : Fin 5, s5Real i l ^ 2 = 1 := by
        rw [← hS5_col, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => by rw [hS5_sym l i]; ring
      have hle := Finset.single_le_sum (f := fun l : Fin 5 => s5Real i l ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      linarith
    nlinarith [sq_abs (s5Real i j), abs_nonneg (s5Real i j)]
  have hq1_err := qStep_sound SO9Cert.s5Shifted 1 a s5Real hS5_sym hS5_le1
    (fun i j => by simpa using s5Shifted_approx i j) ha_le hM0_le1
  intro n
  obtain ⟨hpsd, hle1, herr⟩ := hinv_gen (SO9Cert.qStep SO9Cert.s5Shifted 1 a).1
    (SO9Cert.qStep SO9Cert.s5Shifted 1 a).2 hq1_err n
  refine ⟨fun i j => ?_, fun i j => real_symm_entry_abs_le_one hpsd hle1 i j, herr⟩
  have h := congrFun (congrFun hpsd.1.eq j) i
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.ofReal_injective h

private lemma checkVertex_unpack (a bSmall : SO9Cert.V5) (k M_u : ℕ)
    (bSc : SO9Cert.V5)
    (hbSc : bSc = ⟨bSmall.a0 * SO9Cert.BMult, bSmall.a1 * SO9Cert.BMult,
       bSmall.a2 * SO9Cert.BMult, bSmall.a3 * SO9Cert.BMult, bSmall.a4 * SO9Cert.BMult⟩)
    (q1 : SO9Cert.Sym5) (e1 : ℕ) (hq1 : SO9Cert.qStep SO9Cert.s5Shifted 1 a = (q1, e1))
    (Q : SO9Cert.Sym5) (err : ℕ)
    (hres : SO9Cert.qSteps (SO9Cert.stepsOfK k) q1 e1 bSc = (Q, err))
    (errD : ℕ)
    (herrD : errD = 1 + SO9Cert.cdiv (2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC) SO9Cert.SC)
    (d0 d1 d2 d3 d4 : ℕ)
    (hd0 : d0 = (bSc.a0 * SO9Cert.sqDiff Q.m00 + bSc.a1 * SO9Cert.sqDiff Q.m01 + bSc.a2 * SO9Cert.sqDiff Q.m02 +
      bSc.a3 * SO9Cert.sqDiff Q.m03 + bSc.a4 * SO9Cert.sqDiff Q.m04) / SO9Cert.SC2)
    (hd1 : d1 = (bSc.a0 * SO9Cert.sqDiff Q.m01 + bSc.a1 * SO9Cert.sqDiff Q.m11 + bSc.a2 * SO9Cert.sqDiff Q.m12 +
      bSc.a3 * SO9Cert.sqDiff Q.m13 + bSc.a4 * SO9Cert.sqDiff Q.m14) / SO9Cert.SC2)
    (hd2 : d2 = (bSc.a0 * SO9Cert.sqDiff Q.m02 + bSc.a1 * SO9Cert.sqDiff Q.m12 + bSc.a2 * SO9Cert.sqDiff Q.m22 +
      bSc.a3 * SO9Cert.sqDiff Q.m23 + bSc.a4 * SO9Cert.sqDiff Q.m24) / SO9Cert.SC2)
    (hd3 : d3 = (bSc.a0 * SO9Cert.sqDiff Q.m03 + bSc.a1 * SO9Cert.sqDiff Q.m13 + bSc.a2 * SO9Cert.sqDiff Q.m23 +
      bSc.a3 * SO9Cert.sqDiff Q.m33 + bSc.a4 * SO9Cert.sqDiff Q.m34) / SO9Cert.SC2)
    (hd4 : d4 = (bSc.a0 * SO9Cert.sqDiff Q.m04 + bSc.a1 * SO9Cert.sqDiff Q.m14 + bSc.a2 * SO9Cert.sqDiff Q.m24 +
      bSc.a3 * SO9Cert.sqDiff Q.m34 + bSc.a4 * SO9Cert.sqDiff Q.m44) / SO9Cert.SC2)
    (valLo valHi sv gCap : ℕ)
    (hvalLo : valLo = (bSmall.a0 * (d0 - errD) + bSmall.a1 * (d1 - errD) + bSmall.a2 * (d2 - errD) +
      bSmall.a3 * (d3 - errD) + bSmall.a4 * (d4 - errD)) / SO9Cert.BScale)
    (hvalHi : valHi = SO9Cert.cdiv (bSmall.a0 * (d0 + errD + 1) + bSmall.a1 * (d1 + errD + 1) +
      bSmall.a2 * (d2 + errD + 1) + bSmall.a3 * (d3 + errD + 1) +
      bSmall.a4 * (d4 + errD + 1)) SO9Cert.BScale)
    (hsv : sv = 2 * (bSmall.a0 * SO9Cert.powKm1 bSmall.a0 k) + bSmall.a1 * SO9Cert.powKm1 bSmall.a1 k +
      bSmall.a2 * SO9Cert.powKm1 bSmall.a2 k + bSmall.a3 * SO9Cert.powKm1 bSmall.a3 k +
      bSmall.a4 * SO9Cert.powKm1 bSmall.a4 k)
    (hgCap : gCap = SO9Cert.cdiv (SO9Cert.knapsackCap
      ⟨SO9Cert.cdiv (sv * (d0 + errD + 1)) (2 * SO9Cert.powKm1 bSmall.a0 k * SO9Cert.BScale),
       SO9Cert.cdiv (sv * (d1 + errD + 1)) (SO9Cert.powKm1 bSmall.a1 k * SO9Cert.BScale),
       SO9Cert.cdiv (sv * (d2 + errD + 1)) (SO9Cert.powKm1 bSmall.a2 k * SO9Cert.BScale),
       SO9Cert.cdiv (sv * (d3 + errD + 1)) (SO9Cert.powKm1 bSmall.a3 k * SO9Cert.BScale),
       SO9Cert.cdiv (sv * (d4 + errD + 1)) (SO9Cert.powKm1 bSmall.a4 k * SO9Cert.BScale)⟩ M_u) SO9Cert.UScale)
    (hok : SO9Cert.checkVertex a bSmall k M_u = true) :
    (SO9Cert.validK k && SO9Cert.leB a.a0 SO9Cert.SC && SO9Cert.leB a.a1 SO9Cert.SC &&
     SO9Cert.leB a.a2 SO9Cert.SC && SO9Cert.leB a.a3 SO9Cert.SC && SO9Cert.leB a.a4 SO9Cert.SC &&
     SO9Cert.leB 1 bSmall.a0 && SO9Cert.leB bSmall.a0 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a1 && SO9Cert.leB bSmall.a1 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a2 && SO9Cert.leB bSmall.a2 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a3 && SO9Cert.leB bSmall.a3 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a4 && SO9Cert.leB bSmall.a4 SO9Cert.BScale) = true ∧
    0 < valLo ∧
    SO9Cert.powK ((k - 1) * valLo + gCap) k * SO9Cert.powK SO9Cert.BScale k * SO9Cert.TargetDen
      ≤ SO9Cert.powK k k * SO9Cert.powKm1 valLo k * sv * SO9Cert.SC * SO9Cert.TargetNum ∧
    SO9Cert.powK ((k - 1) * valHi + gCap) k * SO9Cert.powK SO9Cert.BScale k * SO9Cert.TargetDen
      ≤ SO9Cert.powK k k * SO9Cert.powKm1 valHi k * sv * SO9Cert.SC * SO9Cert.TargetNum := by
  subst hbSc herrD hd0 hd1 hd2 hd3 hd4 hvalLo hvalHi hsv hgCap
  unfold SO9Cert.checkVertex at hok
  by_cases hpre : (SO9Cert.validK k && SO9Cert.leB a.a0 SO9Cert.SC && SO9Cert.leB a.a1 SO9Cert.SC &&
     SO9Cert.leB a.a2 SO9Cert.SC && SO9Cert.leB a.a3 SO9Cert.SC && SO9Cert.leB a.a4 SO9Cert.SC &&
     SO9Cert.leB 1 bSmall.a0 && SO9Cert.leB bSmall.a0 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a1 && SO9Cert.leB bSmall.a1 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a2 && SO9Cert.leB bSmall.a2 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a3 && SO9Cert.leB bSmall.a3 SO9Cert.BScale &&
     SO9Cert.leB 1 bSmall.a4 && SO9Cert.leB bSmall.a4 SO9Cert.BScale) = true
  · simp only [hpre, ↓reduceIte] at hok
    rw [hq1] at hok
    dsimp only [] at hok
    rw [hres] at hok
    dsimp only [] at hok
    split_ifs at hok with hpos
    simp only [Bool.and_eq_true, leB_eq_true, ltB_eq_true] at hpos hok
    exact ⟨hpre, hpos, hok.1, hok.2⟩
  · simp only [hpre] at hok; cases hok

/-- **Soundness of `checkVertex a bSmall k M_u`:**
If `checkVertex a bSmall k M_u = true`, then for every `v ∈ Δ₅` with `∀ j, v j ≤ M_u / UScale`,
`ladder5A (fun i => a.get i / SC) v k ≤ TargetNum / TargetDen`. -/
private theorem checkVertex_sound (a bSmall : SO9Cert.V5) (k M_u : ℕ)
    (hok : SO9Cert.checkVertex a bSmall k M_u = true)
    (v : Fin 5 → ℝ) (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1)
    (hv_cap : ∀ j, v j ≤ (M_u : ℝ) / (SO9Cert.UScale : ℝ)) :
    ladder5A (fun i => (a.get i.val : ℝ) / (SO9Cert.SC : ℝ)) v k
      ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
  let bSc : SO9Cert.V5 :=
    ⟨bSmall.a0 * SO9Cert.BMult, bSmall.a1 * SO9Cert.BMult, bSmall.a2 * SO9Cert.BMult,
     bSmall.a3 * SO9Cert.BMult, bSmall.a4 * SO9Cert.BMult⟩
  rcases hq1 : SO9Cert.qStep SO9Cert.s5Shifted 1 a with ⟨q1, e1⟩
  rcases hres : SO9Cert.qSteps (SO9Cert.stepsOfK k) q1 e1 bSc with ⟨Q, err⟩
  let errD : ℕ := 1 + SO9Cert.cdiv (2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC) SO9Cert.SC
  let diagRow : SO9Cert.V5 → ℕ := fun u =>
    (bSc.a0 * SO9Cert.sqDiff u.a0 + bSc.a1 * SO9Cert.sqDiff u.a1 + bSc.a2 * SO9Cert.sqDiff u.a2 +
     bSc.a3 * SO9Cert.sqDiff u.a3 + bSc.a4 * SO9Cert.sqDiff u.a4) / SO9Cert.SC2
  let dNat : Fin 5 → ℕ := fun j =>
    diagRow ⟨sym5Get Q j 0, sym5Get Q j 1, sym5Get Q j 2, sym5Get Q j 3, sym5Get Q j 4⟩
  let valLo : ℕ := (bSmall.a0 * (dNat 0 - errD) + bSmall.a1 * (dNat 1 - errD)
    + bSmall.a2 * (dNat 2 - errD) + bSmall.a3 * (dNat 3 - errD)
    + bSmall.a4 * (dNat 4 - errD)) / SO9Cert.BScale
  let valHi : ℕ := SO9Cert.cdiv (bSmall.a0 * (dNat 0 + errD + 1) + bSmall.a1 * (dNat 1 + errD + 1)
    + bSmall.a2 * (dNat 2 + errD + 1) + bSmall.a3 * (dNat 3 + errD + 1)
    + bSmall.a4 * (dNat 4 + errD + 1)) SO9Cert.BScale
  let sv : ℕ := 2 * (bSmall.a0 * SO9Cert.powKm1 bSmall.a0 k)
    + bSmall.a1 * SO9Cert.powKm1 bSmall.a1 k + bSmall.a2 * SO9Cert.powKm1 bSmall.a2 k
    + bSmall.a3 * SO9Cert.powKm1 bSmall.a3 k + bSmall.a4 * SO9Cert.powKm1 bSmall.a4 k
  let gV : SO9Cert.V5 :=
    ⟨SO9Cert.cdiv (sv * (dNat 0 + errD + 1)) (2 * SO9Cert.powKm1 bSmall.a0 k * SO9Cert.BScale),
     SO9Cert.cdiv (sv * (dNat 1 + errD + 1)) (SO9Cert.powKm1 bSmall.a1 k * SO9Cert.BScale),
     SO9Cert.cdiv (sv * (dNat 2 + errD + 1)) (SO9Cert.powKm1 bSmall.a2 k * SO9Cert.BScale),
     SO9Cert.cdiv (sv * (dNat 3 + errD + 1)) (SO9Cert.powKm1 bSmall.a3 k * SO9Cert.BScale),
     SO9Cert.cdiv (sv * (dNat 4 + errD + 1)) (SO9Cert.powKm1 bSmall.a4 k * SO9Cert.BScale)⟩
  let gCap : ℕ := SO9Cert.cdiv (SO9Cert.knapsackCap gV M_u) SO9Cert.UScale
  obtain ⟨hpre, hvalLo_gt0, hok_lo, hok_hi⟩ :=
    checkVertex_unpack a bSmall k M_u bSc rfl q1 e1 hq1 Q err hres errD rfl
      (dNat 0) (dNat 1) (dNat 2) (dNat 3) (dNat 4) rfl rfl rfl rfl rfl
      valLo valHi sv gCap rfl rfl rfl rfl hok
  simp only [Bool.and_eq_true, leB_eq_true, SO9Cert.validK, Bool.or_eq_true, eqB_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_val, ha0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, hb0_lo⟩, hb0_hi⟩, hb1_lo⟩, hb1_hi⟩,
    hb2_lo⟩, hb2_hi⟩, hb3_lo⟩, hb3_hi⟩, hb4_lo⟩, hb4_hi⟩ := hpre
  have hk2 : 2 ≤ k := by rcases hk_val with ((rfl | rfl) | rfl) | rfl <;> omega
  have hk1 : 1 ≤ k := by omega
  have hsteps_eq : 2 ^ (SO9Cert.stepsOfK k) * 2 = k := by
    rcases hk_val with ((rfl | rfl) | rfl) | rfl <;> rfl
  have ha_le : ∀ i : Fin 5, a.get i.val ≤ SO9Cert.SC := fun i => by
    fin_cases i <;> simp [SO9Cert.V5.get, ha0, ha1, ha2, ha3, ha4]
  have hb_lo : ∀ j : Fin 5, 1 ≤ bSmall.get j.val := fun j => by
    fin_cases j <;> simp [SO9Cert.V5.get, hb0_lo, hb1_lo, hb2_lo, hb3_lo, hb4_lo]
  have hb_hi : ∀ j : Fin 5, bSmall.get j.val ≤ SO9Cert.BScale := fun j => by
    fin_cases j <;> simp [SO9Cert.V5.get, hb0_hi, hb1_hi, hb2_hi, hb3_hi, hb4_hi]
  have hbSc_get : ∀ j : Fin 5, bSc.get j.val = bSmall.get j.val * SO9Cert.BMult :=
    v5_mk_get (fun i => bSmall.get i * SO9Cert.BMult)
  have hbSc_le : ∀ j : Fin 5, bSc.get j.val ≤ SO9Cert.SC := fun j => by
    rw [hbSc_get j]
    have := hb_hi j
    have hmul : SO9Cert.BScale * SO9Cert.BMult = SO9Cert.SC := by
      norm_num [SO9Cert.BScale, SO9Cert.BMult, SO9Cert.SC]
    calc bSmall.get j.val * SO9Cert.BMult ≤ SO9Cert.BScale * SO9Cert.BMult := Nat.mul_le_mul_right _ this
      _ = SO9Cert.SC := hmul
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have hBS_pos : (0 : ℝ) < (SO9Cert.BScale : ℝ) := by norm_num [SO9Cert.BScale]
  have hU_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  have hTD_pos : (0 : ℝ) < (SO9Cert.TargetDen : ℝ) := by norm_num [SO9Cert.TargetDen]
  let aR : Fin 5 → ℝ := fun i => (a.get i.val : ℝ) / (SO9Cert.SC : ℝ)
  let bR : Fin 5 → ℝ := fun j => (bSmall.get j.val : ℝ) / (SO9Cert.BScale : ℝ)
  have hbR_eq : ∀ j : Fin 5, (bSc.get j.val : ℝ) / (SO9Cert.SC : ℝ) = bR j := fun j => by
    rw [hbSc_get j]; dsimp only [bR]; push_cast
    have hmul : (SO9Cert.BScale : ℝ) * (SO9Cert.BMult : ℝ) = (SO9Cert.SC : ℝ) := by
      norm_num [SO9Cert.BScale, SO9Cert.BMult, SO9Cert.SC]
    rw [← hmul]; field_simp [hBS_pos.ne', (by norm_num [SO9Cert.BMult] : (SO9Cert.BMult : ℝ) ≠ 0)]
    exact mul_div_cancel_right₀ _ (by norm_num [SO9Cert.BMult] : (SO9Cert.BMult : ℝ) ≠ 0)
  have hbR_pos : ∀ j : Fin 5, 0 < bR j := fun j =>
    div_pos (by exact_mod_cast hb_lo j) hBS_pos
  -- Get Qn error bound from qSteps_sound
  set n := SO9Cert.stepsOfK k
  obtain ⟨hQn_sym, hQn_le1, hQn_err⟩ := qSteps_sound a bSc ha_le hbSc_le n
  rw [hq1, hres] at hQn_err
  let M0 : Matrix (Fin 5) (Fin 5) ℝ := s5Real * Matrix.diagonal aR * s5Real
  let B0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal bR
  let Qn : Matrix (Fin 5) (Fin 5) ℝ := (M0 * B0) ^ (2 ^ n - 1) * M0
  have hQn_eq_bR : (M0 * Matrix.diagonal (fun j : Fin 5 => (bSc.get j.val : ℝ) / (SO9Cert.SC : ℝ))) ^ (2 ^ n - 1) * M0 = Qn := by
    simp only [Qn, B0, hbR_eq]
  rw [hQn_eq_bR] at hQn_sym hQn_le1 hQn_err
  -- True diagonal entries D_j = ((M0 * B0)^{k-1} * M0) j j = (Qn * B0 * Qn) j j = ∑ l, bR l * (Qn j l)^2
  let D : Fin 5 → ℝ := fun j => (((M0 * B0) ^ (k - 1) * M0) j j)
  have hD_eq : ∀ j : Fin 5, D j = ∑ l : Fin 5, bR l * (Qn j l) ^ 2 := fun j => by
    have hpow : Qn * B0 * Qn = (M0 * B0) ^ (k - 1) * M0 := by
      have hexp : k - 1 = (2 ^ n - 1) + 1 + (2 ^ n - 1) := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      calc Qn * B0 * Qn
          = ((M0 * B0) ^ (2 ^ n - 1) * (M0 * B0)) * ((M0 * B0) ^ (2 ^ n - 1) * M0) := by
            simp only [Qn, Matrix.mul_assoc]
        _ = (M0 * B0) ^ ((2 ^ n - 1) + 1) * (M0 * B0) ^ (2 ^ n - 1) * M0 := by
            rw [← pow_succ]; simp only [Matrix.mul_assoc]
        _ = (M0 * B0) ^ (k - 1) * M0 := by rw [← pow_add, hexp]
    dsimp only [D]; rw [← hpow]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, hQn_sym l j]
    ring
  -- Bound each D j between dLo_j / SC and dHi_j / SC
  have hD_bracket : ∀ j : Fin 5,
      (((dNat j - errD : ℕ) : ℝ) / (SO9Cert.SC : ℝ)) ≤ D j ∧
      D j ≤ (((dNat j + errD + 1 : ℕ) : ℝ) / (SO9Cert.SC : ℝ)) := by
    intro j
    let Qhat : Fin 5 → ℝ := fun l => ((sym5Get Q j l : ℝ) - (SO9Cert.SC : ℝ)) / (SO9Cert.SC : ℝ)
    set Shat : ℝ := ∑ l : Fin 5, bR l * (Qhat l) ^ 2
    -- 1. |Shat - D j| ≤ (errD - 1) / SC
    have hShat_err : |Shat - D j|
        ≤ (SO9Cert.cdiv (2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC) SO9Cert.SC : ℝ)
          / (SO9Cert.SC : ℝ) := by
      rw [hD_eq j]
      have hdiff : Shat - ∑ l : Fin 5, bR l * Qn j l ^ 2
          = ∑ l : Fin 5, bR l * (2 * (Qhat l - Qn j l) * Qn j l + (Qhat l - Qn j l) ^ 2) := by
        dsimp only [Shat]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hdiff]
      have htri : |∑ l : Fin 5, bR l * (2 * (Qhat l - Qn j l) * Qn j l + (Qhat l - Qn j l) ^ 2)|
          ≤ ∑ l : Fin 5, bR l * (2 * ((err : ℝ) / (SO9Cert.SC : ℝ)) + ((err : ℝ) / (SO9Cert.SC : ℝ)) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, abs_of_nonneg (hbR_pos l).le]
        refine mul_le_mul_of_nonneg_left ?_ (hbR_pos l).le
        have h1 := hQn_err j l
        have h2 := hQn_le1 j l
        calc |2 * (Qhat l - Qn j l) * Qn j l + (Qhat l - Qn j l) ^ 2|
            ≤ |2 * (Qhat l - Qn j l) * Qn j l| + |(Qhat l - Qn j l) ^ 2| := abs_add_le _ _
          _ = 2 * |Qhat l - Qn j l| * |Qn j l| + |Qhat l - Qn j l| ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
          _ ≤ 2 * ((err : ℝ) / (SO9Cert.SC : ℝ)) * 1 + ((err : ℝ) / (SO9Cert.SC : ℝ)) ^ 2 := by
                have ha := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                have hb' := pow_le_pow_left₀ (abs_nonneg _) h1 2
                linarith
          _ = _ := by ring
      refine htri.trans ?_
      rw [← Finset.sum_mul]
      have hsum_b : ∑ l : Fin 5, bR l = (bSc.sum : ℝ) / (SO9Cert.SC : ℝ) := by
        simp_rw [← hbR_eq, ← Finset.sum_div, v5_sum_eq]
      rw [hsum_b]
      have hc1 : ((err * err * bSc.sum : ℕ) : ℝ)
          ≤ (SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC : ℝ) * (SO9Cert.SC : ℝ) := by
        exact_mod_cast cdiv_spec _ SO9Cert.SC (by norm_num [SO9Cert.SC])
      have hc2 : ((2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC : ℕ) : ℝ)
          ≤ (SO9Cert.cdiv (2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC) SO9Cert.SC : ℝ)
            * (SO9Cert.SC : ℝ) := by
        exact_mod_cast cdiv_spec _ SO9Cert.SC (by norm_num [SO9Cert.SC])
      push_cast at hc1 hc2
      have hdiv1 : (err : ℝ) * (err : ℝ) * (bSc.sum : ℝ) / (SO9Cert.SC : ℝ)
          ≤ (SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC : ℝ) := (div_le_iff₀ hSC_pos).mpr hc1
      have hdiv2 : (2 * (err : ℝ) * (bSc.sum : ℝ) + (SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC : ℝ))
          / (SO9Cert.SC : ℝ)
          ≤ (SO9Cert.cdiv (2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC) SO9Cert.SC : ℝ) :=
        (div_le_iff₀ hSC_pos).mpr hc2
      have hkey : (bSc.sum : ℝ) / (SO9Cert.SC : ℝ)
            * (2 * ((err : ℝ) / (SO9Cert.SC : ℝ)) + ((err : ℝ) / (SO9Cert.SC : ℝ)) ^ 2)
          = (2 * (err : ℝ) * (bSc.sum : ℝ) + (err : ℝ) * (err : ℝ) * (bSc.sum : ℝ) / (SO9Cert.SC : ℝ))
            / (SO9Cert.SC : ℝ) / (SO9Cert.SC : ℝ) := by
        field_simp [hSC_pos.ne']
      rw [hkey]
      refine div_le_div_of_nonneg_right ?_ hSC_pos.le
      exact (div_le_div_of_nonneg_right (by linarith only [hdiv1]) hSC_pos.le).trans hdiv2
    -- 2. Relate dNat j / SC to Shat: dNat j / SC ≤ Shat < (dNat j + 1) / SC
    have hsqDiff_r : ∀ x : ℕ, (SO9Cert.sqDiff x : ℝ) = ((x : ℝ) - (SO9Cert.SC : ℝ)) ^ 2 := fun x => by
      unfold SO9Cert.sqDiff
      split_ifs with h
      · rw [Nat.cast_mul, Nat.cast_sub h]; ring
      · have hlt : x ≤ SO9Cert.SC := by omega
        rw [Nat.cast_mul, Nat.cast_sub hlt]; ring
    set numD : ℕ := bSc.a0 * SO9Cert.sqDiff (sym5Get Q j 0) + bSc.a1 * SO9Cert.sqDiff (sym5Get Q j 1)
      + bSc.a2 * SO9Cert.sqDiff (sym5Get Q j 2) + bSc.a3 * SO9Cert.sqDiff (sym5Get Q j 3)
      + bSc.a4 * SO9Cert.sqDiff (sym5Get Q j 4)
    have hnumD_r : (numD : ℝ) = (SO9Cert.SC : ℝ) ^ 3 * Shat := by
      simp only [numD, Nat.cast_add, Nat.cast_mul, hsqDiff_r, Shat, Fin.sum_univ_five]
      simp_rw [← hbR_eq]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl,
        v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4, Qhat]
      field_simp [hSC_pos.ne']
    have hSC2_eq : (SO9Cert.SC2 : ℝ) = (SO9Cert.SC : ℝ) * (SO9Cert.SC : ℝ) := by
      norm_num [SO9Cert.SC, SO9Cert.SC2]
    have hd_lo : (dNat j : ℝ) / (SO9Cert.SC : ℝ) ≤ Shat := by
      have h1 : (dNat j : ℝ) * (SO9Cert.SC2 : ℝ) ≤ (numD : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self numD SO9Cert.SC2
      rw [hnumD_r, hSC2_eq] at h1
      rw [div_le_iff₀ hSC_pos]; nlinarith [sq_pos_of_pos hSC_pos]
    have hd_hi : Shat < ((dNat j : ℝ) + 1) / (SO9Cert.SC : ℝ) := by
      have h1 : (numD : ℝ) < ((dNat j : ℝ) + 1) * (SO9Cert.SC2 : ℝ) := by
        have h := Nat.lt_div_mul_add (a := numD) (b := SO9Cert.SC2) (by norm_num [SO9Cert.SC2])
        have h' : (numD : ℝ) < (dNat j : ℝ) * (SO9Cert.SC2 : ℝ) + (SO9Cert.SC2 : ℝ) := by exact_mod_cast h
        linarith
      rw [hnumD_r, hSC2_eq] at h1
      rw [lt_div_iff₀ hSC_pos]; nlinarith [sq_pos_of_pos hSC_pos]
    -- Combine!
    have hD_nn : 0 ≤ D j := by
      rw [hD_eq j]; exact Finset.sum_nonneg fun l _ => mul_nonneg (hbR_pos l).le (sq_nonneg _)
    have herrD_r : (errD : ℝ) / (SO9Cert.SC : ℝ)
        = 1 / (SO9Cert.SC : ℝ)
          + (SO9Cert.cdiv (2 * err * bSc.sum + SO9Cert.cdiv (err * err * bSc.sum) SO9Cert.SC) SO9Cert.SC : ℝ)
            / (SO9Cert.SC : ℝ) := by
      simp only [errD, Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · by_cases hle : errD ≤ dNat j
      · rw [Nat.cast_sub hle, sub_div, herrD_r]
        have h := (abs_le.mp hShat_err).2
        linarith only [hd_lo, h, show (0 : ℝ) ≤ 1 / (SO9Cert.SC : ℝ) by positivity]
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hle))]; simp [hD_nn]
    · push_cast; rw [add_div, add_div, herrD_r]
      have h := (abs_le.mp hShat_err).1
      rw [add_div] at hd_hi
      linarith only [hd_hi, h, show (0 : ℝ) ≤ 1 / (SO9Cert.SC : ℝ) by positivity]
  -- Now tie val = ∑ bR j * D j into [valLo / SC, valHi / SC] and apply ladder5A_le_carlen_lieb_tangent!
  let val : ℝ := ∑ j : Fin 5, bR j * D j
  let Sv : ℝ := ∑ j : Fin 5, w5 j * bR j ^ k
  have hval_ge : (valLo : ℝ) / (SO9Cert.SC : ℝ) ≤ val := by
    have h1 : (valLo : ℝ) * (SO9Cert.BScale : ℝ)
        ≤ ∑ j : Fin 5, (bSmall.get j.val : ℝ) * ((dNat j - errD : ℕ) : ℝ) := by
      have hnat := Nat.div_mul_le_self (bSmall.a0 * (dNat 0 - errD) + bSmall.a1 * (dNat 1 - errD)
        + bSmall.a2 * (dNat 2 - errD) + bSmall.a3 * (dNat 3 - errD)
        + bSmall.a4 * (dNat 4 - errD)) SO9Cert.BScale
      have hr : (valLo : ℝ) * (SO9Cert.BScale : ℝ)
          ≤ ((bSmall.a0 * (dNat 0 - errD) + bSmall.a1 * (dNat 1 - errD)
            + bSmall.a2 * (dNat 2 - errD) + bSmall.a3 * (dNat 3 - errD)
            + bSmall.a4 * (dNat 4 - errD) : ℕ) : ℝ) := by exact_mod_cast hnat
      refine hr.trans_eq ?_
      simp [Fin.sum_univ_five, v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4]
    have h2 : (valLo : ℝ) / (SO9Cert.SC : ℝ)
        ≤ ∑ j : Fin 5, bR j * (((dNat j - errD : ℕ) : ℝ) / (SO9Cert.SC : ℝ)) := by
      have h3 : ∑ j : Fin 5, bR j * (((dNat j - errD : ℕ) : ℝ) / (SO9Cert.SC : ℝ))
          = (∑ j : Fin 5, (bSmall.get j.val : ℝ) * ((dNat j - errD : ℕ) : ℝ))
            / ((SO9Cert.BScale : ℝ) * (SO9Cert.SC : ℝ)) := by
        simp only [bR, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h3, div_le_div_iff₀ hSC_pos (mul_pos hBS_pos hSC_pos)]
      have hmul := mul_le_mul_of_nonneg_right h1 hSC_pos.le
      linarith only [hmul]
    exact h2.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD_bracket j).1 (hbR_pos j).le)
  have hval_le : val ≤ (valHi : ℝ) / (SO9Cert.SC : ℝ) := by
    have h1 : ∑ j : Fin 5, (bSmall.get j.val : ℝ) * ((dNat j + errD + 1 : ℕ) : ℝ)
        ≤ (valHi : ℝ) * (SO9Cert.BScale : ℝ) := by
      have hnat := cdiv_spec (bSmall.a0 * (dNat 0 + errD + 1) + bSmall.a1 * (dNat 1 + errD + 1)
        + bSmall.a2 * (dNat 2 + errD + 1) + bSmall.a3 * (dNat 3 + errD + 1)
        + bSmall.a4 * (dNat 4 + errD + 1)) SO9Cert.BScale (by norm_num [SO9Cert.BScale])
      have hr : ((bSmall.a0 * (dNat 0 + errD + 1) + bSmall.a1 * (dNat 1 + errD + 1)
            + bSmall.a2 * (dNat 2 + errD + 1) + bSmall.a3 * (dNat 3 + errD + 1)
            + bSmall.a4 * (dNat 4 + errD + 1) : ℕ) : ℝ) ≤ (valHi : ℝ) * (SO9Cert.BScale : ℝ) := by
        exact_mod_cast hnat
      refine (le_of_eq ?_).trans hr
      simp [Fin.sum_univ_five, v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4]
    have h2 : ∑ j : Fin 5, bR j * (((dNat j + errD + 1 : ℕ) : ℝ) / (SO9Cert.SC : ℝ))
        ≤ (valHi : ℝ) / (SO9Cert.SC : ℝ) := by
      have h3 : ∑ j : Fin 5, bR j * (((dNat j + errD + 1 : ℕ) : ℝ) / (SO9Cert.SC : ℝ))
          = (∑ j : Fin 5, (bSmall.get j.val : ℝ) * ((dNat j + errD + 1 : ℕ) : ℝ))
            / ((SO9Cert.BScale : ℝ) * (SO9Cert.SC : ℝ)) := by
        simp only [bR, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h3, div_le_div_iff₀ (mul_pos hBS_pos hSC_pos) hSC_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 hSC_pos.le
      linarith only [hmul]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD_bracket j).2 (hbR_pos j).le).trans h2
  have hval_pos : 0 < val := lt_of_lt_of_le (div_pos (by exact_mod_cast hvalLo_gt0) hSC_pos) hval_ge
  -- Relate Sv = sv / BScale^k and bound tangent weights g_j
  have hSv_eq : Sv = (sv : ℝ) / (SO9Cert.BScale : ℝ) ^ k := by
    simp only [Sv, bR, Fin.sum_univ_five, w5, SO9Cert.wOf, div_pow, sv, powKm1_eq_pow]
    have hpow : ∀ x : ℕ, (x : ℝ) * (x : ℝ) ^ (k - 1) = (x : ℝ) ^ k := fun x => by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    push_cast
    simp only [hpow, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl,
      v5_get_0, v5_get_1, v5_get_2, v5_get_3, v5_get_4]
    ring
  have hsv_pos : (0 : ℝ) < (sv : ℝ) := by
    have hSv_pos : 0 < Sv := Finset.sum_pos (fun j _ => mul_pos (w5_pos j) (pow_pos (hbR_pos j) k)) Finset.univ_nonempty
    rw [hSv_eq] at hSv_pos
    exact (div_pos_iff_of_pos_right (pow_pos hBS_pos k)).mp hSv_pos
  have hg_bound : ∀ j : Fin 5,
      Sv * D j / (w5 j * bR j ^ (k - 1)) ≤ (gV.get j.val : ℝ) / (SO9Cert.SC : ℝ) := by
    intro j
    have hbm_pos : 0 < SO9Cert.wOf j.val * SO9Cert.powKm1 (bSmall.get j.val) k * SO9Cert.BScale := by
      rw [powKm1_eq_pow]
      have hw : 0 < SO9Cert.wOf j.val := by fin_cases j <;> simp [SO9Cert.wOf]
      have hb1 : 0 < bSmall.get j.val := by have := hb_lo j; omega
      exact mul_pos (mul_pos hw (pow_pos hb1 _)) (by norm_num [SO9Cert.BScale])
    have hcdiv_j : (sv * (dNat j + errD + 1) : ℝ)
        ≤ (gV.get j.val : ℝ) * ((SO9Cert.wOf j.val : ℝ) * ((bSmall.get j.val : ℝ) ^ (k - 1)) * (SO9Cert.BScale : ℝ)) := by
      have hnat : sv * (dNat j + errD + 1)
          ≤ gV.get j.val * (SO9Cert.wOf j.val * SO9Cert.powKm1 (bSmall.get j.val) k * SO9Cert.BScale) := by
        fin_cases j
        · exact cdiv_spec _ _ hbm_pos
        · simpa [gV, SO9Cert.V5.get, SO9Cert.wOf] using cdiv_spec (sv * (dNat 1 + errD + 1)) _ (by simpa [SO9Cert.V5.get, SO9Cert.wOf] using hbm_pos)
        · simpa [gV, SO9Cert.V5.get, SO9Cert.wOf] using cdiv_spec (sv * (dNat 2 + errD + 1)) _ (by simpa [SO9Cert.V5.get, SO9Cert.wOf] using hbm_pos)
        · simpa [gV, SO9Cert.V5.get, SO9Cert.wOf] using cdiv_spec (sv * (dNat 3 + errD + 1)) _ (by simpa [SO9Cert.V5.get, SO9Cert.wOf] using hbm_pos)
        · simpa [gV, SO9Cert.V5.get, SO9Cert.wOf] using cdiv_spec (sv * (dNat 4 + errD + 1)) _ (by simpa [SO9Cert.V5.get, SO9Cert.wOf] using hbm_pos)
      have hr : ((sv * (dNat j + errD + 1) : ℕ) : ℝ)
          ≤ ((gV.get j.val * (SO9Cert.wOf j.val * SO9Cert.powKm1 (bSmall.get j.val) k * SO9Cert.BScale) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [powKm1_eq_pow] using hr
    have h1 : Sv * D j / (w5 j * bR j ^ (k - 1))
        ≤ Sv * (((dNat j + errD + 1 : ℕ) : ℝ) / (SO9Cert.SC : ℝ)) / (w5 j * bR j ^ (k - 1)) := by
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (w5_pos j).le (pow_nonneg (hbR_pos j).le _))
      exact mul_le_mul_of_nonneg_left (hD_bracket j).2 (by rw [hSv_eq]; positivity)
    refine h1.trans ?_
    rw [hSv_eq]
    have hBSk : (SO9Cert.BScale : ℝ) ^ k = (SO9Cert.BScale : ℝ) ^ (k - 1) * (SO9Cert.BScale : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hpos_den : (0 : ℝ) < (SO9Cert.wOf j.val : ℝ) * (bSmall.get j.val : ℝ) ^ (k - 1) * (SO9Cert.BScale : ℝ) := by
      have hw : (0 : ℝ) < (SO9Cert.wOf j.val : ℝ) := by fin_cases j <;> norm_num [SO9Cert.wOf]
      have hb1 : (0 : ℝ) < (bSmall.get j.val : ℝ) := by exact_mod_cast (by have := hb_lo j; omega : 0 < bSmall.get j.val)
      positivity
    have hrew : (sv : ℝ) / (SO9Cert.BScale : ℝ) ^ k * (((dNat j + errD + 1 : ℕ) : ℝ) / (SO9Cert.SC : ℝ))
          / (w5 j * bR j ^ (k - 1))
        = ((sv : ℝ) * ((dNat j + errD + 1 : ℕ) : ℝ))
          / ((SO9Cert.wOf j.val : ℝ) * (bSmall.get j.val : ℝ) ^ (k - 1) * (SO9Cert.BScale : ℝ) * (SO9Cert.SC : ℝ)) := by
      simp only [bR, w5, div_pow, hBSk]
      field_simp [hBS_pos.ne', hSC_pos.ne', (pow_pos hBS_pos (k - 1)).ne',
        (by exact_mod_cast (by have := hb_lo j; omega : bSmall.get j.val ≠ 0) : (bSmall.get j.val : ℝ) ≠ 0),
        (show (SO9Cert.wOf j.val : ℝ) ≠ 0 by fin_cases j <;> norm_num [SO9Cert.wOf])]
    rw [hrew, div_le_div_iff₀ (mul_pos hpos_den hSC_pos) hSC_pos]
    push_cast at hcdiv_j ⊢
    have hmul := mul_le_mul_of_nonneg_right hcdiv_j hSC_pos.le
    linarith only [hmul]
  have hgSum_le : ∑ j : Fin 5, (Sv * D j / (w5 j * bR j ^ (k - 1))) * v j
      ≤ (gCap : ℝ) / (SO9Cert.SC : ℝ) := by
    have h1 : ∑ j : Fin 5, (Sv * D j / (w5 j * bR j ^ (k - 1))) * v j
        ≤ (∑ j : Fin 5, (gV.get j.val : ℝ) * v j) / (SO9Cert.SC : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      calc (Sv * D j / (w5 j * bR j ^ (k - 1))) * v j
          ≤ ((gV.get j.val : ℝ) / (SO9Cert.SC : ℝ)) * v j := mul_le_mul_of_nonneg_right (hg_bound j) (hv_nn j)
        _ = (gV.get j.val : ℝ) * v j / (SO9Cert.SC : ℝ) := div_mul_eq_mul_div ..
    have hknap := knapsackCap_sound gV M_u v hv_nn hv_sum hv_cap
    have hcdiv : (SO9Cert.knapsackCap gV M_u : ℝ) ≤ (gCap : ℝ) * (SO9Cert.UScale : ℝ) := by
      exact_mod_cast cdiv_spec _ SO9Cert.UScale (by norm_num [SO9Cert.UScale])
    have h2 : (SO9Cert.knapsackCap gV M_u : ℝ) / (SO9Cert.UScale : ℝ) ≤ (gCap : ℝ) :=
      (div_le_iff₀ hU_pos).mpr hcdiv
    exact h1.trans (div_le_div_of_nonneg_right (hknap.trans h2) hSC_pos.le)
  -- Apply ladder5A_le_carlen_lieb_tangent and f_endpoint_max!
  have htan := ladder5A_le_carlen_lieb_tangent aR bR v (fun i => by positivity) hbR_pos hv_nn hk1 hval_pos
  have hnum_nn : 0 ≤ (k - 1 : ℝ) * val + ∑ j : Fin 5, (Sv * D j / (w5 j * bR j ^ (k - 1))) * v j := by
    have hkm1_nn : (0 : ℝ) ≤ (k - 1 : ℝ) := by
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith only [hk2r]
    have hsum_nn : 0 ≤ ∑ j : Fin 5, (Sv * D j / (w5 j * bR j ^ (k - 1))) * v j := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hv_nn j)
      have hD_nn : 0 ≤ D j := by rw [hD_eq j]; exact Finset.sum_nonneg fun l _ => mul_nonneg (hbR_pos l).le (sq_nonneg _)
      exact div_nonneg (mul_nonneg (by rw [hSv_eq]; positivity) hD_nn) (mul_nonneg (w5_pos j).le (pow_nonneg (hbR_pos j).le _))
    exact add_nonneg (mul_nonneg hkm1_nn hval_pos.le) hsum_nn
  have hden_pos : 0 < (k : ℝ) ^ k * val ^ (k - 1) * Sv := by rw [hSv_eq]; positivity
  have hstep1 : ladder5A aR v k
      ≤ (((k - 1 : ℝ) * val + (gCap : ℝ) / (SO9Cert.SC : ℝ)) ^ k)
        / ((k : ℝ) ^ k * val ^ (k - 1) * Sv) := by
    refine htan.trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnum_nn (by linarith only [hgSum_le]) k) hden_pos.le
  -- Change variable y = val * SC ∈ [valLo, valHi]
  set y : ℝ := val * (SO9Cert.SC : ℝ)
  have hy_lo : (valLo : ℝ) ≤ y := (div_le_iff₀ hSC_pos).mp hval_ge
  have hy_hi : y ≤ (valHi : ℝ) := (le_div_iff₀ hSC_pos).mp hval_le
  have hyLo_pos : (0 : ℝ) < (valLo : ℝ) := by exact_mod_cast hvalLo_gt0
  have hrew_y : (((k - 1 : ℝ) * val + (gCap : ℝ) / (SO9Cert.SC : ℝ)) ^ k)
        / ((k : ℝ) ^ k * val ^ (k - 1) * Sv)
      = ((((k - 1 : ℝ) * y + (gCap : ℝ)) ^ k) / y ^ (k - 1))
        * ((SO9Cert.BScale : ℝ) ^ k / ((k : ℝ) ^ k * (sv : ℝ) * (SO9Cert.SC : ℝ))) := by
    rw [hSv_eq]
    have hval_eq : val = y / (SO9Cert.SC : ℝ) := by dsimp only [y]; field_simp [hSC_pos.ne']
    rw [hval_eq]
    have hnum_eq : ((k - 1 : ℝ) * (y / (SO9Cert.SC : ℝ)) + (gCap : ℝ) / (SO9Cert.SC : ℝ)) ^ k
        = ((k - 1 : ℝ) * y + (gCap : ℝ)) ^ k / (SO9Cert.SC : ℝ) ^ k := by
      rw [← div_pow]; congr 1; ring
    have hSCk : (SO9Cert.SC : ℝ) ^ k = (SO9Cert.SC : ℝ) ^ (k - 1) * (SO9Cert.SC : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hnum_eq, div_pow, hSCk]
    field_simp [hSC_pos.ne', (pow_pos hSC_pos (k - 1)).ne', (pow_pos hBS_pos k).ne',
      hsv_pos.ne', (by positivity : ((k : ℝ) ^ k) ≠ 0), (pow_pos (lt_of_lt_of_le hyLo_pos hy_lo) (k - 1)).ne']
  -- Apply the two endpoint inequalities from hok_lo, hok_hi
  set B : ℝ := ((k : ℝ) ^ k * (sv : ℝ) * (SO9Cert.SC : ℝ) * (SO9Cert.TargetNum : ℝ))
    / ((SO9Cert.BScale : ℝ) ^ k * (SO9Cert.TargetDen : ℝ))
  have hcast_ep : ∀ m : ℕ, 0 < m →
      SO9Cert.powK ((k - 1) * m + gCap) k * SO9Cert.powK SO9Cert.BScale k * SO9Cert.TargetDen
        ≤ SO9Cert.powK k k * SO9Cert.powKm1 m k * sv * SO9Cert.SC * SO9Cert.TargetNum →
      (((k - 1 : ℝ) * (m : ℝ) + (gCap : ℝ)) ^ k) / (m : ℝ) ^ (k - 1) ≤ B := by
    intro m hm hnat
    have hr : ((((k - 1) * m + gCap : ℕ) : ℝ) ^ k) * (SO9Cert.BScale : ℝ) ^ k * (SO9Cert.TargetDen : ℝ)
        ≤ (k : ℝ) ^ k * (m : ℝ) ^ (k - 1) * (sv : ℝ) * (SO9Cert.SC : ℝ) * (SO9Cert.TargetNum : ℝ) := by
      rw [powK_eq_pow, powK_eq_pow, powK_eq_pow, powKm1_eq_pow] at hnat
      have hc := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hc
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by rw [Nat.cast_sub hk1, Nat.cast_one]
    simp only [Nat.cast_add, Nat.cast_mul, hkm1] at hr
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    dsimp only [B]
    rw [div_le_div_iff₀ (pow_pos hm_pos (k - 1)) (mul_pos (pow_pos hBS_pos k) hTD_pos)]
    calc (((k - 1 : ℝ) * (m : ℝ) + (gCap : ℝ)) ^ k) * ((SO9Cert.BScale : ℝ) ^ k * (SO9Cert.TargetDen : ℝ))
        = (((k - 1 : ℝ) * (m : ℝ) + (gCap : ℝ)) ^ k) * (SO9Cert.BScale : ℝ) ^ k * (SO9Cert.TargetDen : ℝ) := by ring
      _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ (k - 1) * (sv : ℝ) * (SO9Cert.SC : ℝ) * (SO9Cert.TargetNum : ℝ) := hr
      _ = ((k : ℝ) ^ k * (sv : ℝ) * (SO9Cert.SC : ℝ) * (SO9Cert.TargetNum : ℝ)) * (m : ℝ) ^ (k - 1) := by ring
  have hvalHi_gt0 : 0 < valHi := by
    have hle : (valLo : ℝ) ≤ (valHi : ℝ) := hy_lo.trans hy_hi
    have : valLo ≤ valHi := by exact_mod_cast hle
    omega
  have hB_lo := hcast_ep valLo hvalLo_gt0 hok_lo
  have hB_hi := hcast_ep valHi hvalHi_gt0 hok_hi
  have hf_le := f_endpoint_max hk2 (by positivity : (0 : ℝ) ≤ (gCap : ℝ)) hyLo_pos hy_lo hy_hi hB_lo hB_hi
  rw [hrew_y] at hstep1
  refine hstep1.trans ?_
  have hfac_nn : 0 ≤ (SO9Cert.BScale : ℝ) ^ k / ((k : ℝ) ^ k * (sv : ℝ) * (SO9Cert.SC : ℝ)) := by positivity
  refine (mul_le_mul_of_nonneg_right hf_le hfac_nn).trans_eq ?_
  dsimp only [B]
  field_simp [hBS_pos.ne', (pow_pos hBS_pos k).ne', hsv_pos.ne', hSC_pos.ne', hTD_pos.ne',
    (by positivity : ((k : ℝ) ^ k) ≠ 0)]

/-! #### Section 2B: Polytope Cut Vertices, Box Tightening, and BSP Tree Soundness -/

/-- Elementary Young / tangent inequality: for `a ≥ 0`, `c ≥ 0`, `k ≥ 1`,
`k · c^(k-1) · a ≤ a^k + (k - 1) · c^k`. -/
private lemma young_pow_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * c ^ (k - 1) * a ≤ a ^ k + (k - 1 : ℝ) * c ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    have hdiff : a ^ (m + 1) - (m + 1 : ℝ) * c ^ m * a + (m : ℝ) * c ^ (m + 1)
        = ∑ j ∈ Finset.range (m + 1), (a - c) * (a ^ j - c ^ j) * c ^ (m - j) := by
      have hgeom : (a - c) * ∑ j ∈ Finset.range (m + 1), a ^ j * c ^ (m - j)
          = a ^ (m + 1) - c ^ (m + 1) := by
        have h := geom_sum₂_mul a c (m + 1)
        simpa [mul_comm, Nat.add_sub_cancel] using h
      have hconst : (a - c) * ∑ j ∈ Finset.range (m + 1), c ^ j * c ^ (m - j)
          = (m + 1 : ℝ) * c ^ m * (a - c) := by
        have hterm : ∀ j ∈ Finset.range (m + 1), c ^ j * c ^ (m - j) = c ^ m := fun j hj => by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      have hsplit : ∑ j ∈ Finset.range (m + 1), (a - c) * (a ^ j - c ^ j) * c ^ (m - j)
          = (a - c) * ∑ j ∈ Finset.range (m + 1), a ^ j * c ^ (m - j)
            - (a - c) * ∑ j ∈ Finset.range (m + 1), c ^ j * c ^ (m - j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hgeom, hconst]; ring
    have hnn : 0 ≤ ∑ j ∈ Finset.range (m + 1), (a - c) * (a ^ j - c ^ j) * c ^ (m - j) := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (pow_nonneg hc _)
      rcases le_total c a with hca | hac
      · exact mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr (pow_le_pow_left₀ hc hca j))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hac) (sub_nonpos.mpr (pow_le_pow_left₀ ha hac j))
    have hge : 0 ≤ a ^ (m + 1) - (m + 1 : ℝ) * c ^ m * a + (m : ℝ) * c ^ (m + 1) := by
      rw [hdiff]; exact hnn
    simp only [Nat.add_sub_cancel]
    push_cast at hge ⊢
    linarith

private def b5Get (act : SO9Cert.B5) (i : Fin 5) : Bool :=
  match i.val with
  | 0 => act.b0
  | 1 => act.b1
  | 2 => act.b2
  | 3 => act.b3
  | _ => act.b4

private lemma mem_activeList_iff (act : SO9Cert.B5) (i : Fin 5) :
    i.val ∈ SO9Cert.activeList act ↔ b5Get act i = true := by
  fin_cases i <;>
    (cases hb0 : act.b0 <;> cases hb1 : act.b1 <;> cases hb2 : act.b2 <;>
     cases hb3 : act.b3 <;> cases hb4 : act.b4 <;>
     simp [SO9Cert.activeList, b5Get, hb0, hb1, hb2, hb3, hb4])

private lemma sumList_activeList_eq (act : SO9Cert.B5) (f : ℕ → ℕ) :
    SO9Cert.sumList f (SO9Cert.activeList act)
      = ∑ i : Fin 5, if b5Get act i = true then f i.val else 0 := by
  have hsum_append : ∀ l₁ l₂ : List ℕ,
      SO9Cert.sumList f (l₁ ++ l₂) = SO9Cert.sumList f l₁ + SO9Cert.sumList f l₂ := by
    intro l₁ l₂; induction l₁ with
    | nil => simp [SO9Cert.sumList]
    | cons x xs ih => simp [SO9Cert.sumList, ih, Nat.add_assoc]
  rcases act with ⟨b0, b1, b2, b3, b4⟩
  simp only [SO9Cert.activeList, hsum_append, Fin.sum_univ_five, b5Get]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp [SO9Cert.sumList]

private lemma sumList_activeList_real (act : SO9Cert.B5) (f : ℕ → ℕ) :
    (SO9Cert.sumList f (SO9Cert.activeList act) : ℝ)
      = ∑ i : Fin 5, if b5Get act i = true then (f i.val : ℝ) else 0 := by
  rw [sumList_activeList_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : b5Get act i = true <;> simp [h]

private lemma mem_enumBits_of_mem {loA hiA : SO9Cert.V5} {active : List ℕ} {N : ℕ → ℕ}
    {RHS j : ℕ} {bs : List ℕ} {cur : SO9Cert.V5} {acc : List SO9Cert.V5} {w : SO9Cert.V5}
    (hw : w ∈ acc) :
    w ∈ SO9Cert.enumBits loA hiA active N RHS j bs cur acc := by
  induction bs generalizing cur acc with
  | nil =>
    unfold SO9Cert.enumBits
    dsimp only []
    split_ifs
    · exact mem_addUniq_of_mem hw
    · exact hw
    · exact hw
  | cons bi rest ih =>
    unfold SO9Cert.enumBits
    exact ih (ih hw)

private lemma mem_cutLoop_of_mem {loA hiA : SO9Cert.V5} {active : List ℕ} {N : ℕ → ℕ}
    {RHS R_rem : ℕ} {v0 : SO9Cert.V5} {js : List ℕ} {acc : List SO9Cert.V5} {w : SO9Cert.V5}
    (hw : w ∈ acc) :
    w ∈ SO9Cert.cutLoop loA hiA active N RHS R_rem v0 js acc := by
  induction js generalizing acc with
  | nil => exact hw
  | cons j rest ih =>
    unfold SO9Cert.cutLoop
    split_ifs
    · exact ih hw
    · exact ih (mem_enumBits_of_mem hw)

private lemma mem_cutLoop_of_j {loA hiA : SO9Cert.V5} {active : List ℕ} {N : ℕ → ℕ}
    {RHS R_rem : ℕ} {v0 : SO9Cert.V5} {js : List ℕ} {acc : List SO9Cert.V5} {j : ℕ} {w : SO9Cert.V5}
    (hj : j ∈ js) (hNj : N j ≠ 0)
    (hw : ∀ acc0 : List SO9Cert.V5,
      w ∈ SO9Cert.enumBits loA hiA active N RHS j (SO9Cert.filterBranch loA hiA N j R_rem active) v0 acc0) :
    w ∈ SO9Cert.cutLoop loA hiA active N RHS R_rem v0 js acc := by
  induction js generalizing acc with
  | nil => cases hj
  | cons j0 rest ih =>
    unfold SO9Cert.cutLoop
    rcases List.mem_cons.mp hj with rfl | hrest
    · have hne : SO9Cert.eqB (N j) 0 = false := Bool.eq_false_iff.mpr fun h => hNj (eqB_eq_true.mp h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact mem_cutLoop_of_mem (hw acc)
    · exact ih hrest

private lemma mem_filterBranch_iff (loA hiA : SO9Cert.V5) (N : ℕ → ℕ) (j R_rem : ℕ) (l : List ℕ) (i : ℕ) :
    i ∈ SO9Cert.filterBranch loA hiA N j R_rem l ↔
      i ∈ l ∧ i ≠ j ∧ loA.get i < hiA.get i ∧ N i * (hiA.get i - loA.get i) ≤ R_rem := by
  induction l with
  | nil => simp [SO9Cert.filterBranch]
  | cons x xs ih =>
    unfold SO9Cert.filterBranch
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eqB_eq_true,
        ltB_eq_true, leB_eq_true] at hcond
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4⟩)
        · exact ⟨Or.inl rfl, hcond.1.1, hcond.1.2, hcond.2⟩
        · exact ⟨Or.inr h1, h2, h3, h4⟩
      · rintro ⟨rfl | h1, h2, h3, h4⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2, h3, h4⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eqB_eq_true,
        ltB_eq_true, leB_eq_true, not_and] at hcond
      simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨Or.inr h1, h2, h3, h4⟩
      · rintro ⟨rfl | h1, h2, h3, h4⟩
        · exact False.elim (hcond ⟨h2, h3⟩ h4)
        · exact ⟨h1, h2, h3, h4⟩

private lemma nodup_activeList (act : SO9Cert.B5) : (SO9Cert.activeList act).Nodup := by
  cases hb0 : act.b0 <;> cases hb1 : act.b1 <;> cases hb2 : act.b2 <;>
    cases hb3 : act.b3 <;> cases hb4 : act.b4 <;>
    simp [SO9Cert.activeList, hb0, hb1, hb2, hb3, hb4]

private lemma nodup_filterBranch (loA hiA : SO9Cert.V5) (N : ℕ → ℕ) (j R_rem : ℕ)
    {l : List ℕ} (hl : l.Nodup) : (SO9Cert.filterBranch loA hiA N j R_rem l).Nodup := by
  induction l with
  | nil => simp [SO9Cert.filterBranch]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    unfold SO9Cert.filterBranch
    split_ifs
    · refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro hmem
      exact hx ((mem_filterBranch_iff loA hiA N j R_rem xs x).mp hmem).1
    · exact ih hxs

private lemma lt5_of_mem_activeList {act : SO9Cert.B5} {i : ℕ} (hi : i ∈ SO9Cert.activeList act) : i < 5 := by
  cases hb0 : act.b0 <;> cases hb1 : act.b1 <;> cases hb2 : act.b2 <;>
    cases hb3 : act.b3 <;> cases hb4 : act.b4 <;>
    (simp [SO9Cert.activeList, hb0, hb1, hb2, hb3, hb4] at hi; first | done | omega)

private lemma enumBits_reaches {loA hiA : SO9Cert.V5} {active : List ℕ} {N : ℕ → ℕ}
    {RHS j : ℕ} (bs : List ℕ) (hbs_nodup : bs.Nodup) (hbs_lt : ∀ b ∈ bs, b < 5)
    (cur target : SO9Cert.V5)
    (hagree_off : ∀ i : Fin 5, i.val ∉ bs → cur.get i.val = target.get i.val)
    (htarget_on : ∀ i : Fin 5, i.val ∈ bs → target.get i.val = cur.get i.val ∨ target.get i.val = hiA.get i.val)
    (hused_le : SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * target.get i) active ≤ RHS)
    (hrem_lo : N j * loA.get j ≤ RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * target.get i) active)
    (hrem_hi : RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * target.get i) active ≤ N j * hiA.get j)
    (acc : List SO9Cert.V5) :
    let used := SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * target.get i) active
    let xj := SO9Cert.nmin (hiA.get j) (SO9Cert.cdiv (RHS - used) (N j))
    target.set j xj ∈ SO9Cert.enumBits loA hiA active N RHS j bs cur acc := by
  induction bs generalizing cur acc with
  | nil =>
    have hcur_eq : cur = target := by
      cases cur; cases target
      have h0 := hagree_off 0 (by simp)
      have h1 := hagree_off 1 (by simp)
      have h2 := hagree_off 2 (by simp)
      have h3 := hagree_off 3 (by simp)
      have h4 := hagree_off 4 (by simp)
      simp only [SO9Cert.V5.get] at h0 h1 h2 h3 h4
      subst h0 h1 h2 h3 h4; rfl
    subst hcur_eq
    unfold SO9Cert.enumBits
    have hc1 : SO9Cert.leB (SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * cur.get i) active) RHS = true :=
      leB_eq_true.mpr hused_le
    have hc2 : (SO9Cert.leB (N j * loA.get j) (RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * cur.get i) active) &&
        SO9Cert.leB (RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j then 0 else N i * cur.get i) active) (N j * hiA.get j)) = true := by
      simp [leB_eq_true, hrem_lo, hrem_hi]
    simp only [hc1, ↓reduceIte, hc2]
    exact mem_addUniq_self _ _
  | cons bi rest ih =>
    rcases List.nodup_cons.mp hbs_nodup with ⟨hbi_not, hrest_nodup⟩
    have hbi_lt : bi < 5 := hbs_lt bi (List.mem_cons_self)
    have hrest_lt : ∀ b ∈ rest, b < 5 := fun b hb => hbs_lt b (List.mem_cons_of_mem bi hb)
    let biF : Fin 5 := ⟨bi, hbi_lt⟩
    unfold SO9Cert.enumBits
    rcases htarget_on biF (List.mem_cons_self) with hkeep | hset
    · -- Keep branch: target agrees with cur at bi
      refine mem_enumBits_of_mem (ih hrest_nodup hrest_lt cur ?_ ?_ acc)
      · intro i hi
        by_cases hib : i = biF
        · subst hib; exact hkeep.symm
        · exact hagree_off i (by simp [List.mem_cons, show i.val ≠ bi from fun h => hib (Fin.ext h), hi])
      · intro i hi
        exact htarget_on i (List.mem_cons_of_mem bi hi)
    · -- Set branch: target equals hiA at bi
      refine ih hrest_nodup hrest_lt (cur.set bi (hiA.get bi)) ?_ ?_ _
      · intro i hi
        by_cases hib : i = biF
        · subst hib; exact (v5_set_get_eq cur biF (hiA.get bi)).trans hset.symm
        · rw [show bi = biF.val from rfl, v5_set_get_ne cur (Ne.symm hib)]
          exact hagree_off i (by simp [List.mem_cons, show i.val ≠ bi from fun h => hib (Fin.ext h), hi])
      · intro i hi
        have hne : i ≠ biF := fun h => hbi_not (by simpa [biF, h] using hi)
        rw [show bi = biF.val from rfl, v5_set_get_ne cur (Ne.symm hne)]
        exact htarget_on i (List.mem_cons_of_mem bi hi)

/-- **Soundness of `cutVerts`:**
For any box `[loA, hiA]` and active-sum cap `R_act_u / UScale`, if every vertex produced by
`cutVerts loA hiA act cSmall k R_act_u` satisfies `ladder5A (w / SC) v k ≤ B`, then every
`a` in `[loA / SC, hiA / SC]` satisfying `∑_{i ∈ act} w5 i * (a i)^k ≤ R_act_u / UScale`
also satisfies `ladder5A a v k ≤ B`. -/
private theorem cutVerts_sound (loA hiA cSmall : SO9Cert.V5) (act : SO9Cert.B5)
    (k R_act_u : ℕ) (hk : 1 ≤ k)
    (hlo_le_hi : ∀ i : Fin 5, loA.get i.val ≤ hiA.get i.val)
    (a v : Fin 5 → ℝ) (B : ℝ)
    (hv_nn : ∀ j, 0 ≤ v j)
    (ha_lo : ∀ i : Fin 5, (loA.get i.val : ℝ) / (SO9Cert.SC : ℝ) ≤ a i)
    (ha_hi : ∀ i : Fin 5, a i ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ))
    (hsum_act : ∑ i : Fin 5, (if b5Get act i = true then w5 i * (a i) ^ k else 0)
      ≤ (R_act_u : ℝ) / (SO9Cert.UScale : ℝ))
    (hverts : ∀ w ∈ SO9Cert.cutVerts loA hiA act cSmall k R_act_u,
      ladder5A (fun i => (w.get i.val : ℝ) / (SO9Cert.SC : ℝ)) v k ≤ B) :
    ladder5A a v k ≤ B := by
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have hUS_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  have hBS_pos : (0 : ℝ) < (SO9Cert.BScale : ℝ) := by norm_num [SO9Cert.BScale]
  have ha_nn : ∀ i : Fin 5, 0 ≤ a i := fun i => le_trans (by positivity) (ha_lo i)
  -- Unpack the cutVerts definitions explicitly
  let active := SO9Cert.activeList act
  let Bk := SO9Cert.powK SO9Cert.BScale k
  let bu := k * SO9Cert.BScale * SO9Cert.UScale
  let cm0 := SO9Cert.powKm1 cSmall.a0 k; let cm1 := SO9Cert.powKm1 cSmall.a1 k
  let cm2 := SO9Cert.powKm1 cSmall.a2 k; let cm3 := SO9Cert.powKm1 cSmall.a3 k
  let cm4 := SO9Cert.powKm1 cSmall.a4 k
  let nv : SO9Cert.V5 := ⟨2 * cm0 * bu, cm1 * bu, cm2 * bu, cm3 * bu, cm4 * bu⟩
  let ckV : SO9Cert.V5 := ⟨2 * (cSmall.a0 * cm0), cSmall.a1 * cm1, cSmall.a2 * cm2, cSmall.a3 * cm3, cSmall.a4 * cm4⟩
  let N : ℕ → ℕ := fun i => nv.get i
  let RHS : ℕ := (R_act_u * Bk + (k - 1) * SO9Cert.UScale * SO9Cert.sumList (fun i => ckV.get i) active) * SO9Cert.SC
  -- Algebraic identities for N and ckV
  have hN_real : ∀ i : Fin 5, (N i.val : ℝ)
      = w5 i * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ (k - 1)
        * (k : ℝ) * (SO9Cert.BScale : ℝ) ^ k * (SO9Cert.UScale : ℝ) := fun i => by
    have hpow_k : (SO9Cert.BScale : ℝ) ^ k = (SO9Cert.BScale : ℝ) ^ (k - 1) * (SO9Cert.BScale : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hdiv : ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ (k - 1) * (SO9Cert.BScale : ℝ) ^ k
        = (cSmall.get i.val : ℝ) ^ (k - 1) * (SO9Cert.BScale : ℝ) := by
      rw [div_pow, hpow_k]; field_simp [(pow_pos hBS_pos (k - 1)).ne']
    have hN_nat : (N i.val : ℝ) = w5 i * (cSmall.get i.val : ℝ) ^ (k - 1) * (k : ℝ)
        * (SO9Cert.BScale : ℝ) * (SO9Cert.UScale : ℝ) := by
      fin_cases i <;>
        (simp only [N, nv, bu, cm0, cm1, cm2, cm3, cm4, w5, SO9Cert.wOf, SO9Cert.V5.get, powKm1_eq_pow];
         push_cast; ring)
    rw [hN_nat]
    calc w5 i * (cSmall.get i.val : ℝ) ^ (k - 1) * (k : ℝ) * (SO9Cert.BScale : ℝ) * (SO9Cert.UScale : ℝ)
        = w5 i * ((cSmall.get i.val : ℝ) ^ (k - 1) * (SO9Cert.BScale : ℝ)) * (k : ℝ) * (SO9Cert.UScale : ℝ) := by ring
      _ = w5 i * (((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ (k - 1) * (SO9Cert.BScale : ℝ) ^ k)
          * (k : ℝ) * (SO9Cert.UScale : ℝ) := by rw [hdiv]
      _ = _ := by ring
  have hck_real : ∀ i : Fin 5, (ckV.get i.val : ℝ)
      = w5 i * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ k * (SO9Cert.BScale : ℝ) ^ k := fun i => by
    have hpow_ck : ∀ x : ℕ, (x : ℝ) * (x : ℝ) ^ (k - 1) = (x : ℝ) ^ k := fun x => by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have hck_nat : (ckV.get i.val : ℝ) = w5 i * (cSmall.get i.val : ℝ) ^ k := by
      fin_cases i <;>
        (simp only [ckV, cm0, cm1, cm2, cm3, cm4, w5, SO9Cert.wOf, SO9Cert.V5.get, powKm1_eq_pow];
         push_cast; rw [hpow_ck]; first | done | ring)
    rw [hck_nat, div_pow]; field_simp [(pow_pos hBS_pos k).ne']
  -- Linearized cut inequality on x i = SC * a i
  let x : Fin 5 → ℝ := fun i => (SO9Cert.SC : ℝ) * a i
  have hx_lo : ∀ i : Fin 5, (loA.get i.val : ℝ) ≤ x i := fun i => by
    dsimp only [x]; have := (div_le_iff₀ hSC_pos).mp (ha_lo i); linarith
  have hx_hi : ∀ i : Fin 5, x i ≤ (hiA.get i.val : ℝ) := fun i => by
    dsimp only [x]; have := (le_div_iff₀ hSC_pos).mp (ha_hi i); linarith
  have hx_cut : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x i else 0) ≤ (RHS : ℝ) := by
    have hfactor : 0 ≤ (SO9Cert.UScale : ℝ) * (SO9Cert.BScale : ℝ) ^ k * (SO9Cert.SC : ℝ) := by positivity
    have h1 : ∑ i : Fin 5, (if b5Get act i = true then
          w5 i * ((k : ℝ) * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ (k - 1) * a i) else 0)
        ≤ ∑ i : Fin 5, (if b5Get act i = true then w5 i * (a i) ^ k else 0)
          + (k - 1 : ℝ) * ∑ i : Fin 5, (if b5Get act i = true then
              w5 i * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ k else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hact : b5Get act i = true
      · simp only [hact, ↓reduceIte]
        have hy := young_pow_le (ha_nn i) (by positivity : (0 : ℝ) ≤ (cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) hk
        have := mul_le_mul_of_nonneg_left hy (w5_pos i).le
        linarith
      · simp [hact]
    have h2 : ∑ i : Fin 5, (if b5Get act i = true then
          w5 i * ((k : ℝ) * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ (k - 1) * a i) else 0)
        ≤ (R_act_u : ℝ) / (SO9Cert.UScale : ℝ)
          + (k - 1 : ℝ) * ∑ i : Fin 5, (if b5Get act i = true then
              w5 i * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ k else 0) :=
      h1.trans (add_le_add hsum_act le_rfl)
    have h3 := mul_le_mul_of_nonneg_right h2 hfactor
    have hLHS : (∑ i : Fin 5, (if b5Get act i = true then
          w5 i * ((k : ℝ) * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ (k - 1) * a i) else 0))
          * ((SO9Cert.UScale : ℝ) * (SO9Cert.BScale : ℝ) ^ k * (SO9Cert.SC : ℝ))
        = ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x i else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hact : b5Get act i = true
      · simp only [hact, ↓reduceIte, hN_real i, x]; ring
      · simp [hact]
    have hRHS_eq : ((R_act_u : ℝ) / (SO9Cert.UScale : ℝ)
          + (k - 1 : ℝ) * ∑ i : Fin 5, (if b5Get act i = true then
              w5 i * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ k else 0))
          * ((SO9Cert.UScale : ℝ) * (SO9Cert.BScale : ℝ) ^ k * (SO9Cert.SC : ℝ))
        = (RHS : ℝ) := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
      have hsum_ck : (SO9Cert.sumList (fun i => ckV.get i) active : ℝ)
          = (∑ i : Fin 5, if b5Get act i = true then
              w5 i * ((cSmall.get i.val : ℝ) / (SO9Cert.BScale : ℝ)) ^ k else 0) * (SO9Cert.BScale : ℝ) ^ k := by
        rw [sumList_activeList_real, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hact : b5Get act i = true
        · simp only [hact, ↓reduceIte, hck_real i]
        · simp [hact]
      simp only [RHS, Bk, powK_eq_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, hkm1, hsum_ck]
      field_simp [hUS_pos.ne']
    rw [hLHS, hRHS_eq] at h3
    exact h3
  -- Unfold cutVerts branches cleanly (without splitting the `if`s inside `v0`!)
  let R_rem : ℕ := RHS - SO9Cert.sumList (fun i => N i * loA.get i) active
  let v0 : SO9Cert.V5 := ⟨if act.b0 then loA.a0 else hiA.a0, if act.b1 then loA.a1 else hiA.a1,
                          if act.b2 then loA.a2 else hiA.a2, if act.b3 then loA.a3 else hiA.a3,
                          if act.b4 then loA.a4 else hiA.a4⟩
  have hcut_eq : SO9Cert.cutVerts loA hiA act cSmall k R_act_u
      = if SO9Cert.leB (SO9Cert.sumList (fun i => N i * hiA.get i) active) RHS then [hiA]
        else if SO9Cert.ltB RHS (SO9Cert.sumList (fun i => N i * loA.get i) active) then []
        else SO9Cert.cutLoop loA hiA active N RHS R_rem v0 active [] := rfl
  rw [hcut_eq] at hverts
  by_cases hhi_le : SO9Cert.leB (SO9Cert.sumList (fun i => N i * hiA.get i) active) RHS = true
  · -- Branch 1: whole box satisfies cut; hiA is in cutVerts
    simp only [hhi_le, ↓reduceIte] at hverts
    have hhiA := hverts hiA (List.mem_singleton_self hiA)
    exact (ladder5A_mono_a ha_nn ha_hi hv_nn hk).trans hhiA
  have hhi_f : SO9Cert.leB (SO9Cert.sumList (fun i => N i * hiA.get i) active) RHS = false :=
    Bool.eq_false_iff.mpr hhi_le
  simp only [hhi_f, Bool.false_eq_true, ↓reduceIte] at hverts
  by_cases hlo_gt : SO9Cert.ltB RHS (SO9Cert.sumList (fun i => N i * loA.get i) active) = true
  · -- Branch 2: infeasible! Contradiction with hx_cut
    have hlt_nat : RHS < SO9Cert.sumList (fun i => N i * loA.get i) active := ltB_eq_true.mp hlo_gt
    have hlt_r : (RHS : ℝ) < ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * (loA.get i.val : ℝ) else 0) := by
      have hcast : (RHS : ℝ) < (SO9Cert.sumList (fun i => N i * loA.get i) active : ℝ) := by exact_mod_cast hlt_nat
      rw [sumList_activeList_real] at hcast
      simpa only [Nat.cast_mul] using hcast
    have hle_x : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * (loA.get i.val : ℝ) else 0)
        ≤ ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x i else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hact : b5Get act i = true
      · simp only [hact, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hx_lo i) (Nat.cast_nonneg _)
      · simp [hact]
    linarith
  · -- Branch 3: sum_lo ≤ RHS < sum_hi
    have hlo_f : SO9Cert.ltB RHS (SO9Cert.sumList (fun i => N i * loA.get i) active) = false :=
      Bool.eq_false_iff.mpr hlo_gt
    simp only [hlo_f, Bool.false_eq_true, ↓reduceIte] at hverts
    have hhi_gt_nat : RHS < SO9Cert.sumList (fun i => N i * hiA.get i) active := by
      have hnot : ¬ (SO9Cert.sumList (fun i => N i * hiA.get i) active ≤ RHS) :=
        fun h => hhi_le (leB_eq_true.mpr h)
      omega
    have hlo_le_nat : SO9Cert.sumList (fun i => N i * loA.get i) active ≤ RHS := by
      have hnot : ¬ (RHS < SO9Cert.sumList (fun i => N i * loA.get i) active) :=
        fun h => hlo_gt (ltB_eq_true.mpr h)
      omega
    have hhi_gt_r : (RHS : ℝ) < ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * (hiA.get i.val : ℝ) else 0) := by
      have hcast : (RHS : ℝ) < (SO9Cert.sumList (fun i => N i * hiA.get i) active : ℝ) := by exact_mod_cast hhi_gt_nat
      rw [sumList_activeList_real] at hcast
      simpa only [Nat.cast_mul] using hcast
    have hv0_get : ∀ i : Fin 5, v0.get i.val = if b5Get act i = true then loA.get i.val else hiA.get i.val := by
      intro i; fin_cases i <;>
        (cases hb : b5Get act _ <;> simp [v0, b5Get, SO9Cert.V5.get] at hb ⊢ <;> simp [hb])
    -- Step 1: Push x upward to y0 with: off-active = hiA, N=0 active = hiA, and active N-sum = RHS!
    let x1 : Fin 5 → ℝ := fun i =>
      if b5Get act i = true ∧ N i.val ≠ 0 then x i else (hiA.get i.val : ℝ)
    have hx_le_x1 : ∀ i : Fin 5, x i ≤ x1 i := fun i => by
      dsimp only [x1]; split_ifs
      · exact le_rfl
      · exact hx_hi i
    have hx1_lo : ∀ i : Fin 5, (loA.get i.val : ℝ) ≤ x1 i := fun i => (hx_lo i).trans (hx_le_x1 i)
    have hx1_hi : ∀ i : Fin 5, x1 i ≤ (hiA.get i.val : ℝ) := fun i => by
      dsimp only [x1]; split_ifs
      · exact hx_hi i
      · exact le_rfl
    have hx1_sum_le : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x1 i else 0) ≤ (RHS : ℝ) := by
      have heq : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x1 i else 0)
          = ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hact : b5Get act i = true
        · by_cases hN0 : N i.val = 0
          · simp [hact, hN0]
          · simp [x1, hact, hN0]
        · simp [hact]
      rw [heq]; exact hx_cut
    -- Interpolate y0 = (1 - t) • x1 + t • hiA to hit sum = RHS exactly!
    set S1 : ℝ := ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * x1 i else 0)
    set Sh : ℝ := ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * (hiA.get i.val : ℝ) else 0)
    have hS1_lt_Sh : S1 < Sh := lt_of_le_of_lt hx1_sum_le hhi_gt_r
    set t : ℝ := ((RHS : ℝ) - S1) / (Sh - S1)
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1_sum_le) (sub_pos.mpr hS1_lt_Sh).le
    have ht_le1 : t ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hS1_lt_Sh)]; linarith
    let y0 : Fin 5 → ℝ := fun i => (1 - t) * x1 i + t * (hiA.get i.val : ℝ)
    have hx_le_y0 : ∀ i : Fin 5, x i ≤ y0 i := fun i => by
      have h1 : x1 i ≤ (hiA.get i.val : ℝ) := hx1_hi i
      have h2 : x1 i ≤ y0 i := by dsimp only [y0]; nlinarith
      exact (hx_le_x1 i).trans h2
    have hy0_lo : ∀ i : Fin 5, (loA.get i.val : ℝ) ≤ y0 i := fun i => (hx_lo i).trans (hx_le_y0 i)
    have hy0_hi : ∀ i : Fin 5, y0 i ≤ (hiA.get i.val : ℝ) := fun i => by
      have h1 : x1 i ≤ (hiA.get i.val : ℝ) := hx1_hi i
      dsimp only [y0]; nlinarith
    have hy0_off : ∀ i : Fin 5, (b5Get act i = false ∨ N i.val = 0) → y0 i = (hiA.get i.val : ℝ) := fun i hor => by
      have hx1_eq : x1 i = (hiA.get i.val : ℝ) := by
        dsimp only [x1]; split_ifs with h
        · rcases hor with hf | h0
          · exact False.elim (by rw [hf] at h; exact Bool.false_ne_true h.1)
          · exact False.elim (h.2 h0)
        · rfl
      dsimp only [y0]; rw [hx1_eq]; ring
    have hy0_sum : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y0 i else 0) = (RHS : ℝ) := by
      have hsplit : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y0 i else 0)
          = (1 - t) * S1 + t * Sh := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hact : b5Get act i = true
        · simp only [hact, ↓reduceIte, y0]; ring
        · simp [hact]
      rw [hsplit]; dsimp only [t]; field_simp [(sub_pos.mpr hS1_lt_Sh).ne']; ring
    -- Step 2: Strong induction on the number of strictly interior active coordinates!
    let freeSet (y : Fin 5 → ℝ) : Finset (Fin 5) :=
      Finset.univ.filter fun i => b5Get act i = true ∧ (loA.get i.val : ℝ) < y i ∧ y i < (hiA.get i.val : ℝ)
    have hpoly : ∀ m : ℕ, ∀ y : Fin 5 → ℝ,
        (freeSet y).card ≤ m →
        (∀ i : Fin 5, (loA.get i.val : ℝ) ≤ y i) →
        (∀ i : Fin 5, y i ≤ (hiA.get i.val : ℝ)) →
        (∀ i : Fin 5, (b5Get act i = false ∨ N i.val = 0) → y i = (hiA.get i.val : ℝ)) →
        (∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0) = (RHS : ℝ)) →
        ladder5A (fun i => y i / (SO9Cert.SC : ℝ)) v k ≤ B := by
      intro m
      induction m with
      | zero =>
        -- Actually handle m ≤ 1 inside the step; here m = 0 means freeSet y = ∅.
        intro y hm hy_lo hy_hi hy_off hy_sum
        -- Find j ∈ active with N j > 0 and y j < hiA j
        have hex_j : ∃ j : Fin 5, b5Get act j = true ∧ N j.val ≠ 0 ∧ y j < (hiA.get j.val : ℝ) := by
          by_contra hall; push Not at hall
          have hge : Sh ≤ ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hact : b5Get act i = true
            · by_cases hN0 : N i.val = 0
              · simp [hact, hN0]
              · simp only [hact, ↓reduceIte]
                exact mul_le_mul_of_nonneg_left (hall i hact hN0) (Nat.cast_nonneg _)
            · simp [hact]
          linarith [hy_sum, hhi_gt_r]
        obtain ⟨j, hj_act, hj_N, hj_lt⟩ := hex_j
        -- Since freeSet y = ∅, every active i has y i = loA i or y i = hiA i!
        have hbin : ∀ i : Fin 5, b5Get act i = true → y i = (loA.get i.val : ℝ) ∨ y i = (hiA.get i.val : ℝ) := by
          intro i hi_act
          by_contra hnot; push Not at hnot
          have hmem : i ∈ freeSet y := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hi_act, lt_of_le_of_ne (hy_lo i) hnot.1.symm, lt_of_le_of_ne (hy_hi i) hnot.2⟩
          have hpos : 0 < (freeSet y).card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        -- Build integer vertex target matching y at every i ≠ j (and v0 at j)
        let target : SO9Cert.V5 :=
          ⟨if y 0 = (hiA.get 0 : ℝ) then hiA.a0 else loA.a0,
           if y 1 = (hiA.get 1 : ℝ) then hiA.a1 else loA.a1,
           if y 2 = (hiA.get 2 : ℝ) then hiA.a2 else loA.a2,
           if y 3 = (hiA.get 3 : ℝ) then hiA.a3 else loA.a3,
           if y 4 = (hiA.get 4 : ℝ) then hiA.a4 else loA.a4⟩
        have htarget_get : ∀ i : Fin 5, target.get i.val = if y i = (hiA.get i.val : ℝ) then hiA.get i.val else loA.get i.val := by
          intro i; fin_cases i <;> rfl
        have htarget_eq_y : ∀ i : Fin 5, (target.get i.val : ℝ) = y i := fun i => by
          rw [htarget_get i]
          by_cases hact : b5Get act i = true
          · rcases hbin i hact with hlo | hhi
            · by_cases heq : y i = (hiA.get i.val : ℝ)
              · simp [heq]
              · simp only [heq, ↓reduceIte]; exact hlo.symm
            · simp [hhi]
          · have hfalse : b5Get act i = false := Bool.eq_false_iff.mpr hact
            simp [hy_off i (Or.inl hfalse)]
        let bs := SO9Cert.filterBranch loA hiA N j.val R_rem active
        have hused_eq : (SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active : ℝ)
            = (RHS : ℝ) - (N j.val : ℝ) * y j := by
          rw [sumList_activeList_real]
          have hsum_all : ∑ i : Fin 5, (if b5Get act i = true then
                ((if SO9Cert.eqB i.val j.val then 0 else N i.val * target.get i.val : ℕ) : ℝ) else 0)
              + (N j.val : ℝ) * y j
              = ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0) := by
            have hsingle : (N j.val : ℝ) * y j
                = ∑ i : Fin 5, (if i = j then (N i.val : ℝ) * y i else 0) := by
              rw [Finset.sum_ite_eq' Finset.univ j]; simp
            rw [hsingle, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hij : i = j
            · subst hij; simp [hj_act, eqB_eq_true]
            · have hne : SO9Cert.eqB i.val j.val = false :=
                Bool.eq_false_iff.mpr fun h => hij (Fin.ext (eqB_eq_true.mp h))
              by_cases hact : b5Get act i = true
              · simp [hact, hij, hne, htarget_eq_y i]
              · simp [hact, hij]
          linarith [hy_sum]
        have hused_le : SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active ≤ RHS := by
          have hnn : 0 ≤ (N j.val : ℝ) * y j := mul_nonneg (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (hy_lo j))
          have : (SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active : ℝ) ≤ (RHS : ℝ) := by
            linarith
          exact_mod_cast this
        have hrem_eq : ((RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active : ℕ) : ℝ)
            = (N j.val : ℝ) * y j := by
          rw [Nat.cast_sub hused_le, hused_eq]; ring
        have hrem_lo : N j.val * loA.get j.val
            ≤ RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active := by
          have : ((N j.val * loA.get j.val : ℕ) : ℝ) ≤ (N j.val : ℝ) * y j := by
            rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hy_lo j) (Nat.cast_nonneg _)
          rw [← hrem_eq] at this; exact_mod_cast this
        have hrem_hi : RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active
            ≤ N j.val * hiA.get j.val := by
          have : (N j.val : ℝ) * y j ≤ ((N j.val * hiA.get j.val : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hy_hi j) (Nat.cast_nonneg _)
          rw [← hrem_eq] at this; exact_mod_cast this
        let used := SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target.get i) active
        let xj := SO9Cert.nmin (hiA.get j.val) (SO9Cert.cdiv (RHS - used) (N j.val))
        let w : SO9Cert.V5 := target.set j.val xj
        have hw_mem : w ∈ SO9Cert.cutLoop loA hiA active N RHS R_rem v0 active [] := by
          refine mem_cutLoop_of_j ((mem_activeList_iff act j).mpr hj_act) hj_N fun acc0 => ?_
          refine enumBits_reaches bs (nodup_filterBranch _ _ _ _ _ (nodup_activeList act))
            (fun b hb => lt5_of_mem_activeList ((mem_filterBranch_iff _ _ _ _ _ _ _).mp hb).1)
            v0 target ?_ ?_ hused_le hrem_lo hrem_hi acc0
          · intro i hi_not
            rw [hv0_get i, htarget_get i]
            by_cases hact : b5Get act i = true
            · simp only [hact, ↓reduceIte]
              split_ifs with hyhi
              · -- target has hiA i, v0 has loA i -> must be loA i = hiA i!
                by_contra hne_lh
                have hlt_lh : loA.get i.val < hiA.get i.val := lt_of_le_of_ne (hlo_le_hi i) hne_lh
                have hij : i.val ≠ j.val := fun heq => by
                  have : i = j := Fin.ext heq; subst this; linarith
                -- Bound N i * (hiA i - loA i) ≤ R_rem!
                have hR_rem_r : (R_rem : ℝ)
                    = ∑ l : Fin 5, (if b5Get act l = true then (N l.val : ℝ) * (y l - (loA.get l.val : ℝ)) else 0) := by
                  rw [show (R_rem : ℝ) = (RHS : ℝ) - (SO9Cert.sumList (fun l => N l * loA.get l) active : ℝ) from
                    Nat.cast_sub hlo_le_nat, ← hy_sum, sumList_activeList_real, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  by_cases hl : b5Get act l = true
                  · simp only [hl, ↓reduceIte, Nat.cast_mul]; ring
                  · simp [hl]
                have hterm_le : ((N i.val * (hiA.get i.val - loA.get i.val) : ℕ) : ℝ) ≤ (R_rem : ℝ) := by
                  rw [hR_rem_r, Nat.cast_mul, Nat.cast_sub (hlo_le_hi i)]
                  have hsing := Finset.single_le_sum (f := fun l : Fin 5 =>
                    if b5Get act l = true then (N l.val : ℝ) * (y l - (loA.get l.val : ℝ)) else 0)
                    (fun l _ => by
                      by_cases hl : b5Get act l = true
                      · simp only [hl, ↓reduceIte]; exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hy_lo l))
                      · simp [hl]) (Finset.mem_univ i)
                  simpa [hact, hyhi] using hsing
                have hle_rem : N i.val * (hiA.get i.val - loA.get i.val) ≤ R_rem := by exact_mod_cast hterm_le
                exact hi_not ((mem_filterBranch_iff _ _ _ _ _ _ _).mpr
                  ⟨(mem_activeList_iff act i).mpr hact, hij, hlt_lh, hle_rem⟩)
              · rfl
            · have hfalse : b5Get act i = false := Bool.eq_false_iff.mpr hact
              simp [hact, hy_off i (Or.inl hfalse)]
          · intro i hi_in
            rw [hv0_get i, htarget_get i]
            have hi_act : b5Get act i = true := (mem_activeList_iff act i).mp
              ((mem_filterBranch_iff _ _ _ _ _ _ _).mp hi_in).1
            simp only [hi_act, ↓reduceIte]
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
        have hy_le_w : ∀ i : Fin 5, y i ≤ (w.get i.val : ℝ) := fun i => by
          by_cases hij : i = j
          · subst hij
            change y i ≤ ((target.set i.val xj).get i.val : ℝ)
            rw [v5_set_get_eq target i xj]
            simp only [xj, nmin_eq_min, Nat.cast_min]
            refine le_min (hy_hi i) ?_
            have hNj_pos : (0 : ℝ) < (N i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj_N
            have hcdiv := cdiv_spec (RHS - used) (N i.val) (Nat.pos_of_ne_zero hj_N)
            have hcdiv_r : ((RHS - used : ℕ) : ℝ) ≤ (SO9Cert.cdiv (RHS - used) (N i.val) : ℝ) * (N i.val : ℝ) := by
              exact_mod_cast hcdiv
            rw [hrem_eq] at hcdiv_r
            nlinarith
          · change y i ≤ ((target.set j.val xj).get i.val : ℝ)
            rw [v5_set_get_ne target (Ne.symm hij), htarget_eq_y i]
        have hy_nn : ∀ i : Fin 5, 0 ≤ y i / (SO9Cert.SC : ℝ) := fun i =>
          div_nonneg (le_trans (Nat.cast_nonneg _) (hy_lo i)) hSC_pos.le
        have hdiv_le : ∀ i : Fin 5, y i / (SO9Cert.SC : ℝ) ≤ (w.get i.val : ℝ) / (SO9Cert.SC : ℝ) := fun i =>
          div_le_div_of_nonneg_right (hy_le_w i) hSC_pos.le
        exact (ladder5A_mono_a hy_nn hdiv_le hv_nn hk).trans (hverts w hw_mem)
      | succ m ih =>
        intro y hm hy_lo hy_hi hy_off hy_sum
        by_cases hcard : (freeSet y).card ≤ 1
        · -- Base case: ≤ 1 free coordinate!
          have hex_j : ∃ j : Fin 5, b5Get act j = true ∧ N j.val ≠ 0 ∧
              (∀ i : Fin 5, b5Get act i = true → i ≠ j → y i = (loA.get i.val : ℝ) ∨ y i = (hiA.get i.val : ℝ)) := by
            rcases Finset.eq_empty_or_nonempty (freeSet y) with hempty | ⟨j, hj⟩
            · -- No free coordinates: find any active j with N j ≠ 0 and y j < hiA j
              have hex : ∃ j : Fin 5, b5Get act j = true ∧ N j.val ≠ 0 ∧ y j < (hiA.get j.val : ℝ) := by
                by_contra hall; push Not at hall
                have hge : Sh ≤ ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  by_cases hact : b5Get act i = true
                  · by_cases hN0 : N i.val = 0
                    · simp [hact, hN0]
                    · simp only [hact, ↓reduceIte]
                      exact mul_le_mul_of_nonneg_left (hall i hact hN0) (Nat.cast_nonneg _)
                  · simp [hact]
                linarith [hy_sum, hhi_gt_r]
              obtain ⟨j, hj_act, hj_N, _⟩ := hex
              refine ⟨j, hj_act, hj_N, fun i hi_act _ => ?_⟩
              by_contra hnot; push Not at hnot
              have hmem : i ∈ freeSet y := Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, hi_act, lt_of_le_of_ne (hy_lo i) hnot.1.symm, lt_of_le_of_ne (hy_hi i) hnot.2⟩
              rw [hempty] at hmem; exact Finset.notMem_empty i hmem
            · have hj_props := (Finset.mem_filter.mp hj).2
              have hj_N : N j.val ≠ 0 := fun h0 => by linarith [hy_off j (Or.inr h0), hj_props.2.2]
              refine ⟨j, hj_props.1, hj_N, fun i hi_act hij => ?_⟩
              by_contra hnot; push Not at hnot
              have hi_mem : i ∈ freeSet y := Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, hi_act, lt_of_le_of_ne (hy_lo i) hnot.1.symm, lt_of_le_of_ne (hy_hi i) hnot.2⟩
              have h2 : 2 ≤ (freeSet y).card :=
                Finset.one_lt_card.mpr ⟨i, hi_mem, j, hj, hij⟩
              omega
          obtain ⟨j, hj_act, hj_N, hbin⟩ := hex_j
          -- Build integer target matching y at every i ≠ j
          let target : SO9Cert.V5 :=
            ⟨if y 0 = (hiA.get 0 : ℝ) then hiA.a0 else loA.a0,
             if y 1 = (hiA.get 1 : ℝ) then hiA.a1 else loA.a1,
             if y 2 = (hiA.get 2 : ℝ) then hiA.a2 else loA.a2,
             if y 3 = (hiA.get 3 : ℝ) then hiA.a3 else loA.a3,
             if y 4 = (hiA.get 4 : ℝ) then hiA.a4 else loA.a4⟩
          have htarget_get : ∀ i : Fin 5, target.get i.val = if y i = (hiA.get i.val : ℝ) then hiA.get i.val else loA.get i.val := by
            intro i; fin_cases i <;> rfl
          have htarget_eq_y : ∀ i : Fin 5, i ≠ j → (target.get i.val : ℝ) = y i := fun i hij => by
            rw [htarget_get i]
            by_cases hact : b5Get act i = true
            · rcases hbin i hact hij with hlo | hhi
              · by_cases heq : y i = (hiA.get i.val : ℝ)
                · simp [heq]
                · simp only [heq, ↓reduceIte]; exact hlo.symm
              · simp [hhi]
            · have hfalse : b5Get act i = false := Bool.eq_false_iff.mpr hact
              simp [hy_off i (Or.inl hfalse)]
          -- Wait: at j, target.get j might be loA j (since y j < hiA j or y j = loA j), and we need v0.get j = target.get j!
          -- Better: force target at j to equal loA j directly via target.set j.val (loA.get j.val)!
          let target' : SO9Cert.V5 := target.set j.val (loA.get j.val)
          have htarget'_eq_y : ∀ i : Fin 5, i ≠ j → (target'.get i.val : ℝ) = y i := fun i hij => by
            change ((target.set j.val (loA.get j.val)).get i.val : ℝ) = y i
            rw [v5_set_get_ne target (Ne.symm hij)]
            exact htarget_eq_y i hij
          have htarget'_j : target'.get j.val = loA.get j.val := v5_set_get_eq target j (loA.get j.val)
          let bs := SO9Cert.filterBranch loA hiA N j.val R_rem active
          have hused_eq : (SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active : ℝ)
              = (RHS : ℝ) - (N j.val : ℝ) * y j := by
            rw [sumList_activeList_real]
            have hsum_all : ∑ i : Fin 5, (if b5Get act i = true then
                  ((if SO9Cert.eqB i.val j.val then 0 else N i.val * target'.get i.val : ℕ) : ℝ) else 0)
                + (N j.val : ℝ) * y j
                = ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0) := by
              have hsingle : (N j.val : ℝ) * y j
                  = ∑ i : Fin 5, (if i = j then (N i.val : ℝ) * y i else 0) := by
                rw [Finset.sum_ite_eq' Finset.univ j]; simp
              rw [hsingle, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hij : i = j
              · subst hij; simp [hj_act, eqB_eq_true]
              · have hne : SO9Cert.eqB i.val j.val = false :=
                  Bool.eq_false_iff.mpr fun h => hij (Fin.ext (eqB_eq_true.mp h))
                by_cases hact : b5Get act i = true
                · simp [hact, hij, hne, htarget'_eq_y i hij]
                · simp [hact, hij]
            linarith [hy_sum]
          have hused_le : SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active ≤ RHS := by
            have hnn : 0 ≤ (N j.val : ℝ) * y j := mul_nonneg (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (hy_lo j))
            have : (SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active : ℝ) ≤ (RHS : ℝ) := by
              linarith
            exact_mod_cast this
          have hrem_eq : ((RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active : ℕ) : ℝ)
              = (N j.val : ℝ) * y j := by
            rw [Nat.cast_sub hused_le, hused_eq]; ring
          have hrem_lo : N j.val * loA.get j.val
              ≤ RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active := by
            have : ((N j.val * loA.get j.val : ℕ) : ℝ) ≤ (N j.val : ℝ) * y j := by
              rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hy_lo j) (Nat.cast_nonneg _)
            rw [← hrem_eq] at this; exact_mod_cast this
          have hrem_hi : RHS - SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active
              ≤ N j.val * hiA.get j.val := by
            have : (N j.val : ℝ) * y j ≤ ((N j.val * hiA.get j.val : ℕ) : ℝ) := by
              rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hy_hi j) (Nat.cast_nonneg _)
            rw [← hrem_eq] at this; exact_mod_cast this
          let used := SO9Cert.sumList (fun i => if SO9Cert.eqB i j.val then 0 else N i * target'.get i) active
          let xj := SO9Cert.nmin (hiA.get j.val) (SO9Cert.cdiv (RHS - used) (N j.val))
          let w : SO9Cert.V5 := target'.set j.val xj
          have hw_mem : w ∈ SO9Cert.cutLoop loA hiA active N RHS R_rem v0 active [] := by
            refine mem_cutLoop_of_j ((mem_activeList_iff act j).mpr hj_act) hj_N fun acc0 => ?_
            refine enumBits_reaches bs (nodup_filterBranch _ _ _ _ _ (nodup_activeList act))
              (fun b hb => lt5_of_mem_activeList ((mem_filterBranch_iff _ _ _ _ _ _ _).mp hb).1)
              v0 target' ?_ ?_ hused_le hrem_lo hrem_hi acc0
            · intro i hi_not
              by_cases hij : i = j
              · subst hij; rw [hv0_get i, htarget'_j, hj_act]; rfl
              · rw [hv0_get i]
                change (if b5Get act i = true then loA.get i.val else hiA.get i.val)
                  = (target.set j.val (loA.get j.val)).get i.val
                rw [v5_set_get_ne target (Ne.symm hij), htarget_get i]
                by_cases hact : b5Get act i = true
                · simp only [hact, ↓reduceIte]
                  split_ifs with hyhi
                  · by_contra hne_lh
                    have hlt_lh : loA.get i.val < hiA.get i.val := lt_of_le_of_ne (hlo_le_hi i) hne_lh
                    have hij_val : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
                    have hR_rem_r : (R_rem : ℝ)
                        = ∑ l : Fin 5, (if b5Get act l = true then (N l.val : ℝ) * (y l - (loA.get l.val : ℝ)) else 0) := by
                      rw [show (R_rem : ℝ) = (RHS : ℝ) - (SO9Cert.sumList (fun l => N l * loA.get l) active : ℝ) from
                        Nat.cast_sub hlo_le_nat, ← hy_sum, sumList_activeList_real, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun l _ => ?_
                      by_cases hl : b5Get act l = true
                      · simp only [hl, ↓reduceIte, Nat.cast_mul]; ring
                      · simp [hl]
                    have hterm_le : ((N i.val * (hiA.get i.val - loA.get i.val) : ℕ) : ℝ) ≤ (R_rem : ℝ) := by
                      rw [hR_rem_r, Nat.cast_mul, Nat.cast_sub (hlo_le_hi i)]
                      have hsing := Finset.single_le_sum (f := fun l : Fin 5 =>
                        if b5Get act l = true then (N l.val : ℝ) * (y l - (loA.get l.val : ℝ)) else 0)
                        (fun l _ => by
                          by_cases hl : b5Get act l = true
                          · simp only [hl, ↓reduceIte]; exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hy_lo l))
                          · simp [hl]) (Finset.mem_univ i)
                      simpa [hact, hyhi] using hsing
                    have hle_rem : N i.val * (hiA.get i.val - loA.get i.val) ≤ R_rem := by exact_mod_cast hterm_le
                    exact hi_not ((mem_filterBranch_iff _ _ _ _ _ _ _).mpr
                      ⟨(mem_activeList_iff act i).mpr hact, hij_val, hlt_lh, hle_rem⟩)
                  · rfl
                · have hfalse : b5Get act i = false := Bool.eq_false_iff.mpr hact
                  simp [hact, hy_off i (Or.inl hfalse)]
            · intro i hi_in
              have hij_val : i.val ≠ j.val := ((mem_filterBranch_iff _ _ _ _ _ _ _).mp hi_in).2.1
              have hij : i ≠ j := fun h => hij_val (congrArg Fin.val h)
              have hi_act : b5Get act i = true := (mem_activeList_iff act i).mp
                ((mem_filterBranch_iff _ _ _ _ _ _ _).mp hi_in).1
              rw [hv0_get i]
              change (target.set j.val (loA.get j.val)).get i.val = _ ∨ _
              rw [v5_set_get_ne target (Ne.symm hij), htarget_get i]
              simp only [hi_act, ↓reduceIte]
              split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
          have hy_le_w : ∀ i : Fin 5, y i ≤ (w.get i.val : ℝ) := fun i => by
            by_cases hij : i = j
            · subst hij
              change y i ≤ ((target'.set i.val xj).get i.val : ℝ)
              rw [v5_set_get_eq target' i xj]
              simp only [xj, nmin_eq_min, Nat.cast_min]
              refine le_min (hy_hi i) ?_
              have hNj_pos : (0 : ℝ) < (N i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj_N
              have hcdiv := cdiv_spec (RHS - used) (N i.val) (Nat.pos_of_ne_zero hj_N)
              have hcdiv_r : ((RHS - used : ℕ) : ℝ) ≤ (SO9Cert.cdiv (RHS - used) (N i.val) : ℝ) * (N i.val : ℝ) := by
                exact_mod_cast hcdiv
              rw [hrem_eq] at hcdiv_r
              nlinarith
            · change y i ≤ ((target'.set j.val xj).get i.val : ℝ)
              rw [v5_set_get_ne target' (Ne.symm hij), htarget'_eq_y i hij]
          have hy_nn : ∀ i : Fin 5, 0 ≤ y i / (SO9Cert.SC : ℝ) := fun i =>
            div_nonneg (le_trans (Nat.cast_nonneg _) (hy_lo i)) hSC_pos.le
          have hdiv_le : ∀ i : Fin 5, y i / (SO9Cert.SC : ℝ) ≤ (w.get i.val : ℝ) / (SO9Cert.SC : ℝ) := fun i =>
            div_le_div_of_nonneg_right (hy_le_w i) hSC_pos.le
          exact (ladder5A_mono_a hy_nn hdiv_le hv_nn hk).trans (hverts w hw_mem)
        · -- Inductive case: ≥ 2 free coordinates! Split along hyperplane direction.
          have hgt1 : 1 < (freeSet y).card := by omega
          obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hgt1
          have hp1 := (Finset.mem_filter.mp hi1).2
          have hp2 := (Finset.mem_filter.mp hi2).2
          have hN1_pos : (0 : ℝ) < (N i1.val : ℝ) := by
            have h0 : N i1.val ≠ 0 := fun h => by linarith [hy_off i1 (Or.inr h), hp1.2.2]
            exact_mod_cast Nat.pos_of_ne_zero h0
          have hN2_pos : (0 : ℝ) < (N i2.val : ℝ) := by
            have h0 : N i2.val ≠ 0 := fun h => by linarith [hy_off i2 (Or.inr h), hp2.2.2]
            exact_mod_cast Nat.pos_of_ne_zero h0
          let tP : ℝ := min (((hiA.get i1.val : ℝ) - y i1) / (N i2.val : ℝ))
                            ((y i2 - (loA.get i2.val : ℝ)) / (N i1.val : ℝ))
          let tM : ℝ := min ((y i1 - (loA.get i1.val : ℝ)) / (N i2.val : ℝ))
                            (((hiA.get i2.val : ℝ) - y i2) / (N i1.val : ℝ))
          have htP_pos : 0 < tP := lt_min (div_pos (sub_pos.mpr hp1.2.2) hN2_pos) (div_pos (sub_pos.mpr hp2.2.1) hN1_pos)
          have htM_pos : 0 < tM := lt_min (div_pos (sub_pos.mpr hp1.2.1) hN2_pos) (div_pos (sub_pos.mpr hp2.2.2) hN1_pos)
          let d : Fin 5 → ℝ := fun i =>
            if i = i1 then (N i2.val : ℝ) else if i = i2 then -(N i1.val : ℝ) else 0
          let yP : Fin 5 → ℝ := fun i => y i + tP * d i
          let yM : Fin 5 → ℝ := fun i => y i - tM * d i
          have hd_sum : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * d i else 0) = 0 := by
            have hterm : ∀ i : Fin 5,
                (if b5Get act i = true then (N i.val : ℝ) * d i else 0)
                = (if i = i1 then (N i1.val : ℝ) * (N i2.val : ℝ) else 0)
                  + (if i = i2 then -((N i2.val : ℝ) * (N i1.val : ℝ)) else 0) := fun i => by
              by_cases h1 : i = i1
              · subst h1; simp [d, hp1.1, hne]
              · by_cases h2 : i = i2
                · subst h2; simp [d, hp2.1, h1]
                · simp [d, h1, h2]
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
            simp; ring
          have hyP_sum : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * yP i else 0) = (RHS : ℝ) := by
            have hsp : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * yP i else 0)
                = ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0)
                  + tP * ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * d i else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hact : b5Get act i = true
              · simp only [hact, ↓reduceIte, yP]; ring
              · simp [hact]
            rw [hsp, hy_sum, hd_sum, mul_zero, add_zero]
          have hyM_sum : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * yM i else 0) = (RHS : ℝ) := by
            have hsp : ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * yM i else 0)
                = ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * y i else 0)
                  - tM * ∑ i : Fin 5, (if b5Get act i = true then (N i.val : ℝ) * d i else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hact : b5Get act i = true
              · simp only [hact, ↓reduceIte, yM]; ring
              · simp [hact]
            rw [hsp, hy_sum, hd_sum, mul_zero, sub_zero]
          have hyP_bounds : (∀ i, (loA.get i.val : ℝ) ≤ yP i) ∧ (∀ i, yP i ≤ (hiA.get i.val : ℝ)) := by
            constructor <;> intro i
            · by_cases h1 : i = i1
              · subst h1; simp only [yP, d, ↓reduceIte]; linarith only [hy_lo i, mul_nonneg htP_pos.le hN2_pos.le]
              · by_cases h2 : i = i2
                · subst h2; simp only [yP, d, h1, ↓reduceIte]
                  have hle : tP ≤ (y i - (loA.get i.val : ℝ)) / (N i1.val : ℝ) := min_le_right _ _
                  have := (le_div_iff₀ hN1_pos).mp hle
                  linarith only [this]
                · simp only [yP, d, h1, h2, ↓reduceIte, mul_zero, add_zero]; exact hy_lo i
            · by_cases h1 : i = i1
              · subst h1; simp only [yP, d, ↓reduceIte]
                have hle : tP ≤ ((hiA.get i.val : ℝ) - y i) / (N i2.val : ℝ) := min_le_left _ _
                have := (le_div_iff₀ hN2_pos).mp hle
                linarith only [this]
              · by_cases h2 : i = i2
                · subst h2; simp only [yP, d, h1, ↓reduceIte]; linarith only [hy_hi i, mul_nonneg htP_pos.le hN1_pos.le]
                · simp only [yP, d, h1, h2, ↓reduceIte, mul_zero, add_zero]; exact hy_hi i
          have hyM_bounds : (∀ i, (loA.get i.val : ℝ) ≤ yM i) ∧ (∀ i, yM i ≤ (hiA.get i.val : ℝ)) := by
            constructor <;> intro i
            · by_cases h1 : i = i1
              · subst h1; simp only [yM, d, ↓reduceIte]
                have hle : tM ≤ (y i - (loA.get i.val : ℝ)) / (N i2.val : ℝ) := min_le_left _ _
                have := (le_div_iff₀ hN2_pos).mp hle
                linarith only [this]
              · by_cases h2 : i = i2
                · subst h2; simp only [yM, d, h1, ↓reduceIte]; linarith only [hy_lo i, mul_nonneg htM_pos.le hN1_pos.le]
                · simp only [yM, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]; exact hy_lo i
            · by_cases h1 : i = i1
              · subst h1; simp only [yM, d, ↓reduceIte]; linarith only [hy_hi i, mul_nonneg htM_pos.le hN2_pos.le]
              · by_cases h2 : i = i2
                · subst h2; simp only [yM, d, h1, ↓reduceIte]
                  have hle : tM ≤ ((hiA.get i.val : ℝ) - y i) / (N i1.val : ℝ) := min_le_right _ _
                  have := (le_div_iff₀ hN1_pos).mp hle
                  linarith only [this]
                · simp only [yM, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]; exact hy_hi i
          have hyP_off : ∀ i, (b5Get act i = false ∨ N i.val = 0) → yP i = (hiA.get i.val : ℝ) := fun i hor => by
            have hne1 : i ≠ i1 := fun h => by subst h; rcases hor with hf | h0 <;> [rw [hf] at hp1; exact hN1_pos.ne' (by exact_mod_cast h0)]; exact Bool.false_ne_true hp1.1
            have hne2 : i ≠ i2 := fun h => by subst h; rcases hor with hf | h0 <;> [rw [hf] at hp2; exact hN2_pos.ne' (by exact_mod_cast h0)]; exact Bool.false_ne_true hp2.1
            simp only [yP, d, hne1, hne2, ↓reduceIte, mul_zero, add_zero]
            exact hy_off i hor
          have hyM_off : ∀ i, (b5Get act i = false ∨ N i.val = 0) → yM i = (hiA.get i.val : ℝ) := fun i hor => by
            have hne1 : i ≠ i1 := fun h => by subst h; rcases hor with hf | h0 <;> [rw [hf] at hp1; exact hN1_pos.ne' (by exact_mod_cast h0)]; exact Bool.false_ne_true hp1.1
            have hne2 : i ≠ i2 := fun h => by subst h; rcases hor with hf | h0 <;> [rw [hf] at hp2; exact hN2_pos.ne' (by exact_mod_cast h0)]; exact Bool.false_ne_true hp2.1
            simp only [yM, d, hne1, hne2, ↓reduceIte, mul_zero, sub_zero]
            exact hy_off i hor
          have hcard_P : (freeSet yP).card ≤ m := by
            have hsub : freeSet yP ⊂ freeSet y := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · by_cases h1 : i = i1
                · exact h1 ▸ hi1
                · by_cases h2 : i = i2
                  · exact h2 ▸ hi2
                  · have hprops := (Finset.mem_filter.mp hi).2
                    simp only [yP, d, h1, h2, ↓reduceIte, mul_zero, add_zero] at hprops
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hprops⟩
              · rcases min_cases (((hiA.get i1.val : ℝ) - y i1) / (N i2.val : ℝ))
                    ((y i2 - (loA.get i2.val : ℝ)) / (N i1.val : ℝ)) with ⟨ht, _⟩ | ⟨ht, _⟩
                · have hhit : yP i1 = (hiA.get i1.val : ℝ) := by
                    simp only [yP, d, ↓reduceIte, tP, ht]; field_simp [hN2_pos.ne']; ring
                  have := (Finset.mem_filter.mp (heq ▸ hi1)).2.2.2; linarith
                · have hhit : yP i2 = (loA.get i2.val : ℝ) := by
                    simp only [yP, d, hne.symm, ↓reduceIte, tP, ht]; field_simp [hN1_pos.ne']; ring
                  have := (Finset.mem_filter.mp (heq ▸ hi2)).2.2.1; linarith
            have := Finset.card_lt_card hsub; omega
          have hcard_M : (freeSet yM).card ≤ m := by
            have hsub : freeSet yM ⊂ freeSet y := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · by_cases h1 : i = i1
                · exact h1 ▸ hi1
                · by_cases h2 : i = i2
                  · exact h2 ▸ hi2
                  · have hprops := (Finset.mem_filter.mp hi).2
                    simp only [yM, d, h1, h2, ↓reduceIte, mul_zero, sub_zero] at hprops
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hprops⟩
              · rcases min_cases ((y i1 - (loA.get i1.val : ℝ)) / (N i2.val : ℝ))
                    (((hiA.get i2.val : ℝ) - y i2) / (N i1.val : ℝ)) with ⟨ht, _⟩ | ⟨ht, _⟩
                · have hhit : yM i1 = (loA.get i1.val : ℝ) := by
                    simp only [yM, d, ↓reduceIte, tM, ht]; field_simp [hN2_pos.ne']; ring
                  have := (Finset.mem_filter.mp (heq ▸ hi1)).2.2.1; linarith
                · have hhit : yM i2 = (hiA.get i2.val : ℝ) := by
                    simp only [yM, d, hne.symm, ↓reduceIte, tM, ht]; field_simp [hN1_pos.ne']; ring
                  have := (Finset.mem_filter.mp (heq ▸ hi2)).2.2.2; linarith
            have := Finset.card_lt_card hsub; omega
          have hBP := ih yP hcard_P hyP_bounds.1 hyP_bounds.2 hyP_off hyP_sum
          have hBM := ih yM hcard_M hyM_bounds.1 hyM_bounds.2 hyM_off hyM_sum
          set θ : ℝ := tP / (tP + tM)
          have hθ0 : 0 ≤ θ := div_nonneg htP_pos.le (add_pos htP_pos htM_pos).le
          have hθ1 : θ ≤ 1 := by rw [div_le_one (add_pos htP_pos htM_pos)]; linarith
          have hy_conv : (fun i => y i / (SO9Cert.SC : ℝ))
              = (fun i => (1 - θ) * (yP i / (SO9Cert.SC : ℝ)) + θ * (yM i / (SO9Cert.SC : ℝ))) := by
            funext i
            dsimp only [θ, yP, yM]
            field_simp [(add_pos htP_pos htM_pos).ne', hSC_pos.ne']; ring
          rw [hy_conv]
          have hcvx := ladder5A_convex_a
            (fun i => div_nonneg (le_trans (Nat.cast_nonneg _) (hyP_bounds.1 i)) hSC_pos.le)
            (fun i => div_nonneg (le_trans (Nat.cast_nonneg _) (hyM_bounds.1 i)) hSC_pos.le)
            hv_nn hk hθ0 hθ1
          linarith only [hcvx, mul_le_mul_of_nonneg_left hBP (sub_nonneg.mpr hθ1),
            mul_le_mul_of_nonneg_left hBM hθ0]
    have hstep_y0 : ladder5A a v k ≤ ladder5A (fun i => y0 i / (SO9Cert.SC : ℝ)) v k := by
      refine ladder5A_mono_a ha_nn (fun i => ?_) hv_nn hk
      rw [le_div_iff₀ hSC_pos]
      have := hx_le_y0 i; dsimp only [x] at this; linarith
    exact hstep_y0.trans (hpoly 5 y0 (by
      calc (freeSet y0).card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 5 := by simp) hy0_lo hy0_hi hy0_off hy0_sum)

private lemma checkZipVerts_sound (k M_u : ℕ) (vs bs : List SO9Cert.V5)
    (hok : SO9Cert.checkZipVerts k M_u vs bs = true) :
    ∀ w ∈ vs, ∃ b, SO9Cert.checkVertex w b k M_u = true := by
  induction vs generalizing bs with
  | nil => intro w hw; cases hw
  | cons v vs ih =>
    cases bs with
    | nil => cases hok
    | cons b bs =>
      unfold SO9Cert.checkZipVerts at hok
      simp only [Bool.and_eq_true] at hok
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact ⟨b, hok.1⟩
      · exact ih bs hok.2 w hrest

/-- **Soundness of `tightenStep`:**
If `u ∈ Δ₅` lies in `[lo / UScale, hi / UScale]` with `u 1 ≤ u 4` and `u 2 ≤ u 4`,
then `tightenStep lo hi = some (lo'', hi'')` and `u` remains in `[lo'' / UScale, hi'' / UScale]`. -/
private theorem tightenStep_sound (lo hi : SO9Cert.V5) (u : Fin 5 → ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin 5, u i = 1)
    (hz3 : u 1 ≤ u 4 ∧ u 2 ≤ u 4)
    (hlo : ∀ i : Fin 5, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i)
    (hhi : ∀ i : Fin 5, u i ≤ (hi.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) :
    ∃ lo'' hi'' : SO9Cert.V5, SO9Cert.tightenStep lo hi = some (lo'', hi'') ∧
      (∀ i : Fin 5, (lo''.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i) ∧
      (∀ i : Fin 5, u i ≤ (hi''.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) := by
  have hUS_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  let lo4 := SO9Cert.nmax lo.a4 (SO9Cert.nmax lo.a1 lo.a2)
  let hi1 := SO9Cert.nmin hi.a1 hi.a4
  let hi2 := SO9Cert.nmin hi.a2 hi.a4
  let lo' : SO9Cert.V5 := ⟨lo.a0, lo.a1, lo.a2, lo.a3, lo4⟩
  let hi' : SO9Cert.V5 := ⟨hi.a0, hi1, hi2, hi.a3, hi.a4⟩
  have hlo' : ∀ i : Fin 5, (lo'.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i := fun i => by
    fin_cases i
    · exact hlo 0
    · exact hlo 1
    · exact hlo 2
    · exact hlo 3
    · change (lo4 : ℝ) / (SO9Cert.UScale : ℝ) ≤ u 4
      simp only [lo4, nmax_eq_max, Nat.cast_max, div_le_iff₀ hUS_pos]
      have h1 : (lo.a1 : ℝ) ≤ u 1 * (SO9Cert.UScale : ℝ) := (div_le_iff₀ hUS_pos).mp (hlo 1)
      have h2 : (lo.a2 : ℝ) ≤ u 2 * (SO9Cert.UScale : ℝ) := (div_le_iff₀ hUS_pos).mp (hlo 2)
      have h4 : (lo.a4 : ℝ) ≤ u 4 * (SO9Cert.UScale : ℝ) := (div_le_iff₀ hUS_pos).mp (hlo 4)
      exact max_le h4 (max_le (by nlinarith) (by nlinarith))
  have hhi' : ∀ i : Fin 5, u i ≤ (hi'.get i.val : ℝ) / (SO9Cert.UScale : ℝ) := fun i => by
    fin_cases i
    · exact hhi 0
    · change u 1 ≤ (hi1 : ℝ) / (SO9Cert.UScale : ℝ)
      simp only [hi1, nmin_eq_min, Nat.cast_min, le_div_iff₀ hUS_pos]
      have h1 : u 1 * (SO9Cert.UScale : ℝ) ≤ (hi.a1 : ℝ) := (le_div_iff₀ hUS_pos).mp (hhi 1)
      have h4 : u 4 * (SO9Cert.UScale : ℝ) ≤ (hi.a4 : ℝ) := (le_div_iff₀ hUS_pos).mp (hhi 4)
      exact le_min h1 (by nlinarith)
    · change u 2 ≤ (hi2 : ℝ) / (SO9Cert.UScale : ℝ)
      simp only [hi2, nmin_eq_min, Nat.cast_min, le_div_iff₀ hUS_pos]
      have h2 : u 2 * (SO9Cert.UScale : ℝ) ≤ (hi.a2 : ℝ) := (le_div_iff₀ hUS_pos).mp (hhi 2)
      have h4 : u 4 * (SO9Cert.UScale : ℝ) ≤ (hi.a4 : ℝ) := (le_div_iff₀ hUS_pos).mp (hhi 4)
      exact le_min h2 (by nlinarith)
    · exact hhi 3
    · exact hhi 4
  have hle' : ∀ i : Fin 5, lo'.get i.val ≤ hi'.get i.val := fun i => by
    have h := (div_le_div_iff_of_pos_right hUS_pos).mp ((hlo' i).trans (hhi' i))
    exact_mod_cast h
  have hsum_lo' : lo'.sum ≤ SO9Cert.UScale := by
    have h1 : (lo'.sum : ℝ) / (SO9Cert.UScale : ℝ) ≤ 1 := by
      rw [v5_sum_eq, Finset.sum_div, ← hu_sum]
      exact Finset.sum_le_sum fun i _ => hlo' i
    have h2 : (lo'.sum : ℝ) ≤ (SO9Cert.UScale : ℝ) := by
      have := (div_le_iff₀ hUS_pos).mp h1; linarith
    exact_mod_cast h2
  have hsum_hi' : SO9Cert.UScale ≤ hi'.sum := by
    have h1 : 1 ≤ (hi'.sum : ℝ) / (SO9Cert.UScale : ℝ) := by
      rw [v5_sum_eq, Finset.sum_div, ← hu_sum]
      exact Finset.sum_le_sum fun i _ => hhi' i
    have h2 : (SO9Cert.UScale : ℝ) ≤ (hi'.sum : ℝ) := by
      have := (le_div_iff₀ hUS_pos).mp h1; linarith
    exact_mod_cast h2
  let sLo := lo'.sum; let sHi := hi'.sum
  let lo'' : SO9Cert.V5 :=
    ⟨SO9Cert.nmax lo'.a0 (SO9Cert.UScale - (sHi - hi'.a0)),
     SO9Cert.nmax lo'.a1 (SO9Cert.UScale - (sHi - hi'.a1)),
     SO9Cert.nmax lo'.a2 (SO9Cert.UScale - (sHi - hi'.a2)),
     SO9Cert.nmax lo'.a3 (SO9Cert.UScale - (sHi - hi'.a3)),
     SO9Cert.nmax lo'.a4 (SO9Cert.UScale - (sHi - hi'.a4))⟩
  let hi'' : SO9Cert.V5 :=
    ⟨SO9Cert.nmin hi'.a0 (SO9Cert.UScale - (sLo - lo'.a0)),
     SO9Cert.nmin hi'.a1 (SO9Cert.UScale - (sLo - lo'.a1)),
     SO9Cert.nmin hi'.a2 (SO9Cert.UScale - (sLo - lo'.a2)),
     SO9Cert.nmin hi'.a3 (SO9Cert.UScale - (sLo - lo'.a3)),
     SO9Cert.nmin hi'.a4 (SO9Cert.UScale - (sLo - lo'.a4))⟩
  have hlo''_get : ∀ i : Fin 5, lo''.get i.val = max (lo'.get i.val) (SO9Cert.UScale - (sHi - hi'.get i.val)) := by
    intro i; fin_cases i <;> simp [lo'', SO9Cert.V5.get, nmax_eq_max]
  have hhi''_get : ∀ i : Fin 5, hi''.get i.val = min (hi'.get i.val) (SO9Cert.UScale - (sLo - lo'.get i.val)) := by
    intro i; fin_cases i <;> simp [hi'', SO9Cert.V5.get, nmin_eq_min]
  have hlo'' : ∀ i : Fin 5, (lo''.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i := fun i => by
    rw [hlo''_get i, Nat.cast_max, div_le_iff₀ hUS_pos]
    refine max_le ((div_le_iff₀ hUS_pos).mp (hlo' i)) ?_
    by_cases hsub : sHi - hi'.get i.val ≤ SO9Cert.UScale
    · have hle_sHi : hi'.get i.val ≤ sHi := by
        dsimp only [sHi, SO9Cert.V5.sum]; fin_cases i <;> simp [SO9Cert.V5.get] <;> omega
      rw [Nat.cast_sub hsub, Nat.cast_sub hle_sHi]
      have hrest : 1 - u i ≤ ((sHi : ℝ) - (hi'.get i.val : ℝ)) / (SO9Cert.UScale : ℝ) := by
        have hsum_other : ∑ l ∈ Finset.univ.erase i, u l = 1 - u i := by
          have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i); linarith [hu_sum]
        have hsum_hi_other : ∑ l ∈ Finset.univ.erase i, (hi'.get l.val : ℝ) / (SO9Cert.UScale : ℝ)
            = ((sHi : ℝ) - (hi'.get i.val : ℝ)) / (SO9Cert.UScale : ℝ) := by
          have hsum_all : ∑ x : Fin 5, (hi'.get x.val : ℝ) / (SO9Cert.UScale : ℝ) = (sHi : ℝ) / (SO9Cert.UScale : ℝ) := by
            rw [← Finset.sum_div, ← v5_sum_eq]
          have := Finset.add_sum_erase Finset.univ (fun l : Fin 5 => (hi'.get l.val : ℝ) / (SO9Cert.UScale : ℝ)) (Finset.mem_univ i)
          rw [hsum_all] at this
          rw [sub_div]; linarith
        rw [← hsum_other, ← hsum_hi_other]
        exact Finset.sum_le_sum fun l _ => hhi' l
      have hrest' := (le_div_iff₀ hUS_pos).mp hrest
      linarith
    · have h0 : SO9Cert.UScale - (sHi - hi'.get i.val) = 0 := by omega
      rw [h0, Nat.cast_zero]; exact mul_nonneg (hu_nn i) hUS_pos.le
  have hhi'' : ∀ i : Fin 5, u i ≤ (hi''.get i.val : ℝ) / (SO9Cert.UScale : ℝ) := fun i => by
    rw [hhi''_get i, Nat.cast_min, le_div_iff₀ hUS_pos]
    refine le_min ((le_div_iff₀ hUS_pos).mp (hhi' i)) ?_
    have hle_sLo : lo'.get i.val ≤ sLo := by
      dsimp only [sLo, SO9Cert.V5.sum]; fin_cases i <;> simp [SO9Cert.V5.get] <;> omega
    have hsub : sLo - lo'.get i.val ≤ SO9Cert.UScale := by omega
    rw [Nat.cast_sub hsub, Nat.cast_sub hle_sLo]
    have hrest : ((sLo : ℝ) - (lo'.get i.val : ℝ)) / (SO9Cert.UScale : ℝ) ≤ 1 - u i := by
      have hsum_other : ∑ l ∈ Finset.univ.erase i, u l = 1 - u i := by
        have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i); linarith [hu_sum]
      have hsum_lo_other : ∑ l ∈ Finset.univ.erase i, (lo'.get l.val : ℝ) / (SO9Cert.UScale : ℝ)
          = ((sLo : ℝ) - (lo'.get i.val : ℝ)) / (SO9Cert.UScale : ℝ) := by
        have hsum_all : ∑ x : Fin 5, (lo'.get x.val : ℝ) / (SO9Cert.UScale : ℝ) = (sLo : ℝ) / (SO9Cert.UScale : ℝ) := by
          rw [← Finset.sum_div, ← v5_sum_eq]
        have := Finset.add_sum_erase Finset.univ (fun l : Fin 5 => (lo'.get l.val : ℝ) / (SO9Cert.UScale : ℝ)) (Finset.mem_univ i)
        rw [hsum_all] at this
        rw [sub_div]; linarith
      rw [← hsum_other, ← hsum_lo_other]
      exact Finset.sum_le_sum fun l _ => hlo' l
    have hrest' := (div_le_iff₀ hUS_pos).mp hrest
    linarith
  have hle'' : ∀ i : Fin 5, lo''.get i.val ≤ hi''.get i.val := fun i => by
    have h := (div_le_div_iff_of_pos_right hUS_pos).mp ((hlo'' i).trans (hhi'' i))
    exact_mod_cast h
  have hc1 : (SO9Cert.leB lo'.a0 hi'.a0 && SO9Cert.leB lo'.a1 hi'.a1 && SO9Cert.leB lo'.a2 hi'.a2 &&
      SO9Cert.leB lo'.a3 hi'.a3 && SO9Cert.leB lo'.a4 hi'.a4 &&
      SO9Cert.leB lo'.sum SO9Cert.UScale && SO9Cert.leB SO9Cert.UScale hi'.sum) = true := by
    simp only [Bool.and_eq_true, leB_eq_true]
    exact ⟨⟨⟨⟨⟨⟨hle' 0, hle' 1⟩, hle' 2⟩, hle' 3⟩, hle' 4⟩, hsum_lo'⟩, hsum_hi'⟩
  have hc2 : (SO9Cert.leB lo''.a0 hi''.a0 && SO9Cert.leB lo''.a1 hi''.a1 && SO9Cert.leB lo''.a2 hi''.a2 &&
      SO9Cert.leB lo''.a3 hi''.a3 && SO9Cert.leB lo''.a4 hi''.a4) = true := by
    simp only [Bool.and_eq_true, leB_eq_true]
    exact ⟨⟨⟨⟨hle'' 0, hle'' 1⟩, hle'' 2⟩, hle'' 3⟩, hle'' 4⟩
  refine ⟨lo'', hi'', ?_, hlo'', hhi''⟩
  unfold SO9Cert.tightenStep
  change (if (SO9Cert.leB lo'.a0 hi'.a0 && SO9Cert.leB lo'.a1 hi'.a1 && SO9Cert.leB lo'.a2 hi'.a2 &&
      SO9Cert.leB lo'.a3 hi'.a3 && SO9Cert.leB lo'.a4 hi'.a4 &&
      SO9Cert.leB lo'.sum SO9Cert.UScale && SO9Cert.leB SO9Cert.UScale hi'.sum) = true then
      if (SO9Cert.leB lo''.a0 hi''.a0 && SO9Cert.leB lo''.a1 hi''.a1 && SO9Cert.leB lo''.a2 hi''.a2 &&
          SO9Cert.leB lo''.a3 hi''.a3 && SO9Cert.leB lo''.a4 hi''.a4) = true
      then some (lo'', hi'') else none else none) = some (lo'', hi'')
  simp only [hc1, hc2, ↓reduceIte]

private theorem tightenN_sound (n : ℕ) (lo hi : SO9Cert.V5) (u : Fin 5 → ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin 5, u i = 1)
    (hz3 : u 1 ≤ u 4 ∧ u 2 ≤ u 4)
    (hlo : ∀ i : Fin 5, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i)
    (hhi : ∀ i : Fin 5, u i ≤ (hi.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) :
    ∃ lo' hi' : SO9Cert.V5, SO9Cert.tightenN n lo hi = some (lo', hi') ∧
      (∀ i : Fin 5, (lo'.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i) ∧
      (∀ i : Fin 5, u i ≤ (hi'.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) := by
  induction n generalizing lo hi with
  | zero => exact ⟨lo, hi, rfl, hlo, hhi⟩
  | succ n ih =>
    obtain ⟨l1, h1, hstep, hl1, hh1⟩ := tightenStep_sound lo hi u hu_nn hu_sum hz3 hlo hhi
    obtain ⟨l2, h2, hn, hl2, hh2⟩ := ih l1 h1 hl1 hh1
    exact ⟨l2, h2, by simp [SO9Cert.tightenN, hstep, hn], hl2, hh2⟩

private theorem tightenBox_sound (lo hi : SO9Cert.V5) (u : Fin 5 → ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin 5, u i = 1)
    (hz3 : u 1 ≤ u 4 ∧ u 2 ≤ u 4)
    (hlo : ∀ i : Fin 5, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i)
    (hhi : ∀ i : Fin 5, u i ≤ (hi.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) :
    ∃ lo' hi' : SO9Cert.V5, SO9Cert.tightenBox lo hi = some (lo', hi') ∧
      (∀ i : Fin 5, (lo'.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i) ∧
      (∀ i : Fin 5, u i ≤ (hi'.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) :=
  tightenN_sound 5 lo hi u hu_nn hu_sum hz3 hlo hhi

private lemma validK_bounds {k : ℕ} (hk : SO9Cert.validK k = true) : 1 ≤ k ∧ k ≤ 16 := by
  unfold SO9Cert.validK at hk
  simp only [Bool.or_eq_true, eqB_eq_true] at hk
  rcases hk with ((rfl | rfl) | rfl) | rfl <;> omega

private lemma checkVertex_validK {a b : SO9Cert.V5} {k M_u : ℕ}
    (hok : SO9Cert.checkVertex a b k M_u = true) : SO9Cert.validK k = true := by
  unfold SO9Cert.checkVertex at hok
  split_ifs at hok with hpre
  simp only [Bool.and_eq_true] at hpre
  exact hpre.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

/-- **Soundness of `checkLeaf loU hiU c`:**
For any `u, v ∈ Δ₅` with `u ∈ [loU / UScale, hiU / UScale]` and `∀ j, v j ≤ hiU.max5 / UScale`,
`checkLeaf loU hiU c = true` implies `ladder5 u v 16 ≤ TargetNum / TargetDen`. -/
private theorem checkLeaf_sound (loU hiU : SO9Cert.V5) (c : SO9Cert.LeafCert)
    (hok : SO9Cert.checkLeaf loU hiU c = true)
    (u v : Fin 5 → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1)
    (hlo : ∀ i : Fin 5, (loU.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i)
    (hhi : ∀ i : Fin 5, u i ≤ (hiU.get i.val : ℝ) / (SO9Cert.UScale : ℝ))
    (hv_cap : ∀ j : Fin 5, v j ≤ (hiU.max5 : ℝ) / (SO9Cert.UScale : ℝ)) :
    ladder5 u v 16 ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
  have hSC_pos : (0 : ℝ) < (SO9Cert.SC : ℝ) := by norm_num [SO9Cert.SC]
  have hUS_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
  cases c with
  | k1 =>
    have h1 := checkK1_sound loU hiU hok u v hu_nn hu_sum hv_nn hv_sum hlo hhi hv_cap
    exact (ladder5_mono hu_nn hv_nn (by omega) (by omega)).trans h1
  | hi k hiA b =>
    unfold SO9Cert.checkLeaf at hok
    simp only [Bool.and_eq_true, leB_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hvx⟩ := hok
    have ⟨hk1, hk16⟩ := validK_bounds (checkVertex_validK hvx)
    have hchk : ∀ i : Fin 5, hiU.get i.val * SO9Cert.powK SO9Cert.SC k ≤ SO9Cert.wOf i.val * SO9Cert.powK (hiA.get i.val) k * SO9Cert.UScale := by
      intro i; fin_cases i
      · exact h0.2
      · exact h1.2
      · exact h2.2
      · exact h3.2
      · exact h4.2
    have ha_le : ∀ i : Fin 5, (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ)) ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ) := fun i => by
      have hnat := hchk i
      rw [powK_eq_pow, powK_eq_pow] at hnat
      have hr : (hiU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ w5 i * (hiA.get i.val : ℝ) ^ k * (SO9Cert.UScale : ℝ) := by
        have hc := (Nat.cast_le (α := ℝ)).mpr hnat
        simpa only [Nat.cast_mul, Nat.cast_pow, w5] using hc
      have hu_hi : u i / w5 i ≤ ((hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ)) ^ k := by
        rw [div_pow, div_le_div_iff₀ (w5_pos i) (pow_pos hSC_pos k)]
        have hhi_i := (le_div_iff₀ hUS_pos).mp (hhi i)
        have h1' : u i * (SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ) ^ k
            ≤ (hiU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hhi_i (pow_nonneg hSC_pos.le k)
        have h2' : u i * (SO9Cert.SC : ℝ) ^ k * (SO9Cert.UScale : ℝ)
            ≤ (hiA.get i.val : ℝ) ^ k * w5 i * (SO9Cert.UScale : ℝ) := by linarith
        exact le_of_mul_le_mul_right h2' hUS_pos
      have hrpow := Real.rpow_le_rpow (div_nonneg (hu_nn i) (w5_pos i).le) hu_hi (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ)),
        mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hrpow
    have hmon := ladder5A_mono_a (fun i => Real.rpow_nonneg (div_nonneg (hu_nn i) (w5_pos i).le) _) ha_le hv_nn hk1
    have hbd := checkVertex_sound hiA b k hiU.max5 hvx v hv_nn hv_sum hv_cap
    exact (ladder5_mono hu_nn hv_nn hk1 hk16).trans (hmon.trans hbd)
  | cut k loA hiA act cSmall bs =>
    unfold SO9Cert.checkLeaf at hok
    simp only [Bool.and_eq_true, leB_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hfrz_le⟩, hab⟩, hzip⟩ := hok
    unfold SO9Cert.checkABounds at hab
    simp only [Bool.and_eq_true, leB_eq_true] at hab
    obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hab
    have hlo_le_hi : ∀ i : Fin 5, loA.get i.val ≤ hiA.get i.val := fun i => by
      fin_cases i
      · exact hc0.1.1.1
      · exact hc1.1.1.1
      · exact hc2.1.1.1
      · exact hc3.1.1.1
      · exact hc4.1.1.1
    have hlo_u : ∀ i : Fin 5, SO9Cert.wOf i.val * SO9Cert.powK (loA.get i.val) k * SO9Cert.UScale ≤ loU.get i.val * SO9Cert.powK SO9Cert.SC k := fun i => by
      fin_cases i
      · exact hc0.1.2
      · exact hc1.1.2
      · exact hc2.1.2
      · exact hc3.1.2
      · exact hc4.1.2
    have hhi_u : ∀ i : Fin 5, hiU.get i.val * SO9Cert.powK SO9Cert.SC k ≤ SO9Cert.wOf i.val * SO9Cert.powK (hiA.get i.val) k * SO9Cert.UScale := fun i => by
      fin_cases i
      · exact hc0.2
      · exact hc1.2
      · exact hc2.2
      · exact hc3.2
      · exact hc4.2
    let frozenLo : ℕ := (if act.b0 then 0 else loU.a0) + (if act.b1 then 0 else loU.a1) +
                        (if act.b2 then 0 else loU.a2) + (if act.b3 then 0 else loU.a3) +
                        (if act.b4 then 0 else loU.a4)
    have hfrz_eq : (frozenLo : ℝ) = ∑ i : Fin 5, (if b5Get act i = true then 0 else (loU.get i.val : ℝ)) := by
      rcases act with ⟨b0, b1, b2, b3, b4⟩
      simp only [frozenLo, Fin.sum_univ_five, b5Get, SO9Cert.V5.get, Nat.cast_add]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp
    have hsum_act_u : ∑ i : Fin 5, (if b5Get act i = true then u i else 0)
        ≤ ((SO9Cert.UScale - frozenLo : ℕ) : ℝ) / (SO9Cert.UScale : ℝ) := by
      rw [Nat.cast_sub hfrz_le, hfrz_eq, sub_div, div_self hUS_pos.ne', Finset.sum_div]
      have htot : ∑ i : Fin 5, (if b5Get act i = true then u i else 0)
          + ∑ i : Fin 5, (if b5Get act i = true then 0 else u i) = 1 := by
        rw [← Finset.sum_add_distrib, ← hu_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases h : b5Get act i = true <;> simp [h]
      have hfrz_le_u : ∑ i : Fin 5, (if b5Get act i = true then 0 else (loU.get i.val : ℝ)) / (SO9Cert.UScale : ℝ)
          ≤ ∑ i : Fin 5, (if b5Get act i = true then 0 else u i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : b5Get act i = true
        · simp [h]
        · simp only [h]; exact hlo i
      linarith
    -- Check whether cutVerts is empty or nonempty
    rcases List.eq_nil_or_concat (SO9Cert.cutVerts loA hiA act cSmall k (SO9Cert.UScale - frozenLo)) with hnil | ⟨vs', w0, hcons⟩
    · -- cutVerts = []: still impossible! Need k ≥ 1; if k = 0 then checkABounds still doesn't give k≥1?
      -- Wait: if k = 0, powK x 0 = 1, cutVerts might be empty? Let's handle k = 0 vs k ≥ 1!
      by_cases hk0 : k = 0
      · -- If k = 0, powK BScale 0 = 1, bu = 0, so N i = 0 for all i, so sumList (N i * hiA i) = 0 ≤ RHS,
        -- so cutVerts = [hiA] ≠ []! Contradiction with hnil!
        exfalso
        subst hk0
        unfold SO9Cert.cutVerts at hnil
        dsimp only [] at hnil
        have hzero : ∀ l : List ℕ, SO9Cert.sumList (fun i =>
            (SO9Cert.V5.mk (2 * SO9Cert.powKm1 cSmall.a0 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a1 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a2 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a3 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a4 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))).get i * hiA.get i) l = 0 := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ih =>
            have h0v : SO9Cert.V5.mk (2 * SO9Cert.powKm1 cSmall.a0 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a1 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a2 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a3 0 * (0 * SO9Cert.BScale * SO9Cert.UScale))
              (SO9Cert.powKm1 cSmall.a4 0 * (0 * SO9Cert.BScale * SO9Cert.UScale)) = ⟨0, 0, 0, 0, 0⟩ := by
              simp
            have hx0 : (SO9Cert.V5.mk 0 0 0 0 0).get x = 0 := by
              match x with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
            unfold SO9Cert.sumList
            rw [ih, h0v, hx0]; simp
        rw [hzero] at hnil
        simp [SO9Cert.leB] at hnil
      · have hk1 : 1 ≤ k := by omega
        -- Use cutVerts_sound with B = TargetNum / TargetDen (vacuously satisfied since cutVerts = []!)
        -- Wait: we need ladder5 u v 16 ≤ TargetNum / TargetDen, whereas cutVerts_sound gives ladder5 u v k ≤ B!
        -- Even better: cutVerts = [] actually derives False via cutVerts_sound with B = -1 (since ladder5 ≥ 0)!
        have ha_lo : ∀ i : Fin 5, (loA.get i.val : ℝ) / (SO9Cert.SC : ℝ) ≤ (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ)) := fun i => by
          have hnat := hlo_u i
          rw [powK_eq_pow, powK_eq_pow] at hnat
          have hr : w5 i * (loA.get i.val : ℝ) ^ k * (SO9Cert.UScale : ℝ) ≤ (loU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k := by
            have hc := (Nat.cast_le (α := ℝ)).mpr hnat
            simpa only [Nat.cast_mul, Nat.cast_pow, w5] using hc
          have hlo_i := (div_le_iff₀ hUS_pos).mp (hlo i)
          have hpow_le : ((loA.get i.val : ℝ) / (SO9Cert.SC : ℝ)) ^ k ≤ u i / w5 i := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hSC_pos k) (w5_pos i)]
            have h1' : (loU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ u i * (SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hlo_i (pow_nonneg hSC_pos.le k)
            have h2' : (loA.get i.val : ℝ) ^ k * w5 i * (SO9Cert.UScale : ℝ)
                ≤ u i * (SO9Cert.SC : ℝ) ^ k * (SO9Cert.UScale : ℝ) := by linarith
            exact le_of_mul_le_mul_right h2' hUS_pos
          have hrpow := Real.rpow_le_rpow (pow_nonneg (by positivity) k) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (loA.get i.val : ℝ) / (SO9Cert.SC : ℝ)),
            mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hrpow
        have ha_hi : ∀ i : Fin 5, (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ)) ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ) := fun i => by
          have hnat := hhi_u i
          rw [powK_eq_pow, powK_eq_pow] at hnat
          have hr : (hiU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ w5 i * (hiA.get i.val : ℝ) ^ k * (SO9Cert.UScale : ℝ) := by
            have hc := (Nat.cast_le (α := ℝ)).mpr hnat
            simpa only [Nat.cast_mul, Nat.cast_pow, w5] using hc
          have hhi_i := (le_div_iff₀ hUS_pos).mp (hhi i)
          have hpow_le : u i / w5 i ≤ ((hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ)) ^ k := by
            rw [div_pow, div_le_div_iff₀ (w5_pos i) (pow_pos hSC_pos k)]
            have h1' : u i * (SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ (hiU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hhi_i (pow_nonneg hSC_pos.le k)
            have h2' : u i * (SO9Cert.SC : ℝ) ^ k * (SO9Cert.UScale : ℝ)
                ≤ (hiA.get i.val : ℝ) ^ k * w5 i * (SO9Cert.UScale : ℝ) := by linarith
            exact le_of_mul_le_mul_right h2' hUS_pos
          have hrpow := Real.rpow_le_rpow (div_nonneg (hu_nn i) (w5_pos i).le) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ)),
            mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hrpow
        have hsum_ak : ∑ i : Fin 5, (if b5Get act i = true then w5 i * ((u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) ^ k else 0)
            ≤ ((SO9Cert.UScale - frozenLo : ℕ) : ℝ) / (SO9Cert.UScale : ℝ) := by
          refine le_trans (le_of_eq ?_) hsum_act_u
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hact : b5Get act i = true
          · simp only [hact, ↓reduceIte]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hu_nn i) (w5_pos i).le),
              one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one, mul_div_cancel₀ _ (w5_pos i).ne']
          · simp [hact]
        have hneg := cutVerts_sound loA hiA cSmall act k (SO9Cert.UScale - frozenLo) hk1 hlo_le_hi
          (fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) v (-1) hv_nn ha_lo ha_hi hsum_ak
          (fun w hw => by rw [hnil] at hw; cases hw)
        have hnn : 0 ≤ ladder5A (fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) v k := by
          have h0 : ladder5A (fun _ => 0) v k = 0 := by
            simp only [ladder5A]
            rw [show (Matrix.diagonal fun _ : Fin 5 => (0 : ℝ)) = 0 from Matrix.diagonal_zero]
            simp [zero_pow hk0]
          rw [← h0]
          exact ladder5A_mono_a (fun _ => le_rfl) (fun i => Real.rpow_nonneg (div_nonneg (hu_nn i) (w5_pos i).le) _) hv_nn hk1
        linarith
    · -- Nonempty cutVerts: extract validK from w0 ∈ cutVerts!
      have hvx_all := checkZipVerts_sound k hiU.max5 _ bs hzip
      obtain ⟨b0, hb0⟩ := hvx_all w0 (by rw [hcons]; simp)
      have ⟨hk1, hk16⟩ := validK_bounds (checkVertex_validK hb0)
      have ha_lo : ∀ i : Fin 5, (loA.get i.val : ℝ) / (SO9Cert.SC : ℝ) ≤ (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ)) := fun i => by
        have hnat := hlo_u i
        rw [powK_eq_pow, powK_eq_pow] at hnat
        have hr : w5 i * (loA.get i.val : ℝ) ^ k * (SO9Cert.UScale : ℝ) ≤ (loU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k := by
          have hc := (Nat.cast_le (α := ℝ)).mpr hnat
          simpa only [Nat.cast_mul, Nat.cast_pow, w5] using hc
        have hlo_i := (div_le_iff₀ hUS_pos).mp (hlo i)
        have hpow_le : ((loA.get i.val : ℝ) / (SO9Cert.SC : ℝ)) ^ k ≤ u i / w5 i := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hSC_pos k) (w5_pos i)]
          have h1' : (loU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ u i * (SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hlo_i (pow_nonneg hSC_pos.le k)
          have h2' : (loA.get i.val : ℝ) ^ k * w5 i * (SO9Cert.UScale : ℝ)
              ≤ u i * (SO9Cert.SC : ℝ) ^ k * (SO9Cert.UScale : ℝ) := by linarith
          exact le_of_mul_le_mul_right h2' hUS_pos
        have hrpow := Real.rpow_le_rpow (pow_nonneg (by positivity) k) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (loA.get i.val : ℝ) / (SO9Cert.SC : ℝ)),
          mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hrpow
      have ha_hi : ∀ i : Fin 5, (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ)) ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ) := fun i => by
        have hnat := hhi_u i
        rw [powK_eq_pow, powK_eq_pow] at hnat
        have hr : (hiU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ w5 i * (hiA.get i.val : ℝ) ^ k * (SO9Cert.UScale : ℝ) := by
          have hc := (Nat.cast_le (α := ℝ)).mpr hnat
          simpa only [Nat.cast_mul, Nat.cast_pow, w5] using hc
        have hhi_i := (le_div_iff₀ hUS_pos).mp (hhi i)
        have hpow_le : u i / w5 i ≤ ((hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ)) ^ k := by
          rw [div_pow, div_le_div_iff₀ (w5_pos i) (pow_pos hSC_pos k)]
          have h1' : u i * (SO9Cert.UScale : ℝ) * (SO9Cert.SC : ℝ) ^ k ≤ (hiU.get i.val : ℝ) * (SO9Cert.SC : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hhi_i (pow_nonneg hSC_pos.le k)
          have h2' : u i * (SO9Cert.SC : ℝ) ^ k * (SO9Cert.UScale : ℝ)
              ≤ (hiA.get i.val : ℝ) ^ k * w5 i * (SO9Cert.UScale : ℝ) := by linarith
          exact le_of_mul_le_mul_right h2' hUS_pos
        have hrpow := Real.rpow_le_rpow (div_nonneg (hu_nn i) (w5_pos i).le) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (hiA.get i.val : ℝ) / (SO9Cert.SC : ℝ)),
          mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hrpow
      have hsum_ak : ∑ i : Fin 5, (if b5Get act i = true then w5 i * ((u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) ^ k else 0)
          ≤ ((SO9Cert.UScale - frozenLo : ℕ) : ℝ) / (SO9Cert.UScale : ℝ) := by
        refine le_trans (le_of_eq ?_) hsum_act_u
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hact : b5Get act i = true
        · simp only [hact, ↓reduceIte]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hu_nn i) (w5_pos i).le),
            one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one, mul_div_cancel₀ _ (w5_pos i).ne']
        · simp [hact]
      have hcut := cutVerts_sound loA hiA cSmall act k (SO9Cert.UScale - frozenLo) hk1 hlo_le_hi
        (fun i => (u i / w5 i) ^ ((1 : ℝ) / (k : ℝ))) v
        ((SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ)) hv_nn ha_lo ha_hi hsum_ak
        (fun w hw => by
          obtain ⟨b, hb⟩ := hvx_all w hw
          exact checkVertex_sound w b k hiU.max5 hb v hv_nn hv_sum hv_cap)
      exact (ladder5_mono hu_nn hv_nn hk1 hk16).trans hcut

/-- **Soundness of `checkTree lo hi t`:**
If `checkTree lo hi t = true`, then for every `u, v ∈ Δ₅` with `u ∈ [lo / UScale, hi / UScale]`,
`u 1 ≤ u 4`, `u 2 ≤ u 4`, and `∀ j, ∃ i, v j ≤ u i`, we have
`ladder5 u v 16 ≤ TargetNum / TargetDen`. -/
private theorem so9_checkTree_sound (t : SO9Cert.SO9Tree) :
    ∀ (lo hi : SO9Cert.V5), SO9Cert.checkTree lo hi t = true →
      ∀ (u v : Fin 5 → ℝ), (∀ i, 0 ≤ u i) → (∑ i, u i = 1) →
        (∀ j, 0 ≤ v j) → (∑ j, v j = 1) →
        (u 1 ≤ u 4 ∧ u 2 ≤ u 4) →
        (∀ j : Fin 5, ∃ i : Fin 5, v j ≤ u i) →
        (∀ i : Fin 5, (lo.get i.val : ℝ) / (SO9Cert.UScale : ℝ) ≤ u i) →
        (∀ i : Fin 5, u i ≤ (hi.get i.val : ℝ) / (SO9Cert.UScale : ℝ)) →
        ladder5 u v 16 ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
  induction t with
  | empty =>
    intro lo hi hok u _ hu_nn hu_sum _ _ hz3 _ hlo hhi
    obtain ⟨lo', hi', hbox, _, _⟩ := tightenBox_sound lo hi u hu_nn hu_sum hz3 hlo hhi
    simp [SO9Cert.checkTree, hbox] at hok
  | leaf c =>
    intro lo hi hok u v hu_nn hu_sum hv_nn hv_sum hz3 hv_le_u hlo hhi
    have hUS_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
    obtain ⟨lo', hi', hbox, hlo', hhi'⟩ := tightenBox_sound lo hi u hu_nn hu_sum hz3 hlo hhi
    simp only [SO9Cert.checkTree, hbox] at hok
    have hv_cap : ∀ j : Fin 5, v j ≤ (hi'.max5 : ℝ) / (SO9Cert.UScale : ℝ) := fun j => by
      obtain ⟨i, hi_le⟩ := hv_le_u j
      have hmax : (hi'.get i.val : ℝ) ≤ (hi'.max5 : ℝ) := by exact_mod_cast v5_get_le_max5 hi' i
      exact hi_le.trans ((hhi' i).trans (div_le_div_of_nonneg_right hmax hUS_pos.le))
    exact checkLeaf_sound lo' hi' c hok u v hu_nn hu_sum hv_nn hv_sum hlo' hhi' hv_cap
  | split axis mid l r ihl ihr =>
    intro lo hi hok u v hu_nn hu_sum hv_nn hv_sum hz3 hv_le_u hlo hhi
    have hUS_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
    obtain ⟨lo', hi', hbox, hlo', hhi'⟩ := tightenBox_sound lo hi u hu_nn hu_sum hz3 hlo hhi
    rw [SO9Cert.checkTree] at hok
    simp only [hbox, Bool.and_eq_true] at hok
    let ax : Fin 5 := if h : axis < 5 then ⟨axis, h⟩ else 4
    have hget_ax : ∀ w : SO9Cert.V5, w.get axis = w.get ax.val := fun w => by
      by_cases h : axis < 5
      · simp [ax, h]
      · simp only [ax, h, ↓reduceDIte]
        match axis, h with
        | 0, h => omega
        | 1, h => omega
        | 2, h => omega
        | 3, h => omega
        | 4, h => omega
        | _ + 5, _ => rfl
    have hset_ax : ∀ (w : SO9Cert.V5) (val : ℕ), w.set axis val = w.set ax.val val := fun w val => by
      by_cases h : axis < 5
      · simp [ax, h]
      · simp only [ax, h, ↓reduceDIte]
        match axis, h with
        | 0, h => omega
        | 1, h => omega
        | 2, h => omega
        | 3, h => omega
        | 4, h => omega
        | _ + 5, _ => rfl
    rw [hset_ax, hget_ax, hset_ax, hget_ax] at hok
    rcases le_total (u ax) ((mid : ℝ) / (SO9Cert.UScale : ℝ)) with hle | hge
    · refine ihl lo' (hi'.set ax.val (SO9Cert.nmin (hi'.get ax.val) mid)) hok.1 u v
        hu_nn hu_sum hv_nn hv_sum hz3 hv_le_u hlo' fun i => ?_
      by_cases hia : i = ax
      · subst hia
        rw [v5_set_get_eq, nmin_eq_min, Nat.cast_min, le_div_iff₀ hUS_pos]
        exact le_min ((le_div_iff₀ hUS_pos).mp (hhi' ax)) ((le_div_iff₀ hUS_pos).mp hle)
      · rw [v5_set_get_ne hi' (Ne.symm hia)]
        exact hhi' i
    · refine ihr (lo'.set ax.val (SO9Cert.nmax (lo'.get ax.val) mid)) hi' hok.2 u v
        hu_nn hu_sum hv_nn hv_sum hz3 hv_le_u (fun i => ?_) hhi'
      by_cases hia : i = ax
      · subst hia
        rw [v5_set_get_eq, nmax_eq_max, Nat.cast_max, div_le_iff₀ hUS_pos]
        exact max_le ((div_le_iff₀ hUS_pos).mp (hlo' ax)) ((div_le_iff₀ hUS_pos).mp hge)
      · rw [v5_set_get_ne lo' (Ne.symm hia)]
        exact hlo' i

/-- **Global `V₅` Level-32 (`k = 16`) Certificate Bound for `SO(9)₂`:**
For all simplex vectors `u, v ∈ Δ₅`, `ladder5 u v 16 ≤ 24998 / 100000`. -/
theorem so9_2_ladder5_16_le (u v : Fin 5 → ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1) :
    ladder5 u v 16 ≤ 24998 / 100000 := by
  -- First prove assuming ∀ j, ∃ i, v j ≤ u i (using Z₃ rotation on {1, 2, 4})
  have hmain : ∀ u' v' : Fin 5 → ℝ,
      (∀ i, 0 ≤ u' i) → (∑ i, u' i = 1) →
      (∀ j, 0 ≤ v' j) → (∑ j, v' j = 1) →
      (∀ j : Fin 5, ∃ i : Fin 5, v' j ≤ u' i) →
      ladder5 u' v' 16 ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
    intro u' v' hu' hsu' hv' hsv' hdom
    have hUS_pos : (0 : ℝ) < (SO9Cert.UScale : ℝ) := by norm_num [SO9Cert.UScale]
    have hcanon : ∀ a b : Fin 5 → ℝ,
        (∀ i, 0 ≤ a i) → (∑ i, a i = 1) →
        (∀ j, 0 ≤ b j) → (∑ j, b j = 1) →
        (a 1 ≤ a 4 ∧ a 2 ≤ a 4) →
        (∀ j : Fin 5, ∃ i : Fin 5, b j ≤ a i) →
        ladder5 a b 16 ≤ (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) := by
      intro a b ha hsa hb hsb hz3 hdom'
      refine so9_checkTree_sound SO9Cert.fullTree ⟨0,0,0,0,0⟩ ⟨SO9Cert.UScale,SO9Cert.UScale,SO9Cert.UScale,SO9Cert.UScale,SO9Cert.UScale⟩
        SO9Cert.fullTree_ok a b ha hsa hb hsb hz3 hdom' (fun i => ?_) (fun i => ?_)
      · have h0 : (SO9Cert.V5.mk 0 0 0 0 0).get i.val = 0 := by fin_cases i <;> rfl
        rw [h0, Nat.cast_zero, zero_div]; exact ha i
      · have hU : (SO9Cert.V5.mk SO9Cert.UScale SO9Cert.UScale SO9Cert.UScale SO9Cert.UScale SO9Cert.UScale).get i.val
            = SO9Cert.UScale := by fin_cases i <;> rfl
        rw [hU, div_self hUS_pos.ne']
        have := Finset.single_le_sum (fun l _ => ha l) (Finset.mem_univ i)
        linarith
    -- Pick which of u' 1, u' 2, u' 4 is largest and apply 0, 1, or 2 Z₃ rotations
    -- Note: z3Perm 1 = 2, z3Perm 2 = 4, z3Perm 4 = 1.
    -- So (u' ∘ z3Perm) puts u' 1 at index 4; ((u' ∘ z3Perm) ∘ z3Perm) puts u' 2 at index 4.
    by_cases h14 : u' 1 ≤ u' 4
    · by_cases h24 : u' 2 ≤ u' 4
      · exact hcanon u' v' hu' hsu' hv' hsv' ⟨h14, h24⟩ hdom
      · -- u' 1 ≤ u' 4 < u' 2: u' 2 is max -> apply z3Perm twice!
        rw [← ladder5_z3 u' v' 16, ← ladder5_z3 (u' ∘ z3Perm) (v' ∘ z3Perm.symm) 16]
        refine hcanon ((u' ∘ z3Perm) ∘ z3Perm) ((v' ∘ z3Perm.symm) ∘ z3Perm.symm)
          (fun i => hu' _) ((Equiv.sum_comp z3Perm (u' ∘ z3Perm)).trans ((Equiv.sum_comp z3Perm u').trans hsu'))
          (fun j => hv' _) ((Equiv.sum_comp z3Perm.symm (v' ∘ z3Perm.symm)).trans ((Equiv.sum_comp z3Perm.symm v').trans hsv'))
          ?_ ?_
        · exact ⟨by change u' 4 ≤ u' 2; linarith, by change u' 1 ≤ u' 2; linarith⟩
        · intro j
          obtain ⟨i, hi⟩ := hdom (z3Perm.symm (z3Perm.symm j))
          exact ⟨z3Perm.symm (z3Perm.symm i), by simpa using hi⟩
    · by_cases h21 : u' 2 ≤ u' 1
      · -- u' 1 is max -> apply z3Perm once!
        rw [← ladder5_z3 u' v' 16]
        refine hcanon (u' ∘ z3Perm) (v' ∘ z3Perm.symm) (fun i => hu' _)
          ((Equiv.sum_comp z3Perm u').trans hsu') (fun j => hv' _)
          ((Equiv.sum_comp z3Perm.symm v').trans hsv') ?_ ?_
        · exact ⟨by change u' 2 ≤ u' 1; exact h21, by change u' 4 ≤ u' 1; linarith⟩
        · intro j; obtain ⟨i, hi⟩ := hdom (z3Perm.symm j); exact ⟨z3Perm.symm i, by simpa using hi⟩
      · -- u' 2 is max -> apply z3Perm twice!
        rw [← ladder5_z3 u' v' 16, ← ladder5_z3 (u' ∘ z3Perm) (v' ∘ z3Perm.symm) 16]
        refine hcanon ((u' ∘ z3Perm) ∘ z3Perm) ((v' ∘ z3Perm.symm) ∘ z3Perm.symm)
          (fun i => hu' _) ((Equiv.sum_comp z3Perm (u' ∘ z3Perm)).trans ((Equiv.sum_comp z3Perm u').trans hsu'))
          (fun j => hv' _) ((Equiv.sum_comp z3Perm.symm (v' ∘ z3Perm.symm)).trans ((Equiv.sum_comp z3Perm.symm v').trans hsv'))
          ?_ ?_
        · exact ⟨by change u' 4 ≤ u' 2; linarith, by change u' 1 ≤ u' 2; linarith⟩
        · intro j
          obtain ⟨i, hi⟩ := hdom (z3Perm.symm (z3Perm.symm j))
          exact ⟨z3Perm.symm (z3Perm.symm i), by simpa using hi⟩
  -- Fix target ratio
  have htarget : (SO9Cert.TargetNum : ℝ) / (SO9Cert.TargetDen : ℝ) = 24998 / 100000 := by
    norm_num [SO9Cert.TargetNum, SO9Cert.TargetDen]
  rw [← htarget]
  -- Compare max u vs max v using Finset.exists_max_image!
  obtain ⟨iu, _, hiu⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  obtain ⟨iv, _, hiv⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  rcases le_total (v iv) (u iu) with hle | hge
  · exact hmain u v hu_nn hu_sum hv_nn hv_sum (fun j => ⟨iu, (hiv j (Finset.mem_univ j)).trans hle⟩)
  · rw [ladder5_symm]
    exact hmain v u hv_nn hv_sum hu_nn hu_sum (fun i => ⟨iv, (hiu i (Finset.mem_univ i)).trans hge⟩)

end CertSoundness

/-! ### Section 3: Global `SO(9)₂` Price, Level-6 Failure, and Qubit-Catalysis Separation -/

section SO9GlobalPrice

/-- **Global Level-32 (`k = 16`) `SO(9)₂` `ladderVal` bound with explicit `{0..5}`-mass defect:**
`ladderVal so9_2_S p q 16 ≤ (24998 / 100000) * lp * lq + (1 - lp * lq) / 4`. -/
theorem so9_2_ladderVal_16_le (p q : Anamnesis.Dist (Fin 8)) :
    let lp : ℝ := 1 - (p.val 6 + p.val 7)
    let lq : ℝ := 1 - (q.val 6 + q.val 7)
    ladderVal so9_2_S p q 16 ≤ (24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4 :=
  so9_2_ladderVal_le_V5_V3 (k := 16) (by omega) so9_2_ladder5_16_le p q

/-- Global uniform bound `ladderVal so9_2_S p q 16 ≤ 1 / 4` over all `p, q : Anamnesis.Dist (Fin 8)`. -/
theorem so9_2_ladderVal_16_le_quarter (p q : Anamnesis.Dist (Fin 8)) :
    ladderVal so9_2_S p q 16 ≤ 1 / 4 := by
  have h := so9_2_ladderVal_16_le p q
  dsimp only [] at h
  have hlp : 0 ≤ 1 - (p.val 6 + p.val 7) := by
    have hs := p.sum_eq_one; simp only [Fin.sum_univ_eight] at hs
    linarith [p.nonneg 0, p.nonneg 1, p.nonneg 2, p.nonneg 3, p.nonneg 4, p.nonneg 5]
  have hlq : 0 ≤ 1 - (q.val 6 + q.val 7) := by
    have hs := q.sum_eq_one; simp only [Fin.sum_univ_eight] at hs
    linarith [q.nonneg 0, q.nonneg 1, q.nonneg 2, q.nonneg 3, q.nonneg 4, q.nonneg 5]
  nlinarith [mul_nonneg hlp hlq]

/-- `ladderConst so9_2_S 16 ≤ 1 / 4`. -/
theorem so9_2_ladderConst_16_le : ladderConst so9_2_S 16 ≤ 1 / 4 := by
  let u8 : Anamnesis.Dist (Fin 8) :=
    ⟨fun _ => (8 : ℝ)⁻¹, fun _ => by positivity, by simp⟩
  refine csSup_le ⟨_, ⟨(u8, u8), rfl⟩⟩ ?_
  rintro _ ⟨⟨p, q⟩, rfl⟩
  exact so9_2_ladderVal_16_le_quarter p q

/-- **Exact global unassisted mixed-state price of `SO(9)₂`:**
`unassistedPrice so9_2_S so9_2_isUnitary = 2 * Real.log 2`. -/
theorem so9_2_unassistedPrice_eq :
    unassistedPrice so9_2_S so9_2_isUnitary = 2 * Real.log 2 := by
  apply le_antisymm
  · rw [← so9_2_spinorState_noRefBudget]
    exact unassistedPrice_le_noRefBudget so9_2_S so9_2_isUnitary so9_2_spinorState
  · have h2log2 : 2 * Real.log 2 = -Real.log (1 / 4 : ℝ) := by
      rw [one_div, Real.log_inv, neg_neg, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hc_pos := ladderConst_pos so9_2_S so9_2_isUnitary 16 (by omega)
    have hL16 : 2 * Real.log 2 ≤ ladderLevel so9_2_S 16 := by
      rw [h2log2, ladderLevel]
      exact neg_le_neg (Real.log_le_log hc_pos so9_2_ladderConst_16_le)
    exact hL16.trans (ladderLevel_le_unassistedPrice so9_2_S so9_2_isUnitary 16 (by omega))

/-- **Level-6 (`k = 3`) is strictly loose against the true unassisted price of `SO(9)₂`:**
`ladderLevel so9_2_S 3 < unassistedPrice so9_2_S so9_2_isUnitary`. -/
theorem so9_2_level6_lt_unassistedPrice :
    ladderLevel so9_2_S 3 < unassistedPrice so9_2_S so9_2_isUnitary := by
  rw [so9_2_unassistedPrice_eq]
  exact so9_2_ladderLevel_3_lt

/-- **Qubit-assisted price strictly beats the global unassisted price of `SO(9)₂`:**
`assistedPrice so9_2_S (Fin 2) ≤ refBudget so9_2_S so9_2_qubitWitness < unassistedPrice so9_2_S`. -/
theorem so9_2_assistedPrice_lt_unassistedPrice :
    assistedPrice so9_2_S so9_2_isUnitary (Fin 2)
      ≤ refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness ∧
    refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness
      < unassistedPrice so9_2_S so9_2_isUnitary := by
  refine ⟨assistedPrice_le_refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness, ?_⟩
  rw [so9_2_unassistedPrice_eq, ← so9_2_spinorState_noRefBudget]
  exact so9_2_qubitWitness_beats_spinor

end SO9GlobalPrice

/-! ### Section 4: Global Minimizer Classification (`∀ ρ, noRefBudget = P → IsKDIndependent ρ`) -/

section SO9MinimizerClassification

/-- **Per-state `SO(9)₂` mass-defect entropy lower bound:**
for every density matrix `ρ : Density (Fin 8)`,
`-Real.log ((24998/100000) * lp * lq + (1 - lp * lq) / 4) ≤ noRefBudget so9_2_S ρ`,
where `lp = 1 - (p₆ + p₇)` and `lq = 1 - (q₆ + q₇)`. -/
theorem so9_2_noRefBudget_ge_with_mass (ρ : Density (Fin 8)) :
    let lp : ℝ := 1 - ((ρ.val 6 6).re + (ρ.val 7 7).re)
    let lq : ℝ := 1 - (((conjDensity so9_2_S so9_2_isUnitary ρ).val 6 6).re
      + ((conjDensity so9_2_S so9_2_isUnitary ρ).val 7 7).re)
    (-Real.log ((24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4))
      ≤ noRefBudget so9_2_S so9_2_isUnitary ρ := by
  -- First prove for every PosDef σ : Density (Fin 8)
  have hpos_bound : ∀ σ : Density (Fin 8), σ.val.PosDef →
      let lp : ℝ := 1 - ((σ.val 6 6).re + (σ.val 7 7).re)
      let lq : ℝ := 1 - (((conjDensity so9_2_S so9_2_isUnitary σ).val 6 6).re
        + ((conjDensity so9_2_S so9_2_isUnitary σ).val 7 7).re)
      (-Real.log ((24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4))
        ≤ noRefBudget so9_2_S so9_2_isUnitary σ := by
    intro σ hσ lp lq
    let p : Anamnesis.Dist (Fin 8) :=
      ⟨fun x => (σ.val x x).re, fun x => diag_re_nonneg σ x, by
        have h := congrArg Complex.re σ.trace_eq_one
        simpa [Matrix.trace, Complex.re_sum] using h⟩
    let q : Anamnesis.Dist (Fin 8) :=
      ⟨fun y => ((conjDensity so9_2_S so9_2_isUnitary σ).val y y).re,
       fun y => diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary σ) y, by
        have h := congrArg Complex.re (conjDensity so9_2_S so9_2_isUnitary σ).trace_eq_one
        simpa [Matrix.trace, Complex.re_sum] using h⟩
    have hp : ∀ x, 0 < p.val x := fun x => by
      have h : 0 < σ.val x x := hσ.diag_pos
      have hre : (((σ.val x x).re : ℝ) : ℂ) = σ.val x x := σ.isHermitian.coe_re_apply_self x
      exact Complex.zero_lt_real.mp (hre.symm ▸ h)
    have hq : ∀ y, 0 < q.val y := fun y => by
      have hconj_pd : (conjDensity so9_2_S so9_2_isUnitary σ).val.PosDef :=
        posDef_conj_unitary so9_2_isUnitary hσ
      have h : 0 < (conjDensity so9_2_S so9_2_isUnitary σ).val y y := hconj_pd.diag_pos
      have hre : ((((conjDensity so9_2_S so9_2_isUnitary σ).val y y).re : ℝ) : ℂ)
          = (conjDensity so9_2_S so9_2_isUnitary σ).val y y :=
        (conjDensity so9_2_S so9_2_isUnitary σ).isHermitian.coe_re_apply_self y
      exact Complex.zero_lt_real.mp (hre.symm ▸ h)
    let Dp : Matrix (Fin 8) (Fin 8) ℂ := (dephased σ).val
    let Dq : Matrix (Fin 8) (Fin 8) ℂ := (dephased (conjDensity so9_2_S so9_2_isUnitary σ)).val
    have hDp_eq : Dp = Matrix.diagonal fun x => ((p.val x : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Dp, dephased, dephase_apply, Matrix.diagonal_apply_eq, p]
        exact (σ.isHermitian.coe_re_apply_self i).symm
      · simp [Dp, dephased, dephase_apply, hij]
    have hDq_eq : Dq = Matrix.diagonal fun y => ((q.val y : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Dq, dephased, dephase_apply, Matrix.diagonal_apply_eq, q]
        exact ((conjDensity so9_2_S so9_2_isUnitary σ).isHermitian.coe_re_apply_self i).symm
      · simp [Dq, dephased, dephase_apply, hij]
    have hDp_pd : Dp.PosDef := by rw [hDp_eq]; exact Matrix.PosDef.diagonal fun x => Complex.zero_lt_real.mpr (hp x)
    have hDq_pd : Dq.PosDef := by rw [hDq_eq]; exact Matrix.PosDef.diagonal fun y => Complex.zero_lt_real.mpr (hq y)
    have hC_pd : (so9_2_Sᴴ * Dq * so9_2_S).PosDef := posDef_conj_unitary' so9_2_isUnitary hDq_pd
    have htrot := tendsto_trace_symm_trotter_three hDp_pd Matrix.PosDef.one hC_pd
    have hlog_eq : matLog Dp + matLog (1 : Matrix (Fin 8) (Fin 8) ℂ) + matLog (so9_2_Sᴴ * Dq * so9_2_S)
        = matLog Dp + so9_2_Sᴴ * matLog Dq * so9_2_S := by
      rw [matLog_one, add_zero]
      have hC_conj : so9_2_Sᴴ * Dq * so9_2_S = so9_2_Sᴴ * Dq * (so9_2_Sᴴ)ᴴ := by simp
      rw [hC_conj, matLog_conj_unitary so9_2_isUnitary.conjTranspose hDq_pd.1, Matrix.conjTranspose_conjTranspose]
    rw [hlog_eq] at htrot
    have hle_val : (matExp (matLog Dp + so9_2_Sᴴ * matLog Dq * so9_2_S)).trace.re
        ≤ ladderVal so9_2_S p q 16 := by
      refine le_of_tendsto htrot ?_
      rw [eventually_atTop]
      refine ⟨16, fun m hm => ?_⟩
      set n : ℕ := m + 1
      have hkn : 16 ≤ n := by omega
      have htrot_eq :
          (let r : ℝ := 1 / (2 * (n : ℝ))
           let S : Matrix (Fin 8) (Fin 8) ℂ :=
             matPow Dp r * matPow (1 : Matrix (Fin 8) (Fin 8) ℂ) r * matPow (so9_2_Sᴴ * Dq * so9_2_S) (2 * r)
               * matPow (1 : Matrix (Fin 8) (Fin 8) ℂ) r * matPow Dp r
           (S ^ n).trace.re) = ladderVal so9_2_S p q n := by
        set r : ℝ := 1 / (2 * (n : ℝ))
        have h1pow : matPow (1 : Matrix (Fin 8) (Fin 8) ℂ) r = 1 := by
          have hdiag : (1 : Matrix (Fin 8) (Fin 8) ℂ) = Matrix.diagonal (fun _ : Fin 8 => ((1 : ℝ) : ℂ)) := by
            simp [Matrix.diagonal_one]
          rw [hdiag, matPow_diagonal_ofReal]; ext i j; by_cases hij : i = j <;> simp [hij]
        simp only [h1pow, Matrix.mul_one]
        set a := matPow Dp r
        set c := matPow (so9_2_Sᴴ * Dq * so9_2_S) (2 * r)
        have hcyc : ((a * c * a) ^ n).trace = (((a * a) * c) ^ n).trace := by
          have hsh : ∀ l : ℕ, (c * a) * (a * c * a) ^ l = (c * (a * a)) ^ l * (c * a) := fun l => by
            induction l with
            | zero => simp
            | succ l ih =>
              rw [pow_succ', pow_succ']
              calc c * a * (a * c * a * (a * c * a) ^ l)
                  = (c * (a * a)) * (c * a * (a * c * a) ^ l) := by simp only [Matrix.mul_assoc]
                _ = (c * (a * a)) * ((c * (a * a)) ^ l * (c * a)) := by rw [ih]
                _ = _ := by simp only [Matrix.mul_assoc]
          have hsh2 : ∀ l : ℕ, ((a * a) * c) ^ (l + 1) = (a * a) * (c * (a * a)) ^ l * c := fun l => by
            induction l with
            | zero => simp
            | succ l ih =>
              calc ((a * a) * c) ^ (l + 1 + 1)
                  = ((a * a) * c) * ((a * a) * c) ^ (l + 1) := pow_succ' _ _
                _ = ((a * a) * c) * ((a * a) * (c * (a * a)) ^ l * c) := by rw [ih]
                _ = (a * a) * ((c * (a * a)) * (c * (a * a)) ^ l) * c := by simp only [Matrix.mul_assoc]
                _ = (a * a) * (c * (a * a)) ^ (l + 1) * c := by rw [← pow_succ']
          calc ((a * c * a) ^ (m + 1)).trace
              = (a * ((c * a) * (a * c * a) ^ m)).trace := by
                rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
            _ = ((c * a) * (a * c * a) ^ m * a).trace := Matrix.trace_mul_comm a _
            _ = ((c * (a * a)) ^ m * (c * (a * a))).trace := by rw [hsh m]; simp only [Matrix.mul_assoc]
            _ = (c * ((a * a) * (c * (a * a)) ^ m)).trace := by
                rw [← pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
            _ = (((a * a) * (c * (a * a)) ^ m) * c).trace := Matrix.trace_mul_comm c _
            _ = (((a * a) * c) ^ (m + 1)).trace := by rw [hsh2 m]
        have haa : a * a = Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
          change matPow Dp r * matPow Dp r = _
          rw [← matPow_add hDp_pd.posSemidef, show r + r = 1 / (n : ℝ) by simp only [r]; ring,
            hDp_eq, matPow_diagonal_ofReal]
          congr 1; funext x; simp [hp x]
        have hc : c = so9_2_Sᴴ * Matrix.diagonal (fun y => (((q.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)) * so9_2_S := by
          have h2r' : 2 * r = (1 : ℝ) / (n : ℝ) := by simp only [r]; ring
          change matPow (so9_2_Sᴴ * Dq * so9_2_S) (2 * r) = _
          rw [h2r']
          have hC_conj : so9_2_Sᴴ * Dq * so9_2_S = so9_2_Sᴴ * Dq * (so9_2_Sᴴ)ᴴ := by simp
          rw [hC_conj, matPow_conj_unitary so9_2_isUnitary.conjTranspose hDq_pd.1, Matrix.conjTranspose_conjTranspose,
            hDq_eq, matPow_diagonal_ofReal]
          congr 2; ext y₁ y₂; by_cases hy : y₁ = y₂ <;> simp [hy, hq]
        rw [hcyc, haa, hc]; rfl
      rw [htrot_eq]
      exact ladderVal_mono so9_2_S so9_2_isUnitary p q (by omega) hkn
    have hle_poly : (matExp (matLog Dp + so9_2_Sᴴ * matLog Dq * so9_2_S)).trace.re
        ≤ (24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4 :=
      hle_val.trans (so9_2_ladderVal_16_le p q)
    have hH_herm : (matLog Dp + so9_2_Sᴴ * matLog Dq * so9_2_S).IsHermitian := by
      have h1 := matLog_isHermitian hDp_pd.1
      have h2 : (so9_2_Sᴴ * matLog Dq * so9_2_S).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (matLog_isHermitian hDq_pd.1).eq, Matrix.mul_assoc]
      exact h1.add h2
    have hZ_pos : 0 < (matExp (matLog Dp + so9_2_Sᴴ * matLog Dq * so9_2_S)).trace.re :=
      trace_matExp_pos hH_herm
    have hlog_ge : -Real.log ((24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4)
        ≤ -Real.log ((matExp (matLog Dp + so9_2_Sᴴ * matLog Dq * so9_2_S)).trace.re) :=
      neg_le_neg (Real.log_le_log hZ_pos hle_poly)
    exact hlog_ge.trans (noRefBudget_ge_gibbs_of_posDef so9_2_S so9_2_isUnitary σ hσ)
  -- Pass from PosDef σ_ε = (1 - ε) ρ + ε · uniform to arbitrary ρ as ε → 0
  intro lp lq
  let u : Density (Fin 8) := Density.uniform (Fin 8)
  have hu_pd : u.val.PosDef := by
    have hdiag : u.val = Matrix.diagonal (fun _ : Fin 8 => (((Fintype.card (Fin 8) : ℝ)⁻¹ : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [u, Density.uniform, hij]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.mpr (by positivity)
  have hconj_u : conjDensity so9_2_S so9_2_isUnitary u = u := by
    apply Density.ext
    change so9_2_S * (((Fintype.card (Fin 8) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ)) * so9_2_Sᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, so9_2_isUnitary.1]; rfl
  let lpFn : ℝ → ℝ := fun ε => (1 - ε) * lp + ε * (3 / 4)
  let lqFn : ℝ → ℝ := fun ε => (1 - ε) * lq + ε * (3 / 4)
  let lhsFn : ℝ → ℝ := fun ε => -Real.log ((24998 / 100000 : ℝ) * lpFn ε * lqFn ε + (1 - lpFn ε * lqFn ε) / 4)
  let rhsFn : ℝ → ℝ := fun ε =>
    (1 - ε) * noRefBudget so9_2_S so9_2_isUnitary ρ + ε * (2 * vonNeumannEntropy u)
      + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε)
  have hlim : ∀ n : ℕ, lhsFn (((n + 2 : ℕ) : ℝ)⁻¹) ≤ rhsFn (((n + 2 : ℕ) : ℝ)⁻¹) := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < n + 2)
    let ρε : Density (Fin 8) :=
      { val := ((1 - ε : ℝ) : ℂ) • ρ.val + ((ε : ℝ) : ℂ) • u.val
        posSemidef := by
          have h1 : (((1 - ε : ℝ) : ℂ) • ρ.val) = (1 - ε) • ρ.val := by ext i j; simp [Complex.real_smul]
          have h2 : (((ε : ℝ) : ℂ) • u.val) = ε • u.val := by ext i j; simp [Complex.real_smul]
          rw [h1, h2]; exact (ρ.posSemidef.smul (by linarith)).add (u.posSemidef.smul hε0.le)
        trace_eq_one := by
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one, u.trace_eq_one]
          simp }
    have hρε_pd : ρε.val.PosDef := by
      have h1 : (((1 - ε : ℝ) : ℂ) • ρ.val) = (1 - ε) • ρ.val := by ext i j; simp [Complex.real_smul]
      have h2 : (((ε : ℝ) : ℂ) • u.val) = ε • u.val := by ext i j; simp [Complex.real_smul]
      change (((1 - ε : ℝ) : ℂ) • ρ.val + ((ε : ℝ) : ℂ) • u.val).PosDef
      rw [h1, h2]
      exact posSemidef_add_posDef (ρ.posSemidef.smul (by linarith)) (hu_pd.smul hε0)
    have hconj_ρε : (conjDensity so9_2_S so9_2_isUnitary ρε).val
        = ((1 - ε : ℝ) : ℂ) • (conjDensity so9_2_S so9_2_isUnitary ρ).val + ((ε : ℝ) : ℂ) • u.val := by
      simp only [conjDensity, ρε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2; exact congrArg Density.val hconj_u
    have hlp_eq : 1 - ((ρε.val 6 6).re + (ρε.val 7 7).re) = lpFn ε := by
      simp only [ρε, u, Density.uniform, lpFn, lp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, Fintype.card_fin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      norm_num; ring
    have hlq_eq : 1 - (((conjDensity so9_2_S so9_2_isUnitary ρε).val 6 6).re
        + ((conjDensity so9_2_S so9_2_isUnitary ρε).val 7 7).re) = lqFn ε := by
      rw [hconj_ρε]
      simp only [u, Density.uniform, lqFn, lq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, Fintype.card_fin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      norm_num; ring
    have hX_le := vonNeumannEntropy_convex_comb_le (dephased ρ) u (dephased ρε) hε0 hε1 (by
      ext i j; by_cases hij : i = j <;> simp [dephased, dephase_apply, ρε, u, Density.uniform, hij])
    have hY_le := vonNeumannEntropy_convex_comb_le (dephased (conjDensity so9_2_S so9_2_isUnitary ρ)) u
      (dephased (conjDensity so9_2_S so9_2_isUnitary ρε)) hε0 hε1 (by
      ext i j; by_cases hij : i = j
      · subst hij; simp [dephased, dephase_apply, hconj_ρε, u, Density.uniform]
      · simp [dephased, dephase_apply, u, Density.uniform, hij])
    have hS_ge := vonNeumannEntropy_convex_comb_ge ρ u ρε hε0 hε1 rfl
    have hlb := hpos_bound ρε hρε_pd
    dsimp only [] at hlb
    rw [hlp_eq, hlq_eq] at hlb
    have hSu_nn := vonNeumannEntropy_nonneg u
    simp only [lhsFn, rhsFn, noRefBudget] at hlb ⊢
    nlinarith
  have htend_ε : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hpoly0_pos : 0 < (24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4 := by
    have hlp0 : 0 ≤ lp := by
      have htr := congrArg Complex.re ρ.trace_eq_one
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight, Complex.add_re, Complex.one_re] at htr
      have hnn := fun i => diag_re_nonneg ρ i
      dsimp only [lp]; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    have hlp1 : lp ≤ 1 := by dsimp only [lp]; linarith [diag_re_nonneg ρ 6, diag_re_nonneg ρ 7]
    have hlq0 : 0 ≤ lq := by
      have htr := congrArg Complex.re (conjDensity so9_2_S so9_2_isUnitary ρ).trace_eq_one
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight, Complex.add_re, Complex.one_re] at htr
      have hnn := fun i => diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary ρ) i
      dsimp only [lq]; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    have hlq1 : lq ≤ 1 := by
      dsimp only [lq]
      linarith [diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary ρ) 6,
        diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary ρ) 7]
    have hprod_le1 : lp * lq ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hlp0 hlq0]
  have htend_lhs : Tendsto (fun n : ℕ => lhsFn (((n + 2 : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (-Real.log ((24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4))) := by
    have hcont_poly : Continuous (fun ε : ℝ => (24998 / 100000 : ℝ) * lpFn ε * lqFn ε + (1 - lpFn ε * lqFn ε) / 4) := by
      dsimp only [lpFn, lqFn]; fun_prop
    have hval0 : (24998 / 100000 : ℝ) * lpFn 0 * lqFn 0 + (1 - lpFn 0 * lqFn 0) / 4
        = (24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4 := by simp [lpFn, lqFn]
    have hca : ContinuousAt lhsFn 0 := by
      dsimp only [lhsFn]
      refine ContinuousAt.neg (Real.continuousAt_log (by rw [hval0]; exact hpoly0_pos.ne') |>.comp hcont_poly.continuousAt)
    have h0 := hca.tendsto.comp htend_ε
    rwa [show lhsFn 0 = -Real.log ((24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4) by simp [lhsFn, lpFn, lqFn]] at h0
  have htend_rhs : Tendsto (fun n : ℕ => rhsFn (((n + 2 : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (noRefBudget so9_2_S so9_2_isUnitary ρ)) := by
    have hcont : Continuous rhsFn := by
      dsimp only [rhsFn]
      have h1 : Continuous fun ε : ℝ => Real.negMulLog (1 - ε) :=
        Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).add
        (continuous_const.mul (h1.add Real.continuous_negMulLog))
    have h0 := (hcont.tendsto 0).comp htend_ε
    rwa [show rhsFn 0 = noRefBudget so9_2_S so9_2_isUnitary ρ by
      simp [rhsFn, Real.negMulLog_one, Real.negMulLog_zero]] at h0
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hlim)

/-- Strict monotonicity of `r ↦ log((1+r)/(1-r)) / r` on `(0, 1)`. -/
private lemma log_ratio_div_strictMono :
    StrictMonoOn (fun r => Real.log ((1 + r) / (1 - r)) / r) (Set.Ioo 0 1) := by
  have hhasDeriv_lr : ∀ r : ℝ, -1 < r → r < 1 →
      HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - r ^ 2)) r := fun r hr1 hr2 => by
    have h1 : 0 < 1 + r := by linarith
    have h2 : 0 < 1 - r := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by simpa using (hasDerivAt_id r).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    have hq := hd1.div hd2 h2.ne'
    have hlog := hq.log (div_pos h1 h2).ne'
    convert hlog using 1
    dsimp only [Pi.div_apply]
    field_simp [h1.ne', h2.ne', (show 1 - r ^ 2 ≠ 0 by nlinarith)]; ring
  have hnum_pos : ∀ r : ℝ, 0 < r → r < 1 →
      0 < 2 * r / (1 - r ^ 2) - Real.log ((1 + r) / (1 - r)) := by
    intro r hr0 hr1
    let h : ℝ → ℝ := fun s => 2 * s / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s))
    have hd : ∀ s, 0 ≤ s → s < 1 → HasDerivAt h (4 * s ^ 2 / (1 - s ^ 2) ^ 2) s := fun s hs0 hs1 => by
      have hden : 0 < 1 - s ^ 2 := by nlinarith
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * s) s := by
        convert (hasDerivAt_pow 2 s).const_sub (1 : ℝ) using 1; norm_num
      have hq := h1.div h2 hden.ne'
      convert hq.sub (hhasDeriv_lr s (by linarith) hs1) using 1
      field_simp [hden.ne']; ring
    have hsmono : StrictMonoOn h (Set.Icc 0 r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      · intro s hs; exact (hd s hs.1 (by linarith [hs.2])).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hd s hs.1.le (by linarith [hs.2])).deriv]
        have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have hs0' : 0 < s := hs.1
        positivity
    have h0 := hsmono ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
    simp only [h] at h0
    norm_num at h0
    linarith
  have hd_div : ∀ r : ℝ, 0 < r → r < 1 →
      HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)) / x)
        ((2 * r / (1 - r ^ 2) - Real.log ((1 + r) / (1 - r))) / r ^ 2) r := fun r hr0 hr1 => by
    have hq := (hhasDeriv_lr r (by linarith) hr1).div (hasDerivAt_id' r) hr0.ne'
    convert hq using 1
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro r hr; exact (hd_div r hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr; rw [interior_Ioo] at hr
    rw [(hd_div r hr.1 hr.2).deriv]
    exact div_pos (hnum_pos r hr.1 hr.2) (sq_pos_of_pos hr.1)

/-- Strict antitonicity of `gEnt` on `[0, 1]`. -/
private lemma gEnt_strictAnti {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    gEnt v < gEnt u := by
  have hphi_santi : StrictAntiOn phi (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact continuousOn_phi.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    · intro x hx; rw [interior_Icc] at hx
      rw [(hasDerivAt_phi (by linarith [hx.1]) hx.2).deriv]
      have hgt1 : 1 < (1 + x) / (1 - x) := by
        rw [one_lt_div (by linarith [hx.2])]; linarith [hx.1]
      have hlog : 0 < Real.log ((1 + x) / (1 - x)) := Real.log_pos hgt1
      linarith
  exact hphi_santi ⟨Real.sqrt_nonneg u, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)⟩
    ⟨Real.sqrt_nonneg v, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv⟩
    (Real.sqrt_lt_sqrt hu huv)

/-- Strict superadditivity of `gEnt`: for `u > 0`, `v > 0`, `u + v ≤ 1`,
`Real.log 2 < gEnt u + gEnt v - gEnt (u + v)`. -/
private lemma gEnt_strict_superadd {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v ≤ 1) :
    Real.log 2 < gEnt u + gEnt v - gEnt (u + v) := by
  have hdg : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt gEnt (-(Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) / (4 * Real.sqrt t))) t := by
    intro t ht0 ht1
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq_lt1 : Real.sqrt t < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
    have h1 := hasDerivAt_phi (t := Real.sqrt t) (by linarith) hsq_lt1
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      have hrp := Real.hasDerivAt_rpow_const (x := t) (p := (1 : ℝ) / 2) (Or.inl ht0.ne')
      have hfn : (fun x : ℝ => x ^ ((1 : ℝ) / 2)) = Real.sqrt := by
        funext x; exact (Real.sqrt_eq_rpow x).symm
      rw [hfn] at hrp
      convert hrp using 1
      have hexp : t ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt t)⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      rw [hexp]; ring
    have hcomp : HasDerivAt gEnt ((-(1 / 2) * Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t))) * (1 / (2 * Real.sqrt t))) t :=
      HasDerivAt.comp t h1 h2
    exact hcomp.congr_deriv (by ring)
  let f : ℝ → ℝ := fun t => gEnt t + gEnt v - gEnt (t + v)
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 - v)) := by
    have hcg : ContinuousOn gEnt (Set.Icc 0 1) := by
      intro x hx
      refine (continuousOn_phi (Real.sqrt x) ⟨by linarith [Real.sqrt_nonneg x],
        by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx.2⟩).comp Real.continuous_sqrt.continuousWithinAt ?_
      intro y hy; exact ⟨by linarith [Real.sqrt_nonneg y], by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2⟩
    refine ((hcg.mono (Set.Icc_subset_Icc_right (by linarith))).add continuousOn_const).sub ?_
    exact hcg.comp (continuous_id.add continuous_const).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hf_smono : StrictMonoOn f (Set.Icc 0 (1 - v)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 - v)) hf_cont
    intro t ht; rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have htv0 : 0 < t + v := by linarith
    have htv1 : t + v < 1 := by linarith [ht.2]
    have hd1 := hdg t ht0 ht1
    have hd2 : HasDerivAt (fun x => gEnt (x + v))
        (-(Real.log ((1 + Real.sqrt (t + v)) / (1 - Real.sqrt (t + v))) / (4 * Real.sqrt (t + v)))) t := by
      have hc := HasDerivAt.comp t (hdg (t + v) htv0 htv1) ((hasDerivAt_id t).add_const v)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    have hdf : HasDerivAt f
        ((Real.log ((1 + Real.sqrt (t + v)) / (1 - Real.sqrt (t + v))) / Real.sqrt (t + v)
          - Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) / Real.sqrt t) / 4) t := by
      convert (hd1.add_const (gEnt v)).sub hd2 using 1
      ring
    rw [hdf.deriv]
    have hr1_0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hr1_1 : Real.sqrt t < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
    have hr2_0 : 0 < Real.sqrt (t + v) := Real.sqrt_pos.mpr htv0
    have hr2_1 : Real.sqrt (t + v) < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt htv0.le htv1
    have hlt := log_ratio_div_strictMono ⟨hr1_0, hr1_1⟩ ⟨hr2_0, hr2_1⟩ (Real.sqrt_lt_sqrt ht0.le (by linarith))
    linarith
  have h0 := hf_smono ⟨le_rfl, by linarith⟩ ⟨hu.le, by linarith⟩ hu
  have hf0 : f 0 = Real.log 2 := by
    have hf0' : f 0 = gEnt 0 := by simp [f]
    rw [hf0', gEnt, Real.sqrt_zero, phi]
    simp only [add_zero, sub_zero, Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hf0] at h0
  exact h0

/-- For any PSD matrix `M`, `M i i = 0 → M i j = 0 ∧ M j i = 0`. -/
private lemma posSemidef_zero_row_col {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {i : ι} (hii : (M i i).re = 0) (j : ι) :
    M i j = 0 ∧ M j i = 0 := by
  have hii_eq : M i i = 0 := by
    have hre : (((M i i).re : ℝ) : ℂ) = M i i := by
      simpa [RCLike.re_to_complex] using hM.1.coe_re_apply_self i
    rw [← hre, hii, Complex.ofReal_zero]
  have hji : M j i = star (M i j) := by
    have := congrFun (congrFun hM.1.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hij0 : M i j = 0 := by
    by_contra hne
    let a : ℂ := M i j
    have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t : ℝ := ((M j j).re + 1) / (2 * ‖a‖ ^ 2)
    let v : ι → ℂ := fun k => if k = i then -(t : ℂ) * a else if k = j then 1 else 0
    have hnn := hM.dotProduct_mulVec_nonneg v
    have hne_ij : i ≠ j := fun h => hne (h ▸ hii_eq)
    have hquad : star v ⬝ᵥ M.mulVec v = -((2 * t * ‖a‖ ^ 2 : ℝ) : ℂ) + M j j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
      have hsum_row : ∀ k : ι, ∑ l : ι, M k l * (if l = i then -(t : ℂ) * a else if l = j then 1 else 0)
          = M k i * (-(t : ℂ) * a) + M k j := fun k => by
        rw [Finset.sum_eq_add i j hne_ij]
        · simp [Ne.symm hne_ij]
        · intro l _ ⟨hli, hlj⟩; simp [hli, hlj]
        · intro h; exact False.elim (h (Finset.mem_univ i))
        · intro h; exact False.elim (h (Finset.mem_univ j))
      simp_rw [hsum_row]
      rw [Finset.sum_eq_add i j hne_ij]
      · simp only [↓reduceIte, Ne.symm hne_ij, star_one, one_mul, hii_eq, zero_mul, zero_add]
        simp only [hji, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
        have haa : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hMij : M i j = a := rfl
        rw [hMij]
        calc -(t : ℂ) * (starRingEnd ℂ) a * a + ((starRingEnd ℂ) a * (-(t : ℂ) * a) + M j j)
            = -(2 : ℂ) * (t : ℂ) * ((starRingEnd ℂ) a * a) + M j j := by ring
          _ = -(2 : ℂ) * (t : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) + M j j := by rw [haa]
          _ = -((2 * t * ‖a‖ ^ 2 : ℝ) : ℂ) + M j j := by push_cast; ring
      · intro k _ ⟨hki, hkj⟩; simp [hki, hkj]
      · intro h; exact False.elim (h (Finset.mem_univ i))
      · intro h; exact False.elim (h (Finset.mem_univ j))
    have hre : 0 ≤ (star v ⬝ᵥ M.mulVec v).re := (Complex.nonneg_iff.mp hnn).1
    rw [hquad, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    have ht_mul : 2 * t * ‖a‖ ^ 2 = (M j j).re + 1 := by
      dsimp only [t]
      calc 2 * (((M j j).re + 1) / (2 * ‖a‖ ^ 2)) * ‖a‖ ^ 2
          = (((M j j).re + 1) / (2 * ‖a‖ ^ 2)) * (2 * ‖a‖ ^ 2) := by ring
        _ = (M j j).re + 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  exact ⟨hij0, by rw [hji, hij0, star_zero]⟩

/-- **Von Neumann entropy of a `{6, 7}`-supported density matrix `ρ : Density (Fin 8)`:**
equals `gEnt ((a - d)^2 + 4 * ‖c‖^2)` where `a = (ρ 6 6).re`, `d = (ρ 7 7).re`, `c = ρ 6 7`. -/
private lemma vonNeumannEntropy_supported67 (ρ : Density (Fin 8))
    (hsupp : ∀ i j : Fin 8, (i ≠ 6 ∧ i ≠ 7) ∨ (j ≠ 6 ∧ j ≠ 7) → ρ.val i j = 0) :
    let a : ℝ := (ρ.val 6 6).re
    let d : ℝ := (ρ.val 7 7).re
    let c : ℂ := ρ.val 6 7
    vonNeumannEntropy ρ = gEnt ((a - d) ^ 2 + 4 * ‖c‖ ^ 2) := by
  intro a d c
  -- Embed the 2×2 Hermitian block M = [[a, c], [star c, d]] into Fin 8 and use its 2 eigenvalues (1 ± r)/2!
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), c; star c, (d : ℂ)]
  have ha_eq : ρ.val 6 6 = (a : ℂ) := (ρ.isHermitian.coe_re_apply_self 6).symm
  have hd_eq : ρ.val 7 7 = (d : ℂ) := (ρ.isHermitian.coe_re_apply_self 7).symm
  have hc_sym : ρ.val 7 6 = star c := by
    have := congrFun (congrFun ρ.isHermitian.eq 7) 6
    simpa [Matrix.conjTranspose_apply, c] using this.symm
  have had : a + d = 1 := by
    have htr := congrArg Complex.re ρ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight, Complex.add_re, Complex.one_re] at htr
    have h0 : ρ.val 0 0 = 0 := hsupp 0 0 (Or.inl ⟨by decide, by decide⟩)
    have h1 : ρ.val 1 1 = 0 := hsupp 1 1 (Or.inl ⟨by decide, by decide⟩)
    have h2 : ρ.val 2 2 = 0 := hsupp 2 2 (Or.inl ⟨by decide, by decide⟩)
    have h3 : ρ.val 3 3 = 0 := hsupp 3 3 (Or.inl ⟨by decide, by decide⟩)
    have h4 : ρ.val 4 4 = 0 := hsupp 4 4 (Or.inl ⟨by decide, by decide⟩)
    have h5 : ρ.val 5 5 = 0 := hsupp 5 5 (Or.inl ⟨by decide, by decide⟩)
    simp only [h0, h1, h2, h3, h4, h5, Complex.zero_re, zero_add] at htr
    exact htr
  -- Prove M is PosSemidef by restricting ρ.posSemidef to vectors supported on {6, 7}
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose_apply]
    · let w : Fin 8 → ℂ := fun k => if k = 6 then v 0 else if k = 7 then v 1 else 0
      have hw := ρ.posSemidef.dotProduct_mulVec_nonneg w
      have heq : star w ⬝ᵥ ρ.val.mulVec w = star v ⬝ᵥ M.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_eight, Fin.sum_univ_two, w, M]
        simp [ha_eq, hd_eq, hc_sym, c]
      rwa [heq] at hw
  -- Construct an explicit 8×8 unitary U block-diagonalizing ρ via M's spectral unitary U2!
  let U2 : Matrix (Fin 2) (Fin 2) ℂ := (hM_psd.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  let ev : Fin 2 → ℝ := hM_psd.1.eigenvalues
  have hU2_unit : IsUnitary U2 := by
    have h1 : U2 * star U2 = 1 := Unitary.coe_mul_star_self hM_psd.1.eigenvectorUnitary
    have h2 : star U2 * U2 = 1 := Unitary.coe_star_mul_self hM_psd.1.eigenvectorUnitary
    exact ⟨by simpa [Matrix.star_eq_conjTranspose] using h1, by simpa [Matrix.star_eq_conjTranspose] using h2⟩
  have hM_diag : U2ᴴ * M * U2 = Matrix.diagonal (fun i : Fin 2 => (ev i : ℂ)) := by
    have hspec : M = (U2 * Matrix.diagonal (fun i : Fin 2 => (ev i : ℂ))) * U2ᴴ := by
      have hs := hM_psd.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    calc U2ᴴ * M * U2
        = (U2ᴴ * U2) * Matrix.diagonal (fun i : Fin 2 => (ev i : ℂ)) * (U2ᴴ * U2) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i : Fin 2 => (ev i : ℂ)) := by
          rw [hU2_unit.2, Matrix.one_mul, Matrix.mul_one]
  -- Lift U2 to 8×8 unitary U8 acting as I on {0..5} and U2 on {6, 7}
  let idx2 (i : Fin 8) : Fin 2 := if i = 6 then 0 else 1
  let U8 : Matrix (Fin 8) (Fin 8) ℂ :=
    Matrix.of fun i j =>
      if i = 6 ∨ i = 7 then
        if j = 6 ∨ j = 7 then U2 (idx2 i) (idx2 j) else 0
      else if i = j then 1 else 0
  have hU8_67 : ∀ i j : Fin 8, (i = 6 ∨ i = 7) → (j = 6 ∨ j = 7) → U8 i j = U2 (idx2 i) (idx2 j) :=
    fun i j hi hj => by simp [U8, hi, hj]
  have hU8_mixed1 : ∀ i j : Fin 8, (i = 6 ∨ i = 7) → ¬ (j = 6 ∨ j = 7) → U8 i j = 0 :=
    fun i j hi hj => by simp [U8, hi, hj]
  have hU8_mixed2 : ∀ i j : Fin 8, ¬ (i = 6 ∨ i = 7) → (j = 6 ∨ j = 7) → U8 i j = 0 :=
    fun i j hi hj => by
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [U8, hi, hne]
  have hU8_id : ∀ i j : Fin 8, ¬ (i = 6 ∨ i = 7) → ¬ (j = 6 ∨ j = 7) → U8 i j = if i = j then 1 else 0 :=
    fun i j hi _ => by simp [U8, hi]
  have hU8_unit : IsUnitary U8 := by
    have hU2_1 := hU2_unit.1
    have hU2_2 := hU2_unit.2
    constructor
    · ext i j
      rw [Matrix.mul_apply]
      by_cases hi : i = 6 ∨ i = 7
      · by_cases hj : j = 6 ∨ j = 7
        · rw [Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
          · simp only [Matrix.conjTranspose_apply, hU8_67 _ _ hi (Or.inl rfl), hU8_67 _ _ hi (Or.inr rfl),
              hU8_67 _ _ hj (Or.inl rfl), hU8_67 _ _ hj (Or.inr rfl)]
            have h67 : (idx2 i = idx2 j) ↔ (i = j) := by
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [idx2]
            have h1 := congrFun (congrFun hU2_1 (idx2 i)) (idx2 j)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply] at h1
            have hi6 : idx2 6 = 0 := rfl
            have hi7 : idx2 7 = 1 := rfl
            simp only [hi6, hi7, h1, Matrix.one_apply, h67]
          · intro k _ ⟨hk6, hk7⟩
            rw [hU8_mixed1 i k hi (by push Not; exact ⟨hk6, hk7⟩), zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ 6))
          · intro h; exact False.elim (h (Finset.mem_univ 7))
        · have hne : i ≠ j := fun h => hj (h ▸ hi)
          rw [Matrix.one_apply_ne hne]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = 6 ∨ k = 7
          · simp only [Matrix.conjTranspose_apply, hU8_mixed2 j k hj hk, star_zero, mul_zero]
          · simp only [hU8_mixed1 i k hi hk, zero_mul]
      · by_cases hj : j = 6 ∨ j = 7
        · have hne : i ≠ j := fun h => hi (h ▸ hj)
          rw [Matrix.one_apply_ne hne]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = 6 ∨ k = 7
          · simp only [hU8_mixed2 i k hi hk, zero_mul]
          · simp only [Matrix.conjTranspose_apply, hU8_mixed1 j k hj hk, star_zero, mul_zero]
        · rw [Finset.sum_eq_single i]
          · simp only [Matrix.conjTranspose_apply, hU8_id i i hi hi, ↓reduceIte, one_mul,
              hU8_id j i hj hi, Matrix.one_apply]
            by_cases hij : i = j <;> simp [hij, eq_comm]
          · intro k _ hki
            by_cases hk : k = 6 ∨ k = 7
            · rw [hU8_mixed2 i k hi hk, zero_mul]
            · simp [hU8_id i k hi hk, Ne.symm hki]
          · intro h; exact False.elim (h (Finset.mem_univ i))
    · ext i j
      rw [Matrix.mul_apply]
      by_cases hi : i = 6 ∨ i = 7
      · by_cases hj : j = 6 ∨ j = 7
        · rw [Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
          · simp only [Matrix.conjTranspose_apply, hU8_67 _ _ (Or.inl rfl) hi, hU8_67 _ _ (Or.inr rfl) hi,
              hU8_67 _ _ (Or.inl rfl) hj, hU8_67 _ _ (Or.inr rfl) hj]
            have h67 : (idx2 i = idx2 j) ↔ (i = j) := by
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [idx2]
            have h2 := congrFun (congrFun hU2_2 (idx2 i)) (idx2 j)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply] at h2
            have hi6 : idx2 6 = 0 := rfl
            have hi7 : idx2 7 = 1 := rfl
            simp only [hi6, hi7, h2, Matrix.one_apply, h67]
          · intro k _ ⟨hk6, hk7⟩
            simp only [Matrix.conjTranspose_apply, hU8_mixed2 k i (by push Not; exact ⟨hk6, hk7⟩) hi, star_zero, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ 6))
          · intro h; exact False.elim (h (Finset.mem_univ 7))
        · have hne : i ≠ j := fun h => hj (h ▸ hi)
          rw [Matrix.one_apply_ne hne]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = 6 ∨ k = 7
          · simp only [hU8_mixed1 k j hk hj, mul_zero]
          · simp only [Matrix.conjTranspose_apply, hU8_mixed2 k i hk hi, star_zero, zero_mul]
      · by_cases hj : j = 6 ∨ j = 7
        · have hne : i ≠ j := fun h => hi (h ▸ hj)
          rw [Matrix.one_apply_ne hne]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = 6 ∨ k = 7
          · simp only [Matrix.conjTranspose_apply, hU8_mixed1 k i hk hi, star_zero, zero_mul]
          · simp only [hU8_mixed2 k j hk hj, mul_zero]
        · rw [Finset.sum_eq_single i]
          · simp only [Matrix.conjTranspose_apply, hU8_id i i hi hi, ↓reduceIte, star_one, one_mul,
              hU8_id i j hi hj, Matrix.one_apply]
          · intro k _ hki
            by_cases hk : k = 6 ∨ k = 7
            · simp only [Matrix.conjTranspose_apply, hU8_mixed1 k i hk hi, star_zero, zero_mul]
            · simp [Matrix.conjTranspose_apply, hU8_id k i hk hi, hki]
          · intro h; exact False.elim (h (Finset.mem_univ i))
  let ev8 : Fin 8 → ℝ := fun i => if i = 6 then ev 0 else if i = 7 then ev 1 else 0
  have hρ_M : ∀ k l : Fin 8, (k = 6 ∨ k = 7) → (l = 6 ∨ l = 7) → ρ.val k l = M (idx2 k) (idx2 l) := by
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [idx2, M, ha_eq, hd_eq, hc_sym, c]
  have hρU_entry : ∀ k j : Fin 8, (ρ.val * U8) k j =
      if k = 6 ∨ k = 7 then
        if j = 6 ∨ j = 7 then (M * U2) (idx2 k) (idx2 j) else 0
      else 0 := by
    intro k j
    rw [Matrix.mul_apply]
    by_cases hk : k = 6 ∨ k = 7
    · simp only [hk, ↓reduceIte]
      by_cases hj : j = 6 ∨ j = 7
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
        · rw [hρ_M k 6 hk (Or.inl rfl), hρ_M k 7 hk (Or.inr rfl),
            hU8_67 6 j (Or.inl rfl) hj, hU8_67 7 j (Or.inr rfl) hj]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, idx2, ↓reduceIte, show (7 : Fin 8) ≠ 6 by decide]
        · intro l _ ⟨hl6, hl7⟩; rw [hsupp k l (Or.inr ⟨hl6, hl7⟩), zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ 6))
        · intro h; exact False.elim (h (Finset.mem_univ 7))
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l = 6 ∨ l = 7
        · rw [hU8_mixed1 l j hl hj, mul_zero]
        · rw [hsupp k l (Or.inr (by push Not at hl; exact hl)), zero_mul]
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hsupp k l (Or.inl (by push Not at hk; exact hk)), zero_mul]
  have hρ_diag : U8ᴴ * ρ.val * U8 = Matrix.diagonal (fun i : Fin 8 => (ev8 i : ℂ)) := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i = 6 ∨ i = 7
    · by_cases hj : j = 6 ∨ j = 7
      · rw [Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
        · simp only [Matrix.conjTranspose_apply, hU8_67 6 i (Or.inl rfl) hi, hU8_67 7 i (Or.inr rfl) hi,
            hρU_entry 6 j, hρU_entry 7 j, true_or, or_true, hj, ↓reduceIte]
          have hd_eq2 := congrFun (congrFun hM_diag (idx2 i)) (idx2 j)
          rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two] at hd_eq2
          simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hd_eq2
          have hi6 : idx2 6 = 0 := rfl
          have hi7 : idx2 7 = 1 := rfl
          simp only [hi6, hi7]
          rw [hd_eq2]
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [idx2, ev8]
        · intro k _ ⟨hk6, hk7⟩
          simp [hρU_entry k j, hk6, hk7]
        · intro h; exact False.elim (h (Finset.mem_univ 6))
        · intro h; exact False.elim (h (Finset.mem_univ 7))
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [Matrix.diagonal_apply_ne _ hne]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hρU_entry k j]
        split_ifs <;> simp
    · have hev0 : ev8 i = 0 := by
        have h1 : i ≠ 6 := fun h => hi (Or.inl h)
        have h2 : i ≠ 7 := fun h => hi (Or.inr h)
        simp [ev8, h1, h2]
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, hev0, Complex.ofReal_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hρU_entry k i]
        split_ifs <;> simp
      · rw [Matrix.diagonal_apply_ne _ hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = 6 ∨ k = 7
        · simp only [Matrix.conjTranspose_apply, hU8_mixed1 k i hk hi, star_zero, zero_mul]
        · simp [hρU_entry k j, hk]
  -- Compute S(ρ) = S(U8ᴴ ρ U8) = negMulLog (ev 0) + negMulLog (ev 1)
  have hS_eq : vonNeumannEntropy ρ = Real.negMulLog (ev 0) + Real.negMulLog (ev 1) := by
    have hinv : vonNeumannEntropy ρ = vonNeumannEntropy (conjDensity U8ᴴ hU8_unit.conjTranspose ρ) := by
      exact (vonNeumannEntropy_conjDensity U8ᴴ hU8_unit.conjTranspose ρ).symm
    rw [hinv, vonNeumannEntropy_eq_neg_trace]
    have hval : (conjDensity U8ᴴ hU8_unit.conjTranspose ρ).val = Matrix.diagonal (fun i : Fin 8 => (ev8 i : ℂ)) := by
      simpa [conjDensity] using hρ_diag
    rw [hval, matLog_diagonal, Matrix.diagonal_mul_diagonal]
    have htr_diag : (Matrix.diagonal (fun i : Fin 8 => (ev8 i : ℂ) * (Real.log (ev8 i) : ℂ))).trace
        = (ev 0 : ℂ) * (Real.log (ev 0) : ℂ) + (ev 1 : ℂ) * (Real.log (ev 1) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
      · simp [ev8]
      · intro k _ ⟨hk6, hk7⟩; simp [ev8, hk6, hk7]
      · intro h; exact False.elim (h (Finset.mem_univ 6))
      · intro h; exact False.elim (h (Finset.mem_univ 7))
    rw [htr_diag, Complex.add_re]
    have hterm : ∀ x : ℝ, ((x : ℂ) * (Real.log x : ℂ)).re = -Real.negMulLog x := fun x => by
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog]; ring
    rw [hterm (ev 0), hterm (ev 1)]
    ring
  -- Finally identify {ev 0, ev 1} = {(1 ± r)/2} via trace and trace of square of M!
  have hsum_ev : ev 0 + ev 1 = 1 := by
    have htr := congrArg Matrix.trace hM_diag
    rw [Matrix.mul_assoc U2ᴴ, Matrix.trace_mul_comm U2ᴴ, Matrix.mul_assoc M, hU2_unit.1, Matrix.mul_one] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  have hsq_ev : ev 0 ^ 2 + ev 1 ^ 2 = a ^ 2 + d ^ 2 + 2 * ‖c‖ ^ 2 := by
    have hsq : U2ᴴ * (M * M) * U2 = Matrix.diagonal (fun i : Fin 2 => ((ev i ^ 2 : ℝ) : ℂ)) := by
      calc U2ᴴ * (M * M) * U2 = (U2ᴴ * M * U2) * (U2ᴴ * M * U2) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U2 U2ᴴ, hU2_unit.1, Matrix.one_mul]
        _ = Matrix.diagonal (fun i : Fin 2 => (ev i : ℂ)) * Matrix.diagonal (fun i : Fin 2 => (ev i : ℂ)) := by
            rw [hM_diag]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; push_cast; ring
    have htr := congrArg Matrix.trace hsq
    rw [Matrix.mul_assoc U2ᴴ, Matrix.trace_mul_comm U2ᴴ, Matrix.mul_assoc (M * M), hU2_unit.1, Matrix.mul_one] at htr
    have hM2_tr : (M * M).trace.re = a ^ 2 + d ^ 2 + 2 * ‖c‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, M,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re]
      have hcc : (c * star c).re = ‖c‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hcc' : (star c * c).re = ‖c‖ ^ 2 := by rw [mul_comm]; exact hcc
      have haa : ((a : ℂ) * (a : ℂ)).re = a ^ 2 := by rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
      have hdd : ((d : ℂ) * (d : ℂ)).re = d ^ 2 := by rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
      rw [haa, hdd, hcc, hcc']; ring
    have hre := congrArg Complex.re htr
    rw [hM2_tr] at hre
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Complex.add_re, Complex.ofReal_re] at hre
    linarith
  have hdiff_sq : (ev 0 - ev 1) ^ 2 = (a - d) ^ 2 + 4 * ‖c‖ ^ 2 := by nlinarith
  have hdiff_abs : |ev 0 - ev 1| = Real.sqrt ((a - d) ^ 2 + 4 * ‖c‖ ^ 2) := by
    rw [← hdiff_sq, Real.sqrt_sq_eq_abs]
  rw [hS_eq, gEnt, ← hdiff_abs]
  rcases le_total (ev 1) (ev 0) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have he0 : (1 + (ev 0 - ev 1)) / 2 = ev 0 := by linarith
    have he1 : (1 - (ev 0 - ev 1)) / 2 = ev 1 := by linarith
    simp only [phi, he0, he1]
  · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
    have he0 : (1 + -(ev 0 - ev 1)) / 2 = ev 1 := by linarith
    have he1 : (1 - -(ev 0 - ev 1)) / 2 = ev 0 := by linarith
    simp only [phi, he0, he1, add_comm]

private lemma so9_2_S_row6 (j : Fin 8) :
    so9_2_S 6 j = if j = 0 ∨ j = 6 then (2 : ℂ)⁻¹ else if j = 1 ∨ j = 7 then -(2 : ℂ)⁻¹ else 0 := by
  fin_cases j <;> (simp [so9_2_S, so9_2_mat]; first | done | norm_num)

private lemma so9_2_S_row7 (j : Fin 8) :
    so9_2_S 7 j = if j = 0 ∨ j = 7 then (2 : ℂ)⁻¹ else if j = 1 ∨ j = 6 then -(2 : ℂ)⁻¹ else 0 := by
  fin_cases j <;> (simp [so9_2_S, so9_2_mat]; first | done | norm_num)

/-- Any global minimizer of `noRefBudget so9_2_S` supported on `{6, 7}` is KD-independent. -/
private theorem so9_2_supported67_minimizer_isKDIndependent (ρ : Density (Fin 8))
    (h67 : (ρ.val 6 6).re + (ρ.val 7 7).re = 1)
    (hmin : noRefBudget so9_2_S so9_2_isUnitary ρ = 2 * Real.log 2) :
    IsKDIndependent so9_2_S so9_2_isUnitary ρ := by
  have hdiag0 : ∀ i : Fin 8, i ≠ 6 → i ≠ 7 → (ρ.val i i).re = 0 := by
    intro i h6 h7
    have htr := congrArg Complex.re ρ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight, Complex.add_re, Complex.one_re] at htr
    have hnn := fun k => diag_re_nonneg ρ k
    fin_cases i
    · dsimp; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    · dsimp; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    · dsimp; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    · dsimp; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    · dsimp; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    · dsimp; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
    · exact False.elim (h6 rfl)
    · exact False.elim (h7 rfl)
  have hsupp : ∀ i j : Fin 8, (i ≠ 6 ∧ i ≠ 7) ∨ (j ≠ 6 ∧ j ≠ 7) → ρ.val i j = 0 := by
    rintro i j (⟨h6, h7⟩ | ⟨h6, h7⟩)
    · exact (posSemidef_zero_row_col ρ.posSemidef (hdiag0 i h6 h7) j).1
    · exact (posSemidef_zero_row_col ρ.posSemidef (hdiag0 j h6 h7) i).2
  set a : ℝ := (ρ.val 6 6).re
  set d : ℝ := (ρ.val 7 7).re
  set c : ℂ := ρ.val 6 7
  have ha_nn : 0 ≤ a := diag_re_nonneg ρ 6
  have hd_nn : 0 ≤ d := diag_re_nonneg ρ 7
  have ha_eq : ρ.val 6 6 = (a : ℂ) := (ρ.isHermitian.coe_re_apply_self 6).symm
  have hd_eq : ρ.val 7 7 = (d : ℂ) := (ρ.isHermitian.coe_re_apply_self 7).symm
  have hc_sym : ρ.val 7 6 = star c := by
    have := congrFun (congrFun ρ.isHermitian.eq 7) 6
    simpa [Matrix.conjTranspose_apply, c] using this.symm
  -- Bloch coordinates z = a - d, x = 2 Re c, y = 2 Im c
  set z : ℝ := a - d
  set x : ℝ := 2 * c.re
  set y : ℝ := 2 * c.im
  have hnorm_c : 4 * ‖c‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [x, y]; ring
  -- PSD determinant inequality: ‖c‖² ≤ a * d, so x² + y² + z² ≤ 1!
  have hdet : ‖c‖ ^ 2 ≤ a * d := by
    by_cases ha0 : a = 0
    · have hc0 := (posSemidef_zero_row_col ρ.posSemidef ha0 7).1
      change c = 0 at hc0; rw [hc0]; simp [ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      let w : Fin 8 → ℂ := fun k => if k = 6 then -(c / (a : ℂ)) else if k = 7 then 1 else 0
      have hw := ρ.posSemidef.dotProduct_mulVec_nonneg w
      have hre : 0 ≤ (star w ⬝ᵥ ρ.val.mulVec w).re := (Complex.nonneg_iff.mp hw).1
      have hval : (star w ⬝ᵥ ρ.val.mulVec w).re = d - ‖c‖ ^ 2 / a := by
        have hcomp : star w ⬝ᵥ ρ.val.mulVec w = ((d - ‖c‖ ^ 2 / a : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_eight, w]
          simp only [↓reduceIte, show (0 : Fin 8) ≠ 6 by decide, show (0 : Fin 8) ≠ 7 by decide,
            show (1 : Fin 8) ≠ 6 by decide, show (1 : Fin 8) ≠ 7 by decide,
            show (2 : Fin 8) ≠ 6 by decide, show (2 : Fin 8) ≠ 7 by decide,
            show (3 : Fin 8) ≠ 6 by decide, show (3 : Fin 8) ≠ 7 by decide,
            show (4 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 7 by decide,
            show (5 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 7 by decide,
            show (7 : Fin 8) ≠ 6 by decide,
            star_zero, zero_mul, mul_zero, add_zero, zero_add, star_one, one_mul, mul_one,
            ha_eq, hd_eq, hc_sym]
          change star (-(c / (a : ℂ))) * ((a : ℂ) * -(c / (a : ℂ)) + c) + (star c * -(c / (a : ℂ)) + (d : ℂ)) = _
          have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
          simp only [Complex.star_def, map_neg, map_div₀, Complex.conj_ofReal]
          push_cast
          field_simp [ha_c]
          rw [show (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) from hcc]
          push_cast; ring
        rw [hcomp, Complex.ofReal_re]
      rw [hval] at hre
      have := (div_le_iff₀ ha_pos).mp (by linarith : ‖c‖ ^ 2 / a ≤ d)
      linarith
  have hr2_le1 : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
    have : x ^ 2 + y ^ 2 + z ^ 2 = (a + d) ^ 2 - 4 * (a * d - ‖c‖ ^ 2) := by
      rw [← hnorm_c]; dsimp only [z]; ring
    rw [this, h67]; nlinarith
  -- Compute H(p) = gEnt (z²)
  have hSX : vonNeumannEntropy (dephased ρ) = gEnt (z ^ 2) := by
    rw [vonNeumannEntropy_dephased, Fin.sum_univ_eight]
    simp only [hdiag0 0 (by decide) (by decide), hdiag0 1 (by decide) (by decide),
      hdiag0 2 (by decide) (by decide), hdiag0 3 (by decide) (by decide),
      hdiag0 4 (by decide) (by decide), hdiag0 5 (by decide) (by decide),
      Real.negMulLog_zero, zero_add]
    have hphi_abs : ∀ t : ℝ, phi |t| = phi t := fun t => by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, phi_neg]
    rw [gEnt, Real.sqrt_sq_eq_abs, hphi_abs]
    have h1 : (1 + z) / 2 = a := by dsimp only [z]; linarith
    have h2 : (1 - z) / 2 = d := by dsimp only [z]; linarith
    simp only [phi, h1, h2, a, d]
  -- Compute q = diag(S ρ Sᴴ) explicitly!
  have hS_sym : ∀ i j : Fin 8, so9_2_S i j = so9_2_S j i := fun i j => by
    have := congrFun (congrFun so9_S_H j) i
    simpa [Matrix.conjTranspose_apply, so9_2_S] using this
  have hq_val : ∀ k : Fin 8, ((conjDensity so9_2_S so9_2_isUnitary ρ).val k k).re =
      if k = 0 ∨ k = 1 then (1 + x) / 4
      else if k = 6 ∨ k = 7 then (1 - x) / 4
      else 0 := by
    intro k
    have hentry : (conjDensity so9_2_S so9_2_isUnitary ρ).val k k
        = so9_2_S k 6 * (a : ℂ) * so9_2_S k 6
          + so9_2_S k 6 * c * so9_2_S k 7
          + so9_2_S k 7 * star c * so9_2_S k 6
          + so9_2_S k 7 * (d : ℂ) * so9_2_S k 7 := by
      simp only [conjDensity, so9_S_H]
      rw [Matrix.mul_apply, Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
      · rw [Matrix.mul_apply, Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide),
            Matrix.mul_apply, Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
        · simp only [ha_eq, hd_eq, hc_sym, hS_sym 6 k, hS_sym 7 k]; ring
        · intro l _ ⟨hl6, hl7⟩; rw [hsupp l 7 (Or.inl ⟨hl6, hl7⟩), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ 6))
        · intro h; exact False.elim (h (Finset.mem_univ 7))
        · intro l _ ⟨hl6, hl7⟩; rw [hsupp l 6 (Or.inl ⟨hl6, hl7⟩), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ 6))
        · intro h; exact False.elim (h (Finset.mem_univ 7))
      · intro j _ ⟨hj6, hj7⟩
        have hrow0 : (so9_2_S * ρ.val) k j = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ => by rw [hsupp l j (Or.inr ⟨hj6, hj7⟩), mul_zero]
        rw [hrow0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ 6))
      · intro h; exact False.elim (h (Finset.mem_univ 7))
    rw [hentry, hS_sym k 6, hS_sym k 7, so9_2_S_row6 k, so9_2_S_row7 k]
    fin_cases k <;>
      first
      | (simp; done)
      | (simp; dsimp only [x]; linarith)
  -- Compute H(q) = log 2 + gEnt (x²)
  have hSY : vonNeumannEntropy (dephased (conjDensity so9_2_S so9_2_isUnitary ρ))
      = Real.log 2 + gEnt (x ^ 2) := by
    rw [vonNeumannEntropy_dephased, Fin.sum_univ_eight]
    have hq0 : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 0 0).re = (1 + x) / 4 := by rw [hq_val 0]; simp
    have hq1' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 1 1).re = (1 + x) / 4 := by rw [hq_val 1]; simp
    have hq2' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 2 2).re = 0 := by rw [hq_val 2]; simp
    have hq3' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 3 3).re = 0 := by rw [hq_val 3]; simp
    have hq4' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 4 4).re = 0 := by rw [hq_val 4]; simp
    have hq5' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 5 5).re = 0 := by rw [hq_val 5]; simp
    have hq6' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 6 6).re = (1 - x) / 4 := by rw [hq_val 6]; simp
    have hq7' : ((conjDensity so9_2_S so9_2_isUnitary ρ).val 7 7).re = (1 - x) / 4 := by rw [hq_val 7]; simp
    rw [hq0, hq1', hq2', hq3', hq4', hq5', hq6', hq7']
    simp only [Real.negMulLog_zero, add_zero]
    have hsplit : ∀ t : ℝ, 0 ≤ t → 2 * Real.negMulLog (t / 2) = t * Real.log 2 + Real.negMulLog t := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · simp only [Real.negMulLog, Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have hx_le1 : |x| ≤ 1 := by
      have : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
      nlinarith [sq_abs x, abs_nonneg x]
    have h1px : 0 ≤ (1 + x) / 2 := by linarith [(abs_le.mp hx_le1).1]
    have h1mx : 0 ≤ (1 - x) / 2 := by linarith [(abs_le.mp hx_le1).2]
    have hq1 : Real.negMulLog ((1 + x) / 4) + Real.negMulLog ((1 + x) / 4)
        = (1 + x) / 2 * Real.log 2 + Real.negMulLog ((1 + x) / 2) := by
      have := hsplit ((1 + x) / 2) h1px
      rw [show (1 + x) / 2 / 2 = (1 + x) / 4 by ring] at this; linarith
    have hq2 : Real.negMulLog ((1 - x) / 4) + Real.negMulLog ((1 - x) / 4)
        = (1 - x) / 2 * Real.log 2 + Real.negMulLog ((1 - x) / 2) := by
      have := hsplit ((1 - x) / 2) h1mx
      rw [show (1 - x) / 2 / 2 = (1 - x) / 4 by ring] at this; linarith
    have hphi_abs : ∀ t : ℝ, phi |t| = phi t := fun t => by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, phi_neg]
    rw [gEnt, Real.sqrt_sq_eq_abs, hphi_abs, phi]
    linarith
  -- Compute S(ρ) = gEnt (x² + y² + z²)
  have hSρ : vonNeumannEntropy ρ = gEnt (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h := vonNeumannEntropy_supported67 ρ hsupp
    dsimp only [] at h
    rw [h, show (a - d) ^ 2 + 4 * ‖c‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by rw [hnorm_c]; dsimp only [z]; ring]
  -- Combine into gEnt(z²) + gEnt(x²) - gEnt(x² + y² + z²) = log 2
  have heq_ent : gEnt (z ^ 2) + gEnt (x ^ 2) - gEnt (x ^ 2 + y ^ 2 + z ^ 2) = Real.log 2 := by
    rw [noRefBudget, hSX, hSY, hSρ] at hmin; linarith
  -- Deduce y = 0 and (x = 0 ∨ z = 0)
  have hge_xz : Real.log 2 ≤ gEnt (z ^ 2) + gEnt (x ^ 2) - gEnt (x ^ 2 + z ^ 2) := by
    by_cases hx0 : x = 0
    · rw [hx0]; simp [gEnt, phi, Real.negMulLog, one_div, Real.log_inv]; ring_nf; exact le_rfl
    · by_cases hz0 : z = 0
      · rw [hz0]; simp [gEnt, phi, Real.negMulLog, one_div, Real.log_inv]; ring_nf; exact le_rfl
      · exact (gEnt_strict_superadd (sq_pos_of_ne_zero hz0) (sq_pos_of_ne_zero hx0)
          (by nlinarith [sq_nonneg y])).le.trans_eq (by ring_nf)
  have hy0 : y = 0 := by
    by_contra hy_ne
    have hlt := gEnt_strictAnti (add_nonneg (sq_nonneg x) (sq_nonneg z))
      (by nlinarith [sq_pos_of_ne_zero hy_ne] : x ^ 2 + z ^ 2 < x ^ 2 + y ^ 2 + z ^ 2) hr2_le1
    linarith
  have hxz0 : x = 0 ∨ z = 0 := by
    by_contra hnot; push Not at hnot
    have hlt := gEnt_strict_superadd (sq_pos_of_ne_zero hnot.2) (sq_pos_of_ne_zero hnot.1)
      (by nlinarith [hy0])
    rw [hy0] at heq_ent
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq_ent
    rw [add_comm (x ^ 2) (z ^ 2)] at heq_ent
    linarith
  have hc_im0 : c.im = 0 := by dsimp only [y] at hy0; linarith
  have hc_real : c = ((x / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [x]
    · simp [hc_im0]
  -- Precompute rows 6 and 7 of so9_2_S (zero cosines!)
  -- Verify IsKDIndependent in both cases! (Handle i ∉ {6,7} first so cosines never enter!)
  intro i j
  rw [kdDist, so9_S_H]
  by_cases hi : i = 6 ∨ i = 7
  · have hrow : (ρ.val * so9_2_S) i j =
        if i = 6 then (a : ℂ) * so9_2_S 6 j + c * so9_2_S 7 j
        else star c * so9_2_S 6 j + (d : ℂ) * so9_2_S 7 j := by
      rw [Matrix.mul_apply, Finset.sum_eq_add (6 : Fin 8) (7 : Fin 8) (by decide)]
      · rcases hi with rfl | rfl <;> simp [ha_eq, hd_eq, hc_sym, c]
      · intro l _ ⟨hl6, hl7⟩; rw [hsupp i l (Or.inr ⟨hl6, hl7⟩), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ 6))
      · intro h; exact False.elim (h (Finset.mem_univ 7))
    rw [hrow, hq_val j]
    rcases hxz0 with hx0 | hz0
    · have hc0 : c = 0 := by rw [hc_real, hx0]; simp
      rw [hc0, star_zero, hx0]
      rcases hi with rfl | rfl
      · change so9_2_S j 6 * ((a : ℂ) * so9_2_S 6 j + 0 * so9_2_S 7 j) = (a : ℂ) * _
        rw [zero_mul, add_zero, hS_sym j 6, so9_2_S_row6 j]
        fin_cases j <;> norm_num <;> ring
      · change so9_2_S j 7 * (0 * so9_2_S 6 j + (d : ℂ) * so9_2_S 7 j) = (d : ℂ) * _
        rw [zero_mul, zero_add, hS_sym j 7, so9_2_S_row7 j]
        fin_cases j <;> norm_num <;> ring
    · have ha_half : a = 1 / 2 := by dsimp only [z] at hz0; linarith
      have hd_half : d = 1 / 2 := by dsimp only [z] at hz0; linarith
      rw [hc_real]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rcases hi with rfl | rfl
      · change so9_2_S j 6 * ((a : ℂ) * so9_2_S 6 j + ((x / 2 : ℝ) : ℂ) * so9_2_S 7 j) = (a : ℂ) * _
        rw [ha_half, hS_sym j 6, so9_2_S_row6 j, so9_2_S_row7 j]
        fin_cases j <;> (dsimp only [Fin.isValue]; norm_num; first | done | ring)
      · change so9_2_S j 7 * (((x / 2 : ℝ) : ℂ) * so9_2_S 6 j + (d : ℂ) * so9_2_S 7 j) = (d : ℂ) * _
        rw [hd_half, hS_sym j 7, so9_2_S_row6 j, so9_2_S_row7 j]
        fin_cases j <;> (dsimp only [Fin.isValue]; norm_num; first | done | ring)
  · have hi6 : i ≠ 6 := fun h => hi (Or.inl h)
    have hi7 : i ≠ 7 := fun h => hi (Or.inr h)
    have hrow0 : (ρ.val * so9_2_S) i j = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ => by rw [hsupp i l (Or.inl ⟨hi6, hi7⟩), zero_mul]
    rw [hrow0, mul_zero, hdiag0 i hi6 hi7, Complex.ofReal_zero, zero_mul]

/-- **D18 Quantifier Resolution for `SO(9)₂`:**
Every global unassisted minimizer of `so9_2_S` is Kirkwood–Dirac independent. -/
theorem so9_2_minimizer_isKDIndependent (ρ : Density (Fin 8))
    (hmin : noRefBudget so9_2_S so9_2_isUnitary ρ = unassistedPrice so9_2_S so9_2_isUnitary) :
    IsKDIndependent so9_2_S so9_2_isUnitary ρ := by
  rw [so9_2_unassistedPrice_eq] at hmin
  have hmass := so9_2_noRefBudget_ge_with_mass ρ
  set lp : ℝ := 1 - ((ρ.val 6 6).re + (ρ.val 7 7).re)
  set lq : ℝ := 1 - (((conjDensity so9_2_S so9_2_isUnitary ρ).val 6 6).re
    + ((conjDensity so9_2_S so9_2_isUnitary ρ).val 7 7).re)
  have hlp_nn : 0 ≤ lp := by
    have htr := congrArg Complex.re ρ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight, Complex.add_re, Complex.one_re] at htr
    have hnn := fun i => diag_re_nonneg ρ i
    dsimp only [lp]; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
  have hlq_nn : 0 ≤ lq := by
    have htr := congrArg Complex.re (conjDensity so9_2_S so9_2_isUnitary ρ).trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight, Complex.add_re, Complex.one_re] at htr
    have hnn := fun i => diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary ρ) i
    dsimp only [lq]; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
  have h2log2 : 2 * Real.log 2 = -Real.log (1 / 4 : ℝ) := by
    rw [one_div, Real.log_inv, neg_neg, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [hmin, h2log2] at hmass
  have hpoly_pos : 0 < (24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4 := by
    have hlp1 : lp ≤ 1 := by dsimp only [lp]; linarith [diag_re_nonneg ρ 6, diag_re_nonneg ρ 7]
    have hlq1 : lq ≤ 1 := by
      dsimp only [lq]
      linarith [diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary ρ) 6,
        diag_re_nonneg (conjDensity so9_2_S so9_2_isUnitary ρ) 7]
    nlinarith [mul_nonneg hlp_nn hlq_nn]
  have hge_quarter : (1 / 4 : ℝ) ≤ (24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4 := by
    have hlog : Real.log (1 / 4 : ℝ) ≤ Real.log ((24998 / 100000 : ℝ) * lp * lq + (1 - lp * lq) / 4) := by linarith
    exact (Real.log_le_log_iff (by norm_num) hpoly_pos).mp hlog
  have hprod0 : lp * lq = 0 := by nlinarith [mul_nonneg hlp_nn hlq_nn]
  rcases mul_eq_zero.mp hprod0 with hlp0 | hlq0
  · exact so9_2_supported67_minimizer_isKDIndependent ρ (by dsimp only [lp] at hlp0; linarith) hmin
  · -- Symmetrically, ρ' = S ρ Sᴴ is supported on {6, 7} and achieves 2 log 2!
    let ρ' := conjDensity so9_2_S so9_2_isUnitary ρ
    have hconj_inv : conjDensity so9_2_S so9_2_isUnitary ρ' = ρ := by
      apply Density.ext
      simp only [ρ', conjDensity, so9_S_H]
      have hS2 : so9_2_S * so9_2_S = 1 := by simpa [so9_S_H] using so9_2_isUnitary.1
      calc so9_2_S * (so9_2_S * ρ.val * so9_2_S) * so9_2_S
          = (so9_2_S * so9_2_S) * ρ.val * (so9_2_S * so9_2_S) := by simp only [Matrix.mul_assoc]
        _ = ρ.val := by rw [hS2, Matrix.one_mul, Matrix.mul_one]
    have hmin' : noRefBudget so9_2_S so9_2_isUnitary ρ' = 2 * Real.log 2 := by
      rw [noRefBudget, hconj_inv, vonNeumannEntropy_conjDensity so9_2_S so9_2_isUnitary ρ]
      rw [noRefBudget] at hmin; linarith
    have hkd' := so9_2_supported67_minimizer_isKDIndependent ρ' (by dsimp only [lq] at hlq0; linarith) hmin'
    -- Transfer IsKDIndependent from ρ' = S ρ Sᴴ back to ρ via complex conjugation!
    intro x y
    have hstep := hkd' y x
    rw [hconj_inv] at hstep
    have hconj_kd : star (kdDist so9_2_S ρ x y) = kdDist so9_2_S ρ' y x := by
      have hS_real : star (so9_2_S y x) = so9_2_S x y := by
        have := congrFun (congrFun so9_S_H x) y
        simpa [Matrix.conjTranspose_apply] using this
      have hS2 : so9_2_S * so9_2_S = 1 := by simpa [so9_S_H] using so9_2_isUnitary.1
      have hmat : (ρ.val * so9_2_Sᴴ)ᴴ = ρ'.val * so9_2_Sᴴ := by
        rw [Matrix.conjTranspose_mul, ρ.isHermitian.eq, Matrix.conjTranspose_conjTranspose]
        simp only [ρ', conjDensity, so9_S_H, Matrix.mul_assoc, hS2, Matrix.mul_one]
      have hstar_entry : star ((ρ.val * so9_2_Sᴴ) x y) = (ρ'.val * so9_2_Sᴴ) y x := by
        have := congrFun (congrFun hmat y) x
        simpa [Matrix.conjTranspose_apply] using this
      simp only [kdDist, star_mul', hS_real, hstar_entry]
    have hstar_rhs : star ((((ρ'.val y y).re : ℝ) : ℂ) * (((ρ.val x x).re : ℝ) : ℂ))
        = (((ρ.val x x).re : ℝ) : ℂ) * (((ρ'.val y y).re : ℝ) : ℂ) := by
      simp [mul_comm]
    have hfin := congrArg star hstep
    rw [← hconj_kd, star_star, hstar_rhs] at hfin
    exact hfin

end SO9MinimizerClassification

end Synora
