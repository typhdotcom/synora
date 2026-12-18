module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.MeanInequalities
public import Synora.QuantumGainKD

/-!
# Araki–Lieb–Thirring Ladders, Gibbs Duals, and Branch-wise Saving Cap

This module proves:
1. **Matrix powers, matrix exponential, upper semi-concavity, and Gibbs variational bounds:**
   - `vonNeumannEntropy_convex_comb_le`: `S((1-ε) A + ε B) ≤ (1-ε) S(A) + ε S(B) + h₂(ε)`,
   - `gibbs_variational_le`, `gibbs_variational_eq`,
   - `noRefBudget_ge_gibbs_of_posDef`: one-sided Gibbs lower bound evaluated at the measured
     marginals `(D_p, D_q)` (a one-sided specialization of Theorem 16's optimized dual equality),
   - `refBudget_ge_gibbs`, `refBudget_ge_branch_gibbs`: one-sided Gibbs lower bounds evaluated
     at the measured CQ marginals `(ρ_XB, ρ_B, ρ_YB)` (one-sided specializations of Theorem 20's
     optimized dual equality).
2. **Three-matrix Hadamard three-lines interpolation & symmetric Lie–Trotter:**
   - `hadamard_three_matrix_alt`,
   - `tendsto_trace_symm_trotter_three`.
3. **Memoryless ALT ladder (Theorem 22):**
   - `ladderVal_mono`, `ladderConst_one_eq_maxOverlapSq`, `ladderLevel_one_eq_mu`,
   - `ladderLevel_mono`, `ladderLevel_le_unassistedPrice`.
4. **Reference ALT ladder (Theorem 27):**
   - `refLadderVal_unit_eq_ladderVal`, `refLadderConst_unit_eq_ladderConst`,
     `refLadderLevel_unit_eq_ladderLevel`, `refLadderLevel_le_assistedPrice_of_bdd`
     (upgraded to unconditional `refLadderLevel_le_assistedPrice` in `QuantumGainLieb`).
5. **Branch-wise `(f)_{2k}` vs. `(g)_{2k}` saving cap:**
   - `refLadderVal_eq_card_mul_branchLadderVal`,
   - `saving_le_renyi2_gap_of_branchwise`,
   - `price_saving_le_renyi2_gap_add_level_gap`,
   - `price_saving_le_renyi2_gap_of_price_threshold`,
   - `branchLadderVal_one_le`.
-/

@[expose] public section

namespace Synora

open Matrix Anamnesis Pege Filter Topology
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Matrix Power, Matrix Exponential, and Gibbs Variational Principle -/

section GibbsDual

variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem matPow_isHermitian (A : Matrix ι ι ℂ) (r : ℝ) : (matPow A r).IsHermitian :=
  cfc_predicate _ A

theorem matPow_eq_conj_diagonal {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    matPow A r = (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => (((if 0 < hA.eigenvalues i then (hA.eigenvalues i) ^ r else 0) : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
  cfc_eq_conj_diagonal hA _

theorem matPow_diagonal_ofReal (v : ι → ℝ) (r : ℝ) :
    matPow (Matrix.diagonal fun i => ((v i : ℝ) : ℂ)) r
      = Matrix.diagonal fun i => (((if 0 < v i then (v i) ^ r else 0) : ℝ) : ℂ) :=
  cfc_diagonal_ofReal _ v

theorem matPow_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (r : ℝ) : (matPow A r).PosDef := by
  rw [matPow_eq_conj_diagonal hA.1 r]
  have hdiag : (Matrix.diagonal fun i =>
      (((if 0 < hA.1.eigenvalues i then (hA.1.eigenvalues i) ^ r else 0) : ℝ) : ℂ)).PosDef := by
    refine Matrix.PosDef.diagonal fun i => ?_
    have hpos : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
    rw [ite_eq_left hpos]
    exact Complex.zero_lt_real.mpr (Real.rpow_pos_of_pos hpos r)
  have hinj : Function.Injective (fun v : ι → ℂ => v ᵥ* (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by
    intro v₁ v₂ h
    have hmul := congrArg (fun w => w ᵥ* star (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)) h
    simpa [Matrix.vecMul_vecMul, Unitary.coe_mul_star_self] using hmul
  exact hdiag.mul_mul_conjTranspose_same hinj

theorem matPow_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (r : ℝ) :
    (matPow A r).PosSemidef := by
  rw [matPow_eq_conj_diagonal hA.1 r]
  have hdiag : (Matrix.diagonal fun i =>
      (((if 0 < hA.1.eigenvalues i then (hA.1.eigenvalues i) ^ r else 0) : ℝ) : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    by_cases hpos : 0 < hA.1.eigenvalues i
    · rw [ite_eq_left hpos]
      exact Complex.zero_le_real.mpr (Real.rpow_nonneg hpos.le r)
    · rw [ite_eq_right hpos]; exact le_refl 0
  exact hdiag.mul_mul_conjTranspose_same _

theorem matPow_add {A : Matrix ι ι ℂ} (_hA : A.PosSemidef) (r s : ℝ) :
    matPow A (r + s) = matPow A r * matPow A s := by
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun _ =>
    Matrix.finite_real_spectrum.continuousOn _
  rw [matPow, matPow, matPow, ← cfc_mul _ _ A (hcont _) (hcont _)]
  refine cfc_congr fun x _ => ?_
  by_cases hx : 0 < x
  · simp [hx, Real.rpow_add hx]
  · simp [hx]

theorem matPow_one {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : matPow A 1 = A := by
  rw [matPow]
  have hcongr : ∀ x ∈ spectrum ℝ A, (if 0 < x then x ^ (1 : ℝ) else 0) = x := fun x hx => by
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hnn := hA.eigenvalues_nonneg i
    by_cases hpos : 0 < hA.1.eigenvalues i
    · simp [hpos]
    · have h0 : hA.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hnn
      simp [h0]
  rw [cfc_congr hcongr]
  exact cfc_id' ℝ A hA.1

theorem matPow_zero_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) : matPow A 0 = 1 := by
  rw [matPow]
  have hcongr : ∀ x ∈ spectrum ℝ A, (if 0 < x then x ^ (0 : ℝ) else 0) = 1 := fun x hx => by
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hA.eigenvalues_pos i]
  rw [cfc_congr hcongr, cfc_const (1 : ℝ) A]
  simp

theorem posDef_conj_unitary {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (hA : A.PosDef) :
    (U * A * Uᴴ).PosDef := by
  refine hA.mul_mul_conjTranspose_same fun v₁ v₂ h => ?_
  have hmul := congrArg (fun w => w ᵥ* Uᴴ) h
  simpa [Matrix.vecMul_vecMul, hU.1] using hmul

theorem posDef_conj_unitary' {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (hA : A.PosDef) :
    (Uᴴ * A * U).PosDef := by
  simpa using posDef_conj_unitary hU.conjTranspose hA

omit [DecidableEq ι] in
theorem posSemidef_add_posDef {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.1.add hB.1) fun v hv => ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg v) (hB.dotProduct_mulVec_pos hv)

theorem pow_conj_unitary' {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (n : ℕ) :
    (Uᴴ * A * U) ^ n = Uᴴ * A ^ n * U := by
  induction n with
  | zero => simp only [pow_zero, Matrix.mul_one, hU.2]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    calc Uᴴ * A ^ n * U * (Uᴴ * A * U)
        = Uᴴ * A ^ n * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A ^ n * A) * U := by rw [hU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem matPow_natCast {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (n : ℕ) (hn : 1 ≤ n) :
    matPow A (n : ℝ) = A ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using matPow_one hA
  | succ k ih =>
    have h1 : 1 ≤ k + 1 := Nat.succ_pos k
    rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      matPow_add hA, ih h1, matPow_one hA, pow_succ]
    simp only [pow_succ]

theorem matPow_conj_unitary {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (hA : A.IsHermitian) (r : ℝ) :
    matPow (U * A * Uᴴ) r = U * matPow A r * Uᴴ := by
  classical
  have hUAU : (U * A * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  let f : ℝ → ℝ := fun x => if 0 < x then x ^ r else 0
  let S : Finset ℝ :=
    (Finset.univ.image fun i => hA.eigenvalues i) ∪
    (Finset.univ.image fun i => hUAU.eigenvalues i)
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ x ∈ S, Polynomial.eval x p = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn hx
  have hs1 : ∀ x ∈ spectrum ℝ A, Polynomial.eval x p = f x := fun x hx => by
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hs2 : ∀ x ∈ spectrum ℝ (U * A * Uᴴ), Polynomial.eval x p = f x := fun x hx => by
    rw [hUAU.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let φ : Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun X => U * X * Uᴴ
      map_one' := by simp [hU.1]
      map_mul' := fun X Y => by
        calc U * (X * Y) * Uᴴ = U * X * (Uᴴ * U) * Y * Uᴴ := by
              rw [hU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * X * Uᴴ) * (U * Y * Uᴴ) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU.1] }
  have hp1 := cfc_polynomial p A hA
  have hp2 := cfc_polynomial p (U * A * Uᴴ) hUAU
  rw [matPow, matPow, ← cfc_congr hs1, ← cfc_congr hs2, hp1, hp2]
  exact Polynomial.aeval_algHom_apply φ A p

theorem matLog_conj_unitary {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (hA : A.IsHermitian) :
    matLog (U * A * Uᴴ) = U * matLog A * Uᴴ := by
  classical
  have hUAU : (U * A * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  let S : Finset ℝ :=
    (Finset.univ.image fun i => hA.eigenvalues i) ∪
    (Finset.univ.image fun i => hUAU.eigenvalues i)
  let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
  have hp : ∀ x ∈ S, Polynomial.eval x p = Real.log x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) Real.log Function.injective_id.injOn hx
  have hs1 : ∀ x ∈ spectrum ℝ A, Polynomial.eval x p = Real.log x := fun x hx => by
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hs2 : ∀ x ∈ spectrum ℝ (U * A * Uᴴ), Polynomial.eval x p = Real.log x := fun x hx => by
    rw [hUAU.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let φ : Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun X => U * X * Uᴴ
      map_one' := by simp [hU.1]
      map_mul' := fun X Y => by
        calc U * (X * Y) * Uᴴ = U * X * (Uᴴ * U) * Y * Uᴴ := by
              rw [hU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * X * Uᴴ) * (U * Y * Uᴴ) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU.1] }
  have hp1 := cfc_polynomial p A hA
  have hp2 := cfc_polynomial p (U * A * Uᴴ) hUAU
  rw [matLog_def, matLog_def, ← cfc_congr hs1, ← cfc_congr hs2, hp1, hp2]
  exact Polynomial.aeval_algHom_apply φ A p

theorem matExp_isHermitian (H : Matrix ι ι ℂ) : (matExp H).IsHermitian :=
  cfc_predicate Real.exp H

theorem matExp_eq_conj_diagonal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    matExp H = (hH.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ))
      * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
  cfc_eq_conj_diagonal hH Real.exp

theorem matExp_posDef {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (matExp H).PosDef := by
  rw [matExp_eq_conj_diagonal hH]
  have hdiag : (Matrix.diagonal fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (Real.exp_pos _)
  have hinj : Function.Injective (fun v : ι → ℂ => v ᵥ* (hH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
    intro v₁ v₂ h
    have hmul := congrArg (fun w => w ᵥ* star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) h
    simpa [Matrix.vecMul_vecMul, Unitary.coe_mul_star_self] using hmul
  exact hdiag.mul_mul_conjTranspose_same hinj

theorem matLog_matExp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : matLog (matExp H) = H := by
  have hcomp : cfc Real.log (cfc Real.exp H) = cfc (Real.log ∘ Real.exp) H :=
    (cfc_comp Real.log Real.exp H).symm
  rw [matLog_def, matExp, hcomp]
  have hcongr : ∀ x ∈ spectrum ℝ H, (Real.log ∘ Real.exp) x = x := fun x _ => Real.log_exp x
  rw [cfc_congr hcongr]
  exact cfc_id' ℝ H hH

theorem matExp_smul_matLog {A : Matrix ι ι ℂ} (hA : A.PosDef) (r : ℝ) :
    matExp (((r : ℂ)) • matLog A) = matPow A r := by
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun _ =>
    Matrix.finite_real_spectrum.continuousOn _
  have hsm : ((r : ℂ) • matLog A) = r • matLog A := by ext i j; simp [Complex.real_smul]
  have hrm : r • matLog A = cfc (fun x => r * Real.log x) A := by
    rw [matLog_def, cfc_const_mul r Real.log A (hcont _)]
  rw [matExp, hsm, hrm, ← cfc_comp (hg := Real.continuous_exp.continuousOn)
    (hf := hcont (fun x => r * Real.log x)) Real.exp (fun x => r * Real.log x) A]
  refine cfc_congr fun x hx => ?_
  rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hpos := hA.eigenvalues_pos i
  simp only [Function.comp_apply, ite_eq_left hpos, Real.rpow_def_of_pos hpos, mul_comm]

theorem matPow_matPow {A : Matrix ι ι ℂ} (hA : A.PosDef) (r s : ℝ) :
    matPow (matPow A r) s = matPow A (r * s) := by
  have h1 : matPow A r = matExp (((r : ℂ)) • matLog A) := (matExp_smul_matLog hA r).symm
  have hH : (((r : ℂ)) • matLog A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (matLog_isHermitian hA.1).eq]
  rw [h1, ← matExp_smul_matLog (matExp_posDef hH) s, matLog_matExp hH, smul_smul,
    ← Complex.ofReal_mul, mul_comm s r, matExp_smul_matLog hA]

theorem trace_matExp_pos [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    0 < (matExp H).trace.re := by
  rw [matExp, trace_cfc hH Real.exp, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- The Gibbs state `exp(H) / Tr(exp(H))` of a Hermitian matrix `H` on a nonempty type. -/
noncomputable def gibbsDensity [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    Density ι where
  val := (((matExp H).trace.re : ℝ)⁻¹ : ℂ) • matExp H
  posSemidef := by
    have hZ : 0 < (matExp H).trace.re := trace_matExp_pos hH
    have hsm : ((((matExp H).trace.re : ℝ)⁻¹ : ℂ) • matExp H)
        = ((matExp H).trace.re)⁻¹ • matExp H := by ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact (matExp_posDef hH).posSemidef.smul (inv_nonneg.mpr hZ.le)
  trace_eq_one := by
    have hZ : 0 < (matExp H).trace.re := trace_matExp_pos hH
    have hre : (((matExp H).trace.re : ℝ) : ℂ) = (matExp H).trace :=
      trace_re_of_posSemidef (matExp_posDef hH).posSemidef
    rw [Matrix.trace_smul, smul_eq_mul, ← hre]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne')

omit [DecidableEq ι] in
/-- Any `PosDef` matrix dominates every matrix in support (`SuppLE A B`). -/
theorem suppLE_of_posDef {A B : Matrix ι ι ℂ} (hB : B.PosDef) : SuppLE A B := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hB.dotProduct_mulVec_pos hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hv0, Matrix.mulVec_zero]

/-- **Upper semi-concavity of von Neumann entropy:**
`S((1 - ε) ρ + ε σ) ≤ (1 - ε) S(ρ) + ε S(σ) + negMulLog(1 - ε) + negMulLog(ε)`. -/
theorem vonNeumannEntropy_convex_comb_le (ρ σ τ : Density ι) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : τ.val = ((1 - ε : ℝ) : ℂ) • ρ.val + ((ε : ℝ) : ℂ) • σ.val) :
    vonNeumannEntropy τ
      ≤ (1 - ε) * vonNeumannEntropy ρ + ε * vonNeumannEntropy σ
        + Real.negMulLog (1 - ε) + Real.negMulLog ε := by
  have h1m : 0 < 1 - ε := by linarith
  have h1m_psd : (((1 - ε : ℝ) : ℂ) • ρ.val).PosSemidef := by
    have hsm : (((1 - ε : ℝ) : ℂ) • ρ.val) = (1 - ε) • ρ.val := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]; exact ρ.posSemidef.smul h1m.le
  have hε_psd : (((ε : ℝ) : ℂ) • σ.val).PosSemidef := by
    have hsm : (((ε : ℝ) : ℂ) • σ.val) = ε • σ.val := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]; exact σ.posSemidef.smul hε0.le
  have hsupp1 : SuppLE ρ.val (((1 - ε : ℝ) : ℂ) • ρ.val) := by
    intro v hv
    rw [Matrix.smul_mulVec] at hv
    have hne : ((1 - ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1m.ne'
    exact (smul_eq_zero.mp hv).resolve_left hne
  have hsupp2 : SuppLE σ.val (((ε : ℝ) : ℂ) • σ.val) := by
    intro v hv
    rw [Matrix.smul_mulVec] at hv
    have hne : ((ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    exact (smul_eq_zero.mp hv).resolve_left hne
  have hd1 : relEntropy ρ.val τ.val ≤ -Real.log (1 - ε) := by
    have hle := relEntropy_antitone_right (B₂ := τ.val) ρ.posSemidef h1m_psd
      (by rw [hτ, add_sub_cancel_left]; exact hε_psd) hsupp1
    have hsc := relEntropy_smul_right ρ.posSemidef ρ.posSemidef (fun _ h => h) h1m
    rw [hsc, relEntropy_self, ρ.trace_eq_one, Complex.one_re, one_mul, zero_sub] at hle
    exact hle
  have hd2 : relEntropy σ.val τ.val ≤ -Real.log ε := by
    have hle := relEntropy_antitone_right (B₂ := τ.val) σ.posSemidef hε_psd
      (by rw [hτ, add_sub_cancel_right]; exact h1m_psd) hsupp2
    have hsc := relEntropy_smul_right σ.posSemidef σ.posSemidef (fun _ h => h) hε0
    rw [hsc, relEntropy_self, σ.trace_eq_one, Complex.one_re, one_mul, zero_sub] at hle
    exact hle
  have hcomb : (1 - ε) * relEntropy ρ.val τ.val + ε * relEntropy σ.val τ.val
      = vonNeumannEntropy τ - ((1 - ε) * vonNeumannEntropy ρ + ε * vonNeumannEntropy σ) := by
    rw [relEntropy, relEntropy, vonNeumannEntropy_eq_neg_trace ρ,
      vonNeumannEntropy_eq_neg_trace σ, vonNeumannEntropy_eq_neg_trace τ]
    have htr : (τ.val * matLog τ.val).trace.re
        = (1 - ε) * (ρ.val * matLog τ.val).trace.re + ε * (σ.val * matLog τ.val).trace.re := by
      rw [hτ, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith
  simp only [Real.negMulLog]
  nlinarith

/-- **Gibbs variational principle (inequality):**
for any Hermitian `H` and any density `ρ`, `S(ρ) + Tr(ρ H) ≤ log Tr(exp H)`. -/
theorem gibbs_variational_le [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ρ : Density ι) :
    vonNeumannEntropy ρ + (ρ.val * H).trace.re ≤ Real.log ((matExp H).trace.re) := by
  set Z := (matExp H).trace.re
  have hZ : 0 < Z := trace_matExp_pos hH
  let γ : Density ι := gibbsDensity H hH
  have hγ_posDef : γ.val.PosDef := by
    have hsm : γ.val = Z⁻¹ • matExp H := by ext i j; simp [γ, gibbsDensity, Complex.real_smul, Z]
    rw [hsm]
    exact (matExp_posDef hH).smul (inv_pos.mpr hZ)
  have hrel : 0 ≤ relEntropy ρ.val γ.val :=
    relEntropy_density_nonneg ρ γ (suppLE_of_posDef hγ_posDef)
  have hrel_eq : relEntropy ρ.val γ.val
      = -vonNeumannEntropy ρ - (ρ.val * H).trace.re + Real.log Z := by
    have hscale := relEntropy_smul_right ρ.posSemidef (matExp_posDef hH).posSemidef
      (suppLE_of_posDef (matExp_posDef hH)) (inv_pos.mpr hZ)
    have hγ_val : γ.val = ((Z⁻¹ : ℝ) : ℂ) • matExp H := by simp [γ, gibbsDensity, Z]
    rw [hγ_val, hscale, ρ.trace_eq_one, Complex.one_re, one_mul, Real.log_inv,
      relEntropy, matLog_matExp hH, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      vonNeumannEntropy_eq_neg_trace ρ]
    ring
  linarith

/-- **Gibbs variational principle (equality at `gibbsDensity H hH`).** -/
theorem gibbs_variational_eq [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    vonNeumannEntropy (gibbsDensity H hH) + ((gibbsDensity H hH).val * H).trace.re
      = Real.log ((matExp H).trace.re) := by
  set Z := (matExp H).trace.re
  have hZ : 0 < Z := trace_matExp_pos hH
  let γ : Density ι := gibbsDensity H hH
  have hscale := relEntropy_smul_right γ.posSemidef (matExp_posDef hH).posSemidef
    (suppLE_of_posDef (matExp_posDef hH)) (inv_pos.mpr hZ)
  have hγ_val : γ.val = ((Z⁻¹ : ℝ) : ℂ) • matExp H := by simp [γ, gibbsDensity, Z]
  have h0 : relEntropy γ.val γ.val = 0 := relEntropy_self γ.val
  rw [← hγ_val, h0] at hscale
  rw [γ.trace_eq_one, Complex.one_re, one_mul, Real.log_inv,
    relEntropy, matLog_matExp hH, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hscale
  linarith [vonNeumannEntropy_eq_neg_trace γ]

/-- **One-sided Gibbs lower bound for any positive-definite state `σ`:**
`-log Tr exp(log D_p + Uᴴ log D_q U) ≤ noRefBudget U hU σ`, where `p_x = σ_{xx}` and `q_y = (U σ Uᴴ)_{yy}`.
This is the one-sided Gibbs variational inequality evaluated at the measured marginals `(D_p, D_q)`,
as distinguished from Theorem 16's optimized dual equality over all trial distributions `(p, q)`. -/
theorem noRefBudget_ge_gibbs_of_posDef [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (σ : Density α) (hσ : σ.val.PosDef) :
    let Dp : Matrix α α ℂ := (dephased σ).val
    let Dq : Matrix α α ℂ := (dephased (conjDensity U hU σ)).val;
    -Real.log ((matExp (matLog Dp + Uᴴ * matLog Dq * U)).trace.re) ≤ noRefBudget U hU σ := by
  intro Dp Dq
  have hH_herm : (matLog Dp + Uᴴ * matLog Dq * U).IsHermitian := by
    have h1 : (matLog Dp).IsHermitian := matLog_isHermitian (dephased σ).isHermitian
    have h2 : (Uᴴ * matLog Dq * U).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (matLog_isHermitian (dephased (conjDensity U hU σ)).isHermitian).eq,
        Matrix.mul_assoc]
    exact h1.add h2
  have hX : -((σ.val * matLog Dp).trace.re) = vonNeumannEntropy (dephased σ) := by
    rw [vonNeumannEntropy_eq_neg_trace (dephased σ)]
    congr 2
    have hdiag : Dp = Matrix.diagonal (fun x : α => (((σ.val x x).re : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Dp, dephased, dephase_apply, Matrix.diagonal_apply_eq]
        exact (σ.isHermitian.coe_re_apply_self i).symm
      · simp [Dp, dephased, dephase_apply, hij]
    change (σ.val * matLog Dp).trace = (Dp * matLog Dp).trace
    rw [hdiag, matLog_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hre : (((σ.val i i).re : ℝ) : ℂ) = σ.val i i := σ.isHermitian.coe_re_apply_self i
    rw [hre]
  have hY : -((σ.val * (Uᴴ * matLog Dq * U)).trace.re)
      = vonNeumannEntropy (dephased (conjDensity U hU σ)) := by
    rw [vonNeumannEntropy_eq_neg_trace (dephased (conjDensity U hU σ))]
    congr 2
    have hcyc : (σ.val * (Uᴴ * matLog Dq * U)).trace = ((conjDensity U hU σ).val * matLog Dq).trace := by
      simp only [conjDensity]
      calc (σ.val * (Uᴴ * matLog Dq * U)).trace
          = (U * (σ.val * (Uᴴ * matLog Dq * U)) * Uᴴ).trace := by
            rw [Matrix.trace_mul_cycle, hU.2, Matrix.one_mul]
        _ = (U * σ.val * Uᴴ * matLog Dq).trace := by
            congr 1
            calc U * (σ.val * (Uᴴ * matLog Dq * U)) * Uᴴ
                = U * σ.val * Uᴴ * matLog Dq * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
              _ = U * σ.val * Uᴴ * matLog Dq := by rw [hU.1, Matrix.mul_one]
    rw [hcyc]
    have hdiag : Dq = Matrix.diagonal (fun y : α => ((((conjDensity U hU σ).val y y).re : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Dq, dephased, dephase_apply, Matrix.diagonal_apply_eq]
        exact ((conjDensity U hU σ).isHermitian.coe_re_apply_self i).symm
      · simp [Dq, dephased, dephase_apply, hij]
    change ((conjDensity U hU σ).val * matLog Dq).trace = (Dq * matLog Dq).trace
    rw [hdiag, matLog_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hre : ((((conjDensity U hU σ).val i i).re : ℝ) : ℂ) = (conjDensity U hU σ).val i i :=
      (conjDensity U hU σ).isHermitian.coe_re_apply_self i
    rw [hre]
  have hgibbs := gibbs_variational_le (matLog Dp + Uᴴ * matLog Dq * U) hH_herm σ
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hgibbs
  have _ := hσ
  simp only [noRefBudget]
  linarith

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem blockDiagCQ_isHermitian {A : α → Matrix β β ℂ} (hA : ∀ x, (A x).IsHermitian) :
    (blockDiagCQ A).IsHermitian := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  by_cases hx : x₁ = x₂
  · subst hx; simpa [blockDiagCQ] using congrFun (congrFun (hA x₁).eq b₁) b₂
  · simp [blockDiagCQ, hx, Ne.symm hx]

omit [DecidableEq β] in
theorem blockDiagCQ_posDef {A : α → Matrix β β ℂ} (hA : ∀ x, (A x).PosDef) :
    (blockDiagCQ A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (blockDiagCQ_isHermitian fun x => (hA x).1) ?_
  intro v hv
  have hsum : star v ⬝ᵥ (blockDiagCQ A *ᵥ v)
      = ∑ x : α, star (fun b => v (x, b)) ⬝ᵥ (A x *ᵥ (fun b => v (x, b))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagCQ, Matrix.of_apply,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b₁ _ => ?_
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hx']
    · simp
  rw [hsum]
  obtain ⟨⟨x₀, b₀⟩, hne⟩ : ∃ p : α × β, v p ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hterm_nn : ∀ x : α, 0 ≤ star (fun b => v (x, b)) ⬝ᵥ (A x *ᵥ (fun b => v (x, b))) :=
    fun x => (hA x).posSemidef.dotProduct_mulVec_nonneg _
  have hterm_pos : 0 < star (fun b => v (x₀, b)) ⬝ᵥ (A x₀ *ᵥ (fun b => v (x₀, b))) := by
    have hv0 : (fun b : β => v (x₀, b)) ≠ 0 := fun h0 => hne (congrFun h0 b₀)
    exact (hA x₀).dotProduct_mulVec_pos hv0
  have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase x₀,
      star (fun b => v (x, b)) ⬝ᵥ (A x *ᵥ (fun b => v (x, b))) :=
    Finset.sum_nonneg fun x _ => hterm_nn x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  exact add_pos_of_pos_of_nonneg hterm_pos hrest

omit [DecidableEq β] in
theorem blockDiagCQ_mul (A B : α → Matrix β β ℂ) :
    blockDiagCQ A * blockDiagCQ B = blockDiagCQ (fun x => A x * B x) := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagCQ, Matrix.of_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [ite_eq_left rfl, Finset.sum_eq_single x₁]
    · simp
    · intro x _ hx'; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hx']
    · simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : x₁ = x
    · subst h1; simp [hx]
    · simp [h1]

theorem matLog_blockDiagCQ {A : α → Matrix β β ℂ} (hA : ∀ x, (A x).IsHermitian) :
    matLog (blockDiagCQ A) = blockDiagCQ (fun x => matLog (A x)) :=
  matLog_blockDiagLeft hA

theorem matPow_blockDiagCQ {A : α → Matrix β β ℂ} (hA : ∀ x, (A x).IsHermitian) (r : ℝ) :
    matPow (blockDiagCQ A) r = blockDiagCQ (fun x => matPow (A x) r) := by
  let e : (α × β) ≃ (β × α) := Equiv.prodComm α β
  have h1 : ∀ M : Matrix (β × α) (β × α) ℂ,
      M.IsHermitian → matPow (M.submatrix e e) r = (matPow M r).submatrix e e := by
    intro M hM
    classical
    have hMe : (M.submatrix e e).IsHermitian := by
      ext p q; simpa using congrFun (congrFun hM.eq (e p)) (e q)
    let f : ℝ → ℝ := fun x => if 0 < x then x ^ r else 0
    let S : Finset ℝ :=
      (Finset.univ.image fun i => hM.eigenvalues i) ∪
      (Finset.univ.image fun i => hMe.eigenvalues i)
    let p : Polynomial ℝ := Lagrange.interpolate S id f
    have hp : ∀ x ∈ S, Polynomial.eval x p = f x := fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn hx
    have hs1 : ∀ x ∈ spectrum ℝ M, Polynomial.eval x p = f x := fun x hx => by
      rw [hM.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hs2 : ∀ x ∈ spectrum ℝ (M.submatrix e e), Polynomial.eval x p = f x := fun x hx => by
      rw [hMe.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hp1 := cfc_polynomial p M hM
    have hp2 := cfc_polynomial p (M.submatrix e e) hMe
    rw [matPow, matPow, ← cfc_congr hs2, ← cfc_congr hs1]
    change cfc (fun x => Polynomial.eval x p) (M.submatrix e e)
      = (cfc (fun x => Polynomial.eval x p) M).submatrix e e
    rw [hp1, hp2]
    let φ : Matrix (β × α) (β × α) ℂ →ₐ[ℝ] Matrix (α × β) (α × β) ℂ :=
      (Matrix.reindexAlgEquiv ℝ ℂ e.symm).toAlgHom
    change Polynomial.aeval (φ M) p = φ (Polynomial.aeval M p)
    exact Polynomial.aeval_algHom_apply φ M p
  have hsub : blockDiagCQ A = (blockDiagRight A).submatrix e e := rfl
  rw [hsub, h1 _ (blockDiagRight_isHermitian hA)]
  change (cfc _ (blockDiagRight A)).submatrix e e = blockDiagCQ (fun x => matPow (A x) r)
  rw [cfc_blockDiagRight hA]
  rfl

/-- **One-sided Gibbs lower bound for any bipartite density `ρ`:**
`-log Tr exp(log ρ_XB - I ⊗ log ρ_B + (Uᴴ ⊗ I) log ρ_YB (U ⊗ I)) ≤ refBudget U hU ρ`.
This is the one-sided Gibbs variational inequality evaluated at the measured CQ marginals
`(ρ_XB, ρ_B, ρ_YB)`, as distinguished from Theorem 20's optimized dual equality. -/
theorem refBudget_ge_gibbs [Nonempty α] [Nonempty β] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ρ : Density (α × β)) :
    let H : Matrix (α × β) (α × β) ℂ :=
      matLog (measXDensity ρ).val
        - ((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)
        + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val * (U ⊗ₖ (1 : Matrix β β ℂ));
    -Real.log ((matExp H).trace.re) ≤ refBudget U hU ρ := by
  intro H
  have hH_herm : H.IsHermitian := by
    have h1 : (matLog (measXDensity ρ).val).IsHermitian :=
      matLog_isHermitian (measXDensity ρ).isHermitian
    have h2 : (((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (matLog_isHermitian (traceLeftDensity ρ).isHermitian).eq]
    have h3 : ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
        * (U ⊗ₖ (1 : Matrix β β ℂ))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        (matLog_isHermitian (measYDensity U hU ρ).isHermitian).eq, Matrix.mul_assoc]
    exact (h1.sub h2).add h3
  -- Blockwise trace identities (exact for ALL ρ, even singular!)
  have htrX : (ρ.val * matLog (measXDensity ρ).val).trace
      = ((measXDensity ρ).val * matLog (measXDensity ρ).val).trace := by
    let A : α → Matrix β β ℂ := fun x => Matrix.of fun b₁ b₂ => ρ.val (x, b₁) (x, b₂)
    have hAh : ∀ x, (A x).IsHermitian := fun x => by
      ext b₁ b₂; simpa [A] using congrFun (congrFun ρ.isHermitian.eq (x, b₁)) (x, b₂)
    have hval : (measXDensity ρ).val = blockDiagCQ A := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      by_cases hx : x₁ = x₂
      · subst hx; simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, A]
      · simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, hx]
    rw [hval, matLog_blockDiagCQ hAh]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockDiagCQ, Matrix.of_apply, A]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases hx : x = x'
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  have htrY : (ρ.val * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
        * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
      = ((measYDensity U hU ρ).val * matLog (measYDensity U hU ρ).val).trace := by
    have hU1 : IsUnitary (U ⊗ₖ (1 : Matrix β β ℂ)) := isUnitary_kronecker hU isUnitary_one
    have hcyc : (ρ.val * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
          * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
        = ((conjLeftDensity U hU ρ).val * matLog (measYDensity U hU ρ).val).trace := by
      have hconj_eq : (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) = (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [hconj_eq]
      calc (ρ.val * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * matLog (measYDensity U hU ρ).val
              * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
          = ((U ⊗ₖ (1 : Matrix β β ℂ))
              * (ρ.val * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * matLog (measYDensity U hU ρ).val
                  * (U ⊗ₖ (1 : Matrix β β ℂ))))
              * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ).trace := by
            rw [Matrix.trace_mul_cycle, hU1.2, Matrix.one_mul]
        _ = ((conjLeftDensity U hU ρ).val * matLog (measYDensity U hU ρ).val).trace := by
            congr 1
            simp only [conjLeftDensity]
            calc (U ⊗ₖ (1 : Matrix β β ℂ))
                  * (ρ.val * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * matLog (measYDensity U hU ρ).val
                      * (U ⊗ₖ (1 : Matrix β β ℂ))))
                  * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ
                = (U ⊗ₖ (1 : Matrix β β ℂ)) * ρ.val * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ
                    * matLog (measYDensity U hU ρ).val
                    * ((U ⊗ₖ (1 : Matrix β β ℂ)) * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [hU1.1, Matrix.mul_one]
    rw [hcyc]
    set ρY := conjLeftDensity U hU ρ
    let A : α → Matrix β β ℂ := fun y => Matrix.of fun b₁ b₂ => ρY.val (y, b₁) (y, b₂)
    have hAh : ∀ y, (A y).IsHermitian := fun y => by
      ext b₁ b₂; simpa [A] using congrFun (congrFun ρY.isHermitian.eq (y, b₁)) (y, b₂)
    have hval : (measYDensity U hU ρ).val = blockDiagCQ A := by
      ext ⟨y₁, b₁⟩ ⟨y₂, b₂⟩
      by_cases hy : y₁ = y₂
      · subst hy; simp [measYDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, A, ρY]
      · simp [measYDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, hy]
    rw [hval, matLog_blockDiagCQ hAh]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockDiagCQ, Matrix.of_apply, A]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases hy : y = y'
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  have htrB : (ρ.val * ((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)).trace
      = ((traceLeftDensity ρ).val * matLog (traceLeftDensity ρ).val).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply]
    have hL : (∑ x : α, ∑ b₁ : β, ∑ x' : α, ∑ b₂ : β,
          ρ.val (x, b₁) (x', b₂) * ((1 : Matrix α α ℂ) x' x * matLog (traceLeftDensity ρ).val b₂ b₁))
        = ∑ x : α, ∑ b₁ : β, ∑ b₂ : β,
          ρ.val (x, b₁) (x, b₂) * matLog (traceLeftDensity ρ).val b₂ b₁ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [Matrix.one_apply_ne hx']
      · simp
    rw [hL]
    calc ∑ x : α, ∑ b₁ : β, ∑ b₂ : β, ρ.val (x, b₁) (x, b₂) * matLog (traceLeftDensity ρ).val b₂ b₁
        = ∑ b₁ : β, ∑ x : α, ∑ b₂ : β, ρ.val (x, b₁) (x, b₂) * matLog (traceLeftDensity ρ).val b₂ b₁ :=
          Finset.sum_comm
      _ = ∑ b₁ : β, ∑ b₂ : β, (∑ x : α, ρ.val (x, b₁) (x, b₂)) * matLog (traceLeftDensity ρ).val b₂ b₁ := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => (Finset.sum_mul ..).symm
      _ = ∑ b₁ : β, ∑ b₂ : β, (traceLeftDensity ρ).val b₁ b₂ * matLog (traceLeftDensity ρ).val b₂ b₁ := rfl
  have hgibbs := gibbs_variational_le H hH_herm ρ
  have hHtr : (ρ.val * H).trace.re
      = -vonNeumannEntropy (measXDensity ρ) + vonNeumannEntropy (traceLeftDensity ρ)
        - vonNeumannEntropy (measYDensity U hU ρ) := by
    simp only [H, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, htrX, htrY, htrB,
      vonNeumannEntropy_eq_neg_trace (measXDensity ρ),
      vonNeumannEntropy_eq_neg_trace (traceLeftDensity ρ),
      vonNeumannEntropy_eq_neg_trace (measYDensity U hU ρ)]
    ring
  rw [hHtr] at hgibbs
  simp only [refBudget]
  linarith

/-- Branch-wise version of Theorem 20 (omitting `I ⊗ log ρ_B`):
`-log Tr exp(log ρ_XB + (Uᴴ ⊗ I) log ρ_YB (U ⊗ I)) - S(ρ_B) ≤ refBudget U hU ρ`. -/
theorem refBudget_ge_branch_gibbs [Nonempty α] [Nonempty β] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ρ : Density (α × β)) :
    let H : Matrix (α × β) (α × β) ℂ :=
      matLog (measXDensity ρ).val
        + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val * (U ⊗ₖ (1 : Matrix β β ℂ));
    -Real.log ((matExp H).trace.re) - vonNeumannEntropy (traceLeftDensity ρ)
      ≤ refBudget U hU ρ := by
  intro H
  have hH_herm : H.IsHermitian := by
    have h1 : (matLog (measXDensity ρ).val).IsHermitian :=
      matLog_isHermitian (measXDensity ρ).isHermitian
    have h3 : ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
        * (U ⊗ₖ (1 : Matrix β β ℂ))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        (matLog_isHermitian (measYDensity U hU ρ).isHermitian).eq, Matrix.mul_assoc]
    exact h1.add h3
  have htrX : (ρ.val * matLog (measXDensity ρ).val).trace
      = ((measXDensity ρ).val * matLog (measXDensity ρ).val).trace := by
    let A : α → Matrix β β ℂ := fun x => Matrix.of fun b₁ b₂ => ρ.val (x, b₁) (x, b₂)
    have hAh : ∀ x, (A x).IsHermitian := fun x => by
      ext b₁ b₂; simpa [A] using congrFun (congrFun ρ.isHermitian.eq (x, b₁)) (x, b₂)
    have hval : (measXDensity ρ).val = blockDiagCQ A := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      by_cases hx : x₁ = x₂
      · subst hx; simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, A]
      · simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, hx]
    rw [hval, matLog_blockDiagCQ hAh]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockDiagCQ, Matrix.of_apply, A]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases hx : x = x'
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  have htrY : (ρ.val * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
        * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
      = ((measYDensity U hU ρ).val * matLog (measYDensity U hU ρ).val).trace := by
    have hU1 : IsUnitary (U ⊗ₖ (1 : Matrix β β ℂ)) := isUnitary_kronecker hU isUnitary_one
    have hcyc : (ρ.val * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
          * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
        = ((conjLeftDensity U hU ρ).val * matLog (measYDensity U hU ρ).val).trace := by
      have hconj_eq : (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) = (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [hconj_eq]
      calc (ρ.val * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * matLog (measYDensity U hU ρ).val
              * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
          = ((U ⊗ₖ (1 : Matrix β β ℂ))
              * (ρ.val * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * matLog (measYDensity U hU ρ).val
                  * (U ⊗ₖ (1 : Matrix β β ℂ))))
              * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ).trace := by
            rw [Matrix.trace_mul_cycle, hU1.2, Matrix.one_mul]
        _ = ((conjLeftDensity U hU ρ).val * matLog (measYDensity U hU ρ).val).trace := by
            congr 1
            simp only [conjLeftDensity]
            calc (U ⊗ₖ (1 : Matrix β β ℂ))
                  * (ρ.val * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * matLog (measYDensity U hU ρ).val
                      * (U ⊗ₖ (1 : Matrix β β ℂ))))
                  * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ
                = (U ⊗ₖ (1 : Matrix β β ℂ)) * ρ.val * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ
                    * matLog (measYDensity U hU ρ).val
                    * ((U ⊗ₖ (1 : Matrix β β ℂ)) * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [hU1.1, Matrix.mul_one]
    rw [hcyc]
    set ρY := conjLeftDensity U hU ρ
    let A : α → Matrix β β ℂ := fun y => Matrix.of fun b₁ b₂ => ρY.val (y, b₁) (y, b₂)
    have hAh : ∀ y, (A y).IsHermitian := fun y => by
      ext b₁ b₂; simpa [A] using congrFun (congrFun ρY.isHermitian.eq (y, b₁)) (y, b₂)
    have hval : (measYDensity U hU ρ).val = blockDiagCQ A := by
      ext ⟨y₁, b₁⟩ ⟨y₂, b₂⟩
      by_cases hy : y₁ = y₂
      · subst hy; simp [measYDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, A, ρY]
      · simp [measYDensity, dephaseLeftDensity, dephaseLeft, blockDiagCQ, hy]
    rw [hval, matLog_blockDiagCQ hAh]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockDiagCQ, Matrix.of_apply, A]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases hy : y = y'
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  have hgibbs := gibbs_variational_le H hH_herm ρ
  have hHtr : (ρ.val * H).trace.re
      = -vonNeumannEntropy (measXDensity ρ) - vonNeumannEntropy (measYDensity U hU ρ) := by
    simp only [H, Matrix.mul_add, Matrix.trace_add, Complex.add_re, htrX, htrY,
      vonNeumannEntropy_eq_neg_trace (measXDensity ρ),
      vonNeumannEntropy_eq_neg_trace (measYDensity U hU ρ)]
    ring
  rw [hHtr] at hgibbs
  simp only [refBudget]
  linarith

end GibbsDual

/-! ### Complex Matrix Powers, Schatten Hölder, Hadamard Three-Lines, and Lie–Trotter -/

section HadamardTrotter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Complex matrix power `A^z` for a positive definite matrix `A`. -/
noncomputable def matCPow (A : Matrix ι ι ℂ) (hA : A.PosDef) (z : ℂ) : Matrix ι ι ℂ :=
  (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
    * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ) ^ z)
    * star (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)

theorem matCPow_ofReal {A : Matrix ι ι ℂ} (hA : A.PosDef) (r : ℝ) :
    matCPow A hA (r : ℂ) = matPow A r := by
  rw [matCPow, matPow_eq_conj_diagonal hA.1 r]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    have hpos := hA.eigenvalues_pos i
    simp [hpos, Complex.ofReal_cpow hpos.le]
  · simp [hij]

theorem matCPow_add {A : Matrix ι ι ℂ} (hA : A.PosDef) (z w : ℂ) :
    matCPow A hA (z + w) = matCPow A hA z * matCPow A hA w := by
  set U := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
  set Dz := Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ) ^ z)
  set Dw := Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ) ^ w)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  simp only [matCPow]
  calc U * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ) ^ (z + w)) * star U
      = U * (Dz * Dw) * star U := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          have hne : ((hA.1.eigenvalues i : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne'
          simp [Complex.cpow_add _ _ hne]
        · simp [hij]
    _ = (U * Dz * star U) * (U * Dw * star U) := by
        calc U * (Dz * Dw) * star U
            = U * Dz * (star U * U) * Dw * star U := by
              rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * Dz * star U) * (U * Dw * star U) := by simp only [Matrix.mul_assoc]

theorem matCPow_pureImag_isUnitary {A : Matrix ι ι ℂ} (hA : A.PosDef) (t : ℝ) :
    IsUnitary (matCPow A hA ((t : ℂ) * Complex.I)) := by
  have hstar : (matCPow A hA ((t : ℂ) * Complex.I))ᴴ = matCPow A hA ((-(t : ℂ)) * Complex.I) := by
    simp only [matCPow, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      have hpos := hA.eigenvalues_pos i
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.exp_conj]
      congr 1
      rw [map_mul, ← Complex.ofReal_log hpos.le, Complex.conj_ofReal, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp [hij]
  have hzero : matCPow A hA 0 = 1 := by
    simpa [matPow_zero_of_posDef hA] using matCPow_ofReal hA 0
  refine ⟨?_, ?_⟩
  · rw [hstar, ← matCPow_add hA, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, hzero]
  · rw [hstar, ← matCPow_add hA, show -(t : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 by ring, hzero]

theorem matCPow_conj_unitary {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (hA : A.PosDef)
    (hUAU : (U * A * Uᴴ).PosDef) (z : ℂ) :
    matCPow (U * A * Uᴴ) hUAU z = U * matCPow A hA z * Uᴴ := by
  -- Both sides are entire in z and agree on ℝ (via matPow_conj_unitary), or directly via
  -- spectral comparison on the finite spectrum! Even simpler: expand via Lagrange polynomial on ℝ
  -- Wait: for fixed z, define f(x) = x^z on positive reals; interpolate on spectrum!
  classical
  let f : ℝ → ℂ := fun x => if 0 < x then (x : ℂ) ^ z else 0
  let S : Finset ℝ :=
    (Finset.univ.image fun i => hA.1.eigenvalues i) ∪
    (Finset.univ.image fun i => hUAU.1.eigenvalues i)
  let p : Polynomial ℂ := Lagrange.interpolate S ((↑) : ℝ → ℂ) f
  have hp : ∀ x ∈ S, Polynomial.eval (x : ℂ) p = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := ((↑) : ℝ → ℂ)) f
      Complex.ofReal_injective.injOn hx
  have hdiag_eval : ∀ (M : Matrix ι ι ℂ) (hM : M.PosDef),
      (∀ i, hM.1.eigenvalues i ∈ S) →
      matCPow M hM z = Polynomial.aeval M p := by
    intro M hM hMS
    set W := (hM.1.eigenvectorUnitary : Matrix ι ι ℂ)
    have hW1 : W * star W = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    have hW2 : star W * W = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    let ψ : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
      { toFun := fun X => W * X * star W
        map_one' := by simp [hW1]
        map_mul' := fun X Y => by
          calc W * (X * Y) * star W = W * X * (star W * W) * Y * star W := by
                rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (W * X * star W) * (W * Y * star W) := by simp only [Matrix.mul_assoc]
        map_zero' := by simp
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hW1] }
    have hMspec : M = ψ (Matrix.diagonal fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) :=
      (cfc_id' ℝ M hM.1).symm.trans (cfc_eq_conj_diagonal hM.1 id)
    conv_rhs => rw [hMspec, Polynomial.aeval_algHom_apply]
    change W * Matrix.diagonal (fun i => ((hM.1.eigenvalues i : ℝ) : ℂ) ^ z) * star W
      = W * Polynomial.aeval (Matrix.diagonal fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) p * star W
    congr 2
    have hdiag_alg : Polynomial.aeval (Matrix.diagonal fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) p
        = Matrix.diagonal fun i => Polynomial.eval ((hM.1.eigenvalues i : ℝ) : ℂ) p := by
      change Polynomial.aeval ((Matrix.diagonalAlgHom (n := ι) ℂ) fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) p = _
      rw [Polynomial.aeval_algHom_apply]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      simp [Polynomial.aeval_def]
    rw [hdiag_alg]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rw [hp _ (hMS i)]
    simp [f, hM.eigenvalues_pos i]
  rw [hdiag_eval (U * A * Uᴴ) hUAU (fun i =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      hdiag_eval A hA (fun i =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  let φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun X => U * X * Uᴴ
      map_one' := by simp [hU.1]
      map_mul' := fun X Y => by
        calc U * (X * Y) * Uᴴ = U * X * (Uᴴ * U) * Y * Uᴴ := by
              rw [hU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * X * Uᴴ) * (U * Y * Uᴴ) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU.1] }
  exact Polynomial.aeval_algHom_apply φ A p

theorem matCPow_blockDiagCQ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : α → Matrix β β ℂ} (hA : ∀ x, (A x).PosDef) (z : ℂ) :
    matCPow (blockDiagCQ A) (blockDiagCQ_posDef hA) z
      = blockDiagCQ (fun x => matCPow (A x) (hA x) z) := by
  classical
  let hB := blockDiagCQ_posDef hA
  let f : ℝ → ℂ := fun x => if 0 < x then (x : ℂ) ^ z else 0
  let S : Finset ℝ :=
    (Finset.univ.image fun i => hB.1.eigenvalues i) ∪
    (Finset.univ.biUnion fun x : α => Finset.univ.image fun j => (hA x).1.eigenvalues j)
  let p : Polynomial ℂ := Lagrange.interpolate S ((↑) : ℝ → ℂ) f
  have hp : ∀ x ∈ S, Polynomial.eval (x : ℂ) p = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := ((↑) : ℝ → ℂ)) f
      Complex.ofReal_injective.injOn hx
  have hdiag_eval : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (hM : M.PosDef),
      (∀ i, hM.1.eigenvalues i ∈ S) → matCPow M hM z = Polynomial.aeval M p := by
    intro κ _ _ M hM hMS
    set W := (hM.1.eigenvectorUnitary : Matrix κ κ ℂ)
    have hW1 : W * star W = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    have hW2 : star W * W = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    let ψ : Matrix κ κ ℂ →ₐ[ℂ] Matrix κ κ ℂ :=
      { toFun := fun X => W * X * star W
        map_one' := by simp [hW1]
        map_mul' := fun X Y => by
          calc W * (X * Y) * star W = W * X * (star W * W) * Y * star W := by
                rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (W * X * star W) * (W * Y * star W) := by simp only [Matrix.mul_assoc]
        map_zero' := by simp
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hW1] }
    have hMspec : M = ψ (Matrix.diagonal fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) :=
      (cfc_id' ℝ M hM.1).symm.trans (cfc_eq_conj_diagonal hM.1 id)
    conv_rhs => rw [hMspec, Polynomial.aeval_algHom_apply]
    change W * Matrix.diagonal (fun i => ((hM.1.eigenvalues i : ℝ) : ℂ) ^ z) * star W
      = W * Polynomial.aeval (Matrix.diagonal fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) p * star W
    congr 2
    have hdiag_alg : Polynomial.aeval (Matrix.diagonal fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) p
        = Matrix.diagonal fun i => Polynomial.eval ((hM.1.eigenvalues i : ℝ) : ℂ) p := by
      change Polynomial.aeval ((Matrix.diagonalAlgHom (n := κ) ℂ) fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) p = _
      rw [Polynomial.aeval_algHom_apply]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      simp [Polynomial.aeval_def]
    rw [hdiag_alg]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rw [hp _ (hMS i)]
    simp [f, hM.eigenvalues_pos i]
  rw [hdiag_eval (blockDiagCQ A) hB (fun i =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  have hRHS : blockDiagCQ (fun x => matCPow (A x) (hA x) z)
      = blockDiagCQ (fun x => Polynomial.aeval (A x) p) := by
    congr 1; funext x
    exact hdiag_eval (A x) (hA x) (fun j =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_univ x, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
  rw [hRHS]
  let φ : (α → Matrix β β ℂ) →ₐ[ℂ] Matrix (α × β) (α × β) ℂ :=
    { toFun := blockDiagCQ
      map_one' := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
        by_cases hx : x₁ = x₂
        · subst hx; by_cases hb : b₁ = b₂ <;> simp [blockDiagCQ, Matrix.one_apply, hb]
        · simp [blockDiagCQ, hx]
      map_mul' := fun X Y => (blockDiagCQ_mul X Y).symm
      map_zero' := by ext p q; simp [blockDiagCQ]
      map_add' := fun X Y => by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
      commutes' := fun c => by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
        simp only [Algebra.algebraMap_eq_smul_one, blockDiagCQ, Matrix.of_apply,
          Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.one_apply, Prod.mk.injEq]
        by_cases hx : x₁ = x₂
        · subst hx; by_cases hb : b₁ = b₂ <;> simp [hb]
        · simp [hx] }
  change Polynomial.aeval (φ A) p = φ (fun x => Polynomial.aeval (A x) p)
  rw [Polynomial.aeval_algHom_apply]
  congr 1; funext x
  exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : α => Matrix β β ℂ) x) A p).symm

/-- Bessel's inequality for columns of a matrix `W` with `Wᴴ W ≤ 1` (e.g. orthonormal or zero columns):
for any vector `v : ι → ℂ`, `∑ j, ‖∑ i, star (W i j) * v i‖² ≤ ∑ i, ‖v i‖²`. -/
private theorem bessel_sum_le {W : Matrix ι ι ℂ} (hW : ∀ j k : ι,
    (Wᴴ * W) j k = if j = k then (Wᴴ * W) j j else 0)
    (hW1 : ∀ j : ι, (Wᴴ * W) j j = 0 ∨ (Wᴴ * W) j j = 1) (v : ι → ℂ) :
    ∑ j : ι, ‖∑ i : ι, star (W i j) * v i‖ ^ 2 ≤ ∑ i : ι, ‖v i‖ ^ 2 := by
  let c : ι → ℂ := fun j => ∑ i : ι, star (W i j) * v i
  let r : ι → ℂ := fun i => v i - ∑ j : ι, c j * W i j
  have hnorm_r : 0 ≤ ∑ i : ι, ‖r i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hWc : ∀ j : ι, (Wᴴ * W) j j * c j = c j := fun j => by
    rcases hW1 j with h0 | h1
    · have hcol0 : ∀ i : ι, W i j = 0 := fun i => by
        have hsum : ∑ k : ι, ‖W k j‖ ^ 2 = 0 := by
          have hre := congrArg Complex.re h0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
            Complex.zero_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hi : ‖W i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      have hc0 : c j = 0 := Finset.sum_eq_zero fun i _ => by rw [hcol0 i, star_zero, zero_mul]
      rw [hc0, mul_zero]
    · rw [h1, one_mul]
  have hpyth : (∑ i : ι, ((‖r i‖ ^ 2 : ℝ) : ℂ))
      = (∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ)) - (∑ j : ι, ((‖c j‖ ^ 2 : ℝ) : ℂ)) := by
    have hr_exp : ∀ i : ι, ((‖r i‖ ^ 2 : ℝ) : ℂ)
        = ((‖v i‖ ^ 2 : ℝ) : ℂ)
          - (∑ j : ι, star (v i) * (c j * W i j))
          - (∑ j : ι, star (c j * W i j) * v i)
          + (∑ j : ι, ∑ k : ι, star (c j * W i j) * (c k * W i k)) := fun i => by
      set S : ℂ := ∑ j : ι, c j * W i j
      have hr : r i = v i - S := rfl
      rw [hr, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, mul_comm,
        star_sub, sub_mul, mul_sub, mul_sub]
      have hv : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, mul_comm]
      have h1 : star (v i) * S = ∑ j : ι, star (v i) * (c j * W i j) := by
        simp only [S, Finset.mul_sum]
      have h2 : star S * v i = ∑ j : ι, star (c j * W i j) * v i := by
        simp only [S, star_sum, Finset.sum_mul]
      have h3 : star S * S = ∑ j : ι, ∑ k : ι, star (c j * W i j) * (c k * W i k) := by
        simp only [S, star_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hv, h1, h2, h3]
      ring
    simp_rw [hr_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : ι, ∑ j : ι, star (v i) * (c j * W i j))
        = ∑ j : ι, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconj_c : star (c j) = ∑ i : ι, star (v i) * W i j := by
        simp only [c, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => by ring
      calc ∑ i : ι, star (v i) * (c j * W i j)
          = c j * ∑ i : ι, star (v i) * W i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = c j * star (c j) := by rw [← hconj_c]
        _ = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
    have h2 : (∑ i : ι, ∑ j : ι, star (c j * W i j) * v i)
        = ∑ j : ι, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ i : ι, star (c j * W i j) * v i
          = star (c j) * ∑ i : ι, star (W i j) * v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by simp only [star_mul']; ring
        _ = star (c j) * c j := rfl
        _ = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
    have h3 : (∑ i : ι, ∑ j : ι, ∑ k : ι, star (c j * W i j) * (c k * W i k))
        = ∑ j : ι, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ k : ι, (∑ i : ι, star (c j * W i j) * (c k * W i k))
          = star (c j) * c k * (Wᴴ * W) j k := fun k => by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [Matrix.conjTranspose_apply, star_mul']; ring
      simp_rw [hinner]
      rw [Finset.sum_eq_single j]
      · rw [hW j j, ite_eq_left rfl, mul_assoc, mul_comm (c j), hWc j,
          Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
      · intro k _ hk; rw [hW j k, ite_eq_right (Ne.symm hk), mul_zero]
      · simp
    rw [h1, h2, h3]; ring
  have hre := congrArg Complex.re hpyth
  simp only [Complex.sub_re, ← Complex.ofReal_sum, Complex.ofReal_re] at hre
  linarith

/-- **Elementary Schatten-Hölder trace bound (via AM-GM + Bessel + Young, zero SVD!):**
If `Y = U_H * diag(d) * U_Hᴴ * Mᴴ` where `Mᴴ M = U_H * diag(λ) * U_Hᴴ`, and `X : Matrix ι ι ℂ`
has singular values squared `μ = (Xᴴ X).isHermitian.eigenvalues`, then:
1. for `X` unitary (`Xᴴ X = 1`): `‖(Y * X).trace‖ ≤ ∑ i, ‖d i‖ * √(λ i)`,
2. for any `p > 1` with `1/p + 1/p' = 1`:
   `‖(Y * X).trace‖ ≤ (∑ i, (‖d i‖ * √(λ i)) ^ p') ^ (1 / p') * (∑ k, (μ k) ^ (p / 2)) ^ (1 / p)`. -/
private theorem schatten_trace_bilinear_bound (M X : Matrix ι ι ℂ) (d : ι → ℂ) :
    let hH := (M.posSemidef_conjTranspose_mul_self).1
    let hP := (X.posSemidef_conjTranspose_mul_self).1
    let Y := (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal d
      * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Mᴴ
    ∃ w : ι → ι → ℝ,
      (∀ i k, 0 ≤ w i k) ∧
      (∀ i, ∑ k, w i k ≤ 1) ∧
      (∀ k, ∑ i, w i k ≤ 1) ∧
      ‖(Y * X).trace‖ ≤ ∑ i, ∑ k, (‖d i‖ * Real.sqrt (hH.eigenvalues i))
        * Real.sqrt (hP.eigenvalues k) * w i k := by
  intro hH hP Y
  set VH := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set VP := (hP.eigenvectorUnitary : Matrix ι ι ℂ)
  have hH_psd : (Mᴴ * M).PosSemidef := M.posSemidef_conjTranspose_mul_self
  have hP_psd : (Xᴴ * X).PosSemidef := X.posSemidef_conjTranspose_mul_self
  -- Orthonormal (or zero) columns u_i = (√λ_i)⁻¹ M v_i and f_k = (√μ_k)⁻¹ X e_k
  let U_M : Matrix ι ι ℂ := M * VH * Matrix.diagonal (fun i =>
    if hH.eigenvalues i = 0 then 0 else (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))
  let F_X : Matrix ι ι ℂ := X * VP * Matrix.diagonal (fun k =>
    if hP.eigenvalues k = 0 then 0 else (((Real.sqrt (hP.eigenvalues k))⁻¹ : ℝ) : ℂ))
  have hHM_diag : VHᴴ * (Mᴴ * M) * VH = Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    set DH := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))
    have hspec : Mᴴ * M = VH * DH * star VH :=
      (cfc_id' ℝ (Mᴴ * M) hH).symm.trans (cfc_eq_conj_diagonal hH id)
    calc VHᴴ * (Mᴴ * M) * VH
        = star VH * (VH * DH * star VH) * VH := by rw [hspec]; rfl
      _ = (star VH * VH) * DH * (star VH * VH) := by simp only [Matrix.mul_assoc]
      _ = DH := by rw [Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
  have hPX_diag : VPᴴ * (Xᴴ * X) * VP = Matrix.diagonal (fun k => ((hP.eigenvalues k : ℝ) : ℂ)) := by
    set DP := Matrix.diagonal (fun k => ((hP.eigenvalues k : ℝ) : ℂ))
    have hspec : Xᴴ * X = VP * DP * star VP :=
      (cfc_id' ℝ (Xᴴ * X) hP).symm.trans (cfc_eq_conj_diagonal hP id)
    calc VPᴴ * (Xᴴ * X) * VP
        = star VP * (VP * DP * star VP) * VP := by rw [hspec]; rfl
      _ = (star VP * VP) * DP * (star VP * VP) := by simp only [Matrix.mul_assoc]
      _ = DP := by rw [Unitary.coe_star_mul_self hP.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
  have hUM_gram : U_Mᴴ * U_M = Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (0 : ℂ) else 1) := by
    let Dinv := Matrix.diagonal (fun i =>
      if hH.eigenvalues i = 0 then (0 : ℂ) else (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))
    have hDinv_herm : Dinvᴴ = Dinv := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h0 : hH.eigenvalues i = 0 <;> simp [Dinv, h0, Complex.conj_ofReal]
      · simp [Dinv, hij, Ne.symm hij]
    calc U_Mᴴ * U_M
        = Dinvᴴ * (VHᴴ * (Mᴴ * M) * VH) * Dinv := by
          simp only [U_M, Dinv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Dinv := by
          rw [hDinv_herm, hHM_diag]
      _ = Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (0 : ℂ) else 1) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          by_cases h0 : hH.eigenvalues i = 0
          · simp [h0]
          · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm h0)
            simp only [ite_eq_right h0]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have : (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ = 1 := by
              have hs : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
                Real.mul_self_sqrt hpos.le
              field_simp [hs]; linarith
            rw [this, Complex.ofReal_one]
  have hFX_gram : F_Xᴴ * F_X = Matrix.diagonal (fun k => if hP.eigenvalues k = 0 then (0 : ℂ) else 1) := by
    let Dinv := Matrix.diagonal (fun k =>
      if hP.eigenvalues k = 0 then (0 : ℂ) else (((Real.sqrt (hP.eigenvalues k))⁻¹ : ℝ) : ℂ))
    have hDinv_herm : Dinvᴴ = Dinv := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h0 : hP.eigenvalues i = 0 <;> simp [Dinv, h0, Complex.conj_ofReal]
      · simp [Dinv, hij, Ne.symm hij]
    calc F_Xᴴ * F_X
        = Dinvᴴ * (VPᴴ * (Xᴴ * X) * VP) * Dinv := by
          simp only [F_X, Dinv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun k => ((hP.eigenvalues k : ℝ) : ℂ)) * Dinv := by
          rw [hDinv_herm, hPX_diag]
      _ = Matrix.diagonal (fun k => if hP.eigenvalues k = 0 then (0 : ℂ) else 1) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext k
          by_cases h0 : hP.eigenvalues k = 0
          · simp [h0]
          · have hpos : 0 < hP.eigenvalues k := lt_of_le_of_ne (hP_psd.eigenvalues_nonneg k) (Ne.symm h0)
            simp only [ite_eq_right h0]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have : (Real.sqrt (hP.eigenvalues k))⁻¹ * hP.eigenvalues k * (Real.sqrt (hP.eigenvalues k))⁻¹ = 1 := by
              have hs : Real.sqrt (hP.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              have hsq : Real.sqrt (hP.eigenvalues k) * Real.sqrt (hP.eigenvalues k) = hP.eigenvalues k :=
                Real.mul_self_sqrt hpos.le
              field_simp [hs]; linarith
            rw [this, Complex.ofReal_one]
  -- Factor M * VH = U_M * diag(√λ) and X * VP = F_X * diag(√μ)
  have hM_fac : M * VH = U_M * Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) := by
    have hcol0 : ∀ i, hH.eigenvalues i = 0 → ∀ a, (M * VH) a i = 0 := by
      intro i hi0 a
      have hsq0 : ((M * VH)ᴴ * (M * VH)) i i = 0 := by
        have hEq : (M * VH)ᴴ * (M * VH) = VHᴴ * (Mᴴ * M) * VH := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hEq, hHM_diag, Matrix.diagonal_apply_eq, hi0, Complex.ofReal_zero]
      have hsum : ∑ b : ι, ‖(M * VH) b i‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hsq0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.mul_apply]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have ha : ‖(M * VH) a i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hsum a (Finset.mem_univ a)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hRHS : U_M * Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))
        = (M * VH) * Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (0 : ℂ) else 1) := by
      simp only [U_M, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 2; congr 1; funext i
      by_cases h0 : hH.eigenvalues i = 0
      · simp [h0]
      · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm h0)
        have hs : ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
        simp only [ite_eq_right h0, Complex.ofReal_inv, inv_mul_cancel₀ hs]
    rw [hRHS]
    ext a i
    simp only [Matrix.mul_diagonal]
    by_cases h0 : hH.eigenvalues i = 0
    · simp [h0, hcol0 i h0 a]
    · simp [h0]
  have hX_fac : X * VP = F_X * Matrix.diagonal (fun k => ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ)) := by
    have hcol0 : ∀ k, hP.eigenvalues k = 0 → ∀ a, (X * VP) a k = 0 := by
      intro k hk0 a
      have hsq0 : ((X * VP)ᴴ * (X * VP)) k k = 0 := by
        have hEq : (X * VP)ᴴ * (X * VP) = VPᴴ * (Xᴴ * X) * VP := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hEq, hPX_diag, Matrix.diagonal_apply_eq, hk0, Complex.ofReal_zero]
      have hsum : ∑ b : ι, ‖(X * VP) b k‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hsq0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.mul_apply]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have ha : ‖(X * VP) a k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hsum a (Finset.mem_univ a)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hRHS : F_X * Matrix.diagonal (fun k => ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ))
        = (X * VP) * Matrix.diagonal (fun k => if hP.eigenvalues k = 0 then (0 : ℂ) else 1) := by
      simp only [F_X, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 2; congr 1; funext k
      by_cases h0 : hP.eigenvalues k = 0
      · simp [h0]
      · have hpos : 0 < hP.eigenvalues k := lt_of_le_of_ne (hP_psd.eigenvalues_nonneg k) (Ne.symm h0)
        have hs : ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
        simp only [ite_eq_right h0, Complex.ofReal_inv, inv_mul_cancel₀ hs]
    rw [hRHS]
    ext a k
    simp only [Matrix.mul_diagonal]
    by_cases h0 : hP.eigenvalues k = 0
    · simp [h0, hcol0 k h0 a]
    · simp [h0]
  -- Define A = U_Mᴴ * F_X and B = VPᴴ * VH, and w i k = (‖A i k‖² + ‖B k i‖²) / 2
  let A : Matrix ι ι ℂ := U_Mᴴ * F_X
  let B : Matrix ι ι ℂ := VPᴴ * VH
  let w : ι → ι → ℝ := fun i k => (‖A i k‖ ^ 2 + ‖B k i‖ ^ 2) / 2
  -- Compute (Y * X).trace = ∑ i, ∑ k, d i * √λ_i * √μ_k * A i k * B k i
  have htr : (Y * X).trace
      = ∑ i : ι, ∑ k : ι, d i * ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
          * ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ) * A i k * B k i := by
    have hVH : star VH * VH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hVP : VP * star VP = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
    have hM_star : star VH * Mᴴ = Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) * U_Mᴴ := by
      have h := congrArg Matrix.conjTranspose hM_fac
      simp only [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose] at h
      have hdh : Matrix.diagonal (star fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))
          = Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) := by
        congr 1; funext i; simp [Complex.conj_ofReal]
      rw [hdh] at h
      exact h
    have hX_eq : X = F_X * Matrix.diagonal (fun k => ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ)) * VPᴴ := by
      calc X = X * (VP * star VP) := by rw [hVP, Matrix.mul_one]
        _ = (X * VP) * VPᴴ := by simp only [Matrix.mul_assoc]; rfl
        _ = _ := by rw [hX_fac]
    have hcyc : (Y * X).trace
        = (Matrix.diagonal d * Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))
            * A * Matrix.diagonal (fun k => ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ)) * B).trace := by
      calc (Y * X).trace
          = (VH * (Matrix.diagonal d * (star VH * Mᴴ) * X)).trace := by
            simp only [Y, VH, Matrix.mul_assoc]
        _ = (Matrix.diagonal d * (star VH * Mᴴ) * X * VH).trace := Matrix.trace_mul_comm VH _
        _ = _ := by
            congr 1
            conv_lhs => rw [hM_star, hX_eq]
            simp only [A, B, Matrix.mul_assoc]
    rw [hcyc, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro j _ hj; simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
      · simp
    · intro l _ hl; simp [Matrix.diagonal_apply_ne _ hl]
    · simp
  -- Row and column sums of ‖A i k‖² and ‖B k i‖² are ≤ 1 by Bessel
  have hB_unit : IsUnitary B := by
    have hVH1 : VH * star VH = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hVH2 : star VH * VH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hVP1 : VP * star VP = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
    have hVP2 : star VP * VP = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
    refine ⟨?_, ?_⟩
    · simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc VPᴴ * VH * (VHᴴ * VP) = VPᴴ * (VH * star VH) * VP := by simp only [Matrix.mul_assoc]; rfl
        _ = star VP * VP := by rw [hVH1, Matrix.mul_one]; rfl
        _ = 1 := hVP2
    · simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc VHᴴ * VP * (VPᴴ * VH) = VHᴴ * (VP * star VP) * VH := by simp only [Matrix.mul_assoc]; rfl
        _ = star VH * VH := by rw [hVP1, Matrix.mul_one]; rfl
        _ = 1 := hVH2
  have hB_row : ∀ k : ι, ∑ i : ι, ‖B k i‖ ^ 2 = 1 := fun k => by
    have h := congrFun (congrFun hB_unit.1 k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have hc : ∑ i : ι, ((‖B k i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]; refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
    exact_mod_cast hc
  have hB_col : ∀ i : ι, ∑ k : ι, ‖B k i‖ ^ 2 = 1 := fun i => by
    have h := congrFun (congrFun hB_unit.2 i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have hc : ∑ k : ι, ((‖B k i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => by
        rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
    exact_mod_cast hc
  have hA_row : ∀ i : ι, ∑ k : ι, ‖A i k‖ ^ 2 ≤ 1 := fun i => by
    have hbes := bessel_sum_le (W := F_X)
      (fun j k => by rw [hFX_gram]; by_cases h : j = k <;> simp [h])
      (fun j => by rw [hFX_gram]; by_cases h : hP.eigenvalues j = 0 <;> simp [h])
      (fun a => U_M a i)
    have hLHS : ∑ k : ι, ‖A i k‖ ^ 2 = ∑ k : ι, ‖∑ a : ι, star (F_X a k) * U_M a i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconj : star (A i k) = ∑ a : ι, star (F_X a k) * U_M a i := by
        simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [← norm_star, hconj]
    have hRHS : ∑ a : ι, ‖U_M a i‖ ^ 2 ≤ 1 := by
      have h := congrFun (congrFun hUM_gram i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at h
      have hc : ((∑ a : ι, ‖U_M a i‖ ^ 2 : ℝ) : ℂ) = if hH.eigenvalues i = 0 then 0 else 1 := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
      by_cases h0 : hH.eigenvalues i = 0
      · rw [ite_eq_left h0] at hc
        have : ∑ a : ι, ‖U_M a i‖ ^ 2 = 0 := by exact_mod_cast hc
        linarith
      · rw [ite_eq_right h0] at hc
        have : ∑ a : ι, ‖U_M a i‖ ^ 2 = 1 := by exact_mod_cast hc
        linarith
    rw [hLHS]; exact hbes.trans hRHS
  have hA_col : ∀ k : ι, ∑ i : ι, ‖A i k‖ ^ 2 ≤ 1 := fun k => by
    have hbes := bessel_sum_le (W := U_M)
      (fun j l => by rw [hUM_gram]; by_cases h : j = l <;> simp [h])
      (fun j => by rw [hUM_gram]; by_cases h : hH.eigenvalues j = 0 <;> simp [h])
      (fun a => F_X a k)
    have hLHS : ∑ i : ι, ‖A i k‖ ^ 2 = ∑ i : ι, ‖∑ a : ι, star (U_M a i) * F_X a k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hRHS : ∑ a : ι, ‖F_X a k‖ ^ 2 ≤ 1 := by
      have h := congrFun (congrFun hFX_gram k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at h
      have hc : ((∑ a : ι, ‖F_X a k‖ ^ 2 : ℝ) : ℂ) = if hP.eigenvalues k = 0 then 0 else 1 := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
      by_cases h0 : hP.eigenvalues k = 0
      · rw [ite_eq_left h0] at hc
        have : ∑ a : ι, ‖F_X a k‖ ^ 2 = 0 := by exact_mod_cast hc
        linarith
      · rw [ite_eq_right h0] at hc
        have : ∑ a : ι, ‖F_X a k‖ ^ 2 = 1 := by exact_mod_cast hc
        linarith
    rw [hLHS]; exact hbes.trans hRHS
  refine ⟨w, fun i k => by positivity, ?_, ?_, ?_⟩
  · intro i
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, hB_col i]
    linarith [hA_row i]
  · intro k
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, hB_row k]
    linarith [hA_col k]
  · rw [htr]
    calc ‖∑ i : ι, ∑ k : ι, d i * ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
            * ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ) * A i k * B k i‖
        ≤ ∑ i : ι, ∑ k : ι, ‖d i * ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
            * ((Real.sqrt (hP.eigenvalues k) : ℝ) : ℂ) * A i k * B k i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : ι, ∑ k : ι, (‖d i‖ * Real.sqrt (hH.eigenvalues i))
            * Real.sqrt (hP.eigenvalues k) * w i k := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), w]
          have hamgm : ‖A i k‖ * ‖B k i‖ ≤ (‖A i k‖ ^ 2 + ‖B k i‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖A i k‖ - ‖B k i‖)]
          have hnn : 0 ≤ ‖d i‖ * Real.sqrt (hH.eigenvalues i) * Real.sqrt (hP.eigenvalues k) := by
            positivity
          calc ‖d i‖ * Real.sqrt (hH.eigenvalues i) * Real.sqrt (hP.eigenvalues k) * ‖A i k‖ * ‖B k i‖
              = (‖d i‖ * Real.sqrt (hH.eigenvalues i) * Real.sqrt (hP.eigenvalues k)) * (‖A i k‖ * ‖B k i‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hamgm hnn

/-- **Hadamard Three-Lines Master ALT Interpolation:**
For `A, B, C : Matrix ι ι ℂ` positive definite, `1 < p`, `θ ∈ (0, 1]`, and `R_bound ≥ 0`:
if `∑ k, λ_k(M(1 + it)ᴴ M(1 + it))^{p/2} ≤ R_bound` for all `t : ℝ` where
`M(z) = A^{z/p} B^{z/p} C^{z/p}`, then `∑ k, λ_k(M(θ)ᴴ M(θ))^{p/(2θ)} ≤ R_bound`. -/
theorem hadamard_three_matrix_alt {A B C : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    {p θ R_bound : ℝ} (hp : 1 < p) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hR_nn : 0 ≤ R_bound)
    (hbound : ∀ t : ℝ,
      let M : Matrix ι ι ℂ :=
        matCPow A hA ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
          * matCPow B hB ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
          * matCPow C hC ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
      ∑ k : ι, ((M.posSemidef_conjTranspose_mul_self).1.eigenvalues k) ^ (p / 2) ≤ R_bound) :
    let Mθ : Matrix ι ι ℂ :=
      matPow A (θ / p) * matPow B (θ / p) * matPow C (θ / p)
    ∑ k : ι, ((Mθ.posSemidef_conjTranspose_mul_self).1.eigenvalues k) ^ (p / (2 * θ)) ≤ R_bound := by
  intro Mθ
  set q : ℝ := p / θ
  have hp_pos : 0 < p := by linarith
  have hq_ge : p ≤ q := (le_div_iff₀ hθ0).mpr (by nlinarith)
  have hq_pos : 0 < q := by linarith
  set hH := (Mθ.posSemidef_conjTranspose_mul_self).1
  have hH_psd : (Mθᴴ * Mθ).PosSemidef := Mθ.posSemidef_conjTranspose_mul_self
  set S : ℝ := ∑ k : ι, (hH.eigenvalues k) ^ (q / 2)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ =>
    Real.rpow_nonneg (hH_psd.eigenvalues_nonneg k) _
  have hq2 : p / (2 * θ) = q / 2 := by simp only [q]; ring
  rw [hq2]
  by_cases hS0 : S = 0
  · linarith
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  -- Holomorphic matrix family M(z) and dual Y(z)
  let M : ℂ → Matrix ι ι ℂ := fun z =>
    matCPow A hA (z / (p : ℂ)) * matCPow B hB (z / (p : ℂ)) * matCPow C hC (z / (p : ℂ))
  let d : ℂ → ι → ℂ := fun z i =>
    if hH.eigenvalues i = 0 then 0
    else ((hH.eigenvalues i : ℝ) : ℂ) ^ (((q : ℂ) * (1 - z / (p : ℂ)) - 1) / 2)
  let Y : ℂ → Matrix ι ι ℂ := fun z =>
    (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (d z)
      * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Mθᴴ
  let f : ℂ → ℂ := fun z => (Y z * M z).trace
  -- 1. Value at z = θ: f(θ) = S
  have hMθ_eq : M (θ : ℂ) = Mθ := by
    simp only [M, Mθ, ← Complex.ofReal_div, matCPow_ofReal]
  have hfθ : f (θ : ℂ) = (S : ℂ) := by
    simp only [f, Y, hMθ_eq]
    have hcyc : ((hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (d (θ : ℂ))
          * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Mθᴴ * Mθ).trace
        = (Matrix.diagonal (d (θ : ℂ))
            * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))).trace := by
      set VH := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
      have hspec := (cfc_id' ℝ (Mθᴴ * Mθ) hH).symm.trans (cfc_eq_conj_diagonal hH id)
      calc (VH * Matrix.diagonal (d (θ : ℂ)) * star VH * Mθᴴ * Mθ).trace
          = (VH * (Matrix.diagonal (d (θ : ℂ)) * star VH * (Mθᴴ * Mθ))).trace := by
            congr 1; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (d (θ : ℂ)) * (star VH * (Mθᴴ * Mθ) * VH)).trace := by
            rw [Matrix.trace_mul_comm VH]; congr 1; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (d (θ : ℂ)) * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))).trace := by
            congr 2
            set Dθ := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))
            have hspec' : Mθᴴ * Mθ = VH * Dθ * star VH := hspec
            calc star VH * (Mθᴴ * Mθ) * VH
                = star VH * (VH * Dθ * star VH) * VH := by rw [hspec']
              _ = (star VH * VH) * Dθ * (star VH * VH) := by simp only [Matrix.mul_assoc]
              _ = Dθ := by rw [Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
    rw [hcyc, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : hH.eigenvalues i = 0
    · have hq2_pos : q / 2 ≠ 0 := by positivity
      simp [d, h0, Real.zero_rpow hq2_pos]
    · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm h0)
      have hexp : (((q : ℂ) * (1 - (θ : ℂ) / (p : ℂ)) - 1) / 2) = (((q / 2 - 1 : ℝ) : ℂ)) := by
        have hqθ : q * (1 - θ / p) - 1 = q - 2 := by simp only [q]; field_simp [hp_pos.ne', hθ0.ne']; ring
        have : ((q : ℂ) * (1 - (θ : ℂ) / (p : ℂ)) - 1) / 2
            = (((q * (1 - θ / p) - 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, hqθ]; push_cast; ring
      simp only [d, ite_eq_right h0, hexp, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_mul]
      refine congrArg ((↑) : ℝ → ℂ) ?_
      rw [← Real.rpow_add_one hpos.ne']
      congr 1; ring
  -- 2. Bound on Re z = 0: ‖f(it)‖ ≤ S
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ S := by
    intro z hz
    have hz_re : z.re = 0 := hz
    set t := z.im
    have hz_eq : z = (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_re, t]
    have hM_unit : IsUnitary (M z) := by
      have hdiv : z / (p : ℂ) = ((t / p : ℝ) : ℂ) * Complex.I := by
        rw [hz_eq]; push_cast; ring
      simp only [M, hdiv]
      set UA := matCPow A hA (((t / p : ℝ) : ℂ) * Complex.I)
      set UB := matCPow B hB (((t / p : ℝ) : ℂ) * Complex.I)
      set UC := matCPow C hC (((t / p : ℝ) : ℂ) * Complex.I)
      have hAu : IsUnitary UA := matCPow_pureImag_isUnitary hA (t / p)
      have hBu : IsUnitary UB := matCPow_pureImag_isUnitary hB (t / p)
      have hCu : IsUnitary UC := matCPow_pureImag_isUnitary hC (t / p)
      refine ⟨?_, ?_⟩
      · simp only [Matrix.conjTranspose_mul]
        calc UA * UB * UC * (UCᴴ * (UBᴴ * UAᴴ))
            = UA * UB * (UC * UCᴴ) * UBᴴ * UAᴴ := by simp only [Matrix.mul_assoc]
          _ = UA * (UB * UBᴴ) * UAᴴ := by rw [hCu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hBu.1, Matrix.mul_one, hAu.1]
      · simp only [Matrix.conjTranspose_mul]
        calc UCᴴ * (UBᴴ * UAᴴ) * (UA * UB * UC)
            = UCᴴ * UBᴴ * (UAᴴ * UA) * UB * UC := by simp only [Matrix.mul_assoc]
          _ = UCᴴ * (UBᴴ * UB) * UC := by rw [hAu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hBu.2, Matrix.mul_one, hCu.2]
    obtain ⟨w, hw_nn, hw_row, _, htr_le⟩ := schatten_trace_bilinear_bound Mθ (M z) (d z)
    have hP_eig : ∀ k : ι, ((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k = 1 := fun k => by
      have h1 : (M z)ᴴ * M z = 1 := hM_unit.2
      have hmem := ((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues_mem_spectrum_real k
      have hspec_eq : spectrum ℝ ((M z)ᴴ * M z) = spectrum ℝ (1 : Matrix ι ι ℂ) :=
        congrArg (spectrum ℝ) h1
      rw [hspec_eq] at hmem
      have hne : Nonempty ι := ⟨k⟩
      have hspec1 : spectrum ℝ (1 : Matrix ι ι ℂ) = {1} := by
        have hdiag : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) := by
          simp [Matrix.diagonal_one]
        rw [hdiag, spectrum_real_diagonal_ofReal]
        ext x; simp
      rw [hspec1] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hnorm_d : ∀ i : ι, ‖d z i‖ * Real.sqrt (hH.eigenvalues i) = (hH.eigenvalues i) ^ (q / 2) := fun i => by
      by_cases h0 : hH.eigenvalues i = 0
      · have hq2_pos : q / 2 ≠ 0 := by positivity
        simp [d, h0, Real.zero_rpow hq2_pos]
      · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm h0)
        simp only [d, ite_eq_right h0]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (((q : ℂ) * (1 - z / (p : ℂ)) - 1) / 2).re = (q - 1) / 2 := by
          rw [hz_eq]
          simp [Complex.div_ofNat, Complex.div_re, Complex.mul_re, Complex.mul_im]
        rw [hre, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
        congr 1; ring
    calc ‖f z‖
        ≤ ∑ i : ι, ∑ k : ι, (‖d z i‖ * Real.sqrt (hH.eigenvalues i))
            * Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) * w i k := htr_le
      _ = ∑ i : ι, (hH.eigenvalues i) ^ (q / 2) * ∑ k : ι, w i k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [hP_eig k, Real.sqrt_one, mul_one, hnorm_d i]
      _ ≤ ∑ i : ι, (hH.eigenvalues i) ^ (q / 2) * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw_row i)
            (Real.rpow_nonneg (hH_psd.eigenvalues_nonneg i) _)
      _ = S := by simp [S]
  -- 3. Bound on Re z = 1: ‖f(1 + it)‖ ≤ S ^ (1 - 1/p) * R_bound ^ (1/p)
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)},
      ‖f z‖ ≤ S ^ (1 - 1 / p) * R_bound ^ (1 / p) := by
    intro z hz
    have hz_re : z.re = 1 := hz
    set t := z.im
    have hz_eq : z = 1 + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_re, t]
    obtain ⟨w, hw_nn, hw_row, hw_col, htr_le⟩ := schatten_trace_bilinear_bound Mθ (M z) (d z)
    set p' : ℝ := p / (p - 1)
    have hp'_pos : 0 < p' := div_pos hp_pos (by linarith)
    have hconj : p.HolderConjugate p' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp, ?_⟩
      simp only [p']; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]; ring
    have hnorm_d : ∀ i : ι,
        (‖d z i‖ * Real.sqrt (hH.eigenvalues i)) ^ p' = (hH.eigenvalues i) ^ (q / 2) := fun i => by
      by_cases h0 : hH.eigenvalues i = 0
      · have hq2_pos : q / 2 ≠ 0 := by positivity
        simp [d, h0, Real.zero_rpow hp'_pos.ne', Real.zero_rpow hq2_pos]
      · have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm h0)
        simp only [d, ite_eq_right h0]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (((q : ℂ) * (1 - z / (p : ℂ)) - 1) / 2).re = (q * (1 - 1 / p) - 1) / 2 := by
          rw [hz_eq]
          simp only [Complex.div_ofNat, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, Complex.div_re,
            Complex.add_re, Complex.I_re, mul_zero, add_zero, Complex.normSq_ofReal,
            Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_im, mul_one]
          field_simp [hp_pos.ne']; ring
        rw [hre, Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_mul hpos.le]
        congr 1
        simp only [p']; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]; ring
    have hX_sum : ∑ k : ι, (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) ^ (p / 2)
        ≤ R_bound := by
      have hMz : M z = matCPow A hA ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
          * matCPow B hB ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
          * matCPow C hC ((1 + (t : ℂ) * Complex.I) / (p : ℂ)) := by simp only [M, hz_eq]
      simpa only [hMz] using hbound t
    -- Apply Young's inequality with scaling: if R_bound = 0, every eigenvalue is 0 so f(z) = 0
    by_cases hR0 : R_bound = 0
    · have hmu0 : ∀ k : ι, ((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k = 0 := fun k => by
        have hsum0 : ∑ j : ι, (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues j) ^ (p / 2) = 0 :=
          le_antisymm (hR0 ▸ hX_sum) (Finset.sum_nonneg fun j _ =>
            Real.rpow_nonneg ((M z).posSemidef_conjTranspose_mul_self.eigenvalues_nonneg j) _)
        have hk0 : (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) ^ (p / 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            Real.rpow_nonneg ((M z).posSemidef_conjTranspose_mul_self.eigenvalues_nonneg j) _).mp
            hsum0 k (Finset.mem_univ k)
        have hnn := (M z).posSemidef_conjTranspose_mul_self.eigenvalues_nonneg k
        by_contra hne
        have hpos := lt_of_le_of_ne hnn (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (p / 2)).ne' hk0
      have hzero : ‖f z‖ ≤ 0 := by
        calc ‖f z‖ ≤ ∑ i : ι, ∑ k : ι, (‖d z i‖ * Real.sqrt (hH.eigenvalues i))
              * Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) * w i k := htr_le
          _ = 0 := by simp [hmu0]
      rw [hR0, Real.zero_rpow (by positivity), mul_zero]
      exact hzero
    · have hR_pos : 0 < R_bound := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      set αs : ℝ := S ^ (1 / p')
      set βs : ℝ := R_bound ^ (1 / p)
      have hα_pos : 0 < αs := Real.rpow_pos_of_pos hS_pos _
      have hβ_pos : 0 < βs := Real.rpow_pos_of_pos hR_pos _
      have hαβ : αs * βs = S ^ (1 - 1 / p) * R_bound ^ (1 / p) := by
        simp only [αs, βs]; congr 2; simp only [p']; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]
      rw [← hαβ]
      have hscaled : ‖f z‖ / (αs * βs) ≤ 1 := by
        rw [div_le_one (mul_pos hα_pos hβ_pos)]
        have hsum_young : ∑ i : ι, ∑ k : ι,
            ((‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs)
              * (Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs) * w i k
            ≤ 1 := by
          calc ∑ i : ι, ∑ k : ι,
                ((‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs)
                  * (Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs) * w i k
              ≤ ∑ i : ι, ∑ k : ι,
                ((((‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs) ^ p' / p')
                  + ((Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs) ^ p / p)) * w i k := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
                refine mul_le_mul_of_nonneg_right ?_ (hw_nn i k)
                have hy := Real.young_inequality_of_nonneg (a := (‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs)
                  (b := Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs)
                  (by positivity) (by positivity) hconj.symm
                exact hy
            _ = (∑ i : ι, ((‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs) ^ p' / p' * ∑ k : ι, w i k)
                + (∑ k : ι, (Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs) ^ p / p
                    * ∑ i : ι, w i k) := by
                simp_rw [add_mul, Finset.sum_add_distrib]
                congr 1
                · refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
            _ ≤ (∑ i : ι, ((‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs) ^ p' / p')
                + (∑ k : ι, (Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs) ^ p / p) := by
                gcongr
                · exact mul_le_of_le_one_right (by positivity) (hw_row _)
                · exact mul_le_of_le_one_right (by positivity) (hw_col _)
            _ ≤ 1 / p' + 1 / p := by
                gcongr
                · have hαp : αs ^ p' = S := by
                    simp only [αs, ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp'_pos.ne', Real.rpow_one]
                  have hEq : ∑ i : ι, ((‖d z i‖ * Real.sqrt (hH.eigenvalues i)) / αs) ^ p' / p'
                      = (∑ i : ι, (‖d z i‖ * Real.sqrt (hH.eigenvalues i)) ^ p') / (αs ^ p' * p') := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Real.div_rpow (by positivity) hα_pos.le, div_div]
                  rw [hEq, hαp]
                  simp_rw [hnorm_d]
                  change S / (S * p') ≤ 1 / p'
                  rw [show S / (S * p') = 1 / p' by field_simp [hS_pos.ne', hp'_pos.ne']]
                · have hβp : βs ^ p = R_bound := by
                    simp only [βs, ← Real.rpow_mul hR_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
                  have hEq : ∑ k : ι,
                        (Real.sqrt (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) / βs) ^ p / p
                      = (∑ k : ι, (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) ^ (p / 2))
                          / (βs ^ p * p) := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have hnn := (M z).posSemidef_conjTranspose_mul_self.eigenvalues_nonneg k
                    rw [Real.div_rpow (by positivity) hβ_pos.le, div_div,
                      Real.sqrt_eq_rpow, ← Real.rpow_mul hnn,
                      show (1 / 2 : ℝ) * p = p / 2 by ring]
                  rw [hEq, hβp]
                  calc (∑ k : ι, (((M z).posSemidef_conjTranspose_mul_self).1.eigenvalues k) ^ (p / 2))
                          / (R_bound * p)
                      ≤ R_bound / (R_bound * p) := div_le_div_of_nonneg_right hX_sum (by positivity)
                    _ = 1 / p := by field_simp [hR_pos.ne', hp_pos.ne']
            _ = 1 := by simpa only [one_div, add_comm] using hconj.inv_add_inv_eq_one
        have hmul := mul_le_mul_of_nonneg_left hsum_young (mul_pos hα_pos hβ_pos).le
        rw [mul_one] at hmul
        refine htr_le.trans (le_trans (le_of_eq ?_) hmul)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hα_pos.ne', hβ_pos.ne']
      exact (div_le_one (mul_pos hα_pos hβ_pos)).mp hscaled
  -- 4. Differentiability and boundedness of f on the closed strip Re z ∈ [0, 1]
  have hcpow_diff : ∀ (r : ℝ), 0 < r → ∀ (a b : ℂ),
      Differentiable ℂ (fun z : ℂ => ((r : ℂ) ^ (a * z + b))) := fun r hr a b => by
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have heq : (fun z : ℂ => (r : ℂ) ^ (a * z + b))
        = fun z : ℂ => Complex.exp (Complex.log (r : ℂ) * (a * z + b)) := by
      funext z; rw [Complex.cpow_def_of_ne_zero hne]
    rw [heq]
    exact Complex.differentiable_exp.comp
      ((differentiable_const _).mul (((differentiable_const a).mul differentiable_id).add (differentiable_const b)))
  have hmatCPow_diff : ∀ (P : Matrix ι ι ℂ) (hP : P.PosDef) (c : ℂ) (i j : ι),
      Differentiable ℂ (fun z : ℂ => matCPow P hP (c * z) i j) := fun P hP c i j => by
    simp only [matCPow, Matrix.mul_apply]
    refine Differentiable.fun_sum fun k _ =>
      (Differentiable.fun_sum fun l _ => ?_).mul (differentiable_const _)
    by_cases hkl : l = k
    · subst hkl
      simp only [Matrix.diagonal_apply_eq]
      exact (differentiable_const _).mul
        (by simpa [add_zero] using hcpow_diff (hP.1.eigenvalues l) (hP.eigenvalues_pos l) c 0)
    · simp [Matrix.diagonal_apply_ne _ hkl]
  have hf_diff : Differentiable ℂ f := by
    have hY_diff : ∀ i j : ι, Differentiable ℂ (fun z : ℂ => Y z i j) := fun i j => by
      simp only [Y, Matrix.mul_apply]
      refine Differentiable.fun_sum fun a _ =>
        (Differentiable.fun_sum fun b _ =>
          (Differentiable.fun_sum fun c _ => ?_).mul (differentiable_const _)).mul
          (differentiable_const _)
      by_cases hcb : c = b
      · subst hcb
        simp only [Matrix.diagonal_apply_eq, d]
        by_cases h0 : hH.eigenvalues c = 0
        · simp [h0]
        · have hpos : 0 < hH.eigenvalues c := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg c) (Ne.symm h0)
          simp only [ite_eq_right h0]
          have hlin : ∀ z : ℂ, ((q : ℂ) * (1 - z / (p : ℂ)) - 1) / 2
              = (-(q : ℂ) / (2 * (p : ℂ))) * z + (((q : ℂ) - 1) / 2) := fun z => by ring
          simp_rw [hlin]
          exact (differentiable_const _).mul (hcpow_diff _ hpos _ _)
      · simp [Matrix.diagonal_apply_ne _ hcb]
    have hM_diff : ∀ i j : ι, Differentiable ℂ (fun z : ℂ => M z i j) := fun i j => by
      simp only [M, Matrix.mul_apply, div_eq_inv_mul]
      refine Differentiable.fun_sum fun a _ =>
        (Differentiable.fun_sum fun b _ =>
          (hmatCPow_diff A hA (p : ℂ)⁻¹ i b).mul (hmatCPow_diff B hB (p : ℂ)⁻¹ b a)).mul
          (hmatCPow_diff C hC (p : ℂ)⁻¹ a j)
    simp only [f, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
      (hY_diff i j).mul (hM_diff j i)
  have hf_bdd : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hmat_bdd : ∀ (P : Matrix ι ι ℂ) (hP : P.PosDef) (i j : ι),
        ∃ K : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
          ‖matCPow P hP (z / (p : ℂ)) i j‖ ≤ K := fun P hP i j => by
      let K : ℝ := ∑ k : ι, ‖(hP.1.eigenvectorUnitary : Matrix ι ι ℂ) i k‖
        * max ((hP.1.eigenvalues k) ^ (0 : ℝ)) ((hP.1.eigenvalues k) ^ (1 / p))
        * ‖star (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) k j‖
      refine ⟨K, fun z hz => ?_⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      simp only [matCPow, Matrix.mul_apply]
      calc ‖∑ k : ι, (∑ l : ι, (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) i l
              * Matrix.diagonal (fun m => ((hP.1.eigenvalues m : ℝ) : ℂ) ^ (z / (p : ℂ))) l k)
              * star (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) k j‖
          = ‖∑ k : ι, (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) i k
              * (((hP.1.eigenvalues k : ℝ) : ℂ) ^ (z / (p : ℂ)))
              * star (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) k j‖ := by
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hl; simp [Matrix.diagonal_apply_ne _ hl]
            · simp
        _ ≤ ∑ k : ι, ‖(hP.1.eigenvectorUnitary : Matrix ι ι ℂ) i k
              * (((hP.1.eigenvalues k : ℝ) : ℂ) ^ (z / (p : ℂ)))
              * star (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) k j‖ := norm_sum_le _ _
        _ ≤ K := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hpos := hP.eigenvalues_pos k
            simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
            have hre : (z / (p : ℂ)).re = z.re / p := by
              rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
            rw [hre]
            have hbd : (hP.1.eigenvalues k) ^ (z.re / p)
                ≤ max ((hP.1.eigenvalues k) ^ (0 : ℝ)) ((hP.1.eigenvalues k) ^ (1 / p)) := by
              rcases le_total 1 (hP.1.eigenvalues k) with hge | hle
              · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge
                  (div_le_div_of_nonneg_right hz1 hp_pos.le)) (le_max_right _ _)
              · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hpos hle
                  (div_nonneg hz0 hp_pos.le)) (le_max_left _ _)
            gcongr
    have hY_bdd : ∀ i j : ι, ∃ K : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
        ‖Y z i j‖ ≤ K := fun i j => by
      let K : ℝ := ∑ a : ι, ∑ b : ι,
        ‖(hH.eigenvectorUnitary : Matrix ι ι ℂ) i b‖
          * (if hH.eigenvalues b = 0 then 0
             else max ((hH.eigenvalues b) ^ ((q * (1 - 1 / p) - 1) / 2))
                      ((hH.eigenvalues b) ^ ((q - 1) / 2)))
          * ‖star (hH.eigenvectorUnitary : Matrix ι ι ℂ) b a‖ * ‖Mθᴴ a j‖
      refine ⟨K, fun z hz => ?_⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      simp only [Y, Matrix.mul_apply]
      calc ‖∑ a : ι, (∑ b : ι, (∑ c : ι, (hH.eigenvectorUnitary : Matrix ι ι ℂ) i c
              * Matrix.diagonal (d z) c b) * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) b a)
              * Mθᴴ a j‖
          = ‖∑ a : ι, ∑ b : ι, (hH.eigenvectorUnitary : Matrix ι ι ℂ) i b
              * d z b * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) b a * Mθᴴ a j‖ := by
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro c _ hc; simp [Matrix.diagonal_apply_ne _ hc]
            · simp
        _ ≤ ∑ a : ι, ∑ b : ι, ‖(hH.eigenvectorUnitary : Matrix ι ι ℂ) i b
              * d z b * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) b a * Mθᴴ a j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ ≤ K := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            simp only [norm_mul]
            by_cases h0 : hH.eigenvalues b = 0
            · simp [d, h0]
            · have hpos : 0 < hH.eigenvalues b := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg b) (Ne.symm h0)
              simp only [d, ite_eq_right h0, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
              have hre : (((q : ℂ) * (1 - z / (p : ℂ)) - 1) / 2).re = (q * (1 - z.re / p) - 1) / 2 := by
                have hzdiv : (z / (p : ℂ)).re = z.re / p := by
                  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
                simp only [Complex.div_ofNat, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, hzdiv]
              rw [hre]
              have hexp_lo : (q * (1 - 1 / p) - 1) / 2 ≤ (q * (1 - z.re / p) - 1) / 2 := by
                have : z.re / p ≤ 1 / p := div_le_div_of_nonneg_right hz1 hp_pos.le
                nlinarith
              have hexp_hi : (q * (1 - z.re / p) - 1) / 2 ≤ (q - 1) / 2 := by
                have : 0 ≤ z.re / p := div_nonneg hz0 hp_pos.le
                nlinarith
              have hbd : (hH.eigenvalues b) ^ ((q * (1 - z.re / p) - 1) / 2)
                  ≤ max ((hH.eigenvalues b) ^ ((q * (1 - 1 / p) - 1) / 2))
                        ((hH.eigenvalues b) ^ ((q - 1) / 2)) := by
                rcases le_total 1 (hH.eigenvalues b) with hge | hle
                · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge hexp_hi) (le_max_right _ _)
                · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hpos hle hexp_lo) (le_max_left _ _)
              gcongr
    choose KA hKA using hmat_bdd A hA
    choose KB hKB using hmat_bdd B hB
    choose KC hKC using hmat_bdd C hC
    choose KY hKY using hY_bdd
    let Ktot : ℝ := ∑ i : ι, ∑ j : ι, max (KY i j) 0 *
      ∑ a : ι, ∑ b : ι, max (KA j b) 0 * max (KB b a) 0 * max (KC a i) 0
    refine ⟨Ktot, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖f z‖ ≤ Ktot
    simp only [f, M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc ‖∑ i : ι, ∑ j : ι, Y z i j * ∑ a : ι, (∑ b : ι, matCPow A hA (z / ↑p) j b
            * matCPow B hB (z / ↑p) b a) * matCPow C hC (z / ↑p) a i‖
        ≤ ∑ i : ι, ∑ j : ι, ‖Y z i j‖ * ∑ a : ι, ∑ b : ι,
            ‖matCPow A hA (z / ↑p) j b‖ * ‖matCPow B hB (z / ↑p) b a‖ * ‖matCPow C hC (z / ↑p) a i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [norm_mul, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [norm_mul]
      _ ≤ Ktot := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : ‖Y z i j‖ ≤ max (KY i j) 0 := (hKY i j z hz).trans (le_max_left _ _)
          have h2 : ∑ a : ι, ∑ b : ι, ‖matCPow A hA (z / ↑p) j b‖ * ‖matCPow B hB (z / ↑p) b a‖
                * ‖matCPow C hC (z / ↑p) a i‖
              ≤ ∑ a : ι, ∑ b : ι, max (KA j b) 0 * max (KB b a) 0 * max (KC a i) 0 := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have ha : ‖matCPow A hA (z / ↑p) j b‖ ≤ max (KA j b) 0 :=
              (hKA j b z hz).trans (le_max_left _ _)
            have hb : ‖matCPow B hB (z / ↑p) b a‖ ≤ max (KB b a) 0 :=
              (hKB b a z hz).trans (le_max_left _ _)
            have hc : ‖matCPow C hC (z / ↑p) a i‖ ≤ max (KC a i) 0 :=
              (hKC a i z hz).trans (le_max_left _ _)
            exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (le_max_right _ _)) hc
              (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity)
            (le_max_right _ _)
  -- 5. Apply Hadamard Three-Lines Theorem at z = θ
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f
    (z := (θ : ℂ)) (a := S) (b := S ^ (1 - 1 / p) * R_bound ^ (1 / p))
    ⟨by simpa using hθ0.le, by simpa using hθ1⟩
    hf_diff.diffContOnCl hf_bdd hleft hright
  rw [hfθ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos, Complex.ofReal_re] at hhad
  have hpow : S ≤ S ^ (1 - θ / p) * R_bound ^ (θ / p) := by
    calc S ≤ S ^ (1 - θ) * (S ^ (1 - 1 / p) * R_bound ^ (1 / p)) ^ θ := hhad
      _ = S ^ (1 - θ) * ((S ^ (1 - 1 / p)) ^ θ * (R_bound ^ (1 / p)) ^ θ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg hR_nn _)]
      _ = (S ^ (1 - θ) * S ^ ((1 - 1 / p) * θ)) * R_bound ^ ((1 / p) * θ) := by
          rw [← Real.rpow_mul hS_pos.le, ← Real.rpow_mul hR_nn]; ring
      _ = S ^ (1 - θ / p) * R_bound ^ (θ / p) := by
          rw [← Real.rpow_add hS_pos]
          congr 2 <;> ring
  have hdiv : S ^ (θ / p) ≤ R_bound ^ (θ / p) := by
    have hS1 : 0 < S ^ (1 - θ / p) := Real.rpow_pos_of_pos hS_pos _
    have hmul : S ^ (1 - θ / p) * S ^ (θ / p) ≤ S ^ (1 - θ / p) * R_bound ^ (θ / p) := by
      rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
      exact hpow
    exact le_of_mul_le_mul_left hmul hS1
  have hθp_pos : 0 < θ / p := div_pos hθ0 hp_pos
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hdiv (div_pos hp_pos hθ0).le
  rw [← Real.rpow_mul hS_pos.le, ← Real.rpow_mul hR_nn,
    show (θ / p) * (p / θ) = 1 by field_simp [hp_pos.ne', hθ0.ne'],
    Real.rpow_one, Real.rpow_one] at hrpow
  exact hrpow

section TrotterLinfty

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linfty_opNormOneClass

private lemma matExp_eq_exp_linfty [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    matExp H = NormedSpace.exp H := by
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  set D := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))
  have hHspec : H = U * D * star U :=
    (cfc_id' ℝ H hH).symm.trans (cfc_eq_conj_diagonal hH id)
  have hpow : ∀ n : ℕ, (U * D * star U) ^ n = U * D ^ n * star U := fun n => by
    induction n with
    | zero => simp [hU1]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      calc U * D ^ n * star U * (U * D * star U)
          = U * D ^ n * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ n * D) * star U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hD_exp : NormedSpace.exp D = Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) := by
    have hexpD : NormedSpace.exp D = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • D ^ n :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ)) D
    have htsum_entry : ∀ i j : ι,
        (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • D ^ n) i j
          = ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • D ^ n) i j := fun i j => by
      let evalij : Matrix ι ι ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => M i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact evalij.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D)
    rw [hexpD]
    ext i j
    rw [htsum_entry i j]
    by_cases hij : i = j
    · subst hij
      have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • D ^ n) i i
          = (n.factorial : ℂ)⁻¹ • ((hH.eigenvalues i : ℝ) : ℂ) ^ n := fun n => by
        simp [D, Matrix.diagonal_pow]
      simp_rw [hterm]
      have hcexp := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ)) ((hH.eigenvalues i : ℝ) : ℂ)
      rw [← hcexp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Matrix.diagonal_apply_eq]
    · have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • D ^ n) i j = 0 := fun n => by
        simp [D, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij]
      simp [hterm, Matrix.diagonal_apply_ne _ hij]
  have hconj_exp : NormedSpace.exp (U * D * star U) = U * NormedSpace.exp D * star U := by
    have hexp1 : NormedSpace.exp (U * D * star U) = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (U * D * star U) ^ n :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ)) (U * D * star U)
    have hexp2 : NormedSpace.exp D = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • D ^ n :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ)) D
    rw [hexp1, hexp2]
    simp_rw [hpow]
    let conjL : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => U * M * star U
          map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M => by simp }
    have hmap := conjL.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D)
    simpa [conjL, Matrix.mul_smul, Matrix.smul_mul] using hmap.symm
  calc matExp H = U * Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) * star U :=
        matExp_eq_conj_diagonal hH
    _ = U * NormedSpace.exp D * star U := by rw [hD_exp]
    _ = NormedSpace.exp (U * D * star U) := hconj_exp.symm
    _ = NormedSpace.exp H := by rw [← hHspec]

private lemma norm_exp_linfty_le [Nonempty ι] (W : Matrix ι ι ℂ) :
    ‖NormedSpace.exp W‖ ≤ Real.exp ‖W‖ := by
  have hexpW : NormedSpace.exp W = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • W ^ n :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ)) W
  have hexpR : Real.exp ‖W‖ = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ‖W‖ ^ n := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) ‖W‖
  rw [hexpW, hexpR]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) W)).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_)
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) W)
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖W‖)
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le W n) (by positivity)

private lemma norm_exp_sub_linfty_le [Nonempty ι] (W : Matrix ι ι ℂ) :
    ‖NormedSpace.exp W - (1 + W)‖ ≤ ‖W‖ ^ 2 * Real.exp ‖W‖ := by
  have hhs := NormedSpace.expSeries_summable' (𝕂 := ℂ) W
  have hsplit : NormedSpace.exp W - (1 + W)
      = ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • W ^ (k + 2) := by
    have h2 := hhs.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one] at h2
    have hexpW : NormedSpace.exp W = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • W ^ n :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ)) W
    rw [hexpW]
    exact (eq_sub_of_add_eq' h2).symm
  rw [hsplit]
  have hsum_k : Summable (fun k : ℕ => ‖(((k + 2).factorial : ℂ)⁻¹) • W ^ (k + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) W).comp_injective (add_left_injective 2)
  have hsum_rhs : Summable (fun k : ℕ => ‖W‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖W‖ ^ k)) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖W‖).mul_left (‖W‖ ^ 2)
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • W ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • W ^ (k + 2)‖ := norm_tsum_le_tsum_norm hsum_k
    _ ≤ ∑' k : ℕ, ‖W‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖W‖ ^ k) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsum_k hsum_rhs
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        have hpow_le : ‖W ^ (k + 2)‖ ≤ ‖W‖ ^ (k + 2) := norm_pow_le W (k + 2)
        have hfac_le : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hinv_le : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) hfac_le
        calc ((k + 2).factorial : ℝ)⁻¹ * ‖W ^ (k + 2)‖
            ≤ (k.factorial : ℝ)⁻¹ * ‖W‖ ^ (k + 2) :=
              mul_le_mul hinv_le hpow_le (norm_nonneg _) (by positivity)
          _ = ‖W‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖W‖ ^ k) := by rw [pow_add]; ring
    _ = ‖W‖ ^ 2 * Real.exp ‖W‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
        have hexpR : NormedSpace.exp ‖W‖ = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * ‖W‖ ^ n :=
          congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) ‖W‖
        rw [hexpR]

private lemma norm_pow_sub_pow_linfty_le [Nonempty ι] (S E : Matrix ι ι ℂ) (R : ℝ)
    (hS : ‖S‖ ≤ R) (hE : ‖E‖ ≤ R) (n : ℕ) :
    ‖S ^ n - E ^ n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖S - E‖ := by
  have hR : 0 ≤ R := (norm_nonneg S).trans hS
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : S ^ (n + 1) - E ^ (n + 1) = S ^ n * (S - E) + (S ^ n - E ^ n) * E := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]; abel
    rw [hsplit]
    have h1 : ‖S ^ n * (S - E)‖ ≤ R ^ n * ‖S - E‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le S n).trans (pow_le_pow_left₀ (norm_nonneg S) hS n))
        (norm_nonneg _))
    have h2 : ‖(S ^ n - E ^ n) * E‖ ≤ (n : ℝ) * R ^ n * ‖S - E‖ := by
      cases n with
      | zero => simp
      | succ k =>
        calc ‖(S ^ (k + 1) - E ^ (k + 1)) * E‖
            ≤ ‖S ^ (k + 1) - E ^ (k + 1)‖ * ‖E‖ := norm_mul_le _ _
          _ ≤ ((k + 1 : ℕ) * R ^ k * ‖S - E‖) * R :=
              mul_le_mul ih hE (norm_nonneg E) (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * ‖S - E‖ := by rw [pow_succ]; ring
    calc ‖S ^ n * (S - E) + (S ^ n - E ^ n) * E‖
        ≤ ‖S ^ n * (S - E)‖ + ‖(S ^ n - E ^ n) * E‖ := norm_add_le _ _
      _ ≤ R ^ n * ‖S - E‖ + (n : ℝ) * R ^ n * ‖S - E‖ := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * R ^ n * ‖S - E‖ := by push_cast; ring

private lemma norm_prod5_sub_le [Nonempty ι]
    (A1 B1 A2 B2 A3 B3 A4 B4 A5 B5 : Matrix ι ι ℂ) (R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (_hA1 : ‖A1‖ ≤ R) (hB1 : ‖B1‖ ≤ R) (hA2 : ‖A2‖ ≤ R) (hB2 : ‖B2‖ ≤ R)
    (hA3 : ‖A3‖ ≤ R) (hB3 : ‖B3‖ ≤ R) (hA4 : ‖A4‖ ≤ R) (hB4 : ‖B4‖ ≤ R)
    (hA5 : ‖A5‖ ≤ R) (_hB5 : ‖B5‖ ≤ R)
    (hd1 : ‖A1 - B1‖ ≤ δ) (hd2 : ‖A2 - B2‖ ≤ δ) (hd3 : ‖A3 - B3‖ ≤ δ)
    (hd4 : ‖A4 - B4‖ ≤ δ) (hd5 : ‖A5 - B5‖ ≤ δ) :
    ‖A1 * A2 * A3 * A4 * A5 - B1 * B2 * B3 * B4 * B5‖ ≤ 5 * R ^ 4 * δ := by
  have htel : A1 * A2 * A3 * A4 * A5 - B1 * B2 * B3 * B4 * B5
      = (A1 - B1) * A2 * A3 * A4 * A5
        + B1 * (A2 - B2) * A3 * A4 * A5
        + B1 * B2 * (A3 - B3) * A4 * A5
        + B1 * B2 * B3 * (A4 - B4) * A5
        + B1 * B2 * B3 * B4 * (A5 - B5) := by
    simp only [sub_mul, mul_sub]; abel
  rw [htel]
  have hmul5 : ∀ (M1 M2 M3 M4 M5 : Matrix ι ι ℂ),
      ‖M1 * M2 * M3 * M4 * M5‖ ≤ ‖M1‖ * ‖M2‖ * ‖M3‖ * ‖M4‖ * ‖M5‖ := fun M1 M2 M3 M4 M5 => by
    calc ‖M1 * M2 * M3 * M4 * M5‖
        ≤ ‖M1 * M2 * M3 * M4‖ * ‖M5‖ := norm_mul_le _ _
      _ ≤ ‖M1 * M2 * M3‖ * ‖M4‖ * ‖M5‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖M1 * M2‖ * ‖M3‖ * ‖M4‖ * ‖M5‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖M1‖ * ‖M2‖ * ‖M3‖ * ‖M4‖ * ‖M5‖ := by gcongr; exact norm_mul_le _ _
  have t1 : ‖(A1 - B1) * A2 * A3 * A4 * A5‖ ≤ R ^ 4 * δ :=
    (hmul5 _ _ _ _ _).trans (by
      calc ‖A1 - B1‖ * ‖A2‖ * ‖A3‖ * ‖A4‖ * ‖A5‖ ≤ δ * R * R * R * R := by gcongr
        _ = R ^ 4 * δ := by ring)
  have t2 : ‖B1 * (A2 - B2) * A3 * A4 * A5‖ ≤ R ^ 4 * δ :=
    (hmul5 _ _ _ _ _).trans (by
      calc ‖B1‖ * ‖A2 - B2‖ * ‖A3‖ * ‖A4‖ * ‖A5‖ ≤ R * δ * R * R * R := by gcongr
        _ = R ^ 4 * δ := by ring)
  have t3 : ‖B1 * B2 * (A3 - B3) * A4 * A5‖ ≤ R ^ 4 * δ :=
    (hmul5 _ _ _ _ _).trans (by
      calc ‖B1‖ * ‖B2‖ * ‖A3 - B3‖ * ‖A4‖ * ‖A5‖ ≤ R * R * δ * R * R := by gcongr
        _ = R ^ 4 * δ := by ring)
  have t4 : ‖B1 * B2 * B3 * (A4 - B4) * A5‖ ≤ R ^ 4 * δ :=
    (hmul5 _ _ _ _ _).trans (by
      calc ‖B1‖ * ‖B2‖ * ‖B3‖ * ‖A4 - B4‖ * ‖A5‖ ≤ R * R * R * δ * R := by gcongr
        _ = R ^ 4 * δ := by ring)
  have t5 : ‖B1 * B2 * B3 * B4 * (A5 - B5)‖ ≤ R ^ 4 * δ :=
    (hmul5 _ _ _ _ _).trans (by
      calc ‖B1‖ * ‖B2‖ * ‖B3‖ * ‖B4‖ * ‖A5 - B5‖ ≤ R * R * R * R * δ := by gcongr
        _ = R ^ 4 * δ := by ring)
  calc ‖(A1 - B1) * A2 * A3 * A4 * A5 + B1 * (A2 - B2) * A3 * A4 * A5
        + B1 * B2 * (A3 - B3) * A4 * A5 + B1 * B2 * B3 * (A4 - B4) * A5
        + B1 * B2 * B3 * B4 * (A5 - B5)‖
      ≤ ‖(A1 - B1) * A2 * A3 * A4 * A5 + B1 * (A2 - B2) * A3 * A4 * A5
          + B1 * B2 * (A3 - B3) * A4 * A5 + B1 * B2 * B3 * (A4 - B4) * A5‖
        + ‖B1 * B2 * B3 * B4 * (A5 - B5)‖ := norm_add_le _ _
    _ ≤ ‖(A1 - B1) * A2 * A3 * A4 * A5 + B1 * (A2 - B2) * A3 * A4 * A5
          + B1 * B2 * (A3 - B3) * A4 * A5‖
        + ‖B1 * B2 * B3 * (A4 - B4) * A5‖ + ‖B1 * B2 * B3 * B4 * (A5 - B5)‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ‖(A1 - B1) * A2 * A3 * A4 * A5 + B1 * (A2 - B2) * A3 * A4 * A5‖
        + ‖B1 * B2 * (A3 - B3) * A4 * A5‖
        + ‖B1 * B2 * B3 * (A4 - B4) * A5‖ + ‖B1 * B2 * B3 * B4 * (A5 - B5)‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ‖(A1 - B1) * A2 * A3 * A4 * A5‖ + ‖B1 * (A2 - B2) * A3 * A4 * A5‖
        + ‖B1 * B2 * (A3 - B3) * A4 * A5‖
        + ‖B1 * B2 * B3 * (A4 - B4) * A5‖ + ‖B1 * B2 * B3 * B4 * (A5 - B5)‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ 5 * R ^ 4 * δ := by linarith

private lemma norm_symm5_lin_sub_le [Nonempty ι]
    (rx ry rz : Matrix ι ι ℂ) (a R : ℝ) (ha : 0 ≤ a) (hR : 1 ≤ R)
    (hrx : ‖rx‖ ≤ a) (hry : ‖ry‖ ≤ a) (hrz : ‖rz‖ ≤ a)
    (he1 : ‖(1 : Matrix ι ι ℂ) + rx‖ ≤ R)
    (he2 : ‖(1 : Matrix ι ι ℂ) + ry‖ ≤ R)
    (he3 : ‖(1 : Matrix ι ι ℂ) + rz‖ ≤ R) :
    ‖((1 + rx) * (1 + ry) * (1 + rz) * (1 + ry) * (1 + rx))
      - (1 + (rx + ry + rz + ry + rx))‖ ≤ 15 * a ^ 2 * R ^ 3 := by
  let P1 : Matrix ι ι ℂ := 1 + rx
  let P2 : Matrix ι ι ℂ := 1 + ry
  let P3 : Matrix ι ι ℂ := 1 + rz
  have hmerge : ∀ (U V : Matrix ι ι ℂ), (1 + U) * (1 + V) = 1 + (U + V) + U * V := fun U V => by
    noncomm_ring
  have h12 : P1 * P2 = 1 + (rx + ry) + rx * ry := hmerge rx ry
  have h123 : P1 * P2 * P3 = 1 + (rx + ry + rz) + (rx * ry * P3 + (rx + ry) * rz) := by
    rw [h12, add_mul, hmerge (rx + ry) rz]; abel
  have h1234 : P1 * P2 * P3 * P2 = 1 + (rx + ry + rz + ry)
      + ((rx * ry * P3 + (rx + ry) * rz) * P2 + (rx + ry + rz) * ry) := by
    rw [h123, add_mul, hmerge (rx + ry + rz) ry]; abel
  have h12345 : P1 * P2 * P3 * P2 * P1 - (1 + (rx + ry + rz + ry + rx))
      = ((rx * ry * P3 + (rx + ry) * rz) * P2 + (rx + ry + rz) * ry) * P1
        + (rx + ry + rz + ry) * rx := by
    rw [h1234, add_mul, hmerge (rx + ry + rz + ry) rx]; abel
  change ‖P1 * P2 * P3 * P2 * P1 - (1 + (rx + ry + rz + ry + rx))‖ ≤ _
  rw [h12345]
  have hR_pos : 0 ≤ R := by linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hR3 : 1 ≤ R ^ 3 := by nlinarith
  have hb1 : ‖rx * ry * P3‖ ≤ a ^ 2 * R := by
    calc ‖rx * ry * P3‖ ≤ ‖rx‖ * ‖ry‖ * ‖P3‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ a * a * R := by gcongr
      _ = a ^ 2 * R := by ring
  have hb2 : ‖(rx + ry) * rz‖ ≤ 2 * a ^ 2 * R := by
    calc ‖(rx + ry) * rz‖ ≤ (‖rx‖ + ‖ry‖) * ‖rz‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
      _ ≤ (a + a) * a := by gcongr
      _ = 2 * a ^ 2 * 1 := by ring
      _ ≤ 2 * a ^ 2 * R := by gcongr
  have hb3 : ‖(rx + ry + rz) * ry‖ ≤ 3 * a ^ 2 * R ^ 2 := by
    calc ‖(rx + ry + rz) * ry‖ ≤ (‖rx‖ + ‖ry‖ + ‖rz‖) * ‖ry‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (norm_nonneg _))
      _ ≤ (a + a + a) * a := by gcongr
      _ = 3 * a ^ 2 * 1 := by ring
      _ ≤ 3 * a ^ 2 * R ^ 2 := by gcongr
  have hb4 : ‖(rx + ry + rz + ry) * rx‖ ≤ 4 * a ^ 2 * R ^ 3 := by
    calc ‖(rx + ry + rz + ry) * rx‖ ≤ (‖rx‖ + ‖ry‖ + ‖rz‖ + ‖ry‖) * ‖rx‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
            (norm_nonneg _))
      _ ≤ (a + a + a + a) * a := by gcongr
      _ = 4 * a ^ 2 * 1 := by ring
      _ ≤ 4 * a ^ 2 * R ^ 3 := by gcongr
  have hmain : ‖((rx * ry * P3 + (rx + ry) * rz) * P2 + (rx + ry + rz) * ry) * P1‖
      ≤ 6 * a ^ 2 * R ^ 3 := by
    calc ‖((rx * ry * P3 + (rx + ry) * rz) * P2 + (rx + ry + rz) * ry) * P1‖
        ≤ ((‖rx * ry * P3‖ + ‖(rx + ry) * rz‖) * ‖P2‖ + ‖(rx + ry + rz) * ry‖) * ‖P1‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
      _ ≤ ((a ^ 2 * R + 2 * a ^ 2 * R) * R + 3 * a ^ 2 * R ^ 2) * R := by gcongr
      _ = 6 * a ^ 2 * R ^ 3 := by ring
  calc ‖((rx * ry * P3 + (rx + ry) * rz) * P2 + (rx + ry + rz) * ry) * P1
        + (rx + ry + rz + ry) * rx‖
      ≤ ‖((rx * ry * P3 + (rx + ry) * rz) * P2 + (rx + ry + rz) * ry) * P1‖
        + ‖(rx + ry + rz + ry) * rx‖ := norm_add_le _ _
    _ ≤ 6 * a ^ 2 * R ^ 3 + 4 * a ^ 2 * R ^ 3 := add_le_add hmain hb4
    _ ≤ 15 * a ^ 2 * R ^ 3 := by
        have hnn : 0 ≤ a ^ 2 * R ^ 3 := by positivity
        linarith

/-- **Symmetric 3-matrix Lie–Trotter product formula:**
for positive definite `A, B, C` on nonempty `ι`,
`((A^{1/(2m)} B^{1/(2m)} C^{1/m} B^{1/(2m)} A^{1/(2m)}) ^ m).trace.re → (matExp (matLog A + matLog B + matLog C)).trace.re`. -/
theorem tendsto_trace_symm_trotter_three [Nonempty ι] {A B C : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    Tendsto (fun m : ℕ =>
      let r : ℝ := 1 / (2 * ((m + 1 : ℕ) : ℝ))
      let S : Matrix ι ι ℂ :=
        matPow A r * matPow B r * matPow C (2 * r) * matPow B r * matPow A r
      (S ^ (m + 1)).trace.re)
      atTop (𝓝 (matExp (matLog A + matLog B + matLog C)).trace.re) := by
  have hmatExp_eq_exp := @matExp_eq_exp_linfty ι _ _ _
  have hnorm_exp := @norm_exp_linfty_le ι _ _ _
  have hnorm_exp_sub := @norm_exp_sub_linfty_le ι _ _ _
  have hpow_diff := @norm_pow_sub_pow_linfty_le ι _ _ _
  -- Apply to X = matLog A, Y = matLog B, Z = matLog C
  set X := matLog A
  set Y := matLog B
  set Z := matLog C
  set H := X + Y + Z
  have hX_h : X.IsHermitian := matLog_isHermitian hA.1
  have hY_h : Y.IsHermitian := matLog_isHermitian hB.1
  have hZ_h : Z.IsHermitian := matLog_isHermitian hC.1
  have hH_h : H.IsHermitian := (hX_h.add hY_h).add hZ_h
  set M := ‖X‖ + ‖Y‖ + ‖Z‖ + 1
  have hM_pos : 0 < M := by positivity
  -- Bound ‖(S_m)^m - NormedSpace.exp H‖ ≤ K * exp M / (m + 1) and transfer to trace.re directly
  have htend_mat : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      let r : ℝ := 1 / (2 * ((m + 1 : ℕ) : ℝ))
      ‖(matPow A r * matPow B r * matPow C (2 * r) * matPow B r * matPow A r) ^ (m + 1)
        - NormedSpace.exp H‖ < ε := by
    -- Bound ‖S_m - E_m‖ ≤ K / (m + 1)^2
    set K : ℝ := (5 * Real.exp M ^ 4 + 1) * (M ^ 2 * Real.exp M) + 15 * M ^ 2 * Real.exp M ^ 3
    have hK_pos : 0 < K := by positivity
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (K * Real.exp M / ε)
    refine ⟨N, fun m hm => ?_⟩
    set n : ℕ := m + 1
    set nr : ℝ := (n : ℝ)
    have hnr_pos : 0 < nr := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hnr_ge1 : 1 ≤ nr := by simp only [nr, n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    set r : ℝ := 1 / (2 * nr)
    have h2r : 2 * r = 1 / nr := by simp only [r]; field_simp [hnr_pos.ne']
    let eX := NormedSpace.exp (((r : ℂ)) • X)
    let eY := NormedSpace.exp (((r : ℂ)) • Y)
    let eZ := NormedSpace.exp ((((2 * r : ℝ) : ℂ)) • Z)
    let Sm := eX * eY * eZ * eY * eX
    let Em := NormedSpace.exp ((((nr⁻¹ : ℝ) : ℂ)) • H)
    have hSm_eq : matPow A r * matPow B r * matPow C (2 * r) * matPow B r * matPow A r = Sm := by
      have hAX : matPow A r = eX := by
        rw [← matExp_smul_matLog hA r, hmatExp_eq_exp]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_h.eq]
      have hBY : matPow B r = eY := by
        rw [← matExp_smul_matLog hB r, hmatExp_eq_exp]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY_h.eq]
      have hCZ : matPow C (2 * r) = eZ := by
        rw [← matExp_smul_matLog hC (2 * r), hmatExp_eq_exp]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hZ_h.eq]
      rw [hAX, hBY, hCZ]
    have hEm_pow : Em ^ n = NormedSpace.exp H := by
      have hH_sm : ((((nr⁻¹ : ℝ) : ℂ)) • H).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH_h.eq]
      have hEm_eq : Em = matPow (matExp H) nr⁻¹ := by
        calc Em = matExp ((((nr⁻¹ : ℝ) : ℂ)) • H) := (hmatExp_eq_exp _ hH_sm).symm
          _ = matExp ((((nr⁻¹ : ℝ) : ℂ)) • matLog (matExp H)) := by rw [matLog_matExp hH_h]
          _ = matPow (matExp H) nr⁻¹ := matExp_smul_matLog (matExp_posDef hH_h) nr⁻¹
      have hpow_mat : ∀ k : ℕ, 1 ≤ k → (matPow (matExp H) nr⁻¹) ^ k = matPow (matExp H) ((k : ℝ) * nr⁻¹) := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, ih (Nat.succ_pos j), ← matPow_add (matExp_posDef hH_h).posSemidef]
          congr 1; push_cast; ring
      rw [hEm_eq, hpow_mat n (Nat.succ_pos m), show (n : ℝ) * nr⁻¹ = 1 from mul_inv_cancel₀ hnr_pos.ne',
        matPow_one (matExp_posDef hH_h).posSemidef, hmatExp_eq_exp H hH_h]
    -- Norm bounds on eX, eY, eZ, Sm, Em
    have hnorm_smul : ∀ (c : ℝ) (W : Matrix ι ι ℂ), 0 ≤ c → ‖((c : ℂ)) • W‖ = c * ‖W‖ := fun c W hc => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    have heX_le : ‖eX‖ ≤ Real.exp (‖X‖ / (2 * nr)) := by
      refine (hnorm_exp _).trans (le_of_eq ?_)
      rw [hnorm_smul r X (by positivity)]; congr 1; simp only [r]; ring
    have heY_le : ‖eY‖ ≤ Real.exp (‖Y‖ / (2 * nr)) := by
      refine (hnorm_exp _).trans (le_of_eq ?_)
      rw [hnorm_smul r Y (by positivity)]; congr 1; simp only [r]; ring
    have heZ_le : ‖eZ‖ ≤ Real.exp (‖Z‖ / nr) := by
      refine (hnorm_exp _).trans (le_of_eq ?_)
      rw [hnorm_smul (2 * r) Z (by positivity), h2r]; congr 1; ring
    have hSm_le : ‖Sm‖ ≤ Real.exp (M / nr) := by
      calc ‖Sm‖ ≤ ‖eX‖ * ‖eY‖ * ‖eZ‖ * ‖eY‖ * ‖eX‖ := by
            calc ‖eX * eY * eZ * eY * eX‖
                ≤ ‖eX * eY * eZ * eY‖ * ‖eX‖ := norm_mul_le _ _
              _ ≤ ‖eX * eY * eZ‖ * ‖eY‖ * ‖eX‖ := by gcongr; exact norm_mul_le _ _
              _ ≤ ‖eX * eY‖ * ‖eZ‖ * ‖eY‖ * ‖eX‖ := by gcongr; exact norm_mul_le _ _
              _ ≤ ‖eX‖ * ‖eY‖ * ‖eZ‖ * ‖eY‖ * ‖eX‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ Real.exp (‖X‖ / (2 * nr)) * Real.exp (‖Y‖ / (2 * nr)) * Real.exp (‖Z‖ / nr)
              * Real.exp (‖Y‖ / (2 * nr)) * Real.exp (‖X‖ / (2 * nr)) := by gcongr
        _ = Real.exp ((‖X‖ + ‖Y‖ + ‖Z‖) / nr) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (M / nr) := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hnr_pos.le)
    have hEm_le : ‖Em‖ ≤ Real.exp (M / nr) := by
      refine (hnorm_exp _).trans (Real.exp_le_exp.mpr ?_)
      rw [hnorm_smul nr⁻¹ H (by positivity)]
      have hH_le : ‖H‖ ≤ M := by
        calc ‖X + Y + Z‖ ≤ ‖X + Y‖ + ‖Z‖ := norm_add_le _ _
          _ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ := by gcongr; exact norm_add_le _ _
          _ ≤ M := by linarith
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hH_le hnr_pos.le
    -- Difference bound: ‖Sm - Em‖ ≤ K / nr^2
    -- Write eX = 1 + rX + dX, eY = 1 + rY + dY, eZ = 1 + 2rZ + dZ
    -- Use ‖(1 + U) * (1 + V) - (1 + U + V)‖ = ‖U * V‖ ≤ ‖U‖ * ‖V‖!
    have hdiff_le : ‖Sm - Em‖ ≤ K / nr ^ 2 := by
      -- Even cleaner: compare each factor to 1 + W_i via triangle inequality:
      -- Let P1 = 1 + rX, P2 = 1 + rY, P3 = 1 + 2rZ
      let rx := ((r : ℂ)) • X
      let ry := ((r : ℂ)) • Y
      let rz := (((2 * r : ℝ) : ℂ)) • Z
      have hrx : ‖rx‖ ≤ M / nr := by
        rw [hnorm_smul r X (by positivity)]; simp only [r]
        have hXM : ‖X‖ ≤ M := by linarith [norm_nonneg Y, norm_nonneg Z]
        calc 1 / (2 * nr) * ‖X‖ ≤ 1 / (2 * nr) * M := by gcongr
          _ = M / (2 * nr) := by ring
          _ ≤ M / nr := div_le_div_of_nonneg_left hM_pos.le hnr_pos (by linarith)
      have hry : ‖ry‖ ≤ M / nr := by
        rw [hnorm_smul r Y (by positivity)]; simp only [r]
        have hYM : ‖Y‖ ≤ M := by linarith [norm_nonneg X, norm_nonneg Z]
        calc 1 / (2 * nr) * ‖Y‖ ≤ 1 / (2 * nr) * M := by gcongr
          _ = M / (2 * nr) := by ring
          _ ≤ M / nr := div_le_div_of_nonneg_left hM_pos.le hnr_pos (by linarith)
      have hrz : ‖rz‖ ≤ M / nr := by
        rw [hnorm_smul (2 * r) Z (by positivity), h2r]
        have : ‖Z‖ ≤ M := by linarith [norm_nonneg X, norm_nonneg Y]
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right this hnr_pos.le
      have hrh : ‖(((nr⁻¹ : ℝ) : ℂ)) • H‖ ≤ M / nr := by
        rw [hnorm_smul nr⁻¹ H (by positivity), inv_mul_eq_div]
        have hH_le : ‖H‖ ≤ M := by
          calc ‖X + Y + Z‖ ≤ ‖X + Y‖ + ‖Z‖ := norm_add_le _ _
            _ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ := by gcongr; exact norm_add_le _ _
            _ ≤ M := by linarith
        exact div_le_div_of_nonneg_right hH_le hnr_pos.le
      -- For any W with ‖W‖ ≤ M / nr: ‖exp W - (1 + W)‖ ≤ (M/nr)^2 * exp M and ‖1 + W‖ ≤ exp M
      have herr : ∀ W : Matrix ι ι ℂ, ‖W‖ ≤ M / nr →
          ‖NormedSpace.exp W - (1 + W)‖ ≤ (M ^ 2 * Real.exp M) / nr ^ 2 ∧
          ‖NormedSpace.exp W‖ ≤ Real.exp M ∧ ‖1 + W‖ ≤ Real.exp M := fun W hW => by
        have hWM : ‖W‖ ≤ M := hW.trans (div_le_self hM_pos.le hnr_ge1)
        refine ⟨?_, ?_, ?_⟩
        · calc ‖NormedSpace.exp W - (1 + W)‖ ≤ ‖W‖ ^ 2 * Real.exp ‖W‖ := hnorm_exp_sub W
            _ ≤ (M / nr) ^ 2 * Real.exp M := by gcongr
            _ = (M ^ 2 * Real.exp M) / nr ^ 2 := by rw [div_pow]; ring
        · exact (hnorm_exp W).trans (Real.exp_le_exp.mpr hWM)
        · calc ‖(1 : Matrix ι ι ℂ) + W‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖W‖ := norm_add_le _ _
            _ = 1 + ‖W‖ := by rw [norm_one]
            _ ≤ Real.exp ‖W‖ := by linarith [Real.add_one_le_exp ‖W‖]
            _ ≤ Real.exp M := Real.exp_le_exp.mpr hWM
      have hEX := herr rx hrx
      have hEY := herr ry hry
      have hEZ := herr rz hrz
      have hEH := herr ((((nr⁻¹ : ℝ) : ℂ)) • H) hrh
      -- Step 1: ‖Sm - (1+rx)(1+ry)(1+rz)(1+ry)(1+rx)‖ ≤ 5 * (M^2 exp M / nr^2) * exp(M)^4
      let P1 := (1 : Matrix ι ι ℂ) + rx
      let P2 := (1 : Matrix ι ι ℂ) + ry
      let P3 := (1 : Matrix ι ι ℂ) + rz
      have hstep1 : ‖Sm - P1 * P2 * P3 * P2 * P1‖
          ≤ 5 * Real.exp M ^ 4 * ((M ^ 2 * Real.exp M) / nr ^ 2) :=
        norm_prod5_sub_le eX P1 eY P2 eZ P3 eY P2 eX P1 (Real.exp M) ((M ^ 2 * Real.exp M) / nr ^ 2)
          (Real.exp_pos M).le (by positivity) hEX.2.1 hEX.2.2 hEY.2.1 hEY.2.2 hEZ.2.1 hEZ.2.2
          hEY.2.1 hEY.2.2 hEX.2.1 hEX.2.2 hEX.1 hEY.1 hEZ.1 hEY.1 hEX.1
      have hlin_sum : rx + ry + rz + ry + rx = (((nr⁻¹ : ℝ) : ℂ)) • H := by
        simp only [rx, ry, rz, H, smul_add]
        have h2rx : ((r : ℂ)) • X + ((r : ℂ)) • X = (((nr⁻¹ : ℝ) : ℂ)) • X := by
          rw [← add_smul, ← Complex.ofReal_add]
          congr 2; simp only [r]; field_simp [hnr_pos.ne']; ring
        have h2ry : ((r : ℂ)) • Y + ((r : ℂ)) • Y = (((nr⁻¹ : ℝ) : ℂ)) • Y := by
          rw [← add_smul, ← Complex.ofReal_add]
          congr 2; simp only [r]; field_simp [hnr_pos.ne']; ring
        have hrz' : (((2 * r : ℝ) : ℂ)) • Z = (((nr⁻¹ : ℝ) : ℂ)) • Z := by
          congr 2; rw [h2r, one_div]
        rw [hrz']; abel_nf; rw [← h2rx, ← h2ry]; abel
      have hstep2 : ‖P1 * P2 * P3 * P2 * P1 - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)‖
          ≤ 15 * M ^ 2 * Real.exp M ^ 3 / nr ^ 2 := by
        rw [← hlin_sum]
        have h1_le_exp : (1 : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
        have h := norm_symm5_lin_sub_le rx ry rz (M / nr) (Real.exp M) (by positivity) h1_le_exp
          hrx hry hrz hEX.2.2 hEY.2.2 hEZ.2.2
        calc ‖P1 * P2 * P3 * P2 * P1 - (1 + (rx + ry + rz + ry + rx))‖
            ≤ 15 * (M / nr) ^ 2 * Real.exp M ^ 3 := h
          _ = 15 * M ^ 2 * Real.exp M ^ 3 / nr ^ 2 := by rw [div_pow]; ring
      -- Combine step 1, step 2, and hEH.1 (adjust K to cover exp M^5)
      have htri : ‖Sm - Em‖
          ≤ ‖Sm - P1 * P2 * P3 * P2 * P1‖
            + ‖P1 * P2 * P3 * P2 * P1 - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)‖
            + ‖Em - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)‖ := by
        have hdecomp : Sm - Em
            = (Sm - P1 * P2 * P3 * P2 * P1)
              + (P1 * P2 * P3 * P2 * P1 - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H))
              - (Em - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)) := by abel
        rw [hdecomp]
        calc ‖(Sm - P1 * P2 * P3 * P2 * P1)
                + (P1 * P2 * P3 * P2 * P1 - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H))
                - (Em - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H))‖
            ≤ ‖(Sm - P1 * P2 * P3 * P2 * P1)
                + (P1 * P2 * P3 * P2 * P1 - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H))‖
              + ‖Em - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
      calc ‖Sm - Em‖
          ≤ ‖Sm - P1 * P2 * P3 * P2 * P1‖
            + ‖P1 * P2 * P3 * P2 * P1 - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)‖
            + ‖Em - (1 + (((nr⁻¹ : ℝ) : ℂ)) • H)‖ := htri
        _ ≤ 5 * Real.exp M ^ 4 * ((M ^ 2 * Real.exp M) / nr ^ 2)
            + 15 * M ^ 2 * Real.exp M ^ 3 / nr ^ 2
            + (M ^ 2 * Real.exp M) / nr ^ 2 := by gcongr; exact hEH.1
        _ = K / nr ^ 2 := by simp only [K]; ring
    -- Now apply hpow_diff with R = Real.exp (M / nr)
    dsimp only
    rw [hSm_eq, ← hEm_pow]
    have hpd := hpow_diff Sm Em (Real.exp (M / nr)) hSm_le hEm_le n
    have hRpow : Real.exp (M / nr) ^ (n - 1) ≤ Real.exp M := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hle : ((n - 1 : ℕ) : ℝ) ≤ nr := by
        simp only [nr]; exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * (M / nr) ≤ nr * (M / nr) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = M := mul_div_cancel₀ M hnr_pos.ne'
    calc ‖Sm ^ n - Em ^ n‖
        ≤ nr * Real.exp (M / nr) ^ (n - 1) * ‖Sm - Em‖ := hpd
      _ ≤ nr * Real.exp M * (K / nr ^ 2) := by gcongr
      _ = K * Real.exp M / nr := by field_simp [hnr_pos.ne']
      _ < ε := by
          rw [div_lt_iff₀ hnr_pos]
          have hN_lt : K * Real.exp M / ε < nr := by
            have hmn : (N : ℝ) < nr := by
              simp only [nr, n]; exact_mod_cast (by omega : N < m + 1)
            linarith
          have := (div_lt_iff₀ hε).mp hN_lt
          linarith
  -- Transfer matrix norm bound directly to trace.re via |Tr(D).re| ≤ card ι * ‖D‖
  rw [hmatExp_eq_exp H hH_h, Metric.tendsto_atTop]
  intro ε hε
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N, hN⟩ := htend_mat (ε / (Fintype.card ι : ℝ)) (div_pos hε hcard_pos)
  refine ⟨N, fun m hm => ?_⟩
  have hm_lt := hN m hm
  set D := (matPow A (1 / (2 * ((m + 1 : ℕ) : ℝ))) * matPow B (1 / (2 * ((m + 1 : ℕ) : ℝ)))
      * matPow C (2 * (1 / (2 * ((m + 1 : ℕ) : ℝ)))) * matPow B (1 / (2 * ((m + 1 : ℕ) : ℝ)))
      * matPow A (1 / (2 * ((m + 1 : ℕ) : ℝ)))) ^ (m + 1) - NormedSpace.exp H
  have hre_le : dist (((matPow A (1 / (2 * ((m + 1 : ℕ) : ℝ))) * matPow B (1 / (2 * ((m + 1 : ℕ) : ℝ)))
      * matPow C (2 * (1 / (2 * ((m + 1 : ℕ) : ℝ)))) * matPow B (1 / (2 * ((m + 1 : ℕ) : ℝ)))
      * matPow A (1 / (2 * ((m + 1 : ℕ) : ℝ)))) ^ (m + 1)).trace.re)
      ((NormedSpace.exp H).trace.re) ≤ (Fintype.card ι : ℝ) * ‖D‖ := by
    rw [Real.dist_eq, ← Complex.sub_re, ← Matrix.trace_sub]
    calc |D.trace.re| ≤ ‖D.trace‖ := Complex.abs_re_le_norm D.trace
      _ ≤ ∑ i : ι, ‖D i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, ‖D‖ := Finset.sum_le_sum fun i _ => Matrix.norm_apply_le_linfty_opNorm D i i
      _ = (Fintype.card ι : ℝ) * ‖D‖ := by simp
  calc dist _ _ ≤ (Fintype.card ι : ℝ) * ‖D‖ := hre_le
    _ < (Fintype.card ι : ℝ) * (ε / (Fintype.card ι : ℝ)) := mul_lt_mul_of_pos_left hm_lt hcard_pos
    _ = ε := mul_div_cancel₀ ε hcard_pos.ne'

end TrotterLinfty

end HadamardTrotter

/-! ### Memoryless ALT Ladder (Theorem 22) and Reference ALT Ladder (Theorem 27) -/

section Ladders

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `ladderVal U p q k` is nonnegative for every `p, q` and `k ≥ 1`. -/
theorem ladderVal_nonneg (U : Matrix α α ℂ) (p q : Anamnesis.Dist α) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ladderVal U p q k := by
  let Dp : Matrix α α ℂ :=
    Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  let Dp2 : Matrix α α ℂ :=
    Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)
  let Dq : Matrix α α ℂ :=
    Matrix.diagonal fun y => (((q.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  let Dq2 : Matrix α α ℂ :=
    Matrix.diagonal fun y => (((q.val y) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)
  have hDp : Dp = Dp2 * Dp2 := by
    simp only [Dp, Dp2, Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hp0 : p.val x = 0
    · have hk1 : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
      have hk2 : (1 : ℝ) / (2 * (k : ℝ)) ≠ 0 := by positivity
      rw [hp0, Real.zero_rpow hk1, Real.zero_rpow hk2, mul_zero]
    · have hp_pos : 0 < p.val x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp0)
      rw [← Real.rpow_add hp_pos]
      congr 1; ring
  have hDq : Dq = Dq2 * Dq2 := by
    simp only [Dq, Dq2, Matrix.diagonal_mul_diagonal]
    congr 1; funext y
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hq0 : q.val y = 0
    · have hk1 : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
      have hk2 : (1 : ℝ) / (2 * (k : ℝ)) ≠ 0 := by positivity
      rw [hq0, Real.zero_rpow hk1, Real.zero_rpow hk2, mul_zero]
    · have hq_pos : 0 < q.val y := lt_of_le_of_ne (q.nonneg y) (Ne.symm hq0)
      rw [← Real.rpow_add hq_pos]
      congr 1; ring
  let M : Matrix α α ℂ := Dq2 * U * Dp2
  have hM : Mᴴ * M = Dp2 * (Uᴴ * Dq * U) * Dp2 := by
    have hDp2_h : Dp2ᴴ = Dp2 := isHermitian_diagonal_ofReal _
    have hDq2_h : Dq2ᴴ = Dq2 := isHermitian_diagonal_ofReal _
    simp only [M, Matrix.conjTranspose_mul, hDp2_h, hDq2_h, hDq, Matrix.mul_assoc]
  have htr : ((Dp * (Uᴴ * Dq * U)) ^ k).trace = ((Mᴴ * M) ^ k).trace := by
    have h1 : (Dp * (Uᴴ * Dq * U)) = Dp2 * (Dp2 * (Uᴴ * Dq * U)) := by rw [hDp, Matrix.mul_assoc]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hshift : ∀ n : ℕ, (Dp2 * (Uᴴ * Dq * U)) * (Dp * (Uᴴ * Dq * U)) ^ n
        = (Dp2 * (Uᴴ * Dq * U) * Dp2) ^ n * (Dp2 * (Uᴴ * Dq * U)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        calc Dp2 * (Uᴴ * Dq * U) * (Dp * (Uᴴ * Dq * U)) ^ (n + 1)
            = Dp2 * (Uᴴ * Dq * U) * ((Dp * (Uᴴ * Dq * U)) * (Dp * (Uᴴ * Dq * U)) ^ n) := by
              rw [pow_succ']
          _ = Dp2 * (Uᴴ * Dq * U) * (Dp2 * (Dp2 * (Uᴴ * Dq * U)) * (Dp * (Uᴴ * Dq * U)) ^ n) := by
              rw [← h1]
          _ = (Dp2 * (Uᴴ * Dq * U) * Dp2) * ((Dp2 * (Uᴴ * Dq * U)) * (Dp * (Uᴴ * Dq * U)) ^ n) := by
              simp only [Matrix.mul_assoc]
          _ = (Dp2 * (Uᴴ * Dq * U) * Dp2) * ((Dp2 * (Uᴴ * Dq * U) * Dp2) ^ n * (Dp2 * (Uᴴ * Dq * U))) := by
              rw [ih]
          _ = (Dp2 * (Uᴴ * Dq * U) * Dp2) ^ (n + 1) * (Dp2 * (Uᴴ * Dq * U)) := by
              rw [pow_succ']; simp only [Matrix.mul_assoc]
    calc ((Dp * (Uᴴ * Dq * U)) ^ (m + 1)).trace
        = (Dp2 * ((Dp2 * (Uᴴ * Dq * U)) * (Dp * (Uᴴ * Dq * U)) ^ m)).trace := by
          rw [pow_succ', h1]; simp only [Matrix.mul_assoc]
      _ = ((Dp2 * (Uᴴ * Dq * U)) * (Dp * (Uᴴ * Dq * U)) ^ m * Dp2).trace :=
          Matrix.trace_mul_comm Dp2 _
      _ = ((Dp2 * (Uᴴ * Dq * U) * Dp2) ^ (m + 1)).trace := by
          rw [hshift m, pow_succ]; simp only [Matrix.mul_assoc]
      _ = ((Mᴴ * M) ^ (m + 1)).trace := by rw [hM]
  change ((Dp * (Uᴴ * Dq * U)) ^ k).trace.re ≥ 0
  rw [htr]
  have hpsd := M.posSemidef_conjTranspose_mul_self
  have hpow_tr : ((Mᴴ * M) ^ k).trace = ∑ i : α, (((hpsd.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
    rw [← matPow_natCast hpsd k hk, matPow, trace_cfc hpsd.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpos : 0 < hpsd.1.eigenvalues i
    · simp [hpos]
    · have h0 : hpsd.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hpsd.eigenvalues_nonneg i)
      simp [h0, zero_pow (by omega : k ≠ 0)]
  rw [hpow_tr, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hpsd.eigenvalues_nonneg i) k

/-- `ladderVal U p q 1 = ∑ x y, p(x) q(y) |U_{y,x}|²` (bilinear overlap functional). -/
theorem ladderVal_one (U : Matrix α α ℂ) (p q : Anamnesis.Dist α) :
    ladderVal U p q 1 = ∑ x : α, ∑ y : α, p.val x * q.val y * ‖U y x‖ ^ 2 := by
  simp only [ladderVal, Nat.cast_one, div_one, Real.rpow_one, pow_one, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.diagonal_apply_eq]
    have h1 : (((p.val x : ℝ) : ℂ) * ∑ y : α, (∑ z : α, Uᴴ x z * Matrix.diagonal (fun w => ((q.val w : ℝ) : ℂ)) z y) * U y x)
        = ∑ y : α, ((p.val x * q.val y * ‖U y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.sq_norm, Complex.star_def, ← Complex.mul_conj]
        ring
      · intro z _ hz; simp [Matrix.diagonal_apply_ne _ hz]
      · simp
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  · intro i _ hi; simp [Matrix.diagonal_apply_ne _ (Ne.symm hi)]
  · simp

/-- **Theorem 22(a):** `ladderConst U 1 = maxOverlapSq U`, so `ladderLevel U 1 = -log maxOverlapSq U`. -/
theorem ladderConst_one_eq_maxOverlapSq [Nonempty α] (U : Matrix α α ℂ) :
    ladderConst U 1 = maxOverlapSq U := by
  let a0 : α := Classical.arbitrary α
  let d0 : Anamnesis.Dist α :=
    ⟨fun x => if x = a0 then 1 else 0, fun x => by split_ifs <;> norm_num,
      by rw [Finset.sum_eq_single a0] <;> simp⟩
  have : Nonempty (Anamnesis.Dist α) := ⟨d0⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    dsimp only
    rw [ladderVal_one]
    calc ∑ x : α, ∑ y : α, p.val x * q.val y * ‖U y x‖ ^ 2
        ≤ ∑ x : α, ∑ y : α, p.val x * q.val y * maxOverlapSq U := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p.nonneg x) (q.nonneg y))
          exact Finset.le_sup' (f := fun r : α × α => ‖U r.1 r.2‖ ^ 2) (Finset.mem_univ (y, x))
      _ = maxOverlapSq U := by
          simp_rw [← Finset.sum_mul]
          have h1 : (∑ x : α, ∑ y : α, p.val x * q.val y) = 1 := by
            simp_rw [← Finset.mul_sum, q.sum_eq_one, mul_one, p.sum_eq_one]
          rw [h1, one_mul]
  · obtain ⟨⟨y₀, x₀⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := α × α))
      (fun r : α × α => ‖U r.1 r.2‖ ^ 2)
    let px : Anamnesis.Dist α :=
      ⟨fun x => if x = x₀ then 1 else 0, fun x => by split_ifs <;> norm_num,
        by rw [Finset.sum_eq_single x₀] <;> simp⟩
    let qy : Anamnesis.Dist α :=
      ⟨fun y => if y = y₀ then 1 else 0, fun y => by split_ifs <;> norm_num,
        by rw [Finset.sum_eq_single y₀] <;> simp⟩
    have hval : ladderVal U px qy 1 = maxOverlapSq U := by
      rw [ladderVal_one]
      change ∑ x : α, ∑ y : α, px.val x * qy.val y * ‖U y x‖ ^ 2 =
        Finset.univ.sup' (Finset.univ_nonempty (α := α × α)) (fun r : α × α => ‖U r.1 r.2‖ ^ 2)
      rw [hmax]
      rw [Finset.sum_eq_single x₀]
      · rw [Finset.sum_eq_single y₀]
        · simp [px, qy]
        · intro y _ hy; simp [qy, hy]
        · simp
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [px, hx]
      · simp
    have hbdd : BddAbove (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α =>
        ladderVal U pq.1 pq.2 1) := by
      refine ⟨maxOverlapSq U, ?_⟩
      rintro _ ⟨⟨p, q⟩, rfl⟩
      dsimp only
      rw [ladderVal_one]
      calc ∑ x : α, ∑ y : α, p.val x * q.val y * ‖U y x‖ ^ 2
          ≤ ∑ x : α, ∑ y : α, p.val x * q.val y * maxOverlapSq U := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (f := fun r : α × α => ‖U r.1 r.2‖ ^ 2) (Finset.mem_univ (y, x)))
                (mul_nonneg (p.nonneg x) (q.nonneg y))
        _ = maxOverlapSq U := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, q.sum_eq_one, mul_one, p.sum_eq_one, one_mul]
    rw [← hval]
    exact le_csSup hbdd ⟨(px, qy), rfl⟩

theorem ladderLevel_one_eq_mu [Nonempty α] (U : Matrix α α ℂ) :
    ladderLevel U 1 = -Real.log (maxOverlapSq U) := by
  rw [ladderLevel, ladderConst_one_eq_maxOverlapSq]

private lemma matCPow_eq_of_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : A = B) (hA : A.PosDef) (hB : B.PosDef) (z : ℂ) :
    matCPow A hA z = matCPow B hB z := by
  subst hAB; rfl

private lemma sum_gram_rpow_eq_trace_pow {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : ι, ((M.posSemidef_conjTranspose_mul_self).1.eigenvalues i) ^ (n : ℝ)
      = ((Mᴴ * M) ^ n).trace.re := by
  have hpsd := M.posSemidef_conjTranspose_mul_self
  have htr' : ((Mᴴ * M) ^ n).trace = ∑ i : ι, (((hpsd.1.eigenvalues i) ^ n : ℝ) : ℂ) := by
    rw [← matPow_natCast hpsd n hn, matPow, trace_cfc hpsd.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpos : 0 < hpsd.1.eigenvalues i
    · simp [hpos]
    · have h0 : hpsd.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hpsd.eigenvalues_nonneg i)
      simp [h0, zero_pow (by omega : n ≠ 0)]
  rw [htr', ← Complex.ofReal_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => Real.rpow_natCast _ n

private lemma matCPow_one_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    matCPow (1 : Matrix ι ι ℂ) Matrix.PosDef.one z = 1 := by
  rw [matCPow]
  have heig1 : ∀ i : ι, (Matrix.PosDef.one (n := ι) (R := ℂ)).1.eigenvalues i = 1 := fun i => by
    have hmem := (Matrix.PosDef.one (n := ι) (R := ℂ)).1.eigenvalues_mem_spectrum_real i
    have hspec1 : spectrum ℝ (1 : Matrix ι ι ℂ) = {1} := by
      have hdiag : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) := by
        simp [Matrix.diagonal_one]
      have : Nonempty ι := ⟨i⟩
      rw [hdiag, spectrum_real_diagonal_ofReal]; ext x; simp
    rw [hspec1] at hmem; exact Set.mem_singleton_iff.mp hmem
  simp [heig1, Matrix.diagonal_one]

private lemma matPow_one_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    matPow (1 : Matrix ι ι ℂ) r = 1 := by
  have hdiag : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) := by
    simp [Matrix.diagonal_one]
  rw [hdiag, matPow_diagonal_ofReal]
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma trace_pow_mul_conjTranspose_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((M * Mᴴ) ^ n).trace = ((Mᴴ * M) ^ n).trace := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsh : ∀ l : ℕ, Mᴴ * (M * Mᴴ) ^ l = (Mᴴ * M) ^ l * Mᴴ := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', pow_succ']
      calc Mᴴ * (M * Mᴴ * (M * Mᴴ) ^ l)
          = (Mᴴ * M) * (Mᴴ * (M * Mᴴ) ^ l) := by simp only [Matrix.mul_assoc]
        _ = (Mᴴ * M) * ((Mᴴ * M) ^ l * Mᴴ) := by rw [ih]
        _ = _ := by simp only [Matrix.mul_assoc]
  calc ((M * Mᴴ) ^ (j + 1)).trace
      = (M * (Mᴴ * (M * Mᴴ) ^ j)).trace := by rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
    _ = (Mᴴ * (M * Mᴴ) ^ j * M).trace := Matrix.trace_mul_comm M _
    _ = ((Mᴴ * M) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; congr 1; simp only [Matrix.mul_assoc]

private lemma trace_pow_unitary_sand_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {UA W M0 : Matrix ι ι ℂ} (hUA : IsUnitary UA) (hW : IsUnitary W) (k : ℕ) :
    (((UA * M0 * W)ᴴ * (UA * M0 * W)) ^ k).trace = ((M0ᴴ * M0) ^ k).trace := by
  have hGram : (UA * M0 * W)ᴴ * (UA * M0 * W) = Wᴴ * (M0ᴴ * M0) * W := by
    simp only [Matrix.conjTranspose_mul]
    calc Wᴴ * (M0ᴴ * UAᴴ) * (UA * M0 * W)
        = Wᴴ * M0ᴴ * (UAᴴ * UA) * M0 * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (M0ᴴ * M0) * W := by rw [hUA.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hGram, pow_conj_unitary' hW k, Matrix.trace_mul_cycle, hW.1, Matrix.one_mul]

private lemma trace_pow_sandwich_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ((C * A * C) ^ k).trace = ((A * (C * C)) ^ k).trace := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsh : ∀ l : ℕ, (A * C) * (C * A * C) ^ l = (A * (C * C)) ^ l * (A * C) := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', pow_succ']
      calc A * C * (C * A * C * (C * A * C) ^ l)
          = (A * (C * C)) * (A * C * (C * A * C) ^ l) := by simp only [Matrix.mul_assoc]
        _ = (A * (C * C)) * ((A * (C * C)) ^ l * (A * C)) := by rw [ih]
        _ = _ := by simp only [Matrix.mul_assoc]
  calc ((C * A * C) ^ (j + 1)).trace
      = (C * ((A * C) * (C * A * C) ^ j)).trace := by
        rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
    _ = ((A * C) * (C * A * C) ^ j * C).trace := Matrix.trace_mul_comm C _
    _ = ((A * (C * C)) ^ (j + 1)).trace := by
        rw [hsh j, pow_succ]; congr 1; simp only [Matrix.mul_assoc]

private lemma hadamard_trotter_step_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {R_bound : ℝ} (hR_nn : 0 ≤ R_bound)
    (hline : ∀ t : ℝ,
      let Mt : Matrix ι ι ℂ :=
        matCPow A hA ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
          * matCPow B hB ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
          * matCPow C hC ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
      ((Mtᴴ * Mt) ^ k).trace.re ≤ R_bound) :
    ((matPow A (1 / (2 * (n : ℝ))) * matPow B (1 / (2 * (n : ℝ))) * matPow C (2 * (1 / (2 * (n : ℝ))))
      * matPow B (1 / (2 * (n : ℝ))) * matPow A (1 / (2 * (n : ℝ)))) ^ n).trace.re ≤ R_bound := by
  have hn1 : 1 ≤ n := le_trans hk hkn
  set p : ℝ := 2 * (k : ℝ)
  have hp_gt1 : 1 < p := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]; linarith
  have hθ0 : 0 < (k : ℝ) / (n : ℝ) := by positivity
  have hθ1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn)
  have hp_cast : (p : ℂ) = ((2 * (k : ℝ)) : ℂ) := by simp [p]
  have hline' : ∀ t : ℝ,
      let Mt : Matrix ι ι ℂ :=
        matCPow A hA ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
          * matCPow B hB ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
          * matCPow C hC ((1 + (t : ℂ) * Complex.I) / (p : ℂ))
      ∑ i : ι, ((Mt.posSemidef_conjTranspose_mul_self).1.eigenvalues i) ^ (p / 2) ≤ R_bound := by
    intro t Mt
    rw [show p / 2 = (k : ℝ) by dsimp only [p]; ring, sum_gram_rpow_eq_trace_pow Mt k hk]
    dsimp only [Mt]
    rw [hp_cast]
    exact hline t
  have hhad := hadamard_three_matrix_alt hA hB hC hp_gt1 hθ0 hθ1 hR_nn hline'
  have hθp : ((k : ℝ) / (n : ℝ)) / p = 1 / (2 * (n : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [p]; field_simp [hk_pos.ne', hn_pos.ne']
  have hpθ : p / (2 * ((k : ℝ) / (n : ℝ))) = (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [p]; field_simp [hk_pos.ne', hn_pos.ne']
  dsimp only at hhad
  rw [hpθ, sum_gram_rpow_eq_trace_pow _ n hn1, ← trace_pow_mul_conjTranspose_eq _ n hn1, hθp] at hhad
  set r : ℝ := 1 / (2 * (n : ℝ))
  have hprod : (matPow A r * matPow B r * matPow C r) * (matPow A r * matPow B r * matPow C r)ᴴ
      = matPow A r * matPow B r * matPow C (2 * r) * matPow B r * matPow A r := by
    have hAh : (matPow A r)ᴴ = matPow A r := (matPow_isHermitian A _).eq
    have hBh : (matPow B r)ᴴ = matPow B r := (matPow_isHermitian B _).eq
    have hCh : (matPow C r)ᴴ = matPow C r := (matPow_isHermitian C _).eq
    have hCC : matPow C r * matPow C r = matPow C (2 * r) := by
      rw [← matPow_add hC.posSemidef]; congr 1; ring
    simp only [Matrix.conjTranspose_mul, hAh, hBh, hCh]
    calc matPow A r * matPow B r * matPow C r * (matPow C r * (matPow B r * matPow A r))
        = matPow A r * matPow B r * (matPow C r * matPow C r) * matPow B r * matPow A r := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hCC]
  rwa [hprod] at hhad

/-- **Memoryless ALT pointwise monotonicity:**
for strictly positive `p, q` and `1 ≤ k ≤ m`, `ladderVal U p q m ≤ ladderVal U p q k`. -/
theorem ladderVal_mono_pos (U : Matrix α α ℂ) (hU : IsUnitary U)
    (p q : Anamnesis.Dist α) (hp : ∀ x, 0 < p.val x) (hq : ∀ y, 0 < q.val y)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ladderVal U p q m ≤ ladderVal U p q k := by
  let Dp : Matrix α α ℂ := Matrix.diagonal fun x => ((p.val x : ℝ) : ℂ)
  let Dq : Matrix α α ℂ := Matrix.diagonal fun y => ((q.val y : ℝ) : ℂ)
  let A : Matrix α α ℂ := Dp
  let C : Matrix α α ℂ := Uᴴ * Dq * U
  have hA : A.PosDef := Matrix.PosDef.diagonal fun x => Complex.zero_lt_real.mpr (hp x)
  have hDq_pd : Dq.PosDef := Matrix.PosDef.diagonal fun y => Complex.zero_lt_real.mpr (hq y)
  have hC : C.PosDef := posDef_conj_unitary' hU hDq_pd
  have hstep_eq : ∀ (n : ℕ) (hn : 1 ≤ n),
      let r : ℝ := 1 / (2 * (n : ℝ))
      ((matPow A r * matPow (1 : Matrix α α ℂ) r * matPow C (2 * r)
          * matPow (1 : Matrix α α ℂ) r * matPow A r) ^ n).trace.re = ladderVal U p q n := by
    intro n hn r
    simp only [matPow_one_eq_one, Matrix.mul_one]
    set a := matPow A r
    set c := matPow C (2 * r)
    have hcyc : ((a * c * a) ^ n).trace = (((a * a) * c) ^ n).trace := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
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
      calc ((a * c * a) ^ (j + 1)).trace
          = (a * ((c * a) * (a * c * a) ^ j)).trace := by
            rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
        _ = ((c * a) * (a * c * a) ^ j * a).trace := Matrix.trace_mul_comm a _
        _ = ((c * (a * a)) ^ j * (c * (a * a))).trace := by rw [hsh j]; simp only [Matrix.mul_assoc]
        _ = (c * ((a * a) * (c * (a * a)) ^ j)).trace := by
            rw [← pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
        _ = (((a * a) * (c * (a * a)) ^ j) * c).trace := Matrix.trace_mul_comm c _
        _ = (((a * a) * c) ^ (j + 1)).trace := by rw [hsh2 j]
    have haa : a * a = Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      change matPow A r * matPow A r = _
      rw [← matPow_add hA.posSemidef, show r + r = 1 / (n : ℝ) by simp only [r]; ring,
        matPow_diagonal_ofReal]
      congr 1; funext x; simp [hp x]
    have hc : c = Uᴴ * Matrix.diagonal (fun y => (((q.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)) * U := by
      change matPow C (2 * r) = _
      rw [show 2 * r = 1 / (n : ℝ) by simp only [r]; ring]
      have hC_eq : C = Uᴴ * Dq * (Uᴴ)ᴴ := by simp [C]
      rw [hC_eq, matPow_conj_unitary hU.conjTranspose hDq_pd.1, Matrix.conjTranspose_conjTranspose,
        matPow_diagonal_ofReal]
      congr 2; ext y₁ y₂; by_cases hy : y₁ = y₂ <;> simp [hy, hq]
    rw [hcyc, haa, hc]; rfl
  have hline : ∀ t : ℝ,
      let Mt : Matrix α α ℂ :=
        matCPow A hA ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
          * matCPow 1 Matrix.PosDef.one ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
          * matCPow C hC ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
      ((Mtᴴ * Mt) ^ k).trace.re ≤ ladderVal U p q k := by
    intro t Mt
    have hsplit : (1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)
        = (((1 / (2 * (k : ℝ)) : ℝ) : ℂ)) + (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    let UA := matCPow A hA (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
    let UC := matCPow C hC (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
    have hUA := matCPow_pureImag_isUnitary hA (t / (2 * (k : ℝ)))
    have hUC := matCPow_pureImag_isUnitary hC (t / (2 * (k : ℝ)))
    set r : ℝ := 1 / (2 * (k : ℝ))
    let M0 := matPow A r * matPow (1 : Matrix α α ℂ) r * matPow C r
    have hMt_eq : Mt = UA * M0 * UC := by
      have hA_eq : matCPow A hA ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = UA * matPow A r := by
        rw [hsplit, add_comm, matCPow_add hA, matCPow_ofReal]
      have hC_eq : matCPow C hC ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = matPow C r * UC := by
        rw [hsplit, matCPow_add hC, matCPow_ofReal]
      simp only [Mt, M0, matCPow_one_eq_one, matPow_one_eq_one, hA_eq, hC_eq, Matrix.mul_assoc]
    have hGram : Mtᴴ * Mt = UCᴴ * (M0ᴴ * M0) * UC := by
      rw [hMt_eq]; simp only [Matrix.conjTranspose_mul]
      calc UCᴴ * (M0ᴴ * UAᴴ) * (UA * M0 * UC)
          = UCᴴ * M0ᴴ * (UAᴴ * UA) * M0 * UC := by simp only [Matrix.mul_assoc]
        _ = UCᴴ * (M0ᴴ * M0) * UC := by rw [hUA.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hpow_tr : ((Mtᴴ * Mt) ^ k).trace = ((M0ᴴ * M0) ^ k).trace := by
      rw [hGram, pow_conj_unitary' hUC k, Matrix.trace_mul_cycle, hUC.1, Matrix.one_mul]
    have hM0_eq : ((M0ᴴ * M0) ^ k).trace.re = ladderVal U p q k := by
      have hstepk := hstep_eq k hk
      dsimp only at hstepk
      rw [← hstepk, ← trace_pow_mul_conjTranspose_eq M0 k hk]
      congr 3
      simp only [M0, matPow_one_eq_one, Matrix.mul_one, Matrix.conjTranspose_mul,
        (matPow_isHermitian A _).eq, (matPow_isHermitian C _).eq]
      have hCC : matPow C r * matPow C r = matPow C (2 * r) := by
        rw [← matPow_add hC.posSemidef]; congr 1; ring
      change matPow A r * matPow C r * (matPow C r * matPow A r) = matPow A r * matPow C (2 * r) * matPow A r
      calc matPow A r * matPow C r * (matPow C r * matPow A r)
          = matPow A r * (matPow C r * matPow C r) * matPow A r := by simp only [Matrix.mul_assoc]
        _ = matPow A r * matPow C (2 * r) * matPow A r := by rw [hCC]
    rw [hpow_tr, hM0_eq]
  have hhad := hadamard_trotter_step_le hA Matrix.PosDef.one hC hk hkm (ladderVal_nonneg U p q k hk) hline
  have hstep := hstep_eq m (le_trans hk hkm)
  dsimp only at hstep
  rwa [hstep] at hhad

private lemma continuous_sum_finset {γ G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    [ContinuousAdd G] [DecidableEq γ] (s : Finset γ) {f : γ → ℝ → G}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∑ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_ladderVal_mix (U : Matrix α α ℂ)
    (p q u : Anamnesis.Dist α) (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun ε : ℝ =>
      let Dp : Matrix α α ℂ :=
        Matrix.diagonal fun x => ((((1 - ε) * p.val x + ε * u.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
      let Dq : Matrix α α ℂ :=
        Matrix.diagonal fun y => ((((1 - ε) * q.val y + ε * u.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
      ((Dp * (Uᴴ * Dq * U)) ^ n).trace.re) := by
  have hmat_cont : ∀ (M : ℝ → Matrix α α ℂ), (∀ i j, Continuous fun ε => M ε i j) →
      Continuous (fun ε => (M ε).trace.re) := fun M hM => by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact continuous_sum_finset Finset.univ fun i _ => Complex.continuous_re.comp (hM i i)
  have hmul_cont : ∀ (A B : ℝ → Matrix α α ℂ),
      (∀ i j, Continuous fun ε => A ε i j) → (∀ i j, Continuous fun ε => B ε i j) →
      ∀ i j, Continuous fun ε => (A ε * B ε) i j := fun A B hA hB i j => by
    simp only [Matrix.mul_apply]
    exact continuous_sum_finset Finset.univ fun l _ => (hA i l).mul (hB l j)
  have hpow_cont : ∀ (A : ℝ → Matrix α α ℂ),
      (∀ i j, Continuous fun ε => A ε i j) → ∀ l : ℕ,
      ∀ i j, Continuous fun ε => (A ε ^ l) i j := fun A hA l => by
    induction l with
    | zero => intro i j; simp only [pow_zero]; exact continuous_const
    | succ l ih => intro i j; simp only [pow_succ]; exact hmul_cont (fun ε => A ε ^ l) A ih hA i j
  have hrpow_cont : ∀ (r : Anamnesis.Dist α) (x : α),
      Continuous fun ε : ℝ => ((((1 - ε) * r.val x + ε * u.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
    intro r x
    refine Complex.continuous_ofReal.comp ?_
    have hpos : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := by positivity
    have hlin : Continuous fun ε : ℝ => (1 - ε) * r.val x + ε * u.val x :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    exact hlin.rpow_const fun _ => Or.inr hpos.le
  let fDp : ℝ → Matrix α α ℂ := fun ε =>
    Matrix.diagonal fun x => ((((1 - ε) * p.val x + ε * u.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
  let fDq : ℝ → Matrix α α ℂ := fun ε =>
    Matrix.diagonal fun y => ((((1 - ε) * q.val y + ε * u.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
  have hfDp : ∀ i j, Continuous fun ε => fDp ε i j := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [fDp, Matrix.diagonal_apply_eq]; exact hrpow_cont p i
    · simp only [fDp, Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  have hfDq : ∀ i j, Continuous fun ε => fDq ε i j := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [fDq, Matrix.diagonal_apply_eq]; exact hrpow_cont q i
    · simp only [fDq, Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  have hfB : ∀ i j, Continuous fun ε => (Uᴴ * fDq ε * U) i j :=
    hmul_cont (fun ε => Uᴴ * fDq ε) (fun _ => U)
      (hmul_cont (fun _ => Uᴴ) fDq (fun _ _ => continuous_const) hfDq)
      (fun _ _ => continuous_const)
  have hfM : ∀ i j, Continuous fun ε => (fDp ε * (Uᴴ * fDq ε * U)) i j :=
    hmul_cont fDp (fun ε => Uᴴ * fDq ε * U) hfDp hfB
  exact hmat_cont (fun ε => (fDp ε * (Uᴴ * fDq ε * U)) ^ n) (hpow_cont _ hfM n)

/-- **Theorem 22(b):** Memoryless ALT ladder is bounded above by `1` and bounded below by `maxOverlapSq`
at level 1, and `ladderLevel U k ≤ unassistedPrice U hU` for every `k ≥ 1`. -/
theorem ladderVal_le_one (U : Matrix α α ℂ) (hU : IsUnitary U)
    (p q : Anamnesis.Dist α) (k : ℕ) (hk : 1 ≤ k) :
    ladderVal U p q k ≤ 1 := by
  by_cases hne : Nonempty α
  · let u : Anamnesis.Dist α :=
      ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by
        simp [Fintype.card_pos.ne']⟩
    let mix : ℝ → Anamnesis.Dist α → Anamnesis.Dist α := fun ε r =>
      if h : 0 < ε ∧ ε < 1 then
        ⟨fun x => (1 - ε) * r.val x + ε * u.val x,
         fun x => add_nonneg (mul_nonneg (by linarith [h.2]) (r.nonneg x))
           (mul_nonneg h.1.le (u.nonneg x)),
         by simp [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_eq_one, u.sum_eq_one]⟩
      else r
    have hcont := continuous_ladderVal_mix U p q u k hk
    -- Evaluate at ε = 1/(n+2) → 0
    have htend : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hcomp := (hcont.tendsto 0).comp htend
    have hval0 : (let Dp : Matrix α α ℂ :=
          Matrix.diagonal fun x => ((((1 - (0 : ℝ)) * p.val x + 0 * u.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
        let Dq : Matrix α α ℂ :=
          Matrix.diagonal fun y => ((((1 - (0 : ℝ)) * q.val y + 0 * u.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
        ((Dp * (Uᴴ * Dq * U)) ^ k).trace.re) = ladderVal U p q k := by
      simp [ladderVal]
    rw [hval0] at hcomp
    refine le_of_tendsto hcomp (Eventually.of_forall fun n => ?_)
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < n + 2)
    have hε : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
    let pε : Anamnesis.Dist α := mix ε p
    let qε : Anamnesis.Dist α := mix ε q
    have hpε : ∀ x, 0 < pε.val x := fun x => by
      simp only [pε, mix, dite_eq_left hε]
      have h1 : 0 ≤ (1 - ε) * p.val x := mul_nonneg (by linarith) (p.nonneg x)
      have h2 : 0 < ε * u.val x := mul_pos hε0 (by simp [u, Fintype.card_pos])
      linarith
    have hqε : ∀ y, 0 < qε.val y := fun y => by
      simp only [qε, mix, dite_eq_left hε]
      have h1 : 0 ≤ (1 - ε) * q.val y := mul_nonneg (by linarith) (q.nonneg y)
      have h2 : 0 < ε * u.val y := mul_pos hε0 (by simp [u, Fintype.card_pos])
      linarith
    have hmono := ladderVal_mono_pos U hU pε qε hpε hqε (le_refl 1) hk
    have hle1 : ladderVal U pε qε 1 ≤ 1 := by
      rw [ladderVal_one]
      have hU_le : ∀ y x : α, ‖U y x‖ ^ 2 ≤ 1 := fun y x => by
        have h := congrFun (congrFun hU.1 y) y
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
        have hc : ∑ z : α, ((‖U y z‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [← h]; refine Finset.sum_congr rfl fun z _ => by
            rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
        have hsum : ∑ z : α, ‖U y z‖ ^ 2 = 1 := by exact_mod_cast hc
        exact hsum ▸ Finset.single_le_sum (f := fun z => ‖U y z‖ ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)
      calc ∑ x : α, ∑ y : α, pε.val x * qε.val y * ‖U y x‖ ^ 2
          ≤ ∑ x : α, ∑ y : α, pε.val x * qε.val y * 1 :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hU_le y x) (mul_nonneg (pε.nonneg x) (qε.nonneg y))
        _ = 1 := by
            simp_rw [mul_one, ← Finset.mul_sum, qε.sum_eq_one, mul_one, pε.sum_eq_one]
    have hEq : (let Dp : Matrix α α ℂ :=
          Matrix.diagonal fun x => ((((1 - ε) * p.val x + ε * u.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
        let Dq : Matrix α α ℂ :=
          Matrix.diagonal fun y => ((((1 - ε) * q.val y + ε * u.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
        ((Dp * (Uᴴ * Dq * U)) ^ k).trace.re) = ladderVal U pε qε k := by
      simp [ladderVal, pε, qε, mix, dite_eq_left hε]
    dsimp only [Function.comp_apply]
    rw [hEq]
    exact hmono.trans hle1
  · exfalso
    have : IsEmpty α := not_nonempty_iff.mp hne
    have h0 : ∑ x : α, p.val x = 0 := by simp
    linarith [p.sum_eq_one]

/-- Memoryless ALT pointwise monotonicity for ALL distributions `p, q` (including boundary). -/
theorem ladderVal_mono (U : Matrix α α ℂ) (hU : IsUnitary U)
    (p q : Anamnesis.Dist α) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ladderVal U p q m ≤ ladderVal U p q k := by
  have : Nonempty α := by
    by_contra hne
    have : IsEmpty α := not_nonempty_iff.mp hne
    have h0 : ∑ x : α, p.val x = 0 := by simp
    linarith [p.sum_eq_one]
  let u : Anamnesis.Dist α :=
    ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by simp [Fintype.card_pos.ne']⟩
  have hcont : ∀ (n : ℕ), 1 ≤ n → Continuous (fun ε : ℝ =>
      let Dp : Matrix α α ℂ :=
        Matrix.diagonal fun x => ((((1 - ε) * p.val x + ε * u.val x) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
      let Dq : Matrix α α ℂ :=
        Matrix.diagonal fun y => ((((1 - ε) * q.val y + ε * u.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
      ((Dp * (Uᴴ * Dq * U)) ^ n).trace.re) := fun n hn =>
    continuous_ladderVal_mix U p q u n hn
  have htend : Tendsto (fun j : ℕ => ((j + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hm1 : 1 ≤ m := le_trans hk hkm
  have hcm := ((hcont m hm1).tendsto 0).comp htend
  have hck := ((hcont k hk).tendsto 0).comp htend
  have h0m : (let Dp : Matrix α α ℂ :=
        Matrix.diagonal fun x => ((((1 - (0 : ℝ)) * p.val x + 0 * u.val x) ^ ((1 : ℝ) / (m : ℝ)) : ℝ) : ℂ)
      let Dq : Matrix α α ℂ :=
        Matrix.diagonal fun y => ((((1 - (0 : ℝ)) * q.val y + 0 * u.val y) ^ ((1 : ℝ) / (m : ℝ)) : ℝ) : ℂ)
      ((Dp * (Uᴴ * Dq * U)) ^ m).trace.re) = ladderVal U p q m := by simp [ladderVal]
  have h0k : (let Dp : Matrix α α ℂ :=
        Matrix.diagonal fun x => ((((1 - (0 : ℝ)) * p.val x + 0 * u.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
      let Dq : Matrix α α ℂ :=
        Matrix.diagonal fun y => ((((1 - (0 : ℝ)) * q.val y + 0 * u.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
      ((Dp * (Uᴴ * Dq * U)) ^ k).trace.re) = ladderVal U p q k := by simp [ladderVal]
  rw [h0m] at hcm
  rw [h0k] at hck
  refine le_of_tendsto_of_tendsto hcm hck (Eventually.of_forall fun j => ?_)
  set ε : ℝ := ((j + 2 : ℕ) : ℝ)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < j + 2)
  let pε : Anamnesis.Dist α :=
    ⟨fun x => (1 - ε) * p.val x + ε * u.val x,
     fun x => add_nonneg (mul_nonneg (by linarith) (p.nonneg x)) (mul_nonneg hε0.le (u.nonneg x)),
     by simp [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_eq_one, u.sum_eq_one]⟩
  let qε : Anamnesis.Dist α :=
    ⟨fun y => (1 - ε) * q.val y + ε * u.val y,
     fun y => add_nonneg (mul_nonneg (by linarith) (q.nonneg y)) (mul_nonneg hε0.le (u.nonneg y)),
     by simp [Finset.sum_add_distrib, ← Finset.mul_sum, q.sum_eq_one, u.sum_eq_one]⟩
  have hpε : ∀ x, 0 < pε.val x := fun x => by
    have h1 : 0 ≤ (1 - ε) * p.val x := mul_nonneg (by linarith) (p.nonneg x)
    have h2 : 0 < ε * u.val x := mul_pos hε0 (by simp [u, Fintype.card_pos])
    change 0 < (1 - ε) * p.val x + ε * u.val x; linarith
  have hqε : ∀ y, 0 < qε.val y := fun y => by
    have h1 : 0 ≤ (1 - ε) * q.val y := mul_nonneg (by linarith) (q.nonneg y)
    have h2 : 0 < ε * u.val y := mul_pos hε0 (by simp [u, Fintype.card_pos])
    change 0 < (1 - ε) * q.val y + ε * u.val y; linarith
  exact ladderVal_mono_pos U hU pε qε hpε hqε hk hkm

theorem ladderConst_pos [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k) :
    0 < ladderConst U k := by
  let u : Anamnesis.Dist α :=
    ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by simp [Fintype.card_pos.ne']⟩
  have hbdd : BddAbove (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α =>
      ladderVal U pq.1 pq.2 k) := ⟨1, by rintro _ ⟨⟨p, q⟩, rfl⟩; exact ladderVal_le_one U hU p q k hk⟩
  have hu_pos : 0 < ladderVal U u u k := by
    -- ladderVal U u u k = (d^{-2/k})^k * Tr((Uᴴ U)^k) = d^{-2} * d = d^{-1} > 0
    have hd : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hval : ladderVal U u u k = (Fintype.card α : ℝ)⁻¹ := by
      simp only [ladderVal, u]
      have hdiag : (Matrix.diagonal fun _ : α =>
            ((((Fintype.card α : ℝ)⁻¹) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
          = ((((Fintype.card α : ℝ)⁻¹) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hU.2,
        smul_smul, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
      field_simp [hd.ne']
    rw [hval]; positivity
  exact lt_of_lt_of_le hu_pos (le_csSup hbdd ⟨(u, u), rfl⟩)

/-- **Theorem 22(c):** The memoryless ALT ladder `L_{2k}(U)` is nondecreasing in `k ≥ 1`. -/
theorem ladderLevel_mono [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ladderLevel U k ≤ ladderLevel U m := by
  have hm1 : 1 ≤ m := le_trans hk hkm
  have hbddk : BddAbove (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α =>
      ladderVal U pq.1 pq.2 k) := ⟨1, by rintro _ ⟨⟨p, q⟩, rfl⟩; exact ladderVal_le_one U hU p q k hk⟩
  have hcle : ladderConst U m ≤ ladderConst U k := by
    let u : Anamnesis.Dist α :=
      ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by simp [Fintype.card_pos.ne']⟩
    have : Nonempty (Anamnesis.Dist α) := ⟨u⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact (ladderVal_mono U hU p q hk hkm).trans (le_csSup hbddk ⟨(p, q), rfl⟩)
  have hcm_pos := ladderConst_pos U hU m hm1
  simp only [ladderLevel]
  exact neg_le_neg (Real.log_le_log hcm_pos hcle)

/-- **Theorem 22(d):** Every level of the memoryless ALT ladder lower-bounds `unassistedPrice U hU`:
`ladderLevel U k ≤ unassistedPrice U hU` for all `k ≥ 1`. -/
theorem ladderLevel_le_unassistedPrice [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (k : ℕ) (hk : 1 ≤ k) :
    ladderLevel U k ≤ unassistedPrice U hU := by
  -- First prove for every PosDef σ : Density α
  have hpos_bound : ∀ σ : Density α, σ.val.PosDef → ladderLevel U k ≤ noRefBudget U hU σ := by
    intro σ hσ
    let p : Anamnesis.Dist α :=
      ⟨fun x => (σ.val x x).re, fun x => diag_re_nonneg σ x, by
        have h := congrArg Complex.re σ.trace_eq_one
        simpa [Matrix.trace, Complex.re_sum] using h⟩
    let q : Anamnesis.Dist α :=
      ⟨fun y => ((conjDensity U hU σ).val y y).re, fun y => diag_re_nonneg (conjDensity U hU σ) y, by
        have h := congrArg Complex.re (conjDensity U hU σ).trace_eq_one
        simpa [Matrix.trace, Complex.re_sum] using h⟩
    have hp : ∀ x, 0 < p.val x := fun x => by
      have h : 0 < σ.val x x := hσ.diag_pos
      have hre : (((σ.val x x).re : ℝ) : ℂ) = σ.val x x := σ.isHermitian.coe_re_apply_self x
      exact Complex.zero_lt_real.mp (hre.symm ▸ h)
    have hq : ∀ y, 0 < q.val y := fun y => by
      have hconj_pd : (conjDensity U hU σ).val.PosDef := posDef_conj_unitary hU hσ
      have h : 0 < (conjDensity U hU σ).val y y := hconj_pd.diag_pos
      have hre : ((((conjDensity U hU σ).val y y).re : ℝ) : ℂ) = (conjDensity U hU σ).val y y :=
        (conjDensity U hU σ).isHermitian.coe_re_apply_self y
      exact Complex.zero_lt_real.mp (hre.symm ▸ h)
    let Dp : Matrix α α ℂ := (dephased σ).val
    let Dq : Matrix α α ℂ := (dephased (conjDensity U hU σ)).val
    have hDp_eq : Dp = Matrix.diagonal fun x => ((p.val x : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Dp, dephased, dephase_apply, Matrix.diagonal_apply_eq, p]
        exact (σ.isHermitian.coe_re_apply_self i).symm
      · simp [Dp, dephased, dephase_apply, hij]
    have hDq_eq : Dq = Matrix.diagonal fun y => ((q.val y : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Dq, dephased, dephase_apply, Matrix.diagonal_apply_eq, q]
        exact ((conjDensity U hU σ).isHermitian.coe_re_apply_self i).symm
      · simp [Dq, dephased, dephase_apply, hij]
    have hDp_pd : Dp.PosDef := by rw [hDp_eq]; exact Matrix.PosDef.diagonal fun x => Complex.zero_lt_real.mpr (hp x)
    have hDq_pd : Dq.PosDef := by rw [hDq_eq]; exact Matrix.PosDef.diagonal fun y => Complex.zero_lt_real.mpr (hq y)
    have hC_pd : (Uᴴ * Dq * U).PosDef := posDef_conj_unitary' hU hDq_pd
    -- Lie-Trotter + ALT: Tr exp(matLog Dp + Uᴴ matLog Dq U) ≤ ladderVal U p q k ≤ ladderConst U k
    have htrot := tendsto_trace_symm_trotter_three hDp_pd Matrix.PosDef.one hC_pd
    have hlog_eq : matLog Dp + matLog (1 : Matrix α α ℂ) + matLog (Uᴴ * Dq * U)
        = matLog Dp + Uᴴ * matLog Dq * U := by
      rw [matLog_one, add_zero]
      have hC_conj : Uᴴ * Dq * U = Uᴴ * Dq * (Uᴴ)ᴴ := by simp
      rw [hC_conj, matLog_conj_unitary hU.conjTranspose hDq_pd.1, Matrix.conjTranspose_conjTranspose]
    rw [hlog_eq] at htrot
    have hle_val : (matExp (matLog Dp + Uᴴ * matLog Dq * U)).trace.re ≤ ladderVal U p q k := by
      refine le_of_tendsto htrot ?_
      rw [eventually_atTop]
      refine ⟨k, fun m hm => ?_⟩
      set n : ℕ := m + 1
      have hkn : k ≤ n := by omega
      -- Show the Trotter trace at n equals ladderVal U p q n ≤ ladderVal U p q k!
      have htrot_eq :
          (let r : ℝ := 1 / (2 * (n : ℝ))
           let S : Matrix α α ℂ :=
             matPow Dp r * matPow (1 : Matrix α α ℂ) r * matPow (Uᴴ * Dq * U) (2 * r)
               * matPow (1 : Matrix α α ℂ) r * matPow Dp r
           (S ^ n).trace.re) = ladderVal U p q n := by
        set r : ℝ := 1 / (2 * (n : ℝ))
        have h1pow : matPow (1 : Matrix α α ℂ) r = 1 := by
          have hdiag : (1 : Matrix α α ℂ) = Matrix.diagonal (fun _ : α => ((1 : ℝ) : ℂ)) := by
            simp [Matrix.diagonal_one]
          rw [hdiag, matPow_diagonal_ofReal]; ext i j; by_cases hij : i = j <;> simp [hij]
        simp only [h1pow, Matrix.mul_one]
        set a := matPow Dp r
        set c := matPow (Uᴴ * Dq * U) (2 * r)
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
        have hc : c = Uᴴ * Matrix.diagonal (fun y => (((q.val y) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)) * U := by
          have h2r' : 2 * r = (1 : ℝ) / (n : ℝ) := by simp only [r]; ring
          change matPow (Uᴴ * Dq * U) (2 * r) = _
          rw [h2r']
          have hC_conj : Uᴴ * Dq * U = Uᴴ * Dq * (Uᴴ)ᴴ := by simp
          rw [hC_conj, matPow_conj_unitary hU.conjTranspose hDq_pd.1, Matrix.conjTranspose_conjTranspose,
            hDq_eq, matPow_diagonal_ofReal]
          congr 2; ext y₁ y₂; by_cases hy : y₁ = y₂ <;> simp [hy, hq]
        rw [hcyc, haa, hc]; rfl
      rw [htrot_eq]
      exact ladderVal_mono_pos U hU p q hp hq hk hkn
    have hbddk : BddAbove (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α =>
        ladderVal U pq.1 pq.2 k) := ⟨1, by rintro _ ⟨⟨p', q'⟩, rfl⟩; exact ladderVal_le_one U hU p' q' k hk⟩
    have hle_const : (matExp (matLog Dp + Uᴴ * matLog Dq * U)).trace.re ≤ ladderConst U k :=
      hle_val.trans (le_csSup hbddk ⟨(p, q), rfl⟩)
    have hH_herm : (matLog Dp + Uᴴ * matLog Dq * U).IsHermitian := by
      have h1 := matLog_isHermitian hDp_pd.1
      have h2 : (Uᴴ * matLog Dq * U).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (matLog_isHermitian hDq_pd.1).eq, Matrix.mul_assoc]
      exact h1.add h2
    have hZ_pos : 0 < (matExp (matLog Dp + Uᴴ * matLog Dq * U)).trace.re :=
      trace_matExp_pos hH_herm
    have hlog_ge : ladderLevel U k
        ≤ -Real.log ((matExp (matLog Dp + Uᴴ * matLog Dq * U)).trace.re) := by
      simp only [ladderLevel]
      exact neg_le_neg (Real.log_le_log hZ_pos hle_const)
    exact hlog_ge.trans (noRefBudget_ge_gibbs_of_posDef U hU σ hσ)
  -- Pass from PosDef σ to arbitrary σ : Density α via σ_ε = (1 - ε) σ + ε · uniform
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨σ, rfl⟩
  let u : Density α := Density.uniform α
  have hu_pd : u.val.PosDef := by
    have hdiag : u.val = Matrix.diagonal (fun _ : α => (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [u, Density.uniform, hij]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.mpr (by positivity)
  have hlim : ∀ n : ℕ,
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
      ladderLevel U k ≤ (1 - ε) * noRefBudget U hU σ
        + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε) := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < n + 2)
    let σε : Density α :=
      { val := ((1 - ε : ℝ) : ℂ) • σ.val + ((ε : ℝ) : ℂ) • u.val
        posSemidef := by
          have h1 : (((1 - ε : ℝ) : ℂ) • σ.val) = (1 - ε) • σ.val := by ext i j; simp [Complex.real_smul]
          have h2 : (((ε : ℝ) : ℂ) • u.val) = ε • u.val := by ext i j; simp [Complex.real_smul]
          rw [h1, h2]; exact (σ.posSemidef.smul (by linarith)).add (u.posSemidef.smul hε0.le)
        trace_eq_one := by
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, σ.trace_eq_one, u.trace_eq_one]
          simp }
    have hσε_pd : σε.val.PosDef := by
      have h1 : (((1 - ε : ℝ) : ℂ) • σ.val) = (1 - ε) • σ.val := by ext i j; simp [Complex.real_smul]
      have h2 : (((ε : ℝ) : ℂ) • u.val) = ε • u.val := by ext i j; simp [Complex.real_smul]
      change (((1 - ε : ℝ) : ℂ) • σ.val + ((ε : ℝ) : ℂ) • u.val).PosDef
      rw [h1, h2]
      exact posSemidef_add_posDef (σ.posSemidef.smul (by linarith)) (hu_pd.smul hε0)
    have hdeph_u : dephased u = u := by
      apply Density.ext; ext i j; by_cases hij : i = j <;> simp [dephased, dephase_apply, u, Density.uniform, hij]
    have hconj_u : conjDensity U hU u = u := by
      apply Density.ext
      change U * (((Fintype.card α : ℝ)⁻¹ : ℂ) • (1 : Matrix α α ℂ)) * Uᴴ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU.1]; rfl
    have hX_le := vonNeumannEntropy_convex_comb_le (dephased σ) u (dephased σε) hε0 hε1 (by
      ext i j; by_cases hij : i = j <;> simp [dephased, dephase_apply, σε, u, Density.uniform, hij])
    have hY_le := vonNeumannEntropy_convex_comb_le (dephased (conjDensity U hU σ)) u
      (dephased (conjDensity U hU σε)) hε0 hε1 (by
      have hc : (conjDensity U hU σε).val = ((1 - ε : ℝ) : ℂ) • (conjDensity U hU σ).val
          + ((ε : ℝ) : ℂ) • u.val := by
        simp only [conjDensity, σε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 2
        exact congrArg Density.val hconj_u
      ext i j; by_cases hij : i = j
      · subst hij; simp [dephased, dephase_apply, hc, u, Density.uniform]
      · simp [dephased, dephase_apply, u, Density.uniform, hij])
    have hS_ge := vonNeumannEntropy_convex_comb_ge σ u σε hε0 hε1 rfl
    have hSu_nn := vonNeumannEntropy_nonneg u
    have hlb := hpos_bound σε hσε_pd
    simp only [noRefBudget] at hlb ⊢
    nlinarith
  have htend_ε : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have htend_rhs : Tendsto (fun n : ℕ =>
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
      (1 - ε) * noRefBudget U hU σ + ε * (2 * vonNeumannEntropy u)
        + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
      atTop (𝓝 (noRefBudget U hU σ)) := by
    have hcont : Continuous (fun ε : ℝ =>
        (1 - ε) * noRefBudget U hU σ + ε * (2 * vonNeumannEntropy u)
          + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε)) := by
      have h1 : Continuous fun ε : ℝ => Real.negMulLog (1 - ε) :=
        Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).add
        (continuous_const.mul (h1.add Real.continuous_negMulLog))
    have h0 := (hcont.tendsto 0).comp htend_ε
    have hval : (1 - (0 : ℝ)) * noRefBudget U hU σ + 0 * (2 * vonNeumannEntropy u)
        + 2 * (Real.negMulLog (1 - 0) + Real.negMulLog 0) = noRefBudget U hU σ := by
      simp [Real.negMulLog_one, Real.negMulLog_zero]
    rw [hval] at h0
    exact h0
  exact ge_of_tendsto htend_rhs (Eventually.of_forall hlim)

/-- **Reference ALT ladder at `β = Unit` reduces to the memoryless ALT ladder.** -/
theorem refLadderVal_unit_eq_ladderVal (U : Matrix α α ℂ)
    (σ τ : CQBlock α Unit) (hτ1 : τ.TraceOne) (k : ℕ) (hk : 1 ≤ k) :
    let sB : ℝ := (σ.marginal () ()).re
    let p : Anamnesis.Dist α :=
      ⟨fun x => ((σ.blocks x) () ()).re / sB,
       fun x => div_nonneg (by
          have h := (σ.posSemidef x).diag_nonneg (i := ())
          have hre : ((((σ.blocks x) () ()).re : ℝ) : ℂ) = (σ.blocks x) () () :=
            (σ.posSemidef x).1.coe_re_apply_self ()
          exact Complex.zero_le_real.mp (hre.symm ▸ h))
         (by
          have h : 0 < σ.marginal () () := σ.sumPosDef.diag_pos
          have hre : (((σ.marginal () ()).re : ℝ) : ℂ) = σ.marginal () () :=
            σ.sumPosDef.1.coe_re_apply_self ()
          exact (Complex.zero_lt_real.mp (hre.symm ▸ h)).le),
       by
         have hsB_pos : 0 < sB := by
           have h : 0 < σ.marginal () () := σ.sumPosDef.diag_pos
           have hre : (((σ.marginal () ()).re : ℝ) : ℂ) = σ.marginal () () :=
             σ.sumPosDef.1.coe_re_apply_self ()
           exact Complex.zero_lt_real.mp (hre.symm ▸ h)
         rw [← Finset.sum_div]
         have hsum : ∑ x : α, ((σ.blocks x) () ()).re = sB := by
           simp [sB, CQBlock.marginal, Complex.re_sum]
         rw [hsum, div_self hsB_pos.ne']⟩
    let q : Anamnesis.Dist α :=
      ⟨fun y => ((τ.blocks y) () ()).re,
       fun y => by
         have h := (τ.posSemidef y).diag_nonneg (i := ())
         have hre : ((((τ.blocks y) () ()).re : ℝ) : ℂ) = (τ.blocks y) () () :=
           (τ.posSemidef y).1.coe_re_apply_self ()
         exact Complex.zero_le_real.mp (hre.symm ▸ h),
       by
         have h := congrArg Complex.re hτ1
         simpa [CQBlock.marginal, Matrix.trace, Complex.re_sum] using h⟩
    refLadderVal U σ τ k = ladderVal U p q k := by
  intro sB p q
  have hsB_pos : 0 < sB := by
    have h : 0 < σ.marginal () () := σ.sumPosDef.diag_pos
    have hre : (((σ.marginal () ()).re : ℝ) : ℂ) = σ.marginal () () :=
      σ.sumPosDef.1.coe_re_apply_self ()
    exact Complex.zero_lt_real.mp (hre.symm ▸ h)
  have h1x1_pow : ∀ (M : Matrix Unit Unit ℂ) (hM : M.IsHermitian) (r : ℝ),
      matPow M r = Matrix.diagonal (fun _ : Unit =>
        (((if 0 < (M () ()).re then ((M () ()).re) ^ r else 0) : ℝ) : ℂ)) := fun M hM r => by
    have hM_diag : M = Matrix.diagonal (fun _ : Unit => (((M () ()).re : ℝ) : ℂ)) := by
      ext ⟨⟩ ⟨⟩; simp only [Matrix.diagonal_apply_eq]; exact (hM.coe_re_apply_self ()).symm
    conv_lhs => rw [hM_diag]
    exact matPow_diagonal_ofReal _ r
  -- Under (α × Unit) ≃ α, Γ * T corresponds to Dp * (Uᴴ * Dq * U)
  let e : α ≃ α × Unit := (Equiv.prodPUnit α).symm
  let Dp : Matrix α α ℂ :=
    Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  let Dq : Matrix α α ℂ :=
    Matrix.diagonal fun y => (((q.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  set sBinv := matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
  set Γ := blockDiagCQ fun x => sBinv * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ)) * sBinv
  set T := (Uᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ))
    * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
    * (U ⊗ₖ (1 : Matrix Unit Unit ℂ))
  have hΓT_sub : (Γ * T).submatrix e e = Dp * (Uᴴ * Dq * U) := by
    have hΓ_sub : Γ.submatrix e e = Dp := by
      ext x₁ x₂
      simp only [Γ, e, Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply, blockDiagCQ,
        Matrix.of_apply, Dp, Matrix.diagonal_apply]
      by_cases hx : x₁ = x₂
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl]
        rw [show sBinv = Matrix.diagonal (fun _ : Unit =>
            (((if 0 < sB then sB ^ (-(1 : ℝ) / (2 * (k : ℝ))) else 0) : ℝ) : ℂ)) from
          h1x1_pow σ.marginal σ.sumPosDef.1 _]
        rw [h1x1_pow (σ.blocks x₁) (σ.posSemidef x₁).1 _]
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ite_eq_left hsB_pos, p]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        refine congrArg ((↑) : ℝ → ℂ) ?_
        have hnn : 0 ≤ ((σ.blocks x₁) () ()).re := by
          have h := (σ.posSemidef x₁).diag_nonneg (i := ())
          have hre : ((((σ.blocks x₁) () ()).re : ℝ) : ℂ) = (σ.blocks x₁) () () :=
            (σ.posSemidef x₁).1.coe_re_apply_self ()
          exact Complex.zero_le_real.mp (hre.symm ▸ h)
        by_cases h0 : 0 < ((σ.blocks x₁) () ()).re
        · rw [ite_eq_left h0, Real.div_rpow h0.le hsB_pos.le,
            div_eq_mul_inv (((σ.blocks x₁) () ()).re ^ ((1 : ℝ) / (k : ℝ)))]
          have hsB_pow : sB ^ (-(1 : ℝ) / (2 * (k : ℝ))) * sB ^ (-(1 : ℝ) / (2 * (k : ℝ)))
              = (sB ^ ((1 : ℝ) / (k : ℝ)))⁻¹ := by
            rw [← Real.rpow_add hsB_pos,
              show -(1 : ℝ) / (2 * (k : ℝ)) + -(1 : ℝ) / (2 * (k : ℝ)) = -((1 : ℝ) / (k : ℝ)) by ring,
              Real.rpow_neg hsB_pos.le]
          calc sB ^ (-(1 : ℝ) / (2 * (k : ℝ))) * ((σ.blocks x₁) () ()).re ^ ((1 : ℝ) / (k : ℝ))
                * sB ^ (-(1 : ℝ) / (2 * (k : ℝ)))
              = ((σ.blocks x₁) () ()).re ^ ((1 : ℝ) / (k : ℝ))
                  * (sB ^ (-(1 : ℝ) / (2 * (k : ℝ))) * sB ^ (-(1 : ℝ) / (2 * (k : ℝ)))) := by ring
            _ = _ := by rw [hsB_pow]
        · have heq0 : ((σ.blocks x₁) () ()).re = 0 := le_antisymm (not_lt.mp h0) hnn
          have hk0 : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
          rw [ite_eq_right h0, heq0, zero_div, Real.zero_rpow hk0]; ring
      · simp [hx]
    have hT_sub : T.submatrix e e = Uᴴ * Dq * U := by
      ext x₁ x₂
      simp only [T, e, Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, blockDiagCQ, Matrix.of_apply,
        Matrix.one_apply_eq, mul_one, Fintype.sum_unique]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [ite_true]
        rw [h1x1_pow (τ.blocks y) (τ.posSemidef y).1 _]
        simp only [Matrix.diagonal_apply_eq]
        have hDq_mul : (∑ j : α, Uᴴ x₁ j * Dq j y)
            = Uᴴ x₁ y * (((q.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
          rw [← Matrix.mul_apply]; simp [Dq, Matrix.mul_diagonal]
        rw [hDq_mul]
        congr 1; congr 1; congr 1
        have hnn : 0 ≤ ((τ.blocks y) () ()).re := by
          have h := (τ.posSemidef y).diag_nonneg (i := ())
          have hre : ((((τ.blocks y) () ()).re : ℝ) : ℂ) = (τ.blocks y) () () :=
            (τ.posSemidef y).1.coe_re_apply_self ()
          exact Complex.zero_le_real.mp (hre.symm ▸ h)
        by_cases h0 : 0 < ((τ.blocks y) () ()).re
        · rw [ite_eq_left h0]
        · have heq0 : ((τ.blocks y) () ()).re = 0 := le_antisymm (not_lt.mp h0) hnn
          have hk0 : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
          rw [ite_eq_right h0]; change (0 : ℝ) = ((τ.blocks y) () ()).re ^ ((1 : ℝ) / (k : ℝ))
          rw [heq0, Real.zero_rpow hk0]
      · intro z _ hz; simp [hz]
      · simp
    have hmul : (Γ * T).submatrix e e = Γ.submatrix e e * T.submatrix e e := by
      ext x₁ x₂
      simp [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, e]
    rw [hmul, hΓ_sub, hT_sub]
  have hpow_sub : ((Γ * T) ^ k).submatrix e e = (Dp * (Uᴴ * Dq * U)) ^ k := by
    rw [← hΓT_sub]
    have hgen : ∀ n : ℕ, ((Γ * T) ^ n).submatrix e e = (Γ * T).submatrix e e ^ n := fun n => by
      induction n with
      | zero => ext x₁ x₂; by_cases h : x₁ = x₂ <;> simp [h, e]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext x₁ x₂
        simp [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, e]
    exact hgen k
  change ((Γ * T) ^ k).trace.re = ((Dp * (Uᴴ * Dq * U)) ^ k).trace.re
  congr 1
  rw [← hpow_sub]
  simp [Matrix.trace, Fintype.sum_prod_type, e]

/-- At trivial reference `β = Unit`, `refLadderConst U Unit k = ladderConst U k` for all `k ≥ 1`. -/
theorem refLadderConst_unit_eq_ladderConst [Nonempty α] (U : Matrix α α ℂ)
    (k : ℕ) (hk : 1 ≤ k) :
    refLadderConst U Unit k = ladderConst U k := by
  simp only [refLadderConst, ladderConst]
  congr 1
  ext r
  constructor
  · rintro ⟨σ, τ, hτ1, rfl⟩
    refine ⟨⟨_, _⟩, (refLadderVal_unit_eq_ladderVal U σ τ hτ1 k hk).symm⟩
  · rintro ⟨⟨p, q⟩, rfl⟩
    let σ : CQBlock α Unit :=
      { blocks := fun x => Matrix.of fun _ _ => (p.val x : ℂ)
        posSemidef := fun x => by
          have hdiag : (Matrix.of fun _ _ : Unit => (p.val x : ℂ))
              = Matrix.diagonal (fun _ : Unit => (p.val x : ℂ)) := by
            ext ⟨⟩ ⟨⟩; simp
          rw [hdiag]
          exact Matrix.PosSemidef.diagonal fun _ => Complex.zero_le_real.mpr (p.nonneg x)
        sumPosDef := by
          have hsum : (∑ x : α, Matrix.of fun _ _ : Unit => (p.val x : ℂ)) = 1 := by
            ext ⟨⟩ ⟨⟩
            simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply_eq,
              ← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one]
          rw [hsum]; exact Matrix.PosDef.one }
    let τ : CQBlock α Unit :=
      { blocks := fun y => Matrix.of fun _ _ => (q.val y : ℂ)
        posSemidef := fun y => by
          have hdiag : (Matrix.of fun _ _ : Unit => (q.val y : ℂ))
              = Matrix.diagonal (fun _ : Unit => (q.val y : ℂ)) := by
            ext ⟨⟩ ⟨⟩; simp
          rw [hdiag]
          exact Matrix.PosSemidef.diagonal fun _ => Complex.zero_le_real.mpr (q.nonneg y)
        sumPosDef := by
          have hsum : (∑ y : α, Matrix.of fun _ _ : Unit => (q.val y : ℂ)) = 1 := by
            ext ⟨⟩ ⟨⟩
            simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply_eq,
              ← Complex.ofReal_sum, q.sum_eq_one, Complex.ofReal_one]
          rw [hsum]; exact Matrix.PosDef.one }
    have hτ1 : τ.TraceOne := by
      simp only [CQBlock.TraceOne, CQBlock.marginal, τ, Matrix.trace, Matrix.diag_apply,
        Fintype.sum_unique, Matrix.sum_apply, Matrix.of_apply, ← Complex.ofReal_sum,
        q.sum_eq_one, Complex.ofReal_one]
    refine ⟨σ, τ, hτ1, ?_⟩
    have heq := refLadderVal_unit_eq_ladderVal U σ τ hτ1 k hk
    have hσm : (σ.marginal () ()).re = 1 := by
      simp [CQBlock.marginal, σ, Complex.re_sum, p.sum_eq_one]
    rw [heq]
    refine congrArg₂ (fun a b => ladderVal U a b k) ?_ ?_
    · ext x; simp [σ, hσm]
    · ext y; simp [τ]

/-- At trivial reference `β = Unit`, `refLadderLevel U Unit k = ladderLevel U k` for all `k ≥ 1`. -/
theorem refLadderLevel_unit_eq_ladderLevel [Nonempty α] (U : Matrix α α ℂ)
    (k : ℕ) (hk : 1 ≤ k) :
    refLadderLevel U Unit k = ladderLevel U k := by
  simp only [refLadderLevel, ladderLevel, refLadderConst_unit_eq_ladderConst U k hk]

/-- Conjugating a `CQBlock` by a unitary `V` on the reference register `β`. -/
def conjCQBlock (V : Matrix β β ℂ) (hV : IsUnitary V) (τ : CQBlock α β) : CQBlock α β where
  blocks y := V * τ.blocks y * Vᴴ
  posSemidef y := (τ.posSemidef y).mul_mul_conjTranspose_same V
  sumPosDef := by
    have hEq : (∑ y : α, V * τ.blocks y * Vᴴ) = V * τ.marginal * Vᴴ := by
      simp [CQBlock.marginal, Matrix.mul_sum, Matrix.sum_mul]
    rw [hEq]
    exact posDef_conj_unitary hV τ.sumPosDef

theorem conjCQBlock_traceOne (V : Matrix β β ℂ) (hV : IsUnitary V) (τ : CQBlock α β)
    (hτ1 : τ.TraceOne) : (conjCQBlock V hV τ).TraceOne := by
  have hEq : (conjCQBlock V hV τ).marginal = V * τ.marginal * Vᴴ := by
    simp [conjCQBlock, CQBlock.marginal, Matrix.mul_sum, Matrix.sum_mul]
  rw [CQBlock.TraceOne, hEq, Matrix.trace_mul_cycle, hV.2, Matrix.one_mul]
  exact hτ1

private lemma neg_log_le_refBudget_of_posDef [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k) {B : ℝ} (hB_pos : 0 < B)
    (hB : ∀ σ τ : CQBlock α β, τ.TraceOne → refLadderVal U σ τ k ≤ B)
    (ρ : Density (α × β)) (hρ : ρ.val.PosDef) :
    -Real.log B ≤ refBudget U hU ρ := by
    have hB_pd : (traceLeftDensity ρ).val.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (traceLeftDensity ρ).isHermitian ?_
      intro v hv
      have hsum : star v ⬝ᵥ ((traceLeftDensity ρ).val *ᵥ v)
          = ∑ x : α, star (fun p : α × β => if p.1 = x then v p.2 else 0)
              ⬝ᵥ (ρ.val *ᵥ (fun p : α × β => if p.1 = x then v p.2 else 0)) := by
        have hR : ∀ x : α,
            star (fun p : α × β => if p.1 = x then v p.2 else 0)
              ⬝ᵥ (ρ.val *ᵥ (fun p : α × β => if p.1 = x then v p.2 else 0))
            = ∑ b₁ : β, ∑ b₂ : β, star (v b₁) * (ρ.val (x, b₁) (x, b₂) * v b₂) := fun x => by
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
          rw [Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_eq_single x]
            · simp [Finset.mul_sum]
            · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [hx']
            · simp
          · intro x' _ hx'; exact Finset.sum_eq_zero fun b₁ _ => by simp [hx']
          · simp
        simp_rw [hR]
        simp only [dotProduct, Matrix.mulVec, traceLeftDensity, traceLeft_apply, Pi.star_apply,
          Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
      rw [hsum]
      obtain ⟨x₀⟩ := ‹Nonempty α›
      obtain ⟨b₀, hb₀⟩ : ∃ b : β, v b ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      have hterm_nn : ∀ x : α, 0 ≤ star (fun p : α × β => if p.1 = x then v p.2 else 0)
          ⬝ᵥ (ρ.val *ᵥ (fun p : α × β => if p.1 = x then v p.2 else 0)) := fun x =>
        ρ.posSemidef.dotProduct_mulVec_nonneg _
      have hterm_pos : 0 < star (fun p : α × β => if p.1 = x₀ then v p.2 else 0)
          ⬝ᵥ (ρ.val *ᵥ (fun p : α × β => if p.1 = x₀ then v p.2 else 0)) := by
        refine hρ.dotProduct_mulVec_pos ?_
        intro h0; exact hb₀ (by simpa using congrFun h0 (x₀, b₀))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      exact add_pos_of_pos_of_nonneg hterm_pos (Finset.sum_nonneg fun x _ => hterm_nn x)
    let σ : CQBlock α β := cqBlockOfX ρ hB_pd
    let τ : CQBlock α β := cqBlockOfY U hU ρ hB_pd
    have hτ1 : τ.TraceOne := by
      have hEq : τ.marginal = (traceLeftDensity (conjLeftDensity U hU ρ)).val := by
        ext b₁ b₂; simp [τ, cqBlockOfY, cqBlockOfX, CQBlock.marginal, traceLeftDensity, traceLeft_apply]
      rw [CQBlock.TraceOne, hEq]
      exact (traceLeftDensity (conjLeftDensity U hU ρ)).trace_eq_one
    have hσ_pd : ∀ x, (σ.blocks x).PosDef := fun x => by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (σ.posSemidef x).1 ?_
      intro v hv
      have hq : star v ⬝ᵥ (σ.blocks x *ᵥ v)
          = star (fun p : α × β => if p.1 = x then v p.2 else 0)
              ⬝ᵥ (ρ.val *ᵥ (fun p : α × β => if p.1 = x then v p.2 else 0)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, σ, cqBlockOfX,
          Matrix.of_apply]
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [hx']
          · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun b₁ _ => by simp [hx']
        · simp
      rw [hq]
      obtain ⟨b₀, hb₀⟩ : ∃ b : β, v b ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      exact hρ.dotProduct_mulVec_pos (fun h0 => hb₀ (by simpa using congrFun h0 (x, b₀)))
    have hρY_pd : (conjLeftDensity U hU ρ).val.PosDef :=
      posDef_conj_unitary (isUnitary_kronecker hU (isUnitary_one (α := β))) hρ
    have hτ_pd : ∀ y, (τ.blocks y).PosDef := fun y => by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (τ.posSemidef y).1 ?_
      intro v hv
      have hq : star v ⬝ᵥ (τ.blocks y *ᵥ v)
          = star (fun p : α × β => if p.1 = y then v p.2 else 0)
              ⬝ᵥ ((conjLeftDensity U hU ρ).val *ᵥ (fun p : α × β => if p.1 = y then v p.2 else 0)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, τ, cqBlockOfY,
          cqBlockOfX, Matrix.of_apply]
        rw [Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [hx']
          · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun b₁ _ => by simp [hx']
        · simp
      rw [hq]
      obtain ⟨b₀, hb₀⟩ : ∃ b : β, v b ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      exact hρY_pd.dotProduct_mulVec_pos (fun h0 => hb₀ (by simpa using congrFun h0 (y, b₀)))
    -- Define A = σ_XB, Bmat = I ⊗ σ_B^{-1}, C = (Uᴴ ⊗ I) τ_YB (U ⊗ I)
    set A : Matrix (α × β) (α × β) ℂ := blockDiagCQ σ.blocks with hA_def
    set Bmat : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ matPow σ.marginal (-1) with hBmat_def
    set U1 : Matrix (α × β) (α × β) ℂ := U ⊗ₖ (1 : Matrix β β ℂ) with hU1_def
    have hU1 : IsUnitary U1 := isUnitary_kronecker hU isUnitary_one
    set C : Matrix (α × β) (α × β) ℂ := U1ᴴ * blockDiagCQ τ.blocks * U1 with hC_def
    have hA_pd : A.PosDef := blockDiagCQ_posDef hσ_pd
    have hBmat_pd : Bmat.PosDef := by
      have hEq : Bmat = blockDiagCQ (fun _ : α => matPow σ.marginal (-1)) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [hBmat_def, blockDiagCQ, hx]
      rw [hEq]; exact blockDiagCQ_posDef (fun _ => matPow_posDef σ.sumPosDef (-1))
    have hC_pd : C.PosDef := posDef_conj_unitary' hU1 (blockDiagCQ_posDef hτ_pd)
    -- Relate matLog A + matLog Bmat + matLog C to H in refBudget_ge_gibbs
    have hA_eq : A = (measXDensity ρ).val := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;>
        simp [hA_def, σ, cqBlockOfX, blockDiagCQ, measXDensity, dephaseLeftDensity, dephaseLeft, hx]
    have hσB_eq : σ.marginal = (traceLeftDensity ρ).val := by
      ext b₁ b₂; simp [σ, cqBlockOfX, CQBlock.marginal, traceLeftDensity, traceLeft_apply]
    have hBmat_log : matLog Bmat = -((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val) := by
      have hEq : Bmat = blockDiagCQ (fun _ : α => matPow σ.marginal (-1)) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [hBmat_def, blockDiagCQ, hx]
      have hneg : matLog (matPow σ.marginal (-1)) = -matLog σ.marginal := by
        have hpd : σ.marginal.PosDef := σ.sumPosDef
        have hHneg : (((-1 : ℝ) : ℂ) • matLog σ.marginal).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            (matLog_isHermitian hpd.1).eq]
        rw [← matExp_smul_matLog hpd (-1), matLog_matExp hHneg]
        simp
      rw [hEq, matLog_blockDiagCQ (fun _ => matPow_isHermitian _ _)]
      simp_rw [hneg, hσB_eq]
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
    have hC_log : matLog C = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val * (U ⊗ₖ (1 : Matrix β β ℂ)) := by
      have hC_eq : C = U1ᴴ * (measYDensity U hU ρ).val * (U1ᴴ)ᴴ := by
        have hτ_eq : blockDiagCQ τ.blocks = (measYDensity U hU ρ).val := by
          ext ⟨y₁, b₁⟩ ⟨y₂, b₂⟩; by_cases hy : y₁ = y₂ <;>
            simp [τ, cqBlockOfY, cqBlockOfX, blockDiagCQ, measYDensity, dephaseLeftDensity, dephaseLeft, hy]
        simp [hC_def, hτ_eq]
      rw [hC_eq, matLog_conj_unitary hU1.conjTranspose (measYDensity U hU ρ).isHermitian,
        Matrix.conjTranspose_conjTranspose]
      simp [hU1_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    -- Show on the Re z = 1 line, ((Mtᴴ * Mt)^k).trace.re = refLadderVal U σ (conjCQBlock Vt τ) k ≤ B!
    have hline : ∀ t : ℝ,
        let Mt : Matrix (α × β) (α × β) ℂ :=
          matCPow A hA_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
            * matCPow Bmat hBmat_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
            * matCPow C hC_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
        ((Mtᴴ * Mt) ^ k).trace.re ≤ B := by
      intro t Mt
      have hsplit : (1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)
          = (((1 / (2 * (k : ℝ)) : ℝ) : ℂ)) + (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      set UA := matCPow A hA_pd (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      set UB := matCPow Bmat hBmat_pd (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      set UC := matCPow C hC_pd (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      have hUA := matCPow_pureImag_isUnitary hA_pd (t / (2 * (k : ℝ)))
      have hUC := matCPow_pureImag_isUnitary hC_pd (t / (2 * (k : ℝ)))
      set Vt : Matrix β β ℂ := matCPow (matPow σ.marginal (-1)) (matPow_posDef σ.sumPosDef (-1))
        (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      have hVt : IsUnitary Vt := matCPow_pureImag_isUnitary (matPow_posDef σ.sumPosDef (-1)) (t / (2 * (k : ℝ)))
      have hUB_eq : UB = (1 : Matrix α α ℂ) ⊗ₖ Vt := by
        have hB_blk : Bmat = blockDiagCQ (fun _ : α => matPow σ.marginal (-1)) := by
          ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [hBmat_def, blockDiagCQ, hx]
        have hB_pd1 : (matPow σ.marginal (-1)).PosDef := matPow_posDef σ.sumPosDef (-1)
        have hEq := matCPow_eq_of_eq hB_blk hBmat_pd
          (blockDiagCQ_posDef fun _ => hB_pd1)
          (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
        rw [show UB = matCPow Bmat hBmat_pd (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) from rfl,
          hEq, matCPow_blockDiagCQ (fun _ => hB_pd1)]
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx, Vt]
      have hUB_unit : IsUnitary UB := by rw [hUB_eq]; exact isUnitary_kronecker isUnitary_one hVt
      let τt : CQBlock α β := conjCQBlock Vt hVt τ
      have hτt1 : τt.TraceOne := conjCQBlock_traceOne Vt hVt τ hτ1
      set A0 := matPow A (1 / (2 * (k : ℝ)))
      set B0 := matPow Bmat (1 / (2 * (k : ℝ)))
      set C0 := matPow C (1 / (2 * (k : ℝ)))
      set Ct0 := UB * C0 * UBᴴ
      have hMt_eq : Mt = UA * (A0 * B0 * Ct0) * (UB * UC) := by
        have hA_f : matCPow A hA_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = UA * A0 := by
          rw [hsplit, add_comm, matCPow_add hA_pd, matCPow_ofReal]
        have hB_f : matCPow Bmat hBmat_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = B0 * UB := by
          rw [hsplit, matCPow_add hBmat_pd, matCPow_ofReal]
        have hC_f : matCPow C hC_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = C0 * UC := by
          rw [hsplit, matCPow_add hC_pd, matCPow_ofReal]
        change matCPow A hA_pd _ * matCPow Bmat hBmat_pd _ * matCPow C hC_pd _ = _
        rw [hA_f, hB_f, hC_f]
        calc UA * A0 * (B0 * UB) * (C0 * UC)
            = UA * (A0 * B0 * (UB * C0 * (UBᴴ * UB))) * UC := by
              rw [hUB_unit.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = UA * (A0 * B0 * Ct0) * (UB * UC) := by simp only [Ct0, Matrix.mul_assoc]
      have hUBUC : IsUnitary (UB * UC) := by
        refine ⟨?_, ?_⟩
        · rw [Matrix.conjTranspose_mul]
          calc UB * UC * (UCᴴ * UBᴴ) = UB * (UC * UCᴴ) * UBᴴ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hUC.1, Matrix.mul_one, hUB_unit.1]
        · rw [Matrix.conjTranspose_mul]
          calc UCᴴ * UBᴴ * (UB * UC) = UCᴴ * (UBᴴ * UB) * UC := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hUB_unit.2, Matrix.mul_one, hUC.2]
      set M0 := A0 * B0 * Ct0
      have hpow_tr : ((Mtᴴ * Mt) ^ k).trace = ((M0ᴴ * M0) ^ k).trace := by
        rw [hMt_eq]; exact trace_pow_unitary_sand_eq hUA hUBUC k
      have hM0_ref : ((M0ᴴ * M0) ^ k).trace.re = refLadderVal U σ τt k := by
        have hA0_h : A0ᴴ = A0 := (matPow_isHermitian A _).eq
        have hB0_h : B0ᴴ = B0 := (matPow_isHermitian Bmat _).eq
        have hC0_h : C0ᴴ = C0 := (matPow_isHermitian C _).eq
        have hCt0_h : Ct0ᴴ = Ct0 := by
          simp only [Ct0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hC0_h, Matrix.mul_assoc]
        have hG0 : M0ᴴ * M0 = Ct0 * (B0 * (A0 * A0) * B0) * Ct0 := by
          simp only [M0, Matrix.conjTranspose_mul, hA0_h, hB0_h, hCt0_h, Matrix.mul_assoc]
        set Γ := B0 * (A0 * A0) * B0
        set Tt := Ct0 * Ct0
        have hcyc : ((Ct0 * Γ * Ct0) ^ k).trace = ((Γ * Tt) ^ k).trace :=
          trace_pow_sandwich_eq Γ Ct0 k hk
        have hΓ_eq : Γ = blockDiagCQ (fun x =>
            matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
              * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
              * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))) := by
          have hAA : A0 * A0 = blockDiagCQ (fun x => matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))) := by
            rw [show A0 = matPow A (1 / (2 * (k : ℝ))) from rfl, ← matPow_add hA_pd.posSemidef,
              show 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring,
              hA_def, matPow_blockDiagCQ (fun x => (hσ_pd x).1)]
          have hB0_eq : B0 = blockDiagCQ (fun _ : α => matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))) := by
            have hB_blk : Bmat = blockDiagCQ (fun _ : α => matPow σ.marginal (-1)) := by
              ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [hBmat_def, blockDiagCQ, hx]
            rw [show B0 = matPow Bmat (1 / (2 * (k : ℝ))) from rfl, hB_blk,
              matPow_blockDiagCQ (fun _ => matPow_isHermitian _ _)]
            congr 1; funext _
            have hpd : σ.marginal.PosDef := σ.sumPosDef
            rw [matPow_matPow hpd (-1) (1 / (2 * (k : ℝ)))]
            congr 1; ring
          rw [show Γ = B0 * (A0 * A0) * B0 from rfl, hB0_eq, hAA, blockDiagCQ_mul, blockDiagCQ_mul]
        have hTt_eq : Tt = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
            * blockDiagCQ (fun y => matPow (τt.blocks y) ((1 : ℝ) / (k : ℝ)))
            * (U ⊗ₖ (1 : Matrix β β ℂ)) := by
          have hCC : Ct0 * Ct0 = UB * (C0 * C0) * UBᴴ := by
            simp only [Ct0]
            calc UB * C0 * UBᴴ * (UB * C0 * UBᴴ)
                = UB * C0 * (UBᴴ * UB) * C0 * UBᴴ := by simp only [Matrix.mul_assoc]
              _ = UB * (C0 * C0) * UBᴴ := by rw [hUB_unit.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          have hC0C0 : C0 * C0 = U1ᴴ * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * U1 := by
            rw [show C0 = matPow C (1 / (2 * (k : ℝ))) from rfl, ← matPow_add hC_pd.posSemidef,
              show 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring]
            have hC_eq : C = U1ᴴ * blockDiagCQ τ.blocks * (U1ᴴ)ᴴ := by simp [hC_def]
            rw [hC_eq, matPow_conj_unitary hU1.conjTranspose (blockDiagCQ_isHermitian fun y => (hτ_pd y).1),
              Matrix.conjTranspose_conjTranspose, matPow_blockDiagCQ (fun y => (hτ_pd y).1)]
          have hcomm1 : UB * U1ᴴ = U1ᴴ * UB := by
            rw [hUB_eq, hU1_def]; simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          have hcomm2 : U1 * UBᴴ = UBᴴ * U1 := by
            rw [hUB_eq, hU1_def]; simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          have hconj_blk : UB * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * UBᴴ
              = blockDiagCQ (fun y => matPow (τt.blocks y) ((1 : ℝ) / (k : ℝ))) := by
            have hUB_blk : UB = blockDiagCQ (fun _ : α => Vt) := by
              rw [hUB_eq]; ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
            have hUBH_blk : UBᴴ = blockDiagCQ (fun _ : α => Vtᴴ) := by
              rw [hUB_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
              ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
            rw [hUBH_blk, hUB_blk, blockDiagCQ_mul, blockDiagCQ_mul]
            congr 1; funext y
            exact (matPow_conj_unitary hVt (hτ_pd y).1 _).symm
          rw [show Tt = Ct0 * Ct0 from rfl, hCC, hC0C0]
          calc UB * (U1ᴴ * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * U1) * UBᴴ
              = (UB * U1ᴴ) * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * (U1 * UBᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = U1ᴴ * (UB * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * UBᴴ) * U1 := by
                rw [hcomm1, hcomm2]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [hconj_blk, hU1_def]; simp [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [hG0, hcyc, hΓ_eq, hTt_eq]; rfl
      rw [hpow_tr, hM0_ref]
      exact hB σ τt hτt1
    have htrot := tendsto_trace_symm_trotter_three hA_pd hBmat_pd hC_pd
    have hZ_le_raw : (matExp (matLog A + matLog Bmat + matLog C)).trace.re ≤ B := by
      refine le_of_tendsto htrot ?_
      rw [eventually_atTop]
      refine ⟨k, fun m hm => hadamard_trotter_step_le hA_pd hBmat_pd hC_pd hk (by omega) hB_pos.le hline⟩
    have hZ_le : (matExp (matLog (measXDensity ρ).val
          - ((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)
          + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace.re
        ≤ B := by
      rw [sub_eq_add_neg, ← hA_eq, ← hBmat_log, ← hC_log]
      exact hZ_le_raw
    have hH_herm : (matLog (measXDensity ρ).val
        - ((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)
        + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val * (U ⊗ₖ (1 : Matrix β β ℂ))).IsHermitian := by
      have h1 := matLog_isHermitian (measXDensity ρ).isHermitian
      have h2 : (((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (matLog_isHermitian (traceLeftDensity ρ).isHermitian).eq]
      have h3 : ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ).val
          * (U ⊗ₖ (1 : Matrix β β ℂ))).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
          (matLog_isHermitian (measYDensity U hU ρ).isHermitian).eq, Matrix.mul_assoc]
      exact (h1.sub h2).add h3
    have hZ_pos := trace_matExp_pos hH_herm
    exact (neg_le_neg (Real.log_le_log hZ_pos hZ_le)).trans (refBudget_ge_gibbs U hU ρ)

/-- **Theorem 27 (Reference ALT ladder lower-bounds `assistedPrice`):**
If `refLadderVal U σ τ k ≤ B` for every `σ, τ : CQBlock α β` with `τ.TraceOne` (and `0 < B`),
then `-Real.log B ≤ assistedPrice U hU β`. In particular, when the `refLadderVal` set is bounded
above by `refLadderConst U β k`, `refLadderLevel U β k ≤ assistedPrice U hU β`. -/
theorem neg_log_le_assistedPrice_of_refLadderVal_le [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k) {B : ℝ} (hB_pos : 0 < B)
    (hB : ∀ σ τ : CQBlock α β, τ.TraceOne → refLadderVal U σ τ k ≤ B) :
    -Real.log B ≤ assistedPrice U hU β := by
  have hpos_bound : ∀ ρ : Density (α × β), ρ.val.PosDef → -Real.log B ≤ refBudget U hU ρ :=
    neg_log_le_refBudget_of_posDef U hU k hk hB_pos hB
  -- Pass from PosDef ρ to arbitrary ρ : Density (α × β) via ρ_ε = (1 - ε) ρ + ε · uniform
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨ρ, rfl⟩
  let u : Density (α × β) := Density.uniform (α × β)
  have hu_pd : u.val.PosDef := by
    have hdiag : u.val = Matrix.diagonal (fun _ : α × β => (((Fintype.card (α × β) : ℝ)⁻¹ : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [u, Density.uniform, hij]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.mpr (by positivity)
  have hlim : ∀ n : ℕ,
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹;
      -Real.log B ≤ (1 - ε) * refBudget U hU ρ
        + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε) := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < n + 2)
    let ρε : Density (α × β) :=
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
      rw [h1, h2]; exact posSemidef_add_posDef (ρ.posSemidef.smul (by linarith)) (hu_pd.smul hε0)
    have hconj_u : conjLeftDensity U hU u = u := by
      apply Density.ext
      have hU1 := isUnitary_kronecker hU (isUnitary_one (α := β))
      change (U ⊗ₖ (1 : Matrix β β ℂ)) * (((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) • (1 : Matrix (α × β) (α × β) ℂ))
        * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1.1]; rfl
    have hX_le := vonNeumannEntropy_convex_comb_le (measXDensity ρ) u (measXDensity ρε) hε0 hε1 (by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;>
        simp [measXDensity, dephaseLeftDensity, dephaseLeft, ρε, u, Density.uniform, hx])
    have hY_le := vonNeumannEntropy_convex_comb_le (measYDensity U hU ρ) u (measYDensity U hU ρε) hε0 hε1 (by
      have hc : (conjLeftDensity U hU ρε).val = ((1 - ε : ℝ) : ℂ) • (conjLeftDensity U hU ρ).val
          + ((ε : ℝ) : ℂ) • u.val := by
        simp only [conjLeftDensity, ρε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 2; exact congrArg Density.val hconj_u
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂
      · subst hx; simp [measYDensity, dephaseLeftDensity, dephaseLeft, hc, u, Density.uniform]
      · simp [measYDensity, dephaseLeftDensity, dephaseLeft, u, Density.uniform, hx])
    have hB_ge := vonNeumannEntropy_convex_comb_ge (traceLeftDensity ρ) (traceLeftDensity u)
      (traceLeftDensity ρε) hε0 hε1 (by
      ext b₁ b₂
      simp [traceLeftDensity, traceLeft_apply, ρε, Finset.sum_add_distrib, ← Finset.mul_sum])
    have hAB_ge := vonNeumannEntropy_convex_comb_ge ρ u ρε hε0 hε1 rfl
    have hSu_nn := vonNeumannEntropy_nonneg u
    have hSuB_nn := vonNeumannEntropy_nonneg (traceLeftDensity u)
    have hlb := hpos_bound ρε hρε_pd
    simp only [refBudget] at hlb ⊢
    nlinarith
  have htend_ε : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have htend_rhs : Tendsto (fun n : ℕ =>
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
      (1 - ε) * refBudget U hU ρ + ε * (2 * vonNeumannEntropy u)
        + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
      atTop (𝓝 (refBudget U hU ρ)) := by
    have hcont : Continuous (fun ε : ℝ =>
        (1 - ε) * refBudget U hU ρ + ε * (2 * vonNeumannEntropy u)
          + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε)) := by
      have h1 : Continuous fun ε : ℝ => Real.negMulLog (1 - ε) :=
        Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).add
        (continuous_const.mul (h1.add Real.continuous_negMulLog))
    have h0 := (hcont.tendsto 0).comp htend_ε
    have hval : (1 - (0 : ℝ)) * refBudget U hU ρ + 0 * (2 * vonNeumannEntropy u)
        + 2 * (Real.negMulLog (1 - 0) + Real.negMulLog 0) = refBudget U hU ρ := by
      simp [Real.negMulLog_one, Real.negMulLog_zero]
    rw [hval] at h0
    exact h0
  exact ge_of_tendsto htend_rhs (Eventually.of_forall hlim)

/-- Conditional form of Theorem 27 (unconditional version without `hbdd`/`hpos` is proved in
`Synora.QuantumGainLieb.refLadderLevel_le_assistedPrice`). -/
theorem refLadderLevel_le_assistedPrice_of_bdd [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k)
    (hbdd : BddAbove { r : ℝ | ∃ σ τ : CQBlock α β, τ.TraceOne ∧ r = refLadderVal U σ τ k })
    (hpos : 0 < refLadderConst U β k) :
    refLadderLevel U β k ≤ assistedPrice U hU β :=
  neg_log_le_assistedPrice_of_refLadderVal_le U hU k hk hpos fun σ τ hτ1 =>
    le_csSup hbdd ⟨σ, τ, hτ1, rfl⟩

/-! ### Branch-wise `(f)_{2k}` vs. `(g)_{2k}` Saving Cap -/

/-- When `σ.marginal = (1 / |β|) I_β` (maximally mixed reference `ρ_B = I/d_B`),
`refLadderVal U σ τ k = |β| * branchLadderVal U σ τ k`. -/
theorem refLadderVal_eq_card_mul_branchLadderVal [Nonempty β]
    (U : Matrix α α ℂ) (σ τ : CQBlock α β) (k : ℕ) (hk : 1 ≤ k)
    (hσB : σ.marginal = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ)) :
    refLadderVal U σ τ k = (Fintype.card β : ℝ) * branchLadderVal U σ τ k := by
  have hd_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsBinv : matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
      = ((((Fintype.card β : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)) • (1 : Matrix β β ℂ) := by
    have hdiag : σ.marginal = Matrix.diagonal (fun _ : β => (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ)) := by
      rw [hσB]; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, matPow_diagonal_ofReal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, ite_eq_left (inv_pos.mpr hd_pos)]
      refine congrArg ((↑) : ℝ → ℂ) ?_
      rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
      congr 1; ring
    · simp [hij]
  set c : ℝ := (Fintype.card β : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))
  have hΓ_eq : (blockDiagCQ fun x =>
        matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
          * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
          * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))))
      = (((c * c : ℝ) : ℂ)) • blockDiagCQ (fun x => matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))) := by
    have hblk : ∀ x : α,
        matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
          * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
          * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
        = (((c * c : ℝ) : ℂ)) • matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ)) := fun x => by
      rw [hsBinv]
      simp only [c, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        Complex.ofReal_mul]
    simp_rw [hblk]
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
  have hcck : (c * c) ^ k = (Fintype.card β : ℝ) := by
    simp only [c, ← Real.rpow_add hd_pos,
      show (1 : ℝ) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
  simp only [refLadderVal, branchLadderVal, hΓ_eq, Matrix.smul_mul, smul_pow, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_pow, hcck]
  simp

private lemma branch_gibbs_le_branchLadderVal_of_posDef [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k)
    (ρ' : Density (α × β)) (hρ' : ρ'.val.PosDef) (hB' : (traceLeftDensity ρ').val.PosDef) :
    (matExp (matLog (measXDensity ρ').val
      + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ').val
          * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace.re
    ≤ branchLadderVal U (cqBlockOfX ρ' hB') (cqBlockOfY U hU ρ' hB') k := by
    let σ' := cqBlockOfX ρ' hB'
    let τ' := cqBlockOfY U hU ρ' hB'
    have hσ'_pd : ∀ x, (σ'.blocks x).PosDef := fun x => by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (σ'.posSemidef x).1 ?_
      intro v hv
      have hq : star v ⬝ᵥ (σ'.blocks x *ᵥ v)
          = star (fun p : α × β => if p.1 = x then v p.2 else 0)
              ⬝ᵥ (ρ'.val *ᵥ (fun p : α × β => if p.1 = x then v p.2 else 0)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, σ', cqBlockOfX,
          Matrix.of_apply]
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [hx']
          · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun b₁ _ => by simp [hx']
        · simp
      rw [hq]
      obtain ⟨b₀, hb₀⟩ : ∃ b : β, v b ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      exact hρ'.dotProduct_mulVec_pos (fun h0 => hb₀ (by simpa using congrFun h0 (x, b₀)))
    have hρ'Y_pd : (conjLeftDensity U hU ρ').val.PosDef :=
      posDef_conj_unitary (isUnitary_kronecker hU (isUnitary_one (α := β))) hρ'
    have hτ'_pd : ∀ y, (τ'.blocks y).PosDef := fun y => by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (τ'.posSemidef y).1 ?_
      intro v hv
      have hq : star v ⬝ᵥ (τ'.blocks y *ᵥ v)
          = star (fun p : α × β => if p.1 = y then v p.2 else 0)
              ⬝ᵥ ((conjLeftDensity U hU ρ').val *ᵥ (fun p : α × β => if p.1 = y then v p.2 else 0)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, τ', cqBlockOfY,
          cqBlockOfX, Matrix.of_apply]
        rw [Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [hx']
          · simp
        · intro x' _ hx'; exact Finset.sum_eq_zero fun b₁ _ => by simp [hx']
        · simp
      rw [hq]
      obtain ⟨b₀, hb₀⟩ : ∃ b : β, v b ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      exact hρ'Y_pd.dotProduct_mulVec_pos (fun h0 => hb₀ (by simpa using congrFun h0 (y, b₀)))
    set A := blockDiagCQ σ'.blocks with hA_def
    set U1 := U ⊗ₖ (1 : Matrix β β ℂ) with hU1_def
    have hU1 : IsUnitary U1 := isUnitary_kronecker hU isUnitary_one
    set C := U1ᴴ * blockDiagCQ τ'.blocks * U1 with hC_def
    have hA_pd : A.PosDef := blockDiagCQ_posDef hσ'_pd
    have hC_pd : C.PosDef := posDef_conj_unitary' hU1 (blockDiagCQ_posDef hτ'_pd)
    have hA_eq : A = (measXDensity ρ').val := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;>
        simp [hA_def, σ', cqBlockOfX, blockDiagCQ, measXDensity, dephaseLeftDensity, dephaseLeft, hx]
    have hC_log : matLog C = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ').val
        * (U ⊗ₖ (1 : Matrix β β ℂ)) := by
      have hτ_eq : blockDiagCQ τ'.blocks = (measYDensity U hU ρ').val := by
        ext ⟨y₁, b₁⟩ ⟨y₂, b₂⟩; by_cases hy : y₁ = y₂ <;>
          simp [τ', cqBlockOfY, cqBlockOfX, blockDiagCQ, measYDensity, dephaseLeftDensity, dephaseLeft, hy]
      have hC_eq : C = U1ᴴ * (measYDensity U hU ρ').val * (U1ᴴ)ᴴ := by simp [hC_def, hτ_eq]
      rw [hC_eq, matLog_conj_unitary hU1.conjTranspose (measYDensity U hU ρ').isHermitian,
        Matrix.conjTranspose_conjTranspose]
      simp [hU1_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hline : ∀ t : ℝ,
        let Mt : Matrix (α × β) (α × β) ℂ :=
          matCPow A hA_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
            * matCPow 1 Matrix.PosDef.one ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
            * matCPow C hC_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
        ((Mtᴴ * Mt) ^ k).trace.re ≤ branchLadderVal U σ' τ' k := by
      intro t Mt
      have hsplit : (1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)
          = (((1 / (2 * (k : ℝ)) : ℝ) : ℂ)) + (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      set UA := matCPow A hA_pd (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      set UC := matCPow C hC_pd (((t / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      have hUA := matCPow_pureImag_isUnitary hA_pd (t / (2 * (k : ℝ)))
      have hUC := matCPow_pureImag_isUnitary hC_pd (t / (2 * (k : ℝ)))
      set A0 := matPow A (1 / (2 * (k : ℝ)))
      set C0 := matPow C (1 / (2 * (k : ℝ)))
      set M0 := A0 * C0
      have hMt_eq : Mt = UA * M0 * UC := by
        have hA_f : matCPow A hA_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = UA * A0 := by
          rw [hsplit, add_comm, matCPow_add hA_pd, matCPow_ofReal]
        have hC_f : matCPow C hC_pd ((1 + (t : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ)) = C0 * UC := by
          rw [hsplit, matCPow_add hC_pd, matCPow_ofReal]
        change matCPow A hA_pd _ * matCPow 1 _ _ * matCPow C hC_pd _ = _
        rw [matCPow_one_eq_one, Matrix.mul_one, hA_f, hC_f]
        simp only [M0, Matrix.mul_assoc]
      have hpow_tr : ((Mtᴴ * Mt) ^ k).trace = ((M0ᴴ * M0) ^ k).trace := by
        rw [hMt_eq]; exact trace_pow_unitary_sand_eq hUA hUC k
      have hM0_br : ((M0ᴴ * M0) ^ k).trace.re = branchLadderVal U σ' τ' k := by
        have hG0 : M0ᴴ * M0 = C0 * (A0 * A0) * C0 := by
          have hA0h : A0ᴴ = A0 := (matPow_isHermitian A _).eq
          have hC0h : C0ᴴ = C0 := (matPow_isHermitian C _).eq
          simp only [M0, Matrix.conjTranspose_mul, hA0h, hC0h, Matrix.mul_assoc]
        have hcyc : ((C0 * (A0 * A0) * C0) ^ k).trace = (((A0 * A0) * (C0 * C0)) ^ k).trace :=
          trace_pow_sandwich_eq (A0 * A0) C0 k hk
        have hAA : A0 * A0 = blockDiagCQ (fun x => matPow (σ'.blocks x) ((1 : ℝ) / (k : ℝ))) := by
          rw [show A0 = matPow A (1 / (2 * (k : ℝ))) from rfl, ← matPow_add hA_pd.posSemidef,
            show (1 : ℝ) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring, hA_def]
          exact matPow_blockDiagCQ (fun x => (hσ'_pd x).1) _
        have hCC : C0 * C0 = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
            * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
            * (U ⊗ₖ (1 : Matrix β β ℂ)) := by
          rw [show C0 = matPow C (1 / (2 * (k : ℝ))) from rfl, ← matPow_add hC_pd.posSemidef,
            show (1 : ℝ) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring]
          have hC_eq : C = U1ᴴ * blockDiagCQ τ'.blocks * (U1ᴴ)ᴴ := by simp [hC_def]
          rw [hC_eq, matPow_conj_unitary hU1.conjTranspose (blockDiagCQ_isHermitian fun y => (hτ'_pd y).1),
            Matrix.conjTranspose_conjTranspose, matPow_blockDiagCQ (fun y => (hτ'_pd y).1)]
          simp [hU1_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [hG0, hcyc, hAA, hCC]; rfl
      rw [hpow_tr, hM0_br]
    have hbr_nn : 0 ≤ branchLadderVal U σ' τ' k := by
      have h0 := hline 0
      dsimp only at h0
      set M0 := matCPow A hA_pd ((1 + ((0 : ℝ) : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
          * matCPow 1 Matrix.PosDef.one ((1 + ((0 : ℝ) : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
          * matCPow C hC_pd ((1 + ((0 : ℝ) : ℂ) * Complex.I) / ((2 * (k : ℝ)) : ℂ))
      have hnn : 0 ≤ ((M0ᴴ * M0) ^ k).trace.re := by
        rw [← sum_gram_rpow_eq_trace_pow M0 k hk]
        exact Finset.sum_nonneg fun i _ =>
          Real.rpow_nonneg (M0.posSemidef_conjTranspose_mul_self.eigenvalues_nonneg i) _
      exact hnn.trans h0
    have htrot := tendsto_trace_symm_trotter_three hA_pd Matrix.PosDef.one hC_pd
    have hZ_le_raw : (matExp (matLog A + matLog (1 : Matrix (α × β) (α × β) ℂ) + matLog C)).trace.re
        ≤ branchLadderVal U σ' τ' k := by
      refine le_of_tendsto htrot ?_
      rw [eventually_atTop]
      refine ⟨k, fun m hm => hadamard_trotter_step_le hA_pd Matrix.PosDef.one hC_pd hk (by omega) hbr_nn hline⟩
    rw [hA_eq, matLog_one, add_zero, hC_log] at hZ_le_raw
    exact hZ_le_raw

private lemma matPow_convex_one_continuous {β : Type} [Fintype β] [DecidableEq β]
    (k : ℕ) (hk : 1 ≤ k) (M : Matrix β β ℂ) (hM : M.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    ∃ F : ℝ → Matrix β β ℂ,
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        F ε = matPow (((1 - ε : ℝ) : ℂ) • M + ((ε * c : ℝ) : ℂ) • (1 : Matrix β β ℂ)) ((1 : ℝ) / (k : ℝ))) ∧
      (∀ i j : β, Continuous fun ε => F ε i j) := by
  set W := (hM.1.eigenvectorUnitary : Matrix β β ℂ)
  have hW1 : W * star W = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hW2 : star W * W = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  let f : ℝ → β → ℝ := fun ε i =>
    (((1 - ε) * hM.1.eigenvalues i + ε * c) ^ ((1 : ℝ) / (k : ℝ)))
  let F : ℝ → Matrix β β ℂ := fun ε =>
    W * Matrix.diagonal (fun i => ((f ε i : ℝ) : ℂ)) * star W
  refine ⟨F, ?_, ?_⟩
  · intro ε hε0 hε1
    have hMε : ((1 - ε : ℝ) : ℂ) • M + ((ε * c : ℝ) : ℂ) • (1 : Matrix β β ℂ)
        = W * Matrix.diagonal (fun i => (((1 - ε) * hM.1.eigenvalues i + ε * c : ℝ) : ℂ)) * star W := by
      have hMspec : M = W * Matrix.diagonal (fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) * star W :=
        (cfc_id' ℝ M hM.1).symm.trans (cfc_eq_conj_diagonal hM.1 id)
      have h1spec : (1 : Matrix β β ℂ) = W * Matrix.diagonal (fun _ : β => ((1 : ℝ) : ℂ)) * star W := by
        simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hW1]
      conv_lhs => rw [hMspec, h1spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_add, Complex.ofReal_mul]
      · simp [hij]
    have hW_unit : IsUnitary W := ⟨hW1, hW2⟩
    have hD_h : (Matrix.diagonal fun i => (((1 - ε) * hM.1.eigenvalues i + ε * c : ℝ) : ℂ)).IsHermitian :=
      isHermitian_diagonal_ofReal _
    rw [hMε, show star W = Wᴴ from rfl, matPow_conj_unitary hW_unit hD_h, matPow_diagonal_ofReal]
    dsimp only [F]
    rw [show star W = Wᴴ from rfl]
    congr 1; congr 1; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, f]
      have hnn : 0 ≤ (1 - ε) * hM.1.eigenvalues i + ε * c :=
        add_nonneg (mul_nonneg (by linarith) (hM.eigenvalues_nonneg i)) (mul_nonneg hε0 hc)
      by_cases hpos' : 0 < (1 - ε) * hM.1.eigenvalues i + ε * c
      · simp [hpos']
      · have h0 : (1 - ε) * hM.1.eigenvalues i + ε * c = 0 := le_antisymm (not_lt.mp hpos') hnn
        simp only [h0, lt_irrefl, ite_false, Complex.ofReal_zero]
        rw [Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0), Complex.ofReal_zero]
    · simp [hij]
  · intro i j
    simp only [F, Matrix.mul_apply]
    refine continuous_sum_finset Finset.univ fun l _ =>
      (continuous_sum_finset Finset.univ fun m _ => ?_).mul continuous_const
    by_cases hml : m = l
    · subst hml
      simp only [Matrix.diagonal_apply_eq, f]
      have hpos' : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
      have hlin : Continuous fun ε : ℝ => (1 - ε) * hM.1.eigenvalues m + ε * c :=
        ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (hlin.rpow_const fun _ => Or.inr hpos'.le))
    · simp [Matrix.diagonal_apply_ne _ hml]; exact continuous_const

/-- **Branch-wise `(f)_{2k}` saving cap:**
For any bipartite density `ρ : Density (α × β)` with positive-definite `B`-marginal `ρ_B`,
`σ = cqBlockOfX ρ hB`, `τ = cqBlockOfY U hU ρ hB`, and `k ≥ 1`:
1. `0 < branchLadderVal U σ τ k`, and
2. `-Real.log (branchLadderVal U σ τ k) - vonNeumannEntropy (traceLeftDensity ρ) ≤ refBudget U hU ρ`.
Consequently, if `(f)_{2k}` holds with constant `c > 0`, i.e.
`branchLadderVal U σ τ k ≤ c * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re`,
then `(-Real.log c) - refBudget U hU ρ ≤ vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ)`. -/
theorem neg_log_branchLadderVal_sub_SB_le_refBudget [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
    (hB : (traceLeftDensity ρ).val.PosDef) (k : ℕ) (hk : 1 ≤ k) :
    0 < branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k ∧
    -Real.log (branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k)
      - vonNeumannEntropy (traceLeftDensity ρ) ≤ refBudget U hU ρ := by
  have hpos_bound : ∀ (ρ' : Density (α × β)) (hρ' : ρ'.val.PosDef) (hB' : (traceLeftDensity ρ').val.PosDef),
      (matExp (matLog (measXDensity ρ').val
        + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρ').val
            * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace.re
      ≤ branchLadderVal U (cqBlockOfX ρ' hB') (cqBlockOfY U hU ρ' hB') k :=
    branch_gibbs_le_branchLadderVal_of_posDef U hU k hk
  have hpow_comm_cont := matPow_convex_one_continuous (β := β) k hk
  -- Now apply hpos_bound to ρε = (1 - ε) ρ + ε u and let ε = 1/(n+2) → 0!
  let u : Density (α × β) := Density.uniform (α × β)
  set c : ℝ := (Fintype.card (α × β) : ℝ)⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have hu_pd : u.val.PosDef := by
    have hdiag : u.val = Matrix.diagonal (fun _ : α × β => ((c : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [u, Density.uniform, c, hij]
    rw [hdiag]; exact Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.mpr (by positivity)
  let σ := cqBlockOfX ρ hB
  let τ := cqBlockOfY U hU ρ hB
  choose FX hFX_eq hFX_cont using fun x : α => hpow_comm_cont (σ.blocks x) (σ.posSemidef x) c hc_nn
  choose FY hFY_eq hFY_cont using fun y : α => hpow_comm_cont (τ.blocks y) (τ.posSemidef y) c hc_nn
  let brCont : ℝ → ℝ := fun ε =>
    ((blockDiagCQ (fun x => FX x ε)
      * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * blockDiagCQ (fun y => FY y ε) * (U ⊗ₖ (1 : Matrix β β ℂ)))) ^ k).trace.re
  have hbrCont : Continuous brCont := by
    have hmat_cont : ∀ (M : ℝ → Matrix (α × β) (α × β) ℂ), (∀ p q, Continuous fun ε => M ε p q) →
        Continuous (fun ε => (M ε).trace.re) := fun M hM => by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact continuous_sum_finset Finset.univ fun p _ => Complex.continuous_re.comp (hM p p)
    have hmul_cont : ∀ (A B : ℝ → Matrix (α × β) (α × β) ℂ),
        (∀ p q, Continuous fun ε => A ε p q) → (∀ p q, Continuous fun ε => B ε p q) →
        ∀ p q, Continuous fun ε => (A ε * B ε) p q := fun A B hA hB p q => by
      simp only [Matrix.mul_apply]
      exact continuous_sum_finset Finset.univ fun l _ => (hA p l).mul (hB l q)
    have hpow_cont : ∀ (A : ℝ → Matrix (α × β) (α × β) ℂ),
        (∀ p q, Continuous fun ε => A ε p q) → ∀ n : ℕ,
        ∀ p q, Continuous fun ε => (A ε ^ n) p q := fun A hA n => by
      induction n with
      | zero => intro p q; simp; exact continuous_const
      | succ n ih => intro p q; simp only [pow_succ]; exact hmul_cont _ A ih hA p q
    have hblk_cont : ∀ (F : α → ℝ → Matrix β β ℂ), (∀ x b₁ b₂, Continuous fun ε => F x ε b₁ b₂) →
        ∀ p q : α × β, Continuous fun ε => blockDiagCQ (fun x => F x ε) p q := fun F hF ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ => by
      by_cases hx : x₁ = x₂
      · subst hx; simp [blockDiagCQ]; exact hF x₁ b₁ b₂
      · simp [blockDiagCQ, hx]; exact continuous_const
    have h1 := hblk_cont FX hFX_cont
    have h2 := hblk_cont FY hFY_cont
    have h3 := hmul_cont (fun _ => Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) _ (fun _ _ => continuous_const) h2
    have h4 := hmul_cont _ (fun _ => U ⊗ₖ (1 : Matrix β β ℂ)) h3 (fun _ _ => continuous_const)
    have h5 := hmul_cont _ _ h1 h4
    have h6 := hpow_cont _ h5 k
    exact hmat_cont _ h6
  have hbr0 : brCont 0 = branchLadderVal U σ τ k := by
    simp only [brCont, branchLadderVal]
    have hX0 : ∀ x, FX x 0 = matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ)) := fun x => by
      simpa using hFX_eq x 0 (le_refl 0) (by norm_num)
    have hY0 : ∀ y, FY y 0 = matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)) := fun y => by
      simpa using hFY_eq y 0 (le_refl 0) (by norm_num)
    simp_rw [hX0, hY0]
  have htend_ε : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have htend_br : Tendsto (fun n : ℕ => brCont ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (branchLadderVal U σ τ k)) := by
    rw [← hbr0]; exact (hbrCont.tendsto 0).comp htend_ε
  -- For each n, exp(-(refBudget_ε + S_Bε)) ≤ brCont ε
  have hstep : ∀ n : ℕ,
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹;
      Real.exp (-(((1 - ε) * refBudget U hU ρ
          + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
        + ((1 - ε) * vonNeumannEntropy (traceLeftDensity ρ)
          + ε * vonNeumannEntropy (traceLeftDensity u)
          + Real.negMulLog (1 - ε) + Real.negMulLog ε)))
        ≤ brCont ε := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < n + 2)
    let ρε : Density (α × β) :=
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
      rw [h1, h2]; exact posSemidef_add_posDef (ρ.posSemidef.smul (by linarith)) (hu_pd.smul hε0)
    have hBε_pd : (traceLeftDensity ρε).val.PosDef := by
      have hEq : (traceLeftDensity ρε).val = (1 - ε) • (traceLeftDensity ρ).val
          + ε • (traceLeftDensity u).val := by
        ext b₁ b₂
        simp [traceLeftDensity, traceLeft_apply, ρε, Finset.sum_add_distrib, ← Finset.mul_sum,
          Complex.real_smul]
      rw [hEq, add_comm]
      exact posSemidef_add_posDef ((traceLeftDensity u).posSemidef.smul hε0.le) (hB.smul (by linarith))
    have hconj_u : conjLeftDensity U hU u = u := by
      apply Density.ext
      have hU1 := isUnitary_kronecker hU (isUnitary_one (α := β))
      change (U ⊗ₖ (1 : Matrix β β ℂ)) * (((Fintype.card (α × β) : ℝ)⁻¹ : ℂ) • (1 : Matrix (α × β) (α × β) ℂ))
        * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1.1]; rfl
    -- Identify brCont ε = branchLadderVal U (cqBlockOfX ρε hBε_pd) (cqBlockOfY U hU ρε hBε_pd) k
    have hbr_eq : brCont ε = branchLadderVal U (cqBlockOfX ρε hBε_pd) (cqBlockOfY U hU ρε hBε_pd) k := by
      simp only [brCont, branchLadderVal]
      have hXε : ∀ x, FX x ε = matPow ((cqBlockOfX ρε hBε_pd).blocks x) ((1 : ℝ) / (k : ℝ)) := fun x => by
        rw [hFX_eq x ε hε0.le hε1.le]
        congr 1; ext b₁ b₂
        by_cases hb : b₁ = b₂
        · subst hb; simp [σ, cqBlockOfX, ρε, u, Density.uniform, c, Complex.ofReal_mul]
        · simp [σ, cqBlockOfX, ρε, u, Density.uniform, hb]
      have hYε : ∀ y, FY y ε = matPow ((cqBlockOfY U hU ρε hBε_pd).blocks y) ((1 : ℝ) / (k : ℝ)) := fun y => by
        rw [hFY_eq y ε hε0.le hε1.le]
        have hc : (conjLeftDensity U hU ρε).val = ((1 - ε : ℝ) : ℂ) • (conjLeftDensity U hU ρ).val
            + ((ε : ℝ) : ℂ) • u.val := by
          simp only [conjLeftDensity, ρε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          congr 2; exact congrArg Density.val hconj_u
        congr 1; ext b₁ b₂
        by_cases hb : b₁ = b₂
        · subst hb; simp [τ, cqBlockOfY, cqBlockOfX, hc, u, Density.uniform, c, Complex.ofReal_mul]
        · simp [τ, cqBlockOfY, cqBlockOfX, hc, u, Density.uniform, hb]
      simp_rw [hXε, hYε]
    have hH_herm : (matLog (measXDensity ρε).val
        + (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρε).val
            * (U ⊗ₖ (1 : Matrix β β ℂ))).IsHermitian := by
      have h1 := matLog_isHermitian (measXDensity ρε).isHermitian
      have h3 : ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matLog (measYDensity U hU ρε).val
          * (U ⊗ₖ (1 : Matrix β β ℂ))).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
          (matLog_isHermitian (measYDensity U hU ρε).isHermitian).eq, Matrix.mul_assoc]
      exact h1.add h3
    have hZ_pos := trace_matExp_pos hH_herm
    have hZ_le := hpos_bound ρε hρε_pd hBε_pd
    rw [← hbr_eq] at hZ_le
    have hbr_pos : 0 < brCont ε := lt_of_lt_of_le hZ_pos hZ_le
    have hgibbs := refBudget_ge_branch_gibbs U hU ρε
    have hlog_ge : -Real.log (brCont ε) - vonNeumannEntropy (traceLeftDensity ρε) ≤ refBudget U hU ρε := by
      have := Real.log_le_log hZ_pos hZ_le
      linarith
    -- Upper bound S(traceLeftDensity ρε) and refBudget ρε
    have hB_le := vonNeumannEntropy_convex_comb_le (traceLeftDensity ρ) (traceLeftDensity u)
      (traceLeftDensity ρε) hε0 hε1 (by
      ext b₁ b₂
      simp [traceLeftDensity, traceLeft_apply, ρε, Finset.sum_add_distrib, ← Finset.mul_sum])
    have hX_le := vonNeumannEntropy_convex_comb_le (measXDensity ρ) u (measXDensity ρε) hε0 hε1 (by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;>
        simp [measXDensity, dephaseLeftDensity, dephaseLeft, ρε, u, Density.uniform, hx])
    have hY_le := vonNeumannEntropy_convex_comb_le (measYDensity U hU ρ) u (measYDensity U hU ρε) hε0 hε1 (by
      have hc : (conjLeftDensity U hU ρε).val = ((1 - ε : ℝ) : ℂ) • (conjLeftDensity U hU ρ).val
          + ((ε : ℝ) : ℂ) • u.val := by
        simp only [conjLeftDensity, ρε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 2; exact congrArg Density.val hconj_u
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂
      · subst hx; simp [measYDensity, dephaseLeftDensity, dephaseLeft, hc, u, Density.uniform]
      · simp [measYDensity, dephaseLeftDensity, dephaseLeft, u, Density.uniform, hx])
    have hB_ge := vonNeumannEntropy_convex_comb_ge (traceLeftDensity ρ) (traceLeftDensity u)
      (traceLeftDensity ρε) hε0 hε1 (by
      ext b₁ b₂
      simp [traceLeftDensity, traceLeft_apply, ρε, Finset.sum_add_distrib, ← Finset.mul_sum])
    have hAB_ge := vonNeumannEntropy_convex_comb_ge ρ u ρε hε0 hε1 rfl
    have hSu_nn := vonNeumannEntropy_nonneg u
    have hSuB_nn := vonNeumannEntropy_nonneg (traceLeftDensity u)
    have hlog_ineq : -(((1 - ε) * refBudget U hU ρ
        + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
      + ((1 - ε) * vonNeumannEntropy (traceLeftDensity ρ)
        + ε * vonNeumannEntropy (traceLeftDensity u)
        + Real.negMulLog (1 - ε) + Real.negMulLog ε)) ≤ Real.log (brCont ε) := by
      simp only [refBudget] at hlog_ge ⊢
      nlinarith
    calc Real.exp (-(((1 - ε) * refBudget U hU ρ
            + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
          + ((1 - ε) * vonNeumannEntropy (traceLeftDensity ρ)
            + ε * vonNeumannEntropy (traceLeftDensity u)
            + Real.negMulLog (1 - ε) + Real.negMulLog ε)))
        ≤ Real.exp (Real.log (brCont ε)) := Real.exp_le_exp.mpr hlog_ineq
      _ = brCont ε := Real.exp_log hbr_pos
  -- Take n → ∞!
  have htend_lhs : Tendsto (fun n : ℕ =>
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹;
      Real.exp (-(((1 - ε) * refBudget U hU ρ
          + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
        + ((1 - ε) * vonNeumannEntropy (traceLeftDensity ρ)
          + ε * vonNeumannEntropy (traceLeftDensity u)
          + Real.negMulLog (1 - ε) + Real.negMulLog ε))))
      atTop (𝓝 (Real.exp (-(refBudget U hU ρ + vonNeumannEntropy (traceLeftDensity ρ))))) := by
    have hcont : Continuous (fun ε : ℝ =>
        Real.exp (-(((1 - ε) * refBudget U hU ρ
            + ε * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε))
          + ((1 - ε) * vonNeumannEntropy (traceLeftDensity ρ)
            + ε * vonNeumannEntropy (traceLeftDensity u)
            + Real.negMulLog (1 - ε) + Real.negMulLog ε)))) := by
      have h1 : Continuous fun ε : ℝ => Real.negMulLog (1 - ε) :=
        Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)
      have hc1 : Continuous fun ε : ℝ => (1 - ε) * refBudget U hU ρ + ε * (2 * vonNeumannEntropy u)
          + 2 * (Real.negMulLog (1 - ε) + Real.negMulLog ε) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).add (continuous_const.mul (h1.add Real.continuous_negMulLog))
      have hc2 : Continuous fun ε : ℝ => (1 - ε) * vonNeumannEntropy (traceLeftDensity ρ)
          + ε * vonNeumannEntropy (traceLeftDensity u)
          + Real.negMulLog (1 - ε) + Real.negMulLog ε :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).add h1 |>.add Real.continuous_negMulLog
      exact Real.continuous_exp.comp (hc1.add hc2).neg
    have h0 := (hcont.tendsto 0).comp htend_ε
    have hval : Real.exp (-(((1 - (0 : ℝ)) * refBudget U hU ρ
          + 0 * (2 * vonNeumannEntropy u) + 2 * (Real.negMulLog (1 - 0) + Real.negMulLog 0))
        + ((1 - 0) * vonNeumannEntropy (traceLeftDensity ρ)
          + 0 * vonNeumannEntropy (traceLeftDensity u)
          + Real.negMulLog (1 - 0) + Real.negMulLog 0)))
        = Real.exp (-(refBudget U hU ρ + vonNeumannEntropy (traceLeftDensity ρ))) := by
      simp [Real.negMulLog_one, Real.negMulLog_zero]
    rw [hval] at h0
    exact h0
  have hexp_le : Real.exp (-(refBudget U hU ρ + vonNeumannEntropy (traceLeftDensity ρ)))
      ≤ branchLadderVal U σ τ k :=
    le_of_tendsto_of_tendsto htend_lhs htend_br (Eventually.of_forall hstep)
  have hpos : 0 < branchLadderVal U σ τ k := lt_of_lt_of_le (Real.exp_pos _) hexp_le
  refine ⟨hpos, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  linarith

/-- **Branch-wise `(f)_{2k}` saving cap corollary:**
If `branchLadderVal U σ τ k ≤ c * Tr(ρ_B²)` (with `0 < c`), then
`(-Real.log c) - refBudget U hU ρ ≤ vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ)`. -/
theorem saving_le_renyi2_gap_of_branchwise [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
    (hB : (traceLeftDensity ρ).val.PosDef) (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c)
    (hf : branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k
      ≤ c * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re) :
    (-Real.log c) - refBudget U hU ρ
      ≤ vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ) := by
  have ⟨hpos, hmain⟩ := neg_log_branchLadderVal_sub_SB_le_refBudget U hU ρ hB k hk
  have htr2_pos : 0 < ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re := by
    have hsq : ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re
        = ∑ b : β, ((traceLeftDensity ρ).isHermitian.eigenvalues b) ^ 2 := by
      rw [← sq, ← matPow_natCast (traceLeftDensity ρ).posSemidef 2 (by norm_num),
        matPow, trace_cfc (traceLeftDensity ρ).isHermitian, ← Complex.ofReal_sum, Complex.ofReal_re]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbp : 0 < (traceLeftDensity ρ).isHermitian.eigenvalues b := hB.eigenvalues_pos b
      rw [ite_eq_left hbp]
      norm_cast
    rw [hsq]
    exact Finset.sum_pos (fun b _ => sq_pos_of_pos (hB.eigenvalues_pos b)) Finset.univ_nonempty
  have hlog : Real.log (branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k)
      ≤ Real.log c + Real.log (((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re) := by
    rw [← Real.log_mul hc.ne' htr2_pos.ne']
    exact Real.log_le_log hpos hf
  simp only [renyi2Entropy]
  linarith

/-- For any two positive-semidefinite matrices `A, B`, `Re Tr(A * B) ≥ 0`. -/
theorem trace_mul_posSemidef_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  set W := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hW : IsUnitary W := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have hAspec : A = W * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * Wᴴ :=
    (cfc_id' ℝ A hA.1).symm.trans (cfc_eq_conj_diagonal hA.1 id)
  have hcyc : (A * B).trace
      = (Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * (Wᴴ * B * W)).trace := by
    conv_lhs => rw [hAspec]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hB' : (Wᴴ * B * W).PosSemidef := hB.conjTranspose_mul_mul_same W
  have hd := hB'.diag_nonneg (i := i)
  have hre := hB'.1.coe_re_apply_self i
  exact Complex.zero_le_real.mp (hre.symm ▸ hd)

/-- **Corrected finite-level `(f)_{2k}` price-saving cap (D19):**
If `(f)_{2k}` holds at level `k` (`branchLadderVal U σ τ k ≤ ladderConst U k * Tr(ρ_B²)`), then
the true price saving `P(U) - F_mem(ρ)` is bounded by the Rényi-2 gap **plus** the finite-level
ladder defect `P(U) - L_{2k}(U)`:
`unassistedPrice U hU - refBudget U hU ρ ≤ (S(ρ_B) - H₂(ρ_B)) + (unassistedPrice U hU - ladderLevel U k)`. -/
theorem price_saving_le_renyi2_gap_add_level_gap [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
    (hB : (traceLeftDensity ρ).val.PosDef) (k : ℕ) (hk : 1 ≤ k)
    (hf : branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k
      ≤ ladderConst U k * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re) :
    unassistedPrice U hU - refBudget U hU ρ
      ≤ (vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ))
        + (unassistedPrice U hU - ladderLevel U k) := by
  have hbase := saving_le_renyi2_gap_of_branchwise U hU ρ hB k hk
    (ladderConst_pos U hU k hk) hf
  simp only [ladderLevel]
  linarith

/-- **Pure Rényi-2 saving cap at the asymptotic price threshold `c = exp(-P(U))` (D19):**
If `branchLadderVal U σ τ k ≤ Real.exp (-unassistedPrice U hU) * Tr(ρ_B²)`, then
`unassistedPrice U hU - refBudget U hU ρ ≤ S(ρ_B) - H₂(ρ_B)`. -/
theorem price_saving_le_renyi2_gap_of_price_threshold [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
    (hB : (traceLeftDensity ρ).val.PosDef) (k : ℕ) (hk : 1 ≤ k)
    (hf : branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k
      ≤ Real.exp (-unassistedPrice U hU)
          * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re) :
    unassistedPrice U hU - refBudget U hU ρ
      ≤ vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ) := by
  have hbase := saving_le_renyi2_gap_of_branchwise U hU ρ hB k hk (Real.exp_pos _) hf
  rw [Real.log_exp, neg_neg] at hbase
  exact hbase

/-- **Universal level-2 `(f)₂` bound (D19):**
For EVERY unitary `U` and EVERY bipartite density `ρ` with `ρ_B > 0`, `(f)₂` holds automatically:
`branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) 1 ≤ ladderConst U 1 * Tr(ρ_B²)`.
Combined with `doubleTrineState` (which has `S(ρ_B) - H₂(ρ_B) = 0` yet `F_mem < P`), this shows
that the finite-level defect `(P - L_{2k})` in `price_saving_le_renyi2_gap_add_level_gap` cannot
be omitted. -/
theorem branchLadderVal_one_le [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
    (hB : (traceLeftDensity ρ).val.PosDef) :
    branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) 1
      ≤ ladderConst U 1 * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re := by
  set σ := cqBlockOfX ρ hB
  set τ := cqBlockOfY U hU ρ hB
  have hval : branchLadderVal U σ τ 1
      = ∑ x : α, ∑ y : α, ‖U y x‖ ^ 2 * (σ.blocks x * τ.blocks y).trace.re := by
    simp only [branchLadderVal, Nat.cast_one, div_one, pow_one]
    have hX1 : (fun x => matPow (σ.blocks x) 1) = σ.blocks := funext fun x => matPow_one (σ.posSemidef x)
    have hY1 : (fun y => matPow (τ.blocks y) 1) = τ.blocks := funext fun y => matPow_one (τ.posSemidef y)
    rw [hX1, hY1]
    have htr : (blockDiagCQ σ.blocks * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * blockDiagCQ τ.blocks
          * (U ⊗ₖ (1 : Matrix β β ℂ)))).trace
        = ∑ x : α, ∑ y : α, ((‖U y x‖ ^ 2 : ℝ) : ℂ) * (σ.blocks x * τ.blocks y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        blockDiagCQ, Matrix.of_apply, Matrix.kroneckerMap_apply]
      calc ∑ x : α, ∑ b : β, ∑ x' : α, ∑ b' : β,
              (if x = x' then σ.blocks x b b' else 0) *
                ∑ y : α, ∑ b₂ : β,
                  (∑ y' : α, ∑ b₃ : β,
                    Uᴴ x' y' * (1 : Matrix β β ℂ) b' b₃ * (if y' = y then τ.blocks y' b₃ b₂ else 0)) *
                  (U y x * (1 : Matrix β β ℂ) b₂ b)
          = ∑ x : α, ∑ b : β, ∑ b' : β,
              σ.blocks x b b' *
                ∑ y : α, (Uᴴ x y * τ.blocks y b' b) * U y x := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single x]
            · simp only [ite_true]
              refine Finset.sum_congr rfl fun b' _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single b]
              · simp only [Matrix.one_apply_eq, mul_one]
                congr 1
                rw [Finset.sum_eq_single y]
                · simp only [ite_true]
                  rw [Finset.sum_eq_single b']
                  · simp
                  · intro b₃ _ hb₃; simp [Matrix.one_apply_ne (Ne.symm hb₃)]
                  · simp
                · intro y' _ hy'; exact Finset.sum_eq_zero fun b₃ _ => by simp [hy']
                · simp
              · intro b₂ _ hb₂; simp [Matrix.one_apply_ne hb₂]
              · simp
            · intro x' _ hx'; exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hx']
            · simp
        _ = ∑ x : α, ∑ y : α, (Uᴴ x y * U y x) * ∑ b : β, ∑ b' : β, σ.blocks x b b' * τ.blocks y b' b := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext b'
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun b' _ => by ring
        _ = ∑ x : α, ∑ y : α, ((‖U y x‖ ^ 2 : ℝ) : ℂ) * (σ.blocks x * τ.blocks y).trace := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hnorm : Uᴴ x y * U y x = ((‖U y x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
                Complex.normSq_eq_norm_sq]
            rw [hnorm]
            rfl
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hval, ladderConst_one_eq_maxOverlapSq]
  have hle : ∑ x : α, ∑ y : α, ‖U y x‖ ^ 2 * (σ.blocks x * τ.blocks y).trace.re
      ≤ ∑ x : α, ∑ y : α, maxOverlapSq U * (σ.blocks x * τ.blocks y).trace.re := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun r : α × α => ‖U r.1 r.2‖ ^ 2) (Finset.mem_univ (y, x)))
      (trace_mul_posSemidef_re_nonneg (σ.posSemidef x) (τ.posSemidef y))
  have hsum_eq : ∑ x : α, ∑ y : α, maxOverlapSq U * (σ.blocks x * τ.blocks y).trace.re
      = maxOverlapSq U * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have hσm : σ.marginal = (traceLeftDensity ρ).val := by
      ext b₁ b₂; simp [σ, cqBlockOfX, CQBlock.marginal, traceLeftDensity, traceLeft_apply]
    have hτm : τ.marginal = (traceLeftDensity ρ).val := by
      have hc : (traceLeftDensity (conjLeftDensity U hU ρ)).val = (traceLeftDensity ρ).val := by
        ext b₁ b₂
        simp only [traceLeftDensity, traceLeft_apply, conjLeftDensity, Matrix.mul_apply,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type]
        have hterm : ∀ a : α,
            (∑ x : α, ∑ y : β,
              (∑ u : α, ∑ v : β, (U a u * (1 : Matrix β β ℂ) b₁ v) * ρ.val (u, v) (x, y))
                * (Uᴴ x a * (1 : Matrix β β ℂ) y b₂))
            = ∑ x : α, ∑ u : α, (Uᴴ x a * U a u) * ρ.val (u, b₁) (x, b₂) := fun a => by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp only [Matrix.one_apply_eq, mul_one, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single b₁]
            · simp; ring
            · intro v _ hv; simp [Matrix.one_apply_ne (Ne.symm hv)]
            · simp
          · intro y _ hy; simp [Matrix.one_apply_ne hy]
          · simp
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        have hsum : ∀ u : α,
            (∑ a : α, (Uᴴ x a * U a u) * ρ.val (u, b₁) (x, b₂))
            = (Uᴴ * U) x u * ρ.val (u, b₁) (x, b₂) := fun u => by
          rw [← Finset.sum_mul, Matrix.mul_apply]
        simp_rw [hsum, hU.2]
        rw [Finset.sum_eq_single x]
        · simp
        · intro u _ hu; simp [Matrix.one_apply_ne (Ne.symm hu)]
        · simp
      rw [← hc]
      ext b₁ b₂; simp [τ, cqBlockOfY, cqBlockOfX, CQBlock.marginal, traceLeftDensity, traceLeft_apply]
    rw [show ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re
        = (σ.marginal * τ.marginal).trace.re by rw [hσm, hτm]]
    rw [CQBlock.marginal, CQBlock.marginal, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact hle.trans_eq hsum_eq

end Ladders

end Synora
