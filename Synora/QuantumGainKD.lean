module

public import Anamnesis.Petz.Monotone
public import Synora.QuantumCatalysis
public import Synora.QuantumGainDefs

/-!
# Local Qubit-Catalysis Criterion (Theorem 24) and Pure-Bipartite No-Gain

This module proves:
1. **Pure-bipartite no-gain (`refBudget_pure_eq_noRefBudget_marginal`):**
   for every pure bipartite state `|ψ⟩⟨ψ|` on `α × β`,
   `refBudget U hU (pureDensity ψ hψ) = noRefBudget U hU (traceRightDensity (pureDensity ψ hψ))`.
2. **Kirkwood–Dirac basic properties & KD-nonnegativity separation:**
   - marginals (`sum_kdDist_right`, `sum_kdDist_left`),
   - sector states are KD-independent (`isKDIndependent_of_sectorDensity`),
   - KD independence implies KD nonnegativity (`isKDNonneg_of_isKDIndependent`),
   - `cliffKDNonnegWitness` is KD-nonnegative yet KD-dependent (`cliffKDNonnegWitness_isKDNonneg`,
     `cliffKDNonnegWitness_not_isKDIndependent`), while `cliffKDNegWitness` is KD-negative
     (`cliffKDNegWitness_not_isKDNonneg`).
3. **Local qubit-catalysis criterion (Theorem 24):**
   - `exists_neg_kdCurvature_iff_not_isKDIndependent`:
     `(∃ G, (Gᴴ * ρ.val * G).trace.re = 1 ∧ (ρ.val * G).trace = 0 ∧ kdCurvature U hU ρ G < 0)`
     `↔ ¬ IsKDIndependent U hU ρ`,
   - `qubit_gain_of_not_isKDIndependent`:
     if `¬ IsKDIndependent U hU ρ`, there exists `ρ_AB : Density (α × Fin 2)` with
     `refBudget U hU ρ_AB < noRefBudget U hU ρ`,
   - `assistedPrice_lt_unassistedPrice_of_minimizer_not_isKDIndependent`:
     if a state achieving `unassistedPrice U hU` is not KD-independent, then
     `assistedPrice U hU (Fin 2) < unassistedPrice U hU`.
-/

@[expose] public section

namespace Synora

open Matrix Anamnesis Pege
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Nonzero-Spectrum Invariance and Pure-Bipartite No-Gain -/

section PureNoGain

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `Tr((A * Aᴴ) ^ n) = Tr((Aᴴ * A) ^ n)` for all `n ≥ 1`. -/
private theorem trace_pow_mul_conjTranspose_eq (A : Matrix α β ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((A * Aᴴ) ^ n).trace = ((Aᴴ * A) ^ n).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hshift : ∀ m : ℕ, Aᴴ * (A * Aᴴ) ^ m = (Aᴴ * A) ^ m * Aᴴ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      calc Aᴴ * (A * Aᴴ) ^ (m + 1)
          = Aᴴ * ((A * Aᴴ) * (A * Aᴴ) ^ m) := by rw [pow_succ']
        _ = (Aᴴ * A) * (Aᴴ * (A * Aᴴ) ^ m) := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * A) * ((Aᴴ * A) ^ m * Aᴴ) := by rw [ih]
        _ = (Aᴴ * A) ^ (m + 1) * Aᴴ := by rw [pow_succ']; simp only [Matrix.mul_assoc]
  calc ((A * Aᴴ) ^ (k + 1)).trace
      = ((A * Aᴴ) ^ k * A * Aᴴ).trace := by rw [pow_succ, Matrix.mul_assoc]
    _ = (Aᴴ * ((A * Aᴴ) ^ k * A)).trace := Matrix.trace_mul_comm _ Aᴴ
    _ = ((Aᴴ * (A * Aᴴ) ^ k) * A).trace := by simp only [Matrix.mul_assoc]
    _ = (((Aᴴ * A) ^ k * Aᴴ) * A).trace := by rw [hshift k]
    _ = ((Aᴴ * A) ^ (k + 1)).trace := by rw [pow_succ, Matrix.mul_assoc]

/-- For any rectangular matrix `A : Matrix α β ℂ`, if `A * Aᴴ` and `Aᴴ * A` are densities,
they have the exact same von Neumann entropy (Schmidt symmetry). -/
theorem vonNeumannEntropy_mul_conjTranspose_eq (A : Matrix α β ℂ)
    (ρL : Density α) (ρR : Density β)
    (hL : ρL.val = A * Aᴴ) (hR : ρR.val = Aᴴ * A) :
    vonNeumannEntropy ρL = vonNeumannEntropy ρR := by
  classical
  have hL_cfc : (cfc Real.negMulLog ρL.val).trace = ((vonNeumannEntropy ρL : ℝ) : ℂ) := by
    rw [trace_cfc ρL.isHermitian Real.negMulLog, vonNeumannEntropy, Complex.ofReal_sum]
  have hR_cfc : (cfc Real.negMulLog ρR.val).trace = ((vonNeumannEntropy ρR : ℝ) : ℂ) := by
    rw [trace_cfc ρR.isHermitian Real.negMulLog, vonNeumannEntropy, Complex.ofReal_sum]
  let S : Finset ℝ :=
    insert 0 ((Finset.univ.image fun i => ρL.isHermitian.eigenvalues i) ∪
      (Finset.univ.image fun j => ρR.isHermitian.eigenvalues j))
  let p : Polynomial ℝ := Lagrange.interpolate S id Real.negMulLog
  have hp : ∀ x ∈ S, Polynomial.eval x p = Real.negMulLog x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) Real.negMulLog Function.injective_id.injOn hx
  have hp0 : Polynomial.eval 0 p = 0 := by
    rw [hp 0 (Finset.mem_insert_self 0 _), Real.negMulLog_zero]
  have hspecL : ∀ x ∈ spectrum ℝ ρL.val, Polynomial.eval x p = Real.negMulLog x := fun x hx => by
    rw [ρL.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hspecR : ∀ x ∈ spectrum ℝ ρR.val, Polynomial.eval x p = Real.negMulLog x := fun x hx => by
    rw [ρR.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hp _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  have htr_aeval : (Polynomial.aeval ρL.val p).trace = (Polynomial.aeval ρR.val p).trace := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
      Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.trace_smul, Matrix.trace_smul]
    by_cases hn : n = 0
    · subst hn
      have hc0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
      simp [hc0]
    · rw [hL, hR, trace_pow_mul_conjTranspose_eq A n (Nat.one_le_iff_ne_zero.mpr hn)]
  have htr_eq : (cfc Real.negMulLog ρL.val).trace = (cfc Real.negMulLog ρR.val).trace := by
    have hLpoly := cfc_polynomial p ρL.val ρL.isHermitian
    have hRpoly := cfc_polynomial p ρR.val ρR.isHermitian
    rw [← cfc_congr hspecL, ← cfc_congr hspecR]
    change (cfc (fun x => Polynomial.eval x p) ρL.val).trace
      = (cfc (fun x => Polynomial.eval x p) ρR.val).trace
    rw [hLpoly, hRpoly]
    exact htr_aeval
  rw [hL_cfc, hR_cfc] at htr_eq
  exact Complex.ofReal_injective htr_eq

/-- A `pureDensity ψ hψ` is idempotent (`ρ² = ρ`), hence has zero von Neumann entropy. -/
theorem pureDensity_mul_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    (pureDensity ψ hψ).val * (pureDensity ψ hψ).val = (pureDensity ψ hψ).val := by
  ext i j
  simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply]
  have hfac : ∀ k : ι, ψ i * star (ψ k) * (ψ k * star (ψ j))
      = (ψ i * star (ψ j)) * ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Complex.sq_norm, Complex.star_def, ← Complex.mul_conj]
    ring
  simp_rw [hfac, ← Finset.mul_sum, ← Complex.ofReal_sum, hψ, Complex.ofReal_one, mul_one]

theorem vonNeumannEntropy_pureDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    vonNeumannEntropy (pureDensity ψ hψ) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsq : (pureDensity ψ hψ).isHermitian.eigenvalues i
      * ((pureDensity ψ hψ).isHermitian.eigenvalues i - 1) = 0 := by
    rw [mul_sub, mul_one,
      eigenvalues_mul_self (pureDensity ψ hψ).isHermitian (pureDensity_mul_self ψ hψ) i, sub_self]
  rcases mul_eq_zero.mp hsq with h0 | h1
  · rw [h0, Real.negMulLog_zero]
  · rw [sub_eq_zero.mp h1, Real.negMulLog_one]

/-- Transpose of a density operator has the same von Neumann entropy. -/
theorem vonNeumannEntropy_transpose {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ ρ' : Density ι) (h : ρ'.val = ρ.valᵀ) :
    vonNeumannEntropy ρ' = vonNeumannEntropy ρ := by
  have hchar : ρ'.val.charpoly = ρ.val.charpoly := by
    rw [h, Matrix.charpoly_transpose]
  have hroots : Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ'.isHermitian.eigenvalues)
      (Finset.univ : Finset ι).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues)
        (Finset.univ : Finset ι).val := by
    rw [← ρ'.isHermitian.roots_charpoly_eq_eigenvalues,
      ← ρ.isHermitian.roots_charpoly_eq_eigenvalues, hchar]
  have hmap := congrArg (Multiset.map (fun z : ℂ => Real.negMulLog z.re)) hroots
  rw [Multiset.map_map, Multiset.map_map] at hmap
  simp only [Function.comp_def] at hmap
  exact congrArg Multiset.sum hmap

/-- Schmidt symmetry: for any pure bipartite state `|ψ⟩⟨ψ|`, `S(ρ_B) = S(ρ_A)`. -/
theorem vonNeumannEntropy_traceLeft_pureDensity
    (ψ : α × β → ℂ) (hψ : ∑ p : α × β, ‖ψ p‖ ^ 2 = 1) :
    vonNeumannEntropy (traceLeftDensity (pureDensity ψ hψ))
      = vonNeumannEntropy (traceRightDensity (pureDensity ψ hψ)) := by
  let A : Matrix α β ℂ := Matrix.of fun a b => ψ (a, b)
  let ρR_conj : Density β :=
    { val := Aᴴ * A
      posSemidef := by
        have h : Aᴴ * A = Aᴴ * (1 : Matrix α α ℂ) * Aᴴᴴ := by simp
        rw [h]
        exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same Aᴴ
      trace_eq_one := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          A, Matrix.of_apply]
        have hterm : ∀ b a, star (ψ (a, b)) * ψ (a, b) = ((‖ψ (a, b)‖ ^ 2 : ℝ) : ℂ) := fun b a => by
          rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
        simp_rw [hterm]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Complex.ofReal_sum, hψ, Complex.ofReal_one] }
  have hA : (traceRightDensity (pureDensity ψ hψ)).val = A * Aᴴ := by
    ext a₁ a₂
    simp [traceRightDensity, traceRight_apply, pureDensity, A, Matrix.mul_apply]
  have hB : (traceLeftDensity (pureDensity ψ hψ)).val = ρR_conj.valᵀ := by
    ext b₁ b₂
    simp only [traceLeftDensity, traceLeft_apply, pureDensity, Matrix.of_apply,
      ρR_conj, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [vonNeumannEntropy_transpose ρR_conj (traceLeftDensity (pureDensity ψ hψ)) hB]
  exact (vonNeumannEntropy_mul_conjTranspose_eq A (traceRightDensity (pureDensity ψ hψ))
    ρR_conj hA rfl).symm

/-- For a rank-1 matrix `M = |v⟩⟨v|`, `(M * matLog M).trace.re = p * log p` where `p = ∑ ‖v_i‖²`. -/
private theorem trace_rankOne_mul_matLog {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) :
    let M : Matrix ι ι ℂ := Matrix.of fun i j => v i * star (v j)
    let p : ℝ := ∑ i : ι, ‖v i‖ ^ 2
    (M * matLog M).trace.re = p * Real.log p := by
  intro M p
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hp0 : p = 0
  · have hv0 : ∀ i : ι, v i = 0 := fun i => by
      have hsq : ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (‖v j‖)).mp hp0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hM0 : M = 0 := by ext i j; simp [M, hv0]
    rw [hM0, hp0]; simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    let u : ι → ℂ := fun i => (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * v i
    have hu : ∑ i : ι, ‖u i‖ ^ 2 = 1 := by
      have hterm : ∀ i : ι, ‖u i‖ ^ 2 = p⁻¹ * ‖v i‖ ^ 2 := fun i => by
        simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg p)), mul_pow, inv_pow,
          Real.sq_sqrt hp_nn]
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hp_pos.ne'
    let σ : Density ι := pureDensity u hu
    have hM : M = (p : ℂ) • σ.val := by
      ext i j
      simp only [M, σ, pureDensity, u, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, Complex.star_def, Complex.conj_ofReal]
      have hinv : (p : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have : p * (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ = 1 := by
          rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hp_nn, mul_inv_cancel₀ hp_pos.ne']
        rw [this, Complex.ofReal_one]
      calc v i * star (v j)
          = 1 * (v i * star (v j)) := by ring
        _ = ((p : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ))
              * (v i * star (v j)) := by rw [hinv]
        _ = (p : ℂ) * ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) * v i
              * ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v j))) := by
            rw [Complex.star_def]; ring
    rw [hM, trace_smul_mul_matLog σ.posSemidef hp_nn, σ.trace_eq_one, Complex.one_re, mul_one]
    have hS0 : (σ.val * matLog σ.val).trace.re = 0 := by
      have h := vonNeumannEntropy_eq_neg_trace σ
      rw [vonNeumannEntropy_pureDensity u hu] at h
      linarith
    rw [hS0, mul_zero, add_zero]

/-- For a pure bipartite state `|ψ⟩⟨ψ|`, `S(ρ_XB) = H(X; ρ_A)`. -/
theorem vonNeumannEntropy_measX_pureDensity
    (ψ : α × β → ℂ) (hψ : ∑ p : α × β, ‖ψ p‖ ^ 2 = 1) :
    vonNeumannEntropy (measXDensity (pureDensity ψ hψ))
      = vonNeumannEntropy (dephased (traceRightDensity (pureDensity ψ hψ))) := by
  let A : α → Matrix β β ℂ := fun x => Matrix.of fun b₁ b₂ => ψ (x, b₁) * star (ψ (x, b₂))
  have hA_herm : ∀ x : α, (A x).IsHermitian := fun x => by
    ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, star_mul', star_star]
    ring
  have hval : (measXDensity (pureDensity ψ hψ)).val = blockDiagLeft A := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    by_cases hx : x₁ = x₂
    · subst hx; simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagLeft, A, pureDensity]
    · simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagLeft, hx]
  have htr_lhs : vonNeumannEntropy (measXDensity (pureDensity ψ hψ))
      = ∑ x : α, Real.negMulLog (∑ b : β, ‖ψ (x, b)‖ ^ 2) := by
    rw [vonNeumannEntropy_eq_neg_trace, hval, matLog_blockDiagLeft hA_herm]
    have hmul : blockDiagLeft A * blockDiagLeft (fun x => matLog (A x))
        = blockDiagLeft (fun x => A x * matLog (A x)) := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagLeft, Matrix.of_apply]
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
    rw [hmul]
    have htr : (blockDiagLeft (fun x => A x * matLog (A x))).trace
        = ∑ x : α, (A x * matLog (A x)).trace := by
      simp [Matrix.trace, Fintype.sum_prod_type, blockDiagLeft]
    rw [htr, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hrx := trace_rankOne_mul_matLog (fun b : β => ψ (x, b))
    change -((A x * matLog (A x)).trace.re) = Real.negMulLog (∑ b : β, ‖ψ (x, b)‖ ^ 2)
    rw [hrx, Real.negMulLog]
    ring
  have htr_rhs : vonNeumannEntropy (dephased (traceRightDensity (pureDensity ψ hψ)))
      = ∑ x : α, Real.negMulLog (∑ b : β, ‖ψ (x, b)‖ ^ 2) := by
    have hdiag : (dephased (traceRightDensity (pureDensity ψ hψ))).val
        = Matrix.diagonal (fun x : α => ((∑ b : β, ‖ψ (x, b)‖ ^ 2 : ℝ) : ℂ)) := by
      ext x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [dephased, dephase_apply, Matrix.diagonal_apply_eq, traceRightDensity,
          traceRight_apply, pureDensity, Matrix.of_apply]
        have hterm : ∀ b : β, ψ (x₁, b) * star (ψ (x₁, b)) = ((‖ψ (x₁, b)‖ ^ 2 : ℝ) : ℂ) := fun b => by
          rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
        simp_rw [hterm, ← Complex.ofReal_sum]
      · simp [dephased, dephase_apply, hx]
    rw [vonNeumannEntropy_eq_neg_trace, hdiag, matLog_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog]
    ring
  rw [htr_lhs, htr_rhs]

/-- **Pure-bipartite no-gain:** for every pure bipartite state `|ψ⟩⟨ψ|` on `α × β`,
the quantum-reference-assisted budget equals the unassisted budget of its `A`-marginal. -/
theorem refBudget_pure_eq_noRefBudget_marginal (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ψ : α × β → ℂ) (hψ : ∑ p : α × β, ‖ψ p‖ ^ 2 = 1) :
    refBudget U hU (pureDensity ψ hψ)
      = noRefBudget U hU (traceRightDensity (pureDensity ψ hψ)) := by
  let ψU : α × β → ℂ := fun p => ∑ x : α, U p.1 x * ψ (x, p.2)
  have hψU : ∑ p : α × β, ‖ψU p‖ ^ 2 = 1 := by
    have hstep : ∀ b : β, ∑ y : α, ‖ψU (y, b)‖ ^ 2 = ∑ x : α, ‖ψ (x, b)‖ ^ 2 := fun b => by
      have hc : (∑ y : α, ((‖ψU (y, b)‖ ^ 2 : ℝ) : ℂ))
          = ∑ x : α, ((‖ψ (x, b)‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : ∀ y : α, ((‖ψU (y, b)‖ ^ 2 : ℝ) : ℂ)
            = ∑ x₁ : α, ∑ x₂ : α, star (U y x₂) * U y x₁ * (ψ (x₁, b) * star (ψ (x₂, b))) := fun y => by
          rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
          simp only [ψU, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ x₁ : α, (∑ y : α, ∑ x₂ : α, star (U y x₂) * U y x₁ * (ψ (x₁, b) * star (ψ (x₂, b))))
            = ∑ x₂ : α, (Uᴴ * U) x₂ x₁ * (ψ (x₁, b) * star (ψ (x₂, b))) := fun x₁ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [← Finset.sum_mul, Matrix.mul_apply]
          refine congrArg (· * _) (Finset.sum_congr rfl fun y _ => by
            simp [Matrix.conjTranspose_apply])
        simp_rw [h2, hU.2]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single x₁]
        · simp [Complex.sq_norm, Complex.mul_conj]
        · intro x₂ _ hx₂; simp [Matrix.one_apply_ne hx₂]
        · simp
      exact_mod_cast hc
    rw [Fintype.sum_prod_type_right]
    simp_rw [hstep]
    simpa [Fintype.sum_prod_type_right] using hψ
  have hconj_pure : conjLeftDensity U hU (pureDensity ψ hψ) = pureDensity ψU hψU := by
    apply Density.ext
    ext ⟨y₁, b₁⟩ ⟨y₂, b₂⟩
    simp only [conjLeftDensity, pureDensity, Matrix.mul_apply, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.of_apply]
    have hinner : ∀ x₂ : α,
        (∑ b' : β, (∑ x₁ : α, ∑ b : β, (U y₁ x₁ * (1 : Matrix β β ℂ) b₁ b)
            * (ψ (x₁, b) * star (ψ (x₂, b')))) * (Uᴴ x₂ y₂ * (1 : Matrix β β ℂ) b' b₂))
        = (∑ x₁ : α, U y₁ x₁ * ψ (x₁, b₁)) * (star (U y₂ x₂) * star (ψ (x₂, b₂))) := fun x₂ => by
      rw [Finset.sum_eq_single b₂]
      · simp only [Matrix.one_apply_eq, mul_one]
        have hl : (∑ x₁ : α, ∑ b : β, (U y₁ x₁ * (1 : Matrix β β ℂ) b₁ b)
              * (ψ (x₁, b) * star (ψ (x₂, b₂))))
            = (∑ x₁ : α, U y₁ x₁ * ψ (x₁, b₁)) * star (ψ (x₂, b₂)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_eq_single b₁]
          · simp; ring
          · intro b _ hb; simp [Matrix.one_apply_ne (Ne.symm hb)]
          · simp
        rw [hl, Matrix.conjTranspose_apply]
        ring
      · intro b' _ hb'; simp [Matrix.one_apply_ne hb']
      · simp
    simp_rw [hinner, ← Finset.mul_sum]
    simp only [ψU, star_sum, star_mul']
  have htr_conj : traceRightDensity (pureDensity ψU hψU)
      = conjDensity U hU (traceRightDensity (pureDensity ψ hψ)) := by
    apply Density.ext
    ext y₁ y₂
    rw [← hconj_pure]
    simp only [traceRightDensity, traceRight_apply, conjLeftDensity, conjDensity,
      Matrix.mul_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    have hL : ∀ b : β,
        (∑ x₂ : α, ∑ b' : β,
          (∑ x₁ : α, ∑ b'' : β, (U y₁ x₁ * (1 : Matrix β β ℂ) b b'')
              * (pureDensity ψ hψ).val (x₁, b'') (x₂, b'))
            * (Uᴴ x₂ y₂ * (1 : Matrix β β ℂ) b' b))
        = ∑ x₂ : α, ∑ x₁ : α, U y₁ x₁ * (pureDensity ψ hψ).val (x₁, b) (x₂, b) * Uᴴ x₂ y₂ := fun b => by
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [Matrix.one_apply_eq, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b'' _ hb''; simp [Matrix.one_apply_ne (Ne.symm hb'')]
        · simp
      · intro b' _ hb'; simp [Matrix.one_apply_ne hb']
      · simp
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul, Finset.mul_sum]
  rw [refBudget, noRefBudget, vonNeumannEntropy_pureDensity ψ hψ, sub_zero,
    vonNeumannEntropy_traceLeft_pureDensity ψ hψ,
    vonNeumannEntropy_measX_pureDensity ψ hψ]
  have hY : vonNeumannEntropy (measYDensity U hU (pureDensity ψ hψ))
      = vonNeumannEntropy (dephased (conjDensity U hU (traceRightDensity (pureDensity ψ hψ)))) := by
    rw [measYDensity, hconj_pure, ← measXDensity, vonNeumannEntropy_measX_pureDensity ψU hψU,
      htr_conj]
  rw [hY]

end PureNoGain

/-! ### Kirkwood–Dirac Quasiprobability Properties and Witness Separation -/

section KDProperties

variable {α : Type} [Fintype α] [DecidableEq α]

theorem sum_kdDist_right (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α) (x : α) :
    ∑ y : α, kdDist U ρ x y = ((ρ.val x x).re : ℂ) := by
  have h : ∑ y : α, kdDist U ρ x y = (ρ.val * (Uᴴ * U)) x x := by
    simp only [kdDist, Matrix.mul_apply]
    calc ∑ y : α, U y x * ∑ z : α, ρ.val x z * Uᴴ z y
        = ∑ y : α, ∑ z : α, ρ.val x z * (Uᴴ z y * U y x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z : α, ρ.val x z * ∑ y : α, Uᴴ z y * U y x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
  rw [h, hU.2, Matrix.mul_one]
  exact (ρ.isHermitian.coe_re_apply_self x).symm

theorem sum_kdDist_left (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α) (y : α) :
    ∑ x : α, kdDist U ρ x y = (((conjDensity U hU ρ).val y y).re : ℂ) := by
  have h : ∑ x : α, kdDist U ρ x y = (conjDensity U hU ρ).val y y := by
    simp only [kdDist, conjDensity, Matrix.mul_apply]
    calc ∑ x : α, U y x * ∑ z : α, ρ.val x z * Uᴴ z y
        = ∑ x : α, ∑ z : α, U y x * ρ.val x z * Uᴴ z y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z : α, (∑ x : α, U y x * ρ.val x z) * Uᴴ z y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul ..).symm
  rw [h]
  exact ((conjDensity U hU ρ).isHermitian.coe_re_apply_self y).symm

theorem diag_re_nonneg (ρ : Density α) (x : α) : 0 ≤ (ρ.val x x).re := by
  have h := ρ.posSemidef.diag_nonneg (i := x)
  have hre : (((ρ.val x x).re : ℝ) : ℂ) = ρ.val x x := ρ.isHermitian.coe_re_apply_self x
  exact Complex.zero_le_real.mp (hre.symm ▸ h)

theorem isKDNonneg_of_isKDIndependent (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α)
    (h : IsKDIndependent U hU ρ) : IsKDNonneg U ρ := by
  intro x y
  rw [h x y, ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact mul_nonneg (diag_re_nonneg ρ x) (diag_re_nonneg (conjDensity U hU ρ) y)⟩

theorem isKDIndependent_of_sectorDensity (U : Matrix α α ℂ) (hU : IsUnitary U) (a : α) :
    IsKDIndependent U hU (sectorDensity a) := by
  intro x y
  have hρ : ∀ i j : α, (sectorDensity a).val i j = if i = a ∧ j = a then 1 else 0 := fun i j => by
    simp only [sectorDensity, pureDensity, Matrix.of_apply]
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
  have hconj : ((conjDensity U hU (sectorDensity a)).val y y).re = ‖U y a‖ ^ 2 := by
    have hval : (conjDensity U hU (sectorDensity a)).val y y = ((‖U y a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [conjDensity, Matrix.mul_apply, hρ]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp [Complex.sq_norm, Complex.mul_conj]
        · intro i _ hi; simp [hi]
        · simp
      · intro j _ hj
        exact mul_eq_zero_of_left (Finset.sum_eq_zero fun i _ => by simp [hj]) _
      · simp
    rw [hval, Complex.ofReal_re]
  rw [hconj, kdDist, Matrix.mul_apply]
  by_cases hx : x = a
  · subst hx
    rw [Finset.sum_eq_single x]
    · simp only [hρ, and_self, ite_true, one_mul, Matrix.conjTranspose_apply, Complex.one_re,
        Complex.ofReal_one, one_mul]
      rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
    · intro j _ hj; simp [hρ, hj]
    · simp
  · simp [hρ, hx]

/-- `cliffKDNonnegWitness` is KD-nonnegative on `cliffU`. -/
theorem cliffKDNonnegWitness_isKDNonneg : IsKDNonneg cliffU cliffKDNonnegWitness := by
  intro x y
  fin_cases x <;> fin_cases y <;>
    (simp [kdDist, cliffU, cliffKDNonnegWitness, Matrix.mul_apply, Fin.sum_univ_two,
       Matrix.conjTranspose_apply];
     norm_num)

/-- `cliffKDNonnegWitness` is NOT KD-independent on `cliffU` (`KD(0,0) = 87/250 ≠ 1113/2500 = p₀ q₀`). -/
theorem cliffKDNonnegWitness_not_isKDIndependent :
    ¬ IsKDIndependent cliffU cliffU_isUnitary cliffKDNonnegWitness := by
  intro h
  have h00 := h 0 0
  have hkd : kdDist cliffU cliffKDNonnegWitness 0 0 = (87 / 250 : ℂ) := by
    simp [kdDist, cliffU, cliffKDNonnegWitness, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, map_ofNat]
    norm_num
  have hp0 : (cliffKDNonnegWitness.val 0 0).re = (7 / 10 : ℝ) := by
    simp [cliffKDNonnegWitness]
  have hq0 : ((conjDensity cliffU cliffU_isUnitary cliffKDNonnegWitness).val 0 0).re
      = (159 / 250 : ℝ) := by
    simp [conjDensity, cliffU, cliffKDNonnegWitness, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat]
    norm_num
  rw [hkd, hp0, hq0] at h00
  have hre := congrArg Complex.re h00
  norm_num at hre

/-- `cliffKDNegWitness = |−⟩⟨−|` is NOT KD-nonnegative on `cliffU` (`KD(0, 0) = -3/50 < 0`). -/
theorem cliffKDNegWitness_not_isKDNonneg : ¬ IsKDNonneg cliffU cliffKDNegWitness := by
  intro h
  have h00 := (h 0 0).2
  have hkd : (kdDist cliffU cliffKDNegWitness 0 0).re = -(3 / 50 : ℝ) := by
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hval : kdDist cliffU cliffKDNegWitness 0 0 = -(3 / 50 : ℂ) := by
      simp only [kdDist, cliffU, cliffKDNegWitness, pureDensity, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue, ite_true, one_ne_zero, ite_false,
        Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_neg, map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal]
      have hcast : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
        Complex.ofReal_inv _
      rw [hcast]
      calc (5⁻¹ : ℂ) * 3 * (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (5⁻¹ * 3)
              + (Real.sqrt 2 : ℂ)⁻¹ * -((Real.sqrt 2 : ℂ)⁻¹) * (5⁻¹ * 4))
          = (3 / 5 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (3 / 5)
              - ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (4 / 5)) := by ring
        _ = (3 / 5 : ℂ) * ((1 / 2 : ℂ) * (3 / 5) - (1 / 2 : ℂ) * (4 / 5)) := by rw [h2]
        _ = -(3 / 50 : ℂ) := by norm_num
    rw [hval]; norm_num
  linarith

end KDProperties

/-! ### Concavity of von Neumann Entropy -/

section Concavity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Klein's inequality: `D(ρ ‖ σ) ≥ 0` for any two density operators with `supp ρ ⊆ supp σ`. -/
theorem relEntropy_density_nonneg (ρ σ : Density ι) (hsupp : SuppLE ρ.val σ.val) :
    0 ≤ relEntropy ρ.val σ.val := by
  rw [relEntropy_eq_sum ρ.posSemidef σ.posSemidef]
  have h1 : ∀ i j : ι,
      overlapWeight ρ.isHermitian σ.isHermitian i j
        * (ρ.isHermitian.eigenvalues i - σ.isHermitian.eigenvalues j)
      ≤ overlapWeight ρ.isHermitian σ.isHermitian i j
        * (ρ.isHermitian.eigenvalues i
            * (Real.log (ρ.isHermitian.eigenvalues i) - Real.log (σ.isHermitian.eigenvalues j))) := by
    intro i j
    set a := ρ.isHermitian.eigenvalues i
    set b := σ.isHermitian.eigenvalues j
    set w := overlapWeight ρ.isHermitian σ.isHermitian i j
    have ha : 0 ≤ a := ρ.eigenvalues_nonneg i
    have hb : 0 ≤ b := σ.eigenvalues_nonneg j
    have hw : 0 ≤ w := overlapWeight_nonneg _ _ i j
    by_cases ha0 : a = 0
    · rw [ha0]; simp only [zero_sub, zero_mul, mul_zero]; nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hb0 : b = 0
      · have hw0 : w = 0 :=
          overlapWeight_eq_zero ρ.posSemidef σ.posSemidef
            (hsupp.mul_supportProj σ.isHermitian) ha0 hb0
        rw [hw0]; simp
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        refine mul_le_mul_of_nonneg_left ?_ hw
        have hlog : Real.log (b / a) ≤ b / a - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
        rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
        have hcancel : a * (b / a - 1) = b - a := by field_simp [ha_pos.ne']
        linarith
  have hsum_le : ∑ i : ι, ∑ j : ι,
      overlapWeight ρ.isHermitian σ.isHermitian i j
        * (ρ.isHermitian.eigenvalues i - σ.isHermitian.eigenvalues j)
      ≤ ∑ i : ι, ∑ j : ι,
      overlapWeight ρ.isHermitian σ.isHermitian i j
        * (ρ.isHermitian.eigenvalues i
            * (Real.log (ρ.isHermitian.eigenvalues i) - Real.log (σ.isHermitian.eigenvalues j))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
  have hzero : ∑ i : ι, ∑ j : ι,
      overlapWeight ρ.isHermitian σ.isHermitian i j
        * (ρ.isHermitian.eigenvalues i - σ.isHermitian.eigenvalues j) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hL : (∑ i : ι, ∑ j : ι, overlapWeight ρ.isHermitian σ.isHermitian i j
          * ρ.isHermitian.eigenvalues i) = 1 := by
      calc ∑ i : ι, ∑ j : ι, overlapWeight ρ.isHermitian σ.isHermitian i j * ρ.isHermitian.eigenvalues i
          = ∑ i : ι, (∑ j : ι, overlapWeight ρ.isHermitian σ.isHermitian i j) * ρ.isHermitian.eigenvalues i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
        _ = ∑ i : ι, ρ.isHermitian.eigenvalues i := by
            simp_rw [sum_overlapWeight_right, one_mul]
        _ = 1 := ρ.sum_eigenvalues
    have hR : (∑ i : ι, ∑ j : ι, overlapWeight ρ.isHermitian σ.isHermitian i j
          * σ.isHermitian.eigenvalues j) = 1 := by
      rw [Finset.sum_comm]
      calc ∑ j : ι, ∑ i : ι, overlapWeight ρ.isHermitian σ.isHermitian i j * σ.isHermitian.eigenvalues j
          = ∑ j : ι, (∑ i : ι, overlapWeight ρ.isHermitian σ.isHermitian i j) * σ.isHermitian.eigenvalues j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
        _ = ∑ j : ι, σ.isHermitian.eigenvalues j := by
            simp_rw [sum_overlapWeight_left, one_mul]
        _ = 1 := σ.sum_eigenvalues
    linarith
  linarith

/-- Matrix square root `cfc Real.sqrt A` of a positive semidefinite matrix `A`. -/
private noncomputable def psdSqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt A

private theorem psdSqrt_isHermitian (A : Matrix ι ι ℂ) : (psdSqrt A).IsHermitian :=
  cfc_predicate Real.sqrt A

private theorem psdSqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    psdSqrt A * psdSqrt A = A := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ A) := Matrix.finite_real_spectrum.continuousOn _
  rw [psdSqrt, ← cfc_mul Real.sqrt Real.sqrt A hcont hcont]
  have hcongr : ∀ x ∈ spectrum ℝ A, Real.sqrt x * Real.sqrt x = x := fun x hx => by
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [cfc_congr hcongr]
  exact cfc_id' ℝ A hA.1

/-- For a PSD matrix `A`, `star v ⬝ᵥ (A *ᵥ v) = 0` implies `A *ᵥ v = 0`. -/
private theorem mulVec_eq_zero_of_quad_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {v : ι → ℂ} (hv : star v ⬝ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  have hnorm : star (psdSqrt A *ᵥ v) ⬝ᵥ (psdSqrt A *ᵥ v) = 0 := by
    calc star (psdSqrt A *ᵥ v) ⬝ᵥ (psdSqrt A *ᵥ v)
        = (star v ᵥ* (psdSqrt A)ᴴ) ⬝ᵥ (psdSqrt A *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ ((psdSqrt A)ᴴ *ᵥ (psdSqrt A *ᵥ v)) :=
          (Matrix.dotProduct_mulVec (star v) (psdSqrt A)ᴴ (psdSqrt A *ᵥ v)).symm
      _ = star v ⬝ᵥ (((psdSqrt A)ᴴ * psdSqrt A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ (A *ᵥ v) := by rw [(psdSqrt_isHermitian A).eq, psdSqrt_mul_self hA]
      _ = 0 := hv
  have hsv0 : psdSqrt A *ᵥ v = 0 := by
    ext i
    have hsum : ∑ j : ι, ‖(psdSqrt A *ᵥ v) j‖ ^ 2 = 0 := by
      have hre : (star (psdSqrt A *ᵥ v) ⬝ᵥ (psdSqrt A *ᵥ v)).re
          = ∑ j : ι, ‖(psdSqrt A *ᵥ v) j‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm, Complex.zero_re] at hre
      exact hre.symm
    have hi : ‖(psdSqrt A *ᵥ v) i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  calc A *ᵥ v = (psdSqrt A * psdSqrt A) *ᵥ v := by rw [psdSqrt_mul_self hA]
    _ = psdSqrt A *ᵥ (psdSqrt A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hsv0, Matrix.mulVec_zero]

/-- Concavity of von Neumann entropy: `S((1 - ε) ρ + ε σ) ≥ (1 - ε) S(ρ) + ε S(σ)` for `ε ∈ (0, 1)`. -/
theorem vonNeumannEntropy_convex_comb_ge (ρ σ τ : Density ι) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : τ.val = ((1 - ε : ℝ) : ℂ) • ρ.val + ((ε : ℝ) : ℂ) • σ.val) :
    (1 - ε) * vonNeumannEntropy ρ + ε * vonNeumannEntropy σ ≤ vonNeumannEntropy τ := by
  have h1m : 0 < 1 - ε := by linarith
  have hsupp_of : ∀ (A B : Matrix ι ι ℂ), A.PosSemidef → B.PosSemidef →
      ∀ {c d : ℝ}, 0 < c → 0 < d → SuppLE A ((c : ℂ) • A + (d : ℂ) • B) := by
    intro A B hA hB c d hc hd v hv
    have hq : star v ⬝ᵥ (((c : ℂ) • A + (d : ℂ) • B) *ᵥ v) = 0 := by rw [hv]; simp
    have hexp : star v ⬝ᵥ (((c : ℂ) • A + (d : ℂ) • B) *ᵥ v)
        = (c : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) + (d : ℂ) * (star v ⬝ᵥ (B *ᵥ v)) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hexp] at hq
    have hq_re := congrArg Complex.re hq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hq_re
    have hAq := hA.dotProduct_mulVec_nonneg v
    have hBq := hB.dotProduct_mulVec_nonneg v
    have hAre : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := (Complex.le_def.mp hAq).1
    have hBre : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re := (Complex.le_def.mp hBq).1
    have hA0_re : (star v ⬝ᵥ (A *ᵥ v)).re = 0 := by nlinarith
    have hA0_im : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := (Complex.le_def.mp hAq).2.symm
    exact mulVec_eq_zero_of_quad_eq_zero hA (Complex.ext hA0_re hA0_im)
  have hsupp1 : SuppLE ρ.val τ.val := by rw [hτ]; exact hsupp_of ρ.val σ.val ρ.posSemidef σ.posSemidef h1m hε0
  have hsupp2 : SuppLE σ.val τ.val := by
    rw [hτ, add_comm]; exact hsupp_of σ.val ρ.val σ.posSemidef ρ.posSemidef hε0 h1m
  have hd1 := relEntropy_density_nonneg ρ τ hsupp1
  have hd2 := relEntropy_density_nonneg σ τ hsupp2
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
  nlinarith

end Concavity

/-! ### Local Qubit-Catalysis Criterion (Theorem 24) -/

section Theorem24

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Positivity of the state-weighted quadratic form `⟨G, G⟩_ρ`. -/
private theorem kdInner_self_nonneg (ρ : Density α) (G : Matrix α α ℂ) :
    0 ≤ (kdInner ρ G G).re ∧ (kdInner ρ G G).im = 0 := by
  have hpsd : (Gᴴ * ρ.val * G).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using ρ.posSemidef.mul_mul_conjTranspose_same Gᴴ
  have htr := trace_re_of_posSemidef hpsd
  have hre : 0 ≤ (Gᴴ * ρ.val * G).trace.re := by
    rw [trace_re_eq_sum_eigenvalues hpsd.1]
    exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i
  have him : (Gᴴ * ρ.val * G).trace.im = 0 := by
    rw [← htr, Complex.ofReal_im]
  exact ⟨hre, him⟩

/-- Conjugate symmetry of `kdInner ρ`. -/
private theorem kdInner_conj_symm (ρ : Density α) (G H : Matrix α α ℂ) :
    star (kdInner ρ G H) = kdInner ρ H G := by
  simp only [kdInner]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ρ.isHermitian.eq, Matrix.mul_assoc]

/-- Cauchy–Schwarz for `kdInner ρ`: `‖⟨G, H⟩_ρ‖² ≤ ⟨G, G⟩_ρ.re * ⟨H, H⟩_ρ.re`. -/
private theorem kdInner_cauchy_schwarz (ρ : Density α) (G H : Matrix α α ℂ) :
    ‖kdInner ρ G H‖ ^ 2 ≤ (kdInner ρ G G).re * (kdInner ρ H H).re := by
  set a := (kdInner ρ G G).re
  set b := (kdInner ρ H H).re
  set z := kdInner ρ G H
  have ha : 0 ≤ a := (kdInner_self_nonneg ρ G).1
  have hb : 0 ≤ b := (kdInner_self_nonneg ρ H).1
  by_cases hb0 : b = 0
  · have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * ‖z‖ ^ 2 := fun t => by
      let W := (t : ℂ) • G + star z • H
      have hw := (kdInner_self_nonneg ρ W).1
      have hexp : (kdInner ρ W W).re = t ^ 2 * a + 2 * t * ‖z‖ ^ 2 + ‖z‖ ^ 2 * b := by
        have hc : kdInner ρ W W
            = ((t ^ 2 : ℝ) : ℂ) * kdInner ρ G G
              + (t : ℂ) * star z * kdInner ρ G H
              + (t : ℂ) * z * kdInner ρ H G
              + ((‖z‖ ^ 2 : ℝ) : ℂ) * kdInner ρ H H := by
          simp only [W, kdInner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.star_def,
            Complex.conj_ofReal, starRingEnd_self_apply]
          rw [Complex.sq_norm, ← Complex.mul_conj]
          push_cast; ring
        have hsym : kdInner ρ H G = star z := (kdInner_conj_symm ρ G H).symm
        have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
        have h1 : (t : ℂ) * star z * z + (t : ℂ) * z * star z = ((2 * t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
          calc (t : ℂ) * star z * z + (t : ℂ) * z * star z
              = (2 : ℂ) * (t : ℂ) * (z * star z) := by ring
            _ = (2 : ℂ) * (t : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
            _ = ((2 * t * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        have hG_re : kdInner ρ G G = (a : ℂ) :=
          Complex.ext rfl (kdInner_self_nonneg ρ G).2
        have hH_re : kdInner ρ H H = (b : ℂ) :=
          Complex.ext rfl (kdInner_self_nonneg ρ H).2
        rw [hc, hsym]
        change (((t ^ 2 : ℝ) : ℂ) * kdInner ρ G G
          + (t : ℂ) * star z * z + (t : ℂ) * z * star z
          + ((‖z‖ ^ 2 : ℝ) : ℂ) * kdInner ρ H H).re = _
        rw [add_assoc (((t ^ 2 : ℝ) : ℂ) * kdInner ρ G G), h1, hG_re, hH_re]
        norm_cast
      rw [hexp, hb0, mul_zero, add_zero] at hw
      exact hw
    by_contra hlt
    push Not at hlt
    rw [hb0, mul_zero] at hlt
    have hpos : 0 < ‖z‖ ^ 2 := hlt
    have hneg := hquad (-(a + 1)⁻¹ * (‖z‖ ^ 2))
    have ha1 : 0 < a + 1 := by linarith
    have hneg' : (-(a + 1)⁻¹ * ‖z‖ ^ 2) ^ 2 * a + 2 * (-(a + 1)⁻¹ * ‖z‖ ^ 2) * ‖z‖ ^ 2 < 0 := by
      have hfac : (-(a + 1)⁻¹ * ‖z‖ ^ 2) ^ 2 * a + 2 * (-(a + 1)⁻¹ * ‖z‖ ^ 2) * ‖z‖ ^ 2
          = -((‖z‖ ^ 2) ^ 2 * (a + 2) / (a + 1) ^ 2) := by
        field_simp [ha1.ne']; ring
      rw [hfac]
      have hnum : 0 < (‖z‖ ^ 2) ^ 2 * (a + 2) := by positivity
      have hden : 0 < (a + 1) ^ 2 := by positivity
      linarith [div_pos hnum hden]
    linarith
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let W := (b : ℂ) • G - star z • H
    have hw := (kdInner_self_nonneg ρ W).1
    have hG_re : kdInner ρ G G = (a : ℂ) := Complex.ext rfl (kdInner_self_nonneg ρ G).2
    have hH_re : kdInner ρ H H = (b : ℂ) := Complex.ext rfl (kdInner_self_nonneg ρ H).2
    have hsym : kdInner ρ H G = star z := (kdInner_conj_symm ρ G H).symm
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
    have hexp : kdInner ρ W W = ((b * (b * a - ‖z‖ ^ 2) : ℝ) : ℂ) := by
      have hlin : kdInner ρ W W
          = (b : ℂ) * ((b : ℂ) * kdInner ρ G G) - (b : ℂ) * (star z * kdInner ρ G H)
            - (z * ((b : ℂ) * kdInner ρ H G) - z * (star z * kdInner ρ H H)) := by
        simp only [W, kdInner, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.star_def,
          Complex.conj_ofReal, starRingEnd_self_apply]
        ring
      rw [hlin, hG_re, hH_re, hsym]
      change (b : ℂ) * ((b : ℂ) * (a : ℂ)) - (b : ℂ) * (star z * z)
        - (z * ((b : ℂ) * star z) - z * (star z * (b : ℂ))) = _
      calc (b : ℂ) * ((b : ℂ) * (a : ℂ)) - (b : ℂ) * (star z * z)
            - (z * ((b : ℂ) * star z) - z * (star z * (b : ℂ)))
          = (b : ℂ) * ((b : ℂ) * (a : ℂ)) - (b : ℂ) * (z * star z) := by ring
        _ = (b : ℂ) * ((b : ℂ) * (a : ℂ)) - (b : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
        _ = _ := by push_cast; ring
    rw [hexp, Complex.ofReal_re] at hw
    nlinarith

/-- If `(ρ.val x x).re = 0` for a density `ρ`, then `(ρ.val * G) x x = 0` for every `G`. -/
private theorem mul_diag_eq_zero_of_diag_eq_zero (ρ : Density α) (G : Matrix α α ℂ) {x : α}
    (hx : (ρ.val x x).re = 0) : (ρ.val * G) x x = 0 := by
  have hdiag : ρ.val x x = 0 := by
    have hre : (((ρ.val x x).re : ℝ) : ℂ) = ρ.val x x := ρ.isHermitian.coe_re_apply_self x
    rw [← hre, hx, Complex.ofReal_zero]
  have hrow : ∀ y : α, ρ.val x y = 0 := fun y => by
    let e : α → ℂ := fun i => if i = x then 1 else 0
    have hq : star e ⬝ᵥ (ρ.val *ᵥ e) = 0 := by
      simp only [dotProduct, Matrix.mulVec, e, Pi.star_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simpa using hdiag
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; simp [hi]
      · simp
    have hcol : ρ.val *ᵥ e = 0 := mulVec_eq_zero_of_quad_eq_zero ρ.posSemidef hq
    have hyx : ρ.val y x = 0 := by
      have h := congrFun hcol y
      simp only [Matrix.mulVec, dotProduct, e, Pi.zero_apply] at h
      rw [Finset.sum_eq_single x] at h
      · simpa using h
      · intro j _ hj; simp [hj]
      · simp
    have hsym := congrFun (congrFun ρ.isHermitian.eq x) y
    simp only [Matrix.conjTranspose_apply] at hsym
    rw [← hsym, hyx, star_zero]
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun y _ => by rw [hrow y, zero_mul]

private theorem trace_conj_unitary {U : Matrix α α ℂ} (hU : IsUnitary U) (M : Matrix α α ℂ) :
    (U * M * Uᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hU.2, Matrix.one_mul]

/-- Forward direction of Theorem 24's algebraic criterion: if `ρ` is KD-independent, then
`kdCurvature U hU ρ G ≥ 0` for every `G` (Pythagorean identity). -/
private theorem kdCurvature_nonneg_of_isKDIndependent
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α)
    (hKD : IsKDIndependent U hU ρ) (G : Matrix α α ℂ) :
    0 ≤ kdCurvature U hU ρ G := by
    let K : Matrix α α ℂ := ρ.val * G
    let KY : Matrix α α ℂ := U * K * Uᴴ
    let c : ℂ := K.trace
    let dX : α → ℂ := fun x => if 0 < (ρ.val x x).re then K x x / ((ρ.val x x).re : ℂ) else 0
    let dY : α → ℂ := fun y =>
      if 0 < ((conjDensity U hU ρ).val y y).re
      then KY y y / (((conjDensity U hU ρ).val y y).re : ℂ) else 0
    let PX : Matrix α α ℂ := Matrix.diagonal dX
    let PY : Matrix α α ℂ := Uᴴ * Matrix.diagonal dY * U
    let S : Matrix α α ℂ := PX + PY - c • (1 : Matrix α α ℂ)
    let R : Matrix α α ℂ := G - S
    -- Compute inner products
    have hK_zero : ∀ x, ¬ 0 < (ρ.val x x).re → K x x = 0 := fun x hx => by
      have h0 : (ρ.val x x).re = 0 := le_antisymm (not_lt.mp hx) (diag_re_nonneg ρ x)
      exact mul_diag_eq_zero_of_diag_eq_zero ρ G h0
    have hKY_zero : ∀ y, ¬ 0 < ((conjDensity U hU ρ).val y y).re → KY y y = 0 := fun y hy => by
      have h0 : ((conjDensity U hU ρ).val y y).re = 0 :=
        le_antisymm (not_lt.mp hy) (diag_re_nonneg (conjDensity U hU ρ) y)
      have hKY_eq : KY = (conjDensity U hU ρ).val * (U * G * Uᴴ) := by
        simp only [KY, K, conjDensity, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU.2, Matrix.one_mul]
      rw [hKY_eq]
      exact mul_diag_eq_zero_of_diag_eq_zero (conjDensity U hU ρ) (U * G * Uᴴ) h0
    have hPX_G : kdInner ρ PX G
        = ((∑ x : α, if 0 < (ρ.val x x).re then ‖K x x‖ ^ 2 / (ρ.val x x).re else 0 : ℝ) : ℂ) := by
      simp only [kdInner, PX, Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_assoc, Matrix.diagonal_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (dX x) * K x x = _
      by_cases hx : 0 < (ρ.val x x).re
      · simp only [dX, ite_true, hx, Complex.star_def, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_div]
      · simp [dX, hx]
    have hPX_PX : kdInner ρ PX PX = kdInner ρ PX G := by
      rw [hPX_G]
      simp only [kdInner, PX, Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (dX x) * (ρ.val x x * dX x) = _
      by_cases hx : 0 < (ρ.val x x).re
      · have hre : (((ρ.val x x).re : ℝ) : ℂ) = ρ.val x x := ρ.isHermitian.coe_re_apply_self x
        simp only [dX, ite_true, hx, Complex.star_def, map_div₀, Complex.conj_ofReal]
        rw [← hre, Complex.ofReal_re]
        have hne : ((ρ.val x x).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
        rw [Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        field_simp [hne]
      · simp [dX, hx]
    have hPY_G : kdInner ρ PY G
        = ((∑ y : α, if 0 < ((conjDensity U hU ρ).val y y).re
            then ‖KY y y‖ ^ 2 / ((conjDensity U hU ρ).val y y).re else 0 : ℝ) : ℂ) := by
      have hcyc : kdInner ρ PY G = ((Matrix.diagonal dY)ᴴ * KY).trace := by
        rw [kdInner, ← trace_conj_unitary hU]
        congr 1
        simp only [PY, KY, K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc U * (Uᴴ * ((Matrix.diagonal dY)ᴴ * U) * ρ.val * G) * Uᴴ
            = (U * Uᴴ) * (Matrix.diagonal dY)ᴴ * (U * (ρ.val * G) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal dY)ᴴ * (U * (ρ.val * G) * Uᴴ) := by
              rw [hU.1, Matrix.one_mul]
      rw [hcyc]
      simp only [Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
        Matrix.diagonal_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change star (dY y) * KY y y = _
      by_cases hy : 0 < ((conjDensity U hU ρ).val y y).re
      · simp only [dY, ite_true, hy, Complex.star_def, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_div]
      · simp [dY, hy]
    have hPY_PY : kdInner ρ PY PY = kdInner ρ PY G := by
      rw [hPY_G]
      have hcyc : kdInner ρ PY PY
          = ((Matrix.diagonal dY)ᴴ * (conjDensity U hU ρ).val * Matrix.diagonal dY).trace := by
        rw [kdInner, ← trace_conj_unitary hU]
        congr 1
        simp only [PY, conjDensity, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc U * (Uᴴ * ((Matrix.diagonal dY)ᴴ * U) * ρ.val * (Uᴴ * Matrix.diagonal dY * U)) * Uᴴ
            = (U * Uᴴ) * (Matrix.diagonal dY)ᴴ * (U * ρ.val * Uᴴ) * Matrix.diagonal dY * (U * Uᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal dY)ᴴ * (U * ρ.val * Uᴴ) * Matrix.diagonal dY := by
              rw [hU.1, Matrix.one_mul, Matrix.mul_one]
      rw [hcyc]
      simp only [Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change star (dY y) * ((conjDensity U hU ρ).val y y * dY y) = _
      by_cases hy : 0 < ((conjDensity U hU ρ).val y y).re
      · have hre : (((conjDensity U hU ρ).val y y).re : ℂ) = (conjDensity U hU ρ).val y y :=
          (conjDensity U hU ρ).isHermitian.coe_re_apply_self y
        simp only [dY, ite_true, hy, Complex.star_def, map_div₀, Complex.conj_ofReal]
        rw [← hre, Complex.ofReal_re]
        have hne : (((conjDensity U hU ρ).val y y).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        rw [Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        field_simp [hne]
      · simp [dY, hy]
    have h1_G : kdInner ρ 1 G = c := by simp [kdInner, c, K]
    have h1_PX : kdInner ρ 1 PX = c := by
      simp only [kdInner, Matrix.conjTranspose_one, Matrix.one_mul, PX, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_diagonal, c]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : 0 < (ρ.val x x).re
      · have hre : (((ρ.val x x).re : ℝ) : ℂ) = ρ.val x x := ρ.isHermitian.coe_re_apply_self x
        rw [← hre]
        simp only [dX, ite_true, hx]
        have hne : ((ρ.val x x).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
        field_simp [hne]
      · simp only [dX, ite_false, hx, mul_zero]
        exact (hK_zero x hx).symm
    have h1_PY : kdInner ρ 1 PY = c := by
      have htr_KY : KY.trace = c := trace_conj_unitary hU K
      have hcyc : kdInner ρ 1 PY = ((conjDensity U hU ρ).val * Matrix.diagonal dY).trace := by
        rw [kdInner, Matrix.conjTranspose_one, Matrix.one_mul, ← trace_conj_unitary hU]
        congr 1
        simp only [PY, conjDensity]
        calc U * (ρ.val * (Uᴴ * Matrix.diagonal dY * U)) * Uᴴ
            = U * ρ.val * Uᴴ * Matrix.diagonal dY * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = U * ρ.val * Uᴴ * Matrix.diagonal dY := by rw [hU.1, Matrix.mul_one]
      rw [hcyc, ← htr_KY]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : 0 < ((conjDensity U hU ρ).val y y).re
      · have hre : (((conjDensity U hU ρ).val y y).re : ℂ) = (conjDensity U hU ρ).val y y :=
          (conjDensity U hU ρ).isHermitian.coe_re_apply_self y
        rw [← hre]
        simp only [dY, ite_true, hy]
        have hne : (((conjDensity U hU ρ).val y y).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        field_simp [hne]
      · simp only [dY, ite_false, hy, mul_zero]
        exact (hKY_zero y hy).symm
    have h1_1 : kdInner ρ 1 1 = 1 := by simp [kdInner, ρ.trace_eq_one]
    have hPX_PY : kdInner ρ PX PY = star c * c := by
      have hexp : kdInner ρ PX PY = ∑ x : α, ∑ y : α, star (dX x) * dY y * kdDist U ρ x y := by
        simp only [kdInner, PX, PY, Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply]
        have h1 : ∀ x : α, (Matrix.diagonal (star dX) * ρ.val * (Uᴴ * Matrix.diagonal dY * U)) x x
            = ∑ y : α, star (dX x) * dY y * kdDist U ρ x y := fun x => by
          rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]
          have hinner : ∀ z : α, (Uᴴ * Matrix.diagonal dY * U) z x
              = ∑ y : α, Uᴴ z y * dY y * U y x := fun z => by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_diagonal]
          simp_rw [hinner, kdDist, Matrix.mul_apply]
          calc star (dX x) * ∑ z : α, ρ.val x z * ∑ y : α, Uᴴ z y * dY y * U y x
              = ∑ z : α, ∑ y : α, star (dX x) * dY y * (U y x * (ρ.val x z * Uᴴ z y)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ y : α, star (dX x) * dY y * (U y x * ∑ z : α, ρ.val x z * Uᴴ z y) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [h1]
      rw [hexp]
      have hKD' : ∀ x y : α, star (dX x) * dY y * kdDist U ρ x y
          = star (dX x) * dY y * (((ρ.val x x).re : ℂ) * (((conjDensity U hU ρ).val y y).re : ℂ)) :=
        fun x y => by rw [hKD x y]
      simp_rw [hKD']
      have hfac : (∑ x : α, ∑ y : α,
            star (dX x) * dY y * (((ρ.val x x).re : ℂ) * (((conjDensity U hU ρ).val y y).re : ℂ)))
          = (∑ x : α, star (dX x) * ((ρ.val x x).re : ℂ))
            * (∑ y : α, dY y * (((conjDensity U hU ρ).val y y).re : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfac]
      have hXsum : ∑ x : α, star (dX x) * ((ρ.val x x).re : ℂ) = star c := by
        have h := congrArg star h1_PX
        simp only [kdInner, Matrix.conjTranspose_one, Matrix.one_mul, PX, Matrix.trace,
          Matrix.diag_apply, Matrix.mul_diagonal, star_sum, star_mul'] at h
        rw [← h]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hre : (((ρ.val x x).re : ℝ) : ℂ) = ρ.val x x := ρ.isHermitian.coe_re_apply_self x
        rw [← hre, Complex.ofReal_re, Complex.star_def, Complex.conj_ofReal]
        ring
      have hYsum : ∑ y : α, dY y * (((conjDensity U hU ρ).val y y).re : ℂ) = c := by
        have h := h1_PY
        have hcyc : kdInner ρ 1 PY = ((conjDensity U hU ρ).val * Matrix.diagonal dY).trace := by
          rw [kdInner, Matrix.conjTranspose_one, Matrix.one_mul, ← trace_conj_unitary hU]
          congr 1
          simp only [PY, conjDensity]
          calc U * (ρ.val * (Uᴴ * Matrix.diagonal dY * U)) * Uᴴ
              = U * ρ.val * Uᴴ * Matrix.diagonal dY * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = U * ρ.val * Uᴴ * Matrix.diagonal dY := by rw [hU.1, Matrix.mul_one]
        rw [hcyc] at h
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal] at h
        rw [← h]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hre : (((conjDensity U hU ρ).val y y).re : ℂ) = (conjDensity U hU ρ).val y y :=
          (conjDensity U hU ρ).isHermitian.coe_re_apply_self y
        rw [← hre, Complex.ofReal_re]; ring
      rw [hXsum, hYsum]
    have hR_nonneg := (kdInner_self_nonneg ρ R).1
    have hR_eq : (kdInner ρ R R).re = kdCurvature U hU ρ G := by
      have hPY_PX : kdInner ρ PY PX = star c * c := by
        rw [← kdInner_conj_symm ρ PX PY, hPX_PY, star_mul', star_star]; ring
      have hPX_1 : kdInner ρ PX 1 = star c := by rw [← kdInner_conj_symm ρ 1 PX, h1_PX]
      have hPY_1 : kdInner ρ PY 1 = star c := by rw [← kdInner_conj_symm ρ 1 PY, h1_PY]
      have hG_PX : kdInner ρ G PX = kdInner ρ PX G := by
        rw [← kdInner_conj_symm ρ PX G, hPX_G, Complex.star_def, Complex.conj_ofReal]
      have hG_PY : kdInner ρ G PY = kdInner ρ PY G := by
        rw [← kdInner_conj_symm ρ PY G, hPY_G, Complex.star_def, Complex.conj_ofReal]
      have hG_1 : kdInner ρ G 1 = star c := by rw [← kdInner_conj_symm ρ 1 G, h1_G]
      have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
      have hR_expand : kdInner ρ R R
          = kdInner ρ G G + ((‖c‖ ^ 2 : ℝ) : ℂ) - kdInner ρ PX G - kdInner ρ PY G := by
        have hlin : kdInner ρ R R
            = kdInner ρ G G
              - kdInner ρ G PX - kdInner ρ G PY + c * kdInner ρ G 1
              - kdInner ρ PX G + kdInner ρ PX PX + kdInner ρ PX PY - c * kdInner ρ PX 1
              - kdInner ρ PY G + kdInner ρ PY PX + kdInner ρ PY PY - c * kdInner ρ PY 1
              + star c * kdInner ρ 1 G - star c * kdInner ρ 1 PX - star c * kdInner ρ 1 PY
              + star c * c * kdInner ρ 1 1 := by
          simp only [R, S, kdInner, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
            Matrix.trace_smul, smul_eq_mul]
          ring
        rw [hlin, hG_PX, hG_PY, hG_1, hPX_PX, hPX_PY, hPX_1, hPY_PX, hPY_PY, hPY_1,
          h1_G, h1_PX, h1_PY, h1_1]
        rw [← hcc]; ring
      rw [hR_expand, hPX_G, hPY_G]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, kdCurvature, kdInner, K, KY, c]
    linarith

/-- Backward direction of Theorem 24's algebraic criterion: if `¬ IsKDIndependent U hU ρ`,
construct the bisector `G = (g + h) / √(2(1+γ))` with `kdCurvature U hU ρ G ≤ -γ < 0`. -/
private theorem exists_neg_kdCurvature_of_not_isKDIndependent
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α)
    (hnot : ¬ IsKDIndependent U hU ρ) :
    ∃ G : Matrix α α ℂ,
      (Gᴴ * ρ.val * G).trace.re = 1 ∧ (ρ.val * G).trace = 0 ∧ kdCurvature U hU ρ G < 0 := by
    unfold IsKDIndependent at hnot
    push Not at hnot
    obtain ⟨x₀, y₀, hne⟩ := hnot
    set px₀ := (ρ.val x₀ x₀).re
    set qy₀ := ((conjDensity U hU ρ).val y₀ y₀).re
    let A : Matrix α α ℂ := Matrix.single x₀ x₀ (1 : ℂ) - (px₀ : ℂ) • (1 : Matrix α α ℂ)
    let B0 : Matrix α α ℂ := Matrix.single y₀ y₀ (1 : ℂ) - (qy₀ : ℂ) • (1 : Matrix α α ℂ)
    let B : Matrix α α ℂ := Uᴴ * B0 * U
    have hA_herm : Aᴴ = A := by
      ext i j
      by_cases hi : i = x₀ <;> by_cases hj : j = x₀ <;> by_cases hij : i = j <;>
        simp [A, Matrix.conjTranspose_apply, hi, hj, hij, Ne.symm, Complex.conj_ofReal]
    have hB0_herm : B0ᴴ = B0 := by
      ext i j
      by_cases hi : i = y₀ <;> by_cases hj : j = y₀ <;> by_cases hij : i = j <;>
        simp [B0, Matrix.conjTranspose_apply, hi, hj, hij, Ne.symm, Complex.conj_ofReal]
    have hB_herm : Bᴴ = B := by
      simp [B, Matrix.conjTranspose_mul, hB0_herm, Matrix.mul_assoc]
    have hA_mean : (ρ.val * A).trace = 0 := by
      simp only [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, ρ.trace_eq_one, smul_eq_mul, mul_one]
      have h1 : (ρ.val * Matrix.single x₀ x₀ (1 : ℂ)).trace = (px₀ : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single x₀]
          · simpa [px₀] using (ρ.isHermitian.coe_re_apply_self x₀).symm
          · intro j _ hj; simp [Ne.symm hj]
          · simp
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · simp
      rw [h1, sub_self]
    have hB_mean : (ρ.val * B).trace = 0 := by
      have hcyc : (ρ.val * B).trace = ((conjDensity U hU ρ).val * B0).trace := by
        rw [← trace_conj_unitary hU]
        congr 1
        simp only [B, conjDensity]
        calc U * (ρ.val * (Uᴴ * B0 * U)) * Uᴴ
            = U * ρ.val * Uᴴ * B0 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = U * ρ.val * Uᴴ * B0 := by rw [hU.1, Matrix.mul_one]
      rw [hcyc]
      simp only [B0, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, (conjDensity U hU ρ).trace_eq_one, smul_eq_mul, mul_one]
      have h1 : ((conjDensity U hU ρ).val * Matrix.single y₀ y₀ (1 : ℂ)).trace = (qy₀ : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single y₀]
        · rw [Finset.sum_eq_single y₀]
          · simpa [qy₀] using ((conjDensity U hU ρ).isHermitian.coe_re_apply_self y₀).symm
          · intro j _ hj; simp [Ne.symm hj]
          · simp
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · simp
      rw [h1, sub_self]
    have hAB : kdInner ρ A B = kdDist U ρ x₀ y₀ - (px₀ : ℂ) * (qy₀ : ℂ) := by
      have h1 : (Matrix.single x₀ x₀ (1 : ℂ) * ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)).trace
          = kdDist U ρ x₀ y₀ := by
        have hcyc : (Matrix.single x₀ x₀ (1 : ℂ) * ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)).trace
            = (U * Matrix.single x₀ x₀ (1 : ℂ) * (ρ.val * Uᴴ) * Matrix.single y₀ y₀ (1 : ℂ)).trace := by
          rw [← trace_conj_unitary hU]
          congr 1
          calc U * (Matrix.single x₀ x₀ (1 : ℂ) * ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)) * Uᴴ
              = U * Matrix.single x₀ x₀ (1 : ℂ) * (ρ.val * Uᴴ) * Matrix.single y₀ y₀ (1 : ℂ) * (U * Uᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU.1, Matrix.mul_one]
        rw [hcyc]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, kdDist]
        rw [Finset.sum_eq_single y₀]
        · rw [Finset.sum_eq_single y₀]
          · simp only [and_self, ite_true, mul_one]
            rw [Finset.sum_eq_single x₀]
            · rw [Finset.sum_eq_single x₀]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro j _ hj
              exact mul_eq_zero_of_left (Finset.sum_eq_zero fun k _ => by simp [Ne.symm hj]) _
            · simp
          · intro i _ hi; simp [Ne.symm hi]
          · simp
        · intro y _ hy
          exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hy]
        · simp
      have h2 : (Matrix.single x₀ x₀ (1 : ℂ) * ρ.val).trace = (px₀ : ℂ) := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single x₀]
          · simpa [px₀] using (ρ.isHermitian.coe_re_apply_self x₀).symm
          · intro j _ hj; simp [Ne.symm hj]
          · simp
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · simp
      have h3 : (ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)).trace = (qy₀ : ℂ) := by
        have hcyc : (ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)).trace
            = ((conjDensity U hU ρ).val * Matrix.single y₀ y₀ (1 : ℂ)).trace := by
          rw [← trace_conj_unitary hU]
          congr 1
          simp only [conjDensity]
          calc U * (ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)) * Uᴴ
              = U * ρ.val * Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * (U * Uᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU.1, Matrix.mul_one]
        rw [hcyc]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single y₀]
        · rw [Finset.sum_eq_single y₀]
          · simpa [qy₀] using ((conjDensity U hU ρ).isHermitian.coe_re_apply_self y₀).symm
          · intro j _ hj; simp [Ne.symm hj]
          · simp
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · simp
      have hB_exp : B = Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U - (qy₀ : ℂ) • (1 : Matrix α α ℂ) := by
        simp only [B, B0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU.2]
      have hsplit : Aᴴ * ρ.val * B
          = Matrix.single x₀ x₀ (1 : ℂ) * ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U)
            - (qy₀ : ℂ) • (Matrix.single x₀ x₀ (1 : ℂ) * ρ.val)
            - (px₀ : ℂ) • (ρ.val * (Uᴴ * Matrix.single y₀ y₀ (1 : ℂ) * U))
            + ((px₀ : ℂ) * (qy₀ : ℂ)) • ρ.val := by
        rw [hA_herm, hB_exp]
        simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, mul_comm (qy₀ : ℂ) (px₀ : ℂ)]
        abel
      rw [kdInner, hsplit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        h1, h2, h3, ρ.trace_eq_one, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
      ring
    have hAB_ne : kdInner ρ A B ≠ 0 := by rw [hAB]; exact sub_ne_zero.mpr hne
    have hCS := kdInner_cauchy_schwarz ρ A B
    have hAB_pos : 0 < ‖kdInner ρ A B‖ := norm_pos_iff.mpr hAB_ne
    have ha_pos : 0 < (kdInner ρ A A).re := by
      have ha0 := (kdInner_self_nonneg ρ A).1
      by_contra hle
      have ha_eq : (kdInner ρ A A).re = 0 := le_antisymm (not_lt.mp hle) ha0
      rw [ha_eq, zero_mul] at hCS
      nlinarith [sq_pos_of_pos hAB_pos]
    have hb_pos : 0 < (kdInner ρ B B).re := by
      have hb0 := (kdInner_self_nonneg ρ B).1
      by_contra hle
      have hb_eq : (kdInner ρ B B).re = 0 := le_antisymm (not_lt.mp hle) hb0
      rw [hb_eq, mul_zero] at hCS
      nlinarith [sq_pos_of_pos hAB_pos]
    set a := Real.sqrt (kdInner ρ A A).re
    set b := Real.sqrt (kdInner ρ B B).re
    have ha : 0 < a := Real.sqrt_pos.mpr ha_pos
    have hb : 0 < b := Real.sqrt_pos.mpr hb_pos
    let ω : ℂ := star (kdInner ρ A B) / ((‖kdInner ρ A B‖ : ℝ) : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      simp only [ω, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hAB_pos, div_self hAB_pos.ne']
    let g : Matrix α α ℂ := (((a⁻¹ : ℝ) : ℂ)) • A
    let h : Matrix α α ℂ := ((((b⁻¹ : ℝ) : ℂ) * ω)) • B
    set γ : ℝ := ‖kdInner ρ A B‖ / (a * b)
    have hγ_pos : 0 < γ := div_pos hAB_pos (mul_pos ha hb)
    have hgg : kdInner ρ g g = 1 := by
      have hA_eq : kdInner ρ A A = ((a ^ 2 : ℝ) : ℂ) := by
        rw [Real.sq_sqrt ha_pos.le]
        exact Complex.ext rfl (kdInner_self_nonneg ρ A).2
      simp only [g, kdInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      change (((a⁻¹ : ℝ) : ℂ) * (((a⁻¹ : ℝ) : ℂ) * kdInner ρ A A)) = 1
      rw [hA_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : a⁻¹ * (a⁻¹ * a ^ 2) = 1 := by field_simp [ha.ne']
      rw [this, Complex.ofReal_one]
    have hhh : kdInner ρ h h = 1 := by
      have hB_eq : kdInner ρ B B = ((b ^ 2 : ℝ) : ℂ) := by
        rw [Real.sq_sqrt hb_pos.le]
        exact Complex.ext rfl (kdInner_self_nonneg ρ B).2
      have hω_mul : star ω * ω = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
        norm_num
      simp only [h, kdInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      change (((b⁻¹ : ℝ) : ℂ) * ω) * (((b⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) ω * kdInner ρ B B) = 1
      rw [hB_eq]
      have h1 : (((b⁻¹ : ℝ) : ℂ) * ω) * (((b⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) ω * ((b ^ 2 : ℝ) : ℂ))
          = (star ω * ω) * ((b⁻¹ * b⁻¹ * b ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def]; push_cast; ring
      rw [h1, hω_mul, one_mul]
      have : b⁻¹ * b⁻¹ * b ^ 2 = 1 := by field_simp [hb.ne']
      rw [this, Complex.ofReal_one]
    have hgh : kdInner ρ g h = (γ : ℂ) := by
      simp only [g, h, kdInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      change (((b⁻¹ : ℝ) : ℂ) * ω) * (((a⁻¹ : ℝ) : ℂ) * kdInner ρ A B) = (γ : ℂ)
      have hωz : ω * kdInner ρ A B = ((‖kdInner ρ A B‖ : ℝ) : ℂ) := by
        simp only [ω]
        rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        have hne' : ((‖kdInner ρ A B‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAB_pos.ne'
        rw [sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hne']
      calc (((b⁻¹ : ℝ) : ℂ) * ω) * (((a⁻¹ : ℝ) : ℂ) * kdInner ρ A B)
          = ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) * (ω * kdInner ρ A B) := by ring
        _ = ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) * ((‖kdInner ρ A B‖ : ℝ) : ℂ) := by rw [hωz]
        _ = (γ : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            exact congrArg ((↑) : ℝ → ℂ) (by simp only [γ]; field_simp [ha.ne', hb.ne'])
    have hhg : kdInner ρ h g = (γ : ℂ) := by
      rw [← kdInner_conj_symm ρ g h, hgh, Complex.star_def, Complex.conj_ofReal]
    -- Bisector G
    set s : ℝ := Real.sqrt (2 * (1 + γ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    let G : Matrix α α ℂ := (((s⁻¹ : ℝ) : ℂ)) • (g + h)
    refine ⟨G, ?_, ?_, ?_⟩
    · -- ‖G‖_ρ² = 1
      have hGG : kdInner ρ G G = 1 := by
        have hsum : kdInner ρ (g + h) (g + h) = ((2 * (1 + γ) : ℝ) : ℂ) := by
          have hexp : kdInner ρ (g + h) (g + h)
              = kdInner ρ g g + kdInner ρ g h + kdInner ρ h g + kdInner ρ h h := by
            simp only [kdInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
              Matrix.trace_add]
            ring
          rw [hexp, hgg, hgh, hhg, hhh]; push_cast; ring
        simp only [G, kdInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        change ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * kdInner ρ (g + h) (g + h)) = 1
        rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have : s⁻¹ * (s⁻¹ * (2 * (1 + γ))) = 1 := by
          have hs2 : s ^ 2 = 2 * (1 + γ) := Real.sq_sqrt (by linarith)
          rw [← hs2]; field_simp [hs_pos.ne']
        rw [this, Complex.ofReal_one]
      change (kdInner ρ G G).re = 1
      rw [hGG, Complex.one_re]
    · -- Tr(ρ G) = 0
      simp only [G, g, h, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
        hA_mean, hB_mean, smul_zero, add_zero]
    · -- kdCurvature U hU ρ G ≤ -γ < 0
      have hgG : kdInner ρ g G = ((Real.sqrt ((1 + γ) / 2) : ℝ) : ℂ) := by
        have hlin : kdInner ρ g G = ((s⁻¹ : ℝ) : ℂ) * (kdInner ρ g g + kdInner ρ g h) := by
          simp only [G, kdInner, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
            Matrix.trace_add, smul_eq_mul]
        rw [hlin, hgg, hgh, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
        refine congrArg ((↑) : ℝ → ℂ) ?_
        have h1 : s⁻¹ * (1 + γ) = (1 + γ) / Real.sqrt (2 * (1 + γ)) := by
          simp only [s, div_eq_inv_mul]
        rw [h1, Real.sqrt_div (by linarith : (0 : ℝ) ≤ 1 + γ)]
        have hsq : Real.sqrt (2 * (1 + γ)) = Real.sqrt 2 * Real.sqrt (1 + γ) :=
          Real.sqrt_mul (by norm_num) (1 + γ)
        rw [hsq]
        have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have h1gpos : 0 < Real.sqrt (1 + γ) := Real.sqrt_pos.mpr (by linarith)
        have hmul : Real.sqrt (1 + γ) * Real.sqrt (1 + γ) = 1 + γ :=
          Real.mul_self_sqrt (by linarith)
        field_simp [h2pos.ne', h1gpos.ne']
        linarith
      have hhG : kdInner ρ h G = ((Real.sqrt ((1 + γ) / 2) : ℝ) : ℂ) := by
        have hlin : kdInner ρ h G = ((s⁻¹ : ℝ) : ℂ) * (kdInner ρ h g + kdInner ρ h h) := by
          simp only [G, kdInner, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
            Matrix.trace_add, smul_eq_mul]
        rw [hlin, hhg, hhh, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
        refine congrArg ((↑) : ℝ → ℂ) ?_
        have h1 : s⁻¹ * (γ + 1) = (1 + γ) / Real.sqrt (2 * (1 + γ)) := by
          simp only [s, div_eq_inv_mul]; ring
        rw [h1, Real.sqrt_div (by linarith : (0 : ℝ) ≤ 1 + γ), Real.sqrt_mul (by norm_num)]
        have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have h1gpos : 0 < Real.sqrt (1 + γ) := Real.sqrt_pos.mpr (by linarith)
        have hmul : Real.sqrt (1 + γ) * Real.sqrt (1 + γ) = 1 + γ :=
          Real.mul_self_sqrt (by linarith)
        field_simp [h2pos.ne', h1gpos.ne']
        linarith
      -- Cauchy-Schwarz bound for any diagonal matrix D on X
      have hcs_diag : ∀ (σ : Density α) (d : α → ℂ) (H : Matrix α α ℂ),
          (kdInner σ (Matrix.diagonal d) (Matrix.diagonal d)).re = 1 →
          ‖kdInner σ (Matrix.diagonal d) H‖ ^ 2
            ≤ ∑ x : α, if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re else 0 := by
        intro σ d H hd1
        have hsum_d : ∑ x : α, (σ.val x x).re * ‖d x‖ ^ 2 = 1 := by
          have h1 : kdInner σ (Matrix.diagonal d) (Matrix.diagonal d)
              = ((∑ x : α, (σ.val x x).re * ‖d x‖ ^ 2 : ℝ) : ℂ) := by
            simp only [kdInner, Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
              Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sum,
              Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hre : (((σ.val x x).re : ℝ) : ℂ) = σ.val x x := σ.isHermitian.coe_re_apply_self x
            change star (d x) * (σ.val x x * d x) = ((σ.val x x).re : ℂ) * ((‖d x‖ ^ 2 : ℝ) : ℂ)
            rw [Complex.sq_norm, Complex.star_def, ← Complex.mul_conj]
            calc (starRingEnd ℂ) (d x) * (σ.val x x * d x)
                = (starRingEnd ℂ) (d x) * (((σ.val x x).re : ℂ) * d x) := by rw [hre]
              _ = ((σ.val x x).re : ℂ) * (d x * (starRingEnd ℂ) (d x)) := by ring
          rw [h1, Complex.ofReal_re] at hd1
          exact hd1
        have hinner : kdInner σ (Matrix.diagonal d) H = ∑ x : α, star (d x) * (σ.val * H) x x := by
          simp [kdInner, Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
            Matrix.mul_assoc, Matrix.diagonal_mul]
        rw [hinner]
        have htri : ‖∑ x : α, star (d x) * (σ.val * H) x x‖
            ≤ ∑ x : α, (Real.sqrt (σ.val x x).re * ‖d x‖)
                * (if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0) := by
          calc ‖∑ x : α, star (d x) * (σ.val * H) x x‖
              ≤ ∑ x : α, ‖star (d x) * (σ.val * H) x x‖ := norm_sum_le _ _
            _ = ∑ x : α, (Real.sqrt (σ.val x x).re * ‖d x‖)
                  * (if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [norm_mul, norm_star]
                by_cases hx : 0 < (σ.val x x).re
                · simp only [ite_true, hx]
                  have hsp : Real.sqrt (σ.val x x).re ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
                  field_simp [hsp]
                · simp only [ite_false, hx, mul_zero]
                  have h0 : (σ.val x x).re = 0 := le_antisymm (not_lt.mp hx) (diag_re_nonneg σ x)
                  rw [mul_diag_eq_zero_of_diag_eq_zero σ H h0, norm_zero, mul_zero]
        have hsq := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun x : α => Real.sqrt (σ.val x x).re * ‖d x‖)
          (fun x : α => if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0)
        have hle_sum : ‖∑ x : α, star (d x) * (σ.val * H) x x‖ ^ 2
            ≤ (∑ x : α, (Real.sqrt (σ.val x x).re * ‖d x‖) ^ 2)
              * (∑ x : α, (if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0) ^ 2) := by
          have hnn1 : 0 ≤ ∑ x : α, (Real.sqrt (σ.val x x).re * ‖d x‖) ^ 2 :=
            Finset.sum_nonneg fun x _ => sq_nonneg _
          have hnn2 : 0 ≤ ∑ x : α, (if 0 < (σ.val x x).re
              then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0) ^ 2 :=
            Finset.sum_nonneg fun x _ => sq_nonneg _
          calc ‖∑ x : α, star (d x) * (σ.val * H) x x‖ ^ 2
              ≤ (Real.sqrt (∑ x : α, (Real.sqrt (σ.val x x).re * ‖d x‖) ^ 2)
                  * Real.sqrt (∑ x : α, (if 0 < (σ.val x x).re
                      then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0) ^ 2)) ^ 2 := by
                exact pow_le_pow_left₀ (norm_nonneg _) (htri.trans hsq) 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        have h1eq : (∑ x : α, (Real.sqrt (σ.val x x).re * ‖d x‖) ^ 2) = 1 := by
          rw [← hsum_d]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow, Real.sq_sqrt (diag_re_nonneg σ x)]
        have h2eq : (∑ x : α, (if 0 < (σ.val x x).re
              then ‖(σ.val * H) x x‖ / Real.sqrt (σ.val x x).re else 0) ^ 2)
            = ∑ x : α, if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : 0 < (σ.val x x).re
          · simp only [ite_true, hx, div_pow, Real.sq_sqrt hx.le]
          · simp [hx]
        rw [h1eq, one_mul, h2eq] at hle_sum
        exact hle_sum
      -- Apply hcs_diag to g (diagonal in X) and h (diagonal in Y)
      let dg : α → ℂ := fun x => ((a⁻¹ : ℝ) : ℂ) * ((if x = x₀ then 1 else 0) - (px₀ : ℂ))
      have hg_diag : g = Matrix.diagonal dg := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : i = x₀ <;> simp [g, A, dg, hi, Ne.symm]
        · simp only [g, A, dg, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
            Matrix.diagonal_apply_ne _ hij, smul_eq_mul, Matrix.single_apply]
          have hne' : ¬ (x₀ = i ∧ x₀ = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
          simp [hne']
      have hX_lb : (1 + γ) / 2
          ≤ ∑ x : α, if 0 < (ρ.val x x).re then ‖(ρ.val * G) x x‖ ^ 2 / (ρ.val x x).re else 0 := by
        have hcs := hcs_diag ρ dg G (by rw [← hg_diag, hgg, Complex.one_re])
        rw [← hg_diag, hgG, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)] at hcs
        exact hcs
      let dh : α → ℂ := fun y => (((b⁻¹ : ℝ) : ℂ) * ω) * ((if y = y₀ then 1 else 0) - (qy₀ : ℂ))
      have hh_diag : U * h * Uᴴ = Matrix.diagonal dh := by
        have hB_conj : U * B * Uᴴ = B0 := by
          calc U * (Uᴴ * B0 * U) * Uᴴ
              = (U * Uᴴ) * B0 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = B0 := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
        rw [show U * h * Uᴴ = (((b⁻¹ : ℝ) : ℂ) * ω) • (U * B * Uᴴ) by simp [h]]
        rw [hB_conj]
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : i = y₀ <;> simp [B0, dh, hi, Ne.symm]
        · simp only [B0, dh, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
            Matrix.diagonal_apply_ne _ hij, smul_eq_mul, Matrix.single_apply]
          have hne' : ¬ (y₀ = i ∧ y₀ = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
          simp [hne']
      have hY_lb : (1 + γ) / 2
          ≤ ∑ y : α, if 0 < ((conjDensity U hU ρ).val y y).re
              then ‖(U * (ρ.val * G) * Uᴴ) y y‖ ^ 2 / ((conjDensity U hU ρ).val y y).re else 0 := by
        have hconj_inner : ∀ X Y : Matrix α α ℂ,
            kdInner (conjDensity U hU ρ) (U * X * Uᴴ) (U * Y * Uᴴ) = kdInner ρ X Y := fun X Y => by
          rw [kdInner, kdInner]
          simp only [conjDensity, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc (U * (Xᴴ * Uᴴ) * (U * ρ.val * Uᴴ) * (U * Y * Uᴴ)).trace
              = (U * (Xᴴ * ρ.val * Y) * Uᴴ).trace := by
                congr 1
                calc U * (Xᴴ * Uᴴ) * (U * ρ.val * Uᴴ) * (U * Y * Uᴴ)
                    = U * Xᴴ * (Uᴴ * U) * ρ.val * (Uᴴ * U) * Y * Uᴴ := by
                      simp only [Matrix.mul_assoc]
                  _ = U * (Xᴴ * ρ.val * Y) * Uᴴ := by
                      rw [hU.2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Xᴴ * ρ.val * Y).trace := trace_conj_unitary hU _
        have hcs := hcs_diag (conjDensity U hU ρ) dh (U * G * Uᴴ)
          (by rw [← hh_diag, hconj_inner, hhh, Complex.one_re])
        rw [← hh_diag, hconj_inner, hhG, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)] at hcs
        have hKY_eq : (conjDensity U hU ρ).val * (U * G * Uᴴ) = U * (ρ.val * G) * Uᴴ := by
          simp only [conjDensity, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU.2, Matrix.one_mul]
        simpa only [hKY_eq] using hcs
      have hGG1 : (Gᴴ * ρ.val * G).trace.re = 1 := by
        have hGG : kdInner ρ G G = 1 := by
          have hsum : kdInner ρ (g + h) (g + h) = ((2 * (1 + γ) : ℝ) : ℂ) := by
            have hexp : kdInner ρ (g + h) (g + h)
                = kdInner ρ g g + kdInner ρ g h + kdInner ρ h g + kdInner ρ h h := by
              simp only [kdInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
                Matrix.trace_add]
              ring
            rw [hexp, hgg, hgh, hhg, hhh]; push_cast; ring
          simp only [G, kdInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          change ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * kdInner ρ (g + h) (g + h)) = 1
          rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have : s⁻¹ * (s⁻¹ * (2 * (1 + γ))) = 1 := by
            have hs2 : s ^ 2 = 2 * (1 + γ) := Real.sq_sqrt (by linarith)
            rw [← hs2]; field_simp [hs_pos.ne']
          rw [this, Complex.ofReal_one]
        change (kdInner ρ G G).re = 1; rw [hGG, Complex.one_re]
      have htr0 : (ρ.val * G).trace = 0 := by
        simp only [G, g, h, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
          hA_mean, hB_mean, smul_zero, add_zero]
      unfold kdCurvature
      dsimp only
      rw [hGG1, htr0, norm_zero, zero_pow two_ne_zero]
      linarith

/-- **Algebraic half of Theorem 24:**
There exists a mean-zero unit-norm `G` with `kdCurvature U hU ρ G < 0` if and only if
`ρ` is not Kirkwood–Dirac independent. -/
theorem exists_neg_kdCurvature_iff_not_isKDIndependent
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α) :
    (∃ G : Matrix α α ℂ,
        (Gᴴ * ρ.val * G).trace.re = 1 ∧ (ρ.val * G).trace = 0 ∧ kdCurvature U hU ρ G < 0)
      ↔ ¬ IsKDIndependent U hU ρ :=
  ⟨fun ⟨G, _, _, hneg⟩ hKD => not_lt_of_ge (kdCurvature_nonneg_of_isKDIndependent U hU ρ hKD G) hneg,
   exists_neg_kdCurvature_of_not_isKDIndependent U hU ρ⟩

/-- Helper `2 × 2` block matrix in Theorem 24's measurement decomposition. -/
private noncomputable def kdBlock2 (p r ε : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - ε) * p : ℝ) : ℂ), (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * k);
     (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * star k), (((ε * r : ℝ) : ℂ))]

/-- For a `2 × 2` PSD matrix `kdBlock2 p r ε k`, bound its entropy
contribution `-(M * matLog M).trace.re` in terms of its eigenvalues `λ₊ ≥ λ₋ ≥ 0`. -/
private theorem neg_trace_matLog_fin2_le {p r ε : ℝ} {k : ℂ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hcs : ‖k‖ ^ 2 ≤ p * r)
    (hsmall : ε * (r + 1) ≤ Real.exp (-1)) :
    -(kdBlock2 p r ε k * matLog (kdBlock2 p r ε k)).trace.re
      ≤ Real.negMulLog p
        + (if 0 < p then r - ‖k‖ ^ 2 / p else r) * ε * Real.log (1 / ε)
        + (if 0 < p then |1 + Real.log p| * (p + r) + |Real.negMulLog (r - ‖k‖ ^ 2 / p)|
            else |Real.negMulLog r|) * ε := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := kdBlock2 p r ε k
  by_cases hp0 : p = 0
  · subst hp0
    have hk0 : k = 0 := by
      have : ‖k‖ ^ 2 ≤ 0 := by simpa using hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
    have hMdiag : M = Matrix.diagonal (fun i : Fin 2 => if i = 0 then (0 : ℂ) else ((ε * r : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, kdBlock2, hk0]
    have htr : -(M * matLog M).trace.re = Real.negMulLog (ε * r) := by
      rw [hMdiag]
      have hM' : Matrix.diagonal (fun i : Fin 2 => if i = 0 then (0 : ℂ) else ((ε * r : ℝ) : ℂ))
          = Matrix.diagonal (fun i : Fin 2 => (((if i = 0 then (0 : ℝ) else ε * r) : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hM', matLog_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_two]
      simp [Real.negMulLog]
    rw [htr, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0), Real.negMulLog_zero, zero_add]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hlog : Real.negMulLog (ε * r) = r * ε * Real.log (1 / ε) + Real.negMulLog r * ε := by
        simp only [Real.negMulLog, one_div, Real.log_inv, Real.log_mul hε0.ne' hr_pos.ne']
        ring
      rw [hlog]
      have hle : Real.negMulLog r ≤ |Real.negMulLog r| := le_abs_self _
      nlinarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    rw [ite_eq_left hp_pos, ite_eq_left hp_pos]
    -- Show M is PSD
    have hM_herm : M.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, kdBlock2, Matrix.conjTranspose_apply, mul_comm]
    have hM_psd : M.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v => ?_
      have h1m : 0 < 1 - ε := by linarith
      -- Quadratic form: (1-ε) p |v0|² + ε r |v1|² + 2 Re(√(ε(1-ε)) k star(v0) v1) ≥ 0
      -- since |√(ε(1-ε)) k|² = ε(1-ε)|k|² ≤ (1-ε)p * (ε r)
      have hcalc : star v ⬝ᵥ (M *ᵥ v)
          = (((1 - ε) * p * ‖v 0‖ ^ 2 + ε * r * ‖v 1‖ ^ 2
              + 2 * Real.sqrt (ε * (1 - ε)) * (k * star (v 0) * v 1).re : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, kdBlock2, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
        have h0 : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
        have h1 : star (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.sq_norm, Complex.star_def, mul_comm, Complex.mul_conj]
        have hc : k * star (v 0) * v 1 + star k * star (v 1) * v 0
            = ((2 * (k * star (v 0) * v 1).re : ℝ) : ℂ) := by
          have hst : star (k * star (v 0) * v 1) = star k * star (v 1) * v 0 := by
            simp only [star_mul', star_star]; ring
          rw [← hst, Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
        calc star (v 0) * (((1 - ε) * p : ℝ) * v 0 + (Real.sqrt (ε * (1 - ε)) : ℝ) * k * v 1)
              + star (v 1) * ((Real.sqrt (ε * (1 - ε)) : ℝ) * star k * v 0 + (ε * r : ℝ) * v 1)
            = (((1 - ε) * p : ℝ) : ℂ) * (star (v 0) * v 0)
              + ((ε * r : ℝ) : ℂ) * (star (v 1) * v 1)
              + ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)
                  * (k * star (v 0) * v 1 + star k * star (v 1) * v 0) := by ring
          _ = (((1 - ε) * p : ℝ) : ℂ) * ((‖v 0‖ ^ 2 : ℝ) : ℂ)
              + ((ε * r : ℝ) : ℂ) * ((‖v 1‖ ^ 2 : ℝ) : ℂ)
              + ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)
                  * ((2 * (k * star (v 0) * v 1).re : ℝ) : ℂ) := by rw [h0, h1, hc]
          _ = _ := by push_cast; ring
      rw [hcalc]
      refine Complex.zero_le_real.mpr ?_
      have habs : |(k * star (v 0) * v 1).re| ≤ ‖k‖ * ‖v 0‖ * ‖v 1‖ := by
        calc |(k * star (v 0) * v 1).re| ≤ ‖k * star (v 0) * v 1‖ := Complex.abs_re_le_norm _
          _ = ‖k‖ * ‖v 0‖ * ‖v 1‖ := by simp
      have hre_ge : -(‖k‖ * ‖v 0‖ * ‖v 1‖) ≤ (k * star (v 0) * v 1).re := by
        linarith [(abs_le.mp habs).1]
      have hcs2 : Real.sqrt (ε * (1 - ε)) * ‖k‖ ≤ Real.sqrt ((1 - ε) * p) * Real.sqrt (ε * r) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg k),
          ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        nlinarith [mul_pos hε0 h1m]
      have hsq : 0 ≤ (Real.sqrt ((1 - ε) * p) * ‖v 0‖ - Real.sqrt (ε * r) * ‖v 1‖) ^ 2 :=
        sq_nonneg _
      have hsq_exp : (Real.sqrt ((1 - ε) * p) * ‖v 0‖ - Real.sqrt (ε * r) * ‖v 1‖) ^ 2
          = (1 - ε) * p * ‖v 0‖ ^ 2 + ε * r * ‖v 1‖ ^ 2
            - 2 * (Real.sqrt ((1 - ε) * p) * Real.sqrt (ε * r)) * ‖v 0‖ * ‖v 1‖ := by
        have h1 : Real.sqrt ((1 - ε) * p) ^ 2 = (1 - ε) * p := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (ε * r) ^ 2 = ε * r := Real.sq_sqrt (by positivity)
        nlinarith
      have hprod_le : 2 * (Real.sqrt (ε * (1 - ε)) * ‖k‖) * ‖v 0‖ * ‖v 1‖
          ≤ 2 * (Real.sqrt ((1 - ε) * p) * Real.sqrt (ε * r)) * ‖v 0‖ * ‖v 1‖ := by
        have hnn : 0 ≤ ‖v 0‖ * ‖v 1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith
      have hmul_le : 2 * Real.sqrt (ε * (1 - ε)) * (-(‖k‖ * ‖v 0‖ * ‖v 1‖))
          ≤ 2 * Real.sqrt (ε * (1 - ε)) * (k * star (v 0) * v 1).re :=
        mul_le_mul_of_nonneg_left hre_ge (by positivity)
      linarith
    -- Let l0, l1 be the eigenvalues of M, and let lmax = max l0 l1, lmin = min l0 l1
    set l0 := hM_herm.eigenvalues 0
    set l1 := hM_herm.eigenvalues 1
    set lmax := max l0 l1
    set lmin := min l0 l1
    have hl0_nn : 0 ≤ l0 := hM_psd.eigenvalues_nonneg 0
    have hl1_nn : 0 ≤ l1 := hM_psd.eigenvalues_nonneg 1
    have hlmin_nn : 0 ≤ lmin := le_min hl0_nn hl1_nn
    have hsum_eig : lmax + lmin = (1 - ε) * p + ε * r := by
      have htr := trace_re_eq_sum_eigenvalues hM_herm
      simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, M, kdBlock2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.ofReal_re] at htr
      change (1 - ε) * p + ε * r = l0 + l1 at htr
      have hmm : lmax + lmin = l0 + l1 := max_add_min l0 l1
      linarith
    have hprod_eig : lmax * lmin = ε * (1 - ε) * (p * r - ‖k‖ ^ 2) := by
      have hdet : M.det = (l0 : ℂ) * (l1 : ℂ) := by
        have hspec : M = (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
            * Matrix.diagonal (fun i => ((hM_herm.eigenvalues i : ℝ) : ℂ))
            * star (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) :=
          (cfc_id' ℝ M hM_herm).symm.trans (cfc_eq_conj_diagonal hM_herm id)
        have hUdet : ((hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
            * star (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) = 1 :=
          Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
        conv_lhs => rw [hspec]
        rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det _), mul_assoc,
          ← Matrix.det_mul, hUdet, Matrix.det_one, mul_one,
          Matrix.det_diagonal, Fin.prod_univ_two]
      have hdet_val : M.det = ((ε * (1 - ε) * (p * r - ‖k‖ ^ 2) : ℝ) : ℂ) := by
        simp only [M, kdBlock2, Matrix.det_fin_two_of]
        have hkk : k * star k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
        have hsq : ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)
            = ((ε * (1 - ε) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
        calc (((1 - ε) * p : ℝ) : ℂ) * ((ε * r : ℝ) : ℂ)
              - (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * k)
                * (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * star k)
            = (((1 - ε) * p : ℝ) : ℂ) * ((ε * r : ℝ) : ℂ)
              - (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ))
                * (k * star k) := by ring
          _ = (((1 - ε) * p : ℝ) : ℂ) * ((ε * r : ℝ) : ℂ)
              - ((ε * (1 - ε) : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hkk]
          _ = _ := by push_cast; ring
      have hre := congrArg Complex.re (hdet_val.symm.trans hdet)
      rw [Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      have hmm : lmax * lmin = l0 * l1 := max_mul_min l0 l1
      linarith
    -- Rayleigh quotient on e_0 gives lmax ≥ (1 - ε) * p
    have hlmax_ge : (1 - ε) * p ≤ lmax := by
      have hspec : M = (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
          * Matrix.diagonal (fun i => ((hM_herm.eigenvalues i : ℝ) : ℂ))
          * star (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) :=
        (cfc_id' ℝ M hM_herm).symm.trans (cfc_eq_conj_diagonal hM_herm id)
      set W := (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
      have h00 := congrFun (congrFun hspec 0) 0
      simp only [M, kdBlock2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.star_apply] at h00
      have hW0 : ‖W 0 0‖ ^ 2 + ‖W 0 1‖ ^ 2 = 1 := by
        have hW := congrFun (congrFun (Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hW
        have hterm : ∀ j : Fin 2, W 0 j * star (W 0 j) = ((‖W 0 j‖ ^ 2 : ℝ) : ℂ) := fun j => by
          rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
        change W 0 0 * star (W 0 0) + W 0 1 * star (W 0 1) = 1 at hW
        rw [hterm 0, hterm 1, ← Complex.ofReal_add] at hW
        exact_mod_cast hW
      have h00_re : (1 - ε) * p = l0 * ‖W 0 0‖ ^ 2 + l1 * ‖W 0 1‖ ^ 2 := by
        have hterm : ∀ j : Fin 2, W 0 j * ((hM_herm.eigenvalues j : ℝ) : ℂ) * star (W 0 j)
            = ((hM_herm.eigenvalues j * ‖W 0 j‖ ^ 2 : ℝ) : ℂ) := fun j => by
          rw [Complex.ofReal_mul, Complex.sq_norm, Complex.star_def, ← Complex.mul_conj]
          ring
        have h00' : (((1 - ε) * p : ℝ) : ℂ)
            = ((l0 * ‖W 0 0‖ ^ 2 + l1 * ‖W 0 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [h00]
          simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
            Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, zero_add]
          change W 0 0 * ((l0 : ℝ) : ℂ) * star (W 0 0) + W 0 1 * ((l1 : ℝ) : ℂ) * star (W 0 1) = _
          rw [hterm 0, hterm 1, ← Complex.ofReal_add]
        exact_mod_cast h00'
      have hle0 : l0 ≤ lmax := le_max_left _ _
      have hle1 : l1 ≤ lmax := le_max_right _ _
      nlinarith [sq_nonneg ‖W 0 0‖, sq_nonneg ‖W 0 1‖]
    have hlmax_pos : 0 < lmax := by nlinarith
    -- Upper bound on lmin: lmin ≤ ε * δ where δ = r - ‖k‖²/p ≥ 0
    set δ : ℝ := r - ‖k‖ ^ 2 / p
    have hδ_nn : 0 ≤ δ := by
      have : ‖k‖ ^ 2 / p ≤ r := (div_le_iff₀ hp_pos).mpr (by linarith)
      linarith
    have hlmin_le : lmin ≤ ε * δ := by
      have h1m : 0 < 1 - ε := by linarith
      have hmul : lmax * lmin ≤ lmax * (ε * δ) := by
        rw [hprod_eig]
        have hfac : ε * (1 - ε) * (p * r - ‖k‖ ^ 2) = ((1 - ε) * p) * (ε * δ) := by
          simp only [δ]; field_simp [hp_pos.ne']
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hlmax_ge (mul_nonneg hε0.le hδ_nn)
      exact le_of_mul_le_mul_left hmul hlmax_pos
    -- Bound negMulLog lmax using concavity: negMulLog lmax ≤ negMulLog p + (1 + log p) * (p - lmax)
    have hlog_lmax : Real.negMulLog lmax
        ≤ Real.negMulLog p + |1 + Real.log p| * (p + r) * ε := by
      have hconc : Real.negMulLog lmax - Real.negMulLog p ≤ (1 + Real.log p) * (p - lmax) := by
        have h1 : Real.log (p / lmax) ≤ p / lmax - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hp_pos hlmax_pos)
        rw [Real.log_div hp_pos.ne' hlmax_pos.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hlmax_pos.le
        have h3 : lmax * (p / lmax - 1) = p - lmax := by field_simp [hlmax_pos.ne']
        simp only [Real.negMulLog]
        linarith
      have hdiff : |p - lmax| ≤ (p + r) * ε := by
        rw [abs_le]
        constructor <;> nlinarith
      have hprod : (1 + Real.log p) * (p - lmax) ≤ |1 + Real.log p| * ((p + r) * ε) := by
        calc (1 + Real.log p) * (p - lmax)
            ≤ |(1 + Real.log p) * (p - lmax)| := le_abs_self _
          _ = |1 + Real.log p| * |p - lmax| := abs_mul _ _
          _ ≤ |1 + Real.log p| * ((p + r) * ε) :=
              mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      linarith
    -- Bound negMulLog lmin using monotonicity of negMulLog on [0, e⁻¹]
    have hlog_lmin : Real.negMulLog lmin
        ≤ δ * ε * Real.log (1 / ε) + |Real.negMulLog δ| * ε := by
      have hεδ_le : ε * δ ≤ Real.exp (-1) := by
        have hδr : δ ≤ r := by
          have : 0 ≤ ‖k‖ ^ 2 / p := div_nonneg (sq_nonneg _) hp_pos.le
          linarith
        nlinarith
      have hmono : Real.negMulLog lmin ≤ Real.negMulLog (ε * δ) := by
        -- negMulLog is monotone increasing on [0, exp(-1)]
        by_cases hl0 : lmin = 0
        · rw [hl0, Real.negMulLog_zero]
          have h1 : ε * δ ≤ 1 := hεδ_le.trans (by
            have hle : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
            rwa [Real.exp_zero] at hle)
          exact Real.negMulLog_nonneg (mul_nonneg hε0.le hδ_nn) h1
        · have hl_pos : 0 < lmin := lt_of_le_of_ne hlmin_nn (Ne.symm hl0)
          have hεδ_pos : 0 < ε * δ := lt_of_lt_of_le hl_pos hlmin_le
          -- Show negMulLog (ε*δ) - negMulLog lmin ≥ 0 via concavity or direct derivative
          -- For 0 < a ≤ b ≤ e⁻¹: b * log(b/a) ≤ (b - a) * ... wait:
          -- a log a - b log b = (a - b) log b + a log(a / b)
          -- No, use log(b / a) ≤ b / a - 1 => a log b - a log a ≤ b - a? That goes the other way!
          -- Instead: negMulLog b - negMulLog a = (a - b) * (1 + log b) + a * (b/a - 1 - log(b/a))...
          -- Wait: since log(a/b) ≤ a/b - 1, multiply by b > 0: b log(a/b) ≤ a - b,
          -- i.e. b log a - b log b ≤ a - b, i.e. -b log b + a log a ≤ (a - b)(1 + log a) (concavity)!
          -- Wait: we want negMulLog a ≤ negMulLog b, i.e., a log a - b log b ≥ 0,
          -- i.e., (b - a) * (-1 - log b) + (b - a + a log(a/b)) ≥ 0!
          -- Check: a log a - b log b = (b - a) * (-1 - log b) + (b - a + a * log (a / b))?
          -- RHS = -b - b log b + a + a log b + b - a + a log a - a log b = a log a - b log b!
          -- AND b - a + a * log(a/b) = a * (b/a - 1 - log(b/a)) ≥ 0 because log(b/a) ≤ b/a - 1!
          -- AND -1 - log b ≥ 0 because b ≤ exp(-1) implies log b ≤ -1!
          -- GENIUS!! ZERO CALCULUS, 3 LINES!!
          have hlog_b : Real.log (ε * δ) ≤ -1 := by
            rw [← Real.log_exp (-1)]
            exact Real.log_le_log hεδ_pos hεδ_le
          have hlog_ba : Real.log ((ε * δ) / lmin) ≤ (ε * δ) / lmin - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hεδ_pos hl_pos)
          rw [Real.log_div hεδ_pos.ne' hl_pos.ne'] at hlog_ba
          have hmul := mul_le_mul_of_nonneg_left hlog_ba hl_pos.le
          have hcancel : lmin * ((ε * δ) / lmin - 1) = ε * δ - lmin := by field_simp [hl_pos.ne']
          have hident : Real.negMulLog (ε * δ) - Real.negMulLog lmin
              = (ε * δ - lmin) * (-1 - Real.log (ε * δ))
                + (ε * δ - lmin - lmin * (Real.log (ε * δ) - Real.log lmin)) := by
            simp only [Real.negMulLog]; ring
          have ht1 : 0 ≤ (ε * δ - lmin) * (-1 - Real.log (ε * δ)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
      have hsplit : Real.negMulLog (ε * δ) ≤ δ * ε * Real.log (1 / ε) + |Real.negMulLog δ| * ε := by
        by_cases hδ0 : δ = 0
        · rw [hδ0]; simp
        · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
          have heq : Real.negMulLog (ε * δ) = δ * ε * Real.log (1 / ε) + Real.negMulLog δ * ε := by
            simp only [Real.negMulLog, one_div, Real.log_inv, Real.log_mul hε0.ne' hδ_pos.ne']
            ring
          rw [heq]
          have hle := le_abs_self (Real.negMulLog δ)
          nlinarith
      exact hmono.trans hsplit
    -- Combine: -(M * matLog M).trace.re = negMulLog l0 + negMulLog l1 = negMulLog lmax + negMulLog lmin
    have htr : -(M * matLog M).trace.re = Real.negMulLog lmax + Real.negMulLog lmin := by
      rw [trace_mul_matLog_self hM_herm, ← Complex.ofReal_sum, Complex.ofReal_re, Fin.sum_univ_two]
      change -(l0 * Real.log l0 + l1 * Real.log l1) = Real.negMulLog lmax + Real.negMulLog lmin
      rcases le_total l0 l1 with h | h
      · simp only [lmax, lmin, max_eq_right h, min_eq_left h, Real.negMulLog]; ring
      · simp only [lmax, lmin, max_eq_left h, min_eq_right h, Real.negMulLog]; ring
    rw [htr]
    linarith

/-- The catalytic perturbation density `ρ_AB(ε) = V(ε) ρ V(ε)ᴴ` on `α × Fin 2`. -/
noncomputable def kdCatalystState (ρ : Density α) (G : Matrix α α ℂ)
    (hG : (Gᴴ * ρ.val * G).trace.re = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Density (α × Fin 2) :=
  let V : Matrix (α × Fin 2) α ℂ := Matrix.of fun p y =>
    if p.2 = 0 then ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) p.1 y
    else ((Real.sqrt ε : ℝ) : ℂ) * Gᴴ p.1 y
  { val := V * ρ.val * Vᴴ
    posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same V
    trace_eq_one := by
      have hG_tr : (Gᴴ * ρ.val * G).trace = 1 := by
        have hpsd : (Gᴴ * ρ.val * G).PosSemidef := by
          simpa [Matrix.conjTranspose_conjTranspose] using ρ.posSemidef.mul_mul_conjTranspose_same Gᴴ
        rw [← trace_re_of_posSemidef hpsd, hG, Complex.ofReal_one]
      have hVV : Vᴴ * V = (((1 - ε : ℝ) : ℂ) • (1 : Matrix α α ℂ))
          + (((ε : ℝ) : ℂ) • (G * Gᴴ)) := by
        ext x y
        have hLHS : (Vᴴ * V) x y
            = (∑ a : α, star (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a x)
                * (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a y))
              + (∑ a : α, star (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a x)
                * (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a y)) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, Matrix.conjTranspose_apply, V, Matrix.of_apply,
            ite_true, Fin.isValue, one_ne_zero, ite_false]
          exact Finset.sum_add_distrib
        have h0 : ∑ a : α,
            star (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a x)
              * (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a y)
            = ((1 - ε : ℝ) : ℂ) * (1 : Matrix α α ℂ) x y := by
          rw [Finset.sum_eq_single x]
          · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_ofReal]
            rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
          · intro a _ ha; simp [Matrix.one_apply_ne ha]
          · simp
        have h1 : ∑ a : α,
            star (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a x) * (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a y)
            = ((ε : ℝ) : ℂ) * (G * Gᴴ) x y := by
          simp only [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.conjTranspose_apply, star_mul', Complex.star_def,
            Complex.conj_ofReal, starRingEnd_self_apply]
          have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε0.le]
          calc (Real.sqrt ε : ℂ) * G x a * ((Real.sqrt ε : ℂ) * (starRingEnd ℂ) (G y a))
              = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) * (G x a * (starRingEnd ℂ) (G y a)) := by ring
            _ = (ε : ℂ) * (G x a * (starRingEnd ℂ) (G y a)) := by rw [hsq]
        rw [hLHS, h0, h1]
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.trace_mul_cycle, hVV, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one,
        show (G * Gᴴ * ρ.val).trace = (Gᴴ * ρ.val * G).trace by
          rw [Matrix.mul_assoc G, Matrix.trace_mul_comm G, Matrix.mul_assoc],
        hG_tr]
      simp }

/-- **Face observability of KD independence (`trivialRefAlg`):**
if two bipartite states are operationally indistinguishable on `refAccessSystem` under the
trivial reference algebra `trivialRefAlg β` (`ℂ · I_B`), then their `A`-marginals coincide
and therefore have identical Kirkwood–Dirac independence. -/
theorem refAccess_trivial_preserves_isKDIndependent
    {β : Type} [Fintype β] [DecidableEq β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ₁ ρ₂ : Density (α × β))
    (hEq : FaceEquiv (RefAlgebraProtocols (α := α) (trivialRefAlg β))
      (refAccessSystem ρ₁) (refAccessSystem ρ₂)) :
    IsKDIndependent U hU (traceRightDensity ρ₁)
      ↔ IsKDIndependent U hU (traceRightDensity ρ₂) := by
  rw [(refAccess_trivial_faceEquiv_iff ρ₁ ρ₂).mp hEq]

/-- **Local Qubit-Catalysis Criterion (Theorem 24, explicit family form):**
If a state `ρ : Density α` is not Kirkwood–Dirac independent for `(X, Y)`, then there exist
a centered unit-norm direction `G : Matrix α α ℂ` with negative local curvature
`kdCurvature U hU ρ G < 0`, a positive threshold `ε₀ > 0`, and a one-parameter family
`ρ_AB : ℝ → Density (α × Fin 2)` converging to `tensorDensity ρ (sectorDensity 0)` as
`ε → 0⁺` such that every `0 < ε < ε₀` achieves strict qubit-reference gain
`refBudget U hU (ρ_AB ε) < noRefBudget U hU ρ`. -/
theorem qubit_gain_family_of_not_isKDIndependent (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α)
    (hnot : ¬ IsKDIndependent U hU ρ) :
    ∃ (G : Matrix α α ℂ) (ρ_AB : ℝ → Density (α × Fin 2)) (ε₀ : ℝ),
      (Gᴴ * ρ.val * G).trace.re = 1 ∧
      (ρ.val * G).trace = 0 ∧
      kdCurvature U hU ρ G < 0 ∧
      0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → refBudget U hU (ρ_AB ε) < noRefBudget U hU ρ) ∧
      Filter.Tendsto (fun ε => (ρ_AB ε).val) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (tensorDensity ρ (sectorDensity 0)).val) := by
  obtain ⟨G, hG_norm, hG_mean, hQ_neg⟩ :=
    (exists_neg_kdCurvature_iff_not_isKDIndependent U hU ρ).mpr hnot
  set Q := kdCurvature U hU ρ G
  have hG_tr : (Gᴴ * ρ.val * G).trace = 1 := by
    have hpsd : (Gᴴ * ρ.val * G).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using ρ.posSemidef.mul_mul_conjTranspose_same Gᴴ
    rw [← trace_re_of_posSemidef hpsd, hG_norm, Complex.ofReal_one]
  -- Helper: upper bound on S(measXDensity (kdCatalystState σ H ...))
  have hX_bound : ∀ (σ : Density α) (H : Matrix α α ℂ) (hH : (Hᴴ * σ.val * H).trace.re = 1),
      ∃ C : ℝ, ∀ ε : ℝ, (hε0 : 0 < ε) → (hε1 : ε < 1 / 2) →
        ε * 2 ≤ Real.exp (-1) →
        vonNeumannEntropy (measXDensity (kdCatalystState σ H hH hε0 (by linarith)))
          ≤ vonNeumannEntropy (dephased σ)
            + (1 - ∑ x : α, if 0 < (σ.val x x).re then ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re else 0)
              * ε * Real.log (1 / ε)
            + C * ε := by
    intro σ H hH
    let R : Matrix α α ℂ := Hᴴ * σ.val * H
    have hR_psd : R.PosSemidef := by
      simpa [R, Matrix.conjTranspose_conjTranspose] using σ.posSemidef.mul_mul_conjTranspose_same Hᴴ
    have hR_diag_nn : ∀ x : α, 0 ≤ (R x x).re := fun x => by
      have h := hR_psd.diag_nonneg (i := x)
      have hre : (((R x x).re : ℝ) : ℂ) = R x x := hR_psd.1.coe_re_apply_self x
      exact Complex.zero_le_real.mp (hre.symm ▸ h)
    have hR_sum : ∑ x : α, (R x x).re = 1 := by
      have h := hH
      simpa [R, Matrix.trace, Complex.re_sum] using h
    have hR_le_one : ∀ x : α, (R x x).re ≤ 1 := fun x =>
      hR_sum ▸ Finset.single_le_sum (fun y _ => hR_diag_nn y) (Finset.mem_univ x)
    let C : ℝ := ∑ x : α,
      if 0 < (σ.val x x).re
      then |1 + Real.log (σ.val x x).re| * ((σ.val x x).re + (R x x).re)
            + |Real.negMulLog ((R x x).re - ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re)|
      else |Real.negMulLog (R x x).re|
    refine ⟨C, fun ε hε0 hε1 hsmall => ?_⟩
    set ρAB := kdCatalystState σ H hH hε0 (by linarith)
    let M : α → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
      kdBlock2 (σ.val x x).re (R x x).re ε ((σ.val * H) x x)
    have hρAB_block : (measXDensity ρAB).val = blockDiagLeft M := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagLeft, Matrix.of_apply,
          ite_true]
        have h00 : ρAB.val (x₁, 0) (x₁, 0) = M x₁ 0 0 := by
          simp only [ρAB, kdCatalystState, M, kdBlock2, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, ite_true, Fin.isValue, Matrix.cons_val_zero]
          rw [Finset.sum_eq_single x₁]
          · rw [Finset.sum_eq_single x₁]
            · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_ofReal]
              have hre : (((σ.val x₁ x₁).re : ℝ) : ℂ) = σ.val x₁ x₁ :=
                σ.isHermitian.coe_re_apply_self x₁
              have hsq : ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ((Real.sqrt (1 - ε) : ℝ) : ℂ)
                  = ((1 - ε : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
              calc (Real.sqrt (1 - ε) : ℂ) * σ.val x₁ x₁ * (Real.sqrt (1 - ε) : ℂ)
                  = ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt (1 - ε) : ℂ)) * (((σ.val x₁ x₁).re : ℝ) : ℂ) := by
                    rw [hre]; ring
                _ = ((1 - ε : ℝ) : ℂ) * ((σ.val x₁ x₁).re : ℂ) := by rw [hsq]
                _ = (((1 - ε) * (σ.val x₁ x₁).re : ℝ) : ℂ) := by push_cast; ring
            · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
            · simp
          · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
          · simp
        have h01 : ρAB.val (x₁, 0) (x₁, 1) = M x₁ 0 1 := by
          simp only [ρAB, kdCatalystState, M, kdBlock2, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, ite_true, Fin.isValue, one_ne_zero, ite_false,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hinner : ∀ j : α,
              (∑ k : α, ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) x₁ k * σ.val k j)
              = ((Real.sqrt (1 - ε) : ℝ) : ℂ) * σ.val x₁ j := fun j => by
            rw [Finset.sum_eq_single x₁]
            · simp
            · intro k _ hk; simp [Matrix.one_apply_ne (Ne.symm hk)]
            · simp
          simp_rw [hinner]
          have hsq : ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ)
              = ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith), mul_comm (1 - ε) ε]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
          calc (Real.sqrt (1 - ε) : ℂ) * σ.val x₁ j * ((Real.sqrt ε : ℂ) * H j x₁)
              = ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt ε : ℂ)) * (σ.val x₁ j * H j x₁) := by ring
            _ = (Real.sqrt (ε * (1 - ε)) : ℂ) * (σ.val x₁ j * H j x₁) := by rw [hsq]
        have h10 : ρAB.val (x₁, 1) (x₁, 0) = M x₁ 1 0 := by
          simp only [ρAB, kdCatalystState, M, kdBlock2, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, ite_true, Fin.isValue, one_ne_zero, ite_false,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Finset.sum_eq_single x₁]
          · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, map_sum, map_mul]
            have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt (1 - ε) : ℝ) : ℂ)
                = ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← Real.sqrt_mul hε0.le]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsym := congrFun (congrFun σ.isHermitian.eq j) x₁
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at hsym
            rw [← hsym, Complex.conj_ofReal]
            calc (Real.sqrt ε : ℂ) * (starRingEnd ℂ) (H j x₁) * (starRingEnd ℂ) (σ.val x₁ j)
                  * (Real.sqrt (1 - ε) : ℂ)
                = ((Real.sqrt ε : ℂ) * (Real.sqrt (1 - ε) : ℂ))
                    * ((starRingEnd ℂ) (σ.val x₁ j) * (starRingEnd ℂ) (H j x₁)) := by ring
              _ = _ := by rw [hsq]
          · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
          · simp
        have h11 : ρAB.val (x₁, 1) (x₁, 1) = M x₁ 1 1 := by
          simp only [ρAB, kdCatalystState, M, kdBlock2, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, Fin.isValue, one_ne_zero, ite_false, Matrix.cons_val_one]
          have hreR : (((R x₁ x₁).re : ℝ) : ℂ) = R x₁ x₁ := hR_psd.1.coe_re_apply_self x₁
          rw [Complex.ofReal_mul, hreR]
          simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
          have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε0.le]
          calc (Real.sqrt ε : ℂ) * (starRingEnd ℂ) (H k x₁) * σ.val k j
                * ((Real.sqrt ε : ℂ) * H j x₁)
              = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ))
                  * ((starRingEnd ℂ) (H k x₁) * σ.val k j * H j x₁) := by ring
            _ = (ε : ℂ) * ((starRingEnd ℂ) (H k x₁) * σ.val k j * H j x₁) := by rw [hsq]
        fin_cases b₁ <;> fin_cases b₂
        · exact h00
        · exact h01
        · exact h10
        · exact h11
      · simp [measXDensity, dephaseLeftDensity, dephaseLeft, blockDiagLeft, hx]
    have hM_herm : ∀ x : α, (M x).IsHermitian := fun x => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, kdBlock2, Matrix.conjTranspose_apply, mul_comm]
    -- Each M x is PSD (since it is a principal block of measXDensity ρAB), hence ‖(σH)_{xx}‖² ≤ p_x r_x
    have hcs_x : ∀ x : α, ‖(σ.val * H) x x‖ ^ 2 ≤ (σ.val x x).re * (R x x).re := fun x => by
      have hMpsd : (M x).PosSemidef := by
        let E : Matrix (Fin 2) (α × Fin 2) ℂ := Matrix.of fun b q => if q = (x, b) then 1 else 0
        have hEq : M x = E * (measXDensity ρAB).val * Eᴴ := by
          rw [hρAB_block]
          ext b₁ b₂
          simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
            blockDiagLeft]
          rw [Finset.sum_eq_single (x, b₂)]
          · rw [Finset.sum_eq_single (x, b₁)]
            · simp
            · intro q _ hq; simp [hq]
            · simp
          · intro q _ hq; simp [hq]
          · simp
        rw [hEq]
        exact (measXDensity ρAB).posSemidef.mul_mul_conjTranspose_same E
      have hdet_nn : 0 ≤ (M x).det.re := by
        have hspec : M x = (hMpsd.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
            * Matrix.diagonal (fun i => ((hMpsd.1.eigenvalues i : ℝ) : ℂ))
            * star (hMpsd.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) :=
          (cfc_id' ℝ (M x) hMpsd.1).symm.trans (cfc_eq_conj_diagonal hMpsd.1 id)
        have hUdet : ((hMpsd.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
            * star (hMpsd.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) = 1 :=
          Unitary.coe_mul_star_self hMpsd.1.eigenvectorUnitary
        have hdet : (M x).det = ((hMpsd.1.eigenvalues 0 * hMpsd.1.eigenvalues 1 : ℝ) : ℂ) := by
          conv_lhs => rw [hspec]
          rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det _), mul_assoc,
            ← Matrix.det_mul, hUdet, Matrix.det_one, mul_one,
            Matrix.det_diagonal, Fin.prod_univ_two, Complex.ofReal_mul]
        rw [hdet, Complex.ofReal_re]
        exact mul_nonneg (hMpsd.eigenvalues_nonneg 0) (hMpsd.eigenvalues_nonneg 1)
      have hdet_val : (M x).det.re = ε * (1 - ε) * ((σ.val x x).re * (R x x).re - ‖(σ.val * H) x x‖ ^ 2) := by
        have hkk : (σ.val * H) x x * star ((σ.val * H) x x) = ((‖(σ.val * H) x x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
        have hsq : ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ)
            = ((ε * (1 - ε) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
        have hv : (M x).det = ((ε * (1 - ε) * ((σ.val x x).re * (R x x).re - ‖(σ.val * H) x x‖ ^ 2) : ℝ) : ℂ) := by
          simp only [M, kdBlock2, Matrix.det_fin_two_of]
          calc (((1 - ε) * (σ.val x x).re : ℝ) : ℂ) * ((ε * (R x x).re : ℝ) : ℂ)
                - (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * (σ.val * H) x x)
                  * (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * star ((σ.val * H) x x))
              = (((1 - ε) * (σ.val x x).re : ℝ) : ℂ) * ((ε * (R x x).re : ℝ) : ℂ)
                - (((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ))
                  * ((σ.val * H) x x * star ((σ.val * H) x x)) := by ring
            _ = (((1 - ε) * (σ.val x x).re : ℝ) : ℂ) * ((ε * (R x x).re : ℝ) : ℂ)
                - ((ε * (1 - ε) : ℝ) : ℂ) * ((‖(σ.val * H) x x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hkk]
            _ = _ := by push_cast; ring
        rw [hv, Complex.ofReal_re]
      rw [hdet_val] at hdet_nn
      have hε1m : 0 < ε * (1 - ε) := by nlinarith
      nlinarith
    -- Sum -(M x * matLog (M x)).trace.re over x
    have hS_block : vonNeumannEntropy (measXDensity ρAB)
        = ∑ x : α, -((M x * matLog (M x)).trace.re) := by
      rw [vonNeumannEntropy_eq_neg_trace, hρAB_block, matLog_blockDiagLeft hM_herm]
      have hmul : blockDiagLeft M * blockDiagLeft (fun x => matLog (M x))
          = blockDiagLeft (fun x => M x * matLog (M x)) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagLeft, Matrix.of_apply]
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
      rw [hmul]
      have htr : (blockDiagLeft (fun x => M x * matLog (M x))).trace
          = ∑ x : α, (M x * matLog (M x)).trace := by
        simp [Matrix.trace, Fintype.sum_prod_type, blockDiagLeft]
      rw [htr, Complex.re_sum, ← Finset.sum_neg_distrib]
    have hdeph : vonNeumannEntropy (dephased σ) = ∑ x : α, Real.negMulLog (σ.val x x).re := by
      have hdiag : (dephased σ).val = Matrix.diagonal (fun x : α => (((σ.val x x).re : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [dephased, dephase_apply, Matrix.diagonal_apply_eq]
          exact (σ.isHermitian.coe_re_apply_self i).symm
        · simp [dephased, dephase_apply, hij]
      rw [vonNeumannEntropy_eq_neg_trace, hdiag, matLog_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog]; ring
    rw [hS_block, hdeph]
    have hsum_le : ∑ x : α, -((M x * matLog (M x)).trace.re)
        ≤ ∑ x : α, (Real.negMulLog (σ.val x x).re
            + (if 0 < (σ.val x x).re then (R x x).re - ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re
               else (R x x).re) * ε * Real.log (1 / ε)
            + (if 0 < (σ.val x x).re
               then |1 + Real.log (σ.val x x).re| * ((σ.val x x).re + (R x x).re)
                     + |Real.negMulLog ((R x x).re - ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re)|
               else |Real.negMulLog (R x x).re|) * ε) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact neg_trace_matLog_fin2_le (diag_re_nonneg σ x) (hR_diag_nn x) hε0 hε1 (hcs_x x)
        (by nlinarith [hR_le_one x])
    have hsum_coeff : (∑ x : α, if 0 < (σ.val x x).re
          then (R x x).re - ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re else (R x x).re)
        = 1 - ∑ x : α, if 0 < (σ.val x x).re
            then ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re else 0 := by
      have hterm : ∀ x : α,
          (if 0 < (σ.val x x).re then (R x x).re - ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re
           else (R x x).re)
          = (R x x).re - (if 0 < (σ.val x x).re
              then ‖(σ.val * H) x x‖ ^ 2 / (σ.val x x).re else 0) := fun x => by
        by_cases hx : 0 < (σ.val x x).re <;> simp [hx]
      simp_rw [hterm, Finset.sum_sub_distrib, hR_sum]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_coeff] at hsum_le
    exact hsum_le
  -- Obtain C_X for (ρ, G) and C_Y for (conjDensity U hU ρ, U G Uᴴ)
  obtain ⟨CX, hCX⟩ := hX_bound ρ G hG_norm
  have hUG_norm : ((U * G * Uᴴ)ᴴ * (conjDensity U hU ρ).val * (U * G * Uᴴ)).trace.re = 1 := by
    have hEq : ((U * G * Uᴴ)ᴴ * (conjDensity U hU ρ).val * (U * G * Uᴴ)).trace
        = (Gᴴ * ρ.val * G).trace := by
      simp only [conjDensity, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (U * (Gᴴ * Uᴴ) * (U * ρ.val * Uᴴ) * (U * G * Uᴴ)).trace
          = (U * (Gᴴ * ρ.val * G) * Uᴴ).trace := by
            congr 1
            calc U * (Gᴴ * Uᴴ) * (U * ρ.val * Uᴴ) * (U * G * Uᴴ)
                = U * Gᴴ * (Uᴴ * U) * ρ.val * (Uᴴ * U) * G * Uᴴ := by simp only [Matrix.mul_assoc]
              _ = U * (Gᴴ * ρ.val * G) * Uᴴ := by
                  rw [hU.2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Gᴴ * ρ.val * G).trace := trace_conj_unitary hU _
    rw [hEq, hG_norm]
  obtain ⟨CY, hCY⟩ := hX_bound (conjDensity U hU ρ) (U * G * Uᴴ) hUG_norm
  -- Choose ε small enough so Q * log(1/ε) + (CX + CY + S(ρ)) < 0
  set Ctot : ℝ := |CX| + |CY| + vonNeumannEntropy ρ + 1
  have hCtot_pos : 0 < Ctot := by
    have := vonNeumannEntropy_nonneg ρ
    have := abs_nonneg CX
    have := abs_nonneg CY
    linarith
  have hQ_pos : 0 < -Q := by linarith
  set ε₀ : ℝ := min (Real.exp (-1) / 3) (Real.exp (-(Ctot / (-Q))))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (Real.exp_pos _)
  let ρ_AB : ℝ → Density (α × Fin 2) := fun ε =>
    if h : 0 < ε ∧ ε < 1 then kdCatalystState ρ G hG_norm h.1 h.2
    else tensorDensity ρ (sectorDensity 0)
  have htend : Filter.Tendsto (fun ε => (ρ_AB ε).val) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tensorDensity ρ (sectorDensity 0)).val) := by
    let f : (α × Fin 2) → (α × Fin 2) → ℝ → ℂ := fun p q ε =>
      if p.2 = 0 ∧ q.2 = 0 then ((1 - ε : ℝ) : ℂ) * ρ.val p.1 q.1
      else if p.2 = 0 ∧ q.2 = 1 then ((Real.sqrt (1 - ε) * Real.sqrt ε : ℝ) : ℂ) * (ρ.val * G) p.1 q.1
      else if p.2 = 1 ∧ q.2 = 0 then ((Real.sqrt ε * Real.sqrt (1 - ε) : ℝ) : ℂ) * (Gᴴ * ρ.val) p.1 q.1
      else ((ε : ℝ) : ℂ) * (Gᴴ * ρ.val * G) p.1 q.1
    have hf_eq : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p q : α × Fin 2, (ρ_AB ε).val p q = f p q ε := by
      intro ε hε0 hε1 p q
      rcases p with ⟨x₁, b₁⟩
      rcases q with ⟨x₂, b₂⟩
      have hρ_eq : ρ_AB ε = kdCatalystState ρ G hG_norm hε0 hε1 := by simp [ρ_AB, hε0, hε1]
      rw [hρ_eq]
      match b₁, b₂ with
      | 0, 0 =>
        simp only [kdCatalystState, f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          ↓reduceIte, and_self]
        rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single x₁]
          · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_ofReal]
            have hsq : ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ((Real.sqrt (1 - ε) : ℝ) : ℂ) = ((1 - ε : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
            calc (Real.sqrt (1 - ε) : ℂ) * ρ.val x₁ x₂ * (Real.sqrt (1 - ε) : ℂ)
                = ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt (1 - ε) : ℂ)) * ρ.val x₁ x₂ := by ring
              _ = ((1 - ε : ℝ) : ℂ) * ρ.val x₁ x₂ := by rw [hsq]
          · intro k _ hk; simp [Matrix.one_apply_ne (Ne.symm hk)]
          · simp
        · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
        · simp
      | 0, 1 =>
        simp only [kdCatalystState, f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, one_ne_zero, and_false, and_self, ↓reduceIte, Complex.ofReal_mul]
        have hinner : ∀ j : α,
            (∑ k : α, ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) x₁ k * ρ.val k j)
              = ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ρ.val x₁ j := fun j => by
          rw [Finset.sum_eq_single x₁]
          · simp
          · intro k _ hk; simp [Matrix.one_apply_ne (Ne.symm hk)]
          · simp
        simp_rw [hinner]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        ring
      | 1, 0 =>
        simp only [kdCatalystState, f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, one_ne_zero, false_and, and_self, ↓reduceIte, Complex.ofReal_mul]
        rw [Finset.sum_eq_single x₂]
        · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_ofReal]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
        · simp
      | 1, 1 =>
        simp only [kdCatalystState, f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, one_ne_zero, false_and, and_false, ↓reduceIte]
        have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε0.le]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        calc (Real.sqrt ε : ℂ) * (starRingEnd ℂ) (G k x₁) * ρ.val k j * ((Real.sqrt ε : ℂ) * G j x₂)
            = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) * ((starRingEnd ℂ) (G k x₁) * ρ.val k j * G j x₂) := by ring
          _ = (ε : ℂ) * ((starRingEnd ℂ) (G k x₁) * ρ.val k j * G j x₂) := by rw [hsq]
    have hf_0 : ∀ p q : α × Fin 2, f p q 0 = (tensorDensity ρ (sectorDensity 0)).val p q := by
      rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      match b₁, b₂ with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        simp [f, tensorDensity, sectorDensity, pureDensity]
    have hf_cont : ∀ p q : α × Fin 2, Continuous (f p q) := fun p q => by
      dsimp only [f]
      split_ifs <;> fun_prop
    change Filter.Tendsto (fun ε p q => (ρ_AB ε).val p q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun p q => (tensorDensity ρ (sectorDensity 0)).val p q))
    rw [tendsto_pi_nhds]
    intro p
    rw [tendsto_pi_nhds]
    intro q
    rw [← hf_0 p q]
    refine ((hf_cont p q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact (hf_eq ε hε.1 hε.2 p q).symm
  refine ⟨G, ρ_AB, ε₀, hG_norm, hG_mean, hQ_neg, hε₀_pos, ?_, htend⟩
  intro ε hε0 hε_lt
  have hε_le_e : ε ≤ Real.exp (-1) / 3 := le_trans hε_lt.le (min_le_left _ _)
  have hε1 : ε < 1 / 2 := by
    have he1 : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hε_lt1 : ε < 1 := by linarith
  have hε_small : ε * 2 ≤ Real.exp (-1) := by linarith
  have hlog_ge : Ctot / (-Q) ≤ Real.log (1 / ε) := by
    have hle : ε ≤ Real.exp (-(Ctot / (-Q))) := le_trans hε_lt.le (min_le_right _ _)
    have hlog : Real.log ε ≤ -(Ctot / (-Q)) := by
      calc Real.log ε ≤ Real.log (Real.exp (-(Ctot / (-Q)))) := Real.log_le_log hε0 hle
        _ = -(Ctot / (-Q)) := Real.log_exp _
    rw [one_div, Real.log_inv]
    linarith
  have hρAB_def : ρ_AB ε = kdCatalystState ρ G hG_norm hε0 hε_lt1 := by
    simp [ρ_AB, hε0, hε_lt1]
  rw [hρAB_def]
  set ρAB := kdCatalystState ρ G hG_norm hε0 hε_lt1
  -- 1. X-measurement bound
  have hX := hCX ε hε0 hε1 hε_small
  -- 2. Y-measurement bound: conjLeftDensity U hU ρAB = kdCatalystState (conjDensity U hU ρ) (U G Uᴴ) ...
  have hconj_eq : conjLeftDensity U hU ρAB
      = kdCatalystState (conjDensity U hU ρ) (U * G * Uᴴ) hUG_norm hε0 (by linarith) := by
    apply Density.ext
    let V1 : Matrix (α × Fin 2) α ℂ := Matrix.of fun p y =>
      if p.2 = 0 then ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) p.1 y
      else ((Real.sqrt ε : ℝ) : ℂ) * Gᴴ p.1 y
    let V2 : Matrix (α × Fin 2) α ℂ := Matrix.of fun p y =>
      if p.2 = 0 then ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) p.1 y
      else ((Real.sqrt ε : ℝ) : ℂ) * (U * G * Uᴴ)ᴴ p.1 y
    have hVU : (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V1 = V2 * U := by
      ext ⟨y, b⟩ x
      simp only [V1, V2, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.of_apply]
      rw [Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Matrix.one_apply_eq, mul_one]
        by_cases hb : b = 0
        · subst hb
          simp only [ite_true]
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · simp; ring
            · intro z _ hz; simp [Matrix.one_apply_ne (Ne.symm hz)]
            · simp
          · intro z _ hz; simp [Matrix.one_apply_ne hz]
          · simp
        · simp only [ite_false, hb, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc ∑ z : α, U y z * (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ z x)
              = ((Real.sqrt ε : ℝ) : ℂ) * (U * Gᴴ) y x := by
                rw [Matrix.mul_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => by ring
            _ = ((Real.sqrt ε : ℝ) : ℂ) * ((U * (Gᴴ * Uᴴ)) * U) y x := by
                rw [show (U * (Gᴴ * Uᴴ)) * U = U * Gᴴ * (Uᴴ * U) by simp only [Matrix.mul_assoc],
                  hU.2, Matrix.mul_one]
            _ = ∑ z : α, ((Real.sqrt ε : ℝ) : ℂ) * (U * (Gᴴ * Uᴴ)) y z * U z x := by
                rw [Matrix.mul_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => by ring
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun z _ => by simp [Matrix.one_apply_ne (Ne.symm hb')]
      · simp
    change (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (V1 * ρ.val * V1ᴴ)
        * (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ
      = V2 * (U * ρ.val * Uᴴ) * V2ᴴ
    calc (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (V1 * ρ.val * V1ᴴ)
            * (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ
        = ((U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V1) * ρ.val
            * ((U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V1)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (V2 * U) * ρ.val * (V2 * U)ᴴ := by rw [hVU]
      _ = V2 * (U * ρ.val * Uᴴ) * V2ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hY : vonNeumannEntropy (measYDensity U hU ρAB)
      ≤ vonNeumannEntropy (dephased (conjDensity U hU ρ))
        + (1 - ∑ y : α, if 0 < ((conjDensity U hU ρ).val y y).re
            then ‖(U * (ρ.val * G) * Uᴴ) y y‖ ^ 2 / ((conjDensity U hU ρ).val y y).re else 0)
          * ε * Real.log (1 / ε)
        + CY * ε := by
    have hY' := hCY ε hε0 hε1 hε_small
    have hKY_eq : (conjDensity U hU ρ).val * (U * G * Uᴴ) = U * (ρ.val * G) * Uᴴ := by
      simp only [conjDensity, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU.2, Matrix.one_mul]
    rw [hKY_eq] at hY'
    rw [measYDensity, hconj_eq]
    exact hY'
  -- 3. B-marginal entropy: S(ρ_B(ε)) ≥ ε * log(1 / ε)
  have hB : ε * Real.log (1 / ε) ≤ vonNeumannEntropy (traceLeftDensity ρAB) := by
    have hB_diag : (traceLeftDensity ρAB).val
        = Matrix.diagonal (fun b : Fin 2 => if b = 0 then ((1 - ε : ℝ) : ℂ) else ((ε : ℝ) : ℂ)) := by
      have h00 : (traceLeftDensity ρAB).val 0 0 = ((1 - ε : ℝ) : ℂ) := by
        simp only [traceLeftDensity, traceLeft_apply, ρAB, kdCatalystState, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, Fin.isValue]
        have hterm : ∀ x : α,
            (∑ j : α, (∑ k : α, ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) x k * ρ.val k j)
              * star (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) x j))
            = ((1 - ε : ℝ) : ℂ) * ρ.val x x := fun x => by
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single x]
            · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_ofReal]
              have hsq : ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ((Real.sqrt (1 - ε) : ℝ) : ℂ)
                  = ((1 - ε : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
              calc (Real.sqrt (1 - ε) : ℂ) * ρ.val x x * (Real.sqrt (1 - ε) : ℂ)
                  = ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt (1 - ε) : ℂ)) * ρ.val x x := by ring
                _ = ((1 - ε : ℝ) : ℂ) * ρ.val x x := by rw [hsq]
            · intro k _ hk; simp [Matrix.one_apply_ne (Ne.symm hk)]
            · simp
          · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
          · simp
        simp_rw [hterm, ← Finset.mul_sum]
        have htr : ∑ x : α, ρ.val x x = 1 := ρ.trace_eq_one
        rw [htr, mul_one]
      have h01 : (traceLeftDensity ρAB).val 0 1 = 0 := by
        simp only [traceLeftDensity, traceLeft_apply, ρAB, kdCatalystState, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, Fin.isValue, one_ne_zero,
          ite_false]
        have hterm : ∀ x : α,
            (∑ j : α, (∑ k : α, ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) x k * ρ.val k j)
              * star (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ x j))
            = ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * (ρ.val * G) x x := fun x => by
          have hinner : ∀ j : α,
              (∑ k : α, ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) x k * ρ.val k j)
              = ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ρ.val x j := fun j => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro k _ hk; simp [Matrix.one_apply_ne (Ne.symm hk)]
            · simp
          simp_rw [hinner, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
            starRingEnd_self_apply]
          have hsq : ((Real.sqrt (1 - ε) : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ)
              = ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith), mul_comm (1 - ε) ε]
          calc (Real.sqrt (1 - ε) : ℂ) * ρ.val x j * ((Real.sqrt ε : ℂ) * G j x)
              = ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt ε : ℂ)) * (ρ.val x j * G j x) := by ring
            _ = (Real.sqrt (ε * (1 - ε)) : ℂ) * (ρ.val x j * G j x) := by rw [hsq]
        refine (Finset.sum_congr rfl fun x _ => hterm x).trans ?_
        rw [← Finset.mul_sum]
        change ((Real.sqrt (ε * (1 - ε)) : ℝ) : ℂ) * (ρ.val * G).trace = 0
        rw [hG_mean, mul_zero]
      have h10 : (traceLeftDensity ρAB).val 1 0 = 0 := by
        have hsym := congrFun (congrFun (traceLeftDensity ρAB).isHermitian.eq 1) 0
        simp only [Matrix.conjTranspose_apply] at hsym
        rw [← hsym, h01, star_zero]
      have h11 : (traceLeftDensity ρAB).val 1 1 = ((ε : ℝ) : ℂ) := by
        simp only [traceLeftDensity, traceLeft_apply, ρAB, kdCatalystState, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue, one_ne_zero, ite_false]
        have hterm : ∀ x : α,
            (∑ j : α, (∑ k : α, ((Real.sqrt ε : ℝ) : ℂ) * Gᴴ x k * ρ.val k j)
              * star (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ x j))
            = ((ε : ℝ) : ℂ) * (Gᴴ * ρ.val * G) x x := fun x => by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
          have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε0.le]
          calc (Real.sqrt ε : ℂ) * (starRingEnd ℂ) (G k x) * ρ.val k j
                * ((Real.sqrt ε : ℂ) * G j x)
              = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ))
                  * ((starRingEnd ℂ) (G k x) * ρ.val k j * G j x) := by ring
            _ = (ε : ℂ) * ((starRingEnd ℂ) (G k x) * ρ.val k j * G j x) := by rw [hsq]
        refine (Finset.sum_congr rfl fun x _ => hterm x).trans ?_
        rw [← Finset.mul_sum]
        change ((ε : ℝ) : ℂ) * (Gᴴ * ρ.val * G).trace = ((ε : ℝ) : ℂ)
        rw [hG_tr, mul_one]
      ext b₁ b₂
      fin_cases b₁ <;> fin_cases b₂
      · simpa using h00
      · simpa using h01
      · simpa using h10
      · simpa using h11
    have hSB : vonNeumannEntropy (traceLeftDensity ρAB)
        = Real.negMulLog (1 - ε) + Real.negMulLog ε := by
      have hB' : (traceLeftDensity ρAB).val
          = Matrix.diagonal (fun b : Fin 2 => (((if b = 0 then 1 - ε else ε) : ℝ) : ℂ)) := by
        rw [hB_diag]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [vonNeumannEntropy_eq_neg_trace, hB', matLog_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Fin.sum_univ_two]
      simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, Complex.add_re,
        ← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog]
      ring
    rw [hSB]
    have hnn : 0 ≤ Real.negMulLog (1 - ε) := Real.negMulLog_nonneg (by linarith) (by linarith)
    have hεlog : Real.negMulLog ε = ε * Real.log (1 / ε) := by
      simp only [Real.negMulLog, one_div, Real.log_inv]; ring
    linarith
  -- 4. Joint entropy lower bound: S(ρ_AB(ε)) ≥ (1 - ε) S(ρ)
  have hAB : (1 - ε) * vonNeumannEntropy ρ ≤ vonNeumannEntropy ρAB := by
    let V : Matrix (α × Fin 2) α ℂ := Matrix.of fun p y =>
      if p.2 = 0 then ((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) p.1 y
      else ((Real.sqrt ε : ℝ) : ℂ) * Gᴴ p.1 y
    let A : Matrix (α × Fin 2) α ℂ := V * psdSqrt ρ.val
    let σG : Density α :=
      { val := psdSqrt ρ.val * G * Gᴴ * psdSqrt ρ.val
        posSemidef := by
          have hEq : psdSqrt ρ.val * G * Gᴴ * psdSqrt ρ.val
              = (psdSqrt ρ.val * G) * (1 : Matrix α α ℂ) * (psdSqrt ρ.val * G)ᴴ := by
            rw [Matrix.mul_one, Matrix.conjTranspose_mul, (psdSqrt_isHermitian ρ.val).eq]
            simp only [Matrix.mul_assoc]
          rw [hEq]
          exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
        trace_eq_one := by
          calc (psdSqrt ρ.val * G * Gᴴ * psdSqrt ρ.val).trace
              = (psdSqrt ρ.val * (psdSqrt ρ.val * G * Gᴴ)).trace :=
                Matrix.trace_mul_comm _ (psdSqrt ρ.val)
            _ = ((psdSqrt ρ.val * psdSqrt ρ.val) * G * Gᴴ).trace := by
                congr 1; simp only [Matrix.mul_assoc]
            _ = (Gᴴ * (psdSqrt ρ.val * psdSqrt ρ.val) * G).trace := by
                rw [Matrix.trace_mul_comm _ Gᴴ, ← Matrix.mul_assoc]
            _ = (Gᴴ * ρ.val * G).trace := by rw [psdSqrt_mul_self ρ.posSemidef]
            _ = 1 := hG_tr }
    let τ : Density α :=
      { val := ((1 - ε : ℝ) : ℂ) • ρ.val + ((ε : ℝ) : ℂ) • σG.val
        posSemidef := by
          have h1 : (((1 - ε : ℝ) : ℂ) • ρ.val) = (1 - ε) • ρ.val := by
            ext i j; simp [Complex.real_smul]
          have h2 : (((ε : ℝ) : ℂ) • σG.val) = ε • σG.val := by
            ext i j; simp [Complex.real_smul]
          rw [h1, h2]
          exact (ρ.posSemidef.smul (by linarith)).add (σG.posSemidef.smul hε0.le)
        trace_eq_one := by
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one,
            σG.trace_eq_one]
          simp }
    have hL : ρAB.val = A * Aᴴ := by
      simp only [A, Matrix.conjTranspose_mul, (psdSqrt_isHermitian ρ.val).eq]
      calc ρAB.val = V * ρ.val * Vᴴ := rfl
        _ = V * (psdSqrt ρ.val * psdSqrt ρ.val) * Vᴴ := by rw [psdSqrt_mul_self ρ.posSemidef]
        _ = V * psdSqrt ρ.val * (psdSqrt ρ.val * Vᴴ) := by simp only [Matrix.mul_assoc]
    have hVV : Vᴴ * V = (((1 - ε : ℝ) : ℂ) • (1 : Matrix α α ℂ))
        + (((ε : ℝ) : ℂ) • (G * Gᴴ)) := by
      ext x y
      have hLHS : (Vᴴ * V) x y
          = (∑ a : α, star (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a x)
              * (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a y))
            + (∑ a : α, star (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a x)
              * (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a y)) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Matrix.conjTranspose_apply, V, Matrix.of_apply,
          ite_true, Fin.isValue, one_ne_zero, ite_false]
        exact Finset.sum_add_distrib
      have h0 : ∑ a : α,
          star (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a x)
            * (((Real.sqrt (1 - ε) : ℝ) : ℂ) * (1 : Matrix α α ℂ) a y)
          = ((1 - ε : ℝ) : ℂ) * (1 : Matrix α α ℂ) x y := by
        rw [Finset.sum_eq_single x]
        · simp only [Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_ofReal]
          rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
        · intro a _ ha; simp [Matrix.one_apply_ne ha]
        · simp
      have h1 : ∑ a : α,
          star (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a x) * (((Real.sqrt ε : ℝ) : ℂ) * Gᴴ a y)
          = ((ε : ℝ) : ℂ) * (G * Gᴴ) x y := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.conjTranspose_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal, starRingEnd_self_apply]
        have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε0.le]
        calc (Real.sqrt ε : ℂ) * G x a * ((Real.sqrt ε : ℂ) * (starRingEnd ℂ) (G y a))
            = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) * (G x a * (starRingEnd ℂ) (G y a)) := by ring
          _ = (ε : ℂ) * (G x a * (starRingEnd ℂ) (G y a)) := by rw [hsq]
      rw [hLHS, h0, h1]
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hR : τ.val = Aᴴ * A := by
      simp only [A, Matrix.conjTranspose_mul, (psdSqrt_isHermitian ρ.val).eq]
      calc τ.val
          = ((1 - ε : ℝ) : ℂ) • (psdSqrt ρ.val * (1 : Matrix α α ℂ) * psdSqrt ρ.val)
            + ((ε : ℝ) : ℂ) • (psdSqrt ρ.val * (G * Gᴴ) * psdSqrt ρ.val) := by
            simp only [τ, σG, Matrix.mul_one, psdSqrt_mul_self ρ.posSemidef, Matrix.mul_assoc]
        _ = psdSqrt ρ.val * ((((1 - ε : ℝ) : ℂ) • (1 : Matrix α α ℂ))
              + (((ε : ℝ) : ℂ) • (G * Gᴴ))) * psdSqrt ρ.val := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul]
        _ = psdSqrt ρ.val * (Vᴴ * V) * psdSqrt ρ.val := by rw [hVV]
        _ = (psdSqrt ρ.val * Vᴴ) * (V * psdSqrt ρ.val) := by simp only [Matrix.mul_assoc]
    rw [vonNeumannEntropy_mul_conjTranspose_eq A ρAB τ hL hR]
    have hconc := vonNeumannEntropy_convex_comb_ge ρ σG τ hε0 (by linarith) rfl
    have hσG_nn := vonNeumannEntropy_nonneg σG
    nlinarith
  -- 5. Combine all four bounds
  have hQ_eq : Q
      = (1 - ∑ x : α, if 0 < (ρ.val x x).re then ‖(ρ.val * G) x x‖ ^ 2 / (ρ.val x x).re else 0)
        + (1 - ∑ y : α, if 0 < ((conjDensity U hU ρ).val y y).re
            then ‖(U * (ρ.val * G) * Uᴴ) y y‖ ^ 2 / ((conjDensity U hU ρ).val y y).re else 0)
        - 1 := by
    simp only [Q, kdCurvature, hG_norm, hG_mean, norm_zero, zero_pow two_ne_zero]
    ring
  have hcomb : refBudget U hU ρAB
      ≤ noRefBudget U hU ρ + ε * (Q * Real.log (1 / ε) + (CX + CY + vonNeumannEntropy ρ)) := by
    simp only [refBudget, noRefBudget]
    have hcoeff :
        (1 - ∑ x : α, if 0 < (ρ.val x x).re then ‖(ρ.val * G) x x‖ ^ 2 / (ρ.val x x).re else 0)
          * ε * Real.log (1 / ε)
        + (1 - ∑ y : α, if 0 < ((conjDensity U hU ρ).val y y).re
            then ‖(U * (ρ.val * G) * Uᴴ) y y‖ ^ 2 / ((conjDensity U hU ρ).val y y).re else 0)
          * ε * Real.log (1 / ε)
        - ε * Real.log (1 / ε)
        = ε * (Q * Real.log (1 / ε)) := by
      rw [hQ_eq]; ring
    linarith
  have hstrict : Q * Real.log (1 / ε) + (CX + CY + vonNeumannEntropy ρ) < 0 := by
    have h1 : Q * Real.log (1 / ε) ≤ -Ctot := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hQ_pos.le
      have hcancel : (-Q) * (Ctot / (-Q)) = Ctot := mul_div_cancel₀ Ctot hQ_pos.ne'
      linarith
    have hCX_le : CX ≤ |CX| := le_abs_self CX
    have hCY_le : CY ≤ |CY| := le_abs_self CY
    linarith
  nlinarith

/-- **Local Qubit-Catalysis Criterion (Theorem 24):**
If a state `ρ : Density α` is not Kirkwood–Dirac independent for `(X, Y)`, then there exists
a bipartite qubit-assisted state `ρ_AB : Density (α × Fin 2)` achieving strictly lower budget
than `noRefBudget U hU ρ`. -/
theorem qubit_gain_of_not_isKDIndependent (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α)
    (hnot : ¬ IsKDIndependent U hU ρ) :
    ∃ ρ_AB : Density (α × Fin 2), refBudget U hU ρ_AB < noRefBudget U hU ρ := by
  obtain ⟨_, ρ_AB, ε₀, _, _, _, hε₀, hgain, _⟩ :=
    qubit_gain_family_of_not_isKDIndependent U hU ρ hnot
  exact ⟨ρ_AB (ε₀ / 2), hgain (ε₀ / 2) (by linarith) (by linarith)⟩

/-- Corollary of Theorem 24: if an unassisted minimizer `ρ` is not Kirkwood–Dirac independent,
then a single qubit reference strictly beats `unassistedPrice U hU`. -/
theorem assistedPrice_lt_unassistedPrice_of_minimizer_not_isKDIndependent
    [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α)
    (hmin : noRefBudget U hU ρ = unassistedPrice U hU)
    (hnot : ¬ IsKDIndependent U hU ρ) :
    assistedPrice U hU (Fin 2) < unassistedPrice U hU := by
  obtain ⟨ρ_AB, hlt⟩ := qubit_gain_of_not_isKDIndependent U hU ρ hnot
  calc assistedPrice U hU (Fin 2)
      ≤ refBudget U hU ρ_AB := assistedPrice_le_refBudget U hU ρ_AB
    _ < noRefBudget U hU ρ := hlt
    _ = unassistedPrice U hU := hmin

end Theorem24

end Synora
