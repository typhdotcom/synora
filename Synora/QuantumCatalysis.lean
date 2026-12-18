module

public import Anamnesis.Petz.Monotone
public import Synora.Face
public import Synora.QuantumCatalysisDefs

/-!
# Quantum Reference Catalysis: General Bounds, Classical Equality, and Reference-Algebra Face

This module establishes the general bounds and characterizes the transcripts
available under each reference restriction.

1. **Unitary invariance and block-diagonal entropy (`vonNeumannEntropy_conjDensity`,
   `vonNeumannEntropy_classicalBState`, `vonNeumannEntropy_tensorDensity`):**
   exact entropy of classical-`B` states in any unitary basis `V`, yielding
   `refBudget_basisClassicalBState` (`refBudget U (basisClassicalBState V p σ) = ∑ b, p b * noRefBudget U (σ b)`)
   and `dephaseRightDensity_eq_basisClassicalBState` (pinching `B` onto any commutative
   algebra `V · Diag · Vᴴ` yields a classical-`B` state).
2. **Berta–Christandl–Colbeck–Renes–Renner uncertainty with quantum memory
   (`berta_uncertainty_lower_bound`):**
   `-Real.log (maxOverlapSq U) ≤ refBudget U hU ρ` for every finite `α, β`, unitary `U`,
   and bipartite density `ρ : Density (α × β)`, proved from `Anamnesis.relEntropy_map_le`
   via the flag-qubit DPI monotonicity lemma `relEntropy_antitone_right`.
   Mixed-state Maassen–Uffink (`mixed_maassen_uffink`), well-definedness of `unassistedPrice`
   and `assistedPrice`, and `unassistedPrice_le_refBudget_basisClassicalBState` follow directly.
3. **Zero-saving Bell control (`hadamardU` + `bellPhiPlus`):**
   `refBudget hadamardU bellPhiPlus = Real.log 2 = unassistedPrice hadamardU = assistedPrice hadamardU β`.
4. **Operational reference-subalgebra hierarchy on `refAccessFace`:**
   - `trivialRefAlg`: `FaceEquiv` iff `traceRightDensity ρ₁ = traceRightDensity ρ₂`;
   - `diagRefAlg V`: `FaceEquiv` iff `dephaseRightDensity V hV ρ₁ = dephaseRightDensity V hV ρ₂`
     (so every state is indistinguishable under any commutative reference algebra from a
     classical-`B` state that cannot beat `unassistedPrice U`);
   - `fullRefAlg`: `FaceEquiv` iff `ρ₁ = ρ₂`.
-/

@[expose] public section

namespace Synora

open Matrix Anamnesis Pege
open scoped ComplexOrder Kronecker

/-! ### Unitary Invariance and Block-Diagonal Functional Calculus -/

section SpectralTools

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Unitary conjugation preserves the von Neumann entropy of a density operator. -/
theorem vonNeumannEntropy_conjDensity (U : Matrix α α ℂ) (hU : IsUnitary U) (σ : Density α) :
    vonNeumannEntropy (conjDensity U hU σ) = vonNeumannEntropy σ := by
  have hchar : (conjDensity U hU σ).val.charpoly = σ.val.charpoly := by
    change (U * σ.val * Uᴴ).charpoly = σ.val.charpoly
    rw [Matrix.charpoly_mul_comm (U * σ.val) Uᴴ, ← Matrix.mul_assoc, hU.2, Matrix.one_mul]
  have hroots : Multiset.map (RCLike.ofReal (K := ℂ) ∘ (conjDensity U hU σ).isHermitian.eigenvalues)
      (Finset.univ : Finset α).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ σ.isHermitian.eigenvalues)
        (Finset.univ : Finset α).val := by
    rw [← (conjDensity U hU σ).isHermitian.roots_charpoly_eq_eigenvalues,
      ← σ.isHermitian.roots_charpoly_eq_eigenvalues, hchar]
  have hmap := congrArg (Multiset.map (fun z : ℂ => Real.negMulLog z.re)) hroots
  rw [Multiset.map_map, Multiset.map_map] at hmap
  simp only [Function.comp_def] at hmap
  exact congrArg Multiset.sum hmap

theorem isUnitary_kronecker {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U ⊗ₖ V) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.1, hV.1,
      Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.2, hV.2,
      Matrix.one_kronecker_one]

theorem isUnitary_one : IsUnitary (1 : Matrix α α ℂ) := by
  exact ⟨by simp, by simp⟩

theorem vonNeumannEntropy_conjLeftDensity (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ρ : Density (α × β)) :
    vonNeumannEntropy (conjLeftDensity U hU ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjDensity (U ⊗ₖ (1 : Matrix β β ℂ))
    (isUnitary_kronecker hU isUnitary_one) ρ

theorem vonNeumannEntropy_conjRightDensity (V : Matrix β β ℂ) (hV : IsUnitary V)
    (ρ : Density (α × β)) :
    vonNeumannEntropy (conjRightDensity V hV ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjDensity ((1 : Matrix α α ℂ) ⊗ₖ V)
    (isUnitary_kronecker isUnitary_one hV) ρ

/-- Block-diagonal matrix with `α × α` blocks `B b` along the `β` diagonal. -/
def blockDiagRight (B : β → Matrix α α ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then B p.2 p.1 q.1 else 0

/-- Block-diagonal matrix with `β × β` blocks `A a` along the `α` diagonal. -/
def blockDiagLeft (A : α → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem blockDiagRight_add (B₁ B₂ : β → Matrix α α ℂ) :
    blockDiagRight (fun b => B₁ b + B₂ b) = blockDiagRight B₁ + blockDiagRight B₂ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : b₁ = b₂ <;> simp [blockDiagRight, h]

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem blockDiagRight_smul (c : ℂ) (B : β → Matrix α α ℂ) :
    blockDiagRight (fun b => c • B b) = c • blockDiagRight B := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : b₁ = b₂ <;> simp [blockDiagRight, h]

omit [DecidableEq α] in
theorem blockDiagRight_mul (B₁ B₂ : β → Matrix α α ℂ) :
    blockDiagRight B₁ * blockDiagRight B₂ = blockDiagRight (fun b => B₁ b * B₂ b) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, blockDiagRight, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : b₁ = b₂
  · subst h
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b₁ = b
    · subst h1; simp [h]
    · simp [h1]

omit [Fintype α] [Fintype β] in
theorem blockDiagRight_one :
    blockDiagRight (fun _ : β => (1 : Matrix α α ℂ)) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : b₁ = b₂
  · subst h
    by_cases ha : a₁ = a₂
    · subst ha; simp [blockDiagRight]
    · simp [blockDiagRight, ha]
  · simp [blockDiagRight, h]

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem blockDiagRight_isHermitian {B : β → Matrix α α ℂ} (hB : ∀ b, (B b).IsHermitian) :
    (blockDiagRight B).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : b₁ = b₂
  · subst h
    simpa [blockDiagRight] using congrFun (congrFun (hB b₁).eq a₁) a₂
  · simp [blockDiagRight, h, Ne.symm h]

/-- Algebra homomorphism embedding `β → Matrix α α ℂ` as right-block-diagonal matrices. -/
def blockDiagRightAlgHom : (β → Matrix α α ℂ) →ₐ[ℝ] Matrix (α × β) (α × β) ℂ where
  toFun := blockDiagRight
  map_one' := blockDiagRight_one
  map_mul' B₁ B₂ := (blockDiagRight_mul B₁ B₂).symm
  map_zero' := by ext p q; simp [blockDiagRight]
  map_add' := blockDiagRight_add
  commutes' r := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [blockDiagRight, Matrix.of_apply, Algebra.algebraMap_eq_smul_one,
      Pi.smul_apply, Pi.one_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : b₁ = b₂
    · subst h; by_cases ha : a₁ = a₂ <;> simp [ha]
    · simp [h]

/-- Continuous functional calculus acts blockwise on right-block-diagonal Hermitian matrices. -/
theorem cfc_blockDiagRight {B : β → Matrix α α ℂ} (hB : ∀ b, (B b).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagRight B) = blockDiagRight (fun b => cfc f (B b)) := by
  classical
  have hM : (blockDiagRight B).IsHermitian := blockDiagRight_isHermitian hB
  let S : Finset ℝ :=
    (Finset.univ.image fun i : α × β => hM.eigenvalues i) ∪
      Finset.univ.biUnion fun b : β => Finset.univ.image fun i : α => (hB b).eigenvalues i
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ x ∈ S, Polynomial.eval x p = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn hx
  have hspecM : ∀ x ∈ spectrum ℝ (blockDiagRight B), Polynomial.eval x p = f x := by
    intro x hx
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hspecB : ∀ b, ∀ x ∈ spectrum ℝ (B b), Polynomial.eval x p = f x := by
    intro b x hx
    rw [(hB b).spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
  have hpolyM := cfc_polynomial p (blockDiagRight B) hM
  rw [← cfc_congr hspecM, hpolyM]
  change Polynomial.aeval (blockDiagRightAlgHom B) p = blockDiagRight (fun b => cfc f (B b))
  rw [Polynomial.aeval_algHom_apply]
  change blockDiagRight (Polynomial.aeval B p) = blockDiagRight (fun b => cfc f (B b))
  congr 1
  funext b
  have hpi : (Polynomial.aeval B p) b = Polynomial.aeval (B b) p :=
    (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : β => Matrix α α ℂ) b) B p).symm
  have hpolyB := cfc_polynomial p (B b) (hB b)
  rw [hpi, ← hpolyB, cfc_congr (hspecB b)]

theorem matLog_blockDiagRight {B : β → Matrix α α ℂ} (hB : ∀ b, (B b).IsHermitian) :
    matLog (blockDiagRight B) = blockDiagRight (fun b => matLog (B b)) :=
  cfc_blockDiagRight hB Real.log

omit [Fintype α] [Fintype β] [DecidableEq β] in
/-- Similarly, continuous functional calculus acts blockwise on left-block-diagonal Hermitian
matrices (by swapping factors via `Equiv.prodComm`). -/
theorem blockDiagLeft_eq_submatrix (A : α → Matrix β β ℂ) :
    blockDiagLeft A = (blockDiagRight A).submatrix Prod.swap Prod.swap := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rfl

theorem matLog_blockDiagLeft {A : α → Matrix β β ℂ} (hA : ∀ a, (A a).IsHermitian) :
    matLog (blockDiagLeft A) = blockDiagLeft (fun a => matLog (A a)) := by
  let e : (α × β) ≃ (β × α) := Equiv.prodComm α β
  have h1 : ∀ M : Matrix (β × α) (β × α) ℂ,
      M.IsHermitian → cfc Real.log (M.submatrix e e) = (cfc Real.log M).submatrix e e := by
    intro M hM
    classical
    have hMe : (M.submatrix e e).IsHermitian := by
      ext p q; simpa using congrFun (congrFun hM.eq (e p)) (e q)
    let S : Finset ℝ :=
      (Finset.univ.image fun i => hM.eigenvalues i) ∪
      (Finset.univ.image fun i => hMe.eigenvalues i)
    let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
    have hp : ∀ x ∈ S, Polynomial.eval x p = Real.log x := fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) Real.log Function.injective_id.injOn hx
    have hs1 : ∀ x ∈ spectrum ℝ M, Polynomial.eval x p = Real.log x := fun x hx => by
      rw [hM.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hs2 : ∀ x ∈ spectrum ℝ (M.submatrix e e), Polynomial.eval x p = Real.log x := fun x hx => by
      rw [hMe.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hpoly1 := cfc_polynomial p M hM
    have hpoly2 := cfc_polynomial p (M.submatrix e e) hMe
    rw [← cfc_congr hs2, ← cfc_congr hs1, hpoly2, hpoly1]
    let φ : Matrix (β × α) (β × α) ℂ →ₐ[ℝ] Matrix (α × β) (α × β) ℂ :=
      (Matrix.reindexAlgEquiv ℝ ℂ e.symm).toAlgHom
    change Polynomial.aeval (φ M) p = φ (Polynomial.aeval M p)
    exact Polynomial.aeval_algHom_apply φ M p
  have hsub : blockDiagLeft A = (blockDiagRight A).submatrix e e := blockDiagLeft_eq_submatrix A
  rw [matLog_def, hsub, h1 _ (blockDiagRight_isHermitian hA)]
  change (matLog (blockDiagRight A)).submatrix e e = blockDiagLeft (fun a => matLog (A a))
  rw [matLog_blockDiagRight hA]
  rfl

/-- Spectral decomposition of a Hermitian matrix. -/
private theorem spectral_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))
      * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) :=
  (cfc_id' ℝ M hM).symm.trans (cfc_eq_conj_diagonal hM (fun x : ℝ => x))

/-- Scaling a positive semidefinite matrix by `c ≥ 0` shifts `Tr(M log M)` cleanly. -/
theorem trace_smul_mul_matLog {M : Matrix α α ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (((c : ℂ) • M) * matLog ((c : ℂ) • M)).trace.re
      = c * M.trace.re * Real.log c + c * (M * matLog M).trace.re := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hsm : ((c : ℂ) • M) = c • M := by ext i j; simp [Complex.real_smul]
  have hM' : ((c : ℂ) • M).IsHermitian := by rw [hsm]; exact (hM.smul hc).isHermitian
  have hspec : (c : ℂ) • M =
      (hM.1.eigenvectorUnitary : Matrix α α ℂ)
        * Matrix.diagonal (fun i => ((c * hM.1.eigenvalues i : ℝ) : ℂ))
        * star (hM.1.eigenvectorUnitary : Matrix α α ℂ) := by
    conv_lhs => rw [spectral_eq hM.1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
  have hU : star (hM.1.eigenvectorUnitary : Matrix α α ℂ) * (hM.1.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hU' : (hM.1.eigenvectorUnitary : Matrix α α ℂ) * star (hM.1.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hlog : matLog ((c : ℂ) • M) =
      (hM.1.eigenvectorUnitary : Matrix α α ℂ)
        * Matrix.diagonal (fun i => ((Real.log (c * hM.1.eigenvalues i) : ℝ) : ℂ))
        * star (hM.1.eigenvectorUnitary : Matrix α α ℂ) := by
    let D : Matrix α α ℂ := Matrix.diagonal (fun i => ((c * hM.1.eigenvalues i : ℝ) : ℂ))
    have hD : D.IsHermitian := isHermitian_diagonal_ofReal (fun i => c * hM.1.eigenvalues i)
    classical
    let S : Finset ℝ :=
      (Finset.univ.image fun i => hM'.eigenvalues i) ∪
      (Finset.univ.image fun i => c * hM.1.eigenvalues i)
    let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
    have hp : ∀ x ∈ S, Polynomial.eval x p = Real.log x := fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) Real.log Function.injective_id.injOn hx
    have hs1 : ∀ x ∈ spectrum ℝ ((c : ℂ) • M), Polynomial.eval x p = Real.log x := fun x hx => by
      rw [hM'.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hs2 : ∀ x ∈ spectrum ℝ D, Polynomial.eval x p = Real.log x := fun x hx => by
      rw [spectrum_real_diagonal_ofReal] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    let U : Matrix α α ℂ := (hM.1.eigenvectorUnitary : Matrix α α ℂ)
    let ψ : Matrix α α ℂ →ₐ[ℝ] Matrix α α ℂ :=
      { toFun := fun X => U * X * star U
        map_one' := by simp [U, hU']
        map_mul' := fun X Y => by
          calc U * (X * Y) * star U
              = U * X * (1 * Y) * star U := by simp [Matrix.mul_assoc]
            _ = U * X * ((star U * U) * Y) * star U := by rw [← hU]
            _ = (U * X * star U) * (U * Y * star U) := by simp [Matrix.mul_assoc]
        map_zero' := by simp
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun r => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, U, hU'] }
    have hpoly1 := cfc_polynomial p ((c : ℂ) • M) hM'
    have hpoly2 := cfc_polynomial p D hD
    rw [matLog_def, ← cfc_congr hs1, hpoly1, hspec]
    change Polynomial.aeval (ψ D) p = _
    rw [Polynomial.aeval_algHom_apply ψ D p, ← hpoly2, cfc_congr hs2, ← matLog_def, matLog_diagonal]
    rfl
  have hprod : ((c : ℂ) • M) * matLog ((c : ℂ) • M) =
      (hM.1.eigenvectorUnitary : Matrix α α ℂ)
        * Matrix.diagonal (fun i => (((c * hM.1.eigenvalues i) * Real.log (c * hM.1.eigenvalues i) : ℝ) : ℂ))
        * star (hM.1.eigenvectorUnitary : Matrix α α ℂ) := by
    let U : Matrix α α ℂ := (hM.1.eigenvectorUnitary : Matrix α α ℂ)
    let D1 : Matrix α α ℂ := Matrix.diagonal (fun i => ((c * hM.1.eigenvalues i : ℝ) : ℂ))
    let D2 : Matrix α α ℂ := Matrix.diagonal (fun i => ((Real.log (c * hM.1.eigenvalues i) : ℝ) : ℂ))
    rw [hlog]
    conv_lhs => rw [hspec]
    change (U * D1 * star U) * (U * D2 * star U) = _
    calc (U * D1 * star U) * (U * D2 * star U)
        = U * D1 * (star U * U) * D2 * star U := by simp [Matrix.mul_assoc]
      _ = U * (D1 * D2) * star U := by rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i; push_cast; rfl
  rw [hprod, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal,
    ← Complex.ofReal_sum, Complex.ofReal_re, trace_re_eq_sum_eigenvalues hM.1,
    trace_mul_matLog_self hM.1, ← Complex.ofReal_sum, Complex.ofReal_re,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hM.1.eigenvalues i = 0
  · simp [hi]
  · rw [Real.log_mul hcpos.ne' hi]
    ring

/-- Entropy of a standard-basis classical-`B` state `∑_b p(b) σ_b ⊗ |b⟩⟨b|`:
`S(∑ p_b σ_b ⊗ |b⟩⟨b|) = H(p) + ∑_b p(b) S(σ_b)`. -/
theorem vonNeumannEntropy_classicalBState (p : Anamnesis.Dist β) (σ : β → Density α) :
    vonNeumannEntropy (classicalBState p σ)
      = (∑ b : β, Real.negMulLog (p.val b)) + ∑ b : β, p.val b * vonNeumannEntropy (σ b) := by
  have hval : (classicalBState p σ).val = blockDiagRight (fun b => (p.val b : ℂ) • (σ b).val) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [classicalBState, blockDiagRight, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h : b₁ = b₂
    · subst h
      rw [ite_eq_left rfl, Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : ¬ (b = b₁ ∧ b = b₂) := fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
      simp [hne]
  have hB : ∀ b : β, ((p.val b : ℂ) • (σ b).val).IsHermitian := fun b => by
    have hsm : ((p.val b : ℂ) • (σ b).val) = p.val b • (σ b).val := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact ((σ b).posSemidef.smul (p.nonneg b)).isHermitian
  rw [vonNeumannEntropy_eq_neg_trace, hval, matLog_blockDiagRight hB, blockDiagRight_mul]
  have htr : (blockDiagRight (fun b => ((p.val b : ℂ) • (σ b).val)
      * matLog ((p.val b : ℂ) • (σ b).val))).trace
      = ∑ b : β, (((p.val b : ℂ) • (σ b).val) * matLog ((p.val b : ℂ) • (σ b).val)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, blockDiagRight,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    simp
  rw [htr, Complex.re_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [trace_smul_mul_matLog (σ b).posSemidef (p.nonneg b), (σ b).trace_eq_one,
    Complex.one_re, mul_one, vonNeumannEntropy_eq_neg_trace (σ b)]
  simp only [Real.negMulLog]
  ring

/-- Entropy of a classical-`B` state in an arbitrary unitary basis `V`:
`S((I ⊗ V)(∑_b p_b σ_b ⊗ |b⟩⟨b|)(I ⊗ V)ᴴ) = H(p) + ∑_b p_b S(σ_b)`. -/
theorem vonNeumannEntropy_basisClassicalBState (V : Matrix β β ℂ) (hV : IsUnitary V)
    (p : Anamnesis.Dist β) (σ : β → Density α) :
    vonNeumannEntropy (basisClassicalBState V hV p σ)
      = (∑ b : β, Real.negMulLog (p.val b)) + ∑ b : β, p.val b * vonNeumannEntropy (σ b) := by
  rw [basisClassicalBState, vonNeumannEntropy_conjRightDensity, vonNeumannEntropy_classicalBState]

/-- **Exact classical-reference averaging in any basis:**
For any unitary basis `V` of `B`, any distribution `p` on `β`, and any family `σ` of states
on `α`, `refBudget U (basisClassicalBState V p σ) = ∑ b, p(b) · noRefBudget U (σ b)`. -/
theorem refBudget_basisClassicalBState (U : Matrix α α ℂ) (hU : IsUnitary U)
    (V : Matrix β β ℂ) (hV : IsUnitary V) (p : Anamnesis.Dist β) (σ : β → Density α) :
    refBudget U hU (basisClassicalBState V hV p σ)
      = ∑ b : β, p.val b * noRefBudget U hU (σ b) := by
  -- 1. S(measX) = H(p) + ∑ p_b S(dephased (σ b))
  have hX : measXDensity (basisClassicalBState V hV p σ)
      = basisClassicalBState V hV p (fun b => dephased (σ b)) := by
    apply Density.ext
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [measXDensity, dephaseLeftDensity, basisClassicalBState, conjRightDensity,
      dephaseLeft, Matrix.of_apply, classicalBState, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.kroneckerMap_apply, dephased, dephase_apply, Matrix.diagonal_apply_eq]
    · rw [ite_eq_right ha]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.kroneckerMap_apply, dephased, dephase_apply, Matrix.diagonal_apply_ne _ ha,
        zero_mul, mul_zero]
  -- 2. S(measY) = H(p) + ∑ p_b S(dephased (conjDensity U (σ b)))
  have hY : measYDensity U hU (basisClassicalBState V hV p σ)
      = basisClassicalBState V hV p (fun b => dephased (conjDensity U hU (σ b))) := by
    have hconj : conjLeftDensity U hU (basisClassicalBState V hV p σ)
        = basisClassicalBState V hV p (fun b => conjDensity U hU (σ b)) := by
      apply Density.ext
      simp only [conjLeftDensity, basisClassicalBState, conjRightDensity, classicalBState,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, conjDensity]
    rw [measYDensity, hconj]
    -- Apply hX with (fun b => conjDensity U hU (σ b))
    apply Density.ext
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [dephaseLeftDensity, basisClassicalBState, conjRightDensity,
      dephaseLeft, Matrix.of_apply, classicalBState, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.kroneckerMap_apply, dephased, dephase_apply, Matrix.diagonal_apply_eq]
    · rw [ite_eq_right ha]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.kroneckerMap_apply, dephased, dephase_apply, Matrix.diagonal_apply_ne _ ha,
        zero_mul, mul_zero]
  -- 3. S(traceLeft) = H(p)
  have hB : traceLeftDensity (basisClassicalBState V hV p σ)
      = conjDensity V hV (diagonalEmbed p) := by
    apply Density.ext
    simp only [traceLeftDensity, basisClassicalBState, conjRightDensity, classicalBState,
      conjDensity, diagonalEmbed, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    ext b₁ b₂
    simp only [traceLeft_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm]
    have hdiag : (V * Matrix.diagonal (fun b => (p.val b : ℂ)) * Vᴴ) b₁ b₂
        = ∑ b : β, (p.val b : ℂ) * (V * Matrix.single b b (1 : ℂ) * Vᴴ) b₁ b₂ := by
      have hsum : Matrix.diagonal (fun b : β => (p.val b : ℂ))
          = ∑ b : β, (p.val b : ℂ) • Matrix.single b b (1 : ℂ) := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.single_apply]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        · rw [ite_eq_right hij]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : ¬ (b = i ∧ b = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
          simp [hne]
      rw [hsum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hdiag]
    refine Finset.sum_congr rfl fun b _ => ?_
    trans (p.val b : ℂ) * ((∑ a : α, (σ b).val a a) * (V * Matrix.single b b (1 : ℂ) * Vᴴ) b₁ b₂)
    · rw [Finset.sum_mul, Finset.mul_sum]
    · have htr : ∑ a : α, (σ b).val a a = 1 := (σ b).trace_eq_one
      rw [htr, one_mul]
  have hSB : vonNeumannEntropy (traceLeftDensity (basisClassicalBState V hV p σ))
      = ∑ b : β, Real.negMulLog (p.val b) := by
    rw [hB, vonNeumannEntropy_conjDensity]
    have hdeph : dephased (diagonalEmbed p) = diagonalEmbed p := by
      apply Density.ext; ext i j
      by_cases hij : i = j <;> simp [dephased, dephase_apply, hij]
    rw [← hdeph, vonNeumannEntropy_dephased]
    simp
  rw [refBudget, hX, hY, hSB, vonNeumannEntropy_basisClassicalBState,
    vonNeumannEntropy_basisClassicalBState, vonNeumannEntropy_basisClassicalBState]
  simp only [noRefBudget, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Right-dephasing any bipartite state `ρ` in unitary basis `V` produces a classical-`B`
state in basis `V`. -/
theorem dephaseRightDensity_eq_basisClassicalBState [Nonempty α]
    (V : Matrix β β ℂ) (hV : IsUnitary V) (ρ : Density (α × β)) :
    ∃ (p : Anamnesis.Dist β) (σ : β → Density α),
      dephaseRightDensity V hV ρ = basisClassicalBState V hV p σ := by
  classical
  set ρ' : Density (α × β) := conjRightDensity Vᴴ hV.conjTranspose ρ
  let M : β → Matrix α α ℂ := fun b => Matrix.of fun a₁ a₂ => ρ'.val (a₁, b) (a₂, b)
  have hMpsd : ∀ b, (M b).PosSemidef := fun b => by
    let E : Matrix α (α × β) ℂ := Matrix.of fun a q => if q = (a, b) then 1 else 0
    have hEq : M b = E * ρ'.val * Eᴴ := by
      ext a₁ a₂
      simp only [M, E, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (a₂, b)]
      · rw [Finset.sum_eq_single (a₁, b)]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hEq]
    exact ρ'.posSemidef.mul_mul_conjTranspose_same E
  have hMtr : ∀ b, (M b).trace = (traceLeftDensity ρ').val b b := fun b => rfl
  let pval : β → ℝ := fun b => ((traceLeftDensity ρ').val b b).re
  have hpnn : ∀ b, 0 ≤ pval b := fun b => by
    have h := (traceLeftDensity ρ').posSemidef.diag_nonneg (i := b)
    have hre : ((pval b : ℝ) : ℂ) = (traceLeftDensity ρ').val b b :=
      (traceLeftDensity ρ').isHermitian.coe_re_apply_self b
    exact Complex.zero_le_real.mp (hre.symm ▸ h)
  have hpsum : ∑ b : β, pval b = 1 := by
    have h := congrArg Complex.re (traceLeftDensity ρ').trace_eq_one
    simpa [pval, Matrix.trace, Complex.re_sum] using h
  let p : Anamnesis.Dist β := ⟨pval, hpnn, hpsum⟩
  let σ : β → Density α := fun b =>
    if hb : pval b = 0 then Density.uniform α
    else
      { val := ((pval b)⁻¹ : ℂ) • M b
        posSemidef := by
          have hpos : 0 < pval b := lt_of_le_of_ne (hpnn b) (Ne.symm hb)
          have hsm : (((pval b)⁻¹ : ℂ) • M b) = (pval b)⁻¹ • M b := by
            ext i j; simp [Complex.real_smul]
          rw [hsm]
          exact (hMpsd b).smul (inv_nonneg.mpr hpos.le)
        trace_eq_one := by
          rw [Matrix.trace_smul, hMtr b, smul_eq_mul,
            ← (traceLeftDensity ρ').isHermitian.coe_re_apply_self b]
          change ((pval b : ℂ)⁻¹ * (pval b : ℂ)) = 1
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb) }
  refine ⟨p, σ, ?_⟩
  rw [dephaseRightDensity, basisClassicalBState]
  congr 1
  apply Density.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [dephaseRightStdDensity, dephaseRight, classicalBState, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases h : b₁ = b₂
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single b₁]
    · simp only [and_self]
      change ρ'.val (a₁, b₁) (a₂, b₁) = (p.val b₁ : ℂ) * ((σ b₁).val a₁ a₂ * (if True then 1 else 0))
      rw [ite_eq_left trivial, mul_one]
      by_cases hb : pval b₁ = 0
      · have hzero : M b₁ = 0 := by
          have htr0 : (M b₁).trace = 0 := by
            rw [hMtr b₁, ← (traceLeftDensity ρ').isHermitian.coe_re_apply_self b₁]
            change ((pval b₁ : ℝ) : ℂ) = 0
            rw [hb, Complex.ofReal_zero]
          have heig0 : ∀ i, (hMpsd b₁).1.eigenvalues i = 0 := fun i => by
            have hsum0 : ∑ j, (hMpsd b₁).1.eigenvalues j = 0 := by
              have := trace_re_eq_sum_eigenvalues (hMpsd b₁).1
              rw [htr0, Complex.zero_re] at this
              exact this.symm
            exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hMpsd b₁).eigenvalues_nonneg j).mp
              hsum0 i (Finset.mem_univ i)
          rw [spectral_eq (hMpsd b₁).1]
          have hd0 : Matrix.diagonal (fun i => (((hMpsd b₁).1.eigenvalues i : ℝ) : ℂ)) = 0 := by
            ext i j; by_cases hij : i = j <;> simp [hij, heig0]
          rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
        have hent : ρ'.val (a₁, b₁) (a₂, b₁) = 0 := congrFun (congrFun hzero a₁) a₂
        rw [hent]
        simp [p, hb]
      · simp only [p, σ, dite_eq_right hb, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb), one_mul]
    · intro b _ hb; simp [hb]
    · simp
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬ (b = b₁ ∧ b = b₂) := fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
    simp [hne]

/-- Product-state entropy is additive: `S(σ ⊗ τ) = S(σ) + S(τ)`. -/
theorem vonNeumannEntropy_tensorDensity (σ : Density α) (τ : Density β) :
    vonNeumannEntropy (tensorDensity σ τ) = vonNeumannEntropy σ + vonNeumannEntropy τ := by
  let V : Matrix β β ℂ := (τ.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
  have hV : IsUnitary V :=
    ⟨Unitary.coe_mul_star_self τ.isHermitian.eigenvectorUnitary,
     Unitary.coe_star_mul_self τ.isHermitian.eigenvectorUnitary⟩
  let p : Anamnesis.Dist β :=
    ⟨τ.isHermitian.eigenvalues,
     fun b => τ.posSemidef.eigenvalues_nonneg b,
     by
       have := trace_re_eq_sum_eigenvalues τ.isHermitian
       rw [τ.trace_eq_one, Complex.one_re] at this
       exact this.symm⟩
  have hEq : tensorDensity σ τ = basisClassicalBState V hV p (fun _ => σ) := by
    apply Density.ext
    have hτ : τ.val = V * Matrix.diagonal (fun b => ((p.val b : ℝ) : ℂ)) * Vᴴ :=
      spectral_eq τ.isHermitian
    have hdiag : Matrix.diagonal (fun b : β => (p.val b : ℂ))
        = ∑ b : β, (p.val b : ℂ) • Matrix.single b b (1 : ℂ) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · rw [ite_eq_right hij]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : ¬ (b = i ∧ b = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        simp [hne]
    simp only [tensorDensity, basisClassicalBState, conjRightDensity, classicalBState,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hτ, hdiag, Matrix.mul_sum, Matrix.sum_mul]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hEq, vonNeumannEntropy_basisClassicalBState, ← Finset.sum_mul, p.sum_eq_one, one_mul,
    add_comm]
  rfl

/-- On any product state `σ ⊗ τ`, the assisted budget equals the unassisted budget `noRefBudget U σ`. -/
theorem refBudget_tensorDensity (U : Matrix α α ℂ) (hU : IsUnitary U)
    (σ : Density α) (τ : Density β) :
    refBudget U hU (tensorDensity σ τ) = noRefBudget U hU σ := by
  have hX : measXDensity (tensorDensity σ τ) = tensorDensity (dephased σ) τ := by
    apply Density.ext; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;>
      simp [measXDensity, dephaseLeftDensity, dephaseLeft, tensorDensity, dephased, dephase_apply, ha]
  have hY : measYDensity U hU (tensorDensity σ τ) = tensorDensity (dephased (conjDensity U hU σ)) τ := by
    apply Density.ext; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [measYDensity, dephaseLeftDensity, conjLeftDensity, tensorDensity, dephaseLeft,
      Matrix.of_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, dephased, dephase_apply,
      conjDensity]
    by_cases ha : a₁ = a₂ <;> simp [ha]
  have hB : traceLeftDensity (tensorDensity σ τ) = τ := by
    apply Density.ext; ext b₁ b₂
    simp only [traceLeftDensity, traceLeft_apply, tensorDensity, Matrix.kroneckerMap_apply,
      ← Finset.sum_mul]
    have htr : ∑ a : α, σ.val a a = 1 := σ.trace_eq_one
    rw [htr, one_mul]
  rw [refBudget, hX, hY, hB, vonNeumannEntropy_tensorDensity, vonNeumannEntropy_tensorDensity,
    vonNeumannEntropy_tensorDensity, noRefBudget]
  ring

end SpectralTools

/-! ### Berta Entropic Uncertainty Relation with Quantum Memory -/

section Berta

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `traceRightₗ` is a quantum channel (CPTP). -/
theorem isChannel_traceRightₗ :
    IsChannel (traceRightₗ (m := α) (n := β)) where
  cp := by
    -- Express traceRight as ∑ b, conjMap (K b) where K b : Matrix α (α × β) ℂ picks slice b
    let K : β → Matrix α (α × β) ℂ := fun b =>
      Matrix.of fun a q => if q = (a, b) then 1 else 0
    have hEq : traceRightₗ (m := α) (n := β) = ∑ b : β, conjMap (K b) := by
      ext M a₁ a₂
      simp only [traceRightₗ_apply, traceRight_apply, LinearMap.sum_apply, Matrix.sum_apply,
        conjMap_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (a₂, b)]
      · rw [Finset.sum_eq_single (a₁, b)]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hEq]
    exact isCompletelyPositive_of_kraus K _ (fun _ => by simp [LinearMap.sum_apply])
  tp M := by
    simp [traceRightₗ_apply, Matrix.trace, Fintype.sum_prod_type]

/-- **Flag-qubit DPI monotonicity of Umegaki relative entropy in the second argument:**
if `0 ≤ A`, `0 ≤ B₁ ≤ B₂` in the Loewner order, and `supp A ⊆ supp B₁`, then
`D(A ‖ B₂) ≤ D(A ‖ B₁)`. -/
theorem relEntropy_antitone_right {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B₁ B₂ : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB₁ : B₁.PosSemidef)
    (hdiff : (B₂ - B₁).PosSemidef) (hsupp : SuppLE A B₁) :
    relEntropy A B₂ ≤ relEntropy A B₁ := by
  let Δ : Matrix ι ι ℂ := B₂ - B₁
  let A_flag : Matrix (ι × Bool) (ι × Bool) ℂ :=
    blockDiagRight (fun b => if b then 0 else A)
  let B_flag : Matrix (ι × Bool) (ι × Bool) ℂ :=
    blockDiagRight (fun b => if b then Δ else B₁)
  have hAflag_psd : A_flag.PosSemidef := by
    have hEq : A_flag = A ⊗ₖ Matrix.single false false (1 : ℂ) := by
      ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [A_flag, blockDiagRight]
    rw [hEq]
    have hsf : (Matrix.single false false (1 : ℂ) : Matrix Bool Bool ℂ).PosSemidef := by
      have hd : Matrix.single false false (1 : ℂ) = Matrix.diagonal (fun b : Bool => if b then 0 else 1) := by
        ext x y; cases x <;> cases y <;> simp
      rw [hd]
      exact Matrix.PosSemidef.diagonal fun b => by cases b <;> norm_num
    exact hA.kronecker hsf
  have hBflag_psd : B_flag.PosSemidef := by
    have hEq : B_flag = B₁ ⊗ₖ Matrix.single false false (1 : ℂ)
        + Δ ⊗ₖ Matrix.single true true (1 : ℂ) := by
      ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [B_flag, blockDiagRight]
    rw [hEq]
    have hsf : (Matrix.single false false (1 : ℂ) : Matrix Bool Bool ℂ).PosSemidef := by
      have hd : Matrix.single false false (1 : ℂ) = Matrix.diagonal (fun b : Bool => if b then 0 else 1) := by
        ext x y; cases x <;> cases y <;> simp
      rw [hd]; exact Matrix.PosSemidef.diagonal fun b => by cases b <;> norm_num
    have hst : (Matrix.single true true (1 : ℂ) : Matrix Bool Bool ℂ).PosSemidef := by
      have hd : Matrix.single true true (1 : ℂ) = Matrix.diagonal (fun b : Bool => if b then 1 else 0) := by
        ext x y; cases x <;> cases y <;> simp
      rw [hd]; exact Matrix.PosSemidef.diagonal fun b => by cases b <;> norm_num
    exact (hB₁.kronecker hsf).add (hdiff.kronecker hst)
  have hsupp_flag : SuppLE A_flag B_flag := by
    intro v hv
    let v₀ : ι → ℂ := fun i => v (i, false)
    have hv₀ : B₁ *ᵥ v₀ = 0 := by
      ext i
      have hi := congrFun hv (i, false)
      simpa [B_flag, blockDiagRight, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v₀] using hi
    have hAv₀ : A *ᵥ v₀ = 0 := hsupp v₀ hv₀
    ext ⟨i, b⟩
    cases b
    · simpa [A_flag, blockDiagRight, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v₀] using
        congrFun hAv₀ i
    · simp [A_flag, blockDiagRight, Matrix.mulVec, dotProduct]
  have htrA : traceRightₗ A_flag = A := by
    ext i j; simp [A_flag, blockDiagRight]
  have htrB : traceRightₗ B_flag = B₂ := by
    ext i j; simp [B_flag, blockDiagRight, Δ]
  have hdpi := Anamnesis.relEntropy_map_le (isChannel_traceRightₗ (α := ι) (β := Bool))
    hAflag_psd hBflag_psd hsupp_flag
  rw [htrA, htrB] at hdpi
  have heq : relEntropy A_flag B_flag = relEntropy A B₁ := by
    have hAh : ∀ b : Bool, (if b then (0 : Matrix ι ι ℂ) else A).IsHermitian := fun b => by
      cases b; exact hA.1; exact Matrix.isHermitian_zero
    have hBh : ∀ b : Bool, (if b then Δ else B₁).IsHermitian := fun b => by
      cases b; exact hB₁.1; exact hdiff.1
    rw [relEntropy, relEntropy]
    change (A_flag * (matLog A_flag - matLog B_flag)).trace.re = _
    rw [show matLog A_flag = blockDiagRight (fun b : Bool => matLog (if b then 0 else A)) from
          matLog_blockDiagRight hAh,
        show matLog B_flag = blockDiagRight (fun b : Bool => matLog (if b then Δ else B₁)) from
          matLog_blockDiagRight hBh]
    have hsub : blockDiagRight (fun b : Bool => matLog (if b then (0 : Matrix ι ι ℂ) else A))
        - blockDiagRight (fun b : Bool => matLog (if b then Δ else B₁))
        = blockDiagRight (fun b : Bool => matLog (if b then (0 : Matrix ι ι ℂ) else A)
            - matLog (if b then Δ else B₁)) := by
      ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩; cases b₁ <;> cases b₂ <;> simp [blockDiagRight]
    rw [hsub]
    change (blockDiagRight (fun b : Bool => if b then 0 else A) *
      blockDiagRight (fun b : Bool => matLog (if b then (0 : Matrix ι ι ℂ) else A)
        - matLog (if b then Δ else B₁))).trace.re = _
    rw [blockDiagRight_mul]
    simp [Matrix.trace, Fintype.sum_prod_type, blockDiagRight]
  linarith

/-- Scaling the second argument of `relEntropy` by `c > 0`:
`D(A ‖ c · B) = D(A ‖ B) - (Tr A).re * log c` when `supp A ⊆ supp B`. -/
theorem relEntropy_smul_right {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hsupp : SuppLE A B)
    {c : ℝ} (hc : 0 < c) :
    relEntropy A ((c : ℂ) • B) = relEntropy A B - A.trace.re * Real.log c := by
  have hcB_psd : ((c : ℂ) • B).PosSemidef := by
    have hsm : ((c : ℂ) • B) = c • B := by ext i j; simp [Complex.real_smul]
    rw [hsm]; exact hB.smul hc.le
  -- Compute matLog ((c : ℂ) • B) spectrally in terms of B's eigenbasis
  have hlog : matLog ((c : ℂ) • B)
      = (Real.log c : ℂ) • supportProj hB.1 + matLog B := by
    have hU : star (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) * (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
    have hU' : (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) * star (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
    have hspec : (c : ℂ) • B =
        (hB.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * Matrix.diagonal (fun i => ((c * hB.1.eigenvalues i : ℝ) : ℂ))
          * star (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
      conv_lhs => rw [spectral_eq hB.1]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((c * hB.1.eigenvalues i : ℝ) : ℂ))
    have hD : D.IsHermitian := isHermitian_diagonal_ofReal (fun i => c * hB.1.eigenvalues i)
    classical
    let S : Finset ℝ :=
      (Finset.univ.image fun i => hcB_psd.1.eigenvalues i) ∪
      (Finset.univ.image fun i => c * hB.1.eigenvalues i)
    let p : Polynomial ℝ := Lagrange.interpolate S id Real.log
    have hp : ∀ x ∈ S, Polynomial.eval x p = Real.log x := fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) Real.log Function.injective_id.injOn hx
    have hs1 : ∀ x ∈ spectrum ℝ ((c : ℂ) • B), Polynomial.eval x p = Real.log x := fun x hx => by
      rw [hcB_psd.1.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hs2 : ∀ x ∈ spectrum ℝ D, Polynomial.eval x p = Real.log x := fun x hx => by
      rw [spectrum_real_diagonal_ofReal] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hlogD : matLog ((c : ℂ) • B) =
        (hB.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * Matrix.diagonal (fun i => ((Real.log (c * hB.1.eigenvalues i) : ℝ) : ℂ))
          * star (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
      let U : Matrix ι ι ℂ := (hB.1.eigenvectorUnitary : Matrix ι ι ℂ)
      let ψ : Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ :=
        { toFun := fun X => U * X * star U
          map_one' := by simp [U, hU']
          map_mul' := fun X Y => by
            calc U * (X * Y) * star U
                = U * X * (1 * Y) * star U := by simp [Matrix.mul_assoc]
              _ = U * X * ((star U * U) * Y) * star U := by rw [← hU]
              _ = (U * X * star U) * (U * Y * star U) := by simp [Matrix.mul_assoc]
          map_zero' := by simp
          map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
          commutes' := fun r => by
            simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, U, hU'] }
      have hpoly1 := cfc_polynomial p ((c : ℂ) • B) hcB_psd.1
      have hpoly2 := cfc_polynomial p D hD
      rw [matLog_def, ← cfc_congr hs1, hpoly1, hspec]
      change Polynomial.aeval (ψ D) p = _
      rw [Polynomial.aeval_algHom_apply ψ D p, ← hpoly2, cfc_congr hs2,
        ← matLog_def, matLog_diagonal]
      rfl
    rw [hlogD, supportProj_def, cfc_eq_conj_diagonal hB.1, matLog_eq hB.1]
    rw [show (Real.log c : ℂ) • ((hB.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * Matrix.diagonal (fun i => (((if hB.1.eigenvalues i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
          * star (hB.1.eigenvectorUnitary : Matrix ι ι ℂ))
        = (hB.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * Matrix.diagonal (fun i => (Real.log c : ℂ) * (((if hB.1.eigenvalues i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
          * star (hB.1.eigenvectorUnitary : Matrix ι ι ℂ) by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : hB.1.eigenvalues i = 0
      · simp [hi]
      · simp [hi, Real.log_mul hc.ne' hi]
    · simp [hij]
  rw [relEntropy, relEntropy, hlog]
  have hexp : A * (matLog A - ((Real.log c : ℂ) • supportProj hB.1 + matLog B))
      = A * (matLog A - matLog B) - (Real.log c : ℂ) • (A * supportProj hB.1) := by
    rw [sub_add_eq_sub_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_smul, hsupp.mul_supportProj hB.1, smul_eq_mul]
  have htrA : ((A.trace.re : ℝ) : ℂ) = A.trace := trace_re_of_posSemidef hA
  rw [Complex.sub_re, ← htrA, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  ring

/-- `dephaseLeft` as a `ℂ`-linear map. -/
def dephaseLeftₗ : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun := dephaseLeft
  map_add' M N := by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h : a₁ = a₂ <;> simp [dephaseLeft, h]
  map_smul' c M := by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h : a₁ = a₂ <;> simp [dephaseLeft, h]

theorem isChannel_dephaseLeftₗ : IsChannel (dephaseLeftₗ (α := α) (β := β)) where
  cp := by
    let K : α → Matrix (α × β) (α × β) ℂ := fun a =>
      Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix β β ℂ)
    have hEq : ∀ M, dephaseLeftₗ M = ∑ a : α, conjMap (K a) M := fun M => by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [dephaseLeftₗ, LinearMap.coe_mk, AddHom.coe_mk, dephaseLeft, Matrix.of_apply,
        Matrix.sum_apply, conjMap_apply]
      have hterm : ∀ a : α, (K a * M * (K a)ᴴ) (a₁, b₁) (a₂, b₂)
          = if a₁ = a ∧ a₂ = a then M (a₁, b₁) (a₂, b₂) else 0 := fun a => by
        have h1 : ∀ y : α × β, (K a * M) (a₁, b₁) y = if a₁ = a then M (a, b₁) y else 0 := fun y => by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b₁]
            · by_cases h : a₁ = a
              · subst h; simp [K]
              · simp [K, h, Ne.symm h]
            · intro b _ hb; simp [K, Ne.symm hb]
            · simp
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b _ => by simp [K, Ne.symm ha']
          · simp
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [h1]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b₂]
          · by_cases h1a : a₁ = a <;> by_cases h2a : a₂ = a
            · subst h1a; subst h2a; simp [K]
            · subst h1a; simp [K, h2a, Ne.symm h2a]
            · subst h2a; simp [K, h1a]
            · simp [K, h1a]
          · intro b _ hb; simp [K, Ne.symm hb]
          · simp
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b _ => by simp [K, Ne.symm ha']
        · simp
      simp_rw [hterm]
      by_cases h : a₁ = a₂
      · subst h
        rw [ite_eq_left rfl, Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp
      · rw [ite_eq_right h]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : ¬ (a₁ = a ∧ a₂ = a) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
        rw [ite_eq_right hne]
    exact isCompletelyPositive_of_kraus K _ hEq
  tp M := by
    simp [dephaseLeftₗ, dephaseLeft, Matrix.trace]

omit [DecidableEq β] in
theorem suppLE_dephaseLeft {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosSemidef) :
    SuppLE M (dephaseLeft M) := by
  intro v hv
  -- Decompose v = ∑ a, v_a where v_a is supported on fiber a
  let va : α → (α × β → ℂ) := fun a p => if p.1 = a then v p else 0
  have hvsum : v = ∑ a : α, va a := by
    ext ⟨a₁, b₁⟩
    rw [Finset.sum_apply (a := (a₁, b₁)) (s := Finset.univ) (g := va), Finset.sum_eq_single a₁]
    · simp [va]
    · intro a _ ha; simp [va, Ne.symm ha]
    · simp
  have hMva : ∀ a, M *ᵥ va a = 0 := fun a => by
    apply hM.dotProduct_mulVec_zero_iff.mp
    have hslice : star (va a) ⬝ᵥ (M *ᵥ va a) = star (va a) ⬝ᵥ (dephaseLeft M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, va]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        congr 1
        rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          simp [dephaseLeft]
        · intro a₂ _ ha₂
          exact Finset.sum_eq_zero fun b₂ _ => by simp [dephaseLeft, Ne.symm ha₂]
        · simp
        · intro a₂ _ ha₂
          exact Finset.sum_eq_zero fun b₂ _ => by simp [ha₂]
        · simp
      · intro a₁ _ ha₁
        exact Finset.sum_eq_zero fun b₁ _ => by simp [ha₁]
      · simp
      · intro a₁ _ ha₁
        exact Finset.sum_eq_zero fun b₁ _ => by simp [ha₁]
      · simp
    rw [hslice, hv, dotProduct_zero]
  rw [hvsum]
  have hsum_mv : M *ᵥ (∑ a : α, va a) = ∑ a : α, M *ᵥ va a := by
    ext p; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hsum_mv]
  exact Finset.sum_eq_zero fun a _ => hMva a

/-- Relative entropy to the left-dephased state is the entropy increase `S(dephaseLeft ρ) - S(ρ)`. -/
theorem relEntropy_dephaseLeft (ρ : Density (α × β)) :
    relEntropy ρ.val (dephaseLeft ρ.val)
      = vonNeumannEntropy (dephaseLeftDensity ρ) - vonNeumannEntropy ρ := by
  let A : α → Matrix β β ℂ := fun a => Matrix.of fun b₁ b₂ => ρ.val (a, b₁) (a, b₂)
  have hA : ∀ a, (A a).IsHermitian := fun a => by
    ext b₁ b₂; simpa [A] using congrFun (congrFun ρ.isHermitian.eq (a, b₁)) (a, b₂)
  have hdeph : dephaseLeft ρ.val = blockDiagLeft A := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h : a₁ = a₂ <;> simp [dephaseLeft, blockDiagLeft, A, h]
  have hcross : (ρ.val * matLog (dephaseLeft ρ.val)).trace
      = (dephaseLeft ρ.val * matLog (dephaseLeft ρ.val)).trace := by
    rw [hdeph, matLog_blockDiagLeft hA]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockDiagLeft, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_eq_single a₁, Finset.sum_eq_single a₁]
    · simp [A]
    · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b₂ _ => by simp [ha₂]
    · simp
    · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b₂ _ => by simp [ha₂]
    · simp
  rw [relEntropy, Matrix.mul_sub, Matrix.trace_sub, hcross, vonNeumannEntropy_eq_neg_trace,
    vonNeumannEntropy_eq_neg_trace, Complex.sub_re, neg_sub_neg]
  rfl

/-- `matLog (1 ⊗ₖ N) = 1 ⊗ₖ matLog N` for Hermitian `N`. -/
theorem matLog_one_kronecker {N : Matrix β β ℂ} (hN : N.IsHermitian) :
    matLog ((1 : Matrix α α ℂ) ⊗ₖ N) = (1 : Matrix α α ℂ) ⊗ₖ matLog N := by
  have h1 : (1 : Matrix α α ℂ) ⊗ₖ N = blockDiagLeft (fun _ : α => N) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases h : a₁ = a₂ <;> simp [blockDiagLeft, h]
  rw [h1, matLog_blockDiagLeft (fun _ => hN)]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : a₁ = a₂ <;> simp [blockDiagLeft, h]

/-- Maximum squared overlap of a unitary matrix is strictly positive. -/
theorem maxOverlapSq_pos [Nonempty α] {U : Matrix α α ℂ} (hU : IsUnitary U) :
    0 < maxOverlapSq U := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hrow : ∑ j : α, ‖U a₀ j‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hU.1 a₀) a₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum_le : (1 : ℝ) ≤ (Fintype.card α : ℝ) * maxOverlapSq U := by
    rw [← hrow]
    calc ∑ j : α, ‖U a₀ j‖ ^ 2
        ≤ ∑ _j : α, maxOverlapSq U := Finset.sum_le_sum fun j _ =>
          Finset.le_sup' (fun p : α × α => ‖U p.1 p.2‖ ^ 2) (Finset.mem_univ (a₀, j))
      _ = (Fintype.card α : ℝ) * maxOverlapSq U := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- **Berta–Christandl–Colbeck–Renes–Renner (2010) entropic uncertainty relation with
quantum memory:** for every finite `α, β`, unitary `U`, and bipartite density `ρ : Density (α × β)`,
`-Real.log (maxOverlapSq U) ≤ refBudget U hU ρ = H(X|B) + H(Y|B) - S(A|B)`. -/
theorem berta_uncertainty_lower_bound [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ρ : Density (α × β)) :
    -Real.log (maxOverlapSq U) ≤ refBudget U hU ρ := by
  set ρY : Density (α × β) := conjLeftDensity U hU ρ
  set σY : Density (α × β) := dephaseLeftDensity ρY
  -- Step 1: D(ρY ‖ σY) = S(ρ_YB) - S(ρ_AB)
  have h1 : relEntropy ρY.val σY.val
      = vonNeumannEntropy (measYDensity U hU ρ) - vonNeumannEntropy ρ := by
    rw [show σY.val = dephaseLeft ρY.val from rfl, relEntropy_dephaseLeft,
      vonNeumannEntropy_conjLeftDensity]
    rfl
  -- Step 2: Apply channel Ψ = dephaseLeftₗ ∘ conjMap (Uᴴ ⊗ 1)
  let Ψ : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α × β) (α × β) ℂ :=
    dephaseLeftₗ ∘ₗ conjMap (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
  have hΨ : IsChannel Ψ := by
    refine IsChannel.comp isChannel_dephaseLeftₗ ⟨isCompletelyPositive_conjMap _, fun M => ?_⟩
    rw [trace_conjMap, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU.1, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_mul]
  have hΨρY : Ψ ρY.val = (measXDensity ρ).val := by
    simp only [Ψ, LinearMap.comp_apply, conjMap_apply, dephaseLeftₗ, LinearMap.coe_mk,
      AddHom.coe_mk, ρY, conjLeftDensity, measXDensity, dephaseLeftDensity]
    congr 1
    calc (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * ((U ⊗ₖ (1 : Matrix β β ℂ)) * ρ.val
              * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ) * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))ᴴ
        = ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * (U ⊗ₖ (1 : Matrix β β ℂ))) * ρ.val
              * ((U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
            simp [Matrix.mul_assoc]
      _ = ρ.val := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, hU.2,
              Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  have hdpi : relEntropy (measXDensity ρ).val (Ψ σY.val)
      ≤ vonNeumannEntropy (measYDensity U hU ρ) - vonNeumannEntropy ρ := by
    rw [← hΨρY, ← h1]
    exact Anamnesis.relEntropy_map_le hΨ ρY.posSemidef σY.posSemidef
      (suppLE_dephaseLeft ρY.posSemidef)
  -- Step 3: Loewner bound Ψ σY ≤ c² (I_A ⊗ ρ_B)
  set c2 : ℝ := maxOverlapSq U
  have hc2_pos : 0 < c2 := maxOverlapSq_pos hU
  let target : Matrix (α × β) (α × β) ℂ :=
    ((c2 : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (traceLeftDensity ρ).val))
  have hloewner : (target - Ψ σY.val).PosSemidef := by
    -- Compute Ψ σY entrywise: block-diagonal in α, x-th block is ∑ y, ‖U y x‖² • σ_y
    let σy : α → Matrix β β ℂ := fun y => Matrix.of fun b₁ b₂ => ρY.val (y, b₁) (y, b₂)
    have hσy_psd : ∀ y, (σy y).PosSemidef := fun y => by
      let E : Matrix β (α × β) ℂ := Matrix.of fun b q => if q = (y, b) then 1 else 0
      have hEq : σy y = E * ρY.val * Eᴴ := by
        ext b₁ b₂
        simp only [σy, E, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single (y, b₂)]
        · rw [Finset.sum_eq_single (y, b₁)]
          · simp
          · intro x _ hx; simp [hx]
          · simp
        · intro z _ hz; simp [hz]
        · simp
      rw [hEq]; exact ρY.posSemidef.mul_mul_conjTranspose_same E
    have hsum_σy : ∑ y : α, σy y = (traceLeftDensity ρ).val := by
      ext b₁ b₂
      simp only [Matrix.sum_apply, σy, Matrix.of_apply, traceLeftDensity, traceLeft_apply,
        ρY, conjLeftDensity, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      -- traceLeft ((U ⊗ 1) ρ (U ⊗ 1)ᴴ) = traceLeft ρ
      have hblk : ∀ y, ((U ⊗ₖ (1 : Matrix β β ℂ)) * ρ.val * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)))
          (y, b₁) (y, b₂) = ∑ a₁ : α, ∑ a₂ : α, U y a₁ * ρ.val (a₁, b₁) (a₂, b₂) * star (U y a₂) := fun y => by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
        trans ∑ a₂ : α, (∑ a₁ : α, U y a₁ * ρ.val (a₁, b₁) (a₂, b₂)) * star (U y a₂)
        · refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp only [Matrix.one_apply_eq, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_eq_single b₁]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
          · intro b _ hb; simp [Matrix.one_apply_ne hb]
          · simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_mul]
      simp_rw [hblk]
      rw [Finset.sum_comm]
      trans ∑ a₁ : α, ∑ a₂ : α, (∑ y : α, star (U y a₂) * U y a₁) * ρ.val (a₁, b₁) (a₂, b₂)
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · have h1 := congrFun (congrFun hU.2 a₁) a₁
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          rw [h1, one_mul]
        · intro a₂ _ ha₂
          have h0 := congrFun (congrFun hU.2 a₂) a₁
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply_ne ha₂] at h0
          rw [h0, zero_mul]
        · simp
    have hΨσY : Ψ σY.val = blockDiagLeft (fun x => ∑ y : α, ((‖U y x‖ ^ 2 : ℝ) : ℂ) • σy y) := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      simp only [Ψ, LinearMap.comp_apply, conjMap_apply, dephaseLeftₗ, LinearMap.coe_mk,
        AddHom.coe_mk, dephaseLeft, blockDiagLeft, Matrix.of_apply]
      by_cases hx : x₁ = x₂
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, σY, dephaseLeftDensity, dephaseLeft, Matrix.of_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, σy]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single b₂]
        · simp only [Matrix.one_apply_eq, mul_one]
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single b₁]
            · simp only [Matrix.one_apply_eq, mul_one, Matrix.conjTranspose_apply, ite_true]
              rw [mul_right_comm, Complex.star_def,
                mul_comm (starRingEnd ℂ (U y x₁)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · intro b _ hb; simp [Matrix.one_apply_ne (Ne.symm hb)]
            · simp
          · intro y' _ hy'
            exact Finset.sum_eq_zero fun b _ => by simp [hy']
          · simp
        · intro b _ hb; simp [Matrix.one_apply_ne hb]
        · simp
      · rw [ite_eq_right hx, ite_eq_right hx]
    have hdiff_eq : target - Ψ σY.val
        = ∑ x : α, Matrix.single x x (1 : ℂ) ⊗ₖ
            (∑ y : α, ((c2 - ‖U y x‖ ^ 2 : ℝ) : ℂ) • σy y) := by
      rw [hΨσY]
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      simp only [target, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, blockDiagLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.single_apply]
      by_cases hx : x₁ = x₂
      · subst hx
        rw [ite_eq_left rfl, Matrix.one_apply_eq, one_mul, ← hsum_σy, Matrix.sum_apply,
          Finset.mul_sum]
        conv_rhs =>
          rw [Finset.sum_eq_single x₁
            (fun x _ hx => by simp [hx])
            (fun h => (h (Finset.mem_univ x₁)).elim)]
        rw [ite_eq_left ⟨rfl, rfl⟩, one_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by push_cast; ring
      · rw [ite_eq_right hx, Matrix.one_apply_ne hx, zero_mul, mul_zero, sub_zero]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : ¬ (x = x₁ ∧ x = x₂) := fun ⟨h1, h2⟩ => hx (h1.symm.trans h2)
        simp [hne]
    rw [hdiff_eq]
    refine Finset.sum_induction _ (fun M : Matrix (α × β) (α × β) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun x _ => ?_
    have hsx : (Matrix.single x x (1 : ℂ) : Matrix α α ℂ).PosSemidef := by
      have hd : Matrix.single x x (1 : ℂ) = Matrix.diagonal (fun a : α => if a = x then 1 else 0) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : i = x
          · subst h; simp
          · simp [h, Ne.symm h]
        · simp [Matrix.single_apply, hij]
          intro h1 h2; exact hij (h1.symm.trans h2)
      rw [hd]; exact Matrix.PosSemidef.diagonal fun a => by split_ifs <;> norm_num
    refine hsx.kronecker (Finset.sum_induction _ (fun M : Matrix β β ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun y _ => ?_)
    have hnn : 0 ≤ c2 - ‖U y x‖ ^ 2 := sub_nonneg.mpr
      (Finset.le_sup' (fun p : α × α => ‖U p.1 p.2‖ ^ 2) (Finset.mem_univ (y, x)))
    have hsm : (((c2 - ‖U y x‖ ^ 2 : ℝ) : ℂ) • σy y) = (c2 - ‖U y x‖ ^ 2) • σy y := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact (hσy_psd y).smul hnn
  -- Step 4: Antitonicity D(ρ_XB ‖ target) ≤ D(ρ_XB ‖ Ψ σY)
  have hsupp_Ψ : SuppLE (measXDensity ρ).val (Ψ σY.val) := by
    rw [← hΨρY]
    exact SuppLE.map (fun _ hM => hΨ.cp.posSemidef hM) ρY.posSemidef σY.posSemidef
      (suppLE_dephaseLeft ρY.posSemidef)
  have hmono : relEntropy (measXDensity ρ).val target
      ≤ relEntropy (measXDensity ρ).val (Ψ σY.val) :=
    relEntropy_antitone_right (measXDensity ρ).posSemidef
      (hΨ.posSemidef σY.posSemidef) hloewner hsupp_Ψ
  -- Step 5: Compute D(ρ_XB ‖ c² (1 ⊗ ρ_B)) = -S(ρ_XB) + S(ρ_B) - log c²
  have hsupp_one : SuppLE (measXDensity ρ).val ((1 : Matrix α α ℂ) ⊗ₖ (traceLeftDensity ρ).val) := by
    intro v hv
    have hv' : target *ᵥ v = 0 := by
      simp only [target, Matrix.smul_mulVec, hv, smul_zero]
    have h1 : (Ψ σY.val) *ᵥ v = 0 := by
      apply (hΨ.posSemidef σY.posSemidef).dotProduct_mulVec_zero_iff.mp
      have hge0 : (0 : ℂ) ≤ star v ⬝ᵥ (Ψ σY.val *ᵥ v) :=
        (hΨ.posSemidef σY.posSemidef).dotProduct_mulVec_nonneg v
      have hdiff0 : (0 : ℂ) ≤ star v ⬝ᵥ ((target - Ψ σY.val) *ᵥ v) :=
        hloewner.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub, hv', dotProduct_zero, zero_sub] at hdiff0
      have hle0 : star v ⬝ᵥ (Ψ σY.val *ᵥ v) ≤ 0 := by
        simpa using neg_nonneg.mp hdiff0
      exact le_antisymm hle0 hge0
    exact hsupp_Ψ v h1
  have hprod_psd : ((1 : Matrix α α ℂ) ⊗ₖ (traceLeftDensity ρ).val).PosSemidef :=
    Matrix.PosSemidef.one.kronecker (traceLeftDensity ρ).posSemidef
  have htarget : relEntropy (measXDensity ρ).val target
      = -vonNeumannEntropy (measXDensity ρ) + vonNeumannEntropy (traceLeftDensity ρ)
        - Real.log c2 := by
    rw [relEntropy_smul_right (measXDensity ρ).posSemidef hprod_psd hsupp_one hc2_pos,
      (measXDensity ρ).trace_eq_one, Complex.one_re, one_mul, relEntropy, Matrix.mul_sub,
      Matrix.trace_sub, Complex.sub_re, matLog_one_kronecker (traceLeftDensity ρ).isHermitian]
    have htr1 : ((measXDensity ρ).val * matLog (measXDensity ρ).val).trace.re
        = -vonNeumannEntropy (measXDensity ρ) := by
      rw [vonNeumannEntropy_eq_neg_trace, neg_neg]
    have htr2 : ((measXDensity ρ).val * ((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)).trace.re
        = -vonNeumannEntropy (traceLeftDensity ρ) := by
      have heq : ((measXDensity ρ).val * ((1 : Matrix α α ℂ) ⊗ₖ matLog (traceLeftDensity ρ).val)).trace
          = ((traceLeftDensity ρ).val * matLog (traceLeftDensity ρ).val).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, measXDensity, dephaseLeftDensity, dephaseLeft, Matrix.of_apply,
          traceLeftDensity, traceLeft_apply]
        have hrow : ∀ a₁ b₁,
            (∑ a₂ : α, ∑ b₂ : β,
              (if a₁ = a₂ then ρ.val (a₁, b₁) (a₂, b₂) else 0)
                * ((1 : Matrix α α ℂ) a₂ a₁ * matLog (traceLeft ρ.val) b₂ b₁))
            = ∑ b₂ : β, ρ.val (a₁, b₁) (a₁, b₂) * matLog (traceLeft ρ.val) b₂ b₁ := fun a₁ b₁ => by
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₂ _ ha₂; exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha₂]
          · simp
        simp_rw [hrow]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_mul]
      rw [heq, vonNeumannEntropy_eq_neg_trace, neg_neg]
    rw [htr1, htr2]
    ring
  rw [refBudget]
  linarith

/-- **Mixed-state Maassen–Uffink uncertainty bound:**
for every finite nonempty `α`, unitary `U`, and mixed state `σ : Density α`,
`-Real.log (maxOverlapSq U) ≤ noRefBudget U hU σ`. -/
theorem mixed_maassen_uffink [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) (σ : Density α) :
    -Real.log (maxOverlapSq U) ≤ noRefBudget U hU σ := by
  have h := berta_uncertainty_lower_bound U hU (tensorDensity σ (Density.uniform Unit))
  rwa [refBudget_tensorDensity] at h

theorem bddBelow_noRefBudget [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) :
    BddBelow (Set.range (noRefBudget U hU)) :=
  ⟨-Real.log (maxOverlapSq U), by rintro _ ⟨σ, rfl⟩; exact mixed_maassen_uffink U hU σ⟩

theorem bddBelow_refBudget [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) :
    BddBelow (Set.range (refBudget (β := β) U hU)) :=
  ⟨-Real.log (maxOverlapSq U), by rintro _ ⟨ρ, rfl⟩; exact berta_uncertainty_lower_bound U hU ρ⟩

theorem neg_log_maxOverlapSq_le_unassistedPrice [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) :
    -Real.log (maxOverlapSq U) ≤ unassistedPrice U hU :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨σ, rfl⟩; exact mixed_maassen_uffink U hU σ)

theorem neg_log_maxOverlapSq_le_assistedPrice [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) :
    -Real.log (maxOverlapSq U) ≤ assistedPrice U hU β :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨ρ, rfl⟩; exact berta_uncertainty_lower_bound U hU ρ)

theorem unassistedPrice_le_noRefBudget [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (σ : Density α) : unassistedPrice U hU ≤ noRefBudget U hU σ :=
  csInf_le (bddBelow_noRefBudget U hU) ⟨σ, rfl⟩

theorem assistedPrice_le_refBudget [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ρ : Density (α × β)) : assistedPrice U hU β ≤ refBudget U hU ρ :=
  csInf_le (bddBelow_refBudget U hU) ⟨ρ, rfl⟩

theorem assistedPrice_le_unassistedPrice [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) :
    assistedPrice U hU β ≤ unassistedPrice U hU :=
  le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨σ, rfl⟩
    rw [← refBudget_tensorDensity U hU σ (Density.uniform β)]
    exact assistedPrice_le_refBudget U hU _)

/-- A 1-dimensional reference (`β = Unit`) gives exact equality `assistedPrice U Unit = unassistedPrice U`. -/
theorem assistedPrice_unit_eq_unassistedPrice [Nonempty α] (U : Matrix α α ℂ) (hU : IsUnitary U) :
    assistedPrice U hU Unit = unassistedPrice U hU := by
  refine le_antisymm (assistedPrice_le_unassistedPrice U hU) ?_
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨ρ, rfl⟩
  have htr : ρ = tensorDensity (traceRightDensity ρ) (Density.uniform Unit) := by
    apply Density.ext
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    cases u₁; cases u₂
    simp [tensorDensity, traceRightDensity, traceRight_apply, Density.uniform]
  rw [htr, refBudget_tensorDensity]
  exact unassistedPrice_le_noRefBudget U hU _

private theorem vonNeumannEntropy_of_reindex_fromBlocks_zero
    {γ ι κ : Type} [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (e : γ ≃ ι ⊕ κ) (σ : Density ι) (τ : Density γ)
    (hre : Matrix.reindex e e τ.val = Matrix.fromBlocks σ.val 0 0 0) :
    vonNeumannEntropy τ = vonNeumannEntropy σ := by
  have hchar : τ.val.charpoly = σ.val.charpoly * Polynomial.X ^ Fintype.card κ := by
    rw [← Matrix.charpoly_reindex e, hre, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero]
  have hroots : τ.val.charpoly.roots
      = σ.val.charpoly.roots + Multiset.replicate (Fintype.card κ) (0 : ℂ) := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero σ.val.charpoly_monic.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_pow, Polynomial.roots_X]
    simp [Multiset.nsmul_singleton]
  have heig : Multiset.map (RCLike.ofReal (K := ℂ) ∘ τ.isHermitian.eigenvalues)
      (Finset.univ : Finset γ).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ σ.isHermitian.eigenvalues)
          (Finset.univ : Finset ι).val + Multiset.replicate (Fintype.card κ) (0 : ℂ) := by
    rw [← τ.isHermitian.roots_charpoly_eq_eigenvalues, ← σ.isHermitian.roots_charpoly_eq_eigenvalues,
      hroots]
  have hmap := congrArg (Multiset.sum ∘ Multiset.map (fun w : ℂ => Real.negMulLog w.re)) heig
  simp only [Function.comp_apply, Multiset.map_map, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.sum_replicate, Complex.zero_re, Real.negMulLog_zero,
    smul_zero, add_zero] at hmap
  rw [vonNeumannEntropy, vonNeumannEntropy]
  have hfn1 : ∀ i : γ, Real.negMulLog (τ.isHermitian.eigenvalues i)
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ τ.isHermitian.eigenvalues)) i :=
    fun _ => by simp
  have hfn2 : ∀ i : ι, Real.negMulLog (σ.isHermitian.eigenvalues i)
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ σ.isHermitian.eigenvalues)) i :=
    fun _ => by simp
  simp_rw [hfn1, hfn2]
  exact hmap

/-- **Reference-size monotonicity:** if `f : β₁ → β₂` is injective (so `|β₁| ≤ |β₂|`), then
every `β₁`-assisted state embeds isometrically into `β₂` with identical `refBudget`, hence
`assistedPrice U β₂ ≤ assistedPrice U β₁`. -/
theorem assistedPrice_le_of_injective [Nonempty α]
    {β₁ β₂ : Type} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂] [Nonempty β₁]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (f : β₁ → β₂) (hf : Function.Injective f) :
    assistedPrice U hU β₂ ≤ assistedPrice U hU β₁ := by
  classical
  let eRange : Set.range f ≃ β₁ := (Equiv.ofInjective f hf).symm
  let e : β₂ ≃ β₁ ⊕ {b : β₂ // b ∉ Set.range f} :=
    (Equiv.sumCompl (· ∈ Set.range f)).symm.trans (Equiv.sumCongr eRange (Equiv.refl _))
  have he_f : ∀ b₁ : β₁, e (f b₁) = Sum.inl b₁ := fun b₁ => by
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self b₁),
      Sum.map_inl, eRange]
    exact congrArg Sum.inl ((Equiv.ofInjective f hf).symm_apply_apply b₁)
  have he_symm_inl : ∀ b₁ : β₁, e.symm (Sum.inl b₁) = f b₁ := fun b₁ => by
    apply e.injective; rw [e.apply_symm_apply, he_f]
  have he_symm_inr : ∀ c : {b : β₂ // b ∉ Set.range f}, e.symm (Sum.inr c) = c.1 := fun c => by
    simp [e]
  let eAB : (α × β₂) ≃ (α × β₁) ⊕ (α × {b : β₂ // b ∉ Set.range f}) :=
    (Equiv.prodCongr (Equiv.refl α) e).trans (Equiv.prodSumDistrib α β₁ _)
  let E : Matrix (α × β₂) (α × β₁) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 ∧ f q.2 = p.2 then 1 else 0
  have hEhE : Eᴴ * E = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single (f b₁)]
      · by_cases h : (a₁, b₁) = (a₂, b₂)
        · cases h; simp
        · rw [ite_eq_right h]
          have hne : ¬ (a₁ = a₂ ∧ f b₂ = f b₁) := fun ⟨ha, hb⟩ => h (Prod.ext ha (hf hb).symm)
          simp [hne]
      · intro b₂' _ hb₂'; simp [Ne.symm hb₂']
      · simp
    · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [ha']
    · simp
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨ρ, rfl⟩
  let ρ' : Density (α × β₂) :=
    { val := E * ρ.val * Eᴴ
      posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same E
      trace_eq_one := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hEhE, Matrix.one_mul, ρ.trace_eq_one] }
  have hval_entry : ∀ (p q : α × β₂),
      ρ'.val p q =
        match e p.2, e q.2 with
        | Sum.inl b₁, Sum.inl b₂ => ρ.val (p.1, b₁) (q.1, b₂)
        | _, _ => 0 := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    have hE_mul : ∀ M : Matrix (α × β₁) (α × β₁) ℂ,
        (E * M * Eᴴ) (a₁, b₁) (a₂, b₂) =
          match e b₁, e b₂ with
          | Sum.inl c₁, Sum.inl c₂ => M (a₁, c₁) (a₂, c₂)
          | _, _ => 0 := fun M => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.of_apply,
        Fintype.sum_prod_type]
      cases hb1 : e b₁ with
      | inl c₁ =>
        have hfb1 : f c₁ = b₁ := by rw [← he_symm_inl c₁, ← hb1, e.symm_apply_apply]
        cases hb2 : e b₂ with
        | inl c₂ =>
          have hfb2 : f c₂ = b₂ := by rw [← he_symm_inl c₂, ← hb2, e.symm_apply_apply]
          rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single c₂]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single c₁]
                · simp [hfb1, hfb2]
                · intro x _ hx; simp [show f x ≠ b₁ from fun h => hx (hf (h.trans hfb1.symm))]
                · simp
              · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
              · simp
            · intro x _ hx; simp [show f x ≠ b₂ from fun h => hx (hf (h.trans hfb2.symm))]
            · simp
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · simp
        | inr c₂ =>
          have hnb2 : b₂ ∉ Set.range f := by
            have : b₂ = c₂.1 := by rw [← he_symm_inr c₂, ← hb2, e.symm_apply_apply]
            exact this ▸ c₂.2
          exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            simp [show f y ≠ b₂ from fun h => hnb2 ⟨y, h⟩]
      | inr c₁ =>
        have hnb1 : b₁ ∉ Set.range f := by
          have : b₁ = c₁.1 := by rw [← he_symm_inr c₁, ← hb1, e.symm_apply_apply]
          exact this ▸ c₁.2
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
          mul_eq_zero_of_left (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
            simp [show f v ≠ b₁ from fun h => hnb1 ⟨v, h⟩]) _
    exact hE_mul ρ.val
  have hre_ρ : Matrix.reindex eAB eAB ρ'.val = Matrix.fromBlocks ρ.val 0 0 0 := by
    ext s t; cases s <;> cases t <;> simp [eAB, hval_entry]
  have hre_X : Matrix.reindex eAB eAB (measXDensity ρ').val
      = Matrix.fromBlocks (measXDensity ρ).val 0 0 0 := by
    ext s t
    cases s <;> cases t <;>
      simp [eAB, measXDensity, dephaseLeftDensity, dephaseLeft, hval_entry]
  have hre_Y : Matrix.reindex eAB eAB (measYDensity U hU ρ').val
      = Matrix.fromBlocks (measYDensity U hU ρ).val 0 0 0 := by
    ext s t
    have hconj : ∀ (p q : α × β₂),
        (conjLeftDensity U hU ρ').val p q =
          match e p.2, e q.2 with
          | Sum.inl b₁, Sum.inl b₂ => (conjLeftDensity U hU ρ).val (p.1, b₁) (q.1, b₂)
          | _, _ => 0 := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
      simp only [conjLeftDensity, Matrix.mul_apply, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      have h1 : ∀ a₃,
          (∑ b₃ : β₂, (∑ a₄ : α, ∑ b₄ : β₂,
              (U a₁ a₄ * (1 : Matrix β₂ β₂ ℂ) b₁ b₄) * ρ'.val (a₄, b₄) (a₃, b₃)) *
            (Uᴴ a₃ a₂ * (1 : Matrix β₂ β₂ ℂ) b₃ b₂))
          = (∑ a₄ : α, U a₁ a₄ * ρ'.val (a₄, b₁) (a₃, b₂)) * Uᴴ a₃ a₂ := fun a₃ => by
        rw [Finset.sum_eq_single b₂]
        · simp only [Matrix.one_apply_eq, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun a₄ _ => ?_
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₄ _ hb₄; simp [Matrix.one_apply_ne (Ne.symm hb₄)]
          · simp
        · intro b₃ _ hb₃; simp [Matrix.one_apply_ne hb₃]
        · simp
      simp_rw [h1, hval_entry]
      cases hb1 : e b₁ with
      | inl c₁ =>
        cases hb2 : e b₂ with
        | inl c₂ =>
          have h2 : ∀ a₃,
              (∑ b₃ : β₁, (∑ a₄ : α, ∑ b₄ : β₁,
                  (U a₁ a₄ * (1 : Matrix β₁ β₁ ℂ) c₁ b₄) * ρ.val (a₄, b₄) (a₃, b₃)) *
                (Uᴴ a₃ a₂ * (1 : Matrix β₁ β₁ ℂ) b₃ c₂))
              = (∑ a₄ : α, U a₁ a₄ * ρ.val (a₄, c₁) (a₃, c₂)) * Uᴴ a₃ a₂ := fun a₃ => by
            rw [Finset.sum_eq_single c₂]
            · simp only [Matrix.one_apply_eq, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun a₄ _ => ?_
              rw [Finset.sum_eq_single c₁]
              · simp
              · intro b₄ _ hb₄; simp [Matrix.one_apply_ne (Ne.symm hb₄)]
              · simp
            · intro b₃ _ hb₃; simp [Matrix.one_apply_ne hb₃]
            · simp
          simp_rw [h2]
        | inr c₂ => simp
      | inr c₁ => simp
    cases s <;> cases t <;>
      simp [eAB, measYDensity, dephaseLeftDensity, dephaseLeft, hconj]
  have hre_B : Matrix.reindex e e (traceLeftDensity ρ').val
      = Matrix.fromBlocks (traceLeftDensity ρ).val 0 0 0 := by
    ext s t
    cases s <;> cases t <;>
      simp [traceLeftDensity, traceLeft_apply, hval_entry]
  have hbudget : refBudget U hU ρ' = refBudget U hU ρ := by
    rw [refBudget, refBudget,
      vonNeumannEntropy_of_reindex_fromBlocks_zero eAB ρ ρ' hre_ρ,
      vonNeumannEntropy_of_reindex_fromBlocks_zero eAB (measXDensity ρ) (measXDensity ρ') hre_X,
      vonNeumannEntropy_of_reindex_fromBlocks_zero eAB (measYDensity U hU ρ) (measYDensity U hU ρ') hre_Y,
      vonNeumannEntropy_of_reindex_fromBlocks_zero e (traceLeftDensity ρ) (traceLeftDensity ρ') hre_B]
  rw [← hbudget]
  exact assistedPrice_le_refBudget U hU ρ'

/-- **No classical reference in any basis can beat the unassisted optimum `unassistedPrice U`.** -/
theorem unassistedPrice_le_refBudget_basisClassicalBState [Nonempty α]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (V : Matrix β β ℂ) (hV : IsUnitary V)
    (p : Anamnesis.Dist β) (σ : β → Density α) :
    unassistedPrice U hU ≤ refBudget U hU (basisClassicalBState V hV p σ) := by
  rw [refBudget_basisClassicalBState]
  calc unassistedPrice U hU
      = (∑ b : β, p.val b) * unassistedPrice U hU := by rw [p.sum_eq_one, one_mul]
    _ = ∑ b : β, p.val b * unassistedPrice U hU := Finset.sum_mul _ _ _
    _ ≤ ∑ b : β, p.val b * noRefBudget U hU (σ b) :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (unassistedPrice_le_noRefBudget U hU (σ b)) (p.nonneg b)

/-- Pinching the `B` register of ANY bipartite state `ρ` onto ANY commutative algebra
`V · Diag · Vᴴ` yields a budget `≥ unassistedPrice U`. -/
theorem unassistedPrice_le_refBudget_dephaseRight [Nonempty α]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (V : Matrix β β ℂ) (hV : IsUnitary V)
    (ρ : Density (α × β)) :
    unassistedPrice U hU ≤ refBudget U hU (dephaseRightDensity V hV ρ) := by
  obtain ⟨p, σ, hEq⟩ := dephaseRightDensity_eq_basisClassicalBState V hV ρ
  rw [hEq]
  exact unassistedPrice_le_refBudget_basisClassicalBState U hU V hV p σ

end Berta

/-! ### Zero-Saving Bell Control (`hadamardU` + `bellPhiPlus`) -/

section BellControl

theorem maxOverlapSq_hadamardU : maxOverlapSq hadamardU = (2 : ℝ)⁻¹ := by
  have hnorm : ∀ p : Fin 2 × Fin 2, ‖hadamardU p.1 p.2‖ ^ 2 = (2 : ℝ)⁻¹ := fun ⟨i, j⟩ => by
    fin_cases i <;> fin_cases j <;> simp [hadamardU]
  rw [maxOverlapSq]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun p _ => (hnorm p).le
  · have hle := Finset.le_sup' (f := fun p : Fin 2 × Fin 2 => ‖hadamardU p.1 p.2‖ ^ 2)
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
    exact (hnorm (0, 0)).symm.le.trans hle

theorem vonNeumannEntropy_uniform {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] :
    vonNeumannEntropy (Density.uniform α) = Real.log (Fintype.card α) := by
  have hdeph : dephased (Density.uniform α) = Density.uniform α := by
    apply Density.ext; ext i j
    by_cases h : i = j <;> simp [dephased, dephase_apply, Density.uniform, h]
  rw [← hdeph, vonNeumannEntropy_dephased]
  have hdiag : ∀ x : α, ((Density.uniform α).val x x).re = (Fintype.card α : ℝ)⁻¹ := fun x => by
    change (((Fintype.card α : ℂ)⁻¹ * (1 : Matrix α α ℂ) x x)).re = _
    rw [Matrix.one_apply_eq, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.ofReal_re]
  simp_rw [hdiag, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ hcard, one_mul]

/-- The maximally mixed qubit attains `noRefBudget hadamardU (I/2) = log 2`. -/
theorem noRefBudget_hadamardU_uniform :
    noRefBudget hadamardU hadamardU_isUnitary (Density.uniform (Fin 2)) = Real.log 2 := by
  have hconj : conjDensity hadamardU hadamardU_isUnitary (Density.uniform (Fin 2))
      = Density.uniform (Fin 2) := by
    apply Density.ext
    simp [conjDensity, Density.uniform, hadamardU_isUnitary.1]
  have hdeph : dephased (Density.uniform (Fin 2)) = Density.uniform (Fin 2) := by
    apply Density.ext; ext i j
    by_cases h : i = j <;> simp [dephased, dephase_apply, Density.uniform, h]
  rw [noRefBudget, hconj, hdeph, vonNeumannEntropy_uniform]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- The Bell pair `|Φ⁺⟩⟨Φ⁺|` pays **exactly `log 2`** on `hadamardU`, saving zero against
the optimized unassisted price `P(hadamardU) = log 2`. -/
theorem refBudget_hadamardU_bellPhiPlus :
    refBudget hadamardU hadamardU_isUnitary bellPhiPlus = Real.log 2 := by
  have hpure : IsPure bellPhiPlus := isPure_ofVector _ _
  have hS_AB : vonNeumannEntropy bellPhiPlus = 0 := vonNeumannEntropy_of_isPure _ hpure
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hB : traceLeftDensity bellPhiPlus = Density.uniform (Fin 2) := by
    apply Density.ext; ext b₁ b₂
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [traceLeftDensity, traceLeft_apply, bellPhiPlus, bellPhiPlusVec, Density.uniform,
        Matrix.vecMulVec_apply] <;>
      linear_combination hsq
  have hS_B : vonNeumannEntropy (traceLeftDensity bellPhiPlus) = Real.log 2 := by
    rw [hB, vonNeumannEntropy_uniform]; simp
  let dBell : Anamnesis.Dist (Fin 2 × Fin 2) :=
    ⟨fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (2 : ℝ)⁻¹ else 0,
     fun p => by split_ifs <;> norm_num,
     by simp [Fintype.sum_prod_type]⟩
  have hX_diag : measXDensity bellPhiPlus = diagonalEmbed dBell := by
    apply Density.ext; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [measXDensity, dephaseLeftDensity, dephaseLeft, bellPhiPlus, bellPhiPlusVec,
        diagonalEmbed, dBell, Matrix.vecMulVec_apply] <;>
      linear_combination hsq
  have hS_X : vonNeumannEntropy (measXDensity bellPhiPlus) = Real.log 2 := by
    rw [hX_diag]
    have hdeph : dephased (diagonalEmbed dBell) = diagonalEmbed dBell := by
      apply Density.ext; ext p q; by_cases h : p = q <;> simp [dephased, dephase_apply, h]
    rw [← hdeph, vonNeumannEntropy_dephased]
    simp [dBell, Fintype.sum_prod_type, Real.negMulLog, Real.log_inv]
  have hY_eq : measYDensity hadamardU hadamardU_isUnitary bellPhiPlus
      = conjRightDensity hadamardU hadamardU_isUnitary (measXDensity bellPhiPlus) := by
    apply Density.ext; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [measYDensity, measXDensity, dephaseLeftDensity, dephaseLeft, conjLeftDensity,
        conjRightDensity, bellPhiPlus, bellPhiPlusVec, hadamardU, Matrix.vecMulVec_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hS_Y : vonNeumannEntropy (measYDensity hadamardU hadamardU_isUnitary bellPhiPlus) = Real.log 2 := by
    rw [hY_eq, vonNeumannEntropy_conjRightDensity, hS_X]
  rw [refBudget, hS_X, hS_Y, hS_B, hS_AB]
  ring

theorem unassistedPrice_hadamardU : unassistedPrice hadamardU hadamardU_isUnitary = Real.log 2 := by
  refine le_antisymm ?_ ?_
  · rw [← noRefBudget_hadamardU_uniform]
    exact unassistedPrice_le_noRefBudget hadamardU hadamardU_isUnitary _
  · have h := neg_log_maxOverlapSq_le_unassistedPrice hadamardU hadamardU_isUnitary
    rwa [maxOverlapSq_hadamardU, Real.log_inv, neg_neg] at h

theorem assistedPrice_hadamardU (β : Type) [Fintype β] [DecidableEq β] [Nonempty β] :
    assistedPrice hadamardU hadamardU_isUnitary β = Real.log 2 := by
  refine le_antisymm ?_ ?_
  · exact le_trans (assistedPrice_le_unassistedPrice hadamardU hadamardU_isUnitary)
      unassistedPrice_hadamardU.le
  · have h := neg_log_maxOverlapSq_le_assistedPrice (β := β) hadamardU hadamardU_isUnitary
    rwa [maxOverlapSq_hadamardU, Real.log_inv, neg_neg] at h

end BellControl

/-! ### Operational Reference-Subalgebra Hierarchy on `refAccessFace` -/

section RefFaceTheorems

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Stationary `refAccessSystem` transcripts are tick-independent expectations `Tr(ρ (O_A ⊗ O_B))`. -/
theorem refAccess_faceEquiv_iff (𝒜 : Set (Matrix β β ℂ)) (ρ₁ ρ₂ : Density (α × β)) :
    FaceEquiv (RefAlgebraProtocols (α := α) 𝒜) (refAccessSystem ρ₁) (refAccessSystem ρ₂)
      ↔ ∀ (O_A : Matrix α α ℂ) (O_B : Matrix β β ℂ), O_B ∈ 𝒜 →
          (ρ₁.val * (O_A ⊗ₖ O_B)).trace = (ρ₂.val * (O_A ⊗ₖ O_B)).trace := by
  constructor
  · intro h O_A O_B hOB
    let P : Protocol (refAccessFace α β) Unit := ⟨(), fun _ => (O_A, O_B), fun _ _ => ()⟩
    have hP : RefAlgebraProtocols (α := α) 𝒜 Unit P := fun _ => hOB
    exact congrArg Prod.snd (h Unit P hP 0)
  · intro h M P hP n
    have hrun : ∀ k, (run P (refAccessSystem ρ₁) k).1 = (run P (refAccessSystem ρ₂) k).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep : (run P (refAccessSystem ρ₁) (k + 1)).1
            = P.update (run P (refAccessSystem ρ₁) k).1
                (ρ₁.val * ((P.query (run P (refAccessSystem ρ₁) k).1).1
                  ⊗ₖ (P.query (run P (refAccessSystem ρ₁) k).1).2)).trace := rfl
        have hstep2 : (run P (refAccessSystem ρ₂) (k + 1)).1
            = P.update (run P (refAccessSystem ρ₂) k).1
                (ρ₂.val * ((P.query (run P (refAccessSystem ρ₂) k).1).1
                  ⊗ₖ (P.query (run P (refAccessSystem ρ₂) k).1).2)).trace := rfl
        rw [hstep, hstep2, ih]
        congr 1
        exact h _ _ (hP _)
    have ht1 : transcript P (refAccessSystem ρ₁) n
        = (P.query (run P (refAccessSystem ρ₁) n).1,
           (ρ₁.val * ((P.query (run P (refAccessSystem ρ₁) n).1).1
             ⊗ₖ (P.query (run P (refAccessSystem ρ₁) n).1).2)).trace) := rfl
    have ht2 : transcript P (refAccessSystem ρ₂) n
        = (P.query (run P (refAccessSystem ρ₂) n).1,
           (ρ₂.val * ((P.query (run P (refAccessSystem ρ₂) n).1).1
             ⊗ₖ (P.query (run P (refAccessSystem ρ₂) n).1).2)).trace) := rfl
    rw [ht1, ht2, hrun n]
    exact Prod.ext rfl (h _ _ (hP _))

/-- Under the trivial reference subalgebra `ℂ · I_B`, `FaceEquiv` characterizes exact
equality of the `A`-marginal `traceRightDensity ρ`. -/
theorem refAccess_trivial_faceEquiv_iff (ρ₁ ρ₂ : Density (α × β)) :
    FaceEquiv (RefAlgebraProtocols (α := α) (trivialRefAlg β))
      (refAccessSystem ρ₁) (refAccessSystem ρ₂)
      ↔ traceRightDensity ρ₁ = traceRightDensity ρ₂ := by
  rw [refAccess_faceEquiv_iff]
  have htr : ∀ (ρ : Density (α × β)) (O_A : Matrix α α ℂ),
      (ρ.val * (O_A ⊗ₖ (1 : Matrix β β ℂ))).trace = ((traceRightDensity ρ).val * O_A).trace :=
    fun ρ O_A => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, traceRightDensity, traceRight_apply]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Matrix.one_apply_ne hb']
      · simp
  constructor
  · intro h
    apply Density.ext; ext a₁ a₂
    have h1 := h (Matrix.single a₂ a₁ (1 : ℂ)) (1 : Matrix β β ℂ) ⟨1, by simp⟩
    rw [htr, htr] at h1
    have hpick : ∀ M : Matrix α α ℂ, (M * Matrix.single a₂ a₁ (1 : ℂ)).trace = M a₁ a₂ := fun M => by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Matrix.mul_apply, Finset.sum_eq_single a₂]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro k _ hk
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · simp
    rwa [hpick, hpick] at h1
  · intro h O_A O_B hOB
    obtain ⟨c, rfl⟩ := hOB
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      htr, htr, h]

/-- Under a commutative (classical) reference subalgebra `diagRefAlg V = V · Diag(β) · Vᴴ`,
`FaceEquiv` characterizes exact equality of the `B`-dephased states `dephaseRightDensity V ρ`. -/
theorem refAccess_diag_faceEquiv_iff (V : Matrix β β ℂ) (hV : IsUnitary V)
    (ρ₁ ρ₂ : Density (α × β)) :
    FaceEquiv (RefAlgebraProtocols (α := α) (diagRefAlg V))
      (refAccessSystem ρ₁) (refAccessSystem ρ₂)
      ↔ dephaseRightDensity V hV ρ₁ = dephaseRightDensity V hV ρ₂ := by
  rw [refAccess_faceEquiv_iff]
  have htr : ∀ (ρ : Density (α × β)) (O_A : Matrix α α ℂ) (d : β → ℂ),
      (ρ.val * (O_A ⊗ₖ (V * Matrix.diagonal d * Vᴴ))).trace
      = ((dephaseRightDensity V hV ρ).val * (O_A ⊗ₖ (V * Matrix.diagonal d * Vᴴ))).trace := by
    intro ρ O_A d
    let W : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ V
    have hW : IsUnitary W := isUnitary_kronecker isUnitary_one hV
    have h1 : O_A ⊗ₖ (V * Matrix.diagonal d * Vᴴ) = W * (O_A ⊗ₖ Matrix.diagonal d) * Wᴴ := by
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hcyc : ∀ M : Matrix (α × β) (α × β) ℂ,
        (M * (W * (O_A ⊗ₖ Matrix.diagonal d) * Wᴴ)).trace
        = ((Wᴴ * M * W) * (O_A ⊗ₖ Matrix.diagonal d)).trace := fun M => by
      calc (M * (W * (O_A ⊗ₖ Matrix.diagonal d) * Wᴴ)).trace
          = (Wᴴ * (M * (W * (O_A ⊗ₖ Matrix.diagonal d)))).trace := by
            rw [← Matrix.mul_assoc M, Matrix.trace_mul_comm]
        _ = ((Wᴴ * M * W) * (O_A ⊗ₖ Matrix.diagonal d)).trace := by simp [Matrix.mul_assoc]
    rw [h1, hcyc, hcyc]
    have hD : Wᴴ * (dephaseRightDensity V hV ρ).val * W = dephaseRight (Wᴴ * ρ.val * W) := by
      have hWstar : Wᴴ = (1 : Matrix α α ℂ) ⊗ₖ Vᴴ := by
        simp [W, Matrix.conjTranspose_kronecker]
      have houter : (dephaseRightDensity V hV ρ).val = W * dephaseRight (Wᴴ * ρ.val * W) * Wᴴ := by
        simp only [dephaseRightDensity, conjRightDensity, dephaseRightStdDensity]
        rw [← hWstar, Matrix.conjTranspose_conjTranspose]
      rw [houter]
      calc Wᴴ * (W * dephaseRight (Wᴴ * ρ.val * W) * Wᴴ) * W
          = (Wᴴ * W) * dephaseRight (Wᴴ * ρ.val * W) * (Wᴴ * W) := by simp [Matrix.mul_assoc]
        _ = dephaseRight (Wᴴ * ρ.val * W) := by rw [hW.2, Matrix.one_mul, Matrix.mul_one]
    rw [hD]
    -- Trace against (O_A ⊗ diag d) depends only on the right-diagonal blocks
    set N := Wᴴ * ρ.val * W
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, dephaseRight, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single b₁, Finset.sum_eq_single b₁]
    · simp
    · intro b₂ _ hb₂; simp [Matrix.diagonal_apply_ne _ hb₂]
    · simp
    · intro b₂ _ hb₂; simp [Matrix.diagonal_apply_ne _ hb₂]
    · simp
  constructor
  · intro h
    let W : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ V
    have hW : IsUnitary W := isUnitary_kronecker isUnitary_one hV
    have hWstar : Wᴴ = (1 : Matrix α α ℂ) ⊗ₖ Vᴴ := by
      simp [W, Matrix.conjTranspose_kronecker]
    have hinner : dephaseRight (Wᴴ * ρ₁.val * W) = dephaseRight (Wᴴ * ρ₂.val * W) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [dephaseRight, Matrix.of_apply, ite_true]
        let d : β → ℂ := fun b => if b = b₁ then 1 else 0
        have htr_eq := h (Matrix.single a₂ a₁ (1 : ℂ)) (V * Matrix.diagonal d * Vᴴ) ⟨d, rfl⟩
        have h1 : Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ (V * Matrix.diagonal d * Vᴴ)
            = W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.diagonal d) * Wᴴ := by
          simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        have hpick : ∀ M : Matrix (α × β) (α × β) ℂ,
            (M * (W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.diagonal d) * Wᴴ)).trace
            = (Wᴴ * M * W) (a₁, b₁) (a₂, b₁) := fun M => by
          have hc : (M * (W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.diagonal d) * Wᴴ)).trace
              = ((Wᴴ * M * W) * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.diagonal d)).trace := by
            calc (M * (W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.diagonal d) * Wᴴ)).trace
                = (Wᴴ * (M * (W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.diagonal d)))).trace := by
                  rw [← Matrix.mul_assoc M, Matrix.trace_mul_comm]
              _ = _ := by simp [Matrix.mul_assoc]
          rw [hc]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            Matrix.kroneckerMap_apply]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single a₂]
              · rw [Finset.sum_eq_single b₁]
                · simp [d]
                · intro b _ hb; simp [d, hb]
                · simp
              · intro a _ ha
                exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
              · simp
            · intro b _ hb
              exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b' _ => by
                by_cases hbb : b' = b
                · subst hbb; simp [d, hb]
                · simp [Matrix.diagonal_apply_ne _ hbb]
            · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a' _ =>
              Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha]
          · simp
        rw [h1, hpick, hpick] at htr_eq
        exact htr_eq
      · simp [dephaseRight, hb]
    have houter : ∀ ρ : Density (α × β),
        (dephaseRightDensity V hV ρ).val = W * dephaseRight (Wᴴ * ρ.val * W) * Wᴴ := fun ρ => by
      simp only [dephaseRightDensity, conjRightDensity, dephaseRightStdDensity]
      rw [← hWstar, Matrix.conjTranspose_conjTranspose]
    apply Density.ext
    rw [houter ρ₁, houter ρ₂, hinner]
  · intro h O_A O_B hOB
    obtain ⟨d, rfl⟩ := hOB
    rw [htr ρ₁, htr ρ₂, h]

/-- Under the full noncommuting reference algebra `M_B`, `FaceEquiv` determines the entire
joint density operator `ρ : Density (α × β)`. -/
theorem refAccess_full_faceEquiv_iff (ρ₁ ρ₂ : Density (α × β)) :
    FaceEquiv (RefAlgebraProtocols (α := α) (fullRefAlg β))
      (refAccessSystem ρ₁) (refAccessSystem ρ₂)
      ↔ ρ₁ = ρ₂ := by
  rw [refAccess_faceEquiv_iff]
  constructor
  · intro h
    apply Density.ext; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have h1 := h (Matrix.single a₂ a₁ (1 : ℂ)) (Matrix.single b₂ b₁ (1 : ℂ)) trivial
    have hpick : ∀ M : Matrix (α × β) (α × β) ℂ,
        (M * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single b₂ b₁ (1 : ℂ))).trace
        = M (a₁, b₁) (a₂, b₂) := fun M => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single b₂]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
          · simp
        · intro b _ hb
          exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a' _ =>
          Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha]
      · simp
    rwa [hpick, hpick] at h1
  · rintro rfl _ _ _; rfl

/-- Under any commutative reference algebra `diagRefAlg V`, every state `ρ` is operationally
indistinguishable from its classical-`B` dephased shadow `dephaseRightDensity V hV ρ`. -/
theorem refAccess_diag_equiv_dephaseRight (V : Matrix β β ℂ) (hV : IsUnitary V)
    (ρ : Density (α × β)) :
    FaceEquiv (RefAlgebraProtocols (α := α) (diagRefAlg V))
      (refAccessSystem ρ) (refAccessSystem (dephaseRightDensity V hV ρ)) := by
  rw [refAccess_diag_faceEquiv_iff V hV]
  apply Density.ext
  let W : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ V
  have hW : IsUnitary W := isUnitary_kronecker isUnitary_one hV
  have hWstar : Wᴴ = (1 : Matrix α α ℂ) ⊗ₖ Vᴴ := by
    simp [W, Matrix.conjTranspose_kronecker]
  have houter : ∀ σ : Density (α × β),
      (dephaseRightDensity V hV σ).val = W * dephaseRight (Wᴴ * σ.val * W) * Wᴴ := fun σ => by
    simp only [dephaseRightDensity, conjRightDensity, dephaseRightStdDensity]
    rw [← hWstar, Matrix.conjTranspose_conjTranspose]
  have hidem : ∀ M : Matrix (α × β) (α × β) ℂ, dephaseRight (dephaseRight M) = dephaseRight M := by
    intro M; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h : b₁ = b₂ <;> simp [dephaseRight, h]
  rw [houter ρ, houter (dephaseRightDensity V hV ρ), houter ρ]
  have hcancel : Wᴴ * (W * dephaseRight (Wᴴ * ρ.val * W) * Wᴴ) * W = dephaseRight (Wᴴ * ρ.val * W) := by
    calc Wᴴ * (W * dephaseRight (Wᴴ * ρ.val * W) * Wᴴ) * W
        = (Wᴴ * W) * dephaseRight (Wᴴ * ρ.val * W) * (Wᴴ * W) := by simp [Matrix.mul_assoc]
      _ = dephaseRight (Wᴴ * ρ.val * W) := by rw [hW.2, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel, hidem]

/-- The trivial reference algebra `ℂ · I` sits inside every commutative reference algebra
`V · Diag · Vᴴ`, which sits inside `fullRefAlg`. -/
theorem trivialRefAlg_subset_diagRefAlg (V : Matrix β β ℂ) (hV : IsUnitary V) :
    trivialRefAlg β ⊆ diagRefAlg V := by
  rintro O ⟨c, rfl⟩
  refine ⟨fun _ => c, ?_⟩
  have hdiag : Matrix.diagonal (fun _ : β => c) = c • (1 : Matrix β β ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV.1]

theorem diagRefAlg_subset_fullRefAlg (V : Matrix β β ℂ) :
    diagRefAlg V ⊆ fullRefAlg β := fun _ _ => trivial

end RefFaceTheorems

end Synora
