module

public import Anamnesis.Diagonal
public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Pege.QuantumLedger
public import Synora.Basic

/-!
# Quantum Reference Catalysis Definitions (Pillar II, D12)

Pure, proof-free definitions for quantum-reference-assisted entropic uncertainty
budgets and the operational reference-subalgebra face `refAccessFace`:

- `IsUnitary`, `conjDensity`, `dephaseLeftDensity`, `dephaseRightDensity`,
  `measXDensity`, `measYDensity`;
- `noRefBudget`, `unassistedPrice` (infimum over all mixed states `σ : Density α`);
- `refBudget` (`H(X|B) + H(Y|B) - S(A|B) = S(ρ_XB) + S(ρ_YB) - S(ρ_B) - S(ρ_AB)`),
  `assistedPrice` (infimum over all bipartite states `ρ : Density (α × β)`);
- `classicalBState`, `basisClassicalBState` (classical reference in any unitary basis `V`);
- `refAccessFace`, `refAccessSystem`, `RefAlgebraProtocols` (`trivialRefAlg`, `diagRefAlg`,
  `fullRefAlg`);
- Concrete witnesses: `hadamardU`, `bellPhiPlus` (zero-saving control), `cliffU` (rational
  `(3, 4, 5)` reflection), and `cliffRefWitness` (rank-2 bipartite state beating
  `unassistedPrice cliffU`).
-/

@[expose] public section

namespace Synora

open Matrix Anamnesis Pege
open scoped ComplexOrder Kronecker

/-! ### Unitary Conjugation and Partial Dephasing -/

section QuantumPrimitives

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A matrix `U` is unitary when `U * Uᴴ = 1` and `Uᴴ * U = 1`. -/
def IsUnitary (U : Matrix α α ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

theorem IsUnitary.conjTranspose {U : Matrix α α ℂ} (hU : IsUnitary U) : IsUnitary Uᴴ := by
  refine ⟨?_, ?_⟩
  · simpa using hU.2
  · simpa using hU.1

/-- Unitary conjugation of a density operator `σ ↦ U σ Uᴴ`. -/
def conjDensity (U : Matrix α α ℂ) (hU : IsUnitary U) (σ : Density α) : Density α where
  val := U * σ.val * Uᴴ
  posSemidef := σ.posSemidef.mul_mul_conjTranspose_same U
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, hU.2, Matrix.one_mul, σ.trace_eq_one]

/-- Left-factor unitary conjugation `(U ⊗ I) ρ (U ⊗ I)ᴴ`. -/
def conjLeftDensity (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β)) :
    Density (α × β) where
  val := (U ⊗ₖ (1 : Matrix β β ℂ)) * ρ.val * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same (U ⊗ₖ (1 : Matrix β β ℂ))
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU.2, Matrix.mul_one, Matrix.one_kronecker_one,
      Matrix.one_mul, ρ.trace_eq_one]

/-- Right-factor unitary conjugation `(I ⊗ V) ρ (I ⊗ V)ᴴ`. -/
def conjRightDensity (V : Matrix β β ℂ) (hV : IsUnitary V) (ρ : Density (α × β)) :
    Density (α × β) where
  val := ((1 : Matrix α α ℂ) ⊗ₖ V) * ρ.val * ((1 : Matrix α α ℂ) ⊗ₖ V)ᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same ((1 : Matrix α α ℂ) ⊗ₖ V)
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV.2, Matrix.one_kronecker_one,
      Matrix.one_mul, ρ.trace_eq_one]

/-- Left-register dephasing `(Φ_X ⊗ id_B)(M)`: keeps diagonal blocks in `α`. -/
def dephaseLeft (M : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p q else 0

/-- Right-register dephasing `(id_A ⊗ Φ_B)(M)`: keeps diagonal blocks in `β`. -/
def dephaseRight (M : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then M p q else 0

private def projLeft (a : α) : Matrix (α × β) (α × β) ℂ :=
  Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix β β ℂ)

private def projRight (b : β) : Matrix (α × β) (α × β) ℂ :=
  (1 : Matrix α α ℂ) ⊗ₖ Matrix.single b b (1 : ℂ)

private theorem dephaseLeft_eq_sum (M : Matrix (α × β) (α × β) ℂ) :
    dephaseLeft M = ∑ a : α, projLeft (β := β) a * M * (projLeft (β := β) a)ᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hL : ∀ a : α, (projLeft (β := β) a * M * (projLeft (β := β) a)ᴴ) (a₁, b₁) (a₂, b₂)
      = if a₁ = a ∧ a₂ = a then M (a₁, b₁) (a₂, b₂) else 0 := fun a => by
    have h1 : ∀ y : α × β,
        (projLeft (β := β) a * M) (a₁, b₁) y = if a₁ = a then M (a, b₁) y else 0 := fun y => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b₁]
        · by_cases h : a₁ = a
          · subst h; simp [projLeft]
          · simp [projLeft, h, Ne.symm h]
        · intro b _ hb; simp [projLeft, Ne.symm hb]
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b _ => by simp [projLeft, Ne.symm ha']
      · simp
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [h1]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b₂]
      · by_cases h1a : a₁ = a <;> by_cases h2a : a₂ = a
        · subst h1a; subst h2a; simp [projLeft]
        · subst h1a; simp [projLeft, h2a, Ne.symm h2a]
        · subst h2a; simp [projLeft, h1a]
        · simp [projLeft, h1a]
      · intro b _ hb; simp [projLeft, Ne.symm hb]
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b _ => by simp [projLeft, Ne.symm ha']
    · simp
  rw [Matrix.sum_apply]
  simp_rw [hL, dephaseLeft, Matrix.of_apply]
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

private theorem dephaseRight_eq_sum (M : Matrix (α × β) (α × β) ℂ) :
    dephaseRight M = ∑ b : β, projRight (α := α) b * M * (projRight (α := α) b)ᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hR : ∀ b : β, (projRight (α := α) b * M * (projRight (α := α) b)ᴴ) (a₁, b₁) (a₂, b₂)
      = if b₁ = b ∧ b₂ = b then M (a₁, b₁) (a₂, b₂) else 0 := fun b => by
    have h1 : ∀ y : α × β,
        (projRight (α := α) b * M) (a₁, b₁) y = if b₁ = b then M (a₁, b) y else 0 := fun y => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b]
        · by_cases h : b₁ = b
          · subst h; simp [projRight]
          · simp [projRight, h, Ne.symm h]
        · intro b' _ hb'; simp [projRight, Ne.symm hb']
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ => by simp [projRight, Ne.symm ha']
      · simp
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [h1]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single b]
      · by_cases h1b : b₁ = b <;> by_cases h2b : b₂ = b
        · subst h1b; subst h2b; simp [projRight]
        · subst h1b; simp [projRight, h2b, Ne.symm h2b]
        · subst h2b; simp [projRight, h1b]
        · simp [projRight, h1b]
      · intro b' _ hb'; simp [projRight, Ne.symm hb']
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by simp [projRight, Ne.symm ha']
    · simp
  rw [Matrix.sum_apply]
  simp_rw [hR, dephaseRight, Matrix.of_apply]
  by_cases h : b₁ = b₂
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single b₁]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬ (b₁ = b ∧ b₂ = b) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
    rw [ite_eq_right hne]

/-- Left-register dephased density `(Φ_X ⊗ id_B)(ρ)`. -/
def dephaseLeftDensity (ρ : Density (α × β)) : Density (α × β) where
  val := dephaseLeft ρ.val
  posSemidef := by
    rw [dephaseLeft_eq_sum]
    exact Finset.sum_induction _ (fun M : Matrix (α × β) (α × β) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      fun a _ => ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_eq_one := by
    rw [← ρ.trace_eq_one]
    simp [Matrix.trace, dephaseLeft]

/-- Standard-basis right-register dephased density `(id_A ⊗ Φ_B)(ρ)`. -/
def dephaseRightStdDensity (ρ : Density (α × β)) : Density (α × β) where
  val := dephaseRight ρ.val
  posSemidef := by
    rw [dephaseRight_eq_sum]
    exact Finset.sum_induction _ (fun M : Matrix (α × β) (α × β) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      fun b _ => ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_eq_one := by
    rw [← ρ.trace_eq_one]
    simp [Matrix.trace, dephaseRight]

/-- Right-register dephasing in an arbitrary unitary basis `V`:
`(I ⊗ V) (id_A ⊗ Φ_B)((I ⊗ Vᴴ) ρ (I ⊗ V)) (I ⊗ V)ᴴ`. -/
def dephaseRightDensity (V : Matrix β β ℂ) (hV : IsUnitary V) (ρ : Density (α × β)) :
    Density (α × β) :=
  conjRightDensity V hV (dephaseRightStdDensity (conjRightDensity Vᴴ hV.conjTranspose ρ))

/-- Post-`X`-measurement bipartite state `ρ_XB = (Φ_X ⊗ id_B)(ρ)`. -/
def measXDensity (ρ : Density (α × β)) : Density (α × β) :=
  dephaseLeftDensity ρ

/-- Post-`Y`-measurement bipartite state `ρ_YB = (Φ_X ⊗ id_B)((U ⊗ I) ρ (U ⊗ I)ᴴ)`
(unitarily equivalent to measuring `A` in the `Uᴴ`-rotated basis `Y`). -/
def measYDensity (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β)) :
    Density (α × β) :=
  dephaseLeftDensity (conjLeftDensity U hU ρ)

/-- Product density operator `σ ⊗ τ`. -/
def tensorDensity (σ : Density α) (τ : Density β) : Density (α × β) where
  val := σ.val ⊗ₖ τ.val
  posSemidef := σ.posSemidef.kronecker τ.posSemidef
  trace_eq_one := by
    rw [Matrix.trace_kronecker, σ.trace_eq_one, τ.trace_eq_one, mul_one]

/-- Classical-`B` (quantum-classical) state `∑_b p(b) σ_b ⊗ |b⟩⟨b|` in the standard basis. -/
def classicalBState (p : Anamnesis.Dist β) (σ : β → Density α) : Density (α × β) where
  val := ∑ b : β, (p.val b : ℂ) • ((σ b).val ⊗ₖ Matrix.single b b (1 : ℂ))
  posSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (α × β) (α × β) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun b _ => ?_
    have hsb : (Matrix.single b b (1 : ℂ) : Matrix β β ℂ).PosSemidef := by
      have hdiag : Matrix.single b b (1 : ℂ) = Matrix.diagonal (fun b' : β => if b' = b then 1 else 0) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : i = b
          · subst h; simp
          · simp [h, Ne.symm h]
        · simp [Matrix.single_apply, hij]
          intro hbi hbj; exact hij (hbi.symm.trans hbj)
      rw [hdiag]
      exact Matrix.PosSemidef.diagonal fun b' => by split_ifs <;> norm_num
    have hsm : ((p.val b : ℂ) • ((σ b).val ⊗ₖ Matrix.single b b (1 : ℂ)))
        = p.val b • ((σ b).val ⊗ₖ Matrix.single b b (1 : ℂ)) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact ((σ b).posSemidef.kronecker hsb).smul (p.nonneg b)
  trace_eq_one := by
    rw [Matrix.trace_sum]
    have hterm : ∀ b : β,
        ((p.val b : ℂ) • ((σ b).val ⊗ₖ Matrix.single b b (1 : ℂ))).trace = (p.val b : ℂ) := fun b => by
      rw [Matrix.trace_smul, Matrix.trace_kronecker, (σ b).trace_eq_one, one_mul,
        Matrix.trace_single_eq_same, smul_eq_mul, mul_one]
    simp_rw [hterm, ← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one]

/-- Classical-`B` state in an arbitrary unitary basis `V` of the reference register `B`. -/
def basisClassicalBState (V : Matrix β β ℂ) (hV : IsUnitary V) (p : Anamnesis.Dist β)
    (σ : β → Density α) : Density (α × β) :=
  conjRightDensity V hV (classicalBState p σ)

end QuantumPrimitives

/-! ### Unassisted and Quantum-Reference-Assisted Entropic Prices -/

section Budgets

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Unassisted entropic uncertainty budget `H(X; σ) + H(Y; σ) - S(σ)` for fixed
measurement bases `(X, Y)` related by unitary `U`. -/
noncomputable def noRefBudget (U : Matrix α α ℂ) (hU : IsUnitary U) (σ : Density α) : ℝ :=
  vonNeumannEntropy (dephased σ) + vonNeumannEntropy (dephased (conjDensity U hU σ))
    - vonNeumannEntropy σ

/-- Optimized unassisted price `P(U) = inf_{σ : Density α} [H(X; σ) + H(Y; σ) - S(σ)]`
over **all** mixed states `σ`. -/
noncomputable def unassistedPrice (U : Matrix α α ℂ) (hU : IsUnitary U) : ℝ :=
  sInf (Set.range (noRefBudget U hU))

/-- Quantum-reference-assisted budget `H(X|B) + H(Y|B) - S(A|B) = S(ρ_XB) + S(ρ_YB) - S(ρ_B) - S(ρ_AB)`
on a bipartite state `ρ : Density (α × β)`. -/
noncomputable def refBudget (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β)) : ℝ :=
  vonNeumannEntropy (measXDensity ρ) + vonNeumannEntropy (measYDensity U hU ρ)
    - vonNeumannEntropy (traceLeftDensity ρ) - vonNeumannEntropy ρ

/-- Optimized assisted price `P_ref(U, β) = inf_{ρ : Density (α × β)} refBudget U ρ`
at reference register `β`. -/
noncomputable def assistedPrice (U : Matrix α α ℂ) (hU : IsUnitary U)
    (β : Type) [Fintype β] [DecidableEq β] : ℝ :=
  sInf (Set.range (refBudget (β := β) U hU))

/-- Maximum squared overlap `c² = max_{x, y} |U_{x, y}|²` between the `X` and `Y` bases. -/
noncomputable def maxOverlapSq [Nonempty α] (U : Matrix α α ℂ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := α × α)) fun p => ‖U p.1 p.2‖ ^ 2

end Budgets

/-! ### Operational Reference-Subalgebra Face -/

section RefFace

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Interactive face exposing product observables `(O_A, O_B)` on `A ⊗ B` with shadow
`Tr(ρ · (O_A ⊗ O_B))`. Varying the accessible reference algebra `𝒜 ⊆ M_B` varies
the protocol class `RefAlgebraProtocols 𝒜` on this single face. -/
def refAccessFace (α β : Type) : Face where
  Q := Matrix α α ℂ × Matrix β β ℂ
  A := ℂ

/-- Stationary bipartite exterior exposing `ρ : Density (α × β)` across `refAccessFace α β`. -/
def refAccessSystem (ρ : Density (α × β)) : FaceSystem (refAccessFace α β) where
  State := Unit
  init := ()
  step _ q := ((), (ρ.val * (q.1 ⊗ₖ q.2)).trace)

/-- Protocol class restricting the observer's `B`-side probe operators to a reference
subalgebra (or operator set) `𝒜 ⊆ M_B`. -/
def RefAlgebraProtocols (𝒜 : Set (Matrix β β ℂ)) : ProtocolClass (refAccessFace α β) :=
  fun _ P => ∀ m, (P.query m).2 ∈ 𝒜

/-- Trivial (no-reference) subalgebra `ℂ · I_B`. -/
def trivialRefAlg (β : Type) [DecidableEq β] : Set (Matrix β β ℂ) :=
  { O | ∃ c : ℂ, O = c • (1 : Matrix β β ℂ) }

/-- Commutative (classical) reference subalgebra `V · Diag(β) · Vᴴ` in unitary basis `V`. -/
def diagRefAlg (V : Matrix β β ℂ) : Set (Matrix β β ℂ) :=
  { O | ∃ d : β → ℂ, O = V * Matrix.diagonal d * Vᴴ }

/-- Full noncommuting reference algebra `M_B`. -/
def fullRefAlg (β : Type) : Set (Matrix β β ℂ) :=
  Set.univ

end RefFace

/-! ### Concrete Witnesses and Controls -/

section Witnesses

/-- Hadamard unitary `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamardU : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • !![1, 1; 1, -1]

theorem hadamardU_isUnitary : IsUnitary hadamardU := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hH : hadamardUᴴ = hadamardU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardU, Matrix.conjTranspose]
  have hmul : hadamardU * hadamardU = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardU, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination (2 : ℂ) * hsq
  exact ⟨by rw [hH, hmul], by rw [hH, hmul]⟩

/-- The Bell unit vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellPhiPlusVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0

/-- Maximally entangled Bell state `|Φ⁺⟩⟨Φ⁺| : Density (Fin 2 × Fin 2)` (zero-saving control
for `hadamardU`: `refBudget hadamardU bellPhiPlus = log 2 = unassistedPrice hadamardU`). -/
noncomputable def bellPhiPlus : Density (Fin 2 × Fin 2) :=
  Density.ofVector bellPhiPlusVec (by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp [dotProduct, bellPhiPlusVec, Fintype.sum_prod_type]
    linear_combination (2 : ℂ) * hsq)

/-- Rational `(3, 4, 5)` reflection unitary `cliffU = (1/5) [[3, 4], [4, -3]]`. -/
noncomputable def cliffU : Matrix (Fin 2) (Fin 2) ℂ :=
  (5 : ℂ)⁻¹ • !![3, 4; 4, -3]

theorem cliffU_isUnitary : IsUnitary cliffU := by
  have hH : cliffUᴴ = cliffU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cliffU, Matrix.conjTranspose, map_ofNat]
  have hmul : cliffU * cliffU = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cliffU, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨by rw [hH, hmul], by rw [hH, hmul]⟩

/-- Integer `4 × 2` Cholesky factor of the rank-2 quantum-reference catalyst witness
for `cliffU`: `L = [[41, -2], [-33, 2], [-18, -8], [4, 3]]` with `Tr(L Lᴴ) = 3191`. -/
def cliffRefL : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p k =>
    match p, k with
    | (0, 0), 0 => 41
    | (0, 0), 1 => -2
    | (0, 1), 0 => -33
    | (0, 1), 1 => 2
    | (1, 0), 0 => -18
    | (1, 0), 1 => -8
    | (1, 1), 0 => 4
    | (1, 1), 1 => 3

/-- Rank-2 rational bipartite density operator `ρ = L Lᴴ / 3191 : Density (Fin 2 × Fin 2)`
whose noncommuting qubit reference strictly beats the optimized unassisted mixed-state
price `unassistedPrice cliffU`: `refBudget cliffU ρ ≈ 0.60668 < 0.6075 < P(cliffU)`. -/
noncomputable def cliffRefWitness : Density (Fin 2 × Fin 2) where
  val := ((3191 : ℝ)⁻¹ : ℂ) • (cliffRefL * cliffRefLᴴ)
  posSemidef := by
    have hsm : (((3191 : ℝ)⁻¹ : ℂ) • (cliffRefL * cliffRefLᴴ))
        = (3191 : ℝ)⁻¹ • (cliffRefL * (1 : Matrix (Fin 2) (Fin 2) ℂ) * cliffRefLᴴ) := by
      ext i j; simp [Complex.real_smul, Matrix.mul_one]
    rw [hsm]
    exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same cliffRefL).smul (by positivity)
  trace_eq_one := by
    simp [Matrix.trace, Matrix.mul_apply, cliffRefL, Fintype.sum_prod_type, Fin.sum_univ_two,
      map_ofNat]
    norm_num

end Witnesses

end Synora
