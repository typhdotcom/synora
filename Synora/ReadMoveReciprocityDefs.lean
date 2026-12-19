module

public import Anamnesis.Transport.Unitary
public import Holes.LevelRigidity
public import Holes.ReadingArithmetic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Merismos.Algebra.Complement
public import Parallaxis.Endogenous
public import Synora.ClockCatalysisDefs
public import Synora.Basic

/-!
# Gödel–Heisenberg Read–Move Reciprocity Definitions

Pure, proof-free definitions supporting Pillar II, Part 4 (`docs/proposal.md` §3.1):

1. **Operator norm & Heisenberg flow (`l2OpNorm`, `heisenbergFlow`, `conservedAlg`, `secularPart`):**
   the `L²`-operator norm on `Matrix n n ℂ`, Heisenberg evolution `e^{itH} X e^{-itH}`,
   the conserved interior algebra `Q_R(D, H₀) = {X ∈ D | X H₀ = H₀ X}`, and secular
   projection onto a family of orthogonal eigenspace projectors.
2. **Concrete 3-qubit model (`Qubit3 = Fin 2 × Fin 2 × Fin 2`):**
   interior `I`, face `F`, and exterior `E`, with object algebra `intAlg = M₂(I) ⊗ 1_F ⊗ 1_E`,
   unperturbed Hamiltonian `ham0 ω = ω Z_I + Z_F Z_E`, boundary probe `vBdry = Z_I ⊗ 1_F ⊗ Z_E`,
   deep probe `vDeep = X_I ⊗ 1_F ⊗ X_E`, conserved inner-flux generator `xCons = Z_I`,
   clock-split generator `xClk = X_I`, unitary splits `wCons`, `wClk`, and passive-kick
   protocols `detunedKickProto` and `recordingKickProto`.
3. **Closed-loop clock faces (`mutualFaceA`, `true1Sys`, `oneTickSys`, `twoVertHoleSys`):**
   interactive `msysFace` coalgebra for mutually clocked single-clock `MSys` pairs, solo-trace
   mark sets `falseMarks` / `trueMarks`, and concrete two-vertex hole-loss/transient controls.
4. **Logical reading & framing faces (`LevelSemantics.conj`, `readingFace`, `frameFace`,
   `frameFaceSystem`, `TracePreservingFrames`):**
   interactive faces for querying truth verdicts and trace-preserving framing contexts
   (`D → B` vs. `D ∧ B`) on `Holes.LevelRigidity`.
-/

@[expose] public section

namespace Synora.ReadMoveReciprocity

open Matrix Merismos Anamnesis NormedSpace Parallaxis Synora.ClockCatalysis
open scoped ComplexOrder Kronecker

/-! ### Section 1: Operator Norm, Heisenberg Flow, Conserved Algebra `Q_R`, and Secular Projection -/

/-- The `L²` operator norm on `Matrix n n ℂ` (induced by `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`). -/
noncomputable def l2OpNorm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ := by
  open scoped Matrix.Norms.L2Operator in
  exact ‖A‖

/-- Heisenberg evolution `α_{H, t}(X) = e^{itH} X e^{-itH}`. -/
noncomputable def heisenbergFlow {n : Type} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  exp (t • (Complex.I • H)) * X * exp (-(t • (Complex.I • H)))

/-- The conserved interior algebra `Q_R(D, H) := {X ∈ D | X * H = H * X}` for a Hermitian
Hamiltonian `H`. -/
def conservedAlg {n : Type} [Fintype n] [DecidableEq n]
    (D : Alg n) (H : Matrix n n ℂ) (hH : H.IsHermitian) : Alg n where
  carrier := {X | X ∈ D ∧ X * H = H * X}
  mul_mem' := fun {X Y} hX hY =>
    ⟨mul_mem hX.1 hY.1, by rw [Matrix.mul_assoc, hY.2, ← Matrix.mul_assoc, hX.2, Matrix.mul_assoc]⟩
  one_mem' := ⟨one_mem D, by simp⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨add_mem hX.1 hY.1, by rw [Matrix.add_mul, Matrix.mul_add, hX.2, hY.2]⟩
  zero_mem' := ⟨zero_mem D, by simp⟩
  algebraMap_mem' := fun c =>
    ⟨algebraMap_mem D c, by simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := fun {X} hX =>
    ⟨star_mem hX.1, by
      have hc : (X * H)ᴴ = (H * X)ᴴ := congrArg conjTranspose hX.2
      rw [conjTranspose_mul, conjTranspose_mul, hH.eq] at hc
      exact hc.symm⟩

/-- First-order secular projection `V̄ = ∑_i P_i V P_i` relative to an orthogonal family of
eigenspace projectors `P : Fin m → Matrix n n ℂ`. -/
def secularPart {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (P : Fin m → Matrix n n ℂ) (V : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i : Fin m, P i * V * P i

/-- Exterior quantum face on `D'` (matching Headline 3): queries are `(W, t, O)` with unitary
kick `W ∈ D'`, dwell time `t : ℝ`, and measurement observable `O ∈ D'`. -/
abbrev quantumMatrixFace {n : Type} [Fintype n] [DecidableEq n] (D : Alg n) : Face :=
  ⟨{W : Matrix.unitaryGroup n ℂ // (W : Matrix n n ℂ) ∈ commutant D} ×
    ℝ × {O : Matrix n n ℂ // O ∈ commutant D}, ℂ⟩

/-- Exterior quantum coalgebra evolving a state matrix `M` under `e^{-itH} W` and reporting
`Tr(M' O)`. -/
noncomputable def quantumMatrixFaceSystem {n : Type} [Fintype n] [DecidableEq n]
    (D : Alg n) (H : Matrix n n ℂ) (ρ₀ : Density n) : FaceSystem (quantumMatrixFace D) where
  State := Matrix n n ℂ
  init := ρ₀.val
  step M q :=
    let U := exp (-(q.2.1 • (Complex.I • H))) * (q.1.1 : Matrix n n ℂ)
    let M' := U * M * Uᴴ
    (M', (M' * q.2.2.1).trace)

/-- Single-step evolution matrix `e^{-itH} W` for a query `q = (W, t, O)` on `quantumMatrixFace D`. -/
noncomputable def stepUnitary {n : Type} [Fintype n] [DecidableEq n] {D : Alg n}
    (H : Matrix n n ℂ) (q : (quantumMatrixFace D).Q) : Matrix n n ℂ :=
  exp (-(q.2.1 • (Complex.I • H))) * (q.1.1 : Matrix n n ℂ)

/-- Ordered evolution matrix accumulated before tick `k` along the run of `P` on
`quantumMatrixFaceSystem D H ρ`. -/
noncomputable def prefixUnitaryAux {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (H : Matrix n n ℂ) (ρ : Density n) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 =>
      stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) *
        prefixUnitaryAux P H ρ k

/-- Ordered evolution matrix `U_k · … · U_0` through the read at transcript index `k`
(including kicks and dwell times `0, …, k`). -/
noncomputable def prefixUnitary {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (H : Matrix n n ℂ) (ρ : Density n) (k : ℕ) :
    Matrix n n ℂ :=
  prefixUnitaryAux P H ρ (k + 1)

/-- Sum of absolute dwell times accumulated before tick `k`. -/
noncomputable def prefixDwellAux {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (H : Matrix n n ℂ) (ρ : Density n) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      prefixDwellAux P H ρ k + |(P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.1|

/-- Total absolute dwell time `∑_{j=0}^k |t_j|` through the read at transcript index `k`. -/
noncomputable def prefixDwell {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (H : Matrix n n ℂ) (ρ : Density n) (k : ℕ) : ℝ :=
  prefixDwellAux P H ρ (k + 1)

/-! ### Section 2: Concrete 3-Qubit Interior–Face–Exterior Model (`Qubit3`) -/

/-- Three-qubit Hilbert space index: `(Interior, Face, Exterior)`. -/
abbrev Qubit3 := Fin 2 × Fin 2 × Fin 2

/-- Single-qubit Pauli `X` matrix. -/
def pX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Y` matrix. -/
def pY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli `Z` matrix. -/
def pZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Three-qubit tensor product `A ⊗ B ⊗ C` on `Fin 2 × Fin 2 × Fin 2`. -/
def kron3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  A ⊗ₖ (B ⊗ₖ C)

/-- Interior object algebra `O_R = M₂(I) ⊗ 1_F ⊗ 1_E` on `Qubit3`. -/
def intAlg : Alg Qubit3 where
  carrier := {M | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, M = kron3 A 1 1}
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨A * B, ?_⟩
    simp only [kron3, Matrix.one_kronecker_one]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  one_mem' := ⟨1, by simp [kron3]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨A + B, ?_⟩
    simp [kron3, Matrix.add_kronecker]
  zero_mem' := ⟨0, by simp [kron3]⟩
  algebraMap_mem' := fun c =>
    ⟨c • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      simp [kron3, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, kroneckerMap_apply]
      grind⟩
  star_mem' := by
    rintro _ ⟨A, rfl⟩
    refine ⟨Aᴴ, ?_⟩
    change (kron3 A 1 1)ᴴ = kron3 Aᴴ 1 1
    simp only [kron3, Matrix.one_kronecker_one]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Unperturbed 3-qubit Hamiltonian `H₀(ω) = ω (Z_I ⊗ 1_F ⊗ 1_E) + (1_I ⊗ Z_F ⊗ Z_E)`:
exact object with interior spacing `2ω` and face–exterior Bohr frequency `2`. -/
def ham0 (ω : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  (ω : ℂ) • kron3 pZ 1 1 + kron3 1 pZ pZ

/-- Boundary cross-cut leak `V_bdry = Z_I ⊗ 1_F ⊗ Z_E`: leaks across `D | D'` while
commuting with conserved inner flux `Z_I ⊗ 1_F ⊗ 1_E`. -/
def vBdry : Matrix Qubit3 Qubit3 ℂ := kron3 pZ 1 pZ

/-- Deep cross-cut leak `V_deep = X_I ⊗ 1_F ⊗ X_E`: reaches the interior non-commuting
sector and bridges the exact resonance at `ω = 1`. -/
def vDeep : Matrix Qubit3 Qubit3 ℂ := kron3 pX 1 pX

/-- Perturbed boundary Hamiltonian `H₀(ω) + λ V_bdry`. -/
def hamBdry (ω lam : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  ham0 ω + (lam : ℂ) • vBdry

/-- Perturbed deep Hamiltonian `H₀(ω) + λ V_deep`. -/
def hamDeep (ω lam : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  ham0 ω + (lam : ℂ) • vDeep

/-- Conserved inner-flux generator `X_cons = Z_I ⊗ 1_F ⊗ 1_E ∈ Q_R`. -/
def xCons : Matrix Qubit3 Qubit3 ℂ := kron3 pZ 1 1

/-- Clock-split generator `X_clk = X_I ⊗ 1_F ⊗ 1_E ∈ O_R \ Q_R`. -/
def xClk : Matrix Qubit3 Qubit3 ℂ := kron3 pX 1 1

/-- Unitary matrix `(1 / √2) (1 + i X)` for an involutive Hermitian generator `X`
(equals `exp(i (π / 4) X)`). -/
noncomputable def quarterSplitMat (X : Matrix Qubit3 Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix Qubit3 Qubit3 ℂ) + Complex.I • X)

/-- Conserved inner-flux split matrix `W_cons = (1/√2)(1 + i Z_I)`. -/
noncomputable def wConsMat : Matrix Qubit3 Qubit3 ℂ := quarterSplitMat xCons

/-- Clock-split matrix `W_clk = (1/√2)(1 + i X_I)`. -/
noncomputable def wClkMat : Matrix Qubit3 Qubit3 ℂ := quarterSplitMat xClk

/-- Hermitian proof for `ham0 ω`. -/
theorem ham0_isHermitian (ω : ℝ) : (ham0 ω).IsHermitian := by
  ext ⟨i, f, e⟩ ⟨i', f', e'⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
    simp [ham0, kron3, pZ, kroneckerMap_apply]

/-- Hermitian proof for `vBdry`. -/
theorem vBdry_isHermitian : vBdry.IsHermitian := by
  ext ⟨i, f, e⟩ ⟨i', f', e'⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
    simp [vBdry, kron3, pZ, kroneckerMap_apply]

/-- Hermitian proof for `vDeep`. -/
theorem vDeep_isHermitian : vDeep.IsHermitian := by
  ext ⟨i, f, e⟩ ⟨i', f', e'⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
    simp [vDeep, kron3, pX, kroneckerMap_apply]

/-- Hermitian proof for `hamBdry ω lam`. -/
theorem hamBdry_isHermitian (ω lam : ℝ) : (hamBdry ω lam).IsHermitian := by
  change (ham0 ω + (lam : ℂ) • vBdry)ᴴ = ham0 ω + (lam : ℂ) • vBdry
  rw [conjTranspose_add, conjTranspose_smul, (ham0_isHermitian ω).eq, vBdry_isHermitian.eq,
    Complex.star_def, Complex.conj_ofReal]

/-- Hermitian proof for `hamDeep ω lam`. -/
theorem hamDeep_isHermitian (ω lam : ℝ) : (hamDeep ω lam).IsHermitian := by
  change (ham0 ω + (lam : ℂ) • vDeep)ᴴ = ham0 ω + (lam : ℂ) • vDeep
  rw [conjTranspose_add, conjTranspose_smul, (ham0_isHermitian ω).eq, vDeep_isHermitian.eq,
    Complex.star_def, Complex.conj_ofReal]

/-- Unitary conserved inner-flux split `wCons ∈ U(Q_R)`. -/
noncomputable def wCons : Matrix.unitaryGroup Qubit3 ℂ where
  val := wConsMat
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hsq : xCons * xCons = 1 := by
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      fin_cases i <;> fin_cases f <;> fin_cases e <;>
        fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
        simp [xCons, kron3, pZ, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]
    have hh : xConsᴴ = xCons := by
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      fin_cases i <;> fin_cases f <;> fin_cases e <;>
        fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
        simp [xCons, kron3, pZ, kroneckerMap_apply]
    change (quarterSplitMat xCons)ᴴ * quarterSplitMat xCons = 1
    simp only [quarterSplitMat, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, hh, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hsq, smul_smul]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI, one_smul, neg_smul]
    have h2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    calc (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((1 : Matrix Qubit3 Qubit3 ℂ) i j + Complex.I * xCons i j +
          (-(Complex.I * xCons i j) + (1 : Matrix Qubit3 Qubit3 ℂ) i j))
        = ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 2) *
          (1 : Matrix Qubit3 Qubit3 ℂ) i j := by ring
      _ = (1 : Matrix Qubit3 Qubit3 ℂ) i j := by rw [h2, one_mul]

/-- Unitary clock split `wClk ∈ U(O_R) \ U(Q_R)`. -/
noncomputable def wClk : Matrix.unitaryGroup Qubit3 ℂ where
  val := wClkMat
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hsq : xClk * xClk = 1 := by
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      fin_cases i <;> fin_cases f <;> fin_cases e <;>
        fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
        simp [xClk, kron3, pX, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]
    have hh : xClkᴴ = xClk := by
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      fin_cases i <;> fin_cases f <;> fin_cases e <;>
        fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
        simp [xClk, kron3, pX, kroneckerMap_apply]
    change (quarterSplitMat xClk)ᴴ * quarterSplitMat xClk = 1
    simp only [quarterSplitMat, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, hh, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hsq, smul_smul]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI, one_smul, neg_smul]
    have h2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    calc (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((1 : Matrix Qubit3 Qubit3 ℂ) i j + Complex.I * xClk i j +
          (-(Complex.I * xClk i j) + (1 : Matrix Qubit3 Qubit3 ℂ) i j))
        = ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 2) *
          (1 : Matrix Qubit3 Qubit3 ℂ) i j := by ring
      _ = (1 : Matrix Qubit3 Qubit3 ℂ) i j := by rw [h2, one_mul]

/-- Diagonal spectral projector onto `{q : Qubit3 | pred q}`. -/
def diagProj (pred : Qubit3 → Bool) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.diagonal fun q => if pred q then 1 else 0

/-- The 4 eigenspace projectors of off-resonant `ham0 2` (eigenvalues `+3, +1, -1, -3`). -/
def ham0OffResProj : Fin 4 → Matrix Qubit3 Qubit3 ℂ
  | 0 => diagProj fun q => decide (q.1 = 0 ∧ q.2.1 = q.2.2)
  | 1 => diagProj fun q => decide (q.1 = 0 ∧ q.2.1 ≠ q.2.2)
  | 2 => diagProj fun q => decide (q.1 = 1 ∧ q.2.1 = q.2.2)
  | 3 => diagProj fun q => decide (q.1 = 1 ∧ q.2.1 ≠ q.2.2)

/-- The 3 eigenspace projectors of resonant `ham0 1` (eigenvalues `+2, 0, -2`). -/
def ham0ResProj : Fin 3 → Matrix Qubit3 Qubit3 ℂ
  | 0 => diagProj fun q => decide (q.1 = 0 ∧ q.2.1 = q.2.2)
  | 1 => diagProj fun q => decide ((q.1 = 0 ∧ q.2.1 ≠ q.2.2) ∨ (q.1 = 1 ∧ q.2.1 = q.2.2))
  | 2 => diagProj fun q => decide (q.1 = 1 ∧ q.2.1 ≠ q.2.2)

/-- Pure state `|i, 0, +⟩ = (|i, 0, 0⟩ + |i, 0, 1⟩) / √2` on `Qubit3`. -/
noncomputable def basisPlusVec (i : Fin 2) : Qubit3 → ℂ :=
  fun q => if q.1 = i ∧ q.2.1 = 0 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0

/-- Pure density operator `|i, 0, +⟩⟨i, 0, +|` on `Qubit3`. -/
noncomputable def basisPlusState (i : Fin 2) : Density Qubit3 :=
  Density.ofVector (basisPlusVec i) (by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    change ∑ q : Qubit3, star (basisPlusVec i q) * basisPlusVec i q = 1
    fin_cases i <;>
      simp [basisPlusVec, Fintype.sum_prod_type, Fin.sum_univ_two, h2])

/-- Resonant superposition `|ψ_+⟩ = (|0, 0, 1⟩ + |1, 0, 0⟩) / √2` inside the energy-`0`
eigenspace of `ham0 1`. -/
noncomputable def resonantVec : Qubit3 → ℂ :=
  fun q =>
    if (q = (0, 0, 1)) ∨ (q = (1, 0, 0)) then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0

/-- Pure density operator `|ψ_+⟩⟨ψ_+|^{†}` inside the resonant subspace of `ham0 1`. -/
noncomputable def resonantState : Density Qubit3 :=
  Density.ofVector resonantVec (by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    change ∑ q : Qubit3, star (resonantVec q) * resonantVec q = 1
    simp [resonantVec, Fintype.sum_prod_type, Fin.sum_univ_two, h2])

/-- Interior `|+_I, 0_F, 0_E⟩` state vector on `Qubit3`. -/
noncomputable def intPlusVec : Qubit3 → ℂ :=
  fun q => if q.2.1 = 0 ∧ q.2.2 = 0 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0

/-- Pure density operator `|+_I, 0_F, 0_E⟩⟨+|` on `Qubit3` (used to distinguish initial-state
rotation by `wCons` from an internal frame change `H₀ ↦ W† H₀ W`). -/
noncomputable def intPlusState : Density Qubit3 :=
  Density.ofVector intPlusVec (by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    change ∑ q : Qubit3, star (intPlusVec q) * intPlusVec q = 1
    simp [intPlusVec, Fintype.sum_prod_type, Fin.sum_univ_two]
    linear_combination h2)

/-- Exterior `Z_E = 1_I ⊗ 1_F ⊗ Z_E` observable on `Qubit3`. -/
def zExtMat : Matrix Qubit3 Qubit3 ℂ := kron3 1 1 pZ

theorem zExtMat_mem_commutant : zExtMat ∈ commutant intAlg := by
  rw [mem_commutant]
  rintro _ ⟨A, rfl⟩
  unfold zExtMat kron3
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- Exterior unitary kick `Z_E = 1_I ⊗ 1_F ⊗ Z_E ∈ U(intAlg')`. -/
def zExtUnitary : Matrix.unitaryGroup Qubit3 ℂ :=
  ⟨zExtMat, by
    rw [Matrix.mem_unitaryGroup_iff']
    have hH : zExtMatᴴ = zExtMat := by
      unfold zExtMat kron3
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
    change zExtMatᴴ * zExtMat = 1
    rw [hH]
    unfold zExtMat kron3
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hpz : pZ * pZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
    rw [hpz, Matrix.one_kronecker_one, Matrix.one_kronecker_one]⟩

/-- Constant passive-kick query `(Z_E, π / (2 √((ω - 1)² + λ²)), Z_E)` on `quantumMatrixFace intAlg`. -/
noncomputable def detunedKickQuery (ω lam : ℝ) : (quantumMatrixFace intAlg).Q :=
  ⟨⟨zExtUnitary, zExtMat_mem_commutant⟩,
   Real.pi / (2 * Real.sqrt ((ω - 1) ^ 2 + lam ^ 2)),
   ⟨zExtMat, zExtMat_mem_commutant⟩⟩

/-- Constant 1-state (`PassiveProtocols`) protocol repeating `detunedKickQuery ω lam`. -/
noncomputable def detunedKickProto (ω lam : ℝ) : Protocol (quantumMatrixFace intAlg) Unit :=
  ⟨(), fun _ => detunedKickQuery ω lam, fun _ _ => ()⟩

/-- Passive recording protocol repeating the constant query `detunedKickQuery ω lam` while
storing the most recently observed shadow in `ℂ`-valued memory. It belongs to
`PassiveProtocols`, fails `OpenLoop`, and can diverge in memory while preserving identical
physical evolution prefixes. -/
noncomputable def recordingKickProto (ω lam : ℝ) : Protocol (quantumMatrixFace intAlg) ℂ :=
  ⟨0, fun _ => detunedKickQuery ω lam, fun _ a => a⟩

/-! ### Section 3: Closed-Loop Clock Face Systems (`Parallaxis.Endogenous`) -/

/-- Interactive `msysFace` coalgebra for participant `A` inside a closed mutually clocked
1-clock loop `(A, outA) ⇌ (B, outB)`. -/
def mutualFaceA {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    FaceSystem (msysFace VA) where
  State := ℕ
  init := 0
  step n v := (n + 1, mutualValA A outA B outB n v)

/-- Trivial non-starving 1-vertex single-clock system (`x ↔ □x`, always `true`). -/
def true1Sys : MSys Unit Unit Unit where
  src _ := ()
  tgt _ := ()
  clk _ := ()
  a _ := false
  b _ := false
  ν _ := false

/-- One-tick finite-supply control (`x ↔ □(¬x)`): outputs `true` at level `0` and `false` for
all levels `n ≥ 1`. Paired with `true1Sys`, supplies exactly one tick and dies while leaving
`true1Sys`'s entire face trajectory unchanged. -/
def oneTickSys : MSys Unit Unit Unit where
  src _ := ()
  tgt _ := ()
  clk _ := ()
  a _ := false
  b _ := true
  ν _ := false

/-- Two-vertex single-clock control whose base traces are `0 ↦ F, T, T, …` and
`1 ↦ T, F, T, T, …`. Vertex `1` has a true limit and a single hole at base level `1`,
witnessing hole loss under a common false mark (paired with `goedel1Sys`) and transient
separation with preserved infinite supply, limit, and hole (paired with `delayChainSys 1`). -/
def twoVertHoleSys : MSys (Fin 2) (Fin 3) Unit where
  src := ![0, 1, 1]
  tgt _ := 0
  clk _ := ()
  a := ![true, true, false]
  b := ![false, false, true]
  ν := ![false, true]

/-- Solo output clock of a single-clock system `(S, out)` evaluated on `fullClock`. -/
def soloTrace {V E : Type} [Fintype E] [DecidableEq V] (S : MSys V E Unit) (out : V) : Clock :=
  fun n => S.valBase n out

/-- False-mark set of a Boolean trace `f`: the counts `m` of `true` entries strictly preceding
some `false` entry of `f`. -/
def falseMarks (f : Clock) : Set ℕ :=
  { m : ℕ | ∃ i : ℕ, f i = false ∧ MSys.ticks f i = m }

/-- True-mark set of a Boolean trace `f`: the counts `m` of `true` entries strictly preceding
some `true` entry of `f` (equals `{0, …, K - 1}` for finite total `K`, or `Set.univ` for
infinite `f`). -/
def trueMarks (f : Clock) : Set ℕ :=
  { m : ℕ | ∃ i : ℕ, f i = true ∧ MSys.ticks f i = m }

/-! ### Section 4: Logical Reading & Framing Faces (`Holes.LevelRigidity`) -/

/-- Classical conjunction `D ∧ B := ¬(D → ¬B)` in any `LevelSemantics`. -/
def levelConj {F : Type} (L : LevelSemantics F) (D B : F) : F :=
  L.imp (L.imp D (L.imp B L.bot)) L.bot

/-- Interactive face for querying truth verdicts of a reading on formulas `A : F`. -/
abbrev readingFace (F : Type) : Face := ⟨F, Bool⟩

/-- Exterior coalgebra returning the truth verdict `decide (T A)` for each queried formula. -/
noncomputable def readingTruthSystem {F : Type} (T : F → Prop) : FaceSystem (readingFace F) where
  State := Unit
  init := ()
  step _ A := ((), by classical exact decide (T A))

/-- Interactive framing face: `R₀` submits a formula transformer (framing context) `φ : F → F`
and receives the reading's truth verdict `decide (T (φ B))`. -/
abbrev frameFace (F : Type) : Face := ⟨F → F, Bool⟩

/-- Exterior coalgebra evaluating a reading `T` on framed versions `φ B` of a fixed base
formula `B`. -/
noncomputable def frameFaceSystem {F : Type} (T : F → Prop) (B : F) : FaceSystem (frameFace F) where
  State := Unit
  init := ()
  step _ φ := ((), by classical exact decide (T (φ B)))

/-- Protocol class restricting `R₀` on `frameFace F` to ordinal-trace-preserving frames
(`∀ A, L.SameTrace A (φ A)`). -/
def TracePreservingFrames {F : Type} (L : LevelSemantics F) : ProtocolClass (frameFace F) :=
  fun _ P => ∀ m A, L.SameTrace A (P.query m A)

/-- Protocol class restricting `R₀` on `frameFace F` to the unframed identity query `id`. -/
def UnframedProtocols (F : Type) : ProtocolClass (frameFace F) :=
  fun _ P => ∀ m, P.query m = id

/-- Fixed 1-state passive framed protocol applying `B ↦ (D → B)` on `frameFace F`. -/
def passiveImpProto {F : Type} (L : LevelSemantics F) (D : F) : Protocol (frameFace F) Unit :=
  ⟨(), fun _ => L.imp D, fun _ _ => ()⟩

/-- Fixed 1-state passive framed protocol applying `B ↦ (D ∧ B)` on `frameFace F`. -/
def passiveConjProto {F : Type} (L : LevelSemantics F) (D : F) : Protocol (frameFace F) Unit :=
  ⟨(), fun _ => levelConj L D, fun _ _ => ()⟩

end Synora.ReadMoveReciprocity
