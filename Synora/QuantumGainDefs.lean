module

public import Anamnesis.Diagonal
public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Synora.QuantumCatalysisDefs

/-!
# Definitions for Mechanism of Quantum-Reference Gain

Pure definitions (imported by `comparator/Challenge.lean`) for:
1. Kirkwood–Dirac quasiprobability (`kdDist`), KD independence (`IsKDIndependent`),
   KD nonnegativity (`IsKDNonneg`), and the local qubit curvature functional (`kdCurvature`).
2. Matrix powers (`matPow`), matrix exponential (`matExp`), the Araki–Lieb–Thirring
   memoryless ladder (`ladderVal`, `ladderConst`, `ladderLevel`), the reference ladder
   (`CQBlock`, `refLadderVal`, `branchLadderVal`, `refLadderConst`, `refLadderLevel`),
   and Rényi-2 entropy (`renyi2Entropy`).
3. Concrete finite witnesses and controls:
   - `cliffKDNonnegWitness` (KD-nonnegative yet KD-dependent) and `cliffKDNegWitness`
     (KD-negative) on `cliffU`,
   - `cliffUnassistedOptWitness` and `cliffLevelOnlyWitness` (breaking `(g)₆` without
     beating `unassistedPrice cliffU`),
   - `so3_5_S` and the closed-form maximally-mixed `doubleTrineState` on `Fin 3 × Fin 2`,
   - `so9_2_S`, its flat KD-independent spinor state `so9_2_spinorState`, its exact
     rational level-6 witness `so9_2_level6_dist`, and its rank-2 qubit witness
     `so9_2_qubitWitness`.
-/

@[expose] public section

open Matrix Anamnesis
open scoped ComplexOrder Kronecker MatrixOrder

namespace Synora

/-! ### Kirkwood–Dirac Quasiprobability and Local Curvature -/

section KDDefs

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Kirkwood–Dirac quasiprobability `KD(x, y) = ⟨y_U|x⟩⟨x|ρ|y_U⟩ = U_{y,x} (ρ Uᴴ)_{x,y}`
relative to the standard basis `X` and `U`-rotated basis `Y` (`|y_U⟩ = Uᴴ |y⟩`). -/
def kdDist (U : Matrix α α ℂ) (ρ : Density α) (x y : α) : ℂ :=
  U y x * (ρ.val * Uᴴ) x y

/-- A state `ρ` is Kirkwood–Dirac independent for `(X, Y)` when `KD(x, y) = p_x q_y`
identically on `α × α`. -/
def IsKDIndependent (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α) : Prop :=
  ∀ x y : α, kdDist U ρ x y
    = ((ρ.val x x).re : ℂ) * (((conjDensity U hU ρ).val y y).re : ℂ)

/-- A state `ρ` is Kirkwood–Dirac nonnegative when every entry `KD(x, y)` is real and `≥ 0`. -/
def IsKDNonneg (U : Matrix α α ℂ) (ρ : Density α) : Prop :=
  ∀ x y : α, (kdDist U ρ x y).im = 0 ∧ 0 ≤ (kdDist U ρ x y).re

/-- State-weighted inner product `⟨G, H⟩_ρ = Tr(Gᴴ ρ H)`. -/
def kdInner (ρ : Density α) (G H : Matrix α α ℂ) : ℂ :=
  (Gᴴ * ρ.val * H).trace

/-- Local qubit-catalysis leading coefficient
`Q(ρ, G) = Tr(Gᴴ ρ G) + |Tr(ρ G)|² - ∑_{p_x > 0} |(ρ G)_{x,x}|² / p_x - ∑_{q_y > 0} |(U ρ G Uᴴ)_{y,y}|² / q_y`
of `ε log(1/ε)` in the local qubit-catalysis expansion. -/
noncomputable def kdCurvature (U : Matrix α α ℂ) (hU : IsUnitary U)
    (ρ : Density α) (G : Matrix α α ℂ) : ℝ :=
  let K : Matrix α α ℂ := ρ.val * G
  let KY : Matrix α α ℂ := U * K * Uᴴ
  (Gᴴ * ρ.val * G).trace.re
    + ‖K.trace‖ ^ 2
    - ∑ x : α, (if 0 < (ρ.val x x).re then ‖K x x‖ ^ 2 / (ρ.val x x).re else 0)
    - ∑ y : α, (if 0 < ((conjDensity U hU ρ).val y y).re
                then ‖KY y y‖ ^ 2 / ((conjDensity U hU ρ).val y y).re else 0)

/-- Rank-1 pure state density `|ψ⟩⟨ψ|` for a unit vector `ψ : ι → ℂ`. -/
def pureDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) : Density ι where
  val := Matrix.of fun i j => ψ i * star (ψ j)
  posSemidef := by
    have hEq : (Matrix.of fun i j => ψ i * star (ψ j))
        = (Matrix.of fun i (_ : Unit) => ψ i)
          * (1 : Matrix Unit Unit ℂ)
          * (Matrix.of fun i (_ : Unit) => ψ i)ᴴ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    have hterm : ∀ i : ι, ψ i * star (ψ i) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- Standard sector state `|a⟩⟨a|` on `α`. -/
def sectorDensity (a : α) : Density α :=
  pureDensity (fun i : α => if i = a then 1 else 0) (by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [hi]
    · simp)

end KDDefs

/-! ### Araki–Lieb–Thirring Ladder and Reference Ladder -/

section LadderDefs

variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Matrix real power `A^r` via continuous functional calculus (`0 ↦ 0`). -/
noncomputable def matPow (A : Matrix ι ι ℂ) (r : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then x ^ r else 0) A

/-- Matrix exponential `exp(H)` via continuous functional calculus on Hermitian matrices. -/
noncomputable def matExp (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.exp H

/-- Rényi-2 entropy `H₂(ρ) = -log Tr(ρ²)` of a density operator `ρ`. -/
noncomputable def renyi2Entropy (ρ : Density ι) : ℝ :=
  -Real.log ((ρ.val * ρ.val).trace.re)

/-- Memoryless Araki–Lieb–Thirring level-`2k` functional
`Tr[(D_p^{1/k} Uᴴ D_q^{1/k} U)^k] = Tr[(σ^{1/(2k)} τ^{1/k} σ^{1/(2k)})^k]`
for distributions `p, q : Anamnesis.Dist α` and `k ≥ 1`. -/
noncomputable def ladderVal (U : Matrix α α ℂ) (p q : Anamnesis.Dist α) (k : ℕ) : ℝ :=
  let Dp : Matrix α α ℂ :=
    Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  let Dq : Matrix α α ℂ :=
    Matrix.diagonal fun y => (((q.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  ((Dp * (Uᴴ * Dq * U)) ^ k).trace.re

/-- Memoryless ALT level-`2k` constant `c_{2k}(U) = sup_{p, q} ladderVal U p q k`. -/
noncomputable def ladderConst (U : Matrix α α ℂ) (k : ℕ) : ℝ :=
  sSup (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α => ladderVal U pq.1 pq.2 k)

/-- Memoryless ALT level-`2k` lower bound `L_{2k}(U) = -log c_{2k}(U)`. -/
noncomputable def ladderLevel (U : Matrix α α ℂ) (k : ℕ) : ℝ :=
  -Real.log (ladderConst U k)

/-- A classical-quantum family `⊕_x σ_x` of positive semidefinite `β × β` blocks with
strictly positive marginal sum `σ_B = ∑_x σ_x > 0`. -/
structure CQBlock (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] where
  blocks : α → Matrix β β ℂ
  posSemidef : ∀ x : α, (blocks x).PosSemidef
  sumPosDef : (∑ x : α, blocks x).PosDef

/-- Marginal `B`-register sum `σ_B = ∑_x σ_x` of a classical-quantum block family. -/
def CQBlock.marginal (σ : CQBlock α β) : Matrix β β ℂ :=
  ∑ x : α, σ.blocks x

/-- Predicate that a classical-quantum family has unit total trace `Tr(∑_x σ_x) = 1`. -/
def CQBlock.TraceOne (σ : CQBlock α β) : Prop :=
  σ.marginal.trace = 1

/-- Left-block-diagonal matrix `⊕_x A_x` on `α × β`. -/
def blockDiagCQ (A : α → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

/-- Extract the `X`-classical block family `(ρ_x)_x` from a bipartite density `ρ` whose
`B`-marginal `traceLeftDensity ρ` is positive definite. -/
def cqBlockOfX (ρ : Density (α × β)) (hB : (traceLeftDensity ρ).val.PosDef) : CQBlock α β where
  blocks x := Matrix.of fun b₁ b₂ => ρ.val (x, b₁) (x, b₂)
  posSemidef x := by
    let E : Matrix β (α × β) ℂ := Matrix.of fun b q => if q = (x, b) then 1 else 0
    have hEq : (Matrix.of fun b₁ b₂ => ρ.val (x, b₁) (x, b₂)) = E * ρ.val * Eᴴ := by
      ext b₁ b₂
      simp only [E, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (x, b₂)]
      · rw [Finset.sum_eq_single (x, b₁)]
        · simp
        · intro q _ hq; simp [hq]
        · simp
      · intro q _ hq; simp [hq]
      · simp
    rw [hEq]
    exact ρ.posSemidef.mul_mul_conjTranspose_same E
  sumPosDef := by
    have hEq : (∑ x : α, Matrix.of fun b₁ b₂ => ρ.val (x, b₁) (x, b₂)) = (traceLeftDensity ρ).val := by
      ext b₁ b₂; simp [traceLeftDensity, traceLeft_apply]
    rwa [hEq]

/-- Extract the `Y`-classical block family from `(U ⊗ I) ρ (U ⊗ I)ᴴ` when `traceLeftDensity ρ > 0`. -/
def cqBlockOfY (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
    (hB : (traceLeftDensity ρ).val.PosDef) : CQBlock α β :=
  cqBlockOfX (conjLeftDensity U hU ρ) (by
    have hEq : (traceLeftDensity (conjLeftDensity U hU ρ)).val = (traceLeftDensity ρ).val := by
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
    rwa [hEq])

/-- Reference ALT level-`2k` functional
`R_{2k}(σ, τ) = Tr[(Γ̃_σ T_τ)^k]` where `Γ̃_σ = ⊕_x (σ_B^{-1/(2k)} σ_x^{1/k} σ_B^{-1/(2k)})`
and `T_τ = (Uᴴ ⊗ I) (⊕_y τ_y^{1/k}) (U ⊗ I)`. -/
noncomputable def refLadderVal (U : Matrix α α ℂ) (σ τ : CQBlock α β) (k : ℕ) : ℝ :=
  let sBinv : Matrix β β ℂ := matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
  let Γ : Matrix (α × β) (α × β) ℂ :=
    blockDiagCQ fun x => sBinv * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ)) * sBinv
  let T : Matrix (α × β) (α × β) ℂ :=
    (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
      * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
      * (U ⊗ₖ (1 : Matrix β β ℂ))
  ((Γ * T) ^ k).trace.re

/-- Branch-wise weakening `(f)_{2k}` functional `Tr[(Γ_σ T_τ)^k]` (omitting `σ_B^{-1/(2k)}`). -/
noncomputable def branchLadderVal (U : Matrix α α ℂ) (σ τ : CQBlock α β) (k : ℕ) : ℝ :=
  let Γ : Matrix (α × β) (α × β) ℂ :=
    blockDiagCQ fun x => matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
  let T : Matrix (α × β) (α × β) ℂ :=
    (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
      * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
      * (U ⊗ₖ (1 : Matrix β β ℂ))
  ((Γ * T) ^ k).trace.re

/-- Reference ALT level-`2k` supremum `sup_{σ, τ : Tr τ = 1} R_{2k}(σ, τ)` at reference `β`. -/
noncomputable def refLadderConst (U : Matrix α α ℂ) (β : Type) [Fintype β] [DecidableEq β]
    (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ σ τ : CQBlock α β, τ.TraceOne ∧ r = refLadderVal U σ τ k }

/-- Reference ALT level-`2k` lower bound `-log refLadderConst U β k`. -/
noncomputable def refLadderLevel (U : Matrix α α ℂ) (β : Type) [Fintype β] [DecidableEq β]
    (k : ℕ) : ℝ :=
  -Real.log (refLadderConst U β k)

end LadderDefs

/-! ### Concrete Witnesses and Controls -/

section ConcreteWitnesses

private theorem posSemidef_real_fin2 {a b d : ℝ} (ha : 0 < a) (hdet : 0 ≤ a * d - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(Real.sqrt a : ℂ), 0; ((b / Real.sqrt a : ℝ) : ℂ), (Real.sqrt ((a * d - b ^ 2) / a) : ℂ)]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsac : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast hsa
  have hEq : !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]
      = L * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Lᴴ := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
    · rw [← Complex.ofReal_mul]; exact congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt ha.le).symm
    · field_simp [hsac]
    · field_simp [hsac]
    · have h1 : (b : ℂ) / (Real.sqrt a : ℂ) * ((b : ℂ) / (Real.sqrt a : ℂ)) = ((b ^ 2 / a : ℝ) : ℂ) := by
        rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le,
          ← Complex.ofReal_div, sq]
      have h2 : (Real.sqrt ((a * d - b ^ 2) / a) : ℂ) * (Real.sqrt ((a * d - b ^ 2) / a) : ℂ)
          = (((a * d - b ^ 2) / a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hdet ha.le)]
      rw [h1, h2, ← Complex.ofReal_add]
      exact congrArg ((↑) : ℝ → ℂ) (by field_simp [ha.ne']; ring)
  rw [hEq]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same L

/-- A real qubit density `[[7/10, 1/5], [1/5, 3/10]]` that is strictly KD-nonnegative
yet KD-dependent on `cliffU`. -/
noncomputable def cliffKDNonnegWitness : Density (Fin 2) where
  val := !![(7 / 10 : ℂ), (1 / 5 : ℂ); (1 / 5 : ℂ), (3 / 10 : ℂ)]
  posSemidef := by
    simpa using posSemidef_real_fin2 (a := 7 / 10) (b := 1 / 5) (d := 3 / 10)
      (by norm_num) (by norm_num)
  trace_eq_one := by
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num

/-- A pure qubit density `|−⟩⟨−|` (`ψ = (1/√2)(1, -1)`) that is KD-negative on `cliffU`. -/
noncomputable def cliffKDNegWitness : Density (Fin 2) :=
  pureDensity (fun i : Fin 2 => if i = 0 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
                                else -(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) (by
    simp only [Fin.sum_univ_two, ite_true, Fin.isValue, one_ne_zero, ite_false, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num)

/-- Explicit mixed qubit state `z = 71/100, x = -53/100` near the unassisted optimum of `cliffU`
(`noRefBudget ≈ 0.61135`). -/
noncomputable def cliffUnassistedOptWitness : Density (Fin 2) where
  val := !![(171 / 200 : ℂ), (-53 / 200 : ℂ); (-53 / 200 : ℂ), (29 / 200 : ℂ)]
  posSemidef := by
    simpa using posSemidef_real_fin2 (a := 171 / 200) (b := -53 / 200) (d := 29 / 200)
      (by norm_num) (by norm_num)
  trace_eq_one := by
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Integer factor for `cliffLevelOnlyWitness`: a rank-2 bipartite state on `Fin 2 × Fin 2`
that breaks `(g)₆` (`R₆ > c₆(cliffU)`) yet has `refBudget > unassistedPrice cliffU`. -/
def cliffLevelOnlyL : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p k =>
    match p, k with
    | (0, 0), 0 => 41   | (0, 0), 1 => -1
    | (0, 1), 0 => -33  | (0, 1), 1 => 1
    | (1, 0), 0 => -18  | (1, 0), 1 => -4
    | (1, 1), 0 => 4    | (1, 1), 1 => 1

/-- Rank-2 bipartite state `cliffLevelOnlyL * cliffLevelOnlyLᴴ / 3129` on `Fin 2 × Fin 2`. -/
noncomputable def cliffLevelOnlyWitness : Density (Fin 2 × Fin 2) where
  val := (((3129 : ℝ)⁻¹ : ℝ) : ℂ) • (cliffLevelOnlyL * cliffLevelOnlyLᴴ)
  posSemidef := by
    have hsm : ((((3129 : ℝ)⁻¹ : ℝ) : ℂ) • (cliffLevelOnlyL * cliffLevelOnlyLᴴ))
        = (3129 : ℝ)⁻¹ • (cliffLevelOnlyL * (1 : Matrix (Fin 2) (Fin 2) ℂ) * cliffLevelOnlyLᴴ) := by
      ext p q; simp [Complex.real_smul, Matrix.mul_one]
    rw [hsm]
    exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same cliffLevelOnlyL).smul (by positivity)
  trace_eq_one := by
    simp [Matrix.trace, Fintype.sum_prod_type, Matrix.mul_apply, cliffLevelOnlyL, map_ofNat]
    norm_num

/-- Modular `S`-matrix of `SO(3)₅`: `S_{ij} = (2 / √7) sin((2i+1)(2j+1) π / 7)` on `Fin 3`. -/
noncomputable def so3_5_S : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    (((2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * (2 * j.val + 1) : ℕ) * Real.pi / 7) : ℝ) : ℂ)

private theorem sum_cos_seventh :
    Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7)
      = -(1 / 2 : ℝ) := by
  have hsin_pos : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have htel : 2 * Real.sin (Real.pi / 7)
      * (Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7))
      = -Real.sin (Real.pi / 7) := by
    have h1 := Real.two_mul_sin_mul_cos (Real.pi / 7) (2 * Real.pi / 7)
    have h2 := Real.two_mul_sin_mul_cos (Real.pi / 7) (4 * Real.pi / 7)
    have h3 := Real.two_mul_sin_mul_cos (Real.pi / 7) (6 * Real.pi / 7)
    have ha1 : Real.pi / 7 + 2 * Real.pi / 7 = 3 * Real.pi / 7 := by ring
    have ha2 : Real.pi / 7 - 2 * Real.pi / 7 = -(Real.pi / 7) := by ring
    have hb1 : Real.pi / 7 + 4 * Real.pi / 7 = 5 * Real.pi / 7 := by ring
    have hb2 : Real.pi / 7 - 4 * Real.pi / 7 = -(3 * Real.pi / 7) := by ring
    have hc1 : Real.pi / 7 + 6 * Real.pi / 7 = Real.pi := by ring
    have hc2 : Real.pi / 7 - 6 * Real.pi / 7 = -(5 * Real.pi / 7) := by ring
    rw [ha1, ha2, Real.sin_neg] at h1
    rw [hb1, hb2, Real.sin_neg] at h2
    rw [hc1, hc2, Real.sin_pi, Real.sin_neg] at h3
    linarith
  nlinarith

theorem so3_5_isUnitary : IsUnitary so3_5_S := by
  have hsym : so3_5_Sᴴ = so3_5_S := by
    ext i j
    simp only [Matrix.conjTranspose_apply, so3_5_S, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal]
    congr 2; ring_nf
  have hmul : so3_5_S * so3_5_S = 1 := by
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hcos_sum := sum_cos_seventh
    have hsin_eq : ∀ n : ℕ, Real.sin (n * Real.pi / 7) * Real.sin (n * Real.pi / 7)
        = (1 - Real.cos (2 * n * Real.pi / 7)) / 2 := fun n => by
      have h := Real.cos_two_mul (n * Real.pi / 7)
      have hsq := Real.sin_sq_add_cos_sq (n * Real.pi / 7)
      have harg : 2 * (n * Real.pi / 7) = 2 * n * Real.pi / 7 := by ring
      rw [harg] at h
      linarith
    have hsin_prod : ∀ a b : ℝ, Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 :=
      fun a b => by linarith [Real.cos_sub a b, Real.cos_add a b]
    have hcos_per : ∀ k : ℤ, Real.cos ((k : ℝ) * Real.pi / 7) = Real.cos (((k + 14 : ℤ) : ℝ) * Real.pi / 7) := fun k => by
      have : ((k + 14 : ℤ) : ℝ) * Real.pi / 7 = (k : ℝ) * Real.pi / 7 + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi]
    have hcos_neg7 : ∀ k : ℝ, Real.cos ((14 - k) * Real.pi / 7) = Real.cos (k * Real.pi / 7) := fun k => by
      have : (14 - k) * Real.pi / 7 = -(k * Real.pi / 7) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    -- Reduce cosines of multiples of 2π/7 to 2π/7, 4π/7, 6π/7
    have hc8 : Real.cos (8 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
      simpa [show (14 - 6 : ℝ) = 8 by norm_num] using hcos_neg7 6
    have hc10 : Real.cos (10 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
      simpa [show (14 - 4 : ℝ) = 10 by norm_num] using hcos_neg7 4
    have hc12 : Real.cos (12 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
      simpa [show (14 - 2 : ℝ) = 12 by norm_num] using hcos_neg7 2
    have hc18 : Real.cos (18 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
      have : (18 : ℝ) * Real.pi / 7 = 4 * Real.pi / 7 + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    have hc20 : Real.cos (20 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
      have : (20 : ℝ) * Real.pi / 7 = 6 * Real.pi / 7 + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    have hc30 : Real.cos (30 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
      have : (30 : ℝ) * Real.pi / 7 = 2 * Real.pi / 7 + 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_add_two_pi]
    have hc50 : Real.cos (50 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
      have : (50 : ℝ) * Real.pi / 7 = 8 * Real.pi / 7 + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi, hc8]
    have h4 : (2 / Real.sqrt 7) * (2 / Real.sqrt 7) = 4 / 7 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
    have hdiag : ∀ i : Fin 3,
        (2 / Real.sqrt 7) ^ 2 *
          (Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7) ^ 2
          + Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7) ^ 2
          + Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7) ^ 2) = 1 := fun i => by
      fin_cases i
      · simp only [sq, h4]
        rw [hsin_eq 1, hsin_eq 3, hsin_eq 5,
          show (2 * (1 : ℕ) * Real.pi / 7 : ℝ) = 2 * Real.pi / 7 by push_cast; ring,
          show (2 * (3 : ℕ) * Real.pi / 7 : ℝ) = 6 * Real.pi / 7 by push_cast; ring,
          show (2 * (5 : ℕ) * Real.pi / 7 : ℝ) = 10 * Real.pi / 7 by push_cast; ring, hc10]
        linarith
      · simp only [sq, h4]
        rw [hsin_eq 3, hsin_eq 9, hsin_eq 15,
          show (2 * (3 : ℕ) * Real.pi / 7 : ℝ) = 6 * Real.pi / 7 by push_cast; ring,
          show (2 * (9 : ℕ) * Real.pi / 7 : ℝ) = 18 * Real.pi / 7 by push_cast; ring,
          show (2 * (15 : ℕ) * Real.pi / 7 : ℝ) = 30 * Real.pi / 7 by push_cast; ring, hc18, hc30]
        linarith
      · simp only [sq, h4]
        rw [hsin_eq 5, hsin_eq 15, hsin_eq 25,
          show (2 * (5 : ℕ) * Real.pi / 7 : ℝ) = 10 * Real.pi / 7 by push_cast; ring,
          show (2 * (15 : ℕ) * Real.pi / 7 : ℝ) = 30 * Real.pi / 7 by push_cast; ring,
          show (2 * (25 : ℕ) * Real.pi / 7 : ℝ) = 50 * Real.pi / 7 by push_cast; ring, hc10, hc30, hc50]
        linarith
    have hoff : ∀ i j : Fin 3, i ≠ j →
        Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7) * Real.sin (((2 * j.val + 1) * 1 : ℕ) * Real.pi / 7)
        + Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7) * Real.sin (((2 * j.val + 1) * 3 : ℕ) * Real.pi / 7)
        + Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7) * Real.sin (((2 * j.val + 1) * 5 : ℕ) * Real.pi / 7)
        = 0 := by
      have h01 : Real.sin (Real.pi / 7) * Real.sin (3 * Real.pi / 7)
          + Real.sin (3 * Real.pi / 7) * Real.sin (9 * Real.pi / 7)
          + Real.sin (5 * Real.pi / 7) * Real.sin (15 * Real.pi / 7) = 0 := by
        rw [hsin_prod, hsin_prod, hsin_prod]
        have : Real.cos (Real.pi / 7 - 3 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          rw [show Real.pi / 7 - 3 * Real.pi / 7 = -(2 * Real.pi / 7) by ring, Real.cos_neg]
        have : Real.cos (Real.pi / 7 + 3 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          congr 1; ring
        have : Real.cos (3 * Real.pi / 7 - 9 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          rw [show 3 * Real.pi / 7 - 9 * Real.pi / 7 = -(6 * Real.pi / 7) by ring, Real.cos_neg]
        have : Real.cos (3 * Real.pi / 7 + 9 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          rw [show 3 * Real.pi / 7 + 9 * Real.pi / 7 = 12 * Real.pi / 7 by ring, hc12]
        have : Real.cos (5 * Real.pi / 7 - 15 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          rw [show 5 * Real.pi / 7 - 15 * Real.pi / 7 = -(10 * Real.pi / 7) by ring, Real.cos_neg, hc10]
        have : Real.cos (5 * Real.pi / 7 + 15 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          rw [show 5 * Real.pi / 7 + 15 * Real.pi / 7 = 20 * Real.pi / 7 by ring, hc20]
        linarith
      have h02 : Real.sin (Real.pi / 7) * Real.sin (5 * Real.pi / 7)
          + Real.sin (3 * Real.pi / 7) * Real.sin (15 * Real.pi / 7)
          + Real.sin (5 * Real.pi / 7) * Real.sin (25 * Real.pi / 7) = 0 := by
        rw [hsin_prod, hsin_prod, hsin_prod]
        have : Real.cos (Real.pi / 7 - 5 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          rw [show Real.pi / 7 - 5 * Real.pi / 7 = -(4 * Real.pi / 7) by ring, Real.cos_neg]
        have : Real.cos (Real.pi / 7 + 5 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          congr 1; ring
        have : Real.cos (3 * Real.pi / 7 - 15 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          rw [show 3 * Real.pi / 7 - 15 * Real.pi / 7 = -(12 * Real.pi / 7) by ring, Real.cos_neg, hc12]
        have : Real.cos (3 * Real.pi / 7 + 15 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          rw [show 3 * Real.pi / 7 + 15 * Real.pi / 7 = 18 * Real.pi / 7 by ring, hc18]
        have : Real.cos (5 * Real.pi / 7 - 25 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          rw [show 5 * Real.pi / 7 - 25 * Real.pi / 7 = -(20 * Real.pi / 7) by ring, Real.cos_neg, hc20]
        have : Real.cos (5 * Real.pi / 7 + 25 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          rw [show 5 * Real.pi / 7 + 25 * Real.pi / 7 = 30 * Real.pi / 7 by ring, hc30]
        linarith
      have h12 : Real.sin (3 * Real.pi / 7) * Real.sin (5 * Real.pi / 7)
          + Real.sin (9 * Real.pi / 7) * Real.sin (15 * Real.pi / 7)
          + Real.sin (15 * Real.pi / 7) * Real.sin (25 * Real.pi / 7) = 0 := by
        rw [hsin_prod, hsin_prod, hsin_prod]
        have hc24 : Real.cos (24 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          have : (24 : ℝ) * Real.pi / 7 = 10 * Real.pi / 7 + 2 * Real.pi := by ring
          rw [this, Real.cos_add_two_pi, hc10]
        have hc40 : Real.cos (40 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          have : (40 : ℝ) * Real.pi / 7 = 12 * Real.pi / 7 + 2 * Real.pi + 2 * Real.pi := by ring
          rw [this, Real.cos_add_two_pi, Real.cos_add_two_pi, hc12]
        have : Real.cos (3 * Real.pi / 7 - 5 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          rw [show 3 * Real.pi / 7 - 5 * Real.pi / 7 = -(2 * Real.pi / 7) by ring, Real.cos_neg]
        have : Real.cos (3 * Real.pi / 7 + 5 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          rw [show 3 * Real.pi / 7 + 5 * Real.pi / 7 = 8 * Real.pi / 7 by ring, hc8]
        have : Real.cos (9 * Real.pi / 7 - 15 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
          rw [show 9 * Real.pi / 7 - 15 * Real.pi / 7 = -(6 * Real.pi / 7) by ring, Real.cos_neg]
        have : Real.cos (9 * Real.pi / 7 + 15 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          rw [show 9 * Real.pi / 7 + 15 * Real.pi / 7 = 24 * Real.pi / 7 by ring, hc24]
        have : Real.cos (15 * Real.pi / 7 - 25 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
          rw [show 15 * Real.pi / 7 - 25 * Real.pi / 7 = -(10 * Real.pi / 7) by ring, Real.cos_neg, hc10]
        have : Real.cos (15 * Real.pi / 7 + 25 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
          rw [show 15 * Real.pi / 7 + 25 * Real.pi / 7 = 40 * Real.pi / 7 by ring, hc40]
        linarith
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · simpa [one_mul] using h01
      · simpa [one_mul] using h02
      · simpa [one_mul, mul_comm] using h01
      · simpa [one_mul] using h12
      · simpa [one_mul, mul_comm] using h02
      · simpa [one_mul, mul_comm] using h12
    ext i j
    simp only [Matrix.mul_apply, so3_5_S, Matrix.of_apply, Fin.sum_univ_three,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq]
      rw [← Complex.ofReal_one]
      congr 1
      have h := hdiag i
      have h1 : (((2 * i.val + 1) * (2 * (0 : Fin 3).val + 1) : ℕ) : ℝ) * Real.pi / 7
          = (((2 * i.val + 1) * 1 : ℕ) : ℝ) * Real.pi / 7 := by simp
      have h3 : (((2 * i.val + 1) * (2 * (1 : Fin 3).val + 1) : ℕ) : ℝ) * Real.pi / 7
          = (((2 * i.val + 1) * 3 : ℕ) : ℝ) * Real.pi / 7 := by simp
      have h5 : (((2 * i.val + 1) * (2 * (2 : Fin 3).val + 1) : ℕ) : ℝ) * Real.pi / 7
          = (((2 * i.val + 1) * 5 : ℕ) : ℝ) * Real.pi / 7 := by simp
      have h1' : (((2 * (0 : Fin 3).val + 1) * (2 * i.val + 1) : ℕ) : ℝ) * Real.pi / 7
          = (((2 * i.val + 1) * 1 : ℕ) : ℝ) * Real.pi / 7 := by simp [Nat.mul_comm]
      have h3' : (((2 * (1 : Fin 3).val + 1) * (2 * i.val + 1) : ℕ) : ℝ) * Real.pi / 7
          = (((2 * i.val + 1) * 3 : ℕ) : ℝ) * Real.pi / 7 := by simp [Nat.mul_comm]
      have h5' : (((2 * (2 : Fin 3).val + 1) * (2 * i.val + 1) : ℕ) : ℝ) * Real.pi / 7
          = (((2 * i.val + 1) * 5 : ℕ) : ℝ) * Real.pi / 7 := by simp [Nat.mul_comm]
      rw [h1, h3, h5, h1', h3', h5']
      linarith [show (2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7)
            * ((2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7))
          + (2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7)
            * ((2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7))
          + (2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7)
            * ((2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7))
          = (2 / Real.sqrt 7) ^ 2 *
            (Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7) ^ 2
            + Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7) ^ 2
            + Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7) ^ 2) by ring]
    · simp only [Matrix.one_apply_ne hij]
      rw [← Complex.ofReal_zero]
      congr 1
      have h := hoff i j hij
      have hfac :
          (2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7)
            * ((2 / Real.sqrt 7) * Real.sin (((2 * j.val + 1) * 1 : ℕ) * Real.pi / 7))
          + (2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7)
            * ((2 / Real.sqrt 7) * Real.sin (((2 * j.val + 1) * 3 : ℕ) * Real.pi / 7))
          + (2 / Real.sqrt 7) * Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7)
            * ((2 / Real.sqrt 7) * Real.sin (((2 * j.val + 1) * 5 : ℕ) * Real.pi / 7))
          = (2 / Real.sqrt 7) ^ 2 *
            (Real.sin (((2 * i.val + 1) * 1 : ℕ) * Real.pi / 7) * Real.sin (((2 * j.val + 1) * 1 : ℕ) * Real.pi / 7)
            + Real.sin (((2 * i.val + 1) * 3 : ℕ) * Real.pi / 7) * Real.sin (((2 * j.val + 1) * 3 : ℕ) * Real.pi / 7)
            + Real.sin (((2 * i.val + 1) * 5 : ℕ) * Real.pi / 7) * Real.sin (((2 * j.val + 1) * 5 : ℕ) * Real.pi / 7)) := by
        ring
      have hcom : ∀ a b : ℕ, Real.sin ((a * b : ℕ) * Real.pi / 7) = Real.sin ((b * a : ℕ) * Real.pi / 7) :=
        fun a b => by rw [Nat.mul_comm]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hfac ⊢
      have heq1 : Real.sin ((1 * (2 * j.val + 1) : ℕ) * Real.pi / 7)
          = Real.sin (((2 * j.val + 1) * 1 : ℕ) * Real.pi / 7) := hcom _ _
      have heq3 : Real.sin ((3 * (2 * j.val + 1) : ℕ) * Real.pi / 7)
          = Real.sin (((2 * j.val + 1) * 3 : ℕ) * Real.pi / 7) := hcom _ _
      have heq5 : Real.sin ((5 * (2 * j.val + 1) : ℕ) * Real.pi / 7)
          = Real.sin (((2 * j.val + 1) * 5 : ℕ) * Real.pi / 7) := hcom _ _
      rw [heq1, heq3, heq5, hfac, h, mul_zero]
  exact ⟨by rw [hsym]; exact hmul, by rw [hsym]; exact hmul⟩

/-- Real trine vectors `t_x = (cos(2πx/3), sin(2πx/3))` in `ℂ²`. -/
noncomputable def trineVec (x : Fin 3) : Fin 2 → ℂ :=
  match x with
  | 0 => ![1, 0]
  | 1 => ![-(1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
  | 2 => ![-(1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)]

/-- Phased trine vectors `e_x = (-i, i, i)_x • t_x`. -/
noncomputable def phasedTrineVec (x : Fin 3) : Fin 2 → ℂ :=
  let ph : ℂ := match x with | 0 => -Complex.I | 1 => Complex.I | 2 => Complex.I
  fun k => ph * trineVec x k

/-- Rank-2 factor `L_{(x, b), k} = (1 / √3) · e_x(k) · t_x(b)` of the closed-form double-trine
state on `Fin 3 × Fin 2` for `SO(3)₅`. -/
noncomputable def doubleTrineL : Matrix (Fin 3 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p k => (((Real.sqrt 3 : ℝ)⁻¹ : ℝ) : ℂ) * phasedTrineVec p.1 k * trineVec p.1 p.2

/-- Closed-form double-trine bipartite state `doubleTrineL * doubleTrineLᴴ` on `Fin 3 × Fin 2`
with maximally mixed reference `ρ_B = I/2` and exact budget `2 log 3 - 2 log 2` on `SO(3)₅`. -/
noncomputable def doubleTrineState : Density (Fin 3 × Fin 2) where
  val := doubleTrineL * doubleTrineLᴴ
  posSemidef := by
    have hEq : doubleTrineL * doubleTrineLᴴ
        = doubleTrineL * (1 : Matrix (Fin 2) (Fin 2) ℂ) * doubleTrineLᴴ := by
      rw [Matrix.mul_one]
    rw [hEq]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same doubleTrineL
  trace_eq_one := by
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
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, doubleTrineL,
      phasedTrineVec, trineVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_mul, map_neg, map_div₀, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring_nf
    rw [h3, hs3, hs34, hI2]
    norm_num

/-- Parametrized real `8 × 8` matrix for `SO(9)₂` given `(c₁, c₂, c₄)`. -/
noncomputable def so9_2_mat (c1 c2 c4 : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.val with
    | 0 => match j.val with
      | 0 => 1 / 6 | 1 => 1 / 6 | 2 => 1 / 3 | 3 => 1 / 3
      | 4 => 1 / 3 | 5 => 1 / 3 | 6 => 1 / 2 | _ => 1 / 2
    | 1 => match j.val with
      | 0 => 1 / 6 | 1 => 1 / 6 | 2 => 1 / 3 | 3 => 1 / 3
      | 4 => 1 / 3 | 5 => 1 / 3 | 6 => -1 / 2 | _ => -1 / 2
    | 2 => match j.val with
      | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 2 / 3 * c1 | 3 => 2 / 3 * c2
      | 4 => -1 / 3 | 5 => 2 / 3 * c4 | _ => 0
    | 3 => match j.val with
      | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 2 / 3 * c2 | 3 => 2 / 3 * c4
      | 4 => -1 / 3 | 5 => 2 / 3 * c1 | _ => 0
    | 4 => match j.val with
      | 0 => 1 / 3 | 1 => 1 / 3 | 2 => -1 / 3 | 3 => -1 / 3
      | 4 => 2 / 3 | 5 => -1 / 3 | _ => 0
    | 5 => match j.val with
      | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 2 / 3 * c4 | 3 => 2 / 3 * c1
      | 4 => -1 / 3 | 5 => 2 / 3 * c2 | _ => 0
    | 6 => match j.val with
      | 0 => 1 / 2 | 1 => -1 / 2 | 6 => 1 / 2 | 7 => -1 / 2 | _ => 0
    | _ => match j.val with
      | 0 => 1 / 2 | 1 => -1 / 2 | 6 => -1 / 2 | 7 => 1 / 2 | _ => 0

/-- Modular `S`-matrix of metaplectic `SO(9)₂` (rank 8: labels `1, Z, Y₁, Y₂, Y₃, Y₄, X, X'`). -/
noncomputable def so9_2_S : Matrix (Fin 8) (Fin 8) ℂ :=
  (so9_2_mat (Real.cos (2 * Real.pi / 9)) (Real.cos (4 * Real.pi / 9))
    (Real.cos (8 * Real.pi / 9))).map ((↑) : ℝ → ℂ)

private theorem so9_2_mat_symm (c1 c2 c4 : ℝ) :
    (so9_2_mat c1 c2 c4)ᵀ = so9_2_mat c1 c2 c4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem so9_2_mat_mul_self_diag {c1 c2 c4 : ℝ}
    (h2 : c1 ^ 2 + c2 ^ 2 + c4 ^ 2 = 3 / 2) (i : Fin 8) :
    (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4) i i = 1 := by
  fin_cases i <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, so9_2_mat, Matrix.of_apply];
     dsimp;
     ring_nf;
     linarith [h2])

private theorem so9_2_mat_mul_self_off_lo {c1 c2 c4 : ℝ}
    (h0 : c1 + c2 + c4 = 0)
    (i j : Fin 8) (hi : i.val ≤ 1) (hij : i.val < j.val) :
    (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4) i j = 0 := by
  fin_cases i <;> (dsimp at hi; try omega) <;>
    fin_cases j <;> (dsimp at hij; try omega) <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, so9_2_mat, Matrix.of_apply];
     dsimp;
     first | (norm_num; done) | (ring_nf; linarith [h0]))

private theorem so9_2_mat_mul_self_off_hi {c1 c2 c4 : ℝ}
    (h0 : c1 + c2 + c4 = 0)
    (hc : c1 * c2 + c2 * c4 + c4 * c1 = -(3 / 4))
    (i j : Fin 8) (hi : 2 ≤ i.val) (hij : i.val < j.val) :
    (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4) i j = 0 := by
  fin_cases i <;> (dsimp at hi; try omega) <;>
    fin_cases j <;> (dsimp at hij; try omega) <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, so9_2_mat, Matrix.of_apply];
     dsimp;
     first | (norm_num; done) | (ring_nf; linarith [h0, hc]))

private theorem so9_2_mat_mul_self_off {c1 c2 c4 : ℝ}
    (h0 : c1 + c2 + c4 = 0)
    (hc : c1 * c2 + c2 * c4 + c4 * c1 = -(3 / 4))
    (i j : Fin 8) (hij : i.val < j.val) :
    (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4) i j = 0 := by
  by_cases hi : i.val ≤ 1
  · exact so9_2_mat_mul_self_off_lo h0 i j hi hij
  · exact so9_2_mat_mul_self_off_hi h0 hc i j (by omega) hij

private theorem so9_2_mat_mul_self {c1 c2 c4 : ℝ}
    (h0 : c1 + c2 + c4 = 0)
    (h2 : c1 ^ 2 + c2 ^ 2 + c4 ^ 2 = 3 / 2)
    (hc : c1 * c2 + c2 * c4 + c4 * c1 = -(3 / 4)) :
    so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4 = 1 := by
  ext i j
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    rw [Matrix.one_apply_ne hne]
    exact so9_2_mat_mul_self_off h0 hc i j hij
  · have hEq : i = j := Fin.ext heq
    subst hEq
    rw [Matrix.one_apply_eq]
    exact so9_2_mat_mul_self_diag h2 i
  · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hji
    rw [Matrix.one_apply_ne hne]
    have htr : (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4) i j
        = (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4) j i := by
      have hsym := so9_2_mat_symm c1 c2 c4
      exact congrFun (congrFun (show (so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4)ᵀ
          = so9_2_mat c1 c2 c4 * so9_2_mat c1 c2 c4 by rw [Matrix.transpose_mul, hsym]) j) i
    rw [htr]
    exact so9_2_mat_mul_self_off h0 hc j i hji

private theorem sum_cos_ninth :
    Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9) + Real.cos (8 * Real.pi / 9) = 0 := by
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
  rw [hc1, hs1, hc2, hs2]
  ring

theorem so9_2_isUnitary : IsUnitary so9_2_S := by
  set M := so9_2_mat (Real.cos (2 * Real.pi / 9)) (Real.cos (4 * Real.pi / 9))
    (Real.cos (8 * Real.pi / 9))
  have hsym : so9_2_Sᴴ = so9_2_S := by
    ext i j
    simp only [Matrix.conjTranspose_apply, so9_2_S, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun (so9_2_mat_symm _ _ _) i) j)
  have hsum0 := sum_cos_ninth
  have hsq_sum :
      Real.cos (2 * Real.pi / 9) ^ 2 + Real.cos (4 * Real.pi / 9) ^ 2
        + Real.cos (8 * Real.pi / 9) ^ 2 = 3 / 2 := by
    have h1 := Real.cos_two_mul (2 * Real.pi / 9)
    have h2 := Real.cos_two_mul (4 * Real.pi / 9)
    have h3 := Real.cos_two_mul (8 * Real.pi / 9)
    have e1 : 2 * (2 * Real.pi / 9) = 4 * Real.pi / 9 := by ring
    have e2 : 2 * (4 * Real.pi / 9) = 8 * Real.pi / 9 := by ring
    have e3 : 2 * (8 * Real.pi / 9) = -(2 * Real.pi / 9) + 2 * Real.pi := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3, Real.cos_add_two_pi, Real.cos_neg] at h3
    linarith
  have hcross :
      Real.cos (2 * Real.pi / 9) * Real.cos (4 * Real.pi / 9)
        + Real.cos (4 * Real.pi / 9) * Real.cos (8 * Real.pi / 9)
        + Real.cos (8 * Real.pi / 9) * Real.cos (2 * Real.pi / 9) = -(3 / 4) := by
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9) + Real.cos (8 * Real.pi / 9))]
  have hM : M * M = 1 := so9_2_mat_mul_self hsum0 hsq_sum hcross
  have hmul : so9_2_S * so9_2_S = 1 := by
    have hmap : so9_2_S * so9_2_S = (M * M).map ((↑) : ℝ → ℂ) := by
      ext i j
      simp [so9_2_S, M, Matrix.mul_apply]
    rw [hmap, hM]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  exact ⟨by rw [hsym]; exact hmul, by rw [hsym]; exact hmul⟩

/-- Flat KD-independent spinor sector state `|X⟩⟨X|` (index 6) of `SO(9)₂`. -/
def so9_2_spinorState : Density (Fin 8) :=
  sectorDensity 6

/-- Exact rational distribution `(1, 1, 1, 1, 27, 1, 0, 0) / 32` certifying `L₆(SO(9)₂) < 2 log 2`
via `ladderVal so9_2_S p p 3 = 192097 / 746496 > 1 / 4`. -/
noncomputable def so9_2_level6_dist : Anamnesis.Dist (Fin 8) where
  val i :=
    match i.val with
    | 0 => 1 / 32
    | 1 => 1 / 32
    | 2 => 1 / 32
    | 3 => 1 / 32
    | 4 => 27 / 32
    | 5 => 1 / 32
    | _ => 0
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by simp [Fin.sum_univ_eight]; norm_num

/-- Integer factor `L : Matrix (Fin 8 × Fin 2) (Fin 2) ℂ` of a real rank-2 qubit state
on `SO(9)₂` with `refBudget < 2 log 2 = noRefBudget so9_2_S so9_2_spinorState`. -/
def so9_2_qubitL : Matrix (Fin 8 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p k =>
    match p.1.val, p.2.val, k.val with
    | 0, 0, 0 => 0   | 0, 0, 1 => 1
    | 0, 1, 0 => -3  | 0, 1, 1 => 0
    | 1, 0, 0 => 0   | 1, 0, 1 => 1
    | 1, 1, 0 => -3  | 1, 1, 1 => 0
    | 2, 0, 0 => -6  | 2, 0, 1 => -10
    | 2, 1, 0 => -13 | 2, 1, 1 => -16
    | 3, 0, 0 => 1   | 3, 0, 1 => 3
    | 3, 1, 0 => 0   | 3, 1, 1 => 2
    | 4, 0, 0 => 0   | 4, 0, 1 => -1
    | 4, 1, 0 => 3   | 4, 1, 1 => 0
    | 5, 0, 0 => 1   | 5, 0, 1 => 1
    | 5, 1, 0 => 15  | 5, 1, 1 => 8
    | _, _, _ => 0

/-- Rank-2 qubit bipartite state `so9_2_qubitL * so9_2_qubitLᴴ / 896` on `Fin 8 × Fin 2`. -/
noncomputable def so9_2_qubitWitness : Density (Fin 8 × Fin 2) where
  val := (((896 : ℝ)⁻¹ : ℝ) : ℂ) • (so9_2_qubitL * so9_2_qubitLᴴ)
  posSemidef := by
    have hsm : ((((896 : ℝ)⁻¹ : ℝ) : ℂ) • (so9_2_qubitL * so9_2_qubitLᴴ))
        = (896 : ℝ)⁻¹ • (so9_2_qubitL * (1 : Matrix (Fin 2) (Fin 2) ℂ) * so9_2_qubitLᴴ) := by
      ext p q; simp [Complex.real_smul, Matrix.mul_one]
    rw [hsm]
    exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same so9_2_qubitL).smul (by positivity)
  trace_eq_one := by
    simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two,
      Matrix.mul_apply, so9_2_qubitL, map_ofNat]
    norm_num

end ConcreteWitnesses

end Synora
