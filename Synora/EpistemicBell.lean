module

public import Anamnesis.Markov
public import Anamnesis.Petz.Monotone
public import Pege.QuantumLedger
public import Synora.Face

/-!
# Intrinsic Epistemic Bell Inequality Across an Interactive Face (Cliff B, Part 1)

Couples a symmetric bulk `Y × B` (face `Y` × hidden exterior `B`) to `R₀` strictly
through the face shadow channel `ρ_bulk ↦ ρ_F = Tr_B(ρ_bulk)` and the face tomography
interface `tomographyFace Y`.

1. **Tomography faithfulness (`density_eq_of_faceEquiv`):** operational equivalence
   across `tomographyFace Y` (even under `PassiveProtocols`) determines the face density
   operator `ρ_F` uniquely, so `S_F`, `C_F`, `A_F`, and the face ledger are derived
   projections of `Synora.FaceEquiv`.
2. **Face Pushforward Theorem (`traceRight_monomialTwirl`, `traceRight_dephase`,
   `coherence_traceRight_le`, `monomial_face_epistemic_bell`):**
   for any finite group `G` acting monomial-unitarily on `Y × B` with factorized phases
   `ω_Y ⊗ ω_B`, the partial trace `Tr_B` intertwines both dephasing and monomial twirling,
   contracts coherence by `Anamnesis`'s data processing inequality (`C_F ≤ C_bulk`), and
   forces the pushed-forward face state `ρ_F = Tr_B(ρ_bulk)` to obey the **Intrinsic
   Epistemic Bell Inequality**
   `Real.log f_F ≤ C_F(ρ_F) + A_F(ρ_F) + S_F(ρ_F)`
   whenever every face orbit in its support has size at least `f_F`.
3. **Cliff B violation & no monomial simulation (`nonmonomial_face_violates_epistemic_bell`,
   `monomial_asymmetry_gap_on_cliffState`):**
   using `Pege`'s rational `(3, 4, 5)` reflection `cliffRep` and its pure invariant state
   `cliffState`, the face ledger is strictly below `Real.log 2` (`S_F = 0`, `A_F = 0`,
   `C_F = log 5 - (4/5) log 4 < log 2`), certifying purely from face transcripts that no
   fixed-point-free monomial exterior can realize the same invariant face state.
-/

@[expose] public section

namespace Synora

open Matrix Anamnesis Pege
open scoped ComplexOrder

/-! ### Face Tomography Interface -/

section Tomography

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The tomography face on finite boundary basis `Y`: queries are face observables
`O : Matrix Y Y ℂ` and returned shadows are expectation values `Tr(ρ_F · O)`. -/
def tomographyFace (Y : Type) : Face where
  Q := Matrix Y Y ℂ
  A := ℂ

/-- Stationary exterior coalgebra exposing a face density operator `ρ_F` across
`tomographyFace Y`. -/
def faceDensitySystem (ρ : Density Y) : FaceSystem (tomographyFace Y) where
  State := Unit
  init := ()
  step _ (O : Matrix Y Y ℂ) := ((), (ρ.val * O).trace)

/-- Passive face transcripts across `tomographyFace Y` uniquely determine `ρ_F`. -/
theorem density_eq_of_passiveFaceEquiv {ρ₁ ρ₂ : Density Y}
    (h : FaceEquiv (PassiveProtocols (tomographyFace Y))
      (faceDensitySystem ρ₁) (faceDensitySystem ρ₂)) :
    ρ₁ = ρ₂ := by
  apply Density.ext
  ext i j
  let P : Protocol (tomographyFace Y) Unit := ⟨(), fun _ => Matrix.single j i (1 : ℂ), fun _ _ => ()⟩
  have hP : PassiveProtocols (tomographyFace Y) Unit P := fun _ _ => rfl
  have h0 := congrArg Prod.snd (h Unit P hP 0)
  dsimp only [transcript, run, faceDensitySystem, P] at h0
  have htr : ∀ M : Matrix Y Y ℂ, (M * Matrix.single j i (1 : ℂ)).trace = M i j := fun M => by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · simp
    · intro k _ hki
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hki]
    · simp
  rwa [htr, htr] at h0

/-- Full operational equivalence across `tomographyFace Y` determines `ρ_F`. -/
theorem density_eq_of_fullFaceEquiv {ρ₁ ρ₂ : Density Y}
    (h : FullFaceEquiv (faceDensitySystem ρ₁) (faceDensitySystem ρ₂)) :
    ρ₁ = ρ₂ :=
  density_eq_of_passiveFaceEquiv (faceEquiv_of_sub (passive_sub_all _) h)

end Tomography

/-! ### Face Pushforward Theorem for Monomial Exteriors -/

section MonomialPushforward

variable {G Y B : Type} [Group G] [Fintype G]
variable [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
variable [MulAction G Y] [MulAction G B]

omit [Fintype Y] in
/-- Partial trace `Tr_B` commutes with computational-basis dephasing. -/
theorem traceRight_dephase (M : Matrix (Y × B) (Y × B) ℂ) :
    traceRight (dephase M) = dephase (traceRight M) := by
  ext y₁ y₂
  by_cases h : y₁ = y₂
  · subst h
    simp [traceRight_apply, dephase_apply]
  · simp only [traceRight_apply, dephase_apply, diagonal_apply_ne _ h]
    exact Finset.sum_eq_zero fun b _ => by
      have hne : (y₁, b) ≠ (y₂, b) := fun heq => h (congrArg Prod.fst heq)
      simp [hne]

/-- Partial trace `Tr_B` intertwines a factorized bulk monomial twirl `ω_Y ⊗ ω_B`
with the boundary monomial twirl `ω_Y`. -/
theorem traceRight_monomialTwirl (ωY : G → Y → ℂ) (ωB : G → B → ℂ)
    (hωB : ∀ g b, ‖ωB g b‖ = 1) (M : Matrix (Y × B) (Y × B) ℂ) :
    let ωBulk : G → Y × B → ℂ := fun g p => ωY g p.1 * ωB g p.2
    traceRight (monomialTwirl G ωBulk M) = monomialTwirl G ωY (traceRight M) := by
  intro ωBulk
  have hunit : ∀ g b, ωB g b * star (ωB g b) = 1 := fun g b => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hωB g b]
    norm_num
  ext y₁ y₂
  simp only [traceRight_apply, monomialTwirl_apply, ωBulk, Prod.smul_mk]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  have hperm : ∀ f : B → ℂ, ∑ b : B, f (g⁻¹ • b) = ∑ b : B, f b := fun f =>
    Equiv.sum_comp (MulAction.toPerm g⁻¹ : Equiv.Perm B) f
  have hsimp : ∑ b : B,
      ωY g (g⁻¹ • y₁) * ωB g (g⁻¹ • b) * M (g⁻¹ • y₁, g⁻¹ • b) (g⁻¹ • y₂, g⁻¹ • b) *
        star (ωY g (g⁻¹ • y₂) * ωB g (g⁻¹ • b)) =
      ∑ b : B,
        ωY g (g⁻¹ • y₁) * M (g⁻¹ • y₁, g⁻¹ • b) (g⁻¹ • y₂, g⁻¹ • b) *
          star (ωY g (g⁻¹ • y₂)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul']
    have hu := hunit g (g⁻¹ • b)
    calc
      ωY g (g⁻¹ • y₁) * ωB g (g⁻¹ • b) * M (g⁻¹ • y₁, g⁻¹ • b) (g⁻¹ • y₂, g⁻¹ • b) *
          (star (ωY g (g⁻¹ • y₂)) * star (ωB g (g⁻¹ • b)))
          = (ωB g (g⁻¹ • b) * star (ωB g (g⁻¹ • b))) *
              (ωY g (g⁻¹ • y₁) * M (g⁻¹ • y₁, g⁻¹ • b) (g⁻¹ • y₂, g⁻¹ • b) *
                star (ωY g (g⁻¹ • y₂))) := by ring
      _ = ωY g (g⁻¹ • y₁) * M (g⁻¹ • y₁, g⁻¹ • b) (g⁻¹ • y₂, g⁻¹ • b) *
            star (ωY g (g⁻¹ • y₂)) := by rw [hu, one_mul]
  rw [hsimp]
  exact hperm fun b =>
    ωY g (g⁻¹ • y₁) * M (g⁻¹ • y₁, b) (g⁻¹ • y₂, b) * star (ωY g (g⁻¹ • y₂))

/-- **Coherence Data-Processing Pushforward:** tracing out the hidden bulk `B`
never increases basis coherence across `F`: `C_F(Tr_B ρ) ≤ C_bulk(ρ)`. -/
theorem coherence_traceRight_le (ρ : Density (Y × B)) :
    vonNeumannEntropy (dephased (traceRightDensity ρ)) - vonNeumannEntropy (traceRightDensity ρ) ≤
      vonNeumannEntropy (dephased ρ) - vonNeumannEntropy ρ := by
  rw [← relEntropy_dephase, ← relEntropy_dephase]
  have h1 : (traceRightDensity ρ).val = traceRightₗ ρ.val := rfl
  have h2 : dephase (traceRightDensity ρ).val = traceRightₗ (dephase ρ.val) :=
    (traceRight_dephase ρ.val).symm
  rw [h2, h1]
  exact relEntropy_map_le isChannel_traceRightₗ ρ.posSemidef (dephased ρ).posSemidef
    (suppLE_dephase ρ.posSemidef)

/-- The face coherence currency `C_F(ρ_F) = S(D ρ_F) - S(ρ_F)`. -/
noncomputable def faceCoherence (ρ : Density Y) : ℝ :=
  vonNeumannEntropy (dephased ρ) - vonNeumannEntropy ρ

/-- The face asymmetry currency under a monomial action `A_F(ρ_F) = S(G_ω ρ_F) - S(ρ_F)`. -/
noncomputable def faceMonomialAsymmetry (G : Type) [Group G] [Fintype G] [MulAction G Y]
    (ω : G → Y → ℂ) (hω : ∀ g y, ‖ω g y‖ = 1) (ρ : Density Y) : ℝ :=
  vonNeumannEntropy (monomialTwirled G ω hω ρ) - vonNeumannEntropy ρ

/-- The face asymmetry currency under a general unitary representation `U`. -/
noncomputable def faceUnitaryAsymmetry (G : Type) [Group G] [Fintype G]
    (U : G →* Matrix Y Y ℂ) (hU : ∀ g, (U g)ᴴ * U g = 1) (ρ : Density Y) : ℝ :=
  vonNeumannEntropy (unitaryTwirled U hU ρ) - vonNeumannEntropy ρ

/-- **Intrinsic Epistemic Bell Inequality (Face Pushforward Theorem):**
For any monomial bulk exterior `(G, Y × B, ω_Y ⊗ ω_B)` whose bulk state `ρ` is supported
over a `G`-invariant face set `T ⊆ Y` with every face orbit of size at least `f_F`,
the pushed-forward face state `ρ_F = Tr_B(ρ)` obeys:
1. `C_F(ρ_F) ≤ C_bulk(ρ)` (DPI contraction across `F`),
2. `Tr_B(G_bulk ρ) = G_F(ρ_F)` (exact twirl pushforward), and
3. `Real.log f_F ≤ C_F(ρ_F) + A_F(ρ_F) + S_F(ρ_F)` (monomial face ledger floor). -/
theorem monomial_face_epistemic_bell (ωY : G → Y → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
    (ωB : G → B → ℂ) (hωB : ∀ g b, ‖ωB g b‖ = 1)
    (ρ : Density (Y × B)) (T : Set Y)
    (hT : ∀ (g : G) y, y ∉ T → g • y ∉ T)
    (hρ : ∀ y b, y ∉ T → ρ.val (y, b) (y, b) = 0)
    {fF : ℕ} (hf : ∀ y ∈ T, fF ≤ (Finset.univ.image fun g : G => g • y).card) :
    let ρF := traceRightDensity ρ
    let ωBulk : G → Y × B → ℂ := fun g p => ωY g p.1 * ωB g p.2
    faceCoherence ρF ≤ faceCoherence ρ ∧
      traceRight (monomialTwirl G ωBulk ρ.val) = monomialTwirl G ωY ρF.val ∧
      Real.log fF ≤ faceCoherence ρF + faceMonomialAsymmetry G ωY hωY ρF +
        vonNeumannEntropy ρF := by
  intro ρF ωBulk
  refine ⟨coherence_traceRight_le ρ, traceRight_monomialTwirl ωY ωB hωB ρ.val, ?_⟩
  have hsupp : ∀ y, y ∉ T → ρF.val y y = 0 := fun y hy => by
    change traceRight ρ.val y y = 0
    rw [traceRight_apply]
    exact Finset.sum_eq_zero fun b _ => hρ y b hy
  exact log_le_coherence_add_asymmetry_add_entropy_monomial_of_supp ωY hωY ρF T hT hsupp hf

omit [MulAction G B] in
/-- Specialization to full face support (`T = Set.univ`): every monomial exterior whose
face action has orbit size at least `f_F` obeys `log f_F ≤ C_F + A_F + S_F` at `F`. -/
theorem monomial_face_epistemic_bell_univ (ωY : G → Y → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
    (ρ : Density (Y × B)) {fF : ℕ}
    (hf : ∀ y : Y, fF ≤ (Finset.univ.image fun g : G => g • y).card) :
    let ρF := traceRightDensity ρ
    Real.log fF ≤ faceCoherence ρF + faceMonomialAsymmetry G ωY hωY ρF +
      vonNeumannEntropy ρF :=
  log_le_coherence_add_asymmetry_add_entropy_monomial ωY hωY (traceRightDensity ρ) hf

end MonomialPushforward

/-! ### Cliff B: Non-Monomial Bulk Violation & No Monomial Simulation Across `F` -/

section CliffB

/-- **Cliff B Violation at `F`:** under the rational `(3, 4, 5)` reflection `cliffRep`
of `Perm (Fin 2)` (which fixes no face basis state), the face state `cliffState`
has `S_F = 0`, `A_F = 0`, and `C_F + A_F + S_F < log 2`. -/
theorem nonmonomial_face_violates_epistemic_bell :
    (∀ x : Fin 2, ∃ g : Equiv.Perm (Fin 2),
      cliffRep g * (basisState x).val * (cliffRep g)ᴴ ≠ (basisState x).val) ∧
    vonNeumannEntropy cliffState = 0 ∧
    faceUnitaryAsymmetry (Equiv.Perm (Fin 2)) cliffRep cliffRep_unitary cliffState = 0 ∧
    faceCoherence cliffState +
      faceUnitaryAsymmetry (Equiv.Perm (Fin 2)) cliffRep cliffRep_unitary cliffState +
      vonNeumannEntropy cliffState < Real.log 2 := by
  have hS : vonNeumannEntropy cliffState = 0 :=
    vonNeumannEntropy_of_isPure _ (isPure_ofVector _ _)
  have hA : faceUnitaryAsymmetry (Equiv.Perm (Fin 2)) cliffRep cliffRep_unitary cliffState = 0 := by
    simp [faceUnitaryAsymmetry, unitaryTwirled_cliffState]
  exact ⟨cliffRep_no_fixed_basis, hS, hA, nonmonomial_breaks_quantum_ledger⟩

/-- **Operational No Monomial Simulation Across `F`:**
If ANY monomial exterior `(G, Fin 2 × B, ω_Y)` with face orbit floor `≥ 2` produces a
face state `ρ_F = Tr_B(σ)` that is operationally equivalent across `tomographyFace (Fin 2)`
to the non-monomial bulk state `cliffState` (even passively!), then the monomial symmetry
MUST inject strictly positive face asymmetry `A_F^{monomial}(ρ_F) > 0`—in contrast to the
zero asymmetry `A_F^{cliffRep}(cliffState) = 0` of the non-monomial bulk. -/
theorem monomial_asymmetry_gap_of_faceEquiv
    {G B : Type} [Group G] [Fintype G] [MulAction G (Fin 2)]
    [Fintype B] [DecidableEq B]
    (ωY : G → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
    (hf : ∀ y : Fin 2, 2 ≤ (Finset.univ.image fun g : G => g • y).card)
    (σ : Density (Fin 2 × B))
    (heq : FaceEquiv (PassiveProtocols (tomographyFace (Fin 2)))
      (faceDensitySystem (traceRightDensity σ)) (faceDensitySystem cliffState)) :
    0 < faceMonomialAsymmetry G ωY hωY (traceRightDensity σ) ∧
      faceUnitaryAsymmetry (Equiv.Perm (Fin 2)) cliffRep cliffRep_unitary cliffState = 0 := by
  have hρ : traceRightDensity σ = cliffState := density_eq_of_passiveFaceEquiv heq
  have hbell := log_le_coherence_add_asymmetry_add_entropy_monomial (G := G) ωY hωY cliffState hf
  have hviol := nonmonomial_face_violates_epistemic_bell
  rw [hρ]
  refine ⟨?_, hviol.2.2.1⟩
  change Real.log (2 : ℕ) ≤ faceCoherence cliffState +
    faceMonomialAsymmetry G ωY hωY cliffState + vonNeumannEntropy cliffState at hbell
  rw [Nat.cast_ofNat] at hbell
  linarith [hbell, hviol.2.1, hviol.2.2.1, hviol.2.2.2]

end CliffB

end Synora
