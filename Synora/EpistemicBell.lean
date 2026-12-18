module

public import Anamnesis.Markov
public import Anamnesis.Petz.Monotone
public import Pege.QuantumLedger
public import Synora.Face

/-!
# Intrinsic Epistemic Bell Inequality & Three-Tier Face Hierarchy (Cliff B, Part 1)

Couples a symmetric bulk `Y × B` (face `Y` × hidden exterior `B`) to `R₀` through three
progressively stronger face interfaces:

1. **Tier 1 — Raw state tomography (`tomographyFace Y`, exposing `ρ_F` only):**
   - `density_eq_of_passiveFaceEquiv`: determines `ρ_F` uniquely (hence `S_F` and `C_F`),
     yielding the conditional cost bound `monomial_asymmetry_gap_of_faceEquiv` for a known
     fixed-point-free monomial action.
   - **Negative control (`raw_tomographyFace_blind_to_asymmetry`):** `(Perm (Fin 2), ωY = 1,
     cliffState)` and `(cliffRep, cliffState)` are `FullFaceEquiv` on `tomographyFace (Fin 2)`
     yet have different twirled diagonals (`(1/2, 1/2)` vs. `(4/5, 1/5)`) and asymmetries
     (`A_F > 0` vs. `A_F = 0`).
2. **Tier 2 — Static symmetry tomography (`symmetryTomographyFace Y`, exposing `(ρ_F, τ_F)`):**
   - `symmetryFace_eq_of_passiveFaceEquiv`: determines both `ρ_F` and `τ_F = Φ_G(ρ_F)`
     (making `S_F`, `C_F`, and `A_F` genuine face invariants) and separates every
     fixed-point-free monomial bulk from `(cliffRep, cliffState)`.
   - **Negative control (`symmetryFace_blind_to_trivial_monomial`):** the trivial monomial
     bulk `(G = 1, ωY = 1, cliffState ⊗ ρ_B)` is still `FullFaceEquiv` to
     `(cliffRep, cliffState)` on `symmetryTomographyFace (Fin 2)`.
3. **Tier 3 — Interactive channel probing (`epistemicBellFace Y`, exposing `(ρ_F, Φ_G)`):**
   - `epistemicBellFace_eq_of_passiveFaceEquiv`: determines both `ρ_F` and the full symmetry
     twirl channel `Φ_G`.
   - **Unconditional Cliff B separation (`epistemicBellFace_unconditional_cliff_separation`):**
     with **zero orbit-size promise** (for every finite group `G`, including `G = 1`, every
     action on `Fin 2` and `B`, every unit phases `ωY, ωB`, and every bulk state `σ`),
     `¬ FaceEquiv (PassiveProtocols (epistemicBellFace (Fin 2))) (bulkBellSystem σ ωY hωY)
     cliffBellSystem`.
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

/-- **Conditional Cost Bound for a Known Monomial Action Across Raw `tomographyFace`:**
Given a known fixed-point-free monomial action `(G, Fin 2, ω_Y)` with face orbit floor `≥ 2`,
if a bulk state `σ` pushes forward to `ρ_F = Tr_B(σ)` passively `FaceEquiv` to `cliffState`
across raw `tomographyFace (Fin 2)`, then that known monomial action necessarily pays
strictly positive face asymmetry `A_F^{monomial}(ρ_F) > 0`, whereas `cliffRep` pays `A_F = 0`.
(Raw `tomographyFace` itself does not expose the symmetry action; see
`raw_tomographyFace_blind_to_asymmetry`, `symmetryTomographyFace`, and `epistemicBellFace`.) -/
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

/-! ### Three-Tier Epistemic Bell Face Hierarchy & Negative Controls -/

private theorem trace_mul_single {Y : Type} [Fintype Y] [DecidableEq Y]
    (M : Matrix Y Y ℂ) (i j : Y) :
    (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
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

private theorem perm_fin2_orbit_card (y : Fin 2) :
    2 ≤ (Finset.univ.image fun g : Equiv.Perm (Fin 2) => g • y).card := by
  have hsub : ({(0 : Fin 2), 1} : Finset (Fin 2)) ⊆
      Finset.univ.image (fun g : Equiv.Perm (Fin 2) => g • y) := by
    intro z _
    refine Finset.mem_image.mpr ⟨Equiv.swap y z, Finset.mem_univ _, ?_⟩
    change (Equiv.swap y z) y = z
    simp
  have hcard : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
  simpa [hcard] using Finset.card_le_card hsub

/-- **Tier-1 Negative Control (Raw `tomographyFace` omits the symmetry action):**
Equipping `cliffState` with the permutation action `Equiv.Perm (Fin 2)` and unit phases
`ωY = 1` yields the exact same raw `tomographyFace (Fin 2)` system as `(cliffRep, cliffState)`
(`FullFaceEquiv`), yet the permutation twirl moves the diagonal from `(4/5, 1/5)` to
`(1/2, 1/2)` with strictly positive asymmetry `A_F > 0`, whereas `cliffRep` fixes `cliffState`
with `A_F = 0`. -/
theorem raw_tomographyFace_blind_to_asymmetry :
    let ω1 : Equiv.Perm (Fin 2) → Fin 2 → ℂ := fun _ _ => 1
    let hω1 : ∀ g y, ‖ω1 g y‖ = 1 := fun _ _ => by simp [ω1]
    FullFaceEquiv (faceDensitySystem cliffState) (faceDensitySystem cliffState) ∧
    cliffState.val 0 0 = 4 / 5 ∧ cliffState.val 1 1 = 1 / 5 ∧
    (monomialTwirled (Equiv.Perm (Fin 2)) ω1 hω1 cliffState).val 0 0 = 1 / 2 ∧
    (monomialTwirled (Equiv.Perm (Fin 2)) ω1 hω1 cliffState).val 1 1 = 1 / 2 ∧
    (unitaryTwirled cliffRep cliffRep_unitary cliffState).val = cliffState.val ∧
    0 < faceMonomialAsymmetry (Equiv.Perm (Fin 2)) ω1 hω1 cliffState ∧
    faceUnitaryAsymmetry (Equiv.Perm (Fin 2)) cliffRep cliffRep_unitary cliffState = 0 := by
  intro ω1 hω1
  have hperm_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hswap_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have htwirl_diag : ∀ i : Fin 2,
      (monomialTwirled (Equiv.Perm (Fin 2)) ω1 hω1 cliffState).val i i = 1 / 2 := fun i => by
    change monomialTwirl (Equiv.Perm (Fin 2)) ω1 cliffState.val i i = 1 / 2
    rw [monomialTwirl_apply, hperm_univ, Finset.sum_pair hswap_ne]
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    rw [hcard]
    fin_cases i <;>
      simp [ω1, cliffState_val, Equiv.Perm.smul_def, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      norm_num
  have hgap : 0 < faceMonomialAsymmetry (Equiv.Perm (Fin 2)) ω1 hω1 cliffState := by
    have hbell := log_le_coherence_add_asymmetry_add_entropy_monomial
      (G := Equiv.Perm (Fin 2)) ω1 hω1 cliffState perm_fin2_orbit_card
    have hviol := nonmonomial_face_violates_epistemic_bell
    change Real.log (2 : ℕ) ≤ faceCoherence cliffState +
      faceMonomialAsymmetry (Equiv.Perm (Fin 2)) ω1 hω1 cliffState +
      vonNeumannEntropy cliffState at hbell
    rw [Nat.cast_ofNat] at hbell
    linarith [hbell, hviol.2.1, hviol.2.2.1, hviol.2.2.2]
  exact ⟨faceEquiv_refl _ _,
    by simp [cliffState_val], by simp [cliffState_val],
    htwirl_diag 0, htwirl_diag 1,
    congrArg Density.val unitaryTwirled_cliffState,
    hgap, nonmonomial_face_violates_epistemic_bell.2.2.1⟩

/-- **Tier-2 Face:** static symmetry tomography exposing both the raw face state `ρ_F`
(`false`) and the symmetry-twirled face state `τ_F` (`true`). -/
def symmetryTomographyFace (Y : Type) : Face where
  Q := Bool × Matrix Y Y ℂ
  A := ℂ

/-- Stationary exterior coalgebra exposing `(ρ_F, τ_F)` across `symmetryTomographyFace Y`. -/
def symmetryFaceSystem {Y : Type} [Fintype Y] [DecidableEq Y] (ρ τ : Density Y) :
    FaceSystem (symmetryTomographyFace Y) where
  State := Unit
  init := ()
  step _ q := ((), ((if q.1 then τ.val else ρ.val) * q.2).trace)

/-- **Tier-2 Exact Faithfulness:** passive (and full) operational equivalence across
`symmetryTomographyFace Y` determines both `ρ_F` and `τ_F` uniquely (hence `S_F`, `C_F`,
and `A_F = S(τ_F) - S(ρ_F)` are derived face invariants). -/
theorem symmetryFace_eq_iff_passiveFaceEquiv {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρ₁ τ₁ ρ₂ τ₂ : Density Y} :
    FaceEquiv (PassiveProtocols (symmetryTomographyFace Y))
      (symmetryFaceSystem ρ₁ τ₁) (symmetryFaceSystem ρ₂ τ₂) ↔
      ρ₁ = ρ₂ ∧ τ₁ = τ₂ := by
  constructor
  · intro h
    constructor
    · apply Density.ext; ext i j
      let P : Protocol (symmetryTomographyFace Y) Unit :=
        ⟨(), fun _ => (false, Matrix.single j i (1 : ℂ)), fun _ _ => ()⟩
      have h0 := congrArg Prod.snd (h Unit P (fun _ _ => rfl) 0)
      dsimp only [transcript, run, symmetryFaceSystem, P] at h0
      rwa [trace_mul_single, trace_mul_single] at h0
    · apply Density.ext; ext i j
      let P : Protocol (symmetryTomographyFace Y) Unit :=
        ⟨(), fun _ => (true, Matrix.single j i (1 : ℂ)), fun _ _ => ()⟩
      have h0 := congrArg Prod.snd (h Unit P (fun _ _ => rfl) 0)
      dsimp only [transcript, run, symmetryFaceSystem, P] at h0
      rwa [trace_mul_single, trace_mul_single] at h0
  · rintro ⟨rfl, rfl⟩
    exact faceEquiv_refl _ _

/-- **Tier-2 Conditional Separation:** on `symmetryTomographyFace (Fin 2)`, every
fixed-point-free monomial bulk (`∀ y, 2 ≤ |G • y|`) is separated from `(cliffRep, cliffState)`
by passive protocols. -/
theorem symmetryFace_separates_fpf_monomial_from_cliff
    {G B : Type} [Group G] [Fintype G] [MulAction G (Fin 2)]
    [Fintype B] [DecidableEq B]
    (ωY : G → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
    (hf : ∀ y : Fin 2, 2 ≤ (Finset.univ.image fun g : G => g • y).card)
    (σ : Density (Fin 2 × B)) :
    ¬ FaceEquiv (PassiveProtocols (symmetryTomographyFace (Fin 2)))
      (symmetryFaceSystem (traceRightDensity σ) (monomialTwirled G ωY hωY (traceRightDensity σ)))
      (symmetryFaceSystem cliffState (unitaryTwirled cliffRep cliffRep_unitary cliffState)) := by
  intro heq
  obtain ⟨hρ, hτ⟩ := symmetryFace_eq_iff_passiveFaceEquiv.mp heq
  have hgap : 0 < faceMonomialAsymmetry G ωY hωY (traceRightDensity σ) :=
    (monomial_asymmetry_gap_of_faceEquiv ωY hωY hf σ
      (by rw [hρ]; exact faceEquiv_refl _ _)).1
  have hzero : faceMonomialAsymmetry G ωY hωY (traceRightDensity σ) = 0 := by
    rw [faceMonomialAsymmetry, hτ, hρ, unitaryTwirled_cliffState, sub_self]
  linarith

/-- Trivial group action of `Unit` (1-element group) on any type `Y`. -/
@[instance_reducible]
def trivialMulAction (Y : Type) : MulAction Unit Y where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Embed a face state `ρ : Density Y` as a bulk state on `Y × Unit` with `Tr_Unit σ = ρ`. -/
noncomputable def liftUnitBulk {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Density Y) :
    Density (Y × Unit) where
  val := ρ.val.submatrix Prod.fst Prod.fst
  posSemidef := ρ.posSemidef.submatrix Prod.fst
  trace_eq_one := by
    have htr := ρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_prod_type_right] using htr

theorem traceRightDensity_liftUnitBulk {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Density Y) :
    traceRightDensity (liftUnitBulk ρ) = ρ := by
  apply Density.ext
  ext i j
  simp [traceRightDensity, traceRight_apply, liftUnitBulk, Matrix.submatrix_apply]

/-- **Tier-2 Negative Control (Static `(ρ_F, τ_F)` is still blind to the trivial group `G = 1`):**
The trivial monomial bulk `(G = Unit, ωY = 1, σ = liftUnitBulk cliffState)` produces the exact
same `(ρ_F, τ_F) = (cliffState, cliffState)` pair and is `FullFaceEquiv` to
`(cliffRep, cliffState)` across `symmetryTomographyFace (Fin 2)`. -/
theorem symmetryFace_blind_to_trivial_monomial :
    let _ : MulAction Unit (Fin 2) := trivialMulAction (Fin 2)
    let ω1 : Unit → Fin 2 → ℂ := fun _ _ => 1
    let hω1 : ∀ g y, ‖ω1 g y‖ = 1 := fun _ _ => by simp [ω1]
    let σ : Density (Fin 2 × Unit) := liftUnitBulk cliffState
    FullFaceEquiv
      (symmetryFaceSystem (traceRightDensity σ) (monomialTwirled Unit ω1 hω1 (traceRightDensity σ)))
      (symmetryFaceSystem cliffState (unitaryTwirled cliffRep cliffRep_unitary cliffState)) := by
  intro _ ω1 hω1 σ
  have htr : traceRightDensity σ = cliffState := traceRightDensity_liftUnitBulk cliffState
  have htw : monomialTwirled Unit ω1 hω1 cliffState = cliffState := by
    apply Density.ext; ext i j
    change monomialTwirl Unit ω1 cliffState.val i j = cliffState.val i j
    rw [monomialTwirl_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, ω1, star_one, mul_one]
    rfl
  rw [htr, htw, unitaryTwirled_cliffState]
  exact faceEquiv_refl _ _

/-- **Tier-3 Face (Interactive Epistemic Bell Face):**
- `(none, O)` queries the bulk's emitted face state `Tr(ρ_F * O)`;
- `(some ρ_probe, O)` interactively probes the exterior's face symmetry-twirling channel
  `Tr(Φ_G(ρ_probe) * O)`. -/
def epistemicBellFace (Y : Type) [Fintype Y] [DecidableEq Y] : Face where
  Q := Option (Density Y) × Matrix Y Y ℂ
  A := ℂ

/-- Stationary exterior coalgebra exposing `(ρ_F, Φ_G)` across `epistemicBellFace Y`. -/
def epistemicBellFaceSystem {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : Density Y) (Φ : Density Y → Density Y) :
    FaceSystem (epistemicBellFace Y) where
  State := Unit
  init := ()
  step _ q := ((), (Option.elim q.1 ρ.val (fun ρ_probe => (Φ ρ_probe).val) * q.2).trace)

/-- **Tier-3 Exact Faithfulness:** passive (and full) operational equivalence across
`epistemicBellFace Y` determines both the emitted face state `ρ_F` and the entire symmetry
twirl channel `Φ_G`. -/
theorem epistemicBellFace_eq_iff_passiveFaceEquiv {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρ₁ ρ₂ : Density Y} {Φ₁ Φ₂ : Density Y → Density Y} :
    FaceEquiv (PassiveProtocols (epistemicBellFace Y))
      (epistemicBellFaceSystem ρ₁ Φ₁) (epistemicBellFaceSystem ρ₂ Φ₂) ↔
      ρ₁ = ρ₂ ∧ Φ₁ = Φ₂ := by
  constructor
  · intro h
    constructor
    · apply Density.ext; ext i j
      let P : Protocol (epistemicBellFace Y) Unit :=
        ⟨(), fun _ => (none, Matrix.single j i (1 : ℂ)), fun _ _ => ()⟩
      have h0 := congrArg Prod.snd (h Unit P (fun _ _ => rfl) 0)
      dsimp only [transcript, run, epistemicBellFaceSystem, P, Option.elim] at h0
      rwa [trace_mul_single, trace_mul_single] at h0
    · funext ρ_probe
      apply Density.ext; ext i j
      let P : Protocol (epistemicBellFace Y) Unit :=
        ⟨(), fun _ => (some ρ_probe, Matrix.single j i (1 : ℂ)), fun _ _ => ()⟩
      have h0 := congrArg Prod.snd (h Unit P (fun _ _ => rfl) 0)
      dsimp only [transcript, run, epistemicBellFaceSystem, P, Option.elim] at h0
      rwa [trace_mul_single, trace_mul_single] at h0
  · rintro ⟨rfl, rfl⟩
    exact faceEquiv_refl _ _

/-- Factorized monomial bulk exterior embedded on `epistemicBellFace Y`. -/
noncomputable def bulkBellSystem {G Y B : Type} [Group G] [Fintype G]
    [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    [MulAction G Y]
    (σ : Density (Y × B)) (ωY : G → Y → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1) :
    FaceSystem (epistemicBellFace Y) :=
  epistemicBellFaceSystem (traceRightDensity σ) (monomialTwirled G ωY hωY)

/-- Non-monomial `(3, 4, 5)` reflection exterior `(cliffRep, cliffState)` on
`epistemicBellFace (Fin 2)`. -/
noncomputable def cliffBellSystem : FaceSystem (epistemicBellFace (Fin 2)) :=
  epistemicBellFaceSystem cliffState (unitaryTwirled cliffRep cliffRep_unitary)

private theorem monomialTwirl_fixed_basis_diag {G Y : Type} [Group G] [Fintype G]
    [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (ωY : G → Y → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
    {y : Y} (hfix : ∀ g : G, g • y = y) :
    (monomialTwirled G ωY hωY (basisState y)).val y y = 1 := by
  change monomialTwirl G ωY (basisState y).val y y = 1
  rw [monomialTwirl_apply]
  have hunit : ∀ g : G, ωY g y * star (ωY g y) = 1 := fun g => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hωY g y]
    norm_num
  have hterm : ∀ g : G,
      ωY g (g⁻¹ • y) * (basisState y).val (g⁻¹ • y) (g⁻¹ • y) * star (ωY g (g⁻¹ • y)) = 1 := fun g => by
    rw [hfix g⁻¹]
    simp only [basisState_val, and_self, ↓reduceIte, mul_one]
    exact hunit g
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hG]

private theorem cliffRep_twirl_basis_diag (y : Fin 2) :
    (unitaryTwirled cliffRep cliffRep_unitary (basisState y)).val y y = 17 / 25 := by
  change unitaryTwirl cliffRep (basisState y).val y y = 17 / 25
  have hperm_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hswap_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have hswap_rep : cliffRep (Equiv.swap 0 1) = cliffMat := by
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    simp [cliffRep, hne]
  have htw : unitaryTwirl cliffRep (basisState y).val =
      ((2 : ℂ)⁻¹) • ((basisState y).val + cliffMat * (basisState y).val * cliffMat) := by
    simp only [unitaryTwirl, LinearMap.smul_apply, hperm_univ, Finset.sum_pair hswap_ne, hcard,
      LinearMap.add_apply, conjMap_apply, map_one, hswap_rep, cliffMat_conjTranspose,
      conjTranspose_one, one_mul, mul_one, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Nat.cast_ofNat]
  rw [htw]
  fin_cases y <;>
    norm_num [cliffMat, basisState_val, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- **Unconditional Cliff B Separation on `epistemicBellFace (Fin 2)` (ZERO orbit-size promise):**
For **every** finite group `G` (including `G = 1`), every action on `Fin 2` and `B`, every
unit phases `ωY, ωB`, and every bulk state `σ : Density (Fin 2 × B)`, the monomial bulk
system is strictly separated from `cliffBellSystem` even under `PassiveProtocols` (and hence
`¬ FullFaceEquiv`).
- If `G` fixes some `y : Fin 2`, separated at tick 0 on `(some (basisState y), (basisState y).val)`
  via `1 ≠ 17 / 25`.
- If `G` fixes no `y : Fin 2`, every orbit has size `≥ 2`, contradicting the monomial epistemic
  Bell inequality `log 2 ≤ C_F + A_F + S_F` against `cliffState`'s violation `< log 2`. -/
theorem epistemicBellFace_unconditional_cliff_separation
    {G B : Type} [Group G] [Fintype G] [MulAction G (Fin 2)] [MulAction G B]
    [Fintype B] [DecidableEq B]
    (ωY : G → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
    (σ : Density (Fin 2 × B)) :
    ¬ FaceEquiv (PassiveProtocols (epistemicBellFace (Fin 2)))
        (bulkBellSystem σ ωY hωY) cliffBellSystem := by
  intro heq
  obtain ⟨hρ, hΦ⟩ := epistemicBellFace_eq_iff_passiveFaceEquiv.mp heq
  by_cases hfix : ∃ y : Fin 2, ∀ g : G, g • y = y
  · obtain ⟨y, hy⟩ := hfix
    have hdiag := congrFun (congrFun (congrArg Density.val (congrFun hΦ (basisState y))) y) y
    rw [monomialTwirl_fixed_basis_diag ωY hωY hy, cliffRep_twirl_basis_diag y] at hdiag
    norm_num at hdiag
  · push Not at hfix
    have hf : ∀ y : Fin 2, 2 ≤ (Finset.univ.image fun g : G => g • y).card := fun y => by
      obtain ⟨g, hgy⟩ := hfix y
      have hsub : ({y, g • y} : Finset (Fin 2)) ⊆ Finset.univ.image (fun h : G => h • y) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul G _⟩
        · exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
      have hcard : ({y, g • y} : Finset (Fin 2)).card = 2 := Finset.card_pair hgy.symm
      simpa [hcard] using Finset.card_le_card hsub
    have hgap := (monomial_asymmetry_gap_of_faceEquiv ωY hωY hf σ
      (by rw [hρ]; exact faceEquiv_refl _ _)).1
    have htw : monomialTwirled G ωY hωY (traceRightDensity σ) = cliffState := by
      rw [hρ, congrFun hΦ cliffState, unitaryTwirled_cliffState]
    have hzero : faceMonomialAsymmetry G ωY hωY (traceRightDensity σ) = 0 := by
      rw [faceMonomialAsymmetry, htw, hρ, sub_self]
    linarith

end CliffB

end Synora
