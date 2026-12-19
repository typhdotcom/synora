import Anamnesis.Diagonal
import Anamnesis.Entropy
import Anamnesis.Marginal
import Anamnesis.Markov
import Anamnesis.Models.FairBits
import Anamnesis.Models.WState
import Incomplete.ClEnv
import Incomplete.Obj.BChecker
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Computability.Partrec
import Merismos.Family
import Parallaxis.QuantumRadial
import Pege.QuantumLedger
import Synora.AbelianCompactionDefs
import Synora.Basic
import Synora.CliffADefs
import Synora.ClockCatalysisDefs
import Synora.CoprimeCatalysisDefs
import Synora.HopfDefs
import Synora.IncompleteDefs
import Synora.LogicDefs
import Synora.QuantumCatalysisDefs
import Synora.QuantumGainDefs
import Synora.ReadMoveReciprocityDefs

/-!
# Headline theorems

Independent verification interface for the main theorems of Synora.
Every challenged proof lives strictly outside `Challenge.lean`'s imports.
-/

namespace Headline

open Matrix Synora Merismos Anamnesis Pege NormedSpace Parallaxis.Quantum Incomplete Incomplete.Obj Lean4Lean
open scoped ComplexOrder commutatorElement

/-- Face bisimulation implies full operational equivalence across all adaptive
protocols, equivalence is monotone under protocol restriction, and passive
observation is strictly coarser than 1-bit participatory probing. -/
theorem face_bisimulation_sound_and_passive_separation :
    (∀ (F : Face) (U₁ U₂ : FaceSystem F), Nonempty (Bisim U₁ U₂) → FullFaceEquiv U₁ U₂) ∧
    (∀ (F : Face) (C₁ C₂ : ProtocolClass F) (U₁ U₂ : FaceSystem F),
      (∀ M P, C₁ M P → C₂ M P) → FaceEquiv C₂ U₁ U₂ → FaceEquiv C₁ U₁ U₂) ∧
    (∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FullFaceEquiv U₁ U₂) := by
  sorry

/-- **Open-loop completeness & exact three-regime memory taxonomy:**
1. **`k = ∞` (Unrestricted memory):** on deterministic faces, open-loop equivalence coincides
   with both `FullFaceEquiv` and `Nonempty (Bisim U V)`.
2. **`k = 1` (Three-way collapse):** passive observation, 1-state open-loop probing, and
   1-state closed-loop feedback coincide universally across every face `F` and pair `U, V`.
3. **Passive vs. open-loop:** passive observation is strictly coarser than open-loop probing.
4. **`k ≥ 2` (Sharp equal-budget separation) & `k > 0` memory price:** for every `k > 0`,
   there is a binary face pair indistinguishable under all open-loop protocols with `≤ k`
   states and all `1`-state protocols, yet separated both by a `2`-state closed-loop feedback
   protocol and by a `(k + 1)`-state open-loop protocol; in particular, for every `k ≥ 2`,
   equal-budget closed-loop feedback (`MemoryAtMost k`) strictly separates what equal-budget
   open-loop (`OpenLoop ∧ MemoryAtMost k`) cannot. -/
theorem open_loop_bisim_and_feedback_memory_gap :
    let OpenLoop : ∀ F : Face, ProtocolClass F :=
      fun _ _ P => ∀ m a b, P.update m a = P.update m b
    let MemoryAtMost : ∀ F : Face, Nat → ProtocolClass F :=
      fun _ k M _ => ∃ f : M → Fin k, ∀ x y, f x = f y → x = y
    (∀ (F : Face) (U V : FaceSystem F),
      (FaceEquiv (OpenLoop F) U V ↔ Nonempty (Bisim U V)) ∧
      (FaceEquiv (OpenLoop F) U V ↔ FullFaceEquiv U V)) ∧
    (∀ (F : Face) (U V : FaceSystem F),
      (FaceEquiv (PassiveProtocols F) U V ↔
        FaceEquiv (fun M P => OpenLoop F M P ∧ MemoryAtMost F 1 M P) U V) ∧
      (FaceEquiv (fun M P => OpenLoop F M P ∧ MemoryAtMost F 1 M P) U V ↔
        FaceEquiv (MemoryAtMost F 1) U V)) ∧
    (∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FaceEquiv (OpenLoop F) U₁ U₂) ∧
    (∀ k : Nat, 0 < k →
      ∃ (U₁ U₂ : FaceSystem ⟨Bool, Bool⟩),
        FaceEquiv (fun M P => OpenLoop ⟨Bool, Bool⟩ M P ∧ MemoryAtMost ⟨Bool, Bool⟩ k M P) U₁ U₂ ∧
        FaceEquiv (MemoryAtMost ⟨Bool, Bool⟩ 1) U₁ U₂ ∧
        ¬ FaceEquiv (MemoryAtMost ⟨Bool, Bool⟩ 2) U₁ U₂ ∧
        ¬ FaceEquiv (fun M P => OpenLoop ⟨Bool, Bool⟩ M P ∧
            MemoryAtMost ⟨Bool, Bool⟩ (k + 1) M P) U₁ U₂) ∧
    (∀ k : Nat, 2 ≤ k →
      ∃ (U₁ U₂ : FaceSystem ⟨Bool, Bool⟩),
        FaceEquiv (fun M P => OpenLoop ⟨Bool, Bool⟩ M P ∧ MemoryAtMost ⟨Bool, Bool⟩ k M P) U₁ U₂ ∧
        ¬ FaceEquiv (MemoryAtMost ⟨Bool, Bool⟩ k) U₁ U₂) := by
  sorry

/-- **Quantum Read–Move Reciprocity:**
For every finite-dimensional observable algebra `D` on nonempty `n` and every
Hermitian Hamiltonian `H`, moving `D`, failing to split in `D + D'`, and
distinguishing two `D'`-agreeing density operators across the exterior face
(under arbitrary adaptive protocols with local kicks `W ∈ D'`, dwell times `t`,
and measurements `O ∈ D'`) are strictly equivalent. -/
theorem quantum_read_move_reciprocity
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Alg n) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    let F : Face :=
      ⟨{W : Matrix.unitaryGroup n ℂ // (W : Matrix n n ℂ) ∈ commutant D} ×
        ℝ × {O : Matrix n n ℂ // O ∈ commutant D}, ℂ⟩
    let sys : Density n → FaceSystem F := fun ρ₀ =>
      { State := Matrix n n ℂ
        init := ρ₀.val
        step := fun M ⟨W, t, O⟩ =>
          let U := exp (-(t • (Complex.I • H))) * (W.1 : Matrix n n ℂ)
          let M' := U * M * Uᴴ
          (M', (M' * O.1).trace) }
    ((∀ t : ℝ, ∀ X ∈ D,
        exp (t • (Complex.I • H)) * X * exp (-(t • (Complex.I • H))) ∈ D) ↔
      (∃ A ∈ D, ∃ B ∈ commutant D, H = A + B)) ∧
    ((∀ t : ℝ, ∀ X ∈ D,
        exp (t • (Complex.I • H)) * X * exp (-(t • (Complex.I • H))) ∈ D) ↔
      (∀ ρ₁ ρ₂ : Density n,
        (∀ O ∈ commutant D, (ρ₁.val * O).trace = (ρ₂.val * O).trace) →
        FullFaceEquiv (sys ρ₁) (sys ρ₂))) := by
  sorry

/-- **Intrinsic Epistemic Bell Inequality & Three-Tier Cliff B Face Hierarchy:**
1. Every monomial bulk exterior `(G, Y × B, ωY ⊗ ωB)` contracts coherence across `Tr_B`,
   pushes forward monomial twirling, and obeys `Real.log fF ≤ C_F + A_F + S_F` on `F`.
2. **Tier 1 (Raw `tomographyFace`):** conditional cost bound for a known fixed-point-free
   monomial action on `cliffState`, paired with the negative control showing `(Perm (Fin 2),
   ωY = 1, cliffState)` is `FullFaceEquiv` to `(cliffRep, cliffState)` despite shifting the
   diagonal from `(4/5, 1/5)` to `(1/2, 1/2)` (`A_F > 0` vs. `A_F = 0`).
3. **Tier 2 (Static `symmetryTomographyFace` `(ρ_F, τ_F)`):** separates fixed-point-free
   monomial bulks from `(cliffRep, cliffState)`, paired with the negative control showing the
   trivial monomial bulk `(G = Unit, ωY = 1, cliffState ⊗ ρ_B)` is still `FullFaceEquiv` to
   `(cliffRep, cliffState)`.
4. **Tier 3 (Interactive `epistemicBellFace` `(ρ_F, Φ_G)`):** unconditionally separates EVERY
   factorized monomial bulk (for every finite group `G`, including `G = 1`, with zero
   orbit-size promise) from `(cliffRep, cliffState)` even under `PassiveProtocols`. -/
theorem intrinsic_epistemic_bell_and_cliff_b :
    (∀ {G Y B : Type} [Group G] [Fintype G]
        [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
        [MulAction G Y] [MulAction G B]
        (ωY : G → Y → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
        (ωB : G → B → ℂ) (_ : ∀ g b, ‖ωB g b‖ = 1)
        (ρ : Density (Y × B)) (T : Set Y)
        (_ : ∀ (g : G) y, y ∉ T → g • y ∉ T)
        (_ : ∀ y b, y ∉ T → ρ.val (y, b) (y, b) = 0)
        {fF : ℕ} (_ : ∀ y ∈ T, fF ≤ (Finset.univ.image fun g : G => g • y).card),
      let ρF := traceRightDensity ρ
      let ωBulk : G → Y × B → ℂ := fun g p => ωY g p.1 * ωB g p.2
      (vonNeumannEntropy (dephased ρF) - vonNeumannEntropy ρF ≤
        vonNeumannEntropy (dephased ρ) - vonNeumannEntropy ρ) ∧
      traceRight (monomialTwirl G ωBulk ρ.val) = monomialTwirl G ωY ρF.val ∧
      Real.log fF ≤
        (vonNeumannEntropy (dephased ρF) - vonNeumannEntropy ρF) +
        (vonNeumannEntropy (monomialTwirled G ωY hωY ρF) - vonNeumannEntropy ρF) +
        vonNeumannEntropy ρF) ∧
    ((∀ x : Fin 2, ∃ g : Equiv.Perm (Fin 2),
        cliffRep g * (basisState x).val * (cliffRep g)ᴴ ≠ (basisState x).val) ∧
      vonNeumannEntropy cliffState = 0 ∧
      vonNeumannEntropy (unitaryTwirled cliffRep cliffRep_unitary cliffState) -
        vonNeumannEntropy cliffState = 0 ∧
      (vonNeumannEntropy (dephased cliffState) - vonNeumannEntropy cliffState) +
        (vonNeumannEntropy (unitaryTwirled cliffRep cliffRep_unitary cliffState) -
          vonNeumannEntropy cliffState) +
        vonNeumannEntropy cliffState < Real.log 2 ∧
      ∀ {G B : Type} [Group G] [Fintype G] [MulAction G (Fin 2)]
          [Fintype B] [DecidableEq B]
          (ωY : G → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
          (_ : ∀ y : Fin 2, 2 ≤ (Finset.univ.image fun g : G => g • y).card)
          (σ : Density (Fin 2 × B)),
        let F : Face := ⟨Matrix (Fin 2) (Fin 2) ℂ, ℂ⟩
        let sys : Density (Fin 2) → FaceSystem F := fun ρ =>
          ⟨Unit, (), fun _ (O : Matrix (Fin 2) (Fin 2) ℂ) => ((), (ρ.val * O).trace)⟩
        FaceEquiv (PassiveProtocols F) (sys (traceRightDensity σ)) (sys cliffState) →
          0 < vonNeumannEntropy (monomialTwirled G ωY hωY (traceRightDensity σ)) -
            vonNeumannEntropy (traceRightDensity σ)) ∧
    (let ω1 : Equiv.Perm (Fin 2) → Fin 2 → ℂ := fun _ _ => 1
      let hω1 : ∀ g y, ‖ω1 g y‖ = 1 := fun _ _ => by simp [ω1]
      cliffState.val 0 0 = 4 / 5 ∧ cliffState.val 1 1 = 1 / 5 ∧
      (monomialTwirled (Equiv.Perm (Fin 2)) ω1 hω1 cliffState).val 0 0 = 1 / 2 ∧
      (monomialTwirled (Equiv.Perm (Fin 2)) ω1 hω1 cliffState).val 1 1 = 1 / 2 ∧
      (unitaryTwirled cliffRep cliffRep_unitary cliffState).val = cliffState.val ∧
      0 < vonNeumannEntropy (monomialTwirled (Equiv.Perm (Fin 2)) ω1 hω1 cliffState) -
        vonNeumannEntropy cliffState) ∧
    (let Fsym : Face := ⟨Bool × Matrix (Fin 2) (Fin 2) ℂ, ℂ⟩
      let symSys : Density (Fin 2) → Density (Fin 2) → FaceSystem Fsym := fun ρ τ =>
        ⟨Unit, (), fun _ q => ((), ((if q.1 then τ.val else ρ.val) * q.2).trace)⟩
      (∀ {G B : Type} [Group G] [Fintype G] [MulAction G (Fin 2)]
          [Fintype B] [DecidableEq B]
          (ωY : G → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
          (_ : ∀ y : Fin 2, 2 ≤ (Finset.univ.image fun g : G => g • y).card)
          (σ : Density (Fin 2 × B)),
        ¬ FaceEquiv (PassiveProtocols Fsym)
            (symSys (traceRightDensity σ) (monomialTwirled G ωY hωY (traceRightDensity σ)))
            (symSys cliffState (unitaryTwirled cliffRep cliffRep_unitary cliffState))) ∧
      (∃ (m : MulAction Unit (Fin 2)) (ωY : Unit → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
          (σ : Density (Fin 2 × Unit)),
        let _ : MulAction Unit (Fin 2) := m
        FullFaceEquiv
          (symSys (traceRightDensity σ) (monomialTwirled Unit ωY hωY (traceRightDensity σ)))
          (symSys cliffState (unitaryTwirled cliffRep cliffRep_unitary cliffState)))) ∧
    (∀ {G B : Type} [Group G] [Fintype G] [MulAction G (Fin 2)]
        [Fintype B] [DecidableEq B]
        (ωY : G → Fin 2 → ℂ) (hωY : ∀ g y, ‖ωY g y‖ = 1)
        (σ : Density (Fin 2 × B)),
      let Fbell : Face := ⟨Option (Density (Fin 2)) × Matrix (Fin 2) (Fin 2) ℂ, ℂ⟩
      let bellSys : Density (Fin 2) → (Density (Fin 2) → Density (Fin 2)) → FaceSystem Fbell :=
        fun ρ Φ =>
          ⟨Unit, (), fun _ q =>
            ((), (Option.elim q.1 ρ.val (fun ρ_probe => (Φ ρ_probe).val) * q.2).trace)⟩
      ¬ FaceEquiv (PassiveProtocols Fbell)
          (bellSys (traceRightDensity σ) (monomialTwirled G ωY hωY))
          (bellSys cliffState (unitaryTwirled cliffRep cliffRep_unitary))) := by
  sorry

/-- **Intrinsic Hopf Twirls & Four-Step Operational Hierarchy (`D₄ / Q₈ / H₈` across `Synora.Face`):**
1. **Intrinsic Sweedler `H₈` Haar-Integral Twirl & Full CPTP (`Anamnesis.IsChannel`):** the true
   non-cocommutative Sweedler Hopf Haar-integral adjoint action `Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})`
   (`h8HaarTwirl n`, with `Λ = (1/8)(1 + x + y + xy)(1 + z)`) coincides identically with the
   intrinsic 4-term generator twirl `h8Twirl n` from `h8X n, h8Z n` (not defined via `U_n`) for
   every `n : ℕ`, and the linear maps `d4TwirlMap n`, `q8TwirlMap n`, `h8TwirlMap n` agree with
   `d4Twirl n`, `q8Twirl n`, `h8Twirl n` on all matrices and satisfy `Anamnesis.IsChannel`
   (complete positivity under arbitrary finite ancillas and trace preservation on the full matrix
   algebra).
2. **All-`n` Local-Gauge Conjugation & `D₄ ≡ Q₈` on `E^{⊗n}`:** for every `n : ℕ`, there exists a
   diagonal local product unitary `U = ⨂_{k < n} diag(1, φ_k)` conjugating both the `H₈`
   commutant onto `D₄`/`Q₈` AND the intrinsic channel `h8Twirl n` onto `d4Twirl n`, yielding
   all-`n` unaligned `FullFaceEquiv` on `Density (Bits n)` while `D₄ ≡ Q₈` holds for all `n`.
3. **Copy-Number Floor (`n* = 2`):** at `n = 1` copy, all three twirls collapse to complete
   depolarization and are `FullFaceEquiv` on `Density (Bits 1)` for arbitrary protocol memory `M`.
4. **Aligned `n = 2` Physical-State Separation:** on `Density (Bits 2)` (with aligned copies, an
   external alignment resource separate from protocol memory `M`), `H₈` separates from `D₄ ≡ Q₈`
   under a constant 1-state (`Unit`) `PassiveProtocols` query on both the singlet `|Ψ⁻⟩⟨Ψ⁻|`
   (`swap2` shadow `-1` vs. `0`, fidelity `1` vs. `1/2`) and the unentangled aligned product
   `|++⟩⟨++|` (`swap2` shadow `1` vs. `1/2`), matching `swap2`'s commutation with `D₄`/`Q₈` and
   non-commutation with `Δ^{(2)}(z)`.
5. **Vacuum-Sector Coherence (`Density (Unit ⊕ Bits 2)`):** `d4VacTwirlMap`, `q8VacTwirlMap`, and
   `h8VacTwirlMap` agree on all matrices with `d4VacTwirl`, `q8VacTwirl`, and
   `h8VacTwirl = h8VacHaarTwirl` (exact Sweedler Haar twirl on `ε ⊕ Δ^{(2)}`), satisfy
   `Anamnesis.IsChannel` (complete positivity under arbitrary finite ancillas and full-algebra
   trace preservation), and complete the `D₄ / Q₈ / H₈` triangle via `|ψ_Φ⟩` and `|ψ_Ψ⟩`
   (fidelities `(1, 1/2)` for `D₄`, `(1/2, 1)` for `Q₈`, `(1, 3/8)` for `H₈`), separating all
   three pairs under 1-state `PassiveProtocols`. -/
theorem hopf_all_n_local_gauge_and_swap_horizon :
    (∀ (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ),
      h8HaarTwirl n X = h8Twirl n X ∧ q8Twirl n X = d4Twirl n X ∧
      d4TwirlMap n X = d4Twirl n X ∧ q8TwirlMap n X = q8Twirl n X ∧
      h8TwirlMap n X = h8Twirl n X) ∧
    (∀ n : ℕ,
      IsChannel (d4TwirlMap n) ∧ IsChannel (q8TwirlMap n) ∧ IsChannel (h8TwirlMap n) ∧
      (∀ (ιE : Type) [Fintype ιE] [DecidableEq ιE]
          (M : Matrix (ιE × Bits n) (ιE × Bits n) ℂ), M.PosSemidef →
        (ampliate ιE (d4TwirlMap n) M).PosSemidef ∧
        (ampliate ιE (q8TwirlMap n) M).PosSemidef ∧
        (ampliate ιE (h8TwirlMap n) M).PosSemidef) ∧
      (∀ X : Matrix (Bits n) (Bits n) ℂ,
        (d4Twirl n X).trace = X.trace ∧
        (q8Twirl n X).trace = X.trace ∧
        (h8Twirl n X).trace = X.trace)) ∧
    (∀ n : ℕ, ∃ (φ : Fin n → Fin 2 → ℂ),
      (∀ k b, φ k b * star (φ k b) = 1) ∧
      let U : Matrix (Bits n) (Bits n) ℂ := Matrix.diagonal fun a => ∏ k : Fin n, φ k (a k)
      let Fn : Face := ⟨Density (Bits n) × Matrix (Bits n) (Bits n) ℂ, ℂ⟩
      let sysN : (Matrix (Bits n) (Bits n) ℂ → Matrix (Bits n) (Bits n) ℂ) → FaceSystem Fn :=
        fun Phi => ⟨Unit, (), fun _ q => ((), (Phi q.1.val * q.2).trace)⟩
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ M : Matrix (Bits n) (Bits n) ℂ,
        (h8X n * M = M * h8X n ∧ h8Y n * M = M * h8Y n ∧ h8Z n * M = M * h8Z n) ↔
          (d4R n * (U * M * Uᴴ) = (U * M * Uᴴ) * d4R n ∧
            d4S n * (U * M * Uᴴ) = (U * M * Uᴴ) * d4S n)) ∧
      (∀ X : Matrix (Bits n) (Bits n) ℂ,
        U * h8Twirl n X * Uᴴ = d4Twirl n (U * X * Uᴴ)) ∧
      FullFaceEquiv
        (sysN fun X => U * h8Twirl n (Uᴴ * X * U) * Uᴴ) (sysN (d4Twirl n)) ∧
      FullFaceEquiv (sysN (d4Twirl n)) (sysN (q8Twirl n))) ∧
    (∀ (n : ℕ) (M : Matrix (Bits n) (Bits n) ℂ),
      (d4R n * M = M * d4R n ∧ d4S n * M = M * d4S n) ↔
        (q8I n * M = M * q8I n ∧ q8J n * M = M * q8J n)) ∧
    (let F1 : Face := ⟨Density (Bits 1) × Matrix (Bits 1) (Bits 1) ℂ, ℂ⟩
      let sys1 : (Matrix (Bits 1) (Bits 1) ℂ → Matrix (Bits 1) (Bits 1) ℂ) → FaceSystem F1 :=
        fun Phi => ⟨Unit, (), fun _ q => ((), (Phi q.1.val * q.2).trace)⟩
      (∀ X : Matrix (Bits 1) (Bits 1) ℂ,
        d4Twirl 1 X = ((2 : ℂ)⁻¹ * X.trace) • 1 ∧
        q8Twirl 1 X = d4Twirl 1 X ∧
        h8Twirl 1 X = d4Twirl 1 X) ∧
      FullFaceEquiv (sys1 (d4Twirl 1)) (sys1 (q8Twirl 1)) ∧
      FullFaceEquiv (sys1 (d4Twirl 1)) (sys1 (h8Twirl 1))) ∧
    ((d4R 2 * swap2 = swap2 * d4R 2 ∧ d4S 2 * swap2 = swap2 * d4S 2) ∧
      (q8I 2 * swap2 = swap2 * q8I 2 ∧ q8J 2 * swap2 = swap2 * q8J 2) ∧
      h8Z 2 * swap2 ≠ swap2 * h8Z 2 ∧
      let F2 : Face := ⟨Density (Bits 2) × Matrix (Bits 2) (Bits 2) ℂ, ℂ⟩
      let sys2 : (Matrix (Bits 2) (Bits 2) ℂ → Matrix (Bits 2) (Bits 2) ℂ) → FaceSystem F2 :=
        fun Phi => ⟨Unit, (), fun _ q => ((), (Phi q.1.val * q.2).trace)⟩
      (∃ ρ_sing ρ_pp : Density (Bits 2),
        (∀ a b, ρ_pp.val a b = 1 / 4) ∧
        (d4Twirl 2 ρ_sing.val * swap2).trace = -1 ∧
        (h8Twirl 2 ρ_sing.val * swap2).trace = 0 ∧
        (d4Twirl 2 ρ_sing.val * ρ_sing.val).trace = 1 ∧
        (h8Twirl 2 ρ_sing.val * ρ_sing.val).trace = 1 / 2 ∧
        (d4Twirl 2 ρ_pp.val * swap2).trace = 1 ∧
        (h8Twirl 2 ρ_pp.val * swap2).trace = 1 / 2) ∧
      ¬ FaceEquiv (PassiveProtocols F2) (sys2 (d4Twirl 2)) (sys2 (h8Twirl 2))) ∧
    (let Fvac : Face :=
        ⟨Density (Unit ⊕ Bits 2) × Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ, ℂ⟩
      let sysVac :
          (Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ → Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) →
            FaceSystem Fvac :=
        fun Phi => ⟨Unit, (), fun _ q => ((), (Phi q.1.val * q.2).trace)⟩
      (∀ X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ,
        h8VacHaarTwirl X = h8VacTwirl X ∧
        d4VacTwirlMap X = d4VacTwirl X ∧
        q8VacTwirlMap X = q8VacTwirl X ∧
        h8VacTwirlMap X = h8VacTwirl X) ∧
      (IsChannel d4VacTwirlMap ∧ IsChannel q8VacTwirlMap ∧ IsChannel h8VacTwirlMap ∧
        (∀ (ιE : Type) [Fintype ιE] [DecidableEq ιE]
            (M : Matrix (ιE × (Unit ⊕ Bits 2)) (ιE × (Unit ⊕ Bits 2)) ℂ), M.PosSemidef →
          (ampliate ιE d4VacTwirlMap M).PosSemidef ∧
          (ampliate ιE q8VacTwirlMap M).PosSemidef ∧
          (ampliate ιE h8VacTwirlMap M).PosSemidef) ∧
        (∀ X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ,
          (d4VacTwirl X).trace = X.trace ∧
          (q8VacTwirl X).trace = X.trace ∧
          (h8VacTwirl X).trace = X.trace)) ∧
      (∃ ρ_Phi ρ_Psi : Density (Unit ⊕ Bits 2),
        (d4VacTwirl ρ_Phi.val * ρ_Phi.val).trace = 1 ∧
        (d4VacTwirl ρ_Psi.val * ρ_Psi.val).trace = 1 / 2 ∧
        (q8VacTwirl ρ_Phi.val * ρ_Phi.val).trace = 1 / 2 ∧
        (q8VacTwirl ρ_Psi.val * ρ_Psi.val).trace = 1 ∧
        (h8VacTwirl ρ_Phi.val * ρ_Phi.val).trace = 1 ∧
        (h8VacTwirl ρ_Psi.val * ρ_Psi.val).trace = 3 / 8) ∧
      ¬ FaceEquiv (PassiveProtocols Fvac) (sysVac d4VacTwirl) (sysVac q8VacTwirl) ∧
      ¬ FaceEquiv (PassiveProtocols Fvac) (sysVac d4VacTwirl) (sysVac h8VacTwirl) ∧
      ¬ FaceEquiv (PassiveProtocols Fvac) (sysVac q8VacTwirl) (sysVac h8VacTwirl)) := by
  sorry

/-- **Unified Adjoint-Recovery Law across `Synora.Face` (`RecoverySystem` + Petz & Friedman):**
1. **Universal `RecoverySystem` Law:** for every `RecoverySystem F C`, commutation descends to
   `FaceEquiv C`, recovery is idempotent on the commuting locus, exact source recovery holds iff
   `obs x` commutes and `x` lies in `recover '' {d | Commutes d}`, and every failure
   `recover (obs x) ≠ x` partitions into Regime I (face-audible holonomy) vs. Regime II
   (face-silent fiber multiplicity with a unique canonical fixed point).
2. **Quantum Petz (`petzFace`):** non-constant `RecoverySystem`, universal `Markov ↔ cmi = 0 ↔
   recover (compare ρ) = ρ` and `FullFaceEquiv ↔ IsStarNormal`, Regime I control at `Models.wState`,
   and Regime II control at `diagonalEmbed Models.indep` vs. `diagonalEmbed Models.corr`
   (`FullFaceEquiv`, star-normal, `recover ∘ compare` returns `indep`, `cmi` differs).
3. **Propositional Friedman (`logicRecoveryFace` & `logicFace`):** two-panel recovery face
   `⟨Form ⊕ Unit, Bool⟩` (`.inl φ`: `¬¬`-stabilized classical shadow; `.inr ()`: explicit global
   classical-validity query `∀ φ, CProv [] φ → T φ`), non-constant `RecoverySystem` over arbitrary
   contexts `Γ : List Form` with `rec` pinned on **every** context to the Friedman lift
   `Γ ↦ Γ.map (friedman .bot)` (eliminating lookup-table cheats), `[p₀]` vs. `[p₁]` lifting to
   `[¬¬p₀] ≠ [¬¬p₁]`, Regime I control at `CProv []` / `lem0` (`rec (logObs (logCTheory [])) =
   logITheory []`), Regime II control at `[¬¬p₀]` vs. `[p₀]` (`FullFaceEquiv`, distinct `IProv`
   theories, Friedman pullback returns `[¬¬p₀]` for both), plus Glivenko and
   `DragRecoverableProtocols` equivalence on `logicFace`. -/
theorem unified_petz_and_friedman_adjoint_recovery :
    (∀ {F : Face} {C : ProtocolClass F} (R : RecoverySystem F C),
      (∀ x : R.S, R.Commutes (R.obs x) ↔ FaceEquiv C (R.sys (R.recover (R.obs x))) (R.sys x)) ∧
      (∀ d : R.O, R.Commutes d → R.recover (R.obs (R.recover d)) = R.recover d) ∧
      (∀ x : R.S, R.recover (R.obs x) = x ↔
        R.Commutes (R.obs x) ∧ ∃ d : R.O, R.Commutes d ∧ R.recover d = x) ∧
      (∀ x : R.S, R.recover (R.obs x) ≠ x →
        (¬ R.Commutes (R.obs x) ∧ ¬ FaceEquiv C (R.sys (R.recover (R.obs x))) (R.sys x)) ∨
        (R.Commutes (R.obs x) ∧ FaceEquiv C (R.sys (R.recover (R.obs x))) (R.sys x) ∧
          R.recover (R.obs (R.recover (R.obs x))) = R.recover (R.obs x) ∧ x ≠ R.recover (R.obs x) ∧
          ∀ y : R.S, R.obs y = R.obs x → R.recover (R.obs y) = y → y = R.recover (R.obs x)))) ∧
    (∀ {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA]
        [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
        (ρ : Density (ιA × ιB × ιC)),
      let petzSys : Density (ιA × ιB × ιC) →
          FaceSystem ⟨Matrix (ιA × ιB) (ιA × ιB) ℂ ⊕ Matrix (ιB × ιC) (ιB × ιC) ℂ, ℂ⟩ :=
        fun σ =>
          { State := Unit
            init := ()
            step := fun _ q =>
              Sum.elim
                (fun O => ((), ((marginalAB σ).val * O).trace))
                (fun O => ((), ((marginalBC σ).val * O).trace)) q }
      (Markov ρ ↔ cmi ρ = 0) ∧
      (Markov ρ ↔ recover (compare ρ) = ρ) ∧
      (FullFaceEquiv (petzSys (recover (compare ρ))) (petzSys ρ) ↔
        IsStarNormal (Theta (compare ρ)))) ∧
    (let petzSysB : Density (Bool × Bool × Bool) →
        FaceSystem ⟨Matrix (Bool × Bool) (Bool × Bool) ℂ ⊕
          Matrix (Bool × Bool) (Bool × Bool) ℂ, ℂ⟩ :=
      fun σ =>
        { State := Unit
          init := ()
          step := fun _ q =>
            Sum.elim
              (fun O => ((), ((marginalAB σ).val * O).trace))
              (fun O => ((), ((marginalBC σ).val * O).trace)) q }
      ∃ (hfaith : ∀ x₁ x₂ : Density (Bool × Bool × Bool),
          FullFaceEquiv (petzSysB x₁) (petzSysB x₂) ↔ compare x₁ = compare x₂)
        (hcomm : ∀ d : Datum Bool Bool Bool,
          IsStarNormal (Theta d) ↔ compare (recover d) = d),
        RecoverySystem.NonConstant
          ({ S := Density (Bool × Bool × Bool)
             O := Datum Bool Bool Bool
             sys := petzSysB
             obs := compare
             faithful := hfaith
             recover := recover
             Commutes := fun d => IsStarNormal (Theta d)
             commutes_iff_reproduces := hcomm } :
            RecoverySystem
              ⟨Matrix (Bool × Bool) (Bool × Bool) ℂ ⊕ Matrix (Bool × Bool) (Bool × Bool) ℂ, ℂ⟩
              (AllProtocols _))) ∧
    (0 < cmi Models.wState ∧
      let petzSys2 : Density (Fin 2 × Fin 2 × Fin 2) →
          FaceSystem ⟨Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ⊕
            Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ℂ⟩ :=
        fun σ =>
          { State := Unit
            init := ()
            step := fun _ q =>
              Sum.elim
                (fun O => ((), ((marginalAB σ).val * O).trace))
                (fun O => ((), ((marginalBC σ).val * O).trace)) q }
      ¬ FullFaceEquiv (petzSys2 (recover (compare Models.wState))) (petzSys2 Models.wState)) ∧
    (let indepρ := diagonalEmbed Models.indep
      let corrρ := diagonalEmbed Models.corr
      let petzSysB : Density (Bool × Bool × Bool) →
          FaceSystem ⟨Matrix (Bool × Bool) (Bool × Bool) ℂ ⊕
            Matrix (Bool × Bool) (Bool × Bool) ℂ, ℂ⟩ :=
        fun σ =>
          { State := Unit
            init := ()
            step := fun _ q =>
              Sum.elim
                (fun O => ((), ((marginalAB σ).val * O).trace))
                (fun O => ((), ((marginalBC σ).val * O).trace)) q }
      indepρ ≠ corrρ ∧
      FullFaceEquiv (petzSysB indepρ) (petzSysB corrρ) ∧
      IsStarNormal (Theta (compare indepρ)) ∧
      IsStarNormal (Theta (compare corrρ)) ∧
      recover (compare indepρ) = indepρ ∧
      recover (compare corrρ) = indepρ ∧
      cmi indepρ = 0 ∧
      0 < cmi corrρ) ∧
    ((∀ φ : AdjointRecovery.Form,
        AdjointRecovery.CProv [] φ ↔ AdjointRecovery.IProv [] φ.neg.neg) ∧
      (∀ φ : AdjointRecovery.Form, AdjointRecovery.CProv [] φ →
        (AdjointRecovery.IProv [] φ ↔ AdjointRecovery.DragRecoverable φ)) ∧
      FaceEquiv AdjointRecovery.DragRecoverableProtocols
        (AdjointRecovery.logicFaceSystem (AdjointRecovery.IProv []))
        (AdjointRecovery.logicFaceSystem (AdjointRecovery.CProv [])) ∧
      ¬ FullFaceEquiv
        (AdjointRecovery.logicFaceSystem (AdjointRecovery.IProv []))
        (AdjointRecovery.logicFaceSystem (AdjointRecovery.CProv []))) ∧
    (∃ (rec : AdjointRecovery.LogDatum → AdjointRecovery.LogTheory)
       (Comm : AdjointRecovery.LogDatum → Prop)
       (hfaith : ∀ T₁ T₂, FullFaceEquiv (AdjointRecovery.logicRecoveryFaceSystem T₁)
           (AdjointRecovery.logicRecoveryFaceSystem T₂) ↔
         AdjointRecovery.logObs T₁ = AdjointRecovery.logObs T₂)
       (hcomm : ∀ d, Comm d ↔ AdjointRecovery.logObs (rec d) = d),
        let R : RecoverySystem AdjointRecovery.logicRecoveryFace
            (AllProtocols AdjointRecovery.logicRecoveryFace) :=
          { S := AdjointRecovery.LogTheory
            O := AdjointRecovery.LogDatum
            sys := AdjointRecovery.logicRecoveryFaceSystem
            obs := AdjointRecovery.logObs
            faithful := hfaith
            recover := rec
            Commutes := Comm
            commutes_iff_reproduces := hcomm }
        (∀ (d : AdjointRecovery.LogDatum) (Γ : List AdjointRecovery.Form),
          d.val.1 = AdjointRecovery.CProv Γ →
          rec d = AdjointRecovery.logITheory (Γ.map (AdjointRecovery.friedman .bot))) ∧
        (∀ Γ : List AdjointRecovery.Form,
          rec (AdjointRecovery.logObs (AdjointRecovery.logITheory Γ)) =
            AdjointRecovery.logITheory (Γ.map (AdjointRecovery.friedman .bot)) ∧
          rec (AdjointRecovery.logObs (AdjointRecovery.logCTheory Γ)) =
            AdjointRecovery.logITheory (Γ.map (AdjointRecovery.friedman .bot))) ∧
        R.NonConstant ∧
        (let p0 := AdjointRecovery.logITheory [AdjointRecovery.Form.atom 0]
         let p1 := AdjointRecovery.logITheory [AdjointRecovery.Form.atom 1]
         let dneg0 := AdjointRecovery.logITheory [(AdjointRecovery.Form.atom 0).neg.neg]
         let dneg1 := AdjointRecovery.logITheory [(AdjointRecovery.Form.atom 1).neg.neg]
         let cl0 := AdjointRecovery.logCTheory []
         Comm (AdjointRecovery.logObs p0) ∧ Comm (AdjointRecovery.logObs p1) ∧
         rec (AdjointRecovery.logObs p0) = dneg0 ∧
         rec (AdjointRecovery.logObs p1) = dneg1 ∧
         dneg0 ≠ dneg1 ∧
         rec (AdjointRecovery.logObs cl0) = AdjointRecovery.logITheory [] ∧
         ¬ Comm (AdjointRecovery.logObs cl0) ∧
         ¬ FullFaceEquiv (AdjointRecovery.logicRecoveryFaceSystem (rec (AdjointRecovery.logObs cl0)))
             (AdjointRecovery.logicRecoveryFaceSystem cl0) ∧
         dneg0 ≠ p0 ∧
         FullFaceEquiv (AdjointRecovery.logicRecoveryFaceSystem dneg0)
           (AdjointRecovery.logicRecoveryFaceSystem p0) ∧
         Comm (AdjointRecovery.logObs dneg0) ∧
         rec (AdjointRecovery.logObs dneg0) = dneg0 ∧
         AdjointRecovery.IProv [AdjointRecovery.Form.atom 0] (AdjointRecovery.Form.atom 0) ∧
         ¬ AdjointRecovery.IProv [(AdjointRecovery.Form.atom 0).neg.neg]
             (AdjointRecovery.Form.atom 0))) := by
  sorry

/-- **The Four-Quadrant Horizon Theorem, Operational `treeQueryFace` Protocols, and Zero-Decoupling
Internal `natEnv`/`clEnv` Separation:**
1. **Operational `treeQueryFace` Faithfulness & Branch-Oracle Embedding:** `treeFaceSystem` exposes
   `T : List α → Bool` completely (`FullFaceEquiv ↔ T₁ = T₂` for `ℕ` and `Bool`), distinct from
   1-bit branch-oracle streaming (`bitFace` faithfulness).
2. **Baire-space `Π⁰₁` singleton & Zero-Decoupling Internal `clEnv \ natEnv` Separation:** a
   primitive recursive tree `T ⊆ ℕ^{<ω}` with a unique non-computable infinite branch, no computable
   adaptive `treeQueryFace ℕ` reconstruction protocol, AND an exact `Incomplete.PR` branch relation
   for the identical `T` whose syntactic `Π⁰₃` coordinate-existence sentence `∀ m, ∃ v, ∀ s, r(m,v,s)=0`
   is `BProvable clEnv` yet `¬ BProvable natEnv`.
3. **Kleene binary tree leftmost branch & Zero-Decoupling Internal `clEnv \ natEnv` Coordinate
   Separation:** a primitive recursive binary tree `T ⊆ {0, 1}^{<ω}` with a unique leftmost
   infinite branch, no computable infinite branch, no computable adaptive `treeQueryFace Bool`
   reconstruction protocol, AND an exact `Incomplete.PR` coordinate-witness relation for the
   identical `T` whose Skolem functions determine `T`'s unique leftmost branch (`e ↦ decide (w e ≠ 0)`)
   and whose first-order syntactic `Π⁰₃` coordinate-existence sentence is `BProvable clEnv` yet
   `¬ BProvable natEnv`.
4. **Universal `T`-Independent König Tree Decoder:** a single computable adaptive `treeQueryFace Bool`
   protocol `(M, P, done, readout)` (quantified outside `∀ T b`) terminates and reconstructs the
   unique infinite branch `b` of *every* unique-branch binary tree `T` (even non-computable `T`),
   yielding `Computable T → Computable b` as a corollary.
5. **Two-Way `Nat.Primrec ↔ Incomplete.PR` Equivalence & Constructive `Π⁰₃` Skolem Extraction:**
   every `Nat.Primrec` unary function compiles bit-for-bit to `Incomplete.PR` and vice versa, and
   every `BProvable natEnv` syntactic `Π⁰₃` sentence (`∀ₒ m, ∃ₒ N, ∀ₒ n, ev r [m, N, n] =ₒ 0`,
   three alternating unbounded quantifier blocks over a primitive recursive matrix) admits a total
   `Computable` Skolem function.
6. **All Four Quadrants in the Holographic HaPPY RG Channel (Operational Transcript Error +
   Uniform Choi Error + Zero-Decoupling Internal `clEnv \ natEnv` Separation):** a single primitive
   recursive depth schedule `L : ℕ → ℕ` realizing all four `(Δ_info, Δ_comp)` regimes in
   `Parallaxis.Quantum.iidHappyTreeChannel` at `p = 1/10` (`conjMap cliffordK`, separating
   orthogonal inputs across `qubitStateFace`) vs. `p = 1/2` (`depolChannel Bool`, collapsing
   orthogonal inputs to `FullFaceEquiv`), witnessed by BOTH exact discriminating face-transcript
   error AND uniform entrywise Choi error (with exact transcript formulas and two-sided Choi
   sandwiches), together with an exact `Incomplete.PR` compilation of the identical `L` whose
   convergence-modulus sentence is `BProvable clEnv` yet `¬ BProvable natEnv`. -/
theorem four_quadrant_horizon_and_pure_logical_petz :
    let treeSysN : (List ℕ → Bool) → FaceSystem ⟨List ℕ, Bool⟩ :=
      fun T => { State := Unit, init := (), step := fun _ w => ((), T w) }
    let treeSysB : (List Bool → Bool) → FaceSystem ⟨List Bool, Bool⟩ :=
      fun T => { State := Unit, init := (), step := fun _ w => ((), T w) }
    let TreeReconstructsN : (List ℕ → Bool) → (ℕ → ℕ) → Prop := fun T b =>
      ∃ (M : Type) (_ : Primcodable M) (P : Protocol ⟨List ℕ, Bool⟩ M)
        (stop : ℕ → ℕ) (readout : ℕ → M → ℕ),
        Computable P.query ∧ Computable₂ P.update ∧ Computable stop ∧ Computable₂ readout ∧
        ∀ k : ℕ, readout k (run P (treeSysN T) (stop k)).1 = b k
    let TreeReconstructsB : (List Bool → Bool) → (ℕ → Bool) → Prop := fun T b =>
      ∃ (M : Type) (_ : Primcodable M) (P : Protocol ⟨List Bool, Bool⟩ M)
        (stop : ℕ → ℕ) (readout : ℕ → M → Bool),
        Computable P.query ∧ Computable₂ P.update ∧ Computable stop ∧ Computable₂ readout ∧
        ∀ k : ℕ, readout k (run P (treeSysB T) (stop k)).1 = b k
    let pi03 : Incomplete.PR → VExpr := fun r =>
      all (ex (all (EqN (ev r [.bvar 2, .bvar 1, .bvar 0]) Incomplete.zero)))
    let choiErr :
        ∀ {Φ₁ Φ₂ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ},
          IsChannel Φ₁ → IsChannel Φ₂ → ℝ :=
      fun {Φ₁ Φ₂} h₁ h₂ =>
        Finset.sup' Finset.univ Finset.univ_nonempty fun p : (Bool × Bool) × (Bool × Bool) =>
          ‖((choiState Φ₁ h₁).val - (choiState Φ₂ h₂).val) p.1 p.2‖
    (∀ T₁ T₂ : List ℕ → Bool, FullFaceEquiv (treeSysN T₁) (treeSysN T₂) ↔ T₁ = T₂) ∧
    (∀ T₁ T₂ : List Bool → Bool, FullFaceEquiv (treeSysB T₁) (treeSysB T₂) ↔ T₁ = T₂) ∧
    (∀ f : ℕ → ℕ, Nat.Primrec f ↔
      ∃ c : Incomplete.PR, ∀ n : ℕ, c.eval (fun i => [n].getD i 0) = f n) ∧
    (∀ r : Incomplete.PR, BProvable natEnv (pi03 r) →
      ∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n : ℕ, r.eval (fun i => [m, M m, n].getD i 0) = 0) ∧
    (∃ T : List ℕ → Bool, Primrec T ∧
      (∀ w a, T (w ++ [a]) = true → T w = true) ∧
      (∃! b : ℕ → ℕ, ∀ n, T ((List.range n).map b) = true) ∧
      (∀ b : ℕ → ℕ, (∀ n, T ((List.range n).map b) = true) →
        ¬ Computable b ∧ ¬ TreeReconstructsN T b) ∧
      (∃ baireRelPR : Incomplete.PR,
        (∀ b : ℕ → ℕ, (∀ n, T ((List.range n).map b) = true) ↔
          ∀ e s : ℕ, baireRelPR.eval (fun i => [e, b e, s].getD i 0) = 0) ∧
        BProvable clEnv (pi03 baireRelPR) ∧
        ¬ BProvable natEnv (pi03 baireRelPR))) ∧
    (∃ T : List Bool → Bool, Primrec T ∧
      (∀ w a, T (w ++ [a]) = true → T w = true) ∧
      (∃! b : ℕ → Bool,
        (∀ n, T ((List.range n).map b) = true) ∧
        ∀ b', (∀ n, T ((List.range n).map b') = true) →
          b = b' ∨ ∃ k, (∀ i < k, b i = b' i) ∧ b k = false ∧ b' k = true) ∧
      (∀ b : ℕ → Bool, (∀ n, T ((List.range n).map b) = true) →
        ¬ Computable b ∧ ¬ TreeReconstructsB T b) ∧
      (∃ kleeneRelPR : Incomplete.PR,
        (∀ b : ℕ → Bool,
          ((∀ n, T ((List.range n).map b) = true) ∧
            ∀ b', (∀ n, T ((List.range n).map b') = true) →
              b = b' ∨ ∃ k, (∀ i < k, b i = b' i) ∧ b k = false ∧ b' k = true) ↔
          ∃ w : ℕ → ℕ, (∀ e : ℕ, decide (w e ≠ 0) = b e) ∧
            ∀ e s : ℕ, kleeneRelPR.eval (fun i => [e, w e, s].getD i 0) = 0) ∧
        BProvable clEnv (pi03 kleeneRelPR) ∧
        ¬ BProvable natEnv (pi03 kleeneRelPR))) ∧
    (∃ (M : Type) (_ : Primcodable M) (P : Protocol ⟨List Bool, Bool⟩ M)
        (done readout : ℕ → M → Bool),
      Computable P.query ∧ Computable₂ P.update ∧ Computable₂ done ∧ Computable₂ readout ∧
      ∀ T : List Bool → Bool,
        (∀ w a, T (w ++ [a]) = true → T w = true) →
        ∀ b : ℕ → Bool, (∀ n, T ((List.range n).map b) = true) →
          (∀ b', (∀ n, T ((List.range n).map b') = true) → b' = b) →
          (∀ k : ℕ,
            (∃ t : ℕ, done k (run P (treeSysB T) t).1 = true) ∧
            (∀ t : ℕ, done k (run P (treeSysB T) t).1 = true →
              readout k (run P (treeSysB T) t).1 = b k)) ∧
          (Computable T → Computable b)) ∧
    (∃ L : ℕ → ℕ, Primrec L ∧
      (∀ k : ℕ,
        ‖((iidHappyTreeChannel (1 / 10) k (unitMat false false) -
            conjMap cliffordK (unitMat false false)) *
          conjMap cliffordK (unitMat false false)).trace‖ =
            (1 - happyRG^[k] (9 / 10)) / 2 ∧
        (1 - happyRG^[k] (9 / 10)) / 4 ≤
          choiErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) k)
            (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) ∧
        choiErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) k)
            (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) ≤
          1 - happyRG^[k] (9 / 10) ∧
        ‖((iidHappyTreeChannel (1 / 2) k (unitMat false false) -
            depolChannel Bool (unitMat false false)) *
          unitMat false false).trace‖ =
            happyRG^[k] (1 / 2) / 2 ∧
        happyRG^[k] (1 / 2) / 4 ≤
          choiErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) k)
            (isChannel_depolChannel Bool) ∧
        choiErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) k)
            (isChannel_depolChannel Bool) ≤
          (5 / 4) * happyRG^[k] (1 / 2)) ∧
      (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          ‖((iidHappyTreeChannel (1 / 10) n (unitMat false false) -
              conjMap cliffordK (unitMat false false)) *
            conjMap cliffordK (unitMat false false)).trace‖ < 1 / ((m : ℝ) + 1) ∧
          choiErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) n)
            (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) < 1 / ((m : ℝ) + 1)) ∧
      (∀ X, Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 10) (L n) X)
        Filter.atTop (nhds (conjMap cliffordK X))) ∧
      ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          ‖((iidHappyTreeChannel (1 / 10) (L n) (unitMat false false) -
              conjMap cliffordK (unitMat false false)) *
            conjMap cliffordK (unitMat false false)).trace‖ < 1 / ((m : ℝ) + 1)) ∧
      ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          choiErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) (L n))
            (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) < 1 / ((m : ℝ) + 1)) ∧
      (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          ‖((iidHappyTreeChannel (1 / 2) n (unitMat false false) -
              depolChannel Bool (unitMat false false)) *
            unitMat false false).trace‖ < 1 / ((m : ℝ) + 1) ∧
          choiErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) n)
            (isChannel_depolChannel Bool) < 1 / ((m : ℝ) + 1)) ∧
      (∀ X, Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 2) (L n) X)
        Filter.atTop (nhds (depolChannel Bool X))) ∧
      ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          ‖((iidHappyTreeChannel (1 / 2) (L n) (unitMat false false) -
              depolChannel Bool (unitMat false false)) *
            unitMat false false).trace‖ < 1 / ((m : ℝ) + 1)) ∧
      ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          choiErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) (L n))
            (isChannel_depolChannel Bool) < 1 / ((m : ℝ) + 1)) ∧
      (let stateSys : Matrix Bool Bool ℂ → FaceSystem ⟨Matrix Bool Bool ℂ, ℂ⟩ :=
        fun ρ => { State := Unit, init := (), step := fun _ O => ((), (ρ * O).trace) }
       ¬ FullFaceEquiv
           (stateSys (conjMap cliffordK (unitMat false false)))
           (stateSys (conjMap cliffordK (unitMat true true))) ∧
       FullFaceEquiv
           (stateSys (depolChannel Bool (unitMat false false)))
           (stateSys (depolChannel Bool (unitMat true true)))) ∧
      (∃ hdepthPR modRelPR : Incomplete.PR,
        (∀ n : ℕ, hdepthPR.eval (fun i => [n].getD i 0) = L n) ∧
        (∀ m N n : ℕ, modRelPR.eval (fun i => [m, N, n].getD i 0) = 0 ↔ (N ≤ n → m ≤ L n)) ∧
        BProvable clEnv
          (all (ex (all (imp (EqN (sub (.bvar 1) (.bvar 0)) Incomplete.zero)
            (EqN (sub (.bvar 2) (ev hdepthPR [.bvar 0])) Incomplete.zero))))) ∧
        ¬ BProvable natEnv
          (all (ex (all (imp (EqN (sub (.bvar 1) (.bvar 0)) Incomplete.zero)
            (EqN (sub (.bvar 2) (ev hdepthPR [.bvar 0])) Incomplete.zero))))) ∧
        BProvable clEnv (pi03 modRelPR) ∧
        ¬ BProvable natEnv (pi03 modRelPR))) := by
  sorry

/-- **Native `Incomplete` Checker-Stack Adjoint Recovery across `Synora.Face`:**
1. `natEnv` and `clEnv` are operationally `FaceEquiv` across `⟨List Bool × VExpr, Bool⟩`
   under all adaptive protocols querying nonempty checker stacks, `Σ₁` checker sentences
   `ProvC T R`, or `falseS` (Friedman's `A`-translation).
2. Unboxed `lemBot = BProvN ⊥ ∨ ¬BProvN ⊥` separates `natEnv` from `clEnv` across the face
   (`¬ FullFaceEquiv`).
3. Internally, mixed stack normalization above `P` is equivalent to constructive transfer
   `BProv P → BProvN P`; single transfer at `lemBot` is constructively equivalent to
   `BProvN (BProvN ⊥)` and fails even classically, while two transfers always commute
   constructively.
4. On the two-panel recovery face `checkerStackRecoveryFace := ⟨{q // IsProvCQuery q} ⊕ Unit, Bool⟩`
   (`.inl q`: boxed/`ProvC` checker-stack panel; `.inr ()`: explicit global classical-validity
   query `IsClassicalExt`), the pinned `RecoverySystem` selects a constructive extension
   preserving and depending only on the `ProvC` panel that is uniquely determined as the least
   theory in every `ProvC`-panel fiber (`rec (bObs xCl) = xNat`), exhibits non-constancy (`trueS`
   vs. `BProvN falseS`), Regime I (`clEnv`), Regime II (`natEnv` vs. `natEnv + lemBot`), and
   proves the two-way obstruction between global `Commutes` and local `transfer` (`transfer trueS`
   holds while `clEnv` fails `Commutes`; `natEnv + lemBot` satisfies `Commutes` while
   `transfer lemBot` fails). -/
theorem incomplete_checker_stack_face_recovery :
    let wrap : VExpr → Bool → VExpr := fun P b => ProvC (bchkT (if b then clT else natT)) P
    let bStack : List Bool → VExpr → VExpr := fun w P => w.foldl wrap P
    let boxN : VExpr → VExpr := fun P => ProvC (bchkT natT) P
    let boxC : VExpr → VExpr := fun P => ProvC (bchkT clT) P
    let transfer : VExpr → VExpr := fun P => imp (boxC P) (boxN P)
    let lemBot : VExpr := disj (boxN falseS) (neg (boxN falseS))
    let sys : VEnv → FaceSystem ⟨List Bool × VExpr, Bool⟩ := fun env =>
      { State := Unit
        init := ()
        step := fun _ q => ((), @decide (BProvable env (bStack q.1 q.2)) (Classical.propDecidable _)) }
    let BoxedSigma : ProtocolClass ⟨List Bool × VExpr, Bool⟩ :=
      fun _ P => ∀ m, (P.query m).1 ≠ [] ∨ (∃ T R, (P.query m).2 = ProvC T R) ∨ (P.query m).2 = falseS
    FaceEquiv BoxedSigma (sys natEnv) (sys clEnv) ∧
    ¬ FullFaceEquiv (sys natEnv) (sys clEnv) ∧
    (∀ P : VExpr, BDefEq natEnv [] P P (.sort .zero) →
      ((∀ w : List Bool,
          BProvable natEnv (Obj.iff (bStack w P) (Nat.rec P (fun _ Q => boxN Q) w.length))) ↔
        BProvable natEnv (transfer P))) ∧
    BProvable natEnv (Obj.iff (transfer lemBot) (boxN (boxN falseS))) ∧
    ¬ BProvable clEnv (transfer lemBot) ∧
    (∀ P : VExpr, BProvable natEnv (transfer (transfer P))) ∧
    (∃ (rec : IncompleteFace.BDatum → IncompleteFace.BTheory)
       (Comm : IncompleteFace.BDatum → Prop)
       (hfaith : ∀ T₁ T₂ : IncompleteFace.BTheory,
         FullFaceEquiv (IncompleteFace.checkerStackRecoveryFaceSystem T₁)
           (IncompleteFace.checkerStackRecoveryFaceSystem T₂) ↔
         IncompleteFace.bObs T₁ = IncompleteFace.bObs T₂)
       (hcomm : ∀ d : IncompleteFace.BDatum,
         Comm d ↔ IncompleteFace.bObs (rec d) = d),
       let R : RecoverySystem IncompleteFace.checkerStackRecoveryFace
           (AllProtocols IncompleteFace.checkerStackRecoveryFace) :=
         { S := IncompleteFace.BTheory
           O := IncompleteFace.BDatum
           sys := IncompleteFace.checkerStackRecoveryFaceSystem
           obs := IncompleteFace.bObs
           faithful := hfaith
           recover := rec
           Commutes := Comm
           commutes_iff_reproduces := hcomm }
       let xNat : IncompleteFace.BTheory :=
         IncompleteFace.bExtNat IncompleteFace.trueS (Or.inl rfl)
       let xBox : IncompleteFace.BTheory :=
         IncompleteFace.bExtNat (boxN falseS) (Or.inr (Or.inr (Or.inr ⟨bchkT natT, falseS, rfl⟩)))
       let xCl : IncompleteFace.BTheory :=
         IncompleteFace.bExtCl IncompleteFace.trueS (Or.inl rfl)
       let xLem : IncompleteFace.BTheory :=
         IncompleteFace.bExtNat IncompleteFace.lemBotS (Or.inr (Or.inl rfl))
       R.NonConstant ∧
       (∀ d : IncompleteFace.BDatum, (IncompleteFace.bObs (rec d)).val.1 = d.val.1) ∧
       (∀ d : IncompleteFace.BDatum,
         ∃ P : VExpr, IncompleteFace.IsRecoveryPayload P ∧ (rec d).val = IncompleteFace.extNat P) ∧
       (∀ d₁ d₂ : IncompleteFace.BDatum, d₁.val.1 = d₂.val.1 → rec d₁ = rec d₂) ∧
       (∀ (d : IncompleteFace.BDatum) (T : IncompleteFace.BTheory),
         (IncompleteFace.bObs T).val.1 = d.val.1 →
         ∀ q : IncompleteFace.checkerStackFace.Q, (rec d).val q → T.val q) ∧
       rec (IncompleteFace.bObs xCl) = xNat ∧
       Comm (IncompleteFace.bObs xNat) ∧
       Comm (IncompleteFace.bObs (rec (IncompleteFace.bObs xBox))) ∧
       rec (IncompleteFace.bObs xNat) ≠ rec (IncompleteFace.bObs xBox) ∧
       ¬ Comm (IncompleteFace.bObs xCl) ∧
       ¬ FullFaceEquiv
           (IncompleteFace.checkerStackRecoveryFaceSystem (rec (IncompleteFace.bObs xCl)))
           (IncompleteFace.checkerStackRecoveryFaceSystem xCl) ∧
       xNat ≠ xLem ∧
       FullFaceEquiv (IncompleteFace.checkerStackRecoveryFaceSystem xNat)
         (IncompleteFace.checkerStackRecoveryFaceSystem xLem) ∧
       Comm (IncompleteFace.bObs xLem) ∧
       rec (IncompleteFace.bObs xNat) = xNat ∧
       rec (IncompleteFace.bObs xLem) = xNat ∧
       xLem.val ([], lemBot) ∧
       ¬ xNat.val ([], lemBot) ∧
       BProvable natEnv (transfer IncompleteFace.trueS) ∧
       ¬ BProvable natEnv (transfer lemBot)) := by
  sorry

/-- **Genuine Quantum-Reference Catalysis & Operational Reference-Subalgebra Hierarchy:**
1. **Universal Berta–Christandl–Colbeck–Renes–Renner & mixed Maassen–Uffink bounds, plus
   reference-size ordering:** for every finite nonempty `α`, finite nonempty `β`, unitary `U`,
   mixed `σ`, and bipartite `ρ`, `-log(maxOverlapSq U)` lower-bounds `noRefBudget`, `refBudget`,
   `unassistedPrice` (over all mixed states), and `assistedPrice`; `assistedPrice U β ≤ unassistedPrice U`
   with exact equality at `β = Unit`; and `assistedPrice U β₂ ≤ assistedPrice U β₁` along any
   injection `β₁ → β₂`.
2. **Classical-reference equality & no-beating theorem:** for every unitary basis `V` of any
   finite reference `β`, `basisClassicalBState V p σ` achieves exact convex-combination budget
   `∑ b, p b * noRefBudget U (σ b) ≥ unassistedPrice U`, and pinching any bipartite state `ρ`
   onto `V · Diag · Vᴴ` yields `refBudget U (dephaseRightDensity V ρ) ≥ unassistedPrice U`.
3. **Zero-saving Bell control:** on `(Z, X)` (`hadamardU`), `bellPhiPlus` has
   `refBudget hadamardU bellPhiPlus = log 2 = noRefBudget hadamardU (I/2) = unassistedPrice hadamardU = assistedPrice hadamardU β`,
   saving strictly zero.
4. **Certified genuine quantum-reference catalysis (`cliffU`, `cliffRefWitness`):**
   `refBudget cliffU cliffRefWitness < 6075 / 10000 ≤ unassistedPrice cliffU`, so
   `cliffRefWitness` strictly beats the optimized unassisted mixed-state price,
   `assistedPrice cliffU (Fin 2) < unassistedPrice cliffU`, and `cliffRefWitness` strictly beats
   every classical-`B` state of any finite dimension `β` in any basis `V`.
5. **Operational reference-subalgebra hierarchy on `refAccessFace`:**
   `trivialRefAlg β ⊆ diagRefAlg V ⊆ fullRefAlg β` with exact `FaceEquiv` characterizations
   (`traceRightDensity`, `dephaseRightDensity V`, and full `ρ`), and for every unitary basis `V`
   of the qubit reference, `cliffRefWitness` is operationally indistinguishable from its
   `B`-dephased shadow under the commutative subalgebra `diagRefAlg V` while strictly beating
   `unassistedPrice cliffU` (which the shadow cannot) and separating under `fullRefAlg (Fin 2)`. -/
theorem quantum_reference_catalysis_beats_unassisted :
    (∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        [Fintype β] [DecidableEq β] [Nonempty β]
        (U : Matrix α α ℂ) (hU : IsUnitary U) (σ : Density α) (ρ : Density (α × β)),
      -Real.log (maxOverlapSq U) ≤ noRefBudget U hU σ ∧
      -Real.log (maxOverlapSq U) ≤ refBudget U hU ρ ∧
      -Real.log (maxOverlapSq U) ≤ unassistedPrice U hU ∧
      -Real.log (maxOverlapSq U) ≤ assistedPrice U hU β ∧
      assistedPrice U hU β ≤ unassistedPrice U hU ∧
      assistedPrice U hU Unit = unassistedPrice U hU) ∧
    (∀ {α β₁ β₂ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        [Fintype β₁] [DecidableEq β₁] [Nonempty β₁] [Fintype β₂] [DecidableEq β₂]
        (U : Matrix α α ℂ) (hU : IsUnitary U) (f : β₁ → β₂),
      Function.Injective f → assistedPrice U hU β₂ ≤ assistedPrice U hU β₁) ∧
    (∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        [Fintype β] [DecidableEq β]
        (U : Matrix α α ℂ) (hU : IsUnitary U)
        (V : Matrix β β ℂ) (hV : IsUnitary V)
        (p : Anamnesis.Dist β) (σ : β → Density α) (ρ : Density (α × β)),
      refBudget U hU (basisClassicalBState V hV p σ) = ∑ b : β, p.val b * noRefBudget U hU (σ b) ∧
      unassistedPrice U hU ≤ refBudget U hU (basisClassicalBState V hV p σ) ∧
      unassistedPrice U hU ≤ refBudget U hU (dephaseRightDensity V hV ρ)) ∧
    (refBudget hadamardU hadamardU_isUnitary bellPhiPlus = Real.log 2 ∧
      noRefBudget hadamardU hadamardU_isUnitary (Density.uniform (Fin 2)) = Real.log 2 ∧
      unassistedPrice hadamardU hadamardU_isUnitary = Real.log 2 ∧
      ∀ (β : Type) [Fintype β] [DecidableEq β] [Nonempty β],
        assistedPrice hadamardU hadamardU_isUnitary β = Real.log 2) ∧
    ((6075 / 10000 : ℝ) ≤ unassistedPrice cliffU cliffU_isUnitary ∧
      refBudget cliffU cliffU_isUnitary cliffRefWitness < (6075 / 10000 : ℝ) ∧
      refBudget cliffU cliffU_isUnitary cliffRefWitness < unassistedPrice cliffU cliffU_isUnitary ∧
      assistedPrice cliffU cliffU_isUnitary (Fin 2) < unassistedPrice cliffU cliffU_isUnitary ∧
      ∀ {β : Type} [Fintype β] [DecidableEq β]
        (V : Matrix β β ℂ) (hV : IsUnitary V) (p : Anamnesis.Dist β) (σ : β → Density (Fin 2)),
        refBudget cliffU cliffU_isUnitary cliffRefWitness
          < refBudget cliffU cliffU_isUnitary (basisClassicalBState V hV p σ)) ∧
    (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (V : Matrix β β ℂ) (hV : IsUnitary V) (ρ₁ ρ₂ : Density (α × β)),
      trivialRefAlg β ⊆ diagRefAlg V ∧
      diagRefAlg V ⊆ fullRefAlg β ∧
      (FaceEquiv (RefAlgebraProtocols (α := α) (trivialRefAlg β))
          (refAccessSystem ρ₁) (refAccessSystem ρ₂) ↔
        traceRightDensity ρ₁ = traceRightDensity ρ₂) ∧
      (FaceEquiv (RefAlgebraProtocols (α := α) (diagRefAlg V))
          (refAccessSystem ρ₁) (refAccessSystem ρ₂) ↔
        dephaseRightDensity V hV ρ₁ = dephaseRightDensity V hV ρ₂) ∧
      (FaceEquiv (RefAlgebraProtocols (α := α) (fullRefAlg β))
          (refAccessSystem ρ₁) (refAccessSystem ρ₂) ↔
        ρ₁ = ρ₂)) ∧
    (∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnitary V),
      FaceEquiv (RefAlgebraProtocols (α := Fin 2) (diagRefAlg V))
        (refAccessSystem cliffRefWitness)
        (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)) ∧
      refBudget cliffU cliffU_isUnitary cliffRefWitness
        < unassistedPrice cliffU cliffU_isUnitary ∧
      unassistedPrice cliffU cliffU_isUnitary
        ≤ refBudget cliffU cliffU_isUnitary (dephaseRightDensity V hV cliffRefWitness) ∧
      ¬ FaceEquiv (RefAlgebraProtocols (α := Fin 2) (fullRefAlg (Fin 2)))
        (refAccessSystem cliffRefWitness)
        (refAccessSystem (dephaseRightDensity V hV cliffRefWitness))) := by
  sorry

/-- **Mechanisms of Quantum-Reference Gain (Theorem 24, ALT Ladders, Lieb Theorem 29,
Two-Mechanism Certification, Face Observability on `refAccessSystem`, and `SO(9)₂` Global Resolution):**
1. **Pure-bipartite no-gain, KD nonnegativity vs. independence, `refAccessSystem` observability, and Theorem 24:**
   every pure bipartite state saves zero (`refBudget |ψ⟩⟨ψ| = noRefBudget ρ_A`);
   KD independence implies KD nonnegativity (`cliffKDNonnegWitness` is KD-nonnegative yet
   KD-dependent, `cliffKDNegWitness` is KD-negative); trivial reference access fixes the KD test
   on the `A`-marginal while full reference access determines the full bipartite state (hence every
   diagnostic); and negative local KD curvature exists iff `¬ IsKDIndependent U ρ`, which exhibits
   a centered negative-curvature direction `G` and an explicit perturbation family `ρ_AB(ε) → ρ ⊗ |0⟩⟨0|`
   achieving strict qubit-reference gain for all `0 < ε < ε₀` (and strict catalysis at any minimizer).
2. **Memoryless & reference ALT ladders, unconditional Theorem 27, and corrected finite-level bounds:**
   via one-sided Gibbs lower bounds at a state's measured marginals (distinct from the optimized
   dual equalities of Theorems 16 and 20), `ladderLevel U 1 = -log(maxOverlapSq U)`,
   `ladderLevel U k` is nondecreasing in `k ≥ 1` and lower-bounds `unassistedPrice U`;
   uniform bounds on `refLadderVal` lower-bound `assistedPrice U β`; `refLadderVal` is unconditionally
   bounded above with `0 < refLadderConst U β k`, so `refLadderLevel U β k ≤ assistedPrice U β`
   holds for every nonempty finite `α, β` and `k ≥ 1` and recovers `ladderLevel U k` at `β = Unit`;
   on the positive-definite marginal domain, `branchLadderVal` is positive, caps `(-log c) - F_mem(ρ)`
   by `S(B) - H₂(B)`, caps the finite-level price saving `P - F_mem(ρ)` by
   `(S(B) - H₂(B)) + (P - L_{2k})` under `(f)_{2k}`, caps `P - F_mem(ρ)` purely by `S(B) - H₂(B)`
   at the price-normalized threshold `exp(-P)`, and universally satisfies `(f)₂` (`k = 1`).
3. **Lieb concavity, Carlen–Lieb concavity, and Theorem 29:**
   joint concavity of `Re Tr(Cᴴ X^p C Y^{1-p})`, concavity of `(Re Tr((Cᴴ X^{1/k} C)^k))^{1/k}`,
   and `refLadderVal U σ τ k ≤ ladderConst U k` whenever `σ` is a product family `p_x • ω` or
   `σ.marginal` and all `τ.blocks y` are simultaneously diagonalizable in a common basis `V`.
4. **Certified Mechanism 1 (`cliffU` + `cliffRefWitness`):**
   `ladderConst cliffU 3 ≤ 548/1000`, `H₂(ρ_B) < S(ρ_B)`, breaks `(g)₆`, keeps `(f)₆`,
   exhibits explicit non-commutativity `([ρ_B, τ₀])_{0,1} = -9298839/254562025 ≠ 0`, and for every
   fixed reference basis `V` its dephasing has identical `diagRefAlg V` transcripts on `refAccessSystem`,
   loses price gain, satisfies `(g)₆` by Theorem 29, and separates under `fullRefAlg (Fin 2)`.
5. **Certified Mechanism 2 (`so3_5_S` + `doubleTrineState`) and level-2 price-gap control:**
   `ladderConst so3_5_S 3 ≤ 444/1000`, maximally mixed reference `ρ_B = I/2`
   (`S(ρ_B) = H₂(ρ_B) = log 2`, commuting with every `2 × 2` matrix), exact
   `refBudget = 2 log 3 - 2 log 2 < ladderLevel so3_5_S 3 ≤ unassistedPrice`, satisfies `(f)₂`
   with zero Rényi gap while beating `unassistedPrice` (refuting omission of `P - L_{2k}`),
   breaks both `(f)₆` and `(g)₆`, exhibits `Y`-block non-commutativity `([τ₀, τ₁])_{0,1} = √3 / 36 ≠ 0`,
   and for every fixed reference basis `V` its dephasing has identical `diagRefAlg V` transcripts on
   `refAccessSystem`, loses price gain, satisfies `(g)₆` by Theorem 29, and separates under `fullRefAlg (Fin 2)`.
6. **Two-way level-witness vs. price-gain separation:**
   `cliffLevelOnlyWitness` breaks `(g)₆` while costing strictly more than `unassistedPrice cliffU`,
   whereas `cliffRefWitness` strictly beats `unassistedPrice cliffU` while keeping `(g)₄`.
7. **`SO(9)₂` global optimization, non-tight level-6, strict qubit catalysis, and global KD converse refutation:**
   `so9_2_spinorState` is KD-independent with `noRefBudget = 2 log 2`, the global mixed-state optimum is
   exactly `unassistedPrice so9_2_S = 2 log 2` (via the level-32 certificate), `ladderVal = 192097/746496`
   gives `ladderLevel so9_2_S 3 < unassistedPrice so9_2_S`,
   `assistedPrice so9_2_S (Fin 2) ≤ refBudget so9_2_S so9_2_qubitWitness < unassistedPrice so9_2_S`,
   and **every** global unassisted minimizer `ρ : Density (Fin 8)` is KD-independent. -/
theorem quantum_reference_gain_mechanisms :
    ((∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (U : Matrix α α ℂ) (hU : IsUnitary U)
        (ψ : α × β → ℂ) (hψ : ∑ p : α × β, ‖ψ p‖ ^ 2 = 1),
        refBudget U hU (pureDensity ψ hψ)
          = noRefBudget U hU (traceRightDensity (pureDensity ψ hψ))) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) (hU : IsUnitary U)
        (ρ : Density α), IsKDIndependent U hU ρ → IsKDNonneg U ρ) ∧
      IsKDNonneg cliffU cliffKDNonnegWitness ∧
      ¬ IsKDIndependent cliffU cliffU_isUnitary cliffKDNonnegWitness ∧
      ¬ IsKDNonneg cliffU cliffKDNegWitness ∧
      (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ₁ ρ₂ : Density (α × β)),
        (FaceEquiv (RefAlgebraProtocols (α := α) (trivialRefAlg β))
            (refAccessSystem ρ₁) (refAccessSystem ρ₂) →
          (IsKDIndependent U hU (traceRightDensity ρ₁) ↔
            IsKDIndependent U hU (traceRightDensity ρ₂))) ∧
        (FaceEquiv (RefAlgebraProtocols (α := α) (fullRefAlg β))
            (refAccessSystem ρ₁) (refAccessSystem ρ₂) ↔ ρ₁ = ρ₂)) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density α),
        ((∃ G : Matrix α α ℂ,
            (Gᴴ * ρ.val * G).trace.re = 1 ∧ (ρ.val * G).trace = 0 ∧
            kdCurvature U hU ρ G < 0) ↔
          ¬ IsKDIndependent U hU ρ) ∧
        (¬ IsKDIndependent U hU ρ →
          ∃ (G : Matrix α α ℂ) (ρ_AB : ℝ → Density (α × Fin 2)) (ε₀ : ℝ),
            (Gᴴ * ρ.val * G).trace.re = 1 ∧ (ρ.val * G).trace = 0 ∧
            kdCurvature U hU ρ G < 0 ∧ 0 < ε₀ ∧
            (∀ ε : ℝ, 0 < ε → ε < ε₀ → refBudget U hU (ρ_AB ε) < noRefBudget U hU ρ) ∧
            Filter.Tendsto (fun ε => (ρ_AB ε).val) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (tensorDensity ρ (sectorDensity 0)).val)) ∧
        (noRefBudget U hU ρ = unassistedPrice U hU → ¬ IsKDIndependent U hU ρ →
          assistedPrice U hU (Fin 2) < unassistedPrice U hU))) ∧
    ((∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        (U : Matrix α α ℂ) (hU : IsUnitary U),
        ladderLevel U 1 = -Real.log (maxOverlapSq U) ∧
        (∀ {k m : ℕ}, 1 ≤ k → k ≤ m → ladderLevel U k ≤ ladderLevel U m) ∧
        (∀ k : ℕ, 1 ≤ k → ladderLevel U k ≤ unassistedPrice U hU) ∧
        (∀ k : ℕ, 1 ≤ k → refLadderLevel U Unit k = ladderLevel U k)) ∧
      (∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        [Fintype β] [DecidableEq β] [Nonempty β]
        (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ), 1 ≤ k →
        (∀ B : ℝ, 0 < B → (∀ σ τ : CQBlock α β, τ.TraceOne → refLadderVal U σ τ k ≤ B) →
          -Real.log B ≤ assistedPrice U hU β) ∧
        BddAbove { r : ℝ | ∃ σ τ : CQBlock α β, τ.TraceOne ∧ r = refLadderVal U σ τ k } ∧
        0 < refLadderConst U β k ∧
        refLadderLevel U β k ≤ assistedPrice U hU β) ∧
      (∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        [Fintype β] [DecidableEq β] [Nonempty β]
        (U : Matrix α α ℂ) (hU : IsUnitary U) (ρ : Density (α × β))
        (hB : (traceLeftDensity ρ).val.PosDef) (k : ℕ), 1 ≤ k →
        0 < branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k ∧
        -Real.log (branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k)
            - vonNeumannEntropy (traceLeftDensity ρ) ≤ refBudget U hU ρ ∧
        (∀ c : ℝ, 0 < c →
          branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k
            ≤ c * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re →
          (-Real.log c) - refBudget U hU ρ
            ≤ vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ)) ∧
        (branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k
            ≤ ladderConst U k * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re →
          unassistedPrice U hU - refBudget U hU ρ
            ≤ (vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ))
              + (unassistedPrice U hU - ladderLevel U k)) ∧
        (branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) k
            ≤ Real.exp (-unassistedPrice U hU)
                * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re →
          unassistedPrice U hU - refBudget U hU ρ
            ≤ vonNeumannEntropy (traceLeftDensity ρ) - renyi2Entropy (traceLeftDensity ρ)) ∧
        branchLadderVal U (cqBlockOfX ρ hB) (cqBlockOfY U hU ρ hB) 1
          ≤ ladderConst U 1
              * ((traceLeftDensity ρ).val * (traceLeftDensity ρ).val).trace.re)) ∧
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (X₁ X₂ Y₁ Y₂ C : Matrix ι ι ℂ),
        X₁.PosDef → X₂.PosDef → Y₁.PosDef → Y₂.PosDef →
        ∀ p s : ℝ, 0 < p → p < 1 → 0 ≤ s → s ≤ 1 →
        (1 - s) * (Cᴴ * matPow X₁ p * C * matPow Y₁ (1 - p)).trace.re
          + s * (Cᴴ * matPow X₂ p * C * matPow Y₂ (1 - p)).trace.re
        ≤ (Cᴴ * matPow (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂) p * C
            * matPow (((1 - s : ℝ) : ℂ) • Y₁ + ((s : ℝ) : ℂ) • Y₂) (1 - p)).trace.re) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (X₁ X₂ C : Matrix ι ι ℂ),
        X₁.PosDef → X₂.PosDef → ∀ (k : ℕ) (s : ℝ), 1 ≤ k → 0 ≤ s → s ≤ 1 →
        (1 - s) * (((Cᴴ * matPow X₁ ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
          + s * (((Cᴴ * matPow X₂ ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
        ≤ (((Cᴴ * matPow (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re)
            ^ ((1 : ℝ) / (k : ℝ))) ∧
      (∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        [Fintype β] [DecidableEq β] [Nonempty β]
        (U : Matrix α α ℂ), IsUnitary U → ∀ (k : ℕ), 1 ≤ k →
        ∀ (σ τ : CQBlock α β), τ.TraceOne →
        (∀ (p : Anamnesis.Dist α) (ω : Matrix β β ℂ), ω.PosDef →
          (∀ x : α, σ.blocks x = ((p.val x : ℝ) : ℂ) • ω) →
          refLadderVal U σ τ k ≤ ladderConst U k) ∧
        (∀ (V : Matrix β β ℂ), IsUnitary V →
          (∃ d : β → ℝ, V * σ.marginal * Vᴴ = Matrix.diagonal fun b => ((d b : ℝ) : ℂ)) →
          (∀ y : α, ∃ d : β → ℝ, V * τ.blocks y * Vᴴ = Matrix.diagonal fun b => ((d b : ℝ) : ℂ)) →
          refLadderVal U σ τ k ≤ ladderConst U k))) ∧
    (ladderConst cliffU 3 ≤ (548 / 1000 : ℝ) ∧
      renyi2Entropy (traceLeftDensity cliffRefWitness)
        < vonNeumannEntropy (traceLeftDensity cliffRefWitness) ∧
      (∃ hB : (traceLeftDensity cliffRefWitness).val.PosDef,
        let σ := cqBlockOfX cliffRefWitness hB
        let τ := cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness hB
        ladderConst cliffU 3 < refLadderVal cliffU σ τ 3 ∧
        branchLadderVal cliffU σ τ 3
          < ladderConst cliffU 3
              * ((traceLeftDensity cliffRefWitness).val * (traceLeftDensity cliffRefWitness).val).trace.re ∧
        (σ.marginal * τ.blocks 0 - τ.blocks 0 * σ.marginal) 0 1
          = -((9298839 : ℂ) / 254562025) ∧
        σ.marginal * τ.blocks 0 ≠ τ.blocks 0 * σ.marginal) ∧
      (∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnitary V),
        FaceEquiv (RefAlgebraProtocols (α := Fin 2) (diagRefAlg V))
          (refAccessSystem cliffRefWitness)
          (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)) ∧
        unassistedPrice cliffU cliffU_isUnitary
          ≤ refBudget cliffU cliffU_isUnitary (dephaseRightDensity V hV cliffRefWitness) ∧
        (∃ hBV : (traceLeftDensity (dephaseRightDensity V hV cliffRefWitness)).val.PosDef,
          refLadderVal cliffU
            (cqBlockOfX (dephaseRightDensity V hV cliffRefWitness) hBV)
            (cqBlockOfY cliffU cliffU_isUnitary (dephaseRightDensity V hV cliffRefWitness) hBV) 3
            ≤ ladderConst cliffU 3) ∧
        ¬ FaceEquiv (RefAlgebraProtocols (α := Fin 2) (fullRefAlg (Fin 2)))
          (refAccessSystem cliffRefWitness)
          (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)))) ∧
    (ladderConst so3_5_S 3 ≤ (444 / 1000 : ℝ) ∧
      (traceLeftDensity doubleTrineState).val
        = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      vonNeumannEntropy (traceLeftDensity doubleTrineState) = Real.log 2 ∧
      renyi2Entropy (traceLeftDensity doubleTrineState) = Real.log 2 ∧
      refBudget so3_5_S so3_5_isUnitary doubleTrineState = 2 * Real.log 3 - 2 * Real.log 2 ∧
      refBudget so3_5_S so3_5_isUnitary doubleTrineState < ladderLevel so3_5_S 3 ∧
      ladderLevel so3_5_S 3 ≤ unassistedPrice so3_5_S so3_5_isUnitary ∧
      (∃ hB : (traceLeftDensity doubleTrineState).val.PosDef,
        let σ := cqBlockOfX doubleTrineState hB
        let τ := cqBlockOfY so3_5_S so3_5_isUnitary doubleTrineState hB
        branchLadderVal so3_5_S σ τ 1
          ≤ ladderConst so3_5_S 1
              * ((traceLeftDensity doubleTrineState).val * (traceLeftDensity doubleTrineState).val).trace.re ∧
        ladderConst so3_5_S 3
            * ((traceLeftDensity doubleTrineState).val * (traceLeftDensity doubleTrineState).val).trace.re
          < branchLadderVal so3_5_S σ τ 3 ∧
        (∀ M : Matrix (Fin 2) (Fin 2) ℂ, σ.marginal * M = M * σ.marginal) ∧
        ladderConst so3_5_S 3 < refLadderVal so3_5_S σ τ 3 ∧
        (τ.blocks 0 * τ.blocks 1 - τ.blocks 1 * τ.blocks 0) 0 1 = (((Real.sqrt 3 / 36 : ℝ) : ℂ)) ∧
        τ.blocks 0 * τ.blocks 1 ≠ τ.blocks 1 * τ.blocks 0) ∧
      (∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnitary V),
        FaceEquiv (RefAlgebraProtocols (α := Fin 3) (diagRefAlg V))
          (refAccessSystem doubleTrineState)
          (refAccessSystem (dephaseRightDensity V hV doubleTrineState)) ∧
        unassistedPrice so3_5_S so3_5_isUnitary
          ≤ refBudget so3_5_S so3_5_isUnitary (dephaseRightDensity V hV doubleTrineState) ∧
        (∃ hBV : (traceLeftDensity (dephaseRightDensity V hV doubleTrineState)).val.PosDef,
          refLadderVal so3_5_S
            (cqBlockOfX (dephaseRightDensity V hV doubleTrineState) hBV)
            (cqBlockOfY so3_5_S so3_5_isUnitary (dephaseRightDensity V hV doubleTrineState) hBV) 3
            ≤ ladderConst so3_5_S 3) ∧
        ¬ FaceEquiv (RefAlgebraProtocols (α := Fin 3) (fullRefAlg (Fin 2)))
          (refAccessSystem doubleTrineState)
          (refAccessSystem (dephaseRightDensity V hV doubleTrineState)))) ∧
    ((∃ hB : (traceLeftDensity cliffLevelOnlyWitness).val.PosDef,
        ladderConst cliffU 3
          < refLadderVal cliffU (cqBlockOfX cliffLevelOnlyWitness hB)
              (cqBlockOfY cliffU cliffU_isUnitary cliffLevelOnlyWitness hB) 3) ∧
      unassistedPrice cliffU cliffU_isUnitary
        < refBudget cliffU cliffU_isUnitary cliffLevelOnlyWitness ∧
      (∃ hB : (traceLeftDensity cliffRefWitness).val.PosDef,
        refLadderVal cliffU (cqBlockOfX cliffRefWitness hB)
            (cqBlockOfY cliffU cliffU_isUnitary cliffRefWitness hB) 2
          < ladderConst cliffU 2) ∧
      refBudget cliffU cliffU_isUnitary cliffRefWitness < unassistedPrice cliffU cliffU_isUnitary) ∧
    (IsKDIndependent so9_2_S so9_2_isUnitary so9_2_spinorState ∧
      noRefBudget so9_2_S so9_2_isUnitary so9_2_spinorState = 2 * Real.log 2 ∧
      unassistedPrice so9_2_S so9_2_isUnitary = 2 * Real.log 2 ∧
      ladderVal so9_2_S so9_2_level6_dist so9_2_level6_dist 3 = 192097 / 746496 ∧
      ladderLevel so9_2_S 3 < unassistedPrice so9_2_S so9_2_isUnitary ∧
      assistedPrice so9_2_S so9_2_isUnitary (Fin 2)
        ≤ refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness ∧
      refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness
        < unassistedPrice so9_2_S so9_2_isUnitary ∧
      ∀ ρ : Density (Fin 8),
        noRefBudget so9_2_S so9_2_isUnitary ρ = unassistedPrice so9_2_S so9_2_isUnitary →
        IsKDIndependent so9_2_S so9_2_isUnitary ρ) := by
  sorry

/-- **Coprime-Modulus Catalysis and Joint Clock-Repair / Feedback-Loop Price Law on `Synora.Face`:**
1. **General coprime-modulus gauge stripping & catalysis law:** for every finite group `Γ`,
   character `χ : Γ →* M`, and coprime `a, b ≠ 0`, `gcdField χ` is pure gauge (`divDefect = 0`
   and exact valuation on `Bool × Bool`), subtracting it leaves
   `divDefect (priceField χ) a b = divDefect (gapField χ) a b ≥ 0`, strict catalysis
   `catalyzedCost χ a b < floor χ a` holds iff `0 < divDefect (priceField χ) a b`, and any
   zero-surplus catalyst (`floor χ b = indexGcd χ b`) obeys `indexGcd χ a ≤ catalyzedCost χ a b`.
2. **Three-tier operational hierarchy on `modulusFace` (`{4} ⊂ {3, 4} ⊂ {3, 4, 12}`):**
   - Order-192 `SL(2,3) ∘ C₁₆` realizes `3, 4 → 6`, `divDefect = log 2`, `gapField` square
     `(0, log 2, 0, 0)`, `catalyzedCost 4 3 = 2`, and sub-gcd `catalyzedCost 3 4 = 3 / 2 < 3`.
   - Order-192 immune twin `GL23Pullback` is an `ImmuneVacuum` at `4` (`gapField 4 = log 2`,
     `floor 3 = 1`, `floor 4 = 4`, `floor 12 = 4`, `catalyzedCost 4 3 = 4`).
   - Decoupled control `GL23Pullback × C₃` matches `SL(2,3) ∘ C₁₆` on both `{3, 4}` (`(3, 3)`
     and `(4, 2)`) and `indexGcd 12 = 6`, yet pays `floor 12 = 12` (`divDefect = 0`,
     `catalyzedCost 4 3 = 4`).
   - On `ModulusSubsetProtocols {4}`, all three are `FaceEquiv`; on `{3, 4}`, `GL23Pullback`
     separates while `SL(2,3) ∘ C₁₆` and `GL23Pullback × C₃` remain `FaceEquiv`; on
     `{3, 4, 12}`, observing the incremental joint modulus `12` separates them.
3. **Silent-clock reindexing invariance:** for every single-clock `MSys V E Unit`, permanently
   silent clock `W`, and reindexing `f : ℕ → ℕ`, `W ∘ f` stays silent, freezes `S` at
   `S.valBase 0`, and induces `FullFaceEquiv` on `msysFace V` (including the starved clock
   of `(goedel1Sys, goedel1Sys)`).
4. **Sharp tick-supply pricing & capped stream forwarding on `feedbackLoopFace`:**
   - For every `k : ℕ`, `delayLoopSys k` has solo baseline limits `true`, starves under
     `silentSupplyProto`, cannot be lifted by any adaptive protocol `P` with any memory `M`
     supplying `< k + 1` external ticks, and is permanently lifted to `(true, true)` for all
     `n ≥ k + 2` by `pulseSupplyProto (k + 1)` at exact cost `k + 1` with zero further external
     ticks; on `goedelLoopSys`, exact price is `1`.
   - Forwarding available ticks of an arbitrary source clock `clk` up to the first `k + 1` via
     `forwardCappedProto clk (k + 1)` obeys the exact transcript and `ticksSupplied` laws,
     permanently lifts `delayLoopSys k` iff some prefix of `clk` offers at least `k + 1` ticks
     (stopping at exact charge `k + 1`), and preserves the starvation obstruction for every
     adaptive protocol drawing from `clk` whenever every prefix offers `< k + 1` ticks.
   - Boundary case: synchronous `asymCycleGraph` fails repair at edges `0` and `1` yet emits
     one tick at `t = 0`, which already permanently lifts `k = 0` (`delayLoopSys 0`) while
     failing every `k ≥ 1`.
5. **Exact joint repair-and-lift price law on `asymCycleGraph` (`D ≥ 1` for phase `true`,
   `D ≥ k + 4` for phase `false`), phase wiring, and equal-cap control:**
   - Bare `Parallaxis.RepairPrice` thresholds on `asymTwist` (`price true = 1`,
     `price false = 4`, `period_floor` at `n = 12` = `4`), exact correspondence between
     `asymPhaseVal b`, `Repair.Cycle.phase asymTwist b`, and `asymCycleGraph.equation`, plus
     impossibility of realizing phase `false` on `asymPhaseTrueChan` at any fair 2-clock schedule.
   - For every `k, D : ℕ` and phase `b : Bool`, repairing `asymCycleGraph` in phase `b` and
     permanently lifting `delayLoopSys k` from the emitted `vertex0Clock` stream is possible
     (both over arbitrary fair 5-edge schedules `W : Fin 5 → Clock` with `Cap D` and arbitrary
     adaptive protocols drawing from `vertex0Clock`, and over 2-clock schedules on the explicit
     channel assignment `asymPhaseChan b` using `forwardCappedProto · (k + 1)`) if and only if
     `D ≥ 1` (`b = true`) or `D ≥ k + 4` (`b = false`), recovering bare repair prices `1` and
     `4` at `k = 0`.
   - Discriminating equal-cap control (`asymPhaseFalseClocks 0 5` vs. `asymPhaseFalseClocks 1 5`
     on `asymPhaseFalseChan` feeding `delayLoopSys 1`): both schedules are fair with identical
     least cap `5`, identical perfect phase `false` and all five equations, and equal graph
     values for all `n ≥ 5`, yet `a = 0` permanently starves `delayLoopSys 1` under every
     adaptive protocol drawing from it (shadow `(false, false)` at tick `3` and forever),
     whereas `a = 1` charges `ticksSupplied = 2` and permanently lifts `delayLoopSys 1` to
     `(true, true)` at tick `3` and for all `n ≥ 3`.
6. **Disturbance-bound test on `Parallaxis.recipSys`:** `(fullClock, fullClock)` and
   `(fullClock, skipClock {0})` differ at a single tick (`n = 0` on clock `true`), are
   `FaceEquiv` on output channel `{0}`, yet separate passively on `msysFace (Fin 3)`, flip
   `limit 1` (`true → false`), ignite `IsHole · fullClock 2`, and still stabilize by tick `2`,
   contrasting with 1-clock systems where `skipClock {0}` preserves every limit and hole. -/
theorem coprime_and_clock_catalysis :
    -- 1. General coprime-modulus gauge stripping & catalysis calculus
    (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (a b : ℕ),
      a ≠ 0 → b ≠ 0 → a.Coprime b →
      Pege.divDefect (Pege.gcdField χ) a b = 0 ∧
      (∀ x y : Bool × Bool,
        Pege.gcdField χ (Pege.resSquare a b x) + Pege.gcdField χ (Pege.resSquare a b y) =
          Pege.gcdField χ (Pege.resSquare a b (x ⊓ y)) +
          Pege.gcdField χ (Pege.resSquare a b (x ⊔ y))) ∧
      Pege.divDefect (Pege.priceField χ) a b = Pege.divDefect (Pege.gapField χ) a b ∧
      0 ≤ Pege.divDefect (Pege.priceField χ) a b ∧
      Pege.catalyzedCost χ a b =
        (Pege.floor χ a : ℝ) * Real.exp (-Pege.divDefect (Pege.priceField χ) a b) ∧
      (Pege.catalyzedCost χ a b < (Pege.floor χ a : ℝ) ↔
        0 < Pege.divDefect (Pege.priceField χ) a b) ∧
      (Pege.floor χ b = Pege.indexGcd χ b →
        (Pege.indexGcd χ a : ℝ) ≤ Pege.catalyzedCost χ a b)) ∧
    -- 2. Three-tier operational hierarchy on modulusFace
    ((Nat.card Pege.Central.Γ = 192 ∧
        Pege.floor Pege.Central.chi 3 = 3 ∧ Pege.floor Pege.Central.chi 4 = 4 ∧
        Pege.floor Pege.Central.chi 12 = 6 ∧
        Pege.indexGcd Pege.Central.chi 3 = 3 ∧ Pege.indexGcd Pege.Central.chi 4 = 2 ∧
        Pege.indexGcd Pege.Central.chi 12 = 6 ∧
        Pege.divDefect (Pege.priceField Pege.Central.chi) 4 3 = Real.log 2 ∧
        Pege.divDefect (Pege.gapField Pege.Central.chi) 4 3 = Real.log 2 ∧
        Pege.gapField Pege.Central.chi (Pege.resSquare 4 3 (false, false)) = 0 ∧
        Pege.gapField Pege.Central.chi (Pege.resSquare 4 3 (true, false)) = Real.log 2 ∧
        Pege.gapField Pege.Central.chi (Pege.resSquare 4 3 (false, true)) = 0 ∧
        Pege.gapField Pege.Central.chi (Pege.resSquare 4 3 (true, true)) = 0 ∧
        Pege.catalyzedCost Pege.Central.chi 4 3 = 2 ∧
        Pege.catalyzedCost Pege.Central.chi 3 4 = 3 / 2 ∧
        Pege.catalyzedCost Pege.Central.chi 3 4 < Pege.indexGcd Pege.Central.chi 3) ∧
      (Nat.card Pege.Immune.GL23Pullback = 192 ∧
        Pege.Immune.ImmuneVacuum Pege.Immune.gl23Chi4 4 ∧
        Pege.gapField Pege.Immune.gl23Chi4 4 = Real.log 2 ∧
        Pege.floor Pege.Immune.gl23Chi4 3 = 1 ∧
        Pege.floor Pege.Immune.gl23Chi4 4 = 4 ∧
        Pege.floor Pege.Immune.gl23Chi4 12 = 4 ∧
        Pege.indexGcd Pege.Immune.gl23Chi4 4 = 2 ∧
        Pege.catalyzedCost Pege.Immune.gl23Chi4 4 3 = 4) ∧
      (Pege.floor Synora.CoprimeCatalysis.decoupledChar 3 = 3 ∧
        Pege.floor Synora.CoprimeCatalysis.decoupledChar 4 = 4 ∧
        Pege.floor Synora.CoprimeCatalysis.decoupledChar 12 = 12 ∧
        Pege.indexGcd Synora.CoprimeCatalysis.decoupledChar 3 = 3 ∧
        Pege.indexGcd Synora.CoprimeCatalysis.decoupledChar 4 = 2 ∧
        Pege.indexGcd Synora.CoprimeCatalysis.decoupledChar 12 = 6 ∧
        Pege.divDefect (Pege.priceField Synora.CoprimeCatalysis.decoupledChar) 4 3 = 0 ∧
        Pege.catalyzedCost Synora.CoprimeCatalysis.decoupledChar 4 3 = 4) ∧
      (FaceEquiv (Synora.CoprimeCatalysis.ModulusSubsetProtocols {4})
          Synora.CoprimeCatalysis.sl23ChoiceSys Synora.CoprimeCatalysis.immuneChoiceSys ∧
        FaceEquiv (Synora.CoprimeCatalysis.ModulusSubsetProtocols {4})
          Synora.CoprimeCatalysis.sl23ChoiceSys Synora.CoprimeCatalysis.decoupledChoiceSys ∧
        ¬ FaceEquiv (Synora.CoprimeCatalysis.ModulusSubsetProtocols {3, 4})
          Synora.CoprimeCatalysis.sl23ChoiceSys Synora.CoprimeCatalysis.immuneChoiceSys ∧
        FaceEquiv (Synora.CoprimeCatalysis.ModulusSubsetProtocols {3, 4})
          Synora.CoprimeCatalysis.sl23ChoiceSys Synora.CoprimeCatalysis.decoupledChoiceSys ∧
        ¬ FaceEquiv (Synora.CoprimeCatalysis.ModulusSubsetProtocols {3, 4, 12})
          Synora.CoprimeCatalysis.sl23ChoiceSys Synora.CoprimeCatalysis.decoupledChoiceSys)) ∧
    -- 3. Silent-clock reindexing invariance
    ((∀ (V E : Type) [Fintype E] [DecidableEq V] (S : Parallaxis.MSys V E Unit)
        (W : Parallaxis.Clock) (_ : ∀ n, W n = false) (f : ℕ → ℕ),
        (∀ n, (W ∘ f) n = false) ∧
        (∀ n v, S.val (Parallaxis.constClock (W ∘ f)) n v = S.valBase 0 v) ∧
        (∀ v, S.limit (Parallaxis.constClock (W ∘ f)) v = S.valBase 0 v) ∧
        FullFaceEquiv
          (Synora.ClockCatalysis.msysFaceSystem S (Parallaxis.constClock (W ∘ f)))
          (Synora.ClockCatalysis.msysFaceSystem S (Parallaxis.constClock W))) ∧
      (∀ f : ℕ → ℕ,
        let W := Parallaxis.clockFromB Parallaxis.goedel1Sys () Parallaxis.goedel1Sys ()
        (∀ n, (W ∘ f) n = false) ∧
        Parallaxis.goedel1Sys.limit (Parallaxis.constClock (W ∘ f)) () = false ∧
        FullFaceEquiv
          (Synora.ClockCatalysis.msysFaceSystem Parallaxis.goedel1Sys (Parallaxis.constClock (W ∘ f)))
          (Synora.ClockCatalysis.msysFaceSystem Parallaxis.goedel1Sys (Parallaxis.constClock W)))) ∧
    -- 4. Sharp tick-supply pricing & capped stream forwarding on feedbackLoopFace
    ((∀ k : ℕ,
        ((Synora.ClockCatalysis.delayChainSys k).limit (Parallaxis.constClock Parallaxis.fullClock)
            (Fin.last k) = true ∧
          Parallaxis.goedel1Sys.limit (Parallaxis.constClock Parallaxis.fullClock) () = true) ∧
        (∀ n, shadow Synora.ClockCatalysis.silentSupplyProto
            (Synora.ClockCatalysis.delayLoopSys k) n = (false, false)) ∧
        (∀ (M : Type) (P : Protocol Synora.ClockCatalysis.feedbackLoopFace M),
          (∀ N, Synora.ClockCatalysis.ticksSupplied P
              (Synora.ClockCatalysis.delayLoopSys k) N < k + 1) →
          ∀ n, shadow P (Synora.ClockCatalysis.delayLoopSys k) n = (false, false)) ∧
        ((∀ N, k + 1 ≤ N →
            Synora.ClockCatalysis.ticksSupplied (Synora.ClockCatalysis.pulseSupplyProto (k + 1))
              (Synora.ClockCatalysis.delayLoopSys k) N = k + 1) ∧
          (∀ n, k + 1 ≤ n →
            (transcript (Synora.ClockCatalysis.pulseSupplyProto (k + 1))
              (Synora.ClockCatalysis.delayLoopSys k) n).1 = false) ∧
          (∀ n, k + 2 ≤ n →
            shadow (Synora.ClockCatalysis.pulseSupplyProto (k + 1))
              (Synora.ClockCatalysis.delayLoopSys k) n = (true, true)))) ∧
      ((∀ (M : Type) (P : Protocol Synora.ClockCatalysis.feedbackLoopFace M),
          (∀ N, Synora.ClockCatalysis.ticksSupplied P
              Synora.ClockCatalysis.goedelLoopSys N < 1) →
          ∀ n, shadow P Synora.ClockCatalysis.goedelLoopSys n = (false, false)) ∧
        ((∀ N, 1 ≤ N →
            Synora.ClockCatalysis.ticksSupplied (Synora.ClockCatalysis.pulseSupplyProto 1)
              Synora.ClockCatalysis.goedelLoopSys N = 1) ∧
          (∀ n, 1 ≤ n →
            (transcript (Synora.ClockCatalysis.pulseSupplyProto 1)
              Synora.ClockCatalysis.goedelLoopSys n).1 = false) ∧
          (∀ n, 2 ≤ n →
            shadow (Synora.ClockCatalysis.pulseSupplyProto 1)
              Synora.ClockCatalysis.goedelLoopSys n = (true, true)))) ∧
      (∀ (clk : Parallaxis.Clock) (m : ℕ) (U : FaceSystem Synora.ClockCatalysis.feedbackLoopFace)
          (n : ℕ),
        (transcript (Synora.ClockCatalysis.forwardCappedProto clk m) U n).1 =
          (clk n && decide (Parallaxis.MSys.ticks clk n < m)) ∧
        Synora.ClockCatalysis.ticksSupplied (Synora.ClockCatalysis.forwardCappedProto clk m) U n =
          min m (Parallaxis.MSys.ticks clk n) ∧
        Synora.ClockCatalysis.DrawsFrom clk (Synora.ClockCatalysis.forwardCappedProto clk m) U) ∧
      (∀ (k : ℕ) (clk : Parallaxis.Clock),
        (Synora.ClockCatalysis.LiftsPermanently
            (Synora.ClockCatalysis.forwardCappedProto clk (k + 1))
            (Synora.ClockCatalysis.delayLoopSys k) ↔
          ∃ N, k + 1 ≤ Parallaxis.MSys.ticks clk N) ∧
        ((∃ N, k + 1 ≤ Parallaxis.MSys.ticks clk N) →
          ∃ T₀, Parallaxis.MSys.ticks clk T₀ = k + 1 ∧
            (∀ N, T₀ ≤ N →
              Synora.ClockCatalysis.ticksSupplied
                (Synora.ClockCatalysis.forwardCappedProto clk (k + 1))
                (Synora.ClockCatalysis.delayLoopSys k) N = k + 1) ∧
            (∀ n, T₀ ≤ n →
              (transcript (Synora.ClockCatalysis.forwardCappedProto clk (k + 1))
                (Synora.ClockCatalysis.delayLoopSys k) n).1 = false) ∧
            (∀ n, T₀ + 1 ≤ n →
              shadow (Synora.ClockCatalysis.forwardCappedProto clk (k + 1))
                (Synora.ClockCatalysis.delayLoopSys k) n = (true, true))) ∧
        ((∀ N, Parallaxis.MSys.ticks clk N < k + 1) →
          ∀ (M : Type) (P : Protocol Synora.ClockCatalysis.feedbackLoopFace M),
            Synora.ClockCatalysis.DrawsFrom clk P (Synora.ClockCatalysis.delayLoopSys k) →
            (∀ n, shadow P (Synora.ClockCatalysis.delayLoopSys k) n = (false, false)) ∧
            ¬ Synora.ClockCatalysis.LiftsPermanently P (Synora.ClockCatalysis.delayLoopSys k))) ∧
      (let Wsync := Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock
        let clkSync := Synora.ClockCatalysis.vertex0Clock Synora.ClockCatalysis.asymPhaseTrueChan Wsync
        (¬ Synora.ClockCatalysis.asymCycleGraph.equation
            ((Synora.ClockCatalysis.asymCycleGraph.system Synora.ClockCatalysis.asymPhaseTrueChan).limit
              Wsync) 0 ∧
          ¬ Synora.ClockCatalysis.asymCycleGraph.equation
            ((Synora.ClockCatalysis.asymCycleGraph.system Synora.ClockCatalysis.asymPhaseTrueChan).limit
              Wsync) 1) ∧
        (∀ n, clkSync n = decide (n = 0)) ∧
        ((∀ N, 1 ≤ N →
            Synora.ClockCatalysis.ticksSupplied (Synora.ClockCatalysis.forwardCappedProto clkSync 1)
              (Synora.ClockCatalysis.delayLoopSys 0) N = 1) ∧
          (∀ n, 1 ≤ n →
            (transcript (Synora.ClockCatalysis.forwardCappedProto clkSync 1)
              (Synora.ClockCatalysis.delayLoopSys 0) n).1 = false) ∧
          (∀ n, 2 ≤ n →
            shadow (Synora.ClockCatalysis.forwardCappedProto clkSync 1)
              (Synora.ClockCatalysis.delayLoopSys 0) n = (true, true)) ∧
          Synora.ClockCatalysis.LiftsPermanently
            (Synora.ClockCatalysis.forwardCappedProto clkSync 1)
            (Synora.ClockCatalysis.delayLoopSys 0)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ (M : Type) (P : Protocol Synora.ClockCatalysis.feedbackLoopFace M),
          Synora.ClockCatalysis.DrawsFrom clkSync P (Synora.ClockCatalysis.delayLoopSys k) →
          (∀ n, shadow P (Synora.ClockCatalysis.delayLoopSys k) n = (false, false)) ∧
          ¬ Synora.ClockCatalysis.LiftsPermanently P (Synora.ClockCatalysis.delayLoopSys k)))) ∧
    -- 5. Exact joint repair-and-lift price law on asymCycleGraph, phase wiring, and equal-cap control
    ((Parallaxis.Repair.Cycle.price Synora.ClockCatalysis.asymTwist 5 true = 1 ∧
        Parallaxis.Repair.Cycle.price Synora.ClockCatalysis.asymTwist 5 false = 4 ∧
        (¬ ∃ v, Parallaxis.Repair.Cycle.Repeats v 5 ∧ Parallaxis.Repair.Fair v ∧
          Parallaxis.Repair.Cap v 0 ∧
          ∀ i, ¬ Parallaxis.Repair.Broken Nat.succ Synora.ClockCatalysis.asymTwist v i) ∧
        ((∃ v, Parallaxis.Repair.Cycle.Repeats v 5 ∧ Parallaxis.Repair.Fair v ∧
            Parallaxis.Repair.Cap v 1 ∧
            Parallaxis.Repair.survives Nat.succ Synora.ClockCatalysis.asymTwist v =
              Parallaxis.Repair.Cycle.phase Synora.ClockCatalysis.asymTwist true) ∧
          (¬ ∃ v, Parallaxis.Repair.Cycle.Repeats v 5 ∧ Parallaxis.Repair.Fair v ∧
            Parallaxis.Repair.Cap v 1 ∧
            Parallaxis.Repair.survives Nat.succ Synora.ClockCatalysis.asymTwist v =
              Parallaxis.Repair.Cycle.phase Synora.ClockCatalysis.asymTwist false)) ∧
        (∃ v, Parallaxis.Repair.Cycle.Repeats v 5 ∧ Parallaxis.Repair.Fair v ∧
          Parallaxis.Repair.Cap v 4 ∧
          Parallaxis.Repair.survives Nat.succ Synora.ClockCatalysis.asymTwist v =
            Parallaxis.Repair.Cycle.phase Synora.ClockCatalysis.asymTwist false) ∧
        IsLeast {k | 0 < k ∧ Parallaxis.Repair.Cycle.OddBlock 12 k} 4) ∧
      ((∀ b (i : Fin 5),
          Synora.ClockCatalysis.asymPhaseVal b i = true ↔
            Parallaxis.Repair.Cycle.phase Synora.ClockCatalysis.asymTwist b i.val) ∧
        (∀ x : Fin 5 → Bool,
          (∀ i : Fin 5, Synora.ClockCatalysis.asymCycleGraph.equation x i) ↔
            ∃! b : Bool, ∀ i : Fin 5, x i = Synora.ClockCatalysis.asymPhaseVal b i) ∧
        (∀ W2 : Bool → Parallaxis.Clock,
          Parallaxis.Repair.Fair
            (Parallaxis.Repair.Graph.ticks Synora.ClockCatalysis.asymPhaseTrueChan W2) →
          (Synora.ClockCatalysis.asymCycleGraph.system Synora.ClockCatalysis.asymPhaseTrueChan).limit
              W2 1 = false ∧
          ¬ (∀ i : Fin 5,
              (Synora.ClockCatalysis.asymCycleGraph.system
                Synora.ClockCatalysis.asymPhaseTrueChan).limit W2 i =
              Synora.ClockCatalysis.asymPhaseVal false i))) ∧
      (∀ (k D : ℕ) (b : Bool),
        ((∃ W : Fin 5 → Parallaxis.Clock,
            Parallaxis.Repair.Fair (Parallaxis.Repair.Graph.ticks id W) ∧
            Parallaxis.Repair.Cap (Parallaxis.Repair.Graph.ticks id W) D ∧
            (∀ i : Fin 5,
              Synora.ClockCatalysis.asymCycleGraph.equation
                ((Synora.ClockCatalysis.asymCycleGraph.system id).limit W) i) ∧
            (∀ i : Fin 5,
              (Synora.ClockCatalysis.asymCycleGraph.system id).limit W i =
                Synora.ClockCatalysis.asymPhaseVal b i) ∧
            ∃ (M : Type) (P : Protocol Synora.ClockCatalysis.feedbackLoopFace M),
              Synora.ClockCatalysis.DrawsFrom (Synora.ClockCatalysis.vertex0Clock id W) P
                (Synora.ClockCatalysis.delayLoopSys k) ∧
              Synora.ClockCatalysis.LiftsPermanently P (Synora.ClockCatalysis.delayLoopSys k)) ↔
          (if b then 1 ≤ D else k + 4 ≤ D)) ∧
        ((∃ W2 : Bool → Parallaxis.Clock,
            Parallaxis.Repair.Fair
              (Parallaxis.Repair.Graph.ticks (Synora.ClockCatalysis.asymPhaseChan b) W2) ∧
            Parallaxis.Repair.Cap
              (Parallaxis.Repair.Graph.ticks (Synora.ClockCatalysis.asymPhaseChan b) W2) D ∧
            (∀ i : Fin 5,
              Synora.ClockCatalysis.asymCycleGraph.equation
                ((Synora.ClockCatalysis.asymCycleGraph.system
                  (Synora.ClockCatalysis.asymPhaseChan b)).limit W2) i) ∧
            (∀ i : Fin 5,
              (Synora.ClockCatalysis.asymCycleGraph.system
                (Synora.ClockCatalysis.asymPhaseChan b)).limit W2 i =
                Synora.ClockCatalysis.asymPhaseVal b i) ∧
            Synora.ClockCatalysis.LiftsPermanently
              (Synora.ClockCatalysis.forwardCappedProto
                (Synora.ClockCatalysis.vertex0Clock (Synora.ClockCatalysis.asymPhaseChan b) W2)
                (k + 1))
              (Synora.ClockCatalysis.delayLoopSys k)) ↔
          (if b then 1 ≤ D else k + 4 ≤ D))) ∧
      (let W0 := Synora.ClockCatalysis.asymPhaseFalseClocks 0 5
        let W1 := Synora.ClockCatalysis.asymPhaseFalseClocks 1 5
        let S := Synora.ClockCatalysis.asymCycleGraph.system Synora.ClockCatalysis.asymPhaseFalseChan
        let clk0 := Synora.ClockCatalysis.vertex0Clock Synora.ClockCatalysis.asymPhaseFalseChan W0
        let clk1 := Synora.ClockCatalysis.vertex0Clock Synora.ClockCatalysis.asymPhaseFalseChan W1
        (Parallaxis.Repair.Fair
            (Parallaxis.Repair.Graph.ticks Synora.ClockCatalysis.asymPhaseFalseChan W0) ∧
          Parallaxis.Repair.Fair
            (Parallaxis.Repair.Graph.ticks Synora.ClockCatalysis.asymPhaseFalseChan W1) ∧
          (∀ D, Parallaxis.Repair.Cap
              (Parallaxis.Repair.Graph.ticks Synora.ClockCatalysis.asymPhaseFalseChan W0) D ↔
            5 ≤ D) ∧
          (∀ D, Parallaxis.Repair.Cap
              (Parallaxis.Repair.Graph.ticks Synora.ClockCatalysis.asymPhaseFalseChan W1) D ↔
            5 ≤ D) ∧
          (∀ i : Fin 5, S.limit W0 i = Synora.ClockCatalysis.asymPhaseVal false i) ∧
          (∀ i : Fin 5, S.limit W1 i = Synora.ClockCatalysis.asymPhaseVal false i) ∧
          (∀ i : Fin 5, Synora.ClockCatalysis.asymCycleGraph.equation (S.limit W0) i) ∧
          (∀ i : Fin 5, Synora.ClockCatalysis.asymCycleGraph.equation (S.limit W1) i) ∧
          (∀ n, 5 ≤ n → ∀ i : Fin 5, S.val W0 n i = S.val W1 n i)) ∧
        ((∀ n, clk0 n = decide (n = 0)) ∧ (∀ n, clk1 n = decide (n ≤ 1))) ∧
        ((∀ (M : Type) (P : Protocol Synora.ClockCatalysis.feedbackLoopFace M),
            Synora.ClockCatalysis.DrawsFrom clk0 P (Synora.ClockCatalysis.delayLoopSys 1) →
            (∀ n, shadow P (Synora.ClockCatalysis.delayLoopSys 1) n = (false, false)) ∧
            ¬ Synora.ClockCatalysis.LiftsPermanently P (Synora.ClockCatalysis.delayLoopSys 1)) ∧
          shadow (Synora.ClockCatalysis.forwardCappedProto clk0 2)
            (Synora.ClockCatalysis.delayLoopSys 1) 3 = (false, false) ∧
          (∀ N, 2 ≤ N →
            Synora.ClockCatalysis.ticksSupplied (Synora.ClockCatalysis.forwardCappedProto clk1 2)
              (Synora.ClockCatalysis.delayLoopSys 1) N = 2) ∧
          (∀ n, 2 ≤ n →
            (transcript (Synora.ClockCatalysis.forwardCappedProto clk1 2)
              (Synora.ClockCatalysis.delayLoopSys 1) n).1 = false) ∧
          (∀ n, 3 ≤ n →
            shadow (Synora.ClockCatalysis.forwardCappedProto clk1 2)
              (Synora.ClockCatalysis.delayLoopSys 1) n = (true, true)) ∧
          Synora.ClockCatalysis.LiftsPermanently (Synora.ClockCatalysis.forwardCappedProto clk1 2)
            (Synora.ClockCatalysis.delayLoopSys 1)))) ∧
    -- 6. Disturbance-bound test on Parallaxis.recipSys & 1-clock contrast
    (((Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock false =
          Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0}) false) ∧
        (Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock true 0 ≠
          Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0}) true 0) ∧
        (∀ n, 1 ≤ n →
          Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock true n =
            Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0}) true n)) ∧
      FaceEquiv (Synora.ClockCatalysis.VertexSubsetProtocols {(0 : Fin 3)})
        Synora.ClockCatalysis.recipFullSys Synora.ClockCatalysis.recipSkipSys ∧
      (¬ FaceEquiv (PassiveProtocols (Synora.ClockCatalysis.msysFace (Fin 3)))
          Synora.ClockCatalysis.recipFullSys Synora.ClockCatalysis.recipSkipSys ∧
        Parallaxis.recipSys.limit (Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock) 1 = true ∧
        Parallaxis.recipSys.limit
          (Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0})) 1 = false ∧
        ¬ Parallaxis.recipSys.IsHole
          (Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock) Parallaxis.fullClock 2 ∧
        Parallaxis.recipSys.IsHole
          (Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0}))
          Parallaxis.fullClock 2) ∧
      ((∀ n, 1 ≤ n → ∀ v,
          Parallaxis.recipSys.val
            (Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock) n v =
          Parallaxis.recipSys.val
            (Parallaxis.pairClock Parallaxis.fullClock Parallaxis.fullClock) 1 v) ∧
        (∀ n, 2 ≤ n → ∀ v,
          Parallaxis.recipSys.val
            (Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0})) n v =
          Parallaxis.recipSys.val
            (Parallaxis.pairClock Parallaxis.fullClock (Parallaxis.skipClock {0})) 2 v)) ∧
      (∀ (V E : Type) [Fintype E] [DecidableEq V] (S : Parallaxis.MSys V E Unit) (v : V),
        S.limit (Parallaxis.constClock (Parallaxis.skipClock {0})) v =
          S.limit (Parallaxis.constClock Parallaxis.fullClock) v ∧
        (S.IsHole (Parallaxis.constClock (Parallaxis.skipClock {0})) (Parallaxis.skipClock {0}) v ↔
          S.IsHole (Parallaxis.constClock Parallaxis.fullClock) Parallaxis.fullClock v))) := by
  sorry

/-- **Gödel–Heisenberg Read–Move Reciprocity Across `Synora.Face`:**
1. **Exact `O(λ)` Duhamel bounds & containment bounds fresh distinction (`diakrisis` App. H.1):**
   for every finite `n`, observable algebra `D : Alg n`, Hermitian `H₀, V` with `H₀ ∈ D + D'`,
   `lam, t : ℝ`:
   - `‖e^{it(H₀ + λV)} - e^{itH₀}‖_{op} ≤ |t| |λ| ‖V‖_{op}`,
   - for every `X ∈ D`, `heisenbergFlow H₀ t X ∈ D` and
     `‖heisenbergFlow (H₀ + λV) t X - heisenbergFlow H₀ t X‖_{op} ≤ 2 |t| |λ| ‖V‖_{op} ‖X‖_{op}`,
   - for every `D'`-agreeing pair `(ρ₁, ρ₂)`, unitary `U`, `O`, and `Y ∈ D'`,
     `‖Tr((U ρ₁ Uᴴ - U ρ₂ Uᴴ) O)‖ ≤ 2 ‖Uᴴ O U - Y‖_{op}`,
   - and for every `O ∈ D'`, the evolved exterior trace difference under `H₀ + λV` is bounded
     by `4 |t| |λ| ‖V‖_{op} ‖O‖_{op}`.
2. **General Theorem 10 (`Q_R` vs. clock splits) & secular protection (`diakrisis` App. N):**
   `conservedAlg D H₀ hH₀ ≤ D`; at `λ = 0` (`H₀ ∈ D + D'`), every interior unitary `W ∈ D`
   leaves `D'`-expectations invariant and is `FullFaceEquiv` on `quantumMatrixFaceSystem D H₀`;
   if `W ∈ D` commutes with a Hermitian `H`, it commutes with `e^{itH}` for all `t` and is
   `FullFaceEquiv` at all orders; and any `X` scalar on each eigenspace projector `P i` commutes
   with `secularPart P V` for every `V`.
3. **Concrete 3-qubit model (`Qubit3`) separating clock splits vs. conserved inner flux `Q_R`
   under boundary vs. resonant deep probes:**
   - At `λ = 0` (`ham0 ω`, `ω ≠ 0`): `wCons ∈ Q_R`, `wClk ∈ intAlg \ Q_R`, both are
     `FullFaceEquiv` on `quantumMatrixFaceSystem intAlg (ham0 ω)`, `wCons` commutes with
     `e^{itH₀}` for all `t`, while `wClk` fails to commute with `e^{itH₀}` at `t = π / (2ω)`.
   - Boundary probe `hamBdry ω lam = H₀(ω) + λ Z_I ⊗ 1_F ⊗ Z_E` (`lam ≠ 0`): separates
     `D'`-agreeing `basisPlusState 0` vs. `basisPlusState 1` passively at tick `0`, resolves
     clock split `wClk` passively at tick `0`, yet preserves conserved inner flux `wCons` under
     `FullFaceEquiv` for all `ω, lam, ρ` and commutes with both off-resonant and resonant secular
     parts.
   - Deep probe `hamDeep ω lam = H₀(ω) + λ X_I ⊗ 1_F ⊗ X_E`: off-resonance (`ω = 2`),
     `secularPart ham0OffResProj vDeep = 0` (secularly protected); at exact resonance (`ω = 1`),
     `[xCons, secularPart ham0ResProj vDeep] ≠ 0` AND for every `lam ≠ 0`, `wCons` is resolved
     passively on `quantumMatrixFaceSystem intAlg (hamDeep 1 lam)` at `resonantState`.
4. **Clock-loop closure starvation characterization (`Parallaxis.Endogenous` on `msysFace`):**
   `FullFaceEquiv` characterization of `mutualFaceA`, exact iff characterization of rigidity
   (infinite `clockFromB` ↔ `B`'s mutual limit is `true`, preserving all limits and holes of `A`)
   vs. starvation (dead `clockFromB` ↔ `B`'s mutual limit is `false`, freezing `A` at snapshot
   `A.valBase (ticks clockFromB N)`), contrasted between starving `goedel1Sys` and rigid `true1Sys`.
5. **Noncanonical logical readings & single-`D` framing split (`Holes.LevelRigidity` &
   `Holes.ReadingArithmetic` on `frameFace`):**
   every noncanonical sound reading `(P, T)` admits a single valid `D` (`L.Valid D ∧ ¬ T D`)
   making `L.imp D` and `levelConj L D` trace-preserving frames with opposite truth verdicts for
   every `B` (separating `frameFaceSystem T B` under `TracePreservingFrames L`); canonicity is
   equivalent to cut truth `L.holds θ`, global `TracePreservingFrames`-invariance, and single-formula
   framing invariance; instantiated on r.e./co-r.e. `Rank.Reading ℕ` (splitting every trace via one
   `D`) and canonical `Quant.Reading` (preserving `Quant.Holds θ` and `TracePreservingFrames`).
6. **Unified silent-observation taxonomy across `Synora.Face`:**
   distinguishes `PassiveProtocols` (non-silent: separates `hamBdry 1 1` at tick `0`) from zero
   physical coupling (`ham0 1`: `FullFaceEquiv`), silent/disconnected clock (freezes every `MSys`
   at `valBase 0`), canonical reading (`TracePreservingFrames`-invariant), and preserved one-copy
   Hopf (`d4Twirl 1 ≡ q8Twirl 1 ≡ h8Twirl 1`) and depth-`≥ 1` checker (`BoxedSigmaProtocols`)
   controls.
7. **Query-synchronized, adaptive, passive, & open-loop disturbance laws, recording control,
   normalized witnesses, & internal frame splitting:**
   fixed-evolution departure bound `g ≤ 2 ‖O‖ ‖U W U† - X‖` and exact blindness iff `U W U† ∈ D`;
   adaptive first-read disturbance law and weak-coupling budget `g ≤ 4 |λ| T ‖V‖ ‖O‖` along the
   common memory and query prefix through the first differing shadow; query-synchronized, passive,
   and open-loop all-tick prefix disturbance laws; passive recording control `recordingKickProto 2 1`
   (passive, non-open-loop, memories diverge `0 ≠ 1` at step `1` while `prefixUnitary` and
   `prefixDwell` remain identical at all ticks); unit-norm normalized witnesses for both `vBdry`
   (`wClk`) and `vDeep` (`wCons`, `ω = 1`) with explicit departure `≥ 1 / 2`; internal frame-change
   characterization `W ∈ U(Q_R) ↔` `H₀` and `W† H₀ W` agree on all internal observables at all times;
   and common-start internal clock-split resolution (`basisPlusState 0`, `xClk`, `0` vs. `-1`)
   contrasted against initial-state rotation by `wCons` on `intPlusState` (`1` vs. `0` at `t = 0`).
8. **Spectral certification, exact detuned single-read optimum & threshold, repeated passive-kick
   control, & `ω = 2` controls:**
   certified spectral resolutions of `ham0 2` (`ham0OffResProj`) and `ham0 1` (`ham0ResProj`) plus
   the degeneracy-bridging matrix elements of `vDeep` in `ham0ResProj 1`; exact closed-form single-shot
   gap `(λ/r) sin(2rt) + (δλ/r²)(1 - cos(2rt))`, time-uniform detuning bound (`≤ |λ|/r + 2|δ||λ|/r²`
   and `≤ 3|λ|/|δ|`), exact `ω = 2` half-period sample `2λ/(1+λ²)` at `t = π/(2r)`, exact global
   single-read optimum `|b| + √(a² + b²)` (upper bound and attainment), and exact unit-contrast
   threshold `|δ| ≤ 2|λ|`; concrete `ω = 2` controls showing half-dwell `π/(4√2)` beats `1` at `λ = 1`
   (`1/√2 + 1/2 > 1`) while at `λ = tan(π/8) = √2 - 1` no single free dwell reaches `1` yet the 2-kick
   passive protocol reaches exact `1`; plus the general `m`-kick passive protocol
   `detunedKickProto 2 (tan(π/(4m)))` hitting exact unit contrast `1` at tick `m - 1` under vanishing
   secular coupling, accounted for under the dwell-time budget.
9. **Predictive solo-trace starvation criterion, recipient limit/hole law, concrete two-vertex
   controls, & Gödel onsets:**
   exact mutual solo-tick invariant, predictive iff criterion from `(falseMarks, trueMarks)` of the
   solo traces before running the mutual loop, exact freeze snapshots in both finite-supply regimes
   (frozen by `i* + j* - m*` under a common false mark), one-way solo stream vs. closed-loop
   time-warp comparison, exact recipient limit and hole (`IsHole (constClock W) W v`) prediction
   from solo marks across all infinite and finite regimes, the `(true1Sys, oneTickSys)` converse
   counterexample, the two-vertex hole-loss control (`twoVertHoleSys` vs. `goedel1Sys`) and
   transient-separation control (`delayChainSys 1` vs. `twoVertHoleSys`), and exact Gödel onset
   times (`0`, `1`, `2`).
10. **Unframed silence vs. uniform passive framed separation & canonical invariance:**
    universal `UnframedProtocols` silence for any `T, B`, uniform single-`D` split by the two fixed
    passive trace-preserving framed protocols `passiveImpProto L D` (`true`) and `passiveConjProto L D`
    (`false`) for every sound noncanonical reading, and the full hierarchy pairing unframed silence,
    arithmetic `Rank.Reading ℕ` passive framed split, and `Quant.Reading` invariance across all
    `TracePreservingFrames Quant.levels`. -/
theorem godel_heisenberg_read_move_reciprocity :
    -- 1. Exact O(λ) Duhamel bounds & containment bounds fresh distinction
    (∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n}
        {H₀ V : Matrix n n ℂ}, H₀.IsHermitian → V.IsHermitian →
      (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
      ∀ (lam t : ℝ),
        Synora.ReadMoveReciprocity.l2OpNorm
            (exp (t • (Complex.I • (H₀ + (lam : ℂ) • V))) - exp (t • (Complex.I • H₀))) ≤
          |t| * |lam| * Synora.ReadMoveReciprocity.l2OpNorm V ∧
        (∀ X ∈ D,
          Synora.ReadMoveReciprocity.heisenbergFlow H₀ t X ∈ D ∧
          Synora.ReadMoveReciprocity.l2OpNorm
              (Synora.ReadMoveReciprocity.heisenbergFlow (H₀ + (lam : ℂ) • V) t X -
                Synora.ReadMoveReciprocity.heisenbergFlow H₀ t X) ≤
            2 * |t| * |lam| * Synora.ReadMoveReciprocity.l2OpNorm V *
              Synora.ReadMoveReciprocity.l2OpNorm X) ∧
        (∀ (ρ₁ ρ₂ : Density n),
          (∀ O ∈ commutant D, (ρ₁.val * O).trace = (ρ₂.val * O).trace) →
          (∀ (U : Matrix.unitaryGroup n ℂ) (O Y : Matrix n n ℂ), Y ∈ commutant D →
            ‖((conjDensity U ρ₁).val * O).trace - ((conjDensity U ρ₂).val * O).trace‖ ≤
              2 * Synora.ReadMoveReciprocity.l2OpNorm
                ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)) ∧
          (∀ O ∈ commutant D,
            let U := exp (-(t • (Complex.I • (H₀ + (lam : ℂ) • V))))
            ‖(U * ρ₁.val * Uᴴ * O).trace - (U * ρ₂.val * Uᴴ * O).trace‖ ≤
              4 * |t| * |lam| * Synora.ReadMoveReciprocity.l2OpNorm V *
                Synora.ReadMoveReciprocity.l2OpNorm O))) ∧
    -- 2. General Theorem 10 & secular protection
    ((∀ {n : Type} [Fintype n] [DecidableEq n] (D : Alg n)
        (H₀ : Matrix n n ℂ) (hH₀ : H₀.IsHermitian),
        Synora.ReadMoveReciprocity.conservedAlg D H₀ hH₀ ≤ D ∧
        ((∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
          ∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
            ∀ ρ : Density n,
              (∀ O ∈ commutant D, ((conjDensity W ρ).val * O).trace = (ρ.val * O).trace) ∧
              FullFaceEquiv
                (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H₀ (conjDensity W ρ))
                (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H₀ ρ)) ∧
        (∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
          (W : Matrix n n ℂ) * H₀ = H₀ * (W : Matrix n n ℂ) →
          ∀ ρ : Density n,
            (∀ t : ℝ, (W : Matrix n n ℂ)ᴴ * exp (t • (Complex.I • H₀)) * (W : Matrix n n ℂ) =
              exp (t • (Complex.I • H₀))) ∧
            FullFaceEquiv
              (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H₀ (conjDensity W ρ))
              (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H₀ ρ))) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
        (P : Fin m → Matrix n n ℂ) (c : Fin m → ℂ) (X V : Matrix n n ℂ),
        (∀ i, X * P i = c i • P i) → (∀ i, P i * X = c i • P i) →
        X * Synora.ReadMoveReciprocity.secularPart P V =
          Synora.ReadMoveReciprocity.secularPart P V * X)) ∧
    -- 3. Concrete 3-qubit model (Qubit3): zero coupling, boundary leak, off-res vs. resonant deep leak
    ((∀ (ω : ℝ), ω ≠ 0 → ∀ ρ : Density Synora.ReadMoveReciprocity.Qubit3,
        ((Synora.ReadMoveReciprocity.wCons :
            Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) ∈
            Synora.ReadMoveReciprocity.conservedAlg Synora.ReadMoveReciprocity.intAlg
              (Synora.ReadMoveReciprocity.ham0 ω) (Synora.ReadMoveReciprocity.ham0_isHermitian ω) ∧
          (Synora.ReadMoveReciprocity.wClk :
            Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) ∈
            Synora.ReadMoveReciprocity.intAlg ∧
          (Synora.ReadMoveReciprocity.wClk :
            Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) ∉
            Synora.ReadMoveReciprocity.conservedAlg Synora.ReadMoveReciprocity.intAlg
              (Synora.ReadMoveReciprocity.ham0 ω) (Synora.ReadMoveReciprocity.ham0_isHermitian ω)) ∧
        FullFaceEquiv
          (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
            (Synora.ReadMoveReciprocity.ham0 ω) (conjDensity Synora.ReadMoveReciprocity.wCons ρ))
          (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
            (Synora.ReadMoveReciprocity.ham0 ω) ρ) ∧
        FullFaceEquiv
          (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
            (Synora.ReadMoveReciprocity.ham0 ω) (conjDensity Synora.ReadMoveReciprocity.wClk ρ))
          (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
            (Synora.ReadMoveReciprocity.ham0 ω) ρ) ∧
        (∀ t : ℝ,
          (Synora.ReadMoveReciprocity.wCons :
            Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ)ᴴ *
            exp (t • (Complex.I • Synora.ReadMoveReciprocity.ham0 ω)) *
            (Synora.ReadMoveReciprocity.wCons :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) =
          exp (t • (Complex.I • Synora.ReadMoveReciprocity.ham0 ω))) ∧
        ((Synora.ReadMoveReciprocity.wClk :
            Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ)ᴴ *
            exp ((Real.pi / (2 * ω)) • (Complex.I • Synora.ReadMoveReciprocity.ham0 ω)) *
            (Synora.ReadMoveReciprocity.wClk :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) ≠
          exp ((Real.pi / (2 * ω)) • (Complex.I • Synora.ReadMoveReciprocity.ham0 ω)))) ∧
      (∀ (ω lam : ℝ), lam ≠ 0 →
        ((∀ O ∈ commutant Synora.ReadMoveReciprocity.intAlg,
            ((Synora.ReadMoveReciprocity.basisPlusState 0).val * O).trace =
              ((Synora.ReadMoveReciprocity.basisPlusState 1).val * O).trace) ∧
          ¬ FaceEquiv
              (PassiveProtocols
                (Synora.ReadMoveReciprocity.quantumMatrixFace Synora.ReadMoveReciprocity.intAlg))
              (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
                (Synora.ReadMoveReciprocity.hamBdry ω lam)
                (Synora.ReadMoveReciprocity.basisPlusState 0))
              (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
                (Synora.ReadMoveReciprocity.hamBdry ω lam)
                (Synora.ReadMoveReciprocity.basisPlusState 1))) ∧
        (¬ FaceEquiv
            (PassiveProtocols
              (Synora.ReadMoveReciprocity.quantumMatrixFace Synora.ReadMoveReciprocity.intAlg))
            (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
              (Synora.ReadMoveReciprocity.hamBdry ω lam)
              (conjDensity Synora.ReadMoveReciprocity.wClk
                (Synora.ReadMoveReciprocity.basisPlusState 0)))
            (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
              (Synora.ReadMoveReciprocity.hamBdry ω lam)
              (Synora.ReadMoveReciprocity.basisPlusState 0))) ∧
        ((∀ ρ : Density Synora.ReadMoveReciprocity.Qubit3,
            FullFaceEquiv
              (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
                (Synora.ReadMoveReciprocity.hamBdry ω lam)
                (conjDensity Synora.ReadMoveReciprocity.wCons ρ))
              (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
                (Synora.ReadMoveReciprocity.hamBdry ω lam) ρ)) ∧
          Synora.ReadMoveReciprocity.xCons *
              Synora.ReadMoveReciprocity.secularPart
                Synora.ReadMoveReciprocity.ham0OffResProj Synora.ReadMoveReciprocity.vBdry =
            Synora.ReadMoveReciprocity.secularPart
                Synora.ReadMoveReciprocity.ham0OffResProj Synora.ReadMoveReciprocity.vBdry *
              Synora.ReadMoveReciprocity.xCons ∧
          Synora.ReadMoveReciprocity.xCons *
              Synora.ReadMoveReciprocity.secularPart
                Synora.ReadMoveReciprocity.ham0ResProj Synora.ReadMoveReciprocity.vBdry =
            Synora.ReadMoveReciprocity.secularPart
                Synora.ReadMoveReciprocity.ham0ResProj Synora.ReadMoveReciprocity.vBdry *
              Synora.ReadMoveReciprocity.xCons)) ∧
      ((Synora.ReadMoveReciprocity.secularPart
            Synora.ReadMoveReciprocity.ham0OffResProj Synora.ReadMoveReciprocity.vDeep = 0 ∧
          Synora.ReadMoveReciprocity.xCons *
              Synora.ReadMoveReciprocity.secularPart
                Synora.ReadMoveReciprocity.ham0OffResProj Synora.ReadMoveReciprocity.vDeep =
            Synora.ReadMoveReciprocity.secularPart
                Synora.ReadMoveReciprocity.ham0OffResProj Synora.ReadMoveReciprocity.vDeep *
              Synora.ReadMoveReciprocity.xCons) ∧
        (Synora.ReadMoveReciprocity.xCons *
            Synora.ReadMoveReciprocity.secularPart
              Synora.ReadMoveReciprocity.ham0ResProj Synora.ReadMoveReciprocity.vDeep ≠
          Synora.ReadMoveReciprocity.secularPart
              Synora.ReadMoveReciprocity.ham0ResProj Synora.ReadMoveReciprocity.vDeep *
            Synora.ReadMoveReciprocity.xCons ∧
          ∀ lam : ℝ, lam ≠ 0 →
            ¬ FaceEquiv
                (PassiveProtocols
                  (Synora.ReadMoveReciprocity.quantumMatrixFace Synora.ReadMoveReciprocity.intAlg))
                (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
                  Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 1 lam)
                  (conjDensity Synora.ReadMoveReciprocity.wCons
                    Synora.ReadMoveReciprocity.resonantState))
                (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
                  Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 1 lam)
                  Synora.ReadMoveReciprocity.resonantState)))) ∧
    -- 4. Clock-loop closure starvation characterization (Parallaxis.Endogenous)
    ((∀ {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA] [Fintype EB] [DecidableEq VB]
        (A : Parallaxis.MSys VA EA Unit) (outA : VA)
        (B : Parallaxis.MSys VB EB Unit) (outB : VB),
        (FullFaceEquiv (Synora.ReadMoveReciprocity.mutualFaceA A outA B outB)
            (Synora.ClockCatalysis.msysFaceSystem A (Parallaxis.constClock Parallaxis.fullClock)) ↔
          ∀ n v, Parallaxis.mutualValA A outA B outB n v = A.valBase n v) ∧
        (B.limit (Parallaxis.constClock (Parallaxis.clockFromA A outA B outB)) outB = true ↔
          Parallaxis.MSys.IsInfinite (Parallaxis.clockFromB A outA B outB)) ∧
        (B.limit (Parallaxis.constClock (Parallaxis.clockFromA A outA B outB)) outB = false ↔
          ∃ N : ℕ, ∀ m ≥ N, Parallaxis.clockFromB A outA B outB m = false) ∧
        (B.limit (Parallaxis.constClock (Parallaxis.clockFromA A outA B outB)) outB = true →
          (∀ v : VA, A.limit (Parallaxis.constClock (Parallaxis.clockFromB A outA B outB)) v =
            A.limit (Parallaxis.constClock Parallaxis.fullClock) v) ∧
          (∀ v : VA, A.IsHole (Parallaxis.constClock (Parallaxis.clockFromB A outA B outB))
              (Parallaxis.clockFromB A outA B outB) v ↔
            A.IsHole (Parallaxis.constClock Parallaxis.fullClock) Parallaxis.fullClock v)) ∧
        (B.limit (Parallaxis.constClock (Parallaxis.clockFromA A outA B outB)) outB = false →
          ∃ N : ℕ, (∀ m ≥ N, Parallaxis.clockFromB A outA B outB m = false) ∧
            ∀ n ≥ N, ∀ v : VA,
              Parallaxis.mutualValA A outA B outB n v =
                A.valBase (Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) N) v)) ∧
      (Parallaxis.goedel1Sys.limit (Parallaxis.constClock Parallaxis.fullClock) () = true ∧
        Parallaxis.goedel1Sys.limit
          (Parallaxis.constClock (fun n => Parallaxis.goedel1Sys.valBase n ())) () = true ∧
        Parallaxis.goedel1Sys.limit
          (Parallaxis.constClock
            (Parallaxis.clockFromB Parallaxis.goedel1Sys () Parallaxis.goedel1Sys ())) () = false ∧
        Parallaxis.goedel1Sys.limit
          (Parallaxis.constClock
            (Parallaxis.clockFromA Parallaxis.goedel1Sys () Parallaxis.goedel1Sys ())) () = false ∧
        ¬ FaceEquiv (PassiveProtocols (Synora.ClockCatalysis.msysFace Unit))
          (Synora.ReadMoveReciprocity.mutualFaceA Parallaxis.goedel1Sys () Parallaxis.goedel1Sys ())
          (Synora.ClockCatalysis.msysFaceSystem Parallaxis.goedel1Sys
            (Parallaxis.constClock Parallaxis.fullClock))) ∧
      (Synora.ReadMoveReciprocity.true1Sys.limit
          (Parallaxis.constClock
            (Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
              Synora.ReadMoveReciprocity.true1Sys ())) () = true ∧
        FullFaceEquiv
          (Synora.ReadMoveReciprocity.mutualFaceA Synora.ReadMoveReciprocity.true1Sys ()
            Synora.ReadMoveReciprocity.true1Sys ())
          (Synora.ClockCatalysis.msysFaceSystem Synora.ReadMoveReciprocity.true1Sys
            (Parallaxis.constClock Parallaxis.fullClock)))) ∧
    -- 5. Noncanonical logical readings & single-D framing split (Holes)
    ((∀ {F : Type} {L : LevelSemantics F} {P T : F → Prop},
        L.Sound P T →
        (¬ L.Canonical P →
          ∃ D : F, L.Valid D ∧ ¬ T D ∧
            (∀ A : F, L.SameTrace A (L.imp D A)) ∧
            (∀ A : F, L.SameTrace A (Synora.ReadMoveReciprocity.levelConj L D A)) ∧
            ∀ B : F,
              T (L.imp D B) ∧ ¬ T (Synora.ReadMoveReciprocity.levelConj L D B) ∧
              ¬ FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames L)
                (Synora.ReadMoveReciprocity.frameFaceSystem T B)
                (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => T B) B)) ∧
        (∀ (θ : Ordinal), (∀ γ, (∃ A, L.FirstFails A γ) → γ < θ) →
          (L.Canonical P ↔ ∀ A, T A ↔ L.holds θ A) ∧
          (L.Canonical P ↔
            ∀ A B, L.SameTrace A B →
              FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames L)
                (Synora.ReadMoveReciprocity.frameFaceSystem T A)
                (Synora.ReadMoveReciprocity.frameFaceSystem T B)) ∧
          (L.Canonical P ↔
            ∃ B, FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames L)
              (Synora.ReadMoveReciprocity.frameFaceSystem T B)
              (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => T B) B)))) ∧
      (∀ (R : Rank.Reading ℕ), (Fin 16 ↪ ℕ) → ∀ (P : ℕ → Prop),
        ((∀ A, P (Rank.codeFm (Function.Embedding.refl ℕ) A) ↔ R.Provable A) ∨
          (∀ A, P (Rank.codeFm (Function.Embedding.refl ℕ) A) ↔ R.True A)) →
        (REPred P ∨ REPred (fun n => ¬ P n)) →
        ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable ∧
        ∃ D : Rank.Fm ℕ,
          (Rank.levels (ι := ℕ)).Valid D ∧ ¬ R.True D ∧
          (∀ A, (Rank.levels (ι := ℕ)).SameTrace A (.imp D A)) ∧
          (∀ A, (Rank.levels (ι := ℕ)).SameTrace A
            (Synora.ReadMoveReciprocity.levelConj (Rank.levels (ι := ℕ)) D A)) ∧
          ∀ B, R.True (.imp D B) ∧
            ¬ R.True (Synora.ReadMoveReciprocity.levelConj (Rank.levels (ι := ℕ)) D B) ∧
            ¬ FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames (Rank.levels (ι := ℕ)))
              (Synora.ReadMoveReciprocity.frameFaceSystem R.True B)
              (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => R.True B) B)) ∧
      (∃ (θ : Ordinal) (R : Quant.Reading),
        Quant.levels.Canonical R.Provable ∧
        (∀ A, R.True A ↔ Quant.Holds θ A) ∧
        (∀ A B, Quant.levels.SameTrace A B →
          FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames Quant.levels)
            (Synora.ReadMoveReciprocity.frameFaceSystem R.True A)
            (Synora.ReadMoveReciprocity.frameFaceSystem R.True B)))) ∧
    -- 6. Silent-observation taxonomy & preserved one-copy Hopf / depth-≥1 checker controls
    (FullFaceEquiv
        (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
          (Synora.ReadMoveReciprocity.ham0 1) (Synora.ReadMoveReciprocity.basisPlusState 0))
        (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
          (Synora.ReadMoveReciprocity.ham0 1) (Synora.ReadMoveReciprocity.basisPlusState 1)) ∧
      (∀ (V E : Type) [Fintype E] [DecidableEq V] (S : Parallaxis.MSys V E Unit) (n : ℕ) (v : V),
        S.val1 (fun _ => false) n v = S.valBase 0 v) ∧
      (∃ R : Rank.Reading ℕ,
        ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable ∧
        ∃ D : Rank.Fm ℕ,
          (Rank.levels (ι := ℕ)).Valid D ∧ ¬ R.True D ∧
          ∀ B, R.True (.imp D B) ∧
            ¬ R.True (Synora.ReadMoveReciprocity.levelConj (Rank.levels (ι := ℕ)) D B)) ∧
      (let F1 : Face := ⟨Density (Bits 1) × Matrix (Bits 1) (Bits 1) ℂ, ℂ⟩
       let sys1 : (Matrix (Bits 1) (Bits 1) ℂ → Matrix (Bits 1) (Bits 1) ℂ) → FaceSystem F1 :=
         fun Phi => ⟨Unit, (), fun _ q => ((), (Phi q.1.val * q.2).trace)⟩
       FullFaceEquiv (sys1 (d4Twirl 1)) (sys1 (q8Twirl 1)) ∧
       FullFaceEquiv (sys1 (d4Twirl 1)) (sys1 (h8Twirl 1))) ∧
      FaceEquiv IncompleteFace.BoxedSigmaProtocols
        (IncompleteFace.checkerStackFaceSystem natEnv)
        (IncompleteFace.checkerStackFaceSystem clEnv)) ∧
    -- 7. Query-synchronized, adaptive, passive, & open-loop disturbance laws, recording control,
    --    normalized witnesses, & internal frame splitting
    ((∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n}
        (U W : Matrix.unitaryGroup n ℂ),
        (∀ (ρ : Density n) (O : Matrix n n ℂ), O ∈ commutant D →
          ∀ X ∈ D,
            ‖((conjDensity U (conjDensity W ρ)).val * O).trace - ((conjDensity U ρ).val * O).trace‖ ≤
              2 * Synora.ReadMoveReciprocity.l2OpNorm O *
                Synora.ReadMoveReciprocity.l2OpNorm
                  ((U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ - X)) ∧
        ((∀ (ρ : Density n) (O : Matrix n n ℂ), O ∈ commutant D →
            ((conjDensity U (conjDensity W ρ)).val * O).trace = ((conjDensity U ρ).val * O).trace) ↔
          (U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ ∈ D)) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
        (P : Protocol (Synora.ReadMoveReciprocity.quantumMatrixFace D) M)
        {H : Matrix n n ℂ}, H.IsHermitian →
        ∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
        ∀ (ρ : Density n) (k : ℕ),
        (∀ j < k,
          shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) j =
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) j) →
        let U := Synora.ReadMoveReciprocity.prefixUnitary P H ρ k
        let T := Synora.ReadMoveReciprocity.prefixDwell P H ρ k
        let O := (P.query (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k).1).2.2.1
        let g := ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k‖
        (∀ j ≤ k,
          (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) j).1 =
            (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) j).1) ∧
        Synora.ReadMoveReciprocity.prefixUnitary P H (conjDensity W ρ) k = U ∧
        Synora.ReadMoveReciprocity.prefixDwell P H (conjDensity W ρ) k = T ∧
        (∀ X ∈ D,
          g ≤ 2 * Synora.ReadMoveReciprocity.l2OpNorm O *
            Synora.ReadMoveReciprocity.l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
        (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
          (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
          ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
            g ≤ 4 * |lam| * T * Synora.ReadMoveReciprocity.l2OpNorm V *
              Synora.ReadMoveReciprocity.l2OpNorm O)) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
        (P : Protocol (Synora.ReadMoveReciprocity.quantumMatrixFace D) M)
        {H : Matrix n n ℂ}, H.IsHermitian →
        ∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
        ∀ (ρ : Density n) (k : ℕ),
        (∀ j ≤ k,
          P.query (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) j).1 =
            P.query (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) j).1) →
        let U := Synora.ReadMoveReciprocity.prefixUnitary P H ρ k
        let T := Synora.ReadMoveReciprocity.prefixDwell P H ρ k
        let O := (P.query (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k).1).2.2.1
        let g := ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k‖
        Synora.ReadMoveReciprocity.prefixUnitary P H (conjDensity W ρ) k = U ∧
        Synora.ReadMoveReciprocity.prefixDwell P H (conjDensity W ρ) k = T ∧
        (∀ X ∈ D,
          g ≤ 2 * Synora.ReadMoveReciprocity.l2OpNorm O *
            Synora.ReadMoveReciprocity.l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
        (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
          (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
          ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
            g ≤ 4 * |lam| * T * Synora.ReadMoveReciprocity.l2OpNorm V *
              Synora.ReadMoveReciprocity.l2OpNorm O)) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
        (P : Protocol (Synora.ReadMoveReciprocity.quantumMatrixFace D) M),
        PassiveProtocols (Synora.ReadMoveReciprocity.quantumMatrixFace D) M P →
        ∀ {H : Matrix n n ℂ}, H.IsHermitian →
        ∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
        ∀ (ρ : Density n) (k : ℕ),
        let U := Synora.ReadMoveReciprocity.prefixUnitary P H ρ k
        let T := Synora.ReadMoveReciprocity.prefixDwell P H ρ k
        let O := (P.query (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k).1).2.2.1
        let g := ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k‖
        Synora.ReadMoveReciprocity.prefixUnitary P H (conjDensity W ρ) k = U ∧
        Synora.ReadMoveReciprocity.prefixDwell P H (conjDensity W ρ) k = T ∧
        (∀ X ∈ D,
          g ≤ 2 * Synora.ReadMoveReciprocity.l2OpNorm O *
            Synora.ReadMoveReciprocity.l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
        (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
          (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
          ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
            g ≤ 4 * |lam| * T * Synora.ReadMoveReciprocity.l2OpNorm V *
              Synora.ReadMoveReciprocity.l2OpNorm O)) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n} {M : Type}
        (P : Protocol (Synora.ReadMoveReciprocity.quantumMatrixFace D) M),
        (∀ m a b, P.update m a = P.update m b) →
        ∀ {H : Matrix n n ℂ}, H.IsHermitian →
        ∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
        ∀ (ρ : Density n) (k : ℕ),
        let U := Synora.ReadMoveReciprocity.prefixUnitary P H ρ k
        let T := Synora.ReadMoveReciprocity.prefixDwell P H ρ k
        let O := (P.query (run P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k).1).2.2.1
        let g := ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem D H ρ) k‖
        Synora.ReadMoveReciprocity.prefixUnitary P H (conjDensity W ρ) k = U ∧
        Synora.ReadMoveReciprocity.prefixDwell P H (conjDensity W ρ) k = T ∧
        (∀ X ∈ D,
          g ≤ 2 * Synora.ReadMoveReciprocity.l2OpNorm O *
            Synora.ReadMoveReciprocity.l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
        (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
          (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
          ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
            g ≤ 4 * |lam| * T * Synora.ReadMoveReciprocity.l2OpNorm V *
              Synora.ReadMoveReciprocity.l2OpNorm O)) ∧
      (let P := Synora.ReadMoveReciprocity.recordingKickProto 2 1
       let sysBase := Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
         Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 2 1)
         Synora.ReadMoveReciprocity.resonantState
       let sysSplit := Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
         Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 2 1)
         (conjDensity Synora.ReadMoveReciprocity.wCons Synora.ReadMoveReciprocity.resonantState)
       PassiveProtocols (Synora.ReadMoveReciprocity.quantumMatrixFace
         Synora.ReadMoveReciprocity.intAlg) ℂ P ∧
       ¬ (∀ m a b, P.update m a = P.update m b) ∧
       (run P sysBase 1).1 = 1 ∧
       (run P sysSplit 1).1 = 0 ∧
       (run P sysSplit 1).1 ≠ (run P sysBase 1).1 ∧
       (∀ k : ℕ,
         Synora.ReadMoveReciprocity.prefixUnitary P (Synora.ReadMoveReciprocity.hamDeep 2 1)
           (conjDensity Synora.ReadMoveReciprocity.wCons Synora.ReadMoveReciprocity.resonantState) k =
         Synora.ReadMoveReciprocity.prefixUnitary P (Synora.ReadMoveReciprocity.hamDeep 2 1)
           Synora.ReadMoveReciprocity.resonantState k ∧
         Synora.ReadMoveReciprocity.prefixDwell P (Synora.ReadMoveReciprocity.hamDeep 2 1)
           (conjDensity Synora.ReadMoveReciprocity.wCons Synora.ReadMoveReciprocity.resonantState) k =
         Synora.ReadMoveReciprocity.prefixDwell P (Synora.ReadMoveReciprocity.hamDeep 2 1)
           Synora.ReadMoveReciprocity.resonantState k)) ∧
      (∀ (ω lam : ℝ), lam ≠ 0 →
        ∃ (q : (Synora.ReadMoveReciprocity.quantumMatrixFace Synora.ReadMoveReciprocity.intAlg).Q),
          Synora.ReadMoveReciprocity.l2OpNorm Synora.ReadMoveReciprocity.vBdry = 1 ∧
          Synora.ReadMoveReciprocity.l2OpNorm q.2.2.1 = 1 ∧
          |q.2.1| = Real.pi / (4 * |lam|) ∧
          let P : Protocol (Synora.ReadMoveReciprocity.quantumMatrixFace
              Synora.ReadMoveReciprocity.intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
          PassiveProtocols (Synora.ReadMoveReciprocity.quantumMatrixFace
              Synora.ReadMoveReciprocity.intAlg) Unit P ∧
          Synora.ReadMoveReciprocity.prefixDwell P (Synora.ReadMoveReciprocity.hamBdry ω lam)
              (Synora.ReadMoveReciprocity.basisPlusState 0) 0 = Real.pi / (4 * |lam|) ∧
          ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
                Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamBdry ω lam)
                (conjDensity Synora.ReadMoveReciprocity.wClk
                  (Synora.ReadMoveReciprocity.basisPlusState 0))) 0 -
              shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
                Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamBdry ω lam)
                (Synora.ReadMoveReciprocity.basisPlusState 0)) 0‖ = 1 ∧
          (∀ X ∈ Synora.ReadMoveReciprocity.intAlg,
            (1 / 2 : ℝ) ≤ Synora.ReadMoveReciprocity.l2OpNorm
              (Synora.ReadMoveReciprocity.prefixUnitary P
                  (Synora.ReadMoveReciprocity.hamBdry ω lam)
                  (Synora.ReadMoveReciprocity.basisPlusState 0) 0 *
                (Synora.ReadMoveReciprocity.wClk :
                  Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) *
                (Synora.ReadMoveReciprocity.prefixUnitary P
                  (Synora.ReadMoveReciprocity.hamBdry ω lam)
                  (Synora.ReadMoveReciprocity.basisPlusState 0) 0)ᴴ - X))) ∧
      (∀ (lam : ℝ), lam ≠ 0 →
        let q : (Synora.ReadMoveReciprocity.quantumMatrixFace
            Synora.ReadMoveReciprocity.intAlg).Q :=
          ⟨⟨1, one_mem _⟩, Real.pi / (4 * lam),
            ⟨Synora.ReadMoveReciprocity.zExtMat,
              Synora.ReadMoveReciprocity.zExtMat_mem_commutant⟩⟩
        let P : Protocol (Synora.ReadMoveReciprocity.quantumMatrixFace
            Synora.ReadMoveReciprocity.intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
        Synora.ReadMoveReciprocity.l2OpNorm Synora.ReadMoveReciprocity.vDeep = 1 ∧
        Synora.ReadMoveReciprocity.l2OpNorm Synora.ReadMoveReciprocity.zExtMat = 1 ∧
        PassiveProtocols (Synora.ReadMoveReciprocity.quantumMatrixFace
            Synora.ReadMoveReciprocity.intAlg) Unit P ∧
        Synora.ReadMoveReciprocity.prefixDwell P (Synora.ReadMoveReciprocity.hamDeep 1 lam)
            Synora.ReadMoveReciprocity.resonantState 0 = Real.pi / (4 * |lam|) ∧
        ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
              Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 1 lam)
              (conjDensity Synora.ReadMoveReciprocity.wCons
                Synora.ReadMoveReciprocity.resonantState)) 0 -
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
              Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 1 lam)
              Synora.ReadMoveReciprocity.resonantState) 0‖ = 1 ∧
        (∀ X ∈ Synora.ReadMoveReciprocity.intAlg,
          (1 / 2 : ℝ) ≤ Synora.ReadMoveReciprocity.l2OpNorm
            (Synora.ReadMoveReciprocity.prefixUnitary P
                (Synora.ReadMoveReciprocity.hamDeep 1 lam)
                Synora.ReadMoveReciprocity.resonantState 0 *
              (Synora.ReadMoveReciprocity.wCons :
                Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) *
              (Synora.ReadMoveReciprocity.prefixUnitary P
                (Synora.ReadMoveReciprocity.hamDeep 1 lam)
                Synora.ReadMoveReciprocity.resonantState 0)ᴴ - X))) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {D : Alg n}
        {H₀ : Matrix n n ℂ} (hH₀ : H₀.IsHermitian),
        (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
        ∀ (W : Matrix.unitaryGroup n ℂ), (W : Matrix n n ℂ) ∈ D →
          ((W : Matrix n n ℂ) ∈ Synora.ReadMoveReciprocity.conservedAlg D H₀ hH₀ ↔
            ∀ (t : ℝ) (ρ : Density n) (X : Matrix n n ℂ), X ∈ D →
              let U₀ := exp (-(t • (Complex.I • H₀)))
              let H' := (W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ)
              let U' := exp (-(t • (Complex.I • H')))
              (U₀ * ρ.val * U₀ᴴ * X).trace = (U' * ρ.val * U'ᴴ * X).trace)) ∧
      (∀ (ω : ℝ), ω ≠ 0 →
        let t := Real.pi / (4 * ω)
        let U₀ := exp (-(t • (Complex.I • Synora.ReadMoveReciprocity.ham0 ω)))
        let H' := (Synora.ReadMoveReciprocity.wClk :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ)ᴴ *
            Synora.ReadMoveReciprocity.ham0 ω *
            (Synora.ReadMoveReciprocity.wClk :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ)
        let U' := exp (-(t • (Complex.I • H')))
        (Synora.ReadMoveReciprocity.xClk ∈ Synora.ReadMoveReciprocity.intAlg ∧
          (U₀ * (Synora.ReadMoveReciprocity.basisPlusState 0).val * U₀ᴴ *
            Synora.ReadMoveReciprocity.xClk).trace = 0 ∧
          (U' * (Synora.ReadMoveReciprocity.basisPlusState 0).val * U'ᴴ *
            Synora.ReadMoveReciprocity.xClk).trace = -1) ∧
        (((Synora.ReadMoveReciprocity.wCons :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ)ᴴ *
            Synora.ReadMoveReciprocity.ham0 ω *
            (Synora.ReadMoveReciprocity.wCons :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) =
            Synora.ReadMoveReciprocity.ham0 ω) ∧
          (Synora.ReadMoveReciprocity.intPlusState.val *
            Synora.ReadMoveReciprocity.xClk).trace = 1 ∧
          ((conjDensity Synora.ReadMoveReciprocity.wCons
              Synora.ReadMoveReciprocity.intPlusState).val *
            Synora.ReadMoveReciprocity.xClk).trace = 0))) ∧
    -- 8. Spectral certification, exact detuned single-read optimum & threshold,
    --    repeated passive-kick control, & concrete `ω = 2` controls
    ((((∑ i : Fin 4, Synora.ReadMoveReciprocity.ham0OffResProj i) = 1 ∧
          (∀ i : Fin 4, (Synora.ReadMoveReciprocity.ham0OffResProj i).IsHermitian) ∧
          (∀ i j : Fin 4,
            Synora.ReadMoveReciprocity.ham0OffResProj i *
                Synora.ReadMoveReciprocity.ham0OffResProj j =
              if i = j then Synora.ReadMoveReciprocity.ham0OffResProj i else 0) ∧
          Synora.ReadMoveReciprocity.ham0 2 =
            (3 : ℂ) • Synora.ReadMoveReciprocity.ham0OffResProj 0 +
            (1 : ℂ) • Synora.ReadMoveReciprocity.ham0OffResProj 1 +
            (-1 : ℂ) • Synora.ReadMoveReciprocity.ham0OffResProj 2 +
            (-3 : ℂ) • Synora.ReadMoveReciprocity.ham0OffResProj 3) ∧
        ((∑ i : Fin 3, Synora.ReadMoveReciprocity.ham0ResProj i) = 1 ∧
          (∀ i : Fin 3, (Synora.ReadMoveReciprocity.ham0ResProj i).IsHermitian) ∧
          (∀ i j : Fin 3,
            Synora.ReadMoveReciprocity.ham0ResProj i *
                Synora.ReadMoveReciprocity.ham0ResProj j =
              if i = j then Synora.ReadMoveReciprocity.ham0ResProj i else 0) ∧
          Synora.ReadMoveReciprocity.ham0 1 =
            (2 : ℂ) • Synora.ReadMoveReciprocity.ham0ResProj 0 +
            (0 : ℂ) • Synora.ReadMoveReciprocity.ham0ResProj 1 +
            (-2 : ℂ) • Synora.ReadMoveReciprocity.ham0ResProj 2) ∧
        ((Synora.ReadMoveReciprocity.ham0ResProj 1 * Synora.ReadMoveReciprocity.vDeep *
            Synora.ReadMoveReciprocity.ham0ResProj 1) (0, 0, 1) (1, 0, 0) = 1 ∧
          (Synora.ReadMoveReciprocity.ham0ResProj 1 * Synora.ReadMoveReciprocity.vDeep *
            Synora.ReadMoveReciprocity.ham0ResProj 1) (1, 0, 0) (0, 0, 1) = 1 ∧
          (Synora.ReadMoveReciprocity.ham0ResProj 1 * Synora.ReadMoveReciprocity.vDeep *
            Synora.ReadMoveReciprocity.ham0ResProj 1) (0, 1, 0) (1, 1, 1) = 1 ∧
          (Synora.ReadMoveReciprocity.ham0ResProj 1 * Synora.ReadMoveReciprocity.vDeep *
            Synora.ReadMoveReciprocity.ham0ResProj 1) (1, 1, 1) (0, 1, 0) = 1)) ∧
      (∀ (ω lam t : ℝ), 0 < Real.sqrt ((ω - 1) ^ 2 + lam ^ 2) →
        let δ : ℝ := ω - 1
        let r : ℝ := Real.sqrt (δ ^ 2 + lam ^ 2)
        let U := exp (-(t • (Complex.I • Synora.ReadMoveReciprocity.hamDeep ω lam)))
        let sBase := (U * Synora.ReadMoveReciprocity.resonantState.val * Uᴴ *
          Synora.ReadMoveReciprocity.zExtMat).trace
        let sSplit := (U * (conjDensity Synora.ReadMoveReciprocity.wCons
          Synora.ReadMoveReciprocity.resonantState).val * Uᴴ *
          Synora.ReadMoveReciprocity.zExtMat).trace
        sBase = ((-(δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))) : ℝ) : ℂ) ∧
        sSplit = (((lam / r * Real.sin (2 * r * t)) : ℝ) : ℂ) ∧
        sSplit - sBase = (((lam / r * Real.sin (2 * r * t) +
          δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))) : ℝ) : ℂ) ∧
        ‖sSplit - sBase‖ ≤ |lam| / r + 2 * |δ| * |lam| / r ^ 2 ∧
        (δ ≠ 0 → ‖sSplit - sBase‖ ≤ 3 * |lam| / |δ|)) ∧
      (∀ lam : ℝ,
        let r : ℝ := Real.sqrt (1 + lam ^ 2)
        let U := exp (-((Real.pi / (2 * r)) • (Complex.I • Synora.ReadMoveReciprocity.hamDeep 2 lam)))
        (U * (conjDensity Synora.ReadMoveReciprocity.wCons
            Synora.ReadMoveReciprocity.resonantState).val * Uᴴ *
          Synora.ReadMoveReciprocity.zExtMat).trace -
          (U * Synora.ReadMoveReciprocity.resonantState.val * Uᴴ *
            Synora.ReadMoveReciprocity.zExtMat).trace =
          (((2 * lam / (1 + lam ^ 2)) : ℝ) : ℂ)) ∧
      (∀ (ω lam : ℝ), 0 < Real.sqrt ((ω - 1) ^ 2 + lam ^ 2) →
        let δ : ℝ := ω - 1
        let r : ℝ := Real.sqrt (δ ^ 2 + lam ^ 2)
        let a : ℝ := lam / r
        let b : ℝ := δ * lam / r ^ 2
        let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
        let gap : ℝ → ℝ := fun t =>
          let U := exp (-(t • (Complex.I • Synora.ReadMoveReciprocity.hamDeep ω lam)))
          ‖(U * (conjDensity Synora.ReadMoveReciprocity.wCons
              Synora.ReadMoveReciprocity.resonantState).val * Uᴴ *
            Synora.ReadMoveReciprocity.zExtMat).trace -
            (U * Synora.ReadMoveReciprocity.resonantState.val * Uᴴ *
              Synora.ReadMoveReciprocity.zExtMat).trace‖
        (∀ t : ℝ, gap t ≤ |b| + R) ∧
        (∃ t : ℝ, gap t = |b| + R) ∧
        (1 ≤ |b| + R ↔ |δ| ≤ 2 * |lam|) ∧
        ((∃ t : ℝ, 1 ≤ gap t) ↔ |δ| ≤ 2 * |lam|)) ∧
      ((let tHalf : ℝ := Real.pi / (4 * Real.sqrt 2)
        let U := exp (-(tHalf • (Complex.I • Synora.ReadMoveReciprocity.hamDeep 2 1)))
        (U * (conjDensity Synora.ReadMoveReciprocity.wCons
            Synora.ReadMoveReciprocity.resonantState).val * Uᴴ *
          Synora.ReadMoveReciprocity.zExtMat).trace -
          (U * Synora.ReadMoveReciprocity.resonantState.val * Uᴴ *
            Synora.ReadMoveReciprocity.zExtMat).trace =
          (((1 / Real.sqrt 2 + 1 / 2 : ℝ)) : ℂ) ∧
        (1 : ℝ) < 1 / Real.sqrt 2 + 1 / 2) ∧
       (let lam : ℝ := Real.tan (Real.pi / 8)
        lam = Real.sqrt 2 - 1 ∧
        2 * |lam| < |(2 : ℝ) - 1| ∧
        (∀ t : ℝ,
          let U := exp (-(t • (Complex.I • Synora.ReadMoveReciprocity.hamDeep 2 lam)))
          ‖(U * (conjDensity Synora.ReadMoveReciprocity.wCons
              Synora.ReadMoveReciprocity.resonantState).val * Uᴴ *
            Synora.ReadMoveReciprocity.zExtMat).trace -
            (U * Synora.ReadMoveReciprocity.resonantState.val * Uᴴ *
              Synora.ReadMoveReciprocity.zExtMat).trace‖ < 1) ∧
        shadow (Synora.ReadMoveReciprocity.detunedKickProto 2 lam)
          (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
            (Synora.ReadMoveReciprocity.hamDeep 2 lam) Synora.ReadMoveReciprocity.resonantState) 1 = 1 ∧
        shadow (Synora.ReadMoveReciprocity.detunedKickProto 2 lam)
          (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem Synora.ReadMoveReciprocity.intAlg
            (Synora.ReadMoveReciprocity.hamDeep 2 lam)
            (conjDensity Synora.ReadMoveReciprocity.wCons
              Synora.ReadMoveReciprocity.resonantState)) 1 = 0 ∧
        Synora.ReadMoveReciprocity.prefixDwell (Synora.ReadMoveReciprocity.detunedKickProto 2 lam)
          (Synora.ReadMoveReciprocity.hamDeep 2 lam) Synora.ReadMoveReciprocity.resonantState 1 =
          2 * (Real.pi / (2 * Real.sqrt (1 + lam ^ 2))))) ∧
      (∀ m : ℕ, 0 < m →
        let α : ℝ := Real.pi / (4 * (m : ℝ))
        let lam : ℝ := Real.tan α
        let r : ℝ := Real.sqrt (1 + lam ^ 2)
        let P := Synora.ReadMoveReciprocity.detunedKickProto 2 lam
        let T := Synora.ReadMoveReciprocity.prefixDwell P
          (Synora.ReadMoveReciprocity.hamDeep 2 lam) Synora.ReadMoveReciprocity.resonantState (m - 1)
        let U := Synora.ReadMoveReciprocity.prefixUnitary P
          (Synora.ReadMoveReciprocity.hamDeep 2 lam) Synora.ReadMoveReciprocity.resonantState (m - 1)
        0 < lam ∧
        PassiveProtocols (Synora.ReadMoveReciprocity.quantumMatrixFace
          Synora.ReadMoveReciprocity.intAlg) Unit P ∧
        T = (m : ℝ) * (Real.pi / (2 * r)) ∧
        shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
          Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 2 lam)
          Synora.ReadMoveReciprocity.resonantState) (m - 1) = 1 ∧
        shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
          Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 2 lam)
          (conjDensity Synora.ReadMoveReciprocity.wCons
            Synora.ReadMoveReciprocity.resonantState)) (m - 1) = 0 ∧
        ‖shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
              Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 2 lam)
              (conjDensity Synora.ReadMoveReciprocity.wCons
                Synora.ReadMoveReciprocity.resonantState)) (m - 1) -
            shadow P (Synora.ReadMoveReciprocity.quantumMatrixFaceSystem
              Synora.ReadMoveReciprocity.intAlg (Synora.ReadMoveReciprocity.hamDeep 2 lam)
              Synora.ReadMoveReciprocity.resonantState) (m - 1)‖ = 1 ∧
        1 ≤ 4 * |lam| * T * Synora.ReadMoveReciprocity.l2OpNorm Synora.ReadMoveReciprocity.vDeep *
          Synora.ReadMoveReciprocity.l2OpNorm Synora.ReadMoveReciprocity.zExtMat ∧
        (∀ X ∈ Synora.ReadMoveReciprocity.intAlg,
          (1 / 2 : ℝ) ≤ Synora.ReadMoveReciprocity.l2OpNorm
            (U * (Synora.ReadMoveReciprocity.wCons :
              Matrix Synora.ReadMoveReciprocity.Qubit3 Synora.ReadMoveReciprocity.Qubit3 ℂ) *
              Uᴴ - X)))) ∧
    -- 9. Predictive solo-trace starvation criterion, recipient limit/hole law, concrete controls,
    --    & Gödel onsets
    ((∀ {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA] [Fintype EB] [DecidableEq VB]
        (A : Parallaxis.MSys VA EA Unit) (outA : VA)
        (B : Parallaxis.MSys VB EB Unit) (outB : VB),
        let f := Synora.ReadMoveReciprocity.soloTrace A outA
        let g := Synora.ReadMoveReciprocity.soloTrace B outB
        (∀ n : ℕ,
          Parallaxis.MSys.ticks f (Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n) =
            Parallaxis.MSys.ticks g (Parallaxis.MSys.ticks (Parallaxis.clockFromA A outA B outB) n)) ∧
        (Parallaxis.MSys.IsInfinite (Parallaxis.clockFromB A outA B outB) ↔
          Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
            (Synora.ReadMoveReciprocity.falseMarks g) ∧
          Synora.ReadMoveReciprocity.trueMarks f ⊆ Synora.ReadMoveReciprocity.trueMarks g) ∧
        (Parallaxis.MSys.IsInfinite (Parallaxis.clockFromA A outA B outB) ↔
          Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
            (Synora.ReadMoveReciprocity.falseMarks g) ∧
          Synora.ReadMoveReciprocity.trueMarks g ⊆ Synora.ReadMoveReciprocity.trueMarks f) ∧
        ((Parallaxis.MSys.IsInfinite (Parallaxis.clockFromB A outA B outB) ∧
            Parallaxis.MSys.IsInfinite (Parallaxis.clockFromA A outA B outB)) ↔
          Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
            (Synora.ReadMoveReciprocity.falseMarks g) ∧
          Parallaxis.MSys.IsInfinite f ∧ Parallaxis.MSys.IsInfinite g) ∧
        ((∃ m, m ∈ Synora.ReadMoveReciprocity.falseMarks f ∧
            m ∈ Synora.ReadMoveReciprocity.falseMarks g) →
          ∃ m i j : ℕ,
            (f i = false ∧ Parallaxis.MSys.ticks f i = m ∧
              ∀ i' < i, ¬ (f i' = false ∧ Parallaxis.MSys.ticks f i' = m)) ∧
            (g j = false ∧ Parallaxis.MSys.ticks g j = m ∧
              ∀ j' < j, ¬ (g j' = false ∧ Parallaxis.MSys.ticks g j' = m)) ∧
            (∀ m' < m, ¬ (m' ∈ Synora.ReadMoveReciprocity.falseMarks f ∧
              m' ∈ Synora.ReadMoveReciprocity.falseMarks g)) ∧
            (∀ n, Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n ≤ i ∧
              Parallaxis.MSys.ticks (Parallaxis.clockFromA A outA B outB) n ≤ j) ∧
            (∀ n ≥ i + j - m,
              Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n = i ∧
              Parallaxis.MSys.ticks (Parallaxis.clockFromA A outA B outB) n = j ∧
              (∀ v : VA, Parallaxis.mutualValA A outA B outB n v = A.valBase i v) ∧
              (∀ v : VB, Parallaxis.mutualValB A outA B outB n v = B.valBase j v))) ∧
        (Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
            (Synora.ReadMoveReciprocity.falseMarks g) →
          ¬ (Synora.ReadMoveReciprocity.trueMarks f ⊆ Synora.ReadMoveReciprocity.trueMarks g) →
          ∃ m i N : ℕ,
            (f i = true ∧ Parallaxis.MSys.ticks f i = m ∧
              m ∉ Synora.ReadMoveReciprocity.trueMarks g ∧
              ∀ m' < m, m' ∈ Synora.ReadMoveReciprocity.trueMarks g) ∧
            (∀ n, Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n ≤ i) ∧
            (∀ n ≥ N, Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n = i ∧
              ∀ v : VA, Parallaxis.mutualValA A outA B outB n v = A.valBase i v) ∧
            Parallaxis.MSys.IsInfinite (Parallaxis.clockFromA A outA B outB)) ∧
        (FullFaceEquiv (Synora.ReadMoveReciprocity.mutualFaceA A outA B outB)
            (Synora.ClockCatalysis.msysFaceSystem A (Parallaxis.constClock g)) ↔
          ∀ n v, A.valBase (Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n) v =
            A.valBase (Parallaxis.MSys.ticks g n) v) ∧
        (¬ FullFaceEquiv (Synora.ReadMoveReciprocity.mutualFaceA A outA B outB)
            (Synora.ClockCatalysis.msysFaceSystem A (Parallaxis.constClock g)) →
          ∃ n : ℕ,
            (∀ k < n, ∀ v, Parallaxis.mutualValA A outA B outB k v = A.val1 g k v) ∧
            Parallaxis.MSys.ticks (Parallaxis.clockFromB A outA B outB) n ≠
              Parallaxis.MSys.ticks g n ∧
            ∃ v : VA, Parallaxis.mutualValA A outA B outB n v ≠ A.val1 g n v ∧
              let P : Protocol (Synora.ClockCatalysis.msysFace VA) Unit :=
                ⟨(), fun _ => v, fun _ _ => ()⟩
              PassiveProtocols (Synora.ClockCatalysis.msysFace VA) Unit P ∧
              shadow P (Synora.ReadMoveReciprocity.mutualFaceA A outA B outB) n ≠
                shadow P (Synora.ClockCatalysis.msysFaceSystem A (Parallaxis.constClock g)) n)) ∧
      (∀ {VA EA : Type} [Fintype EA] [DecidableEq VA] (A : Parallaxis.MSys VA EA Unit)
        (W : Parallaxis.Clock),
        (∀ N K, (∀ m ≥ N, W m = false) → Parallaxis.MSys.ticks W N = K →
          ∀ v : VA,
            A.limit (Parallaxis.constClock W) v = A.valBase K v ∧
            (A.IsHole (Parallaxis.constClock W) W v ↔
              A.valBase K v = true ∧ ∃ j < K, A.valBase j v = false)) ∧
        (Parallaxis.MSys.IsInfinite W →
          ∀ v : VA,
            A.limit (Parallaxis.constClock W) v = A.limit (Parallaxis.constClock Parallaxis.fullClock) v ∧
            (A.IsHole (Parallaxis.constClock W) W v ↔
              A.IsHole (Parallaxis.constClock Parallaxis.fullClock) Parallaxis.fullClock v) ∧
            (A.IsHole (Parallaxis.constClock Parallaxis.fullClock) Parallaxis.fullClock v ↔
              A.limit (Parallaxis.constClock Parallaxis.fullClock) v = true ∧
              ∃ j : ℕ, A.valBase j v = false))) ∧
      (∀ {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA] [Fintype EB] [DecidableEq VB]
        (A : Parallaxis.MSys VA EA Unit) (outA : VA)
        (B : Parallaxis.MSys VB EB Unit) (outB : VB),
        let f := Synora.ReadMoveReciprocity.soloTrace A outA
        let g := Synora.ReadMoveReciprocity.soloTrace B outB
        let Wmut := Parallaxis.clockFromB A outA B outB
        (Parallaxis.MSys.IsInfinite g ∨
          ∃ Ng Kg, (∀ m ≥ Ng, g m = false) ∧ Parallaxis.MSys.ticks g Ng = Kg) ∧
        (Parallaxis.MSys.IsInfinite g →
          Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
            (Synora.ReadMoveReciprocity.falseMarks g) →
          ∀ v : VA,
            A.limit (Parallaxis.constClock Wmut) v = A.limit (Parallaxis.constClock g) v ∧
            (A.IsHole (Parallaxis.constClock Wmut) Wmut v ↔
              A.IsHole (Parallaxis.constClock g) g v)) ∧
        (Parallaxis.MSys.IsInfinite g →
          (∃ m, m ∈ Synora.ReadMoveReciprocity.falseMarks f ∧
            m ∈ Synora.ReadMoveReciprocity.falseMarks g) →
          ∃ m i j : ℕ,
            (f i = false ∧ Parallaxis.MSys.ticks f i = m ∧
              ∀ i' < i, ¬ (f i' = false ∧ Parallaxis.MSys.ticks f i' = m)) ∧
            (g j = false ∧ Parallaxis.MSys.ticks g j = m ∧
              ∀ j' < j, ¬ (g j' = false ∧ Parallaxis.MSys.ticks g j' = m)) ∧
            (∀ m' < m, ¬ (m' ∈ Synora.ReadMoveReciprocity.falseMarks f ∧
              m' ∈ Synora.ReadMoveReciprocity.falseMarks g)) ∧
            ∀ v : VA,
              A.limit (Parallaxis.constClock g) v = A.limit (Parallaxis.constClock Parallaxis.fullClock) v ∧
              (A.IsHole (Parallaxis.constClock g) g v ↔
                A.limit (Parallaxis.constClock Parallaxis.fullClock) v = true ∧
                ∃ k : ℕ, A.valBase k v = false) ∧
              A.limit (Parallaxis.constClock Wmut) v = A.valBase i v ∧
              (A.IsHole (Parallaxis.constClock Wmut) Wmut v ↔
                A.valBase i v = true ∧ ∃ k < i, A.valBase k v = false)) ∧
        (∀ Ng Kg, (∀ m ≥ Ng, g m = false) → Parallaxis.MSys.ticks g Ng = Kg →
          (∀ v : VA,
            A.limit (Parallaxis.constClock g) v = A.valBase Kg v ∧
            (A.IsHole (Parallaxis.constClock g) g v ↔
              A.valBase Kg v = true ∧ ∃ k < Kg, A.valBase k v = false)) ∧
          (Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
              (Synora.ReadMoveReciprocity.falseMarks g) ∧
            Synora.ReadMoveReciprocity.trueMarks f ⊆ Synora.ReadMoveReciprocity.trueMarks g →
            ∀ v : VA,
              A.limit (Parallaxis.constClock Wmut) v =
                A.limit (Parallaxis.constClock Parallaxis.fullClock) v ∧
              (A.IsHole (Parallaxis.constClock Wmut) Wmut v ↔
                A.limit (Parallaxis.constClock Parallaxis.fullClock) v = true ∧
                ∃ k : ℕ, A.valBase k v = false)) ∧
          ((∃ m, m ∈ Synora.ReadMoveReciprocity.falseMarks f ∧
              m ∈ Synora.ReadMoveReciprocity.falseMarks g) →
            ∃ m i j : ℕ,
              (f i = false ∧ Parallaxis.MSys.ticks f i = m ∧
                ∀ i' < i, ¬ (f i' = false ∧ Parallaxis.MSys.ticks f i' = m)) ∧
              (g j = false ∧ Parallaxis.MSys.ticks g j = m ∧
                ∀ j' < j, ¬ (g j' = false ∧ Parallaxis.MSys.ticks g j' = m)) ∧
              (∀ m' < m, ¬ (m' ∈ Synora.ReadMoveReciprocity.falseMarks f ∧
                m' ∈ Synora.ReadMoveReciprocity.falseMarks g)) ∧
              ∀ v : VA,
                A.limit (Parallaxis.constClock Wmut) v = A.valBase i v ∧
                (A.IsHole (Parallaxis.constClock Wmut) Wmut v ↔
                  A.valBase i v = true ∧ ∃ k < i, A.valBase k v = false)) ∧
          (Disjoint (Synora.ReadMoveReciprocity.falseMarks f)
              (Synora.ReadMoveReciprocity.falseMarks g) ∧
            ¬ (Synora.ReadMoveReciprocity.trueMarks f ⊆ Synora.ReadMoveReciprocity.trueMarks g) →
            ∃ i : ℕ,
              f i = true ∧ Parallaxis.MSys.ticks f i = Kg ∧
              ∀ v : VA,
                A.limit (Parallaxis.constClock Wmut) v = A.valBase i v ∧
                (A.IsHole (Parallaxis.constClock Wmut) Wmut v ↔
                  A.valBase i v = true ∧ ∃ k < i, A.valBase k v = false)))) ∧
      (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.oneTickSys () 0 = true ∧
        (∀ n ≥ 1,
          Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.oneTickSys () n = false) ∧
        Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
          Synora.ReadMoveReciprocity.oneTickSys () 0 = true ∧
        (∀ n ≥ 1, Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
          Synora.ReadMoveReciprocity.oneTickSys () n = false) ∧
        ¬ Parallaxis.MSys.IsInfinite (Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
          Synora.ReadMoveReciprocity.oneTickSys ()) ∧
        Parallaxis.MSys.IsInfinite (Parallaxis.clockFromA Synora.ReadMoveReciprocity.true1Sys ()
          Synora.ReadMoveReciprocity.oneTickSys ()) ∧
        Synora.ReadMoveReciprocity.oneTickSys.limit
          (Parallaxis.constClock (Parallaxis.clockFromA Synora.ReadMoveReciprocity.true1Sys ()
            Synora.ReadMoveReciprocity.oneTickSys ())) () = false ∧
        Synora.ReadMoveReciprocity.true1Sys.limit
          (Parallaxis.constClock (Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
            Synora.ReadMoveReciprocity.oneTickSys ())) () =
          Synora.ReadMoveReciprocity.true1Sys.limit (Parallaxis.constClock Parallaxis.fullClock) () ∧
        (Synora.ReadMoveReciprocity.true1Sys.IsHole
            (Parallaxis.constClock (Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
              Synora.ReadMoveReciprocity.oneTickSys ()))
            (Parallaxis.clockFromB Synora.ReadMoveReciprocity.true1Sys ()
              Synora.ReadMoveReciprocity.oneTickSys ()) () ↔
          Synora.ReadMoveReciprocity.true1Sys.IsHole
            (Parallaxis.constClock Parallaxis.fullClock) Parallaxis.fullClock ()) ∧
        FullFaceEquiv
          (Synora.ReadMoveReciprocity.mutualFaceA Synora.ReadMoveReciprocity.true1Sys ()
            Synora.ReadMoveReciprocity.oneTickSys ())
          (Synora.ClockCatalysis.msysFaceSystem Synora.ReadMoveReciprocity.true1Sys
            (Parallaxis.constClock Parallaxis.fullClock))) ∧
      (let P := Synora.ClockCatalysis.readVertex (1 : Fin 2)
       let sysOne := Synora.ClockCatalysis.msysFaceSystem
         Synora.ReadMoveReciprocity.twoVertHoleSys
         (Parallaxis.constClock (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ()))
       let sysMut := Synora.ReadMoveReciprocity.mutualFaceA
         Synora.ReadMoveReciprocity.twoVertHoleSys 0 Parallaxis.goedel1Sys ()
       let Wmut := Parallaxis.clockFromB Synora.ReadMoveReciprocity.twoVertHoleSys 0
         Parallaxis.goedel1Sys ()
       (0 ∈ Synora.ReadMoveReciprocity.falseMarks
           (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.twoVertHoleSys 0) ∧
         0 ∈ Synora.ReadMoveReciprocity.falseMarks
           (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ())) ∧
       (∀ n, Wmut n = false ∧
         Parallaxis.clockFromA Synora.ReadMoveReciprocity.twoVertHoleSys 0
           Parallaxis.goedel1Sys () n = false) ∧
       (shadow P sysOne 0 = true ∧ shadow P sysMut 0 = true) ∧
       (shadow P sysOne 1 = true ∧ shadow P sysMut 1 = true) ∧
       (shadow P sysOne 2 = false ∧ shadow P sysMut 2 = true) ∧
       (∀ n ≥ 3, shadow P sysOne n = true ∧ shadow P sysMut n = true) ∧
       PassiveProtocols (Synora.ClockCatalysis.msysFace (Fin 2)) Unit P ∧
       shadow P sysMut 2 ≠ shadow P sysOne 2 ∧
       ¬ FaceEquiv (PassiveProtocols (Synora.ClockCatalysis.msysFace (Fin 2))) sysMut sysOne ∧
       Synora.ReadMoveReciprocity.twoVertHoleSys.limit
         (Parallaxis.constClock (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ())) 1 = true ∧
       Synora.ReadMoveReciprocity.twoVertHoleSys.limit (Parallaxis.constClock Wmut) 1 = true ∧
       Synora.ReadMoveReciprocity.twoVertHoleSys.IsHole
         (Parallaxis.constClock (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ()))
         (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ()) 1 ∧
       ¬ Synora.ReadMoveReciprocity.twoVertHoleSys.IsHole (Parallaxis.constClock Wmut) Wmut 1) ∧
      (let P := Synora.ClockCatalysis.readVertex (1 : Fin 2)
       let sysOne := Synora.ClockCatalysis.msysFaceSystem (Synora.ClockCatalysis.delayChainSys 1)
         (Parallaxis.constClock
           (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.twoVertHoleSys 1))
       let sysMut := Synora.ReadMoveReciprocity.mutualFaceA
         (Synora.ClockCatalysis.delayChainSys 1) 0 Synora.ReadMoveReciprocity.twoVertHoleSys 1
       let Wmut := Parallaxis.clockFromB (Synora.ClockCatalysis.delayChainSys 1) 0
         Synora.ReadMoveReciprocity.twoVertHoleSys 1
       Disjoint
         (Synora.ReadMoveReciprocity.falseMarks
           (Synora.ReadMoveReciprocity.soloTrace (Synora.ClockCatalysis.delayChainSys 1) 0))
         (Synora.ReadMoveReciprocity.falseMarks
           (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.twoVertHoleSys 1)) ∧
       Parallaxis.MSys.IsInfinite Wmut ∧
       Parallaxis.MSys.IsInfinite
         (Parallaxis.clockFromA (Synora.ClockCatalysis.delayChainSys 1) 0
           Synora.ReadMoveReciprocity.twoVertHoleSys 1) ∧
       (shadow P sysOne 0 = false ∧ shadow P sysMut 0 = false) ∧
       (shadow P sysOne 1 = false ∧ shadow P sysMut 1 = false) ∧
       (shadow P sysOne 2 = false ∧ shadow P sysMut 2 = true) ∧
       (∀ n ≥ 3, shadow P sysOne n = true ∧ shadow P sysMut n = true) ∧
       PassiveProtocols (Synora.ClockCatalysis.msysFace (Fin 2)) Unit P ∧
       shadow P sysMut 2 ≠ shadow P sysOne 2 ∧
       ¬ FaceEquiv (PassiveProtocols (Synora.ClockCatalysis.msysFace (Fin 2))) sysMut sysOne ∧
       (Synora.ClockCatalysis.delayChainSys 1).limit
         (Parallaxis.constClock
           (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.twoVertHoleSys 1)) 1 = true ∧
       (Synora.ClockCatalysis.delayChainSys 1).limit (Parallaxis.constClock Wmut) 1 = true ∧
       (Synora.ClockCatalysis.delayChainSys 1).IsHole
         (Parallaxis.constClock
           (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.twoVertHoleSys 1))
         (Synora.ReadMoveReciprocity.soloTrace Synora.ReadMoveReciprocity.twoVertHoleSys 1) 1 ∧
       (Synora.ClockCatalysis.delayChainSys 1).IsHole (Parallaxis.constClock Wmut) Wmut 1) ∧
      ((0 ∈ Synora.ReadMoveReciprocity.falseMarks
          (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ())) ∧
        (Parallaxis.mutualValA Parallaxis.goedel1Sys () Parallaxis.goedel1Sys () 0 () = false ∧
          Parallaxis.goedel1Sys.valBase 0 () = false ∧
          Parallaxis.goedel1Sys.val1
            (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ()) 0 () = false) ∧
        (Parallaxis.mutualValA Parallaxis.goedel1Sys () Parallaxis.goedel1Sys () 1 () = false ∧
          Parallaxis.goedel1Sys.valBase 1 () = true ∧
          Parallaxis.goedel1Sys.val1
            (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ()) 1 () = false) ∧
        (Parallaxis.mutualValA Parallaxis.goedel1Sys () Parallaxis.goedel1Sys () 2 () = false ∧
          Parallaxis.goedel1Sys.valBase 2 () = true ∧
          Parallaxis.goedel1Sys.val1
            (Synora.ReadMoveReciprocity.soloTrace Parallaxis.goedel1Sys ()) 2 () = true))) ∧
    -- 10. Unframed silence vs. uniform passive framed separation & canonical invariance
    ((∀ {F : Type} (T : F → Prop) (B : F),
        FaceEquiv (Synora.ReadMoveReciprocity.UnframedProtocols F)
          (Synora.ReadMoveReciprocity.frameFaceSystem T B)
          (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => T B) B)) ∧
      (∀ {F : Type} {L : LevelSemantics F} {P T : F → Prop},
        L.Sound P T → ¬ L.Canonical P →
        (∀ B : F, FaceEquiv (Synora.ReadMoveReciprocity.UnframedProtocols F)
          (Synora.ReadMoveReciprocity.frameFaceSystem T B)
          (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => T B) B)) ∧
        ∃ D : F, L.Valid D ∧ ¬ T D ∧
          PassiveProtocols (Synora.ReadMoveReciprocity.frameFace F) Unit
            (Synora.ReadMoveReciprocity.passiveImpProto L D) ∧
          PassiveProtocols (Synora.ReadMoveReciprocity.frameFace F) Unit
            (Synora.ReadMoveReciprocity.passiveConjProto L D) ∧
          Synora.ReadMoveReciprocity.TracePreservingFrames L Unit
            (Synora.ReadMoveReciprocity.passiveImpProto L D) ∧
          Synora.ReadMoveReciprocity.TracePreservingFrames L Unit
            (Synora.ReadMoveReciprocity.passiveConjProto L D) ∧
          ∀ B : F,
            shadow (Synora.ReadMoveReciprocity.passiveImpProto L D)
              (Synora.ReadMoveReciprocity.frameFaceSystem T B) 0 = true ∧
            shadow (Synora.ReadMoveReciprocity.passiveConjProto L D)
              (Synora.ReadMoveReciprocity.frameFaceSystem T B) 0 = false ∧
            ¬ FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames L)
              (Synora.ReadMoveReciprocity.frameFaceSystem T B)
              (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => T B) B)) ∧
      (∃ R : Rank.Reading ℕ,
        ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable ∧
        (∀ B, FaceEquiv (Synora.ReadMoveReciprocity.UnframedProtocols (Rank.Fm ℕ))
          (Synora.ReadMoveReciprocity.frameFaceSystem R.True B)
          (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => R.True B) B)) ∧
        ∃ D : Rank.Fm ℕ,
          (Rank.levels (ι := ℕ)).Valid D ∧ ¬ R.True D ∧
          PassiveProtocols (Synora.ReadMoveReciprocity.frameFace (Rank.Fm ℕ)) Unit
            (Synora.ReadMoveReciprocity.passiveImpProto (Rank.levels (ι := ℕ)) D) ∧
          PassiveProtocols (Synora.ReadMoveReciprocity.frameFace (Rank.Fm ℕ)) Unit
            (Synora.ReadMoveReciprocity.passiveConjProto (Rank.levels (ι := ℕ)) D) ∧
          Synora.ReadMoveReciprocity.TracePreservingFrames (Rank.levels (ι := ℕ)) Unit
            (Synora.ReadMoveReciprocity.passiveImpProto (Rank.levels (ι := ℕ)) D) ∧
          Synora.ReadMoveReciprocity.TracePreservingFrames (Rank.levels (ι := ℕ)) Unit
            (Synora.ReadMoveReciprocity.passiveConjProto (Rank.levels (ι := ℕ)) D) ∧
          ∀ B,
            shadow (Synora.ReadMoveReciprocity.passiveImpProto (Rank.levels (ι := ℕ)) D)
              (Synora.ReadMoveReciprocity.frameFaceSystem R.True B) 0 = true ∧
            shadow (Synora.ReadMoveReciprocity.passiveConjProto (Rank.levels (ι := ℕ)) D)
              (Synora.ReadMoveReciprocity.frameFaceSystem R.True B) 0 = false ∧
            ¬ FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames (Rank.levels (ι := ℕ)))
              (Synora.ReadMoveReciprocity.frameFaceSystem R.True B)
              (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => R.True B) B)) ∧
      (∃ (θ : Ordinal) (R : Quant.Reading),
        Quant.levels.Canonical R.Provable ∧
        (∀ A, R.True A ↔ Quant.Holds θ A) ∧
        (∀ A B, Quant.levels.SameTrace A B →
          FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames Quant.levels)
            (Synora.ReadMoveReciprocity.frameFaceSystem R.True A)
            (Synora.ReadMoveReciprocity.frameFaceSystem R.True B)) ∧
        (∀ B, FaceEquiv (Synora.ReadMoveReciprocity.TracePreservingFrames Quant.levels)
          (Synora.ReadMoveReciprocity.frameFaceSystem R.True B)
          (Synora.ReadMoveReciprocity.frameFaceSystem (fun _ => R.True B) B)))) := by
  sorry

/-- **Exact Abelian Compaction (Pillar III, Part 1)**:
1. **Marked Cyclic Extension, Synchronous Interior Bisimulation & Cover Functoriality:**
   compacting any successor ring `G : Graph (Fin N)` produces `compactCycle G` whose
   signed shift `(i, u) ↦ (i + 1, u + t i)` has `N`-th power recording `holonomy t`
   and lifted-rotation defect given by the degree-2 normalized cocycle
   `bocksteinCocycle N (holonomy t)`. Its 1-room synchronous fiber update
   `syncInteriorSystem` is computed strictly from internal data and is tick-for-tick
   `FullFaceEquiv` on `msysFace (Fin N)` to `G.system c` for every schedule `(c, W)`.
   Compaction is functorial on cyclic covers (`GraphCoverHom → CoverHom`), preserving
   `id`, `comp`, `liftCycleGraph ↔ liftInterior`, `signedShift`, `syncStep`, `syncRead`,
   and scaling holonomy by `r : ZMod 2`.
2. **Fixed-Cycle Compaction & Equivalence Classification:**
   holding `G : Graph (Fin N)` fixed on `cycleCompactionFace`, failed limit equations
   match `supportCard (cochainResidual (compactCycle G).twist (limitFlip G W))` edge by
   edge; minimizing actual failures over fair `k`-periodic schedules is `FullFaceEquiv`
   to `compactedInteriorSystem (compactCycle G)` (constrained-orbit minimum support over
   `rotSubgroup N k`-invariant section changes `f`), equals `(N / k) * (count t k % 2)`
   on admissible divisors `k` (attained by a fair 2-clock schedule on `G`), and
   classifies both passive and full equivalence by `(N, leastTwistPeriod G, primitiveBlockParity G)`,
   verified by the `N = 2` (`00` vs `11`, shared-clock vertex-0 reads, non-invariant
   canceling potential `01`, even-repetition holonomy annihilation) and `N = 6`
   (`100000` vs `101010`) separating controls.
3. **Variable-Word Representative-Support Minimization & Recovery:**
   periodic repairs on fixed rings and `H`-invariant Pege representatives in
   `bocksteinClass N hol` (`H.index = k`) compare in both directions with equal cost;
   optimizing fixed-cycle inputs of size `N` and parity `hol` recovers
   `causalCycleSystem N hol ≡_F varWordFixedSystem N hol ≡_F bocksteinGerbeSystem N hol`
   with derived `0` / `N / k` formulas (including `hol = false` and `N = 1`),
   verified by the `N = k = 3` (`111` vs `100` via `001`) representative-cost control.
4. **Degree-2 Bockstein Obstruction, Splitting Covers & Five-Way `2^{v_2(N)}` Floor:**
   `bocksteinCocycle N 1` splits on `H ≤ C_N` iff `(Nat.card H).Coprime 2` iff
   `Pege.Valid (windingObstruction N) 2 H` iff `H` fixes a `unitWinding N` Pege
   representative; on any `C_N`-set `E`, `CoverSplits (bocksteinCocycle N 1) E` holds
   iff it splits on every point stabilizer. Every nonempty finite splitting
   cover satisfies `2^{v_2(N)} ≤ Fintype.card E`, with equality on
   `C_N ⧸ rotSubgroup N (2^{v_2(N)})` (a Lean model of the mod-2 result in
   `Hodos.CyclicIndex.bocksteinOrbitFloor`), with transitive index-`k` probes,
   five-way `2^{v_2(N)}` floor unification for the variable-word odd-parity experiment,
   2-clock realization on `pulseCycleGraph N k`, and both `C₃` and `C₄` controls.
5. **Dynamic Spatial-Cover Bisimulation & 2-Clock Temporal Compaction:**
   every `r`-fold spatial cover `liftCycleGraph G r` is tick-for-tick `FullFaceEquiv`
   on `msysFace (Fin (r * k))` to `foldedCycleSystem G c W r` with twist and failure
   scaling by `r`; every finite `Graph V` with fair bounded-cap clocks is `FullFaceEquiv`
   on `limitProvFace V` to its 2-clock letterless compression `G.compressed c W`.
6. **Abelian Compaction Wall:**
   `Pege.windingObstruction N` obeys exact coprime multiplicativity and zero hyperfocal
   lending `μ = ν′ = ν` at every prime `p` and `k : ℕ`. -/
theorem exact_abelian_compaction :
    -- 1. Marked cyclic extension, synchronous 1-room interior bisimulation, and cover functoriality
    ((∀ (N : ℕ) [NeZero N] (t : ZMod N → ZMod 2),
        (∀ p : ZMod N × ZMod 2,
          (Synora.AbelianCompaction.signedShift t)^[N] p =
            (p.1, p.2 + Synora.AbelianCompaction.holonomy t)) ∧
        (∀ (a b : ZMod N) (p : ZMod N × ZMod 2),
          (Synora.AbelianCompaction.signedShift t)^[a.val]
              ((Synora.AbelianCompaction.signedShift t)^[b.val] p) =
            (((Synora.AbelianCompaction.signedShift t)^[(a + b).val] p).1,
             ((Synora.AbelianCompaction.signedShift t)^[(a + b).val] p).2 +
               Synora.AbelianCompaction.bocksteinCocycle N
                 (Synora.AbelianCompaction.holonomy t) a b)) ∧
        (∀ (h : ZMod 2) (a b c : ZMod N),
          Synora.AbelianCompaction.bocksteinCocycle N h 0 a = 0 ∧
          Synora.AbelianCompaction.bocksteinCocycle N h a 0 = 0 ∧
          Synora.AbelianCompaction.bocksteinCocycle N h a b +
            Synora.AbelianCompaction.bocksteinCocycle N h (a + b) c =
            Synora.AbelianCompaction.bocksteinCocycle N h b c +
              Synora.AbelianCompaction.bocksteinCocycle N h a (b + c) ∧
          Synora.AbelianCompaction.bocksteinCocycle N h a b +
            Synora.AbelianCompaction.bocksteinCocycle N h a b = 0)) ∧
      (∀ (N : ℕ) [NeZero N] {C : Type}
        (G : Parallaxis.Repair.Graph (Fin N)), (∀ j, G.next j = j + 1) →
        ∀ (c : Fin N → C) (W : C → Parallaxis.Clock),
        FullFaceEquiv
          (Synora.ClockCatalysis.msysFaceSystem (G.system c) W)
          (Synora.AbelianCompaction.syncInteriorSystem
            (Synora.AbelianCompaction.compactCycle G)
            (Synora.AbelianCompaction.tickMask c W))) ∧
      (∃ (Kmap : ∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
            {G₁ : Parallaxis.Repair.Graph (Fin N₁)} {G₂ : Parallaxis.Repair.Graph (Fin N₂)},
            (∀ j, G₁.next j = j + 1) → (∀ j, G₂.next j = j + 1) →
            Synora.AbelianCompaction.GraphCoverHom G₁ G₂ →
            Synora.AbelianCompaction.CoverHom
              (Synora.AbelianCompaction.compactCycle G₁)
              (Synora.AbelianCompaction.compactCycle G₂)),
        (∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
            {G₁ : Parallaxis.Repair.Graph (Fin N₁)} {G₂ : Parallaxis.Repair.Graph (Fin N₂)}
            (r₁ : ∀ j, G₁.next j = j + 1) (r₂ : ∀ j, G₂.next j = j + 1)
            (φ : Synora.AbelianCompaction.GraphCoverHom G₁ G₂) (x : ZMod N₁),
          (Kmap r₁ r₂ φ).toFun x =
            Synora.AbelianCompaction.finToZMod N₂
              (φ.toFun (Synora.AbelianCompaction.zmodToFin N₁ x))) ∧
        (∀ {N : ℕ} [NeZero N] (G : Parallaxis.Repair.Graph (Fin N))
            (r : ∀ j, G.next j = j + 1),
          Kmap r r (Synora.AbelianCompaction.GraphCoverHom.id G) =
            Synora.AbelianCompaction.CoverHom.id (Synora.AbelianCompaction.compactCycle G)) ∧
        (∀ {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
            {G₁ : Parallaxis.Repair.Graph (Fin N₁)}
            {G₂ : Parallaxis.Repair.Graph (Fin N₂)}
            {G₃ : Parallaxis.Repair.Graph (Fin N₃)}
            (r₁ : ∀ j, G₁.next j = j + 1) (r₂ : ∀ j, G₂.next j = j + 1)
            (r₃ : ∀ j, G₃.next j = j + 1)
            (g : Synora.AbelianCompaction.GraphCoverHom G₂ G₃)
            (f : Synora.AbelianCompaction.GraphCoverHom G₁ G₂),
          Kmap r₁ r₃ (g.comp f) = (Kmap r₂ r₃ g).comp (Kmap r₁ r₂ f))) ∧
      (∀ (k r : ℕ) [NeZero k] [NeZero r] (G : Parallaxis.Repair.Graph (Fin k)),
        (∀ j, G.next j = j + 1) →
        Synora.AbelianCompaction.compactCycle (Synora.AbelianCompaction.liftCycleGraph G r) =
          Synora.AbelianCompaction.liftInterior (Synora.AbelianCompaction.compactCycle G) r) ∧
      (∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
        {I₁ : Synora.AbelianCompaction.CompactedCycle N₁}
        {I₂ : Synora.AbelianCompaction.CompactedCycle N₂}
        (φ : Synora.AbelianCompaction.CoverHom I₁ I₂),
        (∀ p : ZMod N₁ × ZMod 2,
          φ.onFiber (Synora.AbelianCompaction.signedShift I₁.twist p) =
            Synora.AbelianCompaction.signedShift I₂.twist (φ.onFiber p)) ∧
        (∀ (mask₁ : ZMod N₁ → Bool) (mask₂ : ZMod N₂ → Bool),
          (∀ i, mask₁ i = mask₂ (φ.toFun i)) →
          ∀ (f₁ : ZMod N₁ → ZMod 2) (f₂ : ZMod N₂ → ZMod 2),
          (∀ i, f₁ i = f₂ (φ.toFun i)) →
          ∀ i, Synora.AbelianCompaction.syncStep I₁ mask₁ f₁ i =
            Synora.AbelianCompaction.syncStep I₂ mask₂ f₂ (φ.toFun i)) ∧
        (∀ (f₁ : ZMod N₁ → ZMod 2) (f₂ : ZMod N₂ → ZMod 2),
          (∀ i, f₁ i = f₂ (φ.toFun i)) →
          ∀ i, Synora.AbelianCompaction.syncRead I₁ f₁ i =
            Synora.AbelianCompaction.syncRead I₂ f₂ (φ.toFun i))) ∧
      (∀ (k r : ℕ) [NeZero k] [NeZero r] (I : Synora.AbelianCompaction.CompactedCycle k),
        Synora.AbelianCompaction.holonomy (Synora.AbelianCompaction.liftInterior I r).twist =
          (r : ZMod 2) * Synora.AbelianCompaction.holonomy I.twist)) ∧
    -- 2. Fixed-cycle compaction, edge-by-edge residual, classification, and separating controls
    ((∀ (N : ℕ) [NeZero N] (G : Parallaxis.Repair.Graph (Fin N)), (∀ j, G.next j = j + 1) →
        (∀ (W : Fin N → Parallaxis.Clock),
          (∀ x : ZMod N,
            ¬ G.equation ((G.system id).limit W) (Synora.AbelianCompaction.zmodToFin N x) ↔
              Synora.AbelianCompaction.cochainResidual
                (Synora.AbelianCompaction.compactCycle G).twist
                (Synora.AbelianCompaction.limitFlip G W) x = 1) ∧
          Parallaxis.Repair.Cycle.failures G ((G.system id).limit W) =
            Synora.AbelianCompaction.supportCard
              (Synora.AbelianCompaction.cochainResidual
                (Synora.AbelianCompaction.compactCycle G).twist
                (Synora.AbelianCompaction.limitFlip G W))) ∧
        FullFaceEquiv
          (Synora.AbelianCompaction.fixedCycleSystem G)
          (Synora.AbelianCompaction.compactedInteriorSystem
            (Synora.AbelianCompaction.compactCycle G)) ∧
        (∀ k : ℕ,
          (Synora.AbelianCompaction.FixedCycleAdmissible G k ↔
            Synora.AbelianCompaction.InteriorAdmissible
              (Synora.AbelianCompaction.compactCycle G) k) ∧
          Synora.AbelianCompaction.fixedCycleShadow G k =
            (by classical exact
              (if Synora.AbelianCompaction.FixedCycleAdmissible G k then
                some ((N / k) * (Parallaxis.Repair.Cycle.count
                  (Parallaxis.Repair.Cycle.word G.twist) k % 2))
              else none)) ∧
          Synora.AbelianCompaction.compactedInteriorShadow
              (Synora.AbelianCompaction.compactCycle G) k =
            (by classical exact
              (if Synora.AbelianCompaction.FixedCycleAdmissible G k then
                some ((N / k) * (Parallaxis.Repair.Cycle.count
                  (Parallaxis.Repair.Cycle.word G.twist) k % 2))
              else none))) ∧
        (∀ k : ℕ, Synora.AbelianCompaction.FixedCycleAdmissible G k →
          ∃ ch : Fin N → Bool,
            let Wopt : Fin N → Parallaxis.Clock := fun i => Parallaxis.Repair.Cycle.clocks k (ch i)
            Parallaxis.Repair.Cycle.Repeats
              (Parallaxis.Repair.Cycle.word (Parallaxis.Repair.Graph.ticks id Wopt)) k ∧
            Parallaxis.Repair.Fair (Parallaxis.Repair.Graph.ticks id Wopt) ∧
            Parallaxis.Repair.Cap (Parallaxis.Repair.Graph.ticks id Wopt) k ∧
            (∀ h ∈ Synora.AbelianCompaction.rotSubgroup N k,
              h • Synora.AbelianCompaction.asStates (Synora.AbelianCompaction.limitFlip G Wopt) =
                Synora.AbelianCompaction.asStates (Synora.AbelianCompaction.limitFlip G Wopt)) ∧
            Synora.AbelianCompaction.compactedInteriorShadow
                (Synora.AbelianCompaction.compactCycle G) k =
              some (Parallaxis.Repair.Cycle.failures G ((G.system id).limit Wopt)) ∧
            Synora.AbelianCompaction.supportCard
                (Synora.AbelianCompaction.cochainResidual
                  (Synora.AbelianCompaction.compactCycle G).twist
                  (Synora.AbelianCompaction.limitFlip G Wopt)) =
              Parallaxis.Repair.Cycle.failures G ((G.system id).limit Wopt))) ∧
      (∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂]
        (G₁ : Parallaxis.Repair.Graph (Fin N₁)), (∀ j, G₁.next j = j + 1) →
        ∀ (G₂ : Parallaxis.Repair.Graph (Fin N₂)), (∀ j, G₂.next j = j + 1) →
        (FaceEquiv (PassiveProtocols Synora.AbelianCompaction.cycleCompactionFace)
            (Synora.AbelianCompaction.fixedCycleSystem G₁)
            (Synora.AbelianCompaction.fixedCycleSystem G₂) ↔
          N₁ = N₂ ∧
          Synora.AbelianCompaction.leastTwistPeriod G₁ =
            Synora.AbelianCompaction.leastTwistPeriod G₂ ∧
          Synora.AbelianCompaction.primitiveBlockParity G₁ =
            Synora.AbelianCompaction.primitiveBlockParity G₂) ∧
        (FullFaceEquiv
            (Synora.AbelianCompaction.fixedCycleSystem G₁)
            (Synora.AbelianCompaction.fixedCycleSystem G₂) ↔
          N₁ = N₂ ∧
          Synora.AbelianCompaction.leastTwistPeriod G₁ =
            Synora.AbelianCompaction.leastTwistPeriod G₂ ∧
          Synora.AbelianCompaction.primitiveBlockParity G₁ =
            Synora.AbelianCompaction.primitiveBlockParity G₂)) ∧
      (let G00 := Synora.AbelianCompaction.zeroCycleGraph 2
       let G11 := Synora.AbelianCompaction.pulseCycleGraph 2 1
       Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G00.twist) 2 % 2 = 0 ∧
       Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G11.twist) 2 % 2 = 0 ∧
       Synora.AbelianCompaction.fixedCycleShadow G00 1 = some 0 ∧
       Synora.AbelianCompaction.fixedCycleShadow G11 1 = some 2 ∧
       (∀ W : Fin 2 → Parallaxis.Clock,
         Parallaxis.Repair.Cycle.Repeats
           (Parallaxis.Repair.Cycle.word (Parallaxis.Repair.Graph.ticks id W)) 1 →
         Parallaxis.Repair.Fair (Parallaxis.Repair.Graph.ticks id W) →
         Parallaxis.Repair.Cycle.failures G00 ((G00.system id).limit W) = 0 ∧
         Parallaxis.Repair.Cycle.failures G11 ((G11.system id).limit W) = 2) ∧
       ¬ FaceEquiv (PassiveProtocols Synora.AbelianCompaction.cycleCompactionFace)
           (Synora.AbelianCompaction.fixedCycleSystem G00)
           (Synora.AbelianCompaction.fixedCycleSystem G11) ∧
       (∀ n : ℕ, shadow (Synora.ClockCatalysis.readVertex (0 : Fin 2))
         (Synora.ClockCatalysis.msysFaceSystem (G00.system id)
           (fun _ => Parallaxis.fullClock)) n = true) ∧
       shadow (Synora.ClockCatalysis.readVertex (0 : Fin 2))
         (Synora.ClockCatalysis.msysFaceSystem (G11.system id)
           (fun _ => Parallaxis.fullClock)) 0 = true ∧
       (∀ n : ℕ, 1 ≤ n →
         shadow (Synora.ClockCatalysis.readVertex (0 : Fin 2))
           (Synora.ClockCatalysis.msysFaceSystem (G11.system id)
             (fun _ => Parallaxis.fullClock)) n = false) ∧
       (let f01 : ZMod 2 → ZMod 2 := fun i => if i = 1 then 1 else 0;
        Synora.AbelianCompaction.supportCard
          (Synora.AbelianCompaction.cochainResidual
            (Synora.AbelianCompaction.compactCycle G11).twist f01) = 0 ∧
        ¬ (∀ h ∈ Synora.AbelianCompaction.rotSubgroup 2 1,
          h • Synora.AbelianCompaction.asStates f01 =
            Synora.AbelianCompaction.asStates f01)) ∧
       (Synora.AbelianCompaction.compactCycle G11 =
          Synora.AbelianCompaction.liftInterior
            (Synora.AbelianCompaction.compactCycle (Synora.AbelianCompaction.pulseCycleGraph 1 1)) 2 ∧
        Synora.AbelianCompaction.holonomy
          (Synora.AbelianCompaction.compactCycle (Synora.AbelianCompaction.pulseCycleGraph 1 1)).twist = 1 ∧
        Synora.AbelianCompaction.holonomy
          (Synora.AbelianCompaction.compactCycle G11).twist = 0)) ∧
      (let G1 := Synora.AbelianCompaction.pulseCycleGraph 6 6
       let G2 := Synora.AbelianCompaction.pulseCycleGraph 6 2
       Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G1.twist) 6 % 2 = 1 ∧
       Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G2.twist) 6 % 2 = 1 ∧
       Synora.AbelianCompaction.leastTwistPeriod G1 = 6 ∧
       Synora.AbelianCompaction.leastTwistPeriod G2 = 2 ∧
       Synora.AbelianCompaction.fixedCycleShadow G1 2 = none ∧
       Synora.AbelianCompaction.fixedCycleShadow G2 2 = some 3 ∧
       ¬ FaceEquiv (PassiveProtocols Synora.AbelianCompaction.cycleCompactionFace)
           (Synora.AbelianCompaction.fixedCycleSystem G1)
           (Synora.AbelianCompaction.fixedCycleSystem G2))) ∧
    -- 3. Variable-word two-way witness comparison, derived shadows, faithfulness, and N = k = 3 control
    ((∀ (N k : ℕ) [NeZero N] (G : Parallaxis.Repair.Graph (Fin N)), (∀ j, G.next j = j + 1) →
        ∀ {hol : Bool},
        Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G.twist) N % 2 = hol.toNat →
        Synora.AbelianCompaction.FixedCycleAdmissible G k →
        ∀ (W : Fin N → Parallaxis.Clock),
        Parallaxis.Repair.Cycle.Repeats
          (Parallaxis.Repair.Cycle.word (Parallaxis.Repair.Graph.ticks id W)) k →
        let H := Synora.AbelianCompaction.rotSubgroup N k
        let s : Pege.States (ZMod N) 2 :=
          Synora.AbelianCompaction.cochainResidual
            (Synora.AbelianCompaction.compactCycle G).twist
            (Synora.AbelianCompaction.limitFlip G W)
        H.index = k ∧
        (Pege.cycle N).obs 2 s = Synora.AbelianCompaction.bocksteinClass N hol ∧
        (∀ h ∈ H, h • s = s) ∧
        Synora.AbelianCompaction.supportCard s =
          Parallaxis.Repair.Cycle.failures G ((G.system id).limit W)) ∧
      (∀ (N k : ℕ) [NeZero N] {hol : Bool}
        (H : Subgroup (Multiplicative (ZMod N))), H.index = k →
        ∀ (s : Pege.States (ZMod N) 2),
        (Pege.cycle N).obs 2 s = Synora.AbelianCompaction.bocksteinClass N hol →
        (∀ h ∈ H, h • s = s) →
        let G := Synora.AbelianCompaction.graphOfCochain s
        (∀ j, G.next j = j + 1) ∧
        Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G.twist) N % 2 = hol.toNat ∧
        Synora.AbelianCompaction.FixedCycleAdmissible G k ∧
        Parallaxis.Repair.Cycle.Repeats
          (Parallaxis.Repair.Cycle.word
            (Parallaxis.Repair.Graph.ticks id (fun _ : Fin N => Parallaxis.fullClock))) k ∧
        Parallaxis.Repair.Fair
          (Parallaxis.Repair.Graph.ticks id (fun _ : Fin N => Parallaxis.fullClock)) ∧
        Parallaxis.Repair.Cycle.failures G
          ((G.system id).limit (fun _ : Fin N => Parallaxis.fullClock)) =
          Synora.AbelianCompaction.supportCard s) ∧
      (∀ (N : ℕ) [NeZero N] (hol : Bool),
        FullFaceEquiv
          (Synora.AbelianCompaction.causalCycleSystem N hol)
          (Synora.AbelianCompaction.bocksteinGerbeSystem N hol) ∧
        FullFaceEquiv
          (Synora.AbelianCompaction.varWordFixedSystem N hol)
          (Synora.AbelianCompaction.bocksteinGerbeSystem N hol)) ∧
      (∀ (N k : ℕ) [NeZero N],
        Synora.AbelianCompaction.bocksteinGerbeShadow N false k =
          (if 0 < k ∧ k ∣ N then some 0 else none) ∧
        Synora.AbelianCompaction.bocksteinGerbeShadow N true k =
          (by classical exact if Parallaxis.Repair.Cycle.OddBlock N k then some (N / k) else none) ∧
        Synora.AbelianCompaction.causalCycleShadow N false k =
          Synora.AbelianCompaction.bocksteinGerbeShadow N false k ∧
        Synora.AbelianCompaction.causalCycleShadow N true k =
          Synora.AbelianCompaction.bocksteinGerbeShadow N true k ∧
        Synora.AbelianCompaction.varWordFixedShadow N false k =
          Synora.AbelianCompaction.bocksteinGerbeShadow N false k ∧
        Synora.AbelianCompaction.varWordFixedShadow N true k =
          Synora.AbelianCompaction.bocksteinGerbeShadow N true k) ∧
      (∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (hol₁ hol₂ : Bool),
        (FaceEquiv (PassiveProtocols Synora.AbelianCompaction.cycleCompactionFace)
            (Synora.AbelianCompaction.causalCycleSystem N₁ hol₁)
            (Synora.AbelianCompaction.causalCycleSystem N₂ hol₂) ↔
          N₁ = N₂ ∧ hol₁ = hol₂) ∧
        (FullFaceEquiv
            (Synora.AbelianCompaction.causalCycleSystem N₁ hol₁)
            (Synora.AbelianCompaction.causalCycleSystem N₂ hol₂) ↔
          N₁ = N₂ ∧ hol₁ = hol₂)) ∧
      (let s111 : Pege.States (ZMod 3) 2 := fun _ => 1
       let s100 : Pege.States (ZMod 3) 2 :=
         Pege.FreeGraph.toStates 2 (Synora.AbelianCompaction.unitWinding 3)
       let f001 : ZMod 3 → ZMod 2 := fun x => if x = 2 then 1 else 0
       (∀ e : ZMod 3, s111 e = s100 e + (f001 (e + 1) - f001 e)) ∧
       (Pege.cycle 3).obs 2 s111 = Synora.AbelianCompaction.bocksteinClass 3 true ∧
       (Pege.cycle 3).obs 2 s100 = Synora.AbelianCompaction.bocksteinClass 3 true ∧
       (⊥ : Subgroup (Multiplicative (ZMod 3))).index = 3 ∧
       (∀ h ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))), h • s111 = s111 ∧ h • s100 = s100) ∧
       Synora.AbelianCompaction.supportCard s111 = 3 ∧
       Synora.AbelianCompaction.supportCard s100 = 1 ∧
       Synora.AbelianCompaction.bocksteinGerbeShadow 3 true 3 = some 1)) ∧
    -- 4. Degree-2 Bockstein splitting, finite rotation-set covers, 2^{v_2(N)} floor, and C₃/C₄ controls
    ((∀ (N : ℕ) [NeZero N],
        (∀ H : Subgroup (Multiplicative (ZMod N)),
          (Synora.AbelianCompaction.CocycleSplitsOn
              (Synora.AbelianCompaction.bocksteinCocycle N 1) H ↔
            (Nat.card H).Coprime 2) ∧
          (Synora.AbelianCompaction.CocycleSplitsOn
              (Synora.AbelianCompaction.bocksteinCocycle N 1) H ↔
            Pege.Valid (Pege.windingObstruction N) 2 H ∧
            ∃ s : Pege.States (ZMod N) 2,
              (Pege.cycle N).obs 2 s =
                (Pege.cycle N).classOf 2 (Synora.AbelianCompaction.unitWinding N) ∧
              ∀ h ∈ H, h • s = s)) ∧
        (∀ (E : Type) [MulAction (Multiplicative (ZMod N)) E],
          Synora.AbelianCompaction.CoverSplits
            (Synora.AbelianCompaction.bocksteinCocycle N 1) E ↔
          ∀ e : E, Synora.AbelianCompaction.CocycleSplitsOn
            (Synora.AbelianCompaction.bocksteinCocycle N 1)
            (MulAction.stabilizer (Multiplicative (ZMod N)) e)) ∧
        (∀ (E : Type) [Fintype E] [MulAction (Multiplicative (ZMod N)) E],
          Nonempty E →
          Synora.AbelianCompaction.CoverSplits
            (Synora.AbelianCompaction.bocksteinCocycle N 1) E →
          2 ^ N.factorization 2 ≤ Fintype.card E) ∧
        (let H := Synora.AbelianCompaction.rotSubgroup N (2 ^ N.factorization 2)
         let E := Multiplicative (ZMod N) ⧸ H
         Nonempty E ∧
         MulAction.IsPretransitive (Multiplicative (ZMod N)) E ∧
         Nat.card E = 2 ^ N.factorization 2 ∧
         Synora.AbelianCompaction.CoverSplits
           (Synora.AbelianCompaction.bocksteinCocycle N 1) E) ∧
        (∀ k : ℕ,
          (Parallaxis.Repair.Cycle.OddBlock N k ↔
            ∃ H : Subgroup (Multiplicative (ZMod N)),
              H.index = k ∧ Pege.Valid (Pege.windingObstruction N) 2 H) ∧
          (Parallaxis.Repair.Cycle.OddBlock N k ↔
            Synora.AbelianCompaction.BocksteinSplitsAt N true k) ∧
          (Parallaxis.Repair.Cycle.OddBlock N k ↔
            ∃ H : Subgroup (Multiplicative (ZMod N)),
              H.index = k ∧
              MulAction.IsPretransitive (Multiplicative (ZMod N)) (Multiplicative (ZMod N) ⧸ H) ∧
              Nat.card (Multiplicative (ZMod N) ⧸ H) = k ∧
              Synora.AbelianCompaction.CoverSplits
                (Synora.AbelianCompaction.bocksteinCocycle N 1)
                (Multiplicative (ZMod N) ⧸ H))) ∧
        (Parallaxis.Repair.Cycle.OddBlock N 1 ↔ N % 2 = 1) ∧
        sInf {k | 0 < k ∧ Parallaxis.Repair.Cycle.OddBlock N k} = 2 ^ N.factorization 2 ∧
        2 ^ N.factorization 2 = N / Meno.coprimePart N 2 ∧
        N / Meno.coprimePart N 2 = Pege.floor (Pege.windingObstruction N) 2 ∧
        Pege.floor (Pege.windingObstruction N) 2 =
          Meno.orbitFloor (Multiplicative (ZMod N))
            ((Pege.cycle N).obs 2) ((Pege.cycle N).classOf 2 (Pege.winding N)) ∧
        Pege.floor (Pege.windingObstruction N) 2 =
          Meno.orbitFloor (Multiplicative (ZMod N))
            ((Pege.cycle N).obs 2)
            ((Pege.cycle N).classOf 2 (Synora.AbelianCompaction.unitWinding N)) ∧
        sInf {d | ∃ (E : Type) (_ : Fintype E) (_ : MulAction (Multiplicative (ZMod N)) E),
          Nonempty E ∧
          Synora.AbelianCompaction.CoverSplits
            (Synora.AbelianCompaction.bocksteinCocycle N 1) E ∧
          Fintype.card E = d} = 2 ^ N.factorization 2 ∧
        (∀ k : ℕ, Parallaxis.Repair.Cycle.OddBlock N k →
          ∃ (H : Subgroup (Multiplicative (ZMod N))) (ch : Fin N → Bool),
            H.index = k ∧
            Pege.Valid (Pege.windingObstruction N) 2 H ∧
            Parallaxis.Repair.Cycle.Repeats
              (Parallaxis.Repair.Cycle.word
                (Parallaxis.Repair.Graph.ticks ch (Parallaxis.Repair.Cycle.clocks k))) k ∧
            Parallaxis.Repair.Fair
              (Parallaxis.Repair.Graph.ticks ch (Parallaxis.Repair.Cycle.clocks k)) ∧
            Parallaxis.Repair.Cap
              (Parallaxis.Repair.Graph.ticks ch (Parallaxis.Repair.Cycle.clocks k)) k ∧
            Parallaxis.Repair.Cycle.failures (Synora.AbelianCompaction.pulseCycleGraph N k)
                (((Synora.AbelianCompaction.pulseCycleGraph N k).system ch).limit
                  (Parallaxis.Repair.Cycle.clocks k)) =
              Nat.card H ∧
            Parallaxis.Repair.Cycle.failures (Synora.AbelianCompaction.pulseCycleGraph N k)
                (((Synora.AbelianCompaction.pulseCycleGraph N k).system ch).limit
                  (Parallaxis.Repair.Cycle.clocks k)) * k = N)) ∧
      ((Pege.cycle 3).classOf 2 (Synora.AbelianCompaction.unitWinding 3) ≠
          (Pege.cycle 3).obs 2 0 ∧
        (∀ x y : (⊤ : Subgroup (Multiplicative (ZMod 3))),
          let φ : (⊤ : Subgroup (Multiplicative (ZMod 3))) → ZMod 2 :=
            fun z => (((Multiplicative.toAdd z.1).val % 2 : ℕ) : ZMod 2)
          Synora.AbelianCompaction.bocksteinCocycle 3 1
            (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) =
            φ (x * y) - φ x - φ y) ∧
        Synora.AbelianCompaction.CocycleSplitsOn
          (Synora.AbelianCompaction.bocksteinCocycle 3 1)
          (⊤ : Subgroup (Multiplicative (ZMod 3))) ∧
        Synora.AbelianCompaction.bocksteinGerbeShadow 3 true 1 = some 3 ∧
        Synora.AbelianCompaction.bocksteinGerbeShadow 3 false 1 = some 0) ∧
      ((∀ a b : ZMod 4,
          Synora.AbelianCompaction.bocksteinCocycle 4 1 a b +
            Synora.AbelianCompaction.bocksteinCocycle 4 1 a b = 0) ∧
        ¬ Synora.AbelianCompaction.CocycleSplitsOn
            (Synora.AbelianCompaction.bocksteinCocycle 4 1)
            (Synora.AbelianCompaction.rotSubgroup 4 2) ∧
        (∀ (E : Type) [Fintype E] [MulAction (Multiplicative (ZMod 4)) E],
          Nonempty E →
          Synora.AbelianCompaction.CoverSplits
            (Synora.AbelianCompaction.bocksteinCocycle 4 1) E →
          4 ≤ Fintype.card E))) ∧
    -- 5. Dynamic spatial-cover bisimulation and 2-clock temporal compaction
    ((∀ (k r : ℕ) [NeZero k] [NeZero r] {C : Type}
        (G : Parallaxis.Repair.Graph (Fin k)), (∀ j, G.next j = j + 1) →
        ∀ (c : Fin k → C) (W : C → Parallaxis.Clock),
        FullFaceEquiv
          (Synora.ClockCatalysis.msysFaceSystem
            ((Synora.AbelianCompaction.liftCycleGraph G r).system
              (Synora.AbelianCompaction.liftChannel c)) W)
          (Synora.AbelianCompaction.foldedCycleSystem G c W r) ∧
        Parallaxis.Repair.Cycle.count
          (Parallaxis.Repair.Cycle.word (Synora.AbelianCompaction.liftCycleGraph G r).twist)
          (r * k) =
          r * Parallaxis.Repair.Cycle.count (Parallaxis.Repair.Cycle.word G.twist) k ∧
        Parallaxis.Repair.Cycle.failures (Synora.AbelianCompaction.liftCycleGraph G r)
          (((Synora.AbelianCompaction.liftCycleGraph G r).system
            (Synora.AbelianCompaction.liftChannel c)).limit W) =
          r * Parallaxis.Repair.Cycle.failures G ((G.system c).limit W)) ∧
      (∀ {V C : Type} [Fintype V] [DecidableEq V]
        (G : Parallaxis.Repair.Graph V) (c : V → C) (W : C → Parallaxis.Clock) (D : ℕ),
        Parallaxis.Repair.Fair (Parallaxis.Repair.Graph.ticks c W) →
        Parallaxis.Repair.Cap (Parallaxis.Repair.Graph.ticks c W) D →
        FullFaceEquiv
          (Synora.AbelianCompaction.limitProvSystem (G.system c) W)
          (Synora.AbelianCompaction.limitProvSystem (G.compressed c W)
            (fun b => Parallaxis.Arith.clockOfModal (Parallaxis.Repair.delayAx D b))))) ∧
    -- 6. Abelian compaction wall: zero coprime catalysis and zero hyperfocal lending
    (∀ (N : ℕ) [NeZero N],
      (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
        Pege.floor (Pege.windingObstruction N) (a * b) =
          Pege.floor (Pege.windingObstruction N) a *
            Pege.floor (Pege.windingObstruction N) b) ∧
      (∀ (p : ℕ) [Fact p.Prime] (k : ℕ),
        Pege.sylowFloor (Pege.windingObstruction N) p k =
          Pege.pPowerFloor (Pege.windingObstruction N) p k ∧
        Pege.pPowerFloor (Pege.windingObstruction N) p k =
          Pege.oPrimeFloor (Pege.windingObstruction N) p k)) := by
  sorry

/-- **Cliff A — The Commutator Dichotomy (`[R, R] ≠ 1`), Observable Marked-Transport
Rigidity, Causal Obstructions, and Unbounded Two-Clock Tape Realization:**
1. **Operational face invariance & universal `exp(R′)` ceiling (`cliffAGaugeFace`):**
   `GaugeZeroLendingAt`, `GaugeLendingBoundedAt`, and `GaugePureAt` are invariant
   under `PassiveProtocols`; unconditionally across all finite groups `Γ`, primes `p`,
   Sylow `p`-subgroups `P`, and characters `χ`, if `p ^ e` kills `⁅R_P, R_P⁆`, then
   `GaugeLendingBoundedAt (cliffAGaugeSystem χ) p e` holds.
2. **Abelian Compaction Wall (`[R, R] = 1`):**
   Whenever every hyperfocal subgroup `P ⊓ O^p(Γ)` is abelian (in particular for
   every abelian group `Γ` and every cyclic winding exterior `cyclicWindingGaugeSys N`),
   `Complemented Γ`, zero Sylow lending (`μ_p(k) = ν′_p(k) = ν_p(k)`) at every prime,
   pure gauge (`floor = indexGcd`) at every nonzero modulus, and zero coprime catalysis
   (`divDefect (priceField χ) a b = 0`) all hold simultaneously.
3. **Non-Abelian Breaches (`[R, R] ≠ 1`), `exp(R′)` Ladder (`e = 0 < 1 < 2`), &
   Directional-Implication Control:**
   - `TwistGamma384` (`R₂ = Q₈`, `exp(R₂′) = 2`): shadow `(4, 8, 8)` at `(2, 1)`,
     `oPrimeFloor = 8` for all `k ≥ 1`, tight `e = 1` bound, non-abelian `R₂`,
     Zarhin's `4 / 6 / 6` theta-characteristic partition with exact validity locus
     (`twist384_valid_compSub_iff`, Hall class `0` invalid), passive separation from
     every abelian-hyperfocal exterior, PLUS the directional-implication trivial-character
     control (`1 : TwistGamma384 →* Multiplicative (ZMod 8)` has zero lending, pure
     gauge, and zero coprime defect despite non-abelian `R₂`);
   - `SL(2,3) ∘ C₁₆` (`R₂ = Q₈`): simultaneous Sylow-2 lending `(2, 4, 4)` at `(2, 2)`
     and coprime catalysis `3, 4 → 6` (`divDefect = log 2`), non-abelian `R₂`, and
     passive separation from every abelian-hyperfocal exterior;
   - `UT₃(ℤ/9ℤ) ⋊ C₄ ∘ C₂₄₃` (`exp(R₃′) = 3²`): sharp `lending = 2`
     (`μ₃(2) = 9 < 27 = ν₃(1)`), obeying `e = 2` while violating `e = 1` and
     passively separating from every exterior whose Sylow-3 hyperfocal commutator
     has exponent dividing `3`.
4. **Character-Only Blindness Controls vs. Observable Marked-Transport Rigidity
   (`transportFace L A`):**
   - Character-only Cayley transport factors through an abelian accumulator
     (`cayleyAbelianAccum`), collapses to a constant system for `χ = 1`, and fails to
     determine Pege prices: on the common label alphabet `TwistGamma384` and target
     `Multiplicative (ZMod 8)`, `TwistGamma384` and abelian `C₈` are `FullFaceEquiv`
     on `markedCharOnlyFace` while `C₈` has zero Sylow-2 lending and `TwistGamma384`
     has Sylow-2 shadow `(4, 8, 8)`.
   - On observable marked transport `transportFace L A = ⟨L, Bool × A⟩`, `FullFaceEquiv`
     for finite generated marked groups is equivalent to a label- and character-preserving
     group isomorphism `Γ₁ ≃* Γ₂`, forcing presentation-independent equality of all Pege
     prices (`sylowFloor`, `pPowerFloor`, `oPrimeFloor`, `floor`, `indexGcd`, `divDefect`)
     and `FullFaceEquiv (cliffAGaugeSystem χ₁) (cliffAGaugeSystem χ₂)`.
   - Both `twist384Gen` and `sl23Gen` generate their full groups; explicit finite-clock
     return-bit word tests on any `U` `FullFaceEquiv` to `twist384TransportSys` identify
     the quaternionic hyperfocal subgroup `Q₈ = P ⊓ O²(TwistGamma384)` and recover
     Zarhin's exact `4 / 6 / 6` fibers, validity locus, and invalid Hall class `0`.
5. **Krohn–Rhodes Group-Divisor Obstruction vs. Cayley Non-Aperiodicity:**
   For every `FaceSystem` with aperiodic transition monoid, every group dividing its
   transition monoid is trivial (`Subsingleton`), whereas every group `Γ` divides
   `transitionSubmonoid (cayleyTransportSystem χ)` via `Γ ≃* transitionSubmonoid`
   and breaks aperiodicity whenever `Nontrivial Γ`.
6. **Block-Boundary Causal Realization Quotient, Commuting / Single-Clock Wall
   (Arbitrary Bulk), & Native Run Agreement:**
   Any `U` realizing `(Γ, gen, χ)` on `transportFace L A` turns equal reachable actions
   into equal group products and realizes `Γ` as a quotient of its reachable-state action
   monoid; commuting realizations (`CommutesOnReachable U`, even on infinite bulk) force
   abelian `Γ` and the full Pege compaction wall. Stateless block adapters
   `mgsysBlockSystem` and `heytingBlockSystem` agree identically with native runs. Every
   single-clock `MGSys V Unit` (finite or infinite `V`) obeys the commuting abelian wall,
   which is non-vacuously inhabited for every `C_N` by `unaryCycleBlockSystem N`.
7. **Causal-Graph Obstructions (Finite & Infinite-Bulk Controls + Explicit Finite
   `wordClock` Distinguishing Protocols):**
   - `MGSys` / embedded `MSys`: native clock-mask simulation, `msysToMGSys` embedding,
     tick-2 non-commutativity (`noncommMGSys`), finite transition-monoid aperiodicity
     (`2 * |V| * |C|`), PLUS `mgsysBlock_finiteSupport_obstruction` (eventual stabilization
     + explicit finite `wordClock` distinguishing protocol of length
     `≤ orderOf (gen l) * K + 1` + `¬ FullFaceEquiv` for any finite-support `MGSys`,
     finite or infinite `V`) and `mgsysBlock_finite_obstruction`.
   - 2D Heyting–GL `(□_i, □_c)`: `boxOp` upward closure, tick-2 non-commutativity
     (`noncommHFrame4`), finite transition-monoid nilpotence & aperiodicity, PLUS
     `heyting_block_increasing` (`T S ⊆ T (T S)`) and `heytingBlock_arbitrary_obstruction`
     (monotone stabilization + explicit finite `wordClock` distinguishing protocol of
     length `≤ orderOf (gen l) * (m + 1) + 1` + `¬ FullFaceEquiv` for *any* finite or
     infinite `HFrame`, zero rank bound).
   - `Holes.Mutual`: static-room equivalence and ordinal jump (`ω * k` vs. `< ω ^ ω`),
     PLUS evolving-room `.flip` reset invisibility (`mutualEvolvingSystem α` is
     `FullFaceEquiv` to `selfEvolvingSystem α` on `mutualFlipFace`) and constant-shadow
     length-`≤ 1` `wordClock` obstruction for `mutualBlockSystem`.
   - Explicit named-target specialization ruling out both `twist384TransportSys` and
     `sl23TransportSys` across all three obstruction classes.
8. **Positive Realization Beyond Finite Bulk (Countable Two-Clock Write-Once Tape `MGSys`):**
   Exact write-once tape step invariant (`tapeEncodes_step`, `tapeEncodes_stepWord`),
   concrete `101100` probe (`TF, FT, TF, TF, FT, FT, TT`), universal realization of every
   finite marked group `(Γ, gen, χ)` on `transportFace L A` by `tapeBlockSystem gen χ`
   (`V = ℕ ⊕ Fin (1 + bitWidth A)`, `C = Bool`, nonempty codes, nonlocal output truths),
   and instantiations for `TwistGamma384` (transferring `zarhinWordRead`, validity locus,
   and invalid Hall class `0`) and `SL(2,3) ∘ C₁₆`. -/
theorem cliff_a_commutator_dichotomy :
    -- 1. Operational face invariance & universal exp(R') lending ceiling
    ((∀ {U V : FaceSystem Synora.CliffA.cliffAGaugeFace},
        FaceEquiv (PassiveProtocols Synora.CliffA.cliffAGaugeFace) U V →
        (∀ p, Synora.CliffA.GaugeZeroLendingAt U p → Synora.CliffA.GaugeZeroLendingAt V p) ∧
        (∀ p e, Synora.CliffA.GaugeLendingBoundedAt U p e → Synora.CliffA.GaugeLendingBoundedAt V p e) ∧
        (Synora.CliffA.GaugePureAt U → Synora.CliffA.GaugePureAt V)) ∧
      (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M)
        (p : ℕ) [Fact p.Prime] (P : Sylow p Γ) (e : ℕ),
        (∀ x ∈ ⁅(Pege.oPrime Γ p).subgroupOf (P : Subgroup Γ),
          (Pege.oPrime Γ p).subgroupOf (P : Subgroup Γ)⁆, x ^ (p ^ e) = 1) →
        Synora.CliffA.GaugeLendingBoundedAt (Synora.CliffA.cliffAGaugeSystem χ) p e)) ∧
    -- 2. Abelian Compaction Wall ([R, R] = 1)
    ((∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M),
        (∀ p : ℕ, p.Prime → ∀ P : Sylow p Γ,
          IsMulCommutative ↥((P : Subgroup Γ) ⊓ Pege.oPrime Γ p)) →
        Pege.Complemented Γ ∧
        (∀ p : ℕ, p.Prime → Synora.CliffA.GaugeZeroLendingAt (Synora.CliffA.cliffAGaugeSystem χ) p) ∧
        Synora.CliffA.GaugePureAt (Synora.CliffA.cliffAGaugeSystem χ) ∧
        (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
          Pege.divDefect (Pege.priceField χ) a b = 0)) ∧
      (∀ (N : ℕ) [NeZero N],
        (∀ p : ℕ, p.Prime → Synora.CliffA.GaugeZeroLendingAt (Synora.CliffA.cyclicWindingGaugeSys N) p) ∧
        Synora.CliffA.GaugePureAt (Synora.CliffA.cyclicWindingGaugeSys N))) ∧
    -- 3. Non-Abelian Breaches (TwistGamma384, SL(2,3) ∘ C₁₆, UT3Mod9) + Trivial-Character Control
    ((Synora.CliffA.gaugeShadow Synora.CliffA.twist384GaugeSys (.inl (2, 1)) = .inl (4, 8, 8) ∧
        (∀ k, 1 ≤ k → Pege.oPrimeFloor Pege.Twist.twistChi8 2 k = 8) ∧
        Synora.CliffA.GaugeLendingBoundedAt Synora.CliffA.twist384GaugeSys 2 1 ∧
        ¬ Synora.CliffA.GaugeZeroLendingAt Synora.CliffA.twist384GaugeSys 2 ∧
        ¬ IsMulCommutative ((Pege.oPrime Pege.Twist.TwistGamma384 2).subgroupOf
          (Pege.Twist.twist384Sylow : Subgroup Pege.Twist.TwistGamma384)) ∧
        ((Finset.univ.filter fun x : Pege.Twist.V2 × Pege.Twist.V2 =>
            Pege.Twist.zarhinMap 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0 x =
              Pege.Twist.zarhinVal0 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0).card = 4 ∧
          (Finset.univ.filter fun x : Pege.Twist.V2 × Pege.Twist.V2 =>
            Pege.Twist.zarhinMap 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0 x =
              Pege.Twist.zarhinVal1 1 0 0).card = 6 ∧
          (Finset.univ.filter fun x : Pege.Twist.V2 × Pege.Twist.V2 =>
            Pege.Twist.zarhinMap 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0 x =
              Pege.Twist.zarhinVal2 1 0 0).card = 6) ∧
        (∀ x : Pege.Twist.V2 × Pege.Twist.V2,
          Pege.Valid Pege.Twist.twistChi8 2 (Pege.Twist.compSub384 x) ↔
            Pege.Twist.zarhinMap 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0 x =
              Pege.Twist.zarhinVal1 1 0 0) ∧
        ¬ Pege.Valid Pege.Twist.twistChi8 2 (Pege.Twist.compSub384 0) ∧
        (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (P : Sylow 2 Γ)
          [IsMulCommutative ((Pege.oPrime Γ 2).subgroupOf (P : Subgroup Γ))],
          ¬ FaceEquiv (PassiveProtocols Synora.CliffA.cliffAGaugeFace)
              (Synora.CliffA.cliffAGaugeSystem χ) Synora.CliffA.twist384GaugeSys)) ∧
      (¬ IsMulCommutative ((Pege.oPrime Pege.Twist.TwistGamma384 2).subgroupOf
          (Pege.Twist.twist384Sylow : Subgroup Pege.Twist.TwistGamma384)) ∧
        (∀ q : ℕ, Pege.Valid (1 : Pege.Twist.TwistGamma384 →* Multiplicative (ZMod 8)) q ⊤) ∧
        (∀ p k : ℕ, p.Prime →
          Synora.CliffA.gaugeShadow
            (Synora.CliffA.cliffAGaugeSystem
              (1 : Pege.Twist.TwistGamma384 →* Multiplicative (ZMod 8)))
            (.inl (p, k)) = .inl (1, 1, 1)) ∧
        Synora.CliffA.GaugeZeroLendingAt
          (Synora.CliffA.cliffAGaugeSystem
            (1 : Pege.Twist.TwistGamma384 →* Multiplicative (ZMod 8))) 2 ∧
        Synora.CliffA.GaugePureAt
          (Synora.CliffA.cliffAGaugeSystem
            (1 : Pege.Twist.TwistGamma384 →* Multiplicative (ZMod 8)))) ∧
      (Synora.CliffA.gaugeShadow Synora.CliffA.sl23GaugeSys (.inl (2, 2)) = .inl (2, 4, 4) ∧
        Synora.CliffA.gaugeShadow Synora.CliffA.sl23GaugeSys (.inr 3) = .inr (3, 3) ∧
        Synora.CliffA.gaugeShadow Synora.CliffA.sl23GaugeSys (.inr 4) = .inr (4, 2) ∧
        Synora.CliffA.gaugeShadow Synora.CliffA.sl23GaugeSys (.inr 12) = .inr (6, 6) ∧
        Pege.divDefect (Pege.priceField Pege.Central.chi) 4 3 = Real.log 2 ∧
        ¬ Synora.CliffA.GaugeZeroLendingAt Synora.CliffA.sl23GaugeSys 2 ∧
        ¬ Synora.CliffA.GaugePureAt Synora.CliffA.sl23GaugeSys ∧
        (∀ P : Sylow 2 Pege.Central.Γ,
          ¬ IsMulCommutative ((Pege.oPrime Pege.Central.Γ 2).subgroupOf
            (P : Subgroup Pege.Central.Γ))) ∧
        (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (P : Sylow 2 Γ)
          [IsMulCommutative ((Pege.oPrime Γ 2).subgroupOf (P : Subgroup Γ))],
          ¬ FaceEquiv (PassiveProtocols Synora.CliffA.cliffAGaugeFace)
              (Synora.CliffA.cliffAGaugeSystem χ) Synora.CliffA.sl23GaugeSys)) ∧
      (Pege.oPrimeFloor Pege.Lending.ut3Chi 3 1 = 27 ∧
        Pege.sylowFloor Pege.Lending.ut3Chi 3 1 = 3 ∧
        Pege.sylowFloor Pege.Lending.ut3Chi 3 2 = 9 ∧
        Pege.sylowFloor Pege.Lending.ut3Chi 3 3 = 27 ∧
        Synora.CliffA.GaugeLendingBoundedAt Synora.CliffA.ut3GaugeSys 3 2 ∧
        ¬ Synora.CliffA.GaugeLendingBoundedAt Synora.CliffA.ut3GaugeSys 3 1 ∧
        (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Finite Γ] (χ : Γ →* M) (P : Sylow 3 Γ),
          (∀ x ∈ ⁅(Pege.oPrime Γ 3).subgroupOf (P : Subgroup Γ),
            (Pege.oPrime Γ 3).subgroupOf (P : Subgroup Γ)⁆, x ^ 3 = 1) →
          ¬ FaceEquiv (PassiveProtocols Synora.CliffA.cliffAGaugeFace)
              (Synora.CliffA.cliffAGaugeSystem χ) Synora.CliffA.ut3GaugeSys))) ∧
    -- 4. Character-Only Blindness Controls vs. Observable Marked-Transport Rigidity
    (((∀ (Γ M : Type) [Group Γ] [CommGroup M] (χ : Γ →* M),
          FullFaceEquiv (Synora.CliffA.cayleyTransportSystem χ)
            (Synora.CliffA.cayleyAbelianAccum χ)) ∧
        (∀ (Γ M : Type) [Group Γ] [CommGroup M],
          FullFaceEquiv (Synora.CliffA.cayleyTransportSystem (1 : Γ →* M))
            (Synora.CliffA.cayleyConstSystem Γ M)) ∧
        (Subgroup.closure
            (Set.range (id : Pege.Twist.TwistGamma384 → Pege.Twist.TwistGamma384)) = ⊤ ∧
          Subgroup.closure (Set.range (Pege.Twist.twistChi8 : Pege.Twist.TwistGamma384 →
            Multiplicative (ZMod 8))) = ⊤ ∧
          FullFaceEquiv
            (Synora.CliffA.markedCharOnlySystem id Pege.Twist.twistChi8)
            (Synora.CliffA.markedCharOnlySystem (fun g => Pege.Twist.twistChi8 g)
              (MonoidHom.id (Multiplicative (ZMod 8)))) ∧
          Synora.CliffA.GaugeZeroLendingAt
            (Synora.CliffA.cliffAGaugeSystem (MonoidHom.id (Multiplicative (ZMod 8)))) 2 ∧
          Synora.CliffA.gaugeShadow Synora.CliffA.twist384GaugeSys (.inl (2, 1)) = .inl (4, 8, 8) ∧
          ¬ Synora.CliffA.GaugeZeroLendingAt Synora.CliffA.twist384GaugeSys 2)) ∧
      ((∀ {L A Γ₁ Γ₂ : Type} [Nonempty L] [Group Γ₁] [Group Γ₂] [Finite Γ₁] [Finite Γ₂]
          [CommGroup A] (gen₁ : L → Γ₁) (χ₁ : Γ₁ →* A) (gen₂ : L → Γ₂) (χ₂ : Γ₂ →* A),
          Subgroup.closure (Set.range gen₁) = ⊤ →
          Subgroup.closure (Set.range gen₂) = ⊤ →
          (FullFaceEquiv (Synora.CliffA.markedTransportSystem gen₁ χ₁)
              (Synora.CliffA.markedTransportSystem gen₂ χ₂) ↔
            ∃ e : Γ₁ ≃* Γ₂, (∀ l, e (gen₁ l) = gen₂ l) ∧ (∀ g, χ₂ (e g) = χ₁ g))) ∧
        (∀ {L A Γ₁ Γ₂ : Type} [Nonempty L] [Group Γ₁] [Group Γ₂] [Finite Γ₁] [Finite Γ₂]
          [CommGroup A] (gen₁ : L → Γ₁) (χ₁ : Γ₁ →* A) (gen₂ : L → Γ₂) (χ₂ : Γ₂ →* A),
          Subgroup.closure (Set.range gen₁) = ⊤ →
          Subgroup.closure (Set.range gen₂) = ⊤ →
          FullFaceEquiv (Synora.CliffA.markedTransportSystem gen₁ χ₁)
            (Synora.CliffA.markedTransportSystem gen₂ χ₂) →
          (∀ p k, Pege.sylowFloor χ₁ p k = Pege.sylowFloor χ₂ p k) ∧
          (∀ p k, Pege.pPowerFloor χ₁ p k = Pege.pPowerFloor χ₂ p k) ∧
          (∀ p k, Pege.oPrimeFloor χ₁ p k = Pege.oPrimeFloor χ₂ p k) ∧
          (∀ d, Pege.floor χ₁ d = Pege.floor χ₂ d) ∧
          (∀ d, Pege.indexGcd χ₁ d = Pege.indexGcd χ₂ d) ∧
          (∀ a b, Pege.divDefect (Pege.priceField χ₁) a b =
            Pege.divDefect (Pege.priceField χ₂) a b) ∧
          FullFaceEquiv (Synora.CliffA.cliffAGaugeSystem χ₁)
            (Synora.CliffA.cliffAGaugeSystem χ₂)) ∧
        (Subgroup.closure (Set.range Synora.CliffA.twist384Gen) = ⊤ ∧
          Subgroup.closure (Set.range Synora.CliffA.sl23Gen) = ⊤) ∧
        (let Q8 := Subgroup.closure
            ({Synora.CliffA.twist384Gen 2, Synora.CliffA.twist384Gen 3} :
              Set Pege.Twist.TwistGamma384);
          Q8 = (Pege.Twist.twist384Sylow : Subgroup Pege.Twist.TwistGamma384) ⊓
            Pege.oPrime Pege.Twist.TwistGamma384 2 ∧
          Nat.card Q8 = 8 ∧
          (∀ U : FaceSystem (Synora.CliffA.transportFace (Fin 5) (Multiplicative (ZMod 8))),
            FullFaceEquiv U Synora.CliffA.twist384TransportSys →
            Synora.CliffA.returnBit U 0 [2, 2] = false ∧
            Synora.CliffA.returnBit U 0 [3, 3] = false ∧
            Synora.CliffA.returnBit U 0 [2, 3, 2, 3] = false ∧
            Synora.CliffA.returnBit U 0 [2, 2, 2, 2] = true ∧
            Synora.CliffA.returnBit U 0 [2, 3, 2, 2, 2, 3, 3, 3] = false ∧
            Synora.CliffA.returnBit U 0 [2, 2, 3, 3] = true)) ∧
        (∀ U : FaceSystem (Synora.CliffA.transportFace (Fin 5) (Multiplicative (ZMod 8))),
          FullFaceEquiv U Synora.CliffA.twist384TransportSys →
          (∀ x : Pege.Twist.V2 × Pege.Twist.V2,
            Synora.CliffA.zarhinWordRead U x =
              Pege.Twist.zarhinMap 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0 x) ∧
          (∀ x : Pege.Twist.V2 × Pege.Twist.V2,
            Pege.Valid Pege.Twist.twistChi8 2 (Pege.Twist.compSub384 x) ↔
              Synora.CliffA.zarhinWordRead U x = Pege.Twist.zarhinVal1 1 0 0) ∧
          ((Finset.univ.filter fun x : Pege.Twist.V2 × Pege.Twist.V2 =>
              Synora.CliffA.zarhinWordRead U x =
                Pege.Twist.zarhinVal0 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0).card = 4 ∧
            (Finset.univ.filter fun x : Pege.Twist.V2 × Pege.Twist.V2 =>
              Synora.CliffA.zarhinWordRead U x = Pege.Twist.zarhinVal1 1 0 0).card = 6 ∧
            (Finset.univ.filter fun x : Pege.Twist.V2 × Pege.Twist.V2 =>
              Synora.CliffA.zarhinWordRead U x = Pege.Twist.zarhinVal2 1 0 0).card = 6) ∧
          Synora.CliffA.zarhinWordRead U 0 ≠ Pege.Twist.zarhinVal1 1 0 0))) ∧
    -- 5. Krohn–Rhodes group-divisor obstruction vs. Cayley transport non-aperiodicity
    ((∀ {α : Type} {M : Submonoid (Function.End α)},
        Synora.CliffA.IsAperiodic M →
        ∀ (H : Type) [Group H], Synora.CliffA.DividesByGroup M H → Subsingleton H) ∧
      (∀ (Γ M : Type) [Group Γ] [CommGroup M] (χ : Γ →* M),
        Nonempty (Γ ≃* Synora.CliffA.transitionSubmonoid (Synora.CliffA.cayleyTransportSystem χ)) ∧
        Synora.CliffA.DividesByGroup
          (Synora.CliffA.transitionSubmonoid (Synora.CliffA.cayleyTransportSystem χ)) Γ) ∧
      (∀ (Γ M : Type) [Group Γ] [CommGroup M] [Nontrivial Γ] (χ : Γ →* M),
        ¬ Synora.CliffA.IsAperiodic
            (Synora.CliffA.transitionSubmonoid (Synora.CliffA.cayleyTransportSystem χ)))) ∧
    -- 6. Block-Boundary Causal Realization Quotient, Commuting / Single-Clock Wall, & Native Agreement
    ((∀ {L A Γ : Type} [Nonempty L] [Group Γ] [Finite Γ] [CommGroup A]
        (U : FaceSystem (Synora.CliffA.transportFace L A))
        (gen : L → Γ) (χ : Γ →* A),
        Subgroup.closure (Set.range gen) = ⊤ →
        FullFaceEquiv U (Synora.CliffA.markedTransportSystem gen χ) →
        (∀ u v : List L,
          Synora.CliffA.stepWord U u U.init = Synora.CliffA.stepWord U v U.init →
          Synora.CliffA.wordProd gen u = Synora.CliffA.wordProd gen v) ∧
        (∃ (M : Submonoid (Function.End (Synora.CliffA.ReachableStates U))ᵐᵒᵖ) (φ : M →* Γ),
          Function.Surjective φ ∧
          ∀ l : L, ∃ f : M,
            (∀ s : Synora.CliffA.ReachableStates U,
              ((MulOpposite.unop f.1) s).1 = (U.step s.1 l).1) ∧
            φ f = gen l) ∧
        (Synora.CliffA.CommutesOnReachable U →
          (∀ g h : Γ, g * h = h * g) ∧
          Pege.Complemented Γ ∧
          (∀ p : ℕ, p.Prime →
            Synora.CliffA.GaugeZeroLendingAt (Synora.CliffA.cliffAGaugeSystem χ) p) ∧
          Synora.CliffA.GaugePureAt (Synora.CliffA.cliffAGaugeSystem χ) ∧
          (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
            Pege.divDefect (Pege.priceField χ) a b = 0))) ∧
      (∀ {L A V C : Type} {m : ℕ} (G : Parallaxis.MGSys V C)
        (encode : L → List (C → Bool)) (obs : Fin m → V)
        (decode : (Fin m → Bool) → Bool × A) (l₀ : L) (w : List L),
        let ms := (w.map encode).flatten
        Synora.CliffA.stepWord (Synora.CliffA.mgsysBlockSystem G encode obs decode) w
            (Synora.CliffA.mgsysBlockSystem G encode obs decode).init =
          G.boxesAt (Synora.CliffA.clocksOfMasks ms) ms.length ∧
        Synora.CliffA.wordTestShadow (Synora.CliffA.mgsysBlockSystem G encode obs decode) l₀ w =
          decode (fun i => G.val (Synora.CliffA.clocksOfMasks ms) ms.length (obs i))) ∧
      (∀ {L A W : Type} {m : ℕ} (F : Parallaxis.Heyting.HFrame W) (A₀ : Set W)
        (encode : L → List Bool) (obs : Fin m → W)
        (decode : (Fin m → Bool) → Bool × A) (w : List L),
        Synora.CliffA.stepWord (Synora.CliffA.heytingBlockSystem F A₀ encode obs decode) w A₀ =
          Synora.CliffA.stepWord (Synora.CliffA.heytingModSystem F A₀) (w.map encode).flatten A₀) ∧
      (∀ {L A V Γ : Type} {m : ℕ} [Nonempty L] [Group Γ] [Finite Γ] [CommGroup A]
        (G : Parallaxis.MGSys V Unit) (encode : L → List (Unit → Bool)) (obs : Fin m → V)
        (decode : (Fin m → Bool) → Bool × A)
        (gen : L → Γ) (χ : Γ →* A),
        Subgroup.closure (Set.range gen) = ⊤ →
        FullFaceEquiv (Synora.CliffA.mgsysBlockSystem G encode obs decode)
          (Synora.CliffA.markedTransportSystem gen χ) →
        (∀ g h : Γ, g * h = h * g) ∧
        Pege.Complemented Γ ∧
        (∀ p : ℕ, p.Prime →
          Synora.CliffA.GaugeZeroLendingAt (Synora.CliffA.cliffAGaugeSystem χ) p) ∧
        Synora.CliffA.GaugePureAt (Synora.CliffA.cliffAGaugeSystem χ) ∧
        (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
          Pege.divDefect (Pege.priceField χ) a b = 0)) ∧
      (∀ (N : ℕ) [NeZero N],
        FullFaceEquiv (Synora.CliffA.unaryCycleBlockSystem N)
          (Synora.CliffA.markedTransportSystem
            (fun _ : Unit => Multiplicative.ofAdd (1 : ZMod N))
            (MonoidHom.id (Multiplicative (ZMod N)))))) ∧
    -- 7. Causal-Graph Obstructions (MGSys, Arbitrary HFrame, Evolving Holes.Mutual) & Named Targets
    (((∀ (V C : Type) (G : Parallaxis.MGSys V C) (W : C → Parallaxis.Clock) (n : ℕ),
          run (Synora.CliffA.clockMaskProto (V := V) W) (Synora.CliffA.mgsysFaceSystem G) n =
            (n, G.boxesAt W n) ∧
          transcript (Synora.CliffA.clockMaskProto (V := V) W) (Synora.CliffA.mgsysFaceSystem G) n =
            (fun c => W c n, G.val W n)) ∧
        (∀ (V E C : Type) [Fintype E] [DecidableEq V]
          (S : Parallaxis.MSys V E C) (W : C → Parallaxis.Clock) (n : ℕ),
          (∀ e : E, (Synora.CliffA.msysToMGSys S).boxesAt W n (S.tgt e) (S.clk e) (S.b e) =
            S.boxesAt W n e) ∧
          (∀ v : V, (Synora.CliffA.msysToMGSys S).val W n v = S.val W n v)) ∧
        ((transcript (Synora.CliffA.maskSeqProto (V := Unit)
              [Synora.CliffA.pulseMask2 0, Synora.CliffA.pulseMask2 1])
            (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys) 2).2 () = true ∧
          (transcript (Synora.CliffA.maskSeqProto (V := Unit)
              [Synora.CliffA.pulseMask2 1, Synora.CliffA.pulseMask2 0])
            (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys) 2).2 () = false ∧
          transcript (Synora.CliffA.maskSeqProto (V := Unit)
              [Synora.CliffA.pulseMask2 0, Synora.CliffA.pulseMask2 1])
            (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys) 2 ≠
            transcript (Synora.CliffA.maskSeqProto (V := Unit)
              [Synora.CliffA.pulseMask2 1, Synora.CliffA.pulseMask2 0])
            (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys) 2 ∧
          Synora.CliffA.stepEnd (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys)
              (Synora.CliffA.pulseMask2 1) *
            Synora.CliffA.stepEnd (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys)
              (Synora.CliffA.pulseMask2 0) ≠
            Synora.CliffA.stepEnd (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys)
              (Synora.CliffA.pulseMask2 0) *
            Synora.CliffA.stepEnd (Synora.CliffA.mgsysFaceSystem Synora.CliffA.noncommMGSys)
              (Synora.CliffA.pulseMask2 1)) ∧
        (∀ (V C : Type) [Fintype V] [Fintype C] (G : Parallaxis.MGSys V C),
          (∀ f ∈ Synora.CliffA.transitionSubmonoid (Synora.CliffA.mgsysFaceSystem G),
            f ^ (2 * Fintype.card V * Fintype.card C + 1) =
              f ^ (2 * Fintype.card V * Fintype.card C)) ∧
          Synora.CliffA.IsAperiodic
            (Synora.CliffA.transitionSubmonoid (Synora.CliffA.mgsysFaceSystem G)) ∧
          (∀ (H : Type) [Group H],
            Synora.CliffA.DividesByGroup
              (Synora.CliffA.transitionSubmonoid (Synora.CliffA.mgsysFaceSystem G)) H →
            Subsingleton H)) ∧
        (∀ {L A V C Γ : Type} {m : ℕ} [Group Γ] [Finite Γ] [CommGroup A]
          (G : Parallaxis.MGSys V C) (encode : L → List (C → Bool)) (obs : Fin m → V)
          (decode : (Fin m → Bool) → Bool × A)
          (S : Fin m → Finset (V × C × Bool)),
          (∀ i : Fin m, Synora.CliffA.HasFiniteBoxSupport G (obs i) (S i)) →
          ∀ (gen : L → Γ) (χ : Γ →* A) (l : L), gen l ≠ 1 →
          let U := Synora.CliffA.mgsysBlockSystem G encode obs decode
          let K := by classical exact (Finset.univ.biUnion S).card
          (∃ N : ℕ, ∀ k, N ≤ k →
            Synora.CliffA.wordTestShadow U l (List.replicate k l) =
              Synora.CliffA.wordTestShadow U l (List.replicate N l)) ∧
          (∃ (t : ℕ) (w : List L),
            t ≤ orderOf (gen l) * K + 1 ∧ w.length = t ∧
            transcript (Synora.CliffA.testWordClock l w) U t ≠
              transcript (Synora.CliffA.testWordClock l w)
                (Synora.CliffA.markedTransportSystem gen χ) t) ∧
          ¬ FullFaceEquiv U (Synora.CliffA.markedTransportSystem gen χ)) ∧
        (∀ {L A V C Γ : Type} {m : ℕ} [Fintype V] [Fintype C] [Group Γ] [Finite Γ] [CommGroup A]
          (G : Parallaxis.MGSys V C) (encode : L → List (C → Bool)) (obs : Fin m → V)
          (decode : (Fin m → Bool) → Bool × A)
          (gen : L → Γ) (χ : Γ →* A) (l : L), gen l ≠ 1 →
          (∃ (t : ℕ) (w : List L),
            t ≤ orderOf (gen l) * (2 * Fintype.card V * Fintype.card C) + 1 ∧ w.length = t ∧
            transcript (Synora.CliffA.testWordClock l w)
              (Synora.CliffA.mgsysBlockSystem G encode obs decode) t ≠
              transcript (Synora.CliffA.testWordClock l w)
                (Synora.CliffA.markedTransportSystem gen χ) t) ∧
          ¬ FullFaceEquiv (Synora.CliffA.mgsysBlockSystem G encode obs decode)
              (Synora.CliffA.markedTransportSystem gen χ))) ∧
      ((∀ (W : Type) (F : Parallaxis.Heyting.HFrame W) (clk : Bool) (A : Set W) (w w' : W),
          F.le w w' → w ∈ Synora.CliffA.boxOp F clk A → w' ∈ Synora.CliffA.boxOp F clk A) ∧
        (∀ w w' : Fin 4, Synora.CliffA.noncommHFrame4.le w w' →
          w ∈ Synora.CliffA.noncommUpset4 → w' ∈ Synora.CliffA.noncommUpset4) ∧
        (∀ A₀ : Set (Fin 4), A₀ = Synora.CliffA.noncommUpset4 ∨ A₀ = ∅ →
          (transcript (Synora.CliffA.modalSeqProto [true, false])
              (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) 2).2 =
            {w : Fin 4 | w ≠ 3} ∧
          (transcript (Synora.CliffA.modalSeqProto [false, true])
              (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) 2).2 =
            Set.univ ∧
          transcript (Synora.CliffA.modalSeqProto [true, false])
              (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) 2 ≠
            transcript (Synora.CliffA.modalSeqProto [false, true])
              (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) 2 ∧
          Synora.CliffA.stepEnd (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) false *
              Synora.CliffA.stepEnd (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) true ≠
            Synora.CliffA.stepEnd (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) true *
              Synora.CliffA.stepEnd (Synora.CliffA.heytingModSystem Synora.CliffA.noncommHFrame4 A₀) false) ∧
        (∀ (W : Type) [Fintype W] (F : Parallaxis.Heyting.HFrame W) (A₀ : Set W),
          (∀ f ∈ Synora.CliffA.transitionSubmonoid (Synora.CliffA.heytingModSystem F A₀),
            f ≠ 1 → f ^ Fintype.card W = fun _ => Set.univ) ∧
          Synora.CliffA.IsAperiodic
            (Synora.CliffA.transitionSubmonoid (Synora.CliffA.heytingModSystem F A₀)) ∧
          (∀ (H : Type) [Group H],
            Synora.CliffA.DividesByGroup
              (Synora.CliffA.transitionSubmonoid (Synora.CliffA.heytingModSystem F A₀)) H →
            Subsingleton H)) ∧
        (∀ {W : Type} (F : Parallaxis.Heyting.HFrame W) (A₀ : Set W)
          {w : List Bool}, w ≠ [] → ∀ S : Set W,
          Set.Subset (Synora.CliffA.stepWord (Synora.CliffA.heytingModSystem F A₀) w S)
            (Synora.CliffA.stepWord (Synora.CliffA.heytingModSystem F A₀) w
              (Synora.CliffA.stepWord (Synora.CliffA.heytingModSystem F A₀) w S))) ∧
        (∀ {L A W Γ : Type} {m : ℕ} [Group Γ] [Finite Γ] [CommGroup A]
          (F : Parallaxis.Heyting.HFrame W) (A₀ : Set W) (encode : L → List Bool)
          (obs : Fin m → W) (decode : (Fin m → Bool) → Bool × A),
          (∀ l : L, encode l ≠ []) →
          ∀ (gen : L → Γ) (χ : Γ →* A) (l : L), gen l ≠ 1 →
          let U := Synora.CliffA.heytingBlockSystem F A₀ encode obs decode
          (∃ N : ℕ, 1 ≤ N ∧ ∀ k, N ≤ k →
            Synora.CliffA.wordTestShadow U l (List.replicate k l) =
              Synora.CliffA.wordTestShadow U l (List.replicate N l)) ∧
          (∃ (t : ℕ) (w : List L),
            t ≤ orderOf (gen l) * (m + 1) + 1 ∧ w.length = t ∧
            transcript (Synora.CliffA.testWordClock l w) U t ≠
              transcript (Synora.CliffA.testWordClock l w)
                (Synora.CliffA.markedTransportSystem gen χ) t) ∧
          ¬ FullFaceEquiv U (Synora.CliffA.markedTransportSystem gen χ))) ∧
      ((∀ (α : Ordinal.{0}) (s : Bool),
          FullFaceEquiv (Synora.CliffA.mutualRoomSystem α false)
            (Synora.CliffA.mutualRoomSystem α true) ∧
          FullFaceEquiv (Synora.CliffA.mutualRoomSystem α s)
            (Synora.CliffA.selfRoomSystem α)) ∧
        (∀ k : ℕ, Observer.Exact (Observer.tower k) (Ordinal.omega0 * k)) ∧
        (∀ (s : Bool) (γ : Ordinal.{0}), γ < Ordinal.omega0 ^ Ordinal.omega0 →
          ∃ φ : Mutual.Sn, (∀ β, β < γ → Mutual.HM s β Mutual.rho0 φ) ∧
            ¬ Mutual.HM s γ Mutual.rho0 φ) ∧
        (∀ α : Ordinal.{0},
          FullFaceEquiv (Synora.CliffA.mutualEvolvingSystem α)
            (Synora.CliffA.selfEvolvingSystem α)) ∧
        (∀ {L A Γ : Type} {m : ℕ} [Group Γ] [Finite Γ] [CommGroup A]
          (α : Ordinal.{0}) (encode : L → List Bool) (obs : Fin m → Mutual.Sn)
          (decode : (Fin m → Bool) → Bool × A)
          (gen : L → Γ) (χ : Γ →* A) (l : L), gen l ≠ 1 →
          let U := Synora.CliffA.mutualBlockSystem (L := L) (A := A) α encode obs decode
          (∀ w : List L, Synora.CliffA.wordTestShadow U l w =
            decode (fun i => by classical exact decide (Mutual.HS α Mutual.rho0 (obs i)))) ∧
          (∃ (t : ℕ) (w : List L),
            t ≤ 1 ∧ w.length = t ∧
            transcript (Synora.CliffA.testWordClock l w) U t ≠
              transcript (Synora.CliffA.testWordClock l w)
                (Synora.CliffA.markedTransportSystem gen χ) t) ∧
          ¬ FullFaceEquiv U (Synora.CliffA.markedTransportSystem gen χ))) ∧
      ((∀ (V C : Type) (m : ℕ) (G : Parallaxis.MGSys V C) (obs : Fin m → V)
          (S : Fin m → Finset (V × C × Bool)),
          (∀ i, Synora.CliffA.HasFiniteBoxSupport G (obs i) (S i)) →
          (∀ (encode : Fin 5 → List (C → Bool))
            (decode : (Fin m → Bool) → Bool × Multiplicative (ZMod 8)),
            ¬ FullFaceEquiv (Synora.CliffA.mgsysBlockSystem G encode obs decode)
                Synora.CliffA.twist384TransportSys) ∧
          (∀ (encode : Fin 3 → List (C → Bool))
            (decode : (Fin m → Bool) → Bool × (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))),
            ¬ FullFaceEquiv (Synora.CliffA.mgsysBlockSystem G encode obs decode)
                Synora.CliffA.sl23TransportSys)) ∧
        (∀ (W : Type) (m : ℕ) (F : Parallaxis.Heyting.HFrame W) (A₀ : Set W) (obs : Fin m → W),
          (∀ (encode : Fin 5 → List Bool), (∀ l, encode l ≠ []) →
            ∀ (decode : (Fin m → Bool) → Bool × Multiplicative (ZMod 8)),
            ¬ FullFaceEquiv (Synora.CliffA.heytingBlockSystem F A₀ encode obs decode)
                Synora.CliffA.twist384TransportSys) ∧
          (∀ (encode : Fin 3 → List Bool), (∀ l, encode l ≠ []) →
            ∀ (decode : (Fin m → Bool) → Bool × (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))),
            ¬ FullFaceEquiv (Synora.CliffA.heytingBlockSystem F A₀ encode obs decode)
                Synora.CliffA.sl23TransportSys)) ∧
        (∀ (α : Ordinal.{0}) (m : ℕ) (obs : Fin m → Mutual.Sn),
          (∀ (encode : Fin 5 → List Bool)
            (decode : (Fin m → Bool) → Bool × Multiplicative (ZMod 8)),
            ¬ FullFaceEquiv (Synora.CliffA.mutualBlockSystem α encode obs decode)
                Synora.CliffA.twist384TransportSys) ∧
          (∀ (encode : Fin 3 → List Bool)
            (decode : (Fin m → Bool) → Bool × (Multiplicative (ZMod 3) × Multiplicative (ZMod 16))),
            ¬ FullFaceEquiv (Synora.CliffA.mutualBlockSystem α encode obs decode)
                Synora.CliffA.sl23TransportSys)))) ∧
    -- 8. Positive Realization Beyond Finite Bulk: Countable Two-Clock Write-Once Tape MGSys
    ((∀ {m : ℕ} (G : Parallaxis.MGSys (ℕ ⊕ Fin m) Bool),
        (∀ (n : ℕ) (boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool),
          G.f (.inl n) boxes = Synora.CliffA.tapeF boxes n) →
        (∀ {boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool} {bits : List Bool},
          Synora.CliffA.TapeEncodes boxes bits → ∀ bit : Bool,
          Synora.CliffA.TapeEncodes (Synora.CliffA.mgsysStep G (Synora.CliffA.bitMask bit) boxes)
            (bits ++ [bit])) ∧
        (∀ {boxes : (ℕ ⊕ Fin m) → Bool → Bool → Bool} {bits : List Bool},
          Synora.CliffA.TapeEncodes boxes bits → ∀ bs : List Bool,
          Synora.CliffA.TapeEncodes
            (Synora.CliffA.stepWord (Synora.CliffA.mgsysFaceSystem G)
              (bs.map Synora.CliffA.bitMask) boxes)
            (bits ++ bs)) ∧
        (let bits : List Bool := [true, false, true, true, false, false];
          let st := Synora.CliffA.stepWord (Synora.CliffA.mgsysFaceSystem G)
            (bits.map Synora.CliffA.bitMask) (fun _ _ _ => true);
          (List.range 7).map (fun n => (st (.inl n) false false, st (.inl n) true false)) =
            [(true, false), (false, true), (true, false), (true, false),
             (false, true), (false, true), (true, true)])) ∧
      (∀ {L A Γ : Type} [Fintype L] [Group Γ] [CommGroup A] [Fintype A]
        (gen : L → Γ) (χ : Γ →* A),
        (∀ l : L, Synora.CliffA.tapeLabelEncode l ≠ []) ∧
        FullFaceEquiv (Synora.CliffA.tapeBlockSystem gen χ)
          (Synora.CliffA.markedTransportSystem gen χ)) ∧
      (let U := Synora.CliffA.tapeBlockSystem Synora.CliffA.twist384Gen Pege.Twist.twistChi8;
        (∀ l : Fin 5, Synora.CliffA.tapeLabelEncode l ≠ []) ∧
        FullFaceEquiv U Synora.CliffA.twist384TransportSys ∧
        (∀ x : Pege.Twist.V2 × Pege.Twist.V2,
          Synora.CliffA.zarhinWordRead U x =
            Pege.Twist.zarhinMap 0 1 0 (0 : Pege.Twist.V2 →+ ZMod 2) 0 x) ∧
        (∀ x : Pege.Twist.V2 × Pege.Twist.V2,
          Pege.Valid Pege.Twist.twistChi8 2 (Pege.Twist.compSub384 x) ↔
            Synora.CliffA.zarhinWordRead U x = Pege.Twist.zarhinVal1 1 0 0) ∧
        Synora.CliffA.zarhinWordRead U 0 ≠ Pege.Twist.zarhinVal1 1 0 0) ∧
      ((∀ l : Fin 3, Synora.CliffA.tapeLabelEncode l ≠ []) ∧
        FullFaceEquiv (Synora.CliffA.tapeBlockSystem Synora.CliffA.sl23Gen Pege.Central.chi)
          Synora.CliffA.sl23TransportSys)) := by
  sorry

end Headline
