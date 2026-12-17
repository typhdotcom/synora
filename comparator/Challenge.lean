import Anamnesis.Entropy
import Anamnesis.Marginal
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Merismos.Family
import Pege.QuantumLedger
import Synora.Basic
import Synora.HopfDefs

/-!
# Headline theorems

Independent verification interface for the main theorems of Synora.
Every challenged proof lives strictly outside `Challenge.lean`'s imports.
-/

namespace Headline

open Matrix Synora Merismos Anamnesis Pege NormedSpace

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

/-- **Open-loop completeness & sharp memory price of feedback:**
1. With unrestricted memory on deterministic faces, open-loop equivalence coincides
   with both `FullFaceEquiv` and `Nonempty (Bisim U V)`.
2. Passive observation is strictly coarser than open-loop probing.
3. For every `k > 0`, there is a binary face pair indistinguishable under all open-loop
   protocols with `≤ k` states and all `1`-state protocols, yet separated both by a
   `2`-state closed-loop feedback protocol and by a `(k + 1)`-state open-loop protocol. -/
theorem open_loop_bisim_and_feedback_memory_gap :
    let OpenLoop : ∀ F : Face, ProtocolClass F :=
      fun _ _ P => ∀ m a b, P.update m a = P.update m b
    let MemoryAtMost : ∀ F : Face, Nat → ProtocolClass F :=
      fun _ k M _ => ∃ f : M → Fin k, ∀ x y, f x = f y → x = y
    (∀ (F : Face) (U V : FaceSystem F),
      (FaceEquiv (OpenLoop F) U V ↔ Nonempty (Bisim U V)) ∧
      (FaceEquiv (OpenLoop F) U V ↔ FullFaceEquiv U V)) ∧
    (∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FaceEquiv (OpenLoop F) U₁ U₂) ∧
    (∀ k : Nat, 0 < k →
      ∃ (U₁ U₂ : FaceSystem ⟨Bool, Bool⟩),
        FaceEquiv (fun M P => OpenLoop ⟨Bool, Bool⟩ M P ∧ MemoryAtMost ⟨Bool, Bool⟩ k M P) U₁ U₂ ∧
        FaceEquiv (MemoryAtMost ⟨Bool, Bool⟩ 1) U₁ U₂ ∧
        ¬ FaceEquiv (MemoryAtMost ⟨Bool, Bool⟩ 2) U₁ U₂ ∧
        ¬ FaceEquiv (fun M P => OpenLoop ⟨Bool, Bool⟩ M P ∧
            MemoryAtMost ⟨Bool, Bool⟩ (k + 1) M P) U₁ U₂) := by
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

/-- **Intrinsic Epistemic Bell Inequality & Cliff B Violation:**
1. Every monomial bulk exterior `(G, Y × B, ωY ⊗ ωB)` contracts coherence across `Tr_B`,
   pushes forward monomial twirling, and obeys `Real.log fF ≤ C_F + A_F + S_F` on `F`.
2. Under the rational `(3, 4, 5)` reflection `cliffRep`, `cliffState` obeys
   `C_F + A_F + S_F < Real.log 2` with `S_F = 0` and `A_F = 0`; any fixed-point-free
   monomial exterior whose boundary `Tr_B σ` is passively `FaceEquiv` to `cliffState`
   across the tomography face `⟨Matrix (Fin 2) (Fin 2) ℂ, ℂ⟩` necessarily pays strictly
   positive face asymmetry. -/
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
            vonNeumannEntropy (traceRightDensity σ)) := by
  sorry

/-- **Active vs. Passive `D₄ / Q₈ / H₈` Hopf Horizon:**
1. **All-`n` Local-Scrambled Blindness:** for every `n : ℕ`, there exists a diagonal
   local unitary `U = ⨂_{k < n} diag(1, φ_k)` conjugating the `n`-site Kac–Paljutkin
   `H₈` commutant identically onto the `D₄` / `Q₈` commutant.
2. **2-Site Aligned-Copy `SWAP` Separation:** on `n = 2` aligned copies, `swap2`
   commutes with both `D₄` and `Q₈` while failing to commute with `H₈`'s coproduct
   `Δ^{(2)}(z)`. -/
theorem hopf_all_n_local_gauge_and_swap_horizon :
    (∀ n : ℕ, ∃ (φ : Fin n → Fin 2 → ℂ),
      (∀ k b, φ k b * star (φ k b) = 1) ∧
      let U : Matrix (Bits n) (Bits n) ℂ := Matrix.diagonal fun a => ∏ k : Fin n, φ k (a k)
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ M : Matrix (Bits n) (Bits n) ℂ,
        (h8X n * M = M * h8X n ∧ h8Y n * M = M * h8Y n ∧ h8Z n * M = M * h8Z n) ↔
          (d4R n * (U * M * Uᴴ) = (U * M * Uᴴ) * d4R n ∧
            d4S n * (U * M * Uᴴ) = (U * M * Uᴴ) * d4S n)) ∧
    (∀ (n : ℕ) (M : Matrix (Bits n) (Bits n) ℂ),
      (d4R n * M = M * d4R n ∧ d4S n * M = M * d4S n) ↔
        (q8I n * M = M * q8I n ∧ q8J n * M = M * q8J n)) ∧
    (d4R 2 * swap2 = swap2 * d4R 2 ∧ d4S 2 * swap2 = swap2 * d4S 2) ∧
    (q8I 2 * swap2 = swap2 * q8I 2 ∧ q8J 2 * swap2 = swap2 * q8J 2) ∧
    h8Z 2 * swap2 ≠ swap2 * h8Z 2 := by
  sorry

end Headline
