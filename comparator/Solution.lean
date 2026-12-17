import Synora

/-!
# Headline proofs

Proofs of the headline theorems from the `Synora` library.
-/

namespace Headline

open Matrix Synora Merismos Anamnesis Pege NormedSpace

theorem face_bisimulation_sound_and_passive_separation :
    (∀ (F : Face) (U₁ U₂ : FaceSystem F), Nonempty (Bisim U₁ U₂) → FullFaceEquiv U₁ U₂) ∧
    (∀ (F : Face) (C₁ C₂ : ProtocolClass F) (U₁ U₂ : FaceSystem F),
      (∀ M P, C₁ M P → C₂ M P) → FaceEquiv C₂ U₁ U₂ → FaceEquiv C₁ U₁ U₂) ∧
    (∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FullFaceEquiv U₁ U₂) :=
  ⟨fun _ _ _ ⟨B⟩ => faceEquiv_of_bisim B,
    fun _ _ _ _ _ hsub h => faceEquiv_of_sub hsub h,
    passive_strictly_coarser_than_active⟩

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
  refine ⟨fun _ _ _ => ⟨Feedback.open_iff_bisim, Feedback.open_iff_full⟩,
    Feedback.passive_strictly_coarser_than_openLoop, fun k hk => ?_⟩
  obtain ⟨hbound, hfb⟩ := Feedback.feedback_beats_bounded_openLoop k hk
  refine ⟨Feedback.deadline k true, Feedback.deadline k false, hbound, ?_, hfb, ?_⟩
  · intro M P ⟨f, hfinj⟩ t
    have : Subsingleton M := ⟨fun x y => hfinj x y (Subsingleton.elim (f x) (f y))⟩
    exact Feedback.one_state_fails P k hk t
  · intro hopen
    exact Feedback.clock_wins k
      (hopen (Fin (k + 1)) (Feedback.clock (Feedback.word k) k)
        ⟨fun _ _ _ => rfl, ⟨id, fun _ _ h => h⟩⟩ k)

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
  intro F sys
  refine ⟨evolution_invariant_iff, ?_⟩
  constructor
  · intro hinv ρ₁ ρ₂ hagree
    have hinv' := evolution_invariant_commutant_iff.mp hinv
    have htr_conj : ∀ (U M O : Matrix n n ℂ),
        ((U * M * Uᴴ) * O).trace = (M * (Uᴴ * O * U)).trace := fun U M O => by
      rw [Matrix.mul_assoc (U * M), Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    have hstep_mem : ∀ (W : {W : Matrix.unitaryGroup n ℂ // (W : Matrix n n ℂ) ∈ commutant D})
        (t : ℝ) (O : Matrix n n ℂ), O ∈ commutant D →
        (exp (-(t • (Complex.I • H))) * (W.1 : Matrix n n ℂ))ᴴ * O *
          (exp (-(t • (Complex.I • H))) * (W.1 : Matrix n n ℂ)) ∈ commutant D := by
      intro W t O hO
      have hstar : (exp (-(t • (Complex.I • H))))ᴴ = exp (t • (Complex.I • H)) :=
        unitaryFlow_conjTranspose H hH t
      rw [conjTranspose_mul, hstar]
      have hre : (W.1 : Matrix n n ℂ)ᴴ * exp (t • (Complex.I • H)) * O *
          (exp (-(t • (Complex.I • H))) * (W.1 : Matrix n n ℂ)) =
          (W.1 : Matrix n n ℂ)ᴴ *
            (exp (t • (Complex.I • H)) * O * exp (-(t • (Complex.I • H)))) *
            (W.1 : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
      rw [hre]
      exact mul_mem (mul_mem (star_mem W.2) (hinv' t O hO)) W.2
    refine faceEquiv_of_bisim
      { rel := fun M₁ M₂ => ∀ O ∈ commutant D, (M₁ * O).trace = (M₂ * O).trace
        init_rel := hagree
        shadow_eq := fun hr ⟨W, t, O⟩ => by
          dsimp only [sys]
          rw [htr_conj, htr_conj]
          exact hr _ (hstep_mem W t O.1 O.2)
        step_rel := fun hr ⟨W, t, _⟩ O hO => by
          dsimp only [sys]
          rw [htr_conj, htr_conj]
          exact hr _ (hstep_mem W t O hO) }
  · intro hblind
    by_contra hmove
    obtain ⟨ρ₁, ρ₂, t, O, hO, hagree, hsep⟩ :=
      exists_tick0_read_of_not_evolution_invariant hH hmove
    let qF : F.Q := ⟨⟨1, one_mem _⟩, t, ⟨O, hO⟩⟩
    let PF : Protocol F Unit := ⟨(), fun _ => qF, fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hblind ρ₁ ρ₂ hagree Unit PF trivial 0)
    dsimp only [transcript, run, sys, PF, qF] at h0
    apply hsep
    dsimp only [shadow, transcript, run, quantumFaceSystem]
    rw [conjDensity_val, conjDensity_val]
    exact h0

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
  refine ⟨fun ωY hωY ωB hωB ρ T hT hρ _ hf =>
      monomial_face_epistemic_bell ωY hωY ωB hωB ρ T hT hρ hf, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := nonmonomial_face_violates_epistemic_bell
  refine ⟨h1, h2, h3, h4, fun ωY hωY hf σ heq =>
    (monomial_asymmetry_gap_of_faceEquiv ωY hωY hf σ heq).1⟩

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
  refine ⟨fun n => ⟨fun k b => sitePhase k.val b, fun k b => sitePhase_mul_star k.val b,
      localGaugeMat_conjTranspose_mul n, localGaugeMat_mul_conjTranspose n, fun M =>
        (hopf_localUnitary_commutant_eq n M).trans comm_d4_iff.symm⟩,
    fun n M => comm_d4_iff.trans comm_q8_iff.symm,
    comm_d4_iff.mpr swap2_mem_d4CommAlg,
    comm_q8_iff.mpr swap2_mem_d4CommAlg,
    swap2_not_comm_h8⟩

end Headline
