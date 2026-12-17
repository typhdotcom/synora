module

public import Synora.Basic

/-!
# Face Equivalence, Bisimulation Soundness, and Passive-vs-Active Separation

Foundational theorems for the single interactive face object `R₀(M) ⇌ F ⇌ U`:
equivalence-relation laws (`faceEquiv_refl`, `faceEquiv_symm`, `faceEquiv_trans`),
protocol-restriction monotonicity (`faceEquiv_of_sub`), bisimulation soundness
(`faceEquiv_of_bisim`), and the explicit 1-bit separation between passive
observation and participatory probing (`passive_strictly_coarser_than_active`).
-/

@[expose] public section

namespace Synora

theorem faceEquiv_refl {F : Face} (C : ProtocolClass F) (U : FaceSystem F) :
    FaceEquiv C U U :=
  fun _ _ _ _ => rfl

theorem faceEquiv_symm {F : Face} {C : ProtocolClass F} {U₁ U₂ : FaceSystem F}
    (h : FaceEquiv C U₁ U₂) : FaceEquiv C U₂ U₁ :=
  fun M P hP n => (h M P hP n).symm

theorem faceEquiv_trans {F : Face} {C : ProtocolClass F} {U₁ U₂ U₃ : FaceSystem F}
    (h₁₂ : FaceEquiv C U₁ U₂) (h₂₃ : FaceEquiv C U₂ U₃) : FaceEquiv C U₁ U₃ :=
  fun M P hP n => (h₁₂ M P hP n).trans (h₂₃ M P hP n)

/-- Protocol-restriction monotonicity: equivalence under a richer protocol class
implies equivalence under any weaker class. -/
theorem faceEquiv_of_sub {F : Face} {C₁ C₂ : ProtocolClass F}
    (hsub : ∀ M P, C₁ M P → C₂ M P) {U₁ U₂ : FaceSystem F}
    (h : FaceEquiv C₂ U₁ U₂) : FaceEquiv C₁ U₁ U₂ :=
  fun M P hP n => h M P (hsub M P hP) n

theorem passive_sub_all (F : Face) :
    ∀ M P, PassiveProtocols F M P → AllProtocols F M P :=
  fun _ _ _ => trivial

theorem Bisim.run_rel {F : Face} {U₁ U₂ : FaceSystem F} (B : Bisim U₁ U₂)
    {M : Type} (P : Protocol F M) :
    ∀ n, (run P U₁ n).1 = (run P U₂ n).1 ∧ B.rel (run P U₁ n).2 (run P U₂ n).2
  | 0 => ⟨rfl, B.init_rel⟩
  | n + 1 => by
    obtain ⟨hm, hr⟩ := B.run_rel P n
    simp only [run, hm]
    exact ⟨congrArg (P.update (run P U₂ n).1) (B.shadow_eq hr (P.query (run P U₂ n).1)),
      B.step_rel hr (P.query (run P U₂ n).1)⟩

/-- **Bisimulation Soundness:** any bulk bisimulation induces full operational
equivalence across `F` under all adaptive protocols with arbitrary memory `M`. -/
theorem faceEquiv_of_bisim {F : Face} {U₁ U₂ : FaceSystem F} (B : Bisim U₁ U₂) :
    FullFaceEquiv U₁ U₂ := by
  intro M P _ n
  obtain ⟨hm, hr⟩ := B.run_rel P n
  simp only [transcript, hm]
  exact Prod.ext rfl (B.shadow_eq hr (P.query (run P U₂ n).1))

/-! ### Passive vs. Participatory Separation Witness -/

/-- The minimal binary query/shadow face. -/
abbrev bitFace : Face := ⟨Bool, Bool⟩

/-- Exterior 1: emits `false` on tick 0, then remembers the tick-0 query and
returns `true` on tick 1 only if the tick-1 query differs from the tick-0 query. -/
def passiveSunadaLeft : FaceSystem bitFace where
  State := Option Bool
  init := none
  step
    | none, q => (some q, false)
    | some q₀, q => (some q₀, q != q₀)

/-- Exterior 2: always emits `false` (an inert bare face). -/
def passiveSunadaRight : FaceSystem bitFace where
  State := Unit
  init := ()
  step _ _ := ((), false)

private theorem passiveSunadaLeft_run_passive {M : Type} (P : Protocol bitFace M)
    (hP : PassiveProtocols bitFace M P) :
    ∀ n, (n = 0 ∧ (run P passiveSunadaLeft n).2 = none) ∨
      (run P passiveSunadaLeft n).2 = some (P.query P.init)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := passiveSunadaLeft_run_passive P hP n
    have hq : P.query (run P passiveSunadaLeft n).1 = P.query P.init :=
      hP (run P passiveSunadaLeft n).1 P.init
    rcases ih with ⟨_, hs⟩ | hs
    · right
      dsimp only [run]
      rw [hs, hq]
      rfl
    · right
      dsimp only [run]
      rw [hs]
      rfl

/-- Under every passive (constant-query) protocol, `passiveSunadaLeft` and the
inert bare face `passiveSunadaRight` produce identical transcripts at all ticks. -/
theorem passiveSunada_passive_equiv :
    FaceEquiv (PassiveProtocols bitFace) passiveSunadaLeft passiveSunadaRight := by
  intro M P hP n
  have hq : P.query (run P passiveSunadaLeft n).1 = P.query P.init := hP _ _
  have hq' : P.query (run P passiveSunadaRight n).1 = P.query P.init := hP _ _
  dsimp only [transcript]
  rw [hq, hq']
  rcases passiveSunadaLeft_run_passive P hP n with ⟨_, hs⟩ | hs
  · rw [hs]
    rfl
  · rw [hs]
    change (P.query P.init, (P.query P.init != P.query P.init)) = (P.query P.init, false)
    cases P.query P.init <;> rfl

/-- A 1-bit adaptive protocol (`M = Bool`) that flips its query after tick 0. -/
def flipQueryProtocol : Protocol bitFace Bool where
  init := false
  query m := m
  update _ _ := true

/-- Participatory probing with 1 bit of internal memory separates the passive
Sunada pair on tick 1. -/
theorem passiveSunada_not_full_equiv :
    ¬ FullFaceEquiv passiveSunadaLeft passiveSunadaRight := by
  intro h
  have h1 := h Bool flipQueryProtocol trivial 1
  simp [transcript, run, flipQueryProtocol, passiveSunadaLeft, passiveSunadaRight] at h1

/-- **Passive observation is strictly coarser than participatory probing:**
there exist exteriors indistinguishable under every passive protocol yet
separated by a 1-bit adaptive protocol. -/
theorem passive_strictly_coarser_than_active :
    ∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FullFaceEquiv U₁ U₂ :=
  ⟨bitFace, passiveSunadaLeft, passiveSunadaRight,
    passiveSunada_passive_equiv, passiveSunada_not_full_equiv⟩

end Synora
