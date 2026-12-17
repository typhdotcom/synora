import Synora.Basic

/-!
# Headline theorems

Independent verification interface for the main theorems of Synora.
-/

namespace Headline

open Synora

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

end Headline
