import Synora.Basic
import Synora.Face

/-!
# Headline proofs

Proofs of the headline theorems from the `Synora` library.
-/

namespace Headline

open Synora

theorem face_bisimulation_sound_and_passive_separation :
    (∀ (F : Face) (U₁ U₂ : FaceSystem F), Nonempty (Bisim U₁ U₂) → FullFaceEquiv U₁ U₂) ∧
    (∀ (F : Face) (C₁ C₂ : ProtocolClass F) (U₁ U₂ : FaceSystem F),
      (∀ M P, C₁ M P → C₂ M P) → FaceEquiv C₂ U₁ U₂ → FaceEquiv C₁ U₁ U₂) ∧
    (∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FullFaceEquiv U₁ U₂) :=
  ⟨fun _ _ _ ⟨B⟩ => faceEquiv_of_bisim B,
    fun _ _ _ _ _ hsub h => faceEquiv_of_sub hsub h,
    passive_strictly_coarser_than_active⟩

end Headline
