module

public import Pege.ChoiceCatalysis
public import Pege.ChoiceImmune
public import Synora.Basic

/-!
# Coprime-Modulus Catalysis Face Definitions

Pure, proof-free definitions placing `Pege.ChoiceCatalysis` and `Pege.ChoiceImmune`
onto a single interactive face `modulusFace` (`R₀(M) ⇌ F ⇌ U`), together with the
three exterior witnesses separating marginal resolution probing from joint/incremental
coprime catalysis:

1. `sl23ChoiceSys`: order-192 `(SL(2,3) × C₁₆)/⟨(-I, 8)⟩` (`Pege.Central.chi`),
   realizing `3, 4 → 6` (`catalyzedCost 4 3 = 2 < 4`);
2. `immuneChoiceSys`: order-192 `GL23Pullback` (`Pege.Immune.gl23Chi4`),
   an immune vacuum matching `sl23ChoiceSys` at modulus `4` (`(4, 2)`) with zero
   coprime catalysis anywhere;
3. `decoupledChoiceSys`: direct product `GL23Pullback × C₃` with product character
   `decoupledChar`, matching `sl23ChoiceSys` on *both* marginal moduli `{3, 4}`
   (`(3, 3)` and `(4, 2)`) while failing to catalyze at the joint modulus `12`
   (`(12, 6)` vs. `(6, 6)`).
-/

@[expose] public section

namespace Synora.CoprimeCatalysis

open Pege Pege.Central Pege.Immune

/-- Interactive face for probing symmetric-choice resolution floors and algebraic
indices: `R₀` queries a resolution modulus `q : ℕ` and receives the face shadow
`(floor χ q, indexGcd χ q)`. -/
def modulusFace : Face := ⟨ℕ, ℕ × ℕ⟩

/-- Protocol class restricting `R₀`'s queries to a subset `S ⊆ ℕ` of resolution moduli. -/
def ModulusSubsetProtocols (S : Set ℕ) : ProtocolClass modulusFace :=
  fun _ P => ∀ m, P.query m ∈ S

/-- Exterior coalgebra on `modulusFace` attached to a finite group `Γ` and character `χ`. -/
noncomputable def choiceFaceSystem {Γ M : Type*} [Group Γ] [CommGroup M] [Finite Γ]
    (χ : Γ →* M) : FaceSystem modulusFace where
  State := Unit
  init := ()
  step _ q := ((), (Pege.floor χ q, Pege.indexGcd χ q))

/-- Uncoupled product group `GL23Pullback × C₃` carrying the same order-4 surplus as
`GL23Pullback` together with an independent order-3 cyclic factor. -/
abbrev DecoupledGroup := GL23Pullback × Multiplicative (ZMod 3)

/-- Product character `(g, c) ↦ (gl23Chi4 g, c)` on `GL23Pullback × C₃`. -/
def decoupledChar :
    DecoupledGroup →* Multiplicative (ZMod 4) × Multiplicative (ZMod 3) :=
  gl23Chi4.prodMap (MonoidHom.id (Multiplicative (ZMod 3)))

/-- Order-192 catalyzable exterior `SL(2,3) ∘ C₁₆` on `modulusFace`. -/
noncomputable def sl23ChoiceSys : FaceSystem modulusFace :=
  choiceFaceSystem Pege.Central.chi

/-- Order-192 immune-vacuum twin `GL23Pullback` on `modulusFace`. -/
noncomputable def immuneChoiceSys : FaceSystem modulusFace :=
  choiceFaceSystem Pege.Immune.gl23Chi4

/-- Decoupled `GL23Pullback × C₃` control exterior on `modulusFace`. -/
noncomputable def decoupledChoiceSys : FaceSystem modulusFace :=
  choiceFaceSystem decoupledChar

/-- Constant-query (1-state passive) protocol probing a single modulus `q`. -/
def probeModulus (q : ℕ) : Protocol modulusFace Unit where
  init := ()
  query _ := q
  update _ _ := ()

end Synora.CoprimeCatalysis
