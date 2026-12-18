module

/-!
# Interactive Face Definitions

Core definitions of the single starting object `R₀(M) ⇌ F ⇌ U`:
the face `Face`, exterior coalgebras `FaceSystem`, adaptive local protocols
`Protocol`, coupled trajectories `run` / `transcript`, protocol strata
`ProtocolClass`, operational equivalence `FaceEquiv`, and face bisimulations
`Bisim`.
-/

@[expose] public section

namespace Synora

/-- An interaction boundary `F` consisting of local queries `Q` emitted by `R₀`
and face shadows `A` returned from the exterior. -/
structure Face where
  Q : Type
  A : Type

/-- An exterior universe coupled to `R₀` strictly through the face `F`. -/
structure FaceSystem (F : Face) where
  State : Type
  init : State
  step : State → F.Q → State × F.A

/-- A local observer strategy holding internal reference memory `M`. -/
structure Protocol (F : Face) (M : Type) where
  init : M
  query : M → F.Q
  update : M → F.A → M

/-- Coupled state `(m, s)` after `n` interactive ticks across `F`. -/
def run {F : Face} {M : Type} (P : Protocol F M) (U : FaceSystem F) : Nat → M × U.State
  | 0 => (P.init, U.init)
  | n + 1 =>
    let (m, s) := run P U n
    let (s', a) := U.step s (P.query m)
    (P.update m a, s')

/-- The `(query, shadow)` pair observed across `F` at tick `n`. -/
def transcript {F : Face} {M : Type} (P : Protocol F M) (U : FaceSystem F) (n : Nat) : F.Q × F.A :=
  let (m, s) := run P U n
  let q := P.query m
  (q, (U.step s q).2)

/-- The face shadow returned at tick `n`. -/
def shadow {F : Face} {M : Type} (P : Protocol F M) (U : FaceSystem F) (n : Nat) : F.A :=
  (transcript P U n).2

/-- A class of admissible local protocols over `F`. -/
abbrev ProtocolClass (F : Face) := ∀ M : Type, Protocol F M → Prop

/-- All adaptive local protocols with arbitrary internal memory. -/
def AllProtocols (F : Face) : ProtocolClass F := fun _ _ => True

/-- Passive protocols: the observer's query never adapts to returned face shadows
(its query is constant across all memory states). -/
def PassiveProtocols (F : Face) : ProtocolClass F :=
  fun _ P => ∀ m₁ m₂, P.query m₁ = P.query m₂

/-- Operational behavioral indistinguishability across `F` relative to protocol
class `C`: every admissible protocol produces the identical face transcript. -/
def FaceEquiv {F : Face} (C : ProtocolClass F) (U₁ U₂ : FaceSystem F) : Prop :=
  ∀ (M : Type) (P : Protocol F M), C M P → ∀ n, transcript P U₁ n = transcript P U₂ n

/-- Full operational equivalence across all adaptive local protocols (`U₁ ≡_F U₂`). -/
abbrev FullFaceEquiv {F : Face} (U₁ U₂ : FaceSystem F) : Prop :=
  FaceEquiv (AllProtocols F) U₁ U₂

/-- A face bisimulation between two exterior universes: a bulk relation
preserving initial states, face shadows, and transitions for every query `q`. -/
structure Bisim {F : Face} (U₁ U₂ : FaceSystem F) where
  rel : U₁.State → U₂.State → Prop
  init_rel : rel U₁.init U₂.init
  shadow_eq : ∀ {s₁ s₂}, rel s₁ s₂ → ∀ q, (U₁.step s₁ q).2 = (U₂.step s₂ q).2
  step_rel : ∀ {s₁ s₂}, rel s₁ s₂ → ∀ q, rel (U₁.step s₁ q).1 (U₂.step s₂ q).1

/-- A unified adjoint-recovery system over an interactive face `F` and protocol class `C`:
- `S`: source exteriors;
- `O`: observable face data faithfully classifying `FaceEquiv C` (`faithful`);
- `recover : O → S`: canonical recovery map;
- `Commutes : O → Prop`: intrinsic commutation predicate equivalent to face reproduction
  (`commutes_iff_reproduces : ∀ d, Commutes d ↔ obs (recover d) = d`). -/
structure RecoverySystem (F : Face) (C : ProtocolClass F) where
  S : Type
  O : Type
  sys : S → FaceSystem F
  obs : S → O
  faithful : ∀ x₁ x₂ : S, FaceEquiv C (sys x₁) (sys x₂) ↔ obs x₁ = obs x₂
  recover : O → S
  Commutes : O → Prop
  commutes_iff_reproduces : ∀ d : O, Commutes d ↔ obs (recover d) = d

/-- Non-constancy of a recovery system on its reproducible (commuting) locus:
at least two commuting data recover strictly distinct sources. -/
def RecoverySystem.NonConstant {F : Face} {C : ProtocolClass F} (R : RecoverySystem F C) : Prop :=
  ∃ x₁ x₂ : R.S, R.Commutes (R.obs x₁) ∧ R.Commutes (R.obs x₂) ∧
    R.recover (R.obs x₁) ≠ R.recover (R.obs x₂)

end Synora
