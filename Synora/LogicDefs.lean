module

public import Synora.Basic

/-!
# Definitions for Logical Friedman `A`-Translation Face

Pure definitions (no proofs) for propositional intuitionistic (`IProv`) and classical
(`CProv`) natural deduction, Friedman's `A`-translation (`friedman`), drag-recoverability
(`DragRecoverable`), and the native `Synora.FaceSystem` embedding `logicFace` / `logicFaceSystem`.
Used by `comparator/Challenge.lean` and `Synora/AdjointRecovery.lean`.
-/

@[expose] public section

namespace Synora
namespace AdjointRecovery

/-- Propositional formulas over atoms `Nat`. -/
inductive Form where
  | atom (n : Nat)
  | bot
  | and (φ ψ : Form)
  | or (φ ψ : Form)
  | imp (φ ψ : Form)
  deriving DecidableEq, Repr

/-- Negation `¬φ := φ → ⊥`. -/
def Form.neg (φ : Form) : Form := .imp φ .bot

/-- Excluded middle at atom `0`: `p₀ ∨ ¬p₀`. -/
def lem0 : Form := .or (.atom 0) (.neg (.atom 0))

/-- Intuitionistic natural deduction (`IPC`). -/
inductive IProv : List Form → Form → Prop where
  | hyp {Γ φ} : φ ∈ Γ → IProv Γ φ
  | exfalso {Γ φ} : IProv Γ .bot → IProv Γ φ
  | andI {Γ φ ψ} : IProv Γ φ → IProv Γ ψ → IProv Γ (.and φ ψ)
  | andE1 {Γ φ ψ} : IProv Γ (.and φ ψ) → IProv Γ φ
  | andE2 {Γ φ ψ} : IProv Γ (.and φ ψ) → IProv Γ ψ
  | orI1 {Γ φ ψ} : IProv Γ φ → IProv Γ (.or φ ψ)
  | orI2 {Γ φ ψ} : IProv Γ ψ → IProv Γ (.or φ ψ)
  | orE {Γ φ ψ χ} : IProv Γ (.or φ ψ) → IProv (φ :: Γ) χ → IProv (ψ :: Γ) χ → IProv Γ χ
  | impI {Γ φ ψ} : IProv (φ :: Γ) ψ → IProv Γ (.imp φ ψ)
  | impE {Γ φ ψ} : IProv Γ (.imp φ ψ) → IProv Γ φ → IProv Γ ψ

/-- Classical natural deduction (`CPC`), extending `IPC` by double-negation elimination. -/
inductive CProv : List Form → Form → Prop where
  | hyp {Γ φ} : φ ∈ Γ → CProv Γ φ
  | exfalso {Γ φ} : CProv Γ .bot → CProv Γ φ
  | andI {Γ φ ψ} : CProv Γ φ → CProv Γ ψ → CProv Γ (.and φ ψ)
  | andE1 {Γ φ ψ} : CProv Γ (.and φ ψ) → CProv Γ φ
  | andE2 {Γ φ ψ} : CProv Γ (.and φ ψ) → CProv Γ ψ
  | orI1 {Γ φ ψ} : CProv Γ φ → CProv Γ (.or φ ψ)
  | orI2 {Γ φ ψ} : CProv Γ ψ → CProv Γ (.or φ ψ)
  | orE {Γ φ ψ χ} : CProv Γ (.or φ ψ) → CProv (φ :: Γ) χ → CProv (ψ :: Γ) χ → CProv Γ χ
  | impI {Γ φ ψ} : CProv (φ :: Γ) ψ → CProv Γ (.imp φ ψ)
  | impE {Γ φ ψ} : CProv Γ (.imp φ ψ) → CProv Γ φ → CProv Γ ψ
  | dne {Γ φ} : CProv Γ (.imp (.imp (.imp φ .bot) .bot) φ)

/-- **Friedman–Gödel–Gentzen `A`-translation** (`φ ↦ φ^A`):
substitutes drag payload `A` for `⊥` and wraps atoms and disjunctions in the continuation
monad `El_A(X) := (X → A) → A`. -/
def friedman (A : Form) : Form → Form
  | .atom n => .imp (.imp (.atom n) A) A
  | .bot => A
  | .and φ ψ => .and (friedman A φ) (friedman A ψ)
  | .or φ ψ => .imp (.imp (.or (friedman A φ) (friedman A ψ)) A) A
  | .imp φ ψ => .imp (friedman A φ) (friedman A ψ)

/-- A formula `φ` is **Friedman drag-recoverable** if some drag payload `A` admits a
constructive retraction `friedman A φ → φ`. -/
def DragRecoverable (φ : Form) : Prop :=
  ∃ A : Form, IProv [] (.imp (friedman A φ) φ)

/-- Logical query face: `R₀` queries a formula `φ : Form` and receives its provability bit. -/
abbrev logicFace : Face := ⟨Form, Bool⟩

/-- Native `FaceSystem` exposing provability of formulas in a proof predicate `Prov`. -/
noncomputable def logicFaceSystem (Prov : Form → Prop) : FaceSystem logicFace where
  State := Unit
  init := ()
  step _ φ := ((), @decide (Prov φ) (Classical.propDecidable _))

/-- Protocols restricted to the Friedman drag-recoverable fragment (`DragRecoverable`). -/
def DragRecoverableProtocols : ProtocolClass logicFace :=
  fun _ P => ∀ m, DragRecoverable (P.query m)

end AdjointRecovery
end Synora
