module

public import Parallaxis.Endogenous
public import Parallaxis.RepairPrice
public import Parallaxis.RepairSystem
public import Synora.Basic

/-!
# Clock-Dilation Catalysis, Live Feedback Loops, and `recipSys` Face Definitions

Pure, proof-free definitions placing `Parallaxis.Endogenous`, `Parallaxis.RepairPrice`,
and `Parallaxis.TimeWarp` onto `Synora`'s interactive face `R₀(M) ⇌ F ⇌ U`:

1. `msysFace V` / `msysFaceSystem S W`: exposes vertex truth values `S.val W n v`
   at tick `n` across `F`, with restricted channel class `VertexSubsetProtocols`.
2. `feedbackLoopFace` / `assistedLoopSystem A outA B outB`: live endogenous mutual
   clocking loop `A ⇌ B` where `R₀` decides at each tick whether to supply an external
   catalyst tick (`q : Bool`) to `A` and observes `(vA outA, vB outB)`.
3. `delayChainSys k`: explicit `(k + 1)`-vertex single-clock delay chain whose output
   vertex `Fin.last k` turns `true` at base tick `k + 1`, giving sharp tick-supply price
   `k + 1` when coupled with `goedel1Sys`.
4. `asymTwist` & `asymCycleGraph`: concrete 5-cycle with two asymmetric twists (`0, 1`)
   separating synchronous failure (`D = 0`), single-phase repair (`D = 1`), and
   two-phase repair (`D = 4`) under `Parallaxis.RepairPrice`.
5. `recipFullSys` & `recipSkipSys`: `Parallaxis.recipSys` on `msysFace (Fin 3)` under
   two full clocks vs. skipping only tick `0` on the second clock.
-/

@[expose] public section

namespace Synora.ClockCatalysis

open Parallaxis Parallaxis.MSys Parallaxis.Repair Parallaxis.Repair.Cycle

/-- Interactive vertex-reading face for a modal system on vertex type `V`: at tick `n`,
`R₀` queries a vertex `v : V` and receives its truth value `S.val W n v`. -/
abbrev msysFace (V : Type) : Face := ⟨V, Bool⟩

/-- Protocol class restricting `R₀`'s vertex queries to a subset `U ⊆ V`. -/
def VertexSubsetProtocols {V : Type} (U : Set V) : ProtocolClass (msysFace V) :=
  fun _ P => ∀ m, P.query m ∈ U

/-- Exterior coalgebra on `msysFace V` exposing tick-by-tick vertex evaluations of `S`
under clock family `W`. -/
def msysFaceSystem {V E C : Type} [Fintype E] [DecidableEq V]
    (S : MSys V E C) (W : C → Clock) : FaceSystem (msysFace V) where
  State := ℕ
  init := 0
  step n v := (n + 1, S.val W n v)

/-- Constant-query (1-state passive) protocol reading vertex `v` at every tick. -/
def readVertex {V : Type} (v : V) : Protocol (msysFace V) Unit where
  init := ()
  query _ := v
  update _ _ := ()

/-- Interactive face for supplying external catalyst ticks to a live endogenous feedback
loop `A ⇌ B`: query `q : Bool` injects a catalyst tick into `A`'s clock (`vB outB || q`),
and the returned face shadow is `(vA outA, vB outB)`. -/
abbrev feedbackLoopFace : Face := ⟨Bool, Bool × Bool⟩

/-- Live mutually clocked feedback loop `A ⇌ B` with external catalyst supply on `A`:
`A` ticks whenever `B`'s output `vB outB` is `true` OR `R₀` supplies `q = true`, while
`B` is clocked purely endogenously by `vA outA`. -/
def assistedLoopSystem {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    FaceSystem feedbackLoopFace where
  State := (EA → Bool) × (EB → Bool)
  init := (fun _ => true, fun _ => true)
  step p q :=
    let vA := A.evalAt p.1
    let vB := B.evalAt p.2
    let p' :=
      (fun e => p.1 e && (!(vB outB || q) || (vA (A.tgt e) ^^ A.b e)),
       fun e => p.2 e && (!vA outA || (vB (B.tgt e) ^^ B.b e)))
    (p', (vA outA, vB outB))

/-- Number of external catalyst ticks (`query = true`) supplied by protocol `P` during
ticks `0, ..., N - 1`. -/
def ticksSupplied {M : Type} (P : Protocol feedbackLoopFace M)
    (U : FaceSystem feedbackLoopFace) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => (transcript P U n).1 = true).card

/-- Zero-tick protocol supplying no external ticks (`q = false` at every tick). -/
def silentSupplyProto : Protocol feedbackLoopFace Unit where
  init := ()
  query _ := false
  update _ _ := ()

/-- Finite-memory (`Fin (m + 1)`) protocol supplying exactly `m` catalyst ticks on
ticks `0, ..., m - 1` and then remaining silent (`false`) forever. -/
def pulseSupplyProto (m : ℕ) : Protocol feedbackLoopFace (Fin (m + 1)) where
  init := ⟨0, Nat.zero_lt_succ m⟩
  query i := decide (i.val < m)
  update i _ := ⟨min m (i.val + 1), Nat.lt_succ_of_le (Nat.min_le_left m _)⟩

/-- `(k + 1)`-stage single-clock delay chain: vertex `0` is `x₀ ↔ ¬□x₀` and vertex
`i + 1` is `x_{i+1} ↔ ¬□(¬xᵢ)`, so `valBase t (Fin.last k) = decide (k + 1 ≤ t)`. -/
def delayChainSys (k : ℕ) : MSys (Fin (k + 1)) (Fin (k + 1)) Unit where
  src e := e
  tgt e := ⟨e.val - 1, by omega⟩
  clk _ := ()
  a _ := true
  b e := decide (e.val ≠ 0)
  ν _ := false

/-- Live feedback loop pairing `delayChainSys k` (output `Fin.last k`) with `goedel1Sys`. -/
def delayLoopSys (k : ℕ) : FaceSystem feedbackLoopFace :=
  assistedLoopSystem (delayChainSys k) (Fin.last k) goedel1Sys ()

/-- Live feedback loop pairing two copies of `goedel1Sys`. -/
def goedelLoopSys : FaceSystem feedbackLoopFace :=
  assistedLoopSystem goedel1Sys () goedel1Sys ()

/-- Periodic 5-cycle twist word with asymmetric gaps (`1` and `4`): twists at `0` and `1`
modulo `5`. -/
def asymTwist (i : ℕ) : Prop := i % 5 = 0 ∨ i % 5 = 1

/-- Functional 5-cycle `Graph (Fin 5)` realizing `asymTwist`: edge `i → i + 1 mod 5`
has twist at `i ∈ {0, 1}`. -/
def asymCycleGraph : Graph (Fin 5) where
  next i := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
  ν _ := false
  a _ := false
  b i := decide (i.val = 0 ∨ i.val = 1)

/-- Channel assignment on `asymCycleGraph` placing the single surviving twist (`i = 0`,
corresponding to phase `true`) on the delayed channel `true` and all other edges on `false`. -/
def asymPhaseTrueChan (i : Fin 5) : Bool := decide (i.val = 0)

/-- Channel assignment on `asymCycleGraph` placing edge `1` alone (the single surviving
twist of phase `false`) on the delayed channel `true` and all other edges on `false`. -/
def asymPhaseFalseChan (i : Fin 5) : Bool := decide (i.val = 1)

/-- Explicit 2-clock channel assignment on `asymCycleGraph` for phase `b`. -/
def asymPhaseChan (b : Bool) : Fin 5 → Bool :=
  if b then asymPhaseTrueChan else asymPhaseFalseChan

/-- Clock that begins ticking at time `a` and ticks at every `n ≥ a`. -/
def delayFromClock (a : ℕ) : Clock := fun n => decide (a ≤ n)

/-- Two-clock schedule assigning `delayFromClock a` to channel `false` and
`delayFromClock d` to channel `true`. -/
def asymPhaseFalseClocks (a d : ℕ) : Bool → Clock :=
  pairClock (delayFromClock a) (delayFromClock d)

/-- The vertex-0 truth-value stream emitted by `asymCycleGraph.system c` under clock family `W`. -/
def vertex0Clock {C : Type} (c : Fin 5 → C) (W : C → Clock) : Clock :=
  fun n => (asymCycleGraph.system c).val W n 0

/-- Target vertex limit assignment of `asymCycleGraph` for `Parallaxis.Repair.Cycle.phase` `b`:
`true` keeps `{0, 2, 3, 4}` (`i ≠ 1`); `false` keeps `{1}` (`i = 1`). -/
def asymPhaseVal (b : Bool) (i : Fin 5) : Bool :=
  if b then decide (i.val ≠ 1) else decide (i.val = 1)

/-- Forwarding protocol on `feedbackLoopFace` that forwards available ticks from source
clock `clk` up to the first `m` ticks, then stops emitting `true` permanently. -/
def forwardCappedProto (clk : Clock) (m : ℕ) : Protocol feedbackLoopFace (ℕ × ℕ) where
  init := (0, 0)
  query s := clk s.1 && decide (s.2 < m)
  update s _ := (s.1 + 1, if clk s.1 && decide (s.2 < m) then s.2 + 1 else s.2)

/-- A protocol `P` on `feedbackLoopFace` draws from clock source `clk` if every
external tick it emits occurs at a time when `clk` ticks. -/
def DrawsFrom (clk : Clock) {M : Type} (P : Protocol feedbackLoopFace M)
    (U : FaceSystem feedbackLoopFace) : Prop :=
  ∀ n, (transcript P U n).1 = true → clk n = true

/-- A protocol permanently lifts a live feedback loop if its face shadow reaches and stays
at `(true, true)` from some tick `N₀` onward. -/
def LiftsPermanently {M : Type} (P : Protocol feedbackLoopFace M)
    (U : FaceSystem feedbackLoopFace) : Prop :=
  ∃ N₀, ∀ n, N₀ ≤ n → shadow P U n = (true, true)

/-- `asymCycleGraph` under a single shared synchronous clock (`fullClock` on both channels). -/
def asymCycleSyncSys : FaceSystem (msysFace (Fin 5)) :=
  msysFaceSystem (asymCycleGraph.system asymPhaseTrueChan) (pairClock fullClock fullClock)

/-- `asymCycleGraph` under the `D = 1` dilated 2-clock pair `(fullClock, skipClock {0})`. -/
def asymCycleDilatedSys : FaceSystem (msysFace (Fin 5)) :=
  msysFaceSystem (asymCycleGraph.system asymPhaseTrueChan)
    (pairClock fullClock (skipClock {0}))

/-- `Parallaxis.recipSys` on `msysFace (Fin 3)` driven by two full clocks. -/
def recipFullSys : FaceSystem (msysFace (Fin 3)) :=
  msysFaceSystem recipSys (pairClock fullClock fullClock)

/-- `Parallaxis.recipSys` on `msysFace (Fin 3)` driven by `(fullClock, skipClock {0})`. -/
def recipSkipSys : FaceSystem (msysFace (Fin 3)) :=
  msysFaceSystem recipSys (pairClock fullClock (skipClock {0}))

end Synora.ClockCatalysis
