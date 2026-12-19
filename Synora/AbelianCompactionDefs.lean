module

public import Parallaxis.RepairRing
public import Pege.ChoiceCycleFloor
public import Pege.ChoiceHall
public import Synora.Basic
public import Synora.ClockCatalysisDefs
public import Synora.CoprimeCatalysisDefs

/-!
# Exact Abelian Compaction Definitions (`Synora.AbelianCompactionDefs`)

Pure, proof-free definitions placing multi-room causal-clock cycles
(`Parallaxis.Repair`, `Parallaxis.RepairPrice`, `Parallaxis.RepairRing`),
cyclic Bockstein gerbes (`Pege.ChoiceCycle`, `Pege.ChoiceCycleFloor`,
`Meno.orbitFloor`), and spatial/temporal cycle compaction onto `Synora`'s
interactive Face `R₀(M) ⇌ F ⇌ U`:

1. `cycleCompactionFace := ⟨ℕ, Option ℕ⟩`: `R₀` queries a candidate folding
   period / cover degree `k : ℕ` and receives `none` if no `k`-periodic
   realization (resp. index-`k` Bockstein-splitting subgroup) exists, or
   `some c` giving the exact minimum broken-equation cost (resp. gerbe
   splitting defect).
2. `causalCycleSystem N hol`: multi-room causal-clock cycle exterior defined
   purely from `Parallaxis.Repair.Cycle` (`CycleRealizable` and `cost`).
3. `bocksteinGerbeSystem N hol`: 1-room compacted exterior defined purely
   from the cyclic group `C_N = Multiplicative (ZMod N)` acting on
   `Pege.cycle N` and its mod-2 winding cohomology class `unitWindingClass`.
4. `liftCycleGraph G r` & `foldedCycleSystem G c W r`: dynamic `r`-fold
   spatial covering of a `k`-room causal-clock cycle `G : Graph (Fin k)` on
   `msysFace (Fin (r * k))`.
5. `limitProvFace V` & `limitProvSystem`: limit-and-base-provability face for
   2-clock temporal compaction (`Parallaxis.Repair.Graph.compressed`).
-/

@[expose] public section

namespace Synora.AbelianCompaction

open Parallaxis Parallaxis.Repair Parallaxis.Repair.Cycle
open Pege Synora.ClockCatalysis

/-- Interactive compaction face probing candidate folding periods / covering
degrees `k : ℕ` and returning `none` when inadmissible or `some c` for the
exact optimal broken-equation / gerbe-splitting defect. -/
abbrev cycleCompactionFace : Face := ⟨ℕ, Option ℕ⟩

/-- Constant-query (1-state passive) protocol probing a single period `k : ℕ`
on `cycleCompactionFace`. -/
def probePeriod (k : ℕ) : Protocol cycleCompactionFace Unit where
  init := ()
  query _ := k
  update _ _ := ()

/-- A `k`-periodic causal-clock realization of total twist parity `hol` on an
`N`-room cycle (defined purely in `Parallaxis.Repair.Cycle`). Note that
`CycleRealizable N true k` is definitionally `OddBlock N k`. -/
def CycleRealizable (N : ℕ) (hol : Bool) (k : ℕ) : Prop :=
  ∃ r t w, N = r * k ∧ Repeats t k ∧ Repeats w k ∧ Fair w ∧
    count t N % 2 = hol.toNat

/-- Exact optimal broken-equation cost over all fair `k`-periodic causal-clock
realizations of an `N`-room cycle with total twist parity `hol` (`none` if no
`k`-periodic realization exists). -/
noncomputable def causalCycleShadow (N : ℕ) (hol : Bool) (k : ℕ) : Option ℕ := by
  classical
  exact if CycleRealizable N hol k then
    some (sInf {c | ∃ r t w, N = r * k ∧ Repeats t k ∧ Repeats w k ∧ Fair w ∧
      count t N % 2 = hol.toNat ∧ cost t w N = c})
  else none

/-- Multi-room causal-clock cycle exterior on `cycleCompactionFace`, defined
strictly from `Parallaxis.Repair.Cycle`. -/
noncomputable def causalCycleSystem (N : ℕ) (hol : Bool) : FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), causalCycleShadow N hol k)

/-- Unit winding 1-cochain on the `N`-cycle (`1` on edge `0`, `0` elsewhere).
For all `N ≥ 2` it represents the exact same cohomology class as `Pege.winding N`,
and for `N = 1` it remains a nonzero class in `(Pege.cycle 1).Obs 2`. -/
def unitWinding (N : ℕ) [NeZero N] (e : ZMod N) : ℤ :=
  if e = 0 then 1 else 0

/-- Target mod-2 cohomology class in `(Pege.cycle N).Obs 2` attached to holonomy
bit `hol : Bool`: `0` for even parity and `[unitWinding N]` for odd parity. -/
def bocksteinClass (N : ℕ) [NeZero N] (hol : Bool) : (Pege.cycle N).Obs 2 :=
  if hol then (Pege.cycle N).classOf 2 (unitWinding N) else (Pege.cycle N).obs 2 0

/-- Existence of an index-`k` subgroup `H ≤ C_N` fixing a mod-2 cochain
representative of `bocksteinClass N hol` (pure `Pege.ChoiceOrbit` /
cyclic-gerbe splitting condition). -/
def BocksteinSplitsAt (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) : Prop :=
  ∃ H : Subgroup (Multiplicative (ZMod N)),
    H.index = k ∧
    ∃ s : Pege.States (ZMod N) 2,
      (Pege.cycle N).obs 2 s = bocksteinClass N hol ∧
      ∀ h ∈ H, h • s = s

/-- Exact splitting-cover defect on `cycleCompactionFace` computed purely from
the cyclic Bockstein cohomology class `bocksteinClass N hol` and subgroups of
`C_N = Multiplicative (ZMod N)`. -/
noncomputable def bocksteinGerbeShadow (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) : Option ℕ := by
  classical
  exact if BocksteinSplitsAt N hol k then
    some (sInf {d | ∃ H : Subgroup (Multiplicative (ZMod N)),
      H.index = k ∧
      (∃ s : Pege.States (ZMod N) 2,
        (Pege.cycle N).obs 2 s = bocksteinClass N hol ∧ ∀ h ∈ H, h • s = s) ∧
      d = if bocksteinClass N hol = (Pege.cycle N).obs 2 0 then 0 else Nat.card H})
  else none

/-- Compaction functor `K` sending `(N, hol)` to a 1-room synchronous exterior
carrying the cyclic Bockstein gerbe `bocksteinClass N hol` over `C_N`. -/
noncomputable def bocksteinGerbeSystem (N : ℕ) [NeZero N] (hol : Bool) :
    FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), bocksteinGerbeShadow N hol k)

/-- Explicit `N`-room `Graph (Fin N)` carrying a `k`-periodic pulse twist word
(one twist per period `k`, at `i % k = 0`). -/
def pulseCycleGraph (N k : ℕ) [NeZero N] : Graph (Fin N) where
  next i := i + 1
  ν _ := false
  a _ := false
  b i := decide (i.val % k = 0)

/-- Projection `Fin (r * k) → Fin k` folding an `r`-fold spatial cover onto its
`k`-room base cycle. -/
def foldIdx (k r : ℕ) [NeZero k] (i : Fin (r * k)) : Fin k :=
  Fin.ofNat k i.val

/-- The `r`-fold spatial cover of a `k`-room causal-clock cycle `G : Graph (Fin k)`. -/
def liftCycleGraph {k : ℕ} [NeZero k] (G : Graph (Fin k)) (r : ℕ) [NeZero r] :
    Graph (Fin (r * k)) where
  next i := i + 1
  ν i := G.ν (foldIdx k r i)
  a i := G.a (foldIdx k r i)
  b i := G.b (foldIdx k r i)

/-- Lifted channel assignment on the `r`-fold spatial cover. -/
def liftChannel {k r : ℕ} {C : Type} [NeZero k] (c : Fin k → C) : Fin (r * k) → C :=
  fun i => c (foldIdx k r i)

/-- Dynamic `k`-room compacted exterior on `msysFace (Fin (r * k))` simulating
the `r`-fold cover purely inside the `k`-room base system `G`. -/
def foldedCycleSystem {k : ℕ} {C : Type} [NeZero k]
    (G : Graph (Fin k)) (c : Fin k → C) (W : C → Clock) (r : ℕ) [NeZero r] :
    FaceSystem (msysFace (Fin (r * k))) where
  State := ℕ
  init := 0
  step n i := (n + 1, (G.system c).val W n (foldIdx k r i))

/-- Static limit-and-base-provability face on vertex set `V`: querying `v : V`
returns `(S.limit W v, decide (S.Provable W fullClock v))`. -/
abbrev limitProvFace (V : Type) : Face := ⟨V, Bool × Bool⟩

/-- Exterior coalgebra on `limitProvFace V` exposing asymptotic limits and
full-clock base provability of `S` under clock family `W`. -/
noncomputable def limitProvSystem {V E C : Type} [Fintype E] [DecidableEq V]
    (S : MSys V E C) (W : C → Clock) : FaceSystem (limitProvFace V) where
  State := Unit
  init := ()
  step _ v := by
    classical
    exact ((), (S.limit W v, decide (S.Provable W fullClock v)))

end Synora.AbelianCompaction
