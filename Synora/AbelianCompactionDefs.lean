module

public import Parallaxis.RepairRing
public import Pege.ChoiceCycleFloor
public import Pege.ChoiceHall
public import Synora.Basic
public import Synora.ClockCatalysisDefs
public import Synora.CoprimeCatalysisDefs

/-!
# Exact Abelian Compaction Definitions (`Synora.AbelianCompactionDefs`)

Pure, proof-free definitions placing a fixed multi-room causal-clock successor
ring `G : Graph (Fin N)` (`N > 0`, `∀ j, G.next j = j + 1`), its 1-room
synchronous compacted interior `compactCycle G : CompactedCycle N`, its
marked cyclic extension and degree-2 Bockstein carry 2-cocycle, cover
morphisms, and the variable-word representative-support face onto `Synora`'s
interactive Face `R₀(M) ⇌ F ⇌ U`:

1. **Fixed-cycle & variable-word compaction face (`cycleCompactionFace := ⟨ℕ, Option ℕ⟩`):**
   - `fixedCycleSystem G`: holds `G` fixed and minimizes actual limit failures
     `failures G ((G.system id).limit W)` over fair `k`-periodic schedules
     `W : Fin N → Clock` (admissible iff `0 < k ∧ k ∣ N ∧ Repeats (word G.twist) k`).
   - `compactedInteriorSystem I`: internal experiment on `I : CompactedCycle N`
     minimizing the actual support cardinality `supportCard (cochainResidual I.twist f)`
     over `rotSubgroup N k`-invariant section changes `f : ZMod N → ZMod 2`.
   - `varWordFixedSystem N hol` & `bocksteinGerbeSystem N hol`: variable-word
     optimization over fixed rings of size `N` and total parity `hol`, matched
     against minimizing `supportCard s` over `H`-invariant Pege cochain
     representatives `s` (`H.index = k`, `(cycle N).obs 2 s = bocksteinClass N hol`).
2. **Synchronous 1-room interior & marked cyclic extension (`CompactedCycle N`):**
   - `signedShift t (i, u) = (i + 1, u + t i)` with `N`-th power recording
     `holonomy t = ∑ i, t i` and lifted rotations yielding the degree-2
     Bockstein carry 2-cocycle `bocksteinCocycle N h a b = h * carry N a b`.
   - `syncStep I mask f`, `syncRead I f`, and `syncInteriorSystem I maskOf`:
     1-room synchronous fiber update computed solely from `signedShift I.twist`,
     `I.initVal`, and the tick mask `maskOf`, independently of `MSys.boxesAt`.
3. **Cover morphisms (`GraphCoverHom`, `CoverHom`) & degree-2 splitting covers
   (`CocycleSplitsOn`, `CoverSplits`):**
   - Functorial action `compactCoverHom` on cyclic covers with `id` and `comp`.
   - Subgroup splitting `CocycleSplitsOn` and general finite rotation-set
     splitting covers `CoverSplits` modeling the mod-2 Bockstein index theory.
-/

@[expose] public section

namespace Synora.AbelianCompaction

open Parallaxis Parallaxis.Repair Parallaxis.Repair.Cycle Parallaxis.Repair.Graph
open Pege Synora.ClockCatalysis

/-! ### Coordinate Conversion Between `Fin N` and `ZMod N` -/

/-- Canonical map `Fin N → ZMod N` (`i ↦ (i.val : ZMod N)`). -/
def finToZMod (N : ℕ) [NeZero N] (i : Fin N) : ZMod N :=
  (i.val : ZMod N)

/-- Canonical map `ZMod N → Fin N` (`x ↦ ⟨x.val, ZMod.val_lt x⟩`). -/
def zmodToFin (N : ℕ) [NeZero N] (x : ZMod N) : Fin N :=
  ⟨x.val, ZMod.val_lt x⟩

/-! ### 1-Room Synchronous Compacted Interior & Marked Cyclic Extension -/

/-- The 1-room synchronous compacted interior `K(G)` of an `N`-room successor
ring: retains only the mod-2 twist 1-cochain `twist : ZMod N → ZMod 2` and the
initial readout `initVal : ZMod N → Bool`. -/
structure CompactedCycle (N : ℕ) [NeZero N] where
  twist : ZMod N → ZMod 2
  initVal : ZMod N → Bool

/-- Compaction functor `K` on objects: extracts `(twist, initVal)` from any
`Graph (Fin N)`. -/
def compactCycle {N : ℕ} [NeZero N] (G : Graph (Fin N)) : CompactedCycle N where
  twist x := if (G.initial (G.next (zmodToFin N x)) ^^ G.b (zmodToFin N x)) = false then 1 else 0
  initVal x := G.initial (zmodToFin N x)

/-- Total mod-2 holonomy `∑ i : ZMod N, t i` of a twist 1-cochain `t`. -/
def holonomy {N : ℕ} [NeZero N] (t : ZMod N → ZMod 2) : ZMod 2 :=
  ∑ i : ZMod N, t i

/-- Signed shift `(i, u) ↦ (i + 1, u + t i)` on the internal fiber
`ZMod N × ZMod 2`. -/
def signedShift {N : ℕ} [NeZero N] (t : ZMod N → ZMod 2)
    (p : ZMod N × ZMod 2) : ZMod N × ZMod 2 :=
  (p.1 + 1, p.2 + t p.1)

/-- Degree-2 Bockstein carry 2-cocycle `h · carry_N(a, b) ∈ ZMod 2` on `ZMod N`
weighted by the holonomy bit `h : ZMod 2`. -/
def bocksteinCocycle (N : ℕ) [NeZero N] (h : ZMod 2) (a b : ZMod N) : ZMod 2 :=
  h * ((Pege.carry N a b : ℤ) : ZMod 2)

/-- Central extension `0 → ZMod 2 → MarkedExt N h → ZMod N → 0` determined by
the degree-2 carry 2-cocycle `bocksteinCocycle N h`. -/
structure MarkedExt (N : ℕ) [NeZero N] (h : ZMod 2) where
  base : ZMod N
  fiber : ZMod 2
  deriving DecidableEq

/-- Multiplication on `MarkedExt N h` twisted by `bocksteinCocycle N h`. -/
def MarkedExt.mul {N : ℕ} [NeZero N] {h : ZMod 2} (x y : MarkedExt N h) : MarkedExt N h :=
  ⟨x.base + y.base, x.fiber + y.fiber + bocksteinCocycle N h x.base y.base⟩

/-- Identity element of `MarkedExt N h`. -/
def MarkedExt.one (N : ℕ) [NeZero N] (h : ZMod 2) : MarkedExt N h :=
  ⟨0, 0⟩

/-- Inverse in `MarkedExt N h`. -/
def MarkedExt.inv {N : ℕ} [NeZero N] {h : ZMod 2} (x : MarkedExt N h) : MarkedExt N h :=
  ⟨-x.base, -x.fiber - bocksteinCocycle N h (-x.base) x.base⟩

/-! ### Synchronous Fiber Update & 1-Room Dynamic Face System -/

/-- Tick mask `ℕ → ZMod N → Bool` extracted from an edge-clock schedule `(c, W)`. -/
def tickMask {N : ℕ} {C : Type} [NeZero N] (c : Fin N → C) (W : C → Clock) :
    ℕ → ZMod N → Bool :=
  fun n x => W (c (zmodToFin N x)) n

/-- One synchronous step of the internal flip field `f : ZMod N → ZMod 2` using
the signed-shift transport `signedShift I.twist` and tick mask `mask`. -/
def syncStep {N : ℕ} [NeZero N] (I : CompactedCycle N)
    (mask : ZMod N → Bool) (f : ZMod N → ZMod 2) : ZMod N → ZMod 2 :=
  fun i =>
    if f i = 1 then 1
    else if mask i && decide ((signedShift I.twist (i, f i)).2 ≠ f (i + 1)) then 1
    else 0

/-- Internal readout at position `i : ZMod N` from `I.initVal` and flip field `f`. -/
def syncRead {N : ℕ} [NeZero N] (I : CompactedCycle N)
    (f : ZMod N → ZMod 2) (i : ZMod N) : Bool :=
  I.initVal i ^^ decide (f i = 1)

/-- Synchronous 1-room dynamic exterior on `msysFace (Fin N)` driven solely by
`I : CompactedCycle N` and tick mask `maskOf : ℕ → ZMod N → Bool`. -/
def syncInteriorSystem {N : ℕ} [NeZero N] (I : CompactedCycle N)
    (maskOf : ℕ → ZMod N → Bool) : FaceSystem (msysFace (Fin N)) where
  State := ℕ × (ZMod N → ZMod 2)
  init := (0, fun _ => 0)
  step st i := ((st.1 + 1, syncStep I (maskOf st.1) st.2), syncRead I st.2 (finToZMod N i))

/-! ### Cochain Residual, Subgroup Invariance, & Fixed-Cycle Compaction Face -/

/-- Interactive compaction face probing candidate folding periods / transitive
cover degrees `k : ℕ` and returning `none` when inadmissible or `some c` for
the exact minimum cost. -/
abbrev cycleCompactionFace : Face := ⟨ℕ, Option ℕ⟩

/-- Constant-query (1-state passive) protocol probing a single period `k : ℕ`
on `cycleCompactionFace`. -/
def probePeriod (k : ℕ) : Protocol cycleCompactionFace Unit where
  init := ()
  query _ := k
  update _ _ := ()

/-- Subgroup `⟨k⟩ ≤ C_N = Multiplicative (ZMod N)` generated by rotation by `k`.
For every positive divisor `k ∣ N`, `rotSubgroup N k` has index `k` and order `N / k`. -/
def rotSubgroup (N k : ℕ) [NeZero N] : Subgroup (Multiplicative (ZMod N)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (k : ZMod N))

/-- Mod-2 cochain residual `t + δf` of twist 1-cochain `t` under section change `f`. -/
def cochainResidual {N : ℕ} [NeZero N] (t f : ZMod N → ZMod 2) : ZMod N → ZMod 2 :=
  fun i => t i + (f (i + 1) - f i)

/-- Support cardinality `|{i : ZMod N | s i = 1}|` of a mod-2 cochain `s`. -/
def supportCard {N : ℕ} [NeZero N] (s : ZMod N → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : ZMod N => s i = 1).card

/-- Limit flip field `f_lim : ZMod N → ZMod 2` recording which vertices die
under edge-clock schedule `W : Fin N → Clock` on `G : Graph (Fin N)`. -/
noncomputable def limitFlip {N : ℕ} [NeZero N] (G : Graph (Fin N))
    (W : Fin N → Clock) : ZMod N → ZMod 2 := by
  classical
  exact fun x => if dies G.next G.twist (ticks id W) (zmodToFin N x) then 1 else 0

/-- Admissibility of period `k` on a fixed successor ring `G : Graph (Fin N)`:
`k` is a positive divisor of `N` and `G`'s twist word repeats with period `k`. -/
def FixedCycleAdmissible {N : ℕ} [NeZero N] (G : Graph (Fin N)) (k : ℕ) : Prop :=
  0 < k ∧ k ∣ N ∧ Repeats (word G.twist) k

/-- Fixed-cycle `Parallaxis` shadow on `cycleCompactionFace`: holds `G` fixed
and minimizes its actual limit failures over all fair `k`-periodic schedules
`W : Fin N → Clock`. -/
noncomputable def fixedCycleShadow {N : ℕ} [NeZero N] (G : Graph (Fin N)) (k : ℕ) :
    Option ℕ := by
  classical
  exact if FixedCycleAdmissible G k then
    some (sInf {d | ∃ W : Fin N → Clock,
      Repeats (word (ticks id W)) k ∧ Fair (ticks id W) ∧
      failures G ((G.system id).limit W) = d})
  else none

/-- Fixed-cycle exterior on `cycleCompactionFace` for a fixed `G : Graph (Fin N)`. -/
noncomputable def fixedCycleSystem {N : ℕ} [NeZero N] (G : Graph (Fin N)) :
    FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), fixedCycleShadow G k)

/-- View a mod-2 cochain `ZMod N → ZMod 2` as an element of `Pege.States (ZMod N) 2`
to expose the `C_N` pullback action `h • s`. -/
def asStates {N : ℕ} (f : ZMod N → ZMod 2) : Pege.States (ZMod N) 2 := f

/-- Internal admissibility of period `k` on `I : CompactedCycle N`: `k` is a
positive divisor of `N` and `I.twist` is invariant under `rotSubgroup N k`. -/
def InteriorAdmissible {N : ℕ} [NeZero N] (I : CompactedCycle N) (k : ℕ) : Prop :=
  0 < k ∧ k ∣ N ∧ ∀ h ∈ rotSubgroup N k, h • asStates I.twist = asStates I.twist

/-- Internal compacted shadow on `cycleCompactionFace`: minimizes the actual
support cardinality `supportCard (cochainResidual I.twist f)` over all
`rotSubgroup N k`-invariant section changes `f : ZMod N → ZMod 2`. -/
noncomputable def compactedInteriorShadow {N : ℕ} [NeZero N]
    (I : CompactedCycle N) (k : ℕ) : Option ℕ := by
  classical
  exact if InteriorAdmissible I k then
    some (sInf {d | ∃ f : ZMod N → ZMod 2,
      (∀ h ∈ rotSubgroup N k, h • asStates f = asStates f) ∧
      supportCard (cochainResidual I.twist f) = d})
  else none

/-- Internal compacted exterior on `cycleCompactionFace` attached to `I : CompactedCycle N`. -/
noncomputable def compactedInteriorSystem {N : ℕ} [NeZero N] (I : CompactedCycle N) :
    FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), compactedInteriorShadow I k)

/-- Least spatial twist period of `G : Graph (Fin N)`: the index of the
rotation stabilizer of `(compactCycle G).twist` in `C_N`. -/
noncomputable def leastTwistPeriod {N : ℕ} [NeZero N] (G : Graph (Fin N)) : ℕ :=
  (MulAction.stabilizer (Multiplicative (ZMod N)) (asStates (compactCycle G).twist)).index

/-- Twist parity of the primitive block of length `leastTwistPeriod G`. -/
noncomputable def primitiveBlockParity {N : ℕ} [NeZero N] (G : Graph (Fin N)) : Bool := by
  classical
  exact decide (count (word G.twist) (leastTwistPeriod G) % 2 = 1)

/-! ### Variable-Word Face & Pege Representative-Support Minimization -/

/-- A `k`-periodic variable-word causal-clock realization of total twist parity
`hol` on an `N`-room cycle (`CycleRealizable N true k` is definitionally `OddBlock N k`). -/
def CycleRealizable (N : ℕ) (hol : Bool) (k : ℕ) : Prop :=
  ∃ r t w, N = r * k ∧ Repeats t k ∧ Repeats w k ∧ Fair w ∧
    count t N % 2 = hol.toNat

/-- Variable-word `Parallaxis` shadow minimizing `cost t w N` across variable
`k`-periodic words of size `N` and total parity `hol`. -/
noncomputable def causalCycleShadow (N : ℕ) (hol : Bool) (k : ℕ) : Option ℕ := by
  classical
  exact if CycleRealizable N hol k then
    some (sInf {c | ∃ r t w, N = r * k ∧ Repeats t k ∧ Repeats w k ∧ Fair w ∧
      count t N % 2 = hol.toNat ∧ cost t w N = c})
  else none

/-- Variable-word `Parallaxis` exterior on `cycleCompactionFace`. -/
noncomputable def causalCycleSystem (N : ℕ) (hol : Bool) : FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), causalCycleShadow N hol k)

/-- Variable-word shadow recovered directly by optimizing `fixedCycleShadow G k`
over all successor rings `G : Graph (Fin N)` of total parity `hol`. -/
noncomputable def varWordFixedShadow (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) : Option ℕ := by
  classical
  exact if ∃ G : Graph (Fin N), (∀ j, G.next j = j + 1) ∧
      count (word G.twist) N % 2 = hol.toNat ∧ FixedCycleAdmissible G k then
    some (sInf {d | ∃ G : Graph (Fin N), (∀ j, G.next j = j + 1) ∧
      count (word G.twist) N % 2 = hol.toNat ∧ fixedCycleShadow G k = some d})
  else none

/-- Variable-word exterior on `cycleCompactionFace` optimizing over fixed successor rings. -/
noncomputable def varWordFixedSystem (N : ℕ) [NeZero N] (hol : Bool) :
    FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), varWordFixedShadow N hol k)

/-- Unit winding 1-cochain on the `N`-cycle (`1` on edge `0`, `0` elsewhere).
Represents the same class as `Pege.winding N` for `N ≥ 2` and stays nonzero at `N = 1`. -/
def unitWinding (N : ℕ) [NeZero N] (e : ZMod N) : ℤ :=
  if e = 0 then 1 else 0

/-- Target mod-2 cohomology class in `(Pege.cycle N).Obs 2` for holonomy `hol`. -/
def bocksteinClass (N : ℕ) [NeZero N] (hol : Bool) : (Pege.cycle N).Obs 2 :=
  if hol then (Pege.cycle N).classOf 2 (unitWinding N) else (Pege.cycle N).obs 2 0

/-- An index-`k` subgroup `H ≤ C_N` fixes a mod-2 representative of
`bocksteinClass N hol`. The corresponding transitive cover is `C_N ⧸ H`. -/
def BocksteinSplitsAt (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) : Prop :=
  ∃ H : Subgroup (Multiplicative (ZMod N)),
    H.index = k ∧
    ∃ s : Pege.States (ZMod N) 2,
      (Pege.cycle N).obs 2 s = bocksteinClass N hol ∧
      ∀ h ∈ H, h • s = s

/-- Variable-word Pege representative shadow: minimizes the actual support
cardinality `supportCard s` over all `H`-invariant representatives `s` of
`bocksteinClass N hol` (`H.index = k`). -/
noncomputable def bocksteinGerbeShadow (N : ℕ) [NeZero N] (hol : Bool) (k : ℕ) : Option ℕ := by
  classical
  exact if BocksteinSplitsAt N hol k then
    some (sInf {d | ∃ H : Subgroup (Multiplicative (ZMod N)),
      H.index = k ∧
      ∃ s : Pege.States (ZMod N) 2,
        (Pege.cycle N).obs 2 s = bocksteinClass N hol ∧ (∀ h ∈ H, h • s = s) ∧
        supportCard s = d})
  else none

/-- Variable-word Pege representative exterior on `cycleCompactionFace`. -/
noncomputable def bocksteinGerbeSystem (N : ℕ) [NeZero N] (hol : Bool) :
    FaceSystem cycleCompactionFace where
  State := Unit
  init := ()
  step _ k := ((), bocksteinGerbeShadow N hol k)

/-- Build a successor ring `Graph (Fin N)` whose twist 1-cochain is a given
`s : ZMod N → ZMod 2` (`ν = a = false`, `b i = decide (s (finToZMod N i) = 1)`). -/
def graphOfCochain {N : ℕ} [NeZero N] (s : ZMod N → ZMod 2) : Graph (Fin N) where
  next i := i + 1
  ν _ := false
  a _ := false
  b i := decide (s (finToZMod N i) = 1)

/-! ### Degree-2 Bockstein Splitting on Subgroups & General Finite Rotation Sets -/

/-- A degree-2 cocycle `c : ZMod N → ZMod N → ZMod 2` splits on subgroup
`H ≤ C_N` iff its restriction to `H` is the coboundary of some `φ : H → ZMod 2`. -/
def CocycleSplitsOn {N : ℕ} [NeZero N] (c : ZMod N → ZMod N → ZMod 2)
    (H : Subgroup (Multiplicative (ZMod N))) : Prop :=
  ∃ φ : H → ZMod 2, ∀ x y : H,
    c (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) = φ (x * y) - φ x - φ y

/-- A degree-2 cocycle `c : ZMod N → ZMod N → ZMod 2` splits over a finite
rotation set `E` (`MulAction (Multiplicative (ZMod N)) E`) iff its pullback to
the action groupoid `E // C_N` is the coboundary of some `ψ : ZMod N → E → ZMod 2`. -/
def CoverSplits {N : ℕ} [NeZero N] (c : ZMod N → ZMod N → ZMod 2)
    (E : Type) [MulAction (Multiplicative (ZMod N)) E] : Prop :=
  ∃ ψ : ZMod N → E → ZMod 2, ∀ (a b : ZMod N) (e : E),
    c a b = ψ (a + b) e - ψ a (Multiplicative.ofAdd b • e) - ψ b e

/-! ### Concrete Control Graphs & Functorial Cyclic Covers -/

/-- Explicit `N`-room successor ring with zero twists (`ν = a = b = false`). -/
def zeroCycleGraph (N : ℕ) [NeZero N] : Graph (Fin N) where
  next i := i + 1
  ν _ := false
  a _ := false
  b _ := false

/-- Explicit `N`-room successor ring carrying a `k`-periodic pulse twist word
(one twist per period `k`, at `i.val % k = 0`). -/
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

/-- The `r`-fold pullback of a compacted interior `I : CompactedCycle k` to
`CompactedCycle (r * k)`. -/
def liftInterior {k : ℕ} [NeZero k] (I : CompactedCycle k) (r : ℕ) [NeZero r] :
    CompactedCycle (r * k) where
  twist i := I.twist (ZMod.castHom (dvd_mul_left k r) (ZMod k) i)
  initVal i := I.initVal (ZMod.castHom (dvd_mul_left k r) (ZMod k) i)

/-- Morphism of cyclic successor-ring graphs preserving `+ 1`, `ν`, `a`, and `b`. -/
structure GraphCoverHom {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (G₁ : Graph (Fin N₁)) (G₂ : Graph (Fin N₂)) where
  toFun : Fin N₁ → Fin N₂
  map_add_one : ∀ i, toFun (i + 1) = toFun i + 1
  ν_eq : ∀ i, G₁.ν i = G₂.ν (toFun i)
  a_eq : ∀ i, G₁.a i = G₂.a (toFun i)
  b_eq : ∀ i, G₁.b i = G₂.b (toFun i)

/-- Identity cyclic graph cover morphism. -/
def GraphCoverHom.id {N : ℕ} [NeZero N] (G : Graph (Fin N)) : GraphCoverHom G G where
  toFun i := i
  map_add_one _ := rfl
  ν_eq _ := rfl
  a_eq _ := rfl
  b_eq _ := rfl

/-- Composition of cyclic graph cover morphisms. -/
def GraphCoverHom.comp {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    {G₁ : Graph (Fin N₁)} {G₂ : Graph (Fin N₂)} {G₃ : Graph (Fin N₃)}
    (g : GraphCoverHom G₂ G₃) (f : GraphCoverHom G₁ G₂) : GraphCoverHom G₁ G₃ where
  toFun i := g.toFun (f.toFun i)
  map_add_one i := by rw [f.map_add_one, g.map_add_one]
  ν_eq i := by rw [f.ν_eq, g.ν_eq]
  a_eq i := by rw [f.a_eq, g.a_eq]
  b_eq i := by rw [f.b_eq, g.b_eq]

/-- Morphism of compacted 1-room interiors preserving `+ 1`, `twist`, and `initVal`. -/
structure CoverHom {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (I₁ : CompactedCycle N₁) (I₂ : CompactedCycle N₂) where
  toFun : ZMod N₁ → ZMod N₂
  map_add_one : ∀ i, toFun (i + 1) = toFun i + 1
  twist_eq : ∀ i, I₁.twist i = I₂.twist (toFun i)
  initVal_eq : ∀ i, I₁.initVal i = I₂.initVal (toFun i)

/-- Identity morphism on `CompactedCycle N`. -/
def CoverHom.id {N : ℕ} [NeZero N] (I : CompactedCycle N) : CoverHom I I where
  toFun i := i
  map_add_one _ := rfl
  twist_eq _ := rfl
  initVal_eq _ := rfl

/-- Composition of compacted-interior cover morphisms. -/
def CoverHom.comp {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    {I₁ : CompactedCycle N₁} {I₂ : CompactedCycle N₂} {I₃ : CompactedCycle N₃}
    (g : CoverHom I₂ I₃) (f : CoverHom I₁ I₂) : CoverHom I₁ I₃ where
  toFun i := g.toFun (f.toFun i)
  map_add_one i := by rw [f.map_add_one, g.map_add_one]
  twist_eq i := by rw [f.twist_eq, g.twist_eq]
  initVal_eq i := by rw [f.initVal_eq, g.initVal_eq]

/-- Induced fiber map `ZMod N₁ × ZMod 2 → ZMod N₂ × ZMod 2` of a cover morphism. -/
def CoverHom.onFiber {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {I₁ : CompactedCycle N₁} {I₂ : CompactedCycle N₂}
    (φ : CoverHom I₁ I₂) (p : ZMod N₁ × ZMod 2) : ZMod N₂ × ZMod 2 :=
  (φ.toFun p.1, p.2)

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
