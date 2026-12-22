# Interactive Faces, Feedback Memory, and Read–Move Reciprocity

This guide develops the single interactive boundary interface `R₀(M) ⇌ F ⇌ U`
underlying `synora`: face coalgebras (`FaceSystem`), adaptive protocols with
explicit memory (`Protocol`), operational behavioral equivalence (`FaceEquiv`),
and face bisimulations (`Bisim`). Over this interface it establishes the
three-regime feedback memory taxonomy, exact four-way quantum read–move
reciprocity, quantitative `O(λ)` Duhamel disturbance bounds, conserved-flux vs.
clock-split separation, clock-starvation hole prediction, and trace-preserving
noncanonical logical frames.

## Face Coalgebras and Protocol Strata

A [face](../Synora/Basic.lean) fixes query and response types together with
a class of admissible protocols (`PassiveProtocols`, `OpenLoop`, `MemoryAtMost k`,
`AllProtocols`). Two exteriors are `FaceEquiv` relative to a protocol class when
every protocol in the class produces identical response transcripts from step 0
onward.

<!-- finding:face_bisim -->

Face bisimulation implies full operational equivalence across all adaptive protocols,
equivalence is monotone under protocol restriction, and passive observation is strictly
coarser than 1-bit participatory probing.

<!-- /finding -->

The [core equivalence laws](../Synora/Face.lean) show that `Bisim` is sound for
`FullFaceEquiv`, restricting the protocol class coarsens `FaceEquiv`, and a
constant-query passive observer fails to distinguish a 1-bit face pair that a
1-bit active probe separates
([challenge](../comparator/Challenge.lean#L41-L46 "lean:Headline.face_bisimulation_sound_and_passive_separation") /
[solution](../comparator/Solution.lean#L14-L19 "lean:Headline.face_bisimulation_sound_and_passive_separation")).

## Feedback Memory Taxonomy

The [feedback module](../Synora/Feedback.lean) works in pure Lean 4 (zero Mathlib
imports) and separates three memory regimes on deterministic faces:

<!-- finding:feedback_taxonomy -->

On deterministic faces, unrestricted open-loop equivalence coincides with full adaptive
equivalence and bisimulation, while 1-state open-loop, 1-state closed-loop, and passive
protocols coincide universally; for every finite memory budget `k ≥ 2`, closed-loop
feedback separates a binary face pair that every `k`-state open-loop protocol confuses.

<!-- /finding -->

Specifically, unrestricted open-loop probing is complete (`OpenLoop ↔ FullFaceEquiv ↔ Nonempty (Bisim)`),
every 1-state protocol collapses to passive observation universally across all faces,
and for every `k > 0` an explicit binary pair is indistinguishable under all `k`-state
open-loop protocols yet separated by a 2-state closed-loop `follow` protocol and by a
`(k + 1)`-state open-loop protocol
([challenge](../comparator/Challenge.lean#L61-L86 "lean:Headline.open_loop_bisim_and_feedback_memory_gap") /
[solution](../comparator/Solution.lean#L24-L49 "lean:Headline.open_loop_bisim_and_feedback_memory_gap")).

## Quantum Read–Move Reciprocity

For an embedded finite-dimensional observable algebra `D : Alg n` (from
[`Merismos`](https://github.com/typhdotcom/merismos)) and Hermitian Hamiltonian `H`,
the [quantum face](../Synora/ReadMove.lean) allows local exterior kicks `W ∈ D'`,
unitary dwells `e^{itH}`, and measurements `O ∈ D'`.

<!-- finding:read_move_reciprocity -->

For any finite-dimensional observable algebra `D` and Hermitian Hamiltonian `H`, moving
`D` under `e^{itH}`, failing to split in `D + D'`, and distinguishing two `D'`-agreeing
density operators across the exterior quantum face are strictly equivalent.

<!-- /finding -->

A two-qubit cut contrasts the split Hamiltonian `Z ⊗ 1 + 1 ⊗ X` (leaving `D'`-agreeing
states `FullFaceEquiv`) against the cross-cut Hamiltonian `Z ⊗ X` (which moves `D` and
separates them)
([challenge](../comparator/Challenge.lean#L95-L115 "lean:Headline.quantum_read_move_reciprocity") /
[solution](../comparator/Solution.lean#L65-L85 "lean:Headline.quantum_read_move_reciprocity")).

## Disturbance Bounds, Clock Starvation, and Logical Frames

The [reciprocity definitions](../Synora/ReadMoveReciprocityDefs.lean),
[reciprocity laws](../Synora/ReadMoveReciprocity.lean),
[disturbance bounds](../Synora/ReadMoveDisturbance.lean), and
[clock/framing closure module](../Synora/ReadMoveClosure.lean) separate constant-query
passivity from zero physical coupling, disconnected clocks, and unframed readings.

<!-- finding:godel_heisenberg -->

Perturbations `H₀ + λV` satisfy `O(|λ| T ‖V‖ ‖O‖)` face-disturbance bounds through the
first differing adaptive read, conserved inner unitaries remain invisible at zero coupling
while resonant and repeated probes separate them from clock splits, clock starvation
controls hole survival, and noncanonical logical readings flip verdicts while preserving
ordinal traces.

<!-- /finding -->

Key components verified in
[challenge](../comparator/Challenge.lean#L1544 "lean:Headline.godel_heisenberg_read_move_reciprocity") /
[solution](../comparator/Solution.lean#L1532 "lean:Headline.godel_heisenberg_read_move_reciprocity"):

- **Duhamel disturbance bound:** for `H = H₀ + λV` with `H₀ ∈ D + D'`, any matching
  adaptive sequence through a read differs by at most `4 |λ| T ‖V‖ ‖O‖`, where `T` sums
  absolute dwell times.
- **Conserved flux vs. clock splits:** at `λ = 0`, every interior unitary `W ∈ D` is
  invisible on the exterior face; turning on boundary vs. resonant deep probes separates
  clock splits from the conserved subalgebra `Q_R`. On the detuned three-qubit model
  (`hamDeep`), a single free dwell achieves gap `≥ 1` iff `|ω − 1| ≤ 2|λ|` (for
  `(ω − 1, λ) ≠ (0, 0)`), whereas at `ω = 2, λ = √2 − 1` repeating the same passive
  `Z_E` kick, dwell, and read twice reaches gap `1`.
- **Clock starvation and holes:** closing a clock loop can change a single tick-2
  reading and either stop both clocks (erasing the hole) or sustain both clocks
  (preserving it); under a shared update/visibility clock with `K` ticks, a hole occurs
  iff the base value at `K` is true and some earlier base value is false.
- **Trace-preserving logical frames:** on [`Holes`](https://github.com/typhdotcom/holes)'s
  logical face, a single valid `D` forces opposite passive verdicts on `D → B` and
  `D ∧ B` for every `B` under a sound noncanonical reading while preserving every ordinal
  trace, whereas canonical readings are invariant across all trace-preserving frames.
