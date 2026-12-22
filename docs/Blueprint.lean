import comparator.Solution
import VersoBlueprint.Informal.Block
import VersoBlueprint.Realizations.Authoring
import VersoBlueprint.Realizations.Capture

open Lean Elab Command Informal
open Verso.Genre Verso.Genre.Manual

set_option verso.blueprint.project "synora"
set_option verso.blueprint.policies "[{\"kind\":\"formalization\",\"sourceOrigin\":\"synora\",\"targetOrigin\":\"synora\",\"sourceFormat\":\"verso\",\"targetFormat\":\"lean\"}]"
set_option maxHeartbeats 8000000

run_cmd liftCoreM do
  Realizations.Authoring.configureProject `synora

#docs (Manual) synoraDoc "Participatory horizon tomography, unified adjoint recovery, and spacetime-gauge compaction" :=
:::::::
:::theorem "face_bisim" (lean := "Headline.face_bisimulation_sound_and_passive_separation")
Face bisimulation implies full operational equivalence across all adaptive protocols,
equivalence is monotone under protocol restriction, and passive observation is strictly
coarser than 1-bit participatory probing.
:::

:::theorem "feedback_taxonomy" (lean := "Headline.open_loop_bisim_and_feedback_memory_gap") (uses := "face_bisim")
On deterministic faces, unrestricted open-loop equivalence coincides with full adaptive
equivalence and bisimulation, while 1-state open-loop, 1-state closed-loop, and passive
protocols coincide universally; for every finite memory budget `k ≥ 2`, closed-loop
feedback separates a binary face pair that every `k`-state open-loop protocol confuses.
:::

:::theorem "read_move_reciprocity" (lean := "Headline.quantum_read_move_reciprocity") (uses := "face_bisim")
For any finite-dimensional observable algebra `D` and Hermitian Hamiltonian `H`, moving
`D` under `e^{itH}`, failing to split in `D + D'`, and distinguishing two `D'`-agreeing
density operators across the exterior quantum face are strictly equivalent.
:::

:::theorem "godel_heisenberg" (lean := "Headline.godel_heisenberg_read_move_reciprocity") (uses := "read_move_reciprocity")
Perturbations `H₀ + λV` satisfy `O(|λ| T ‖V‖ ‖O‖)` face-disturbance bounds through the
first differing adaptive read, conserved inner unitaries remain invisible at zero coupling
while resonant and repeated probes separate them from clock splits, clock starvation
controls hole survival, and noncanonical logical readings flip verdicts while preserving
ordinal traces.
:::

:::theorem "adjoint_recovery" (lean := "Headline.unified_petz_and_friedman_adjoint_recovery") (uses := "face_bisim")
Quantum Petz recovery and propositional Friedman `A`-translation instantiate a single
`RecoverySystem` law over `Synora.Face`, satisfying the same two-regime failure dichotomy
between non-commuting face reproduction (Regime I) and distinct fiber elements sharing
the same face transcript (Regime II).
:::

:::theorem "four_quadrants" (lean := "Headline.four_quadrant_horizon_and_pure_logical_petz") (uses := "adjoint_recovery")
Operational `treeQueryFace` protocols and the HaPPY radial tree channel exhibit all four
quadrants separating information sufficiency from constructive/modulus sufficiency across
Baire `Π⁰₁` singletons, Kleene leftmost paths, König trees, constructive `Π⁰₃` Skolem
extraction, and internal `clEnv \ natEnv` separations.
:::

:::theorem "checker_stack_recovery" (lean := "Headline.incomplete_checker_stack_face_recovery") (uses := "adjoint_recovery")
On the native `Incomplete` checker-stack face, `natEnv` and `clEnv` coincide on boxed and
`Σ₁` queries yet separate at depth-0 `lemBot`; recovery is pinned uniquely as the
fiberwise least theory, with normalization matching transfer and separating from
commutation.
:::

:::theorem "quantum_catalysis" (lean := "Headline.quantum_reference_catalysis_beats_unassisted") (uses := "face_bisim")
The Berta uncertainty bound holds from Anamnesis DPI, every finite classical reference
achieves at most the unassisted mixed-state price, and a kernel-verified certificate on
the rational reflection pair proves a qubit reference strictly beats the unassisted price
`< 0.6075 ≤ P` while requiring non-commuting reference access on `refAccessFace`.
:::

:::theorem "quantum_gain_mechanisms" (lean := "Headline.quantum_reference_gain_mechanisms") (uses := "quantum_catalysis")
Kirkwood–Dirac dependence at an unassisted minimizer suffices for local qubit gain, the
memoryless and reference Araki–Lieb–Thirring ladders lower-bound unassisted and assisted
prices with Lieb-concavity no-gain rules for commuting/product weights, two certified
witnesses separate the commutator mechanisms, and the global `SO(9)₂` solution proves
`L₆ < P = L₃₂ = 2 log 2` with strict qubit catalysis despite every minimizer being
KD-independent.
:::

:::theorem "coprime_clock_catalysis" (lean := "Headline.coprime_and_clock_catalysis") (uses := "face_bisim")
Coprime-modulus catalysis separates order-192 `SL(2,3) ∘ C₁₆` (`3, 4 → 6`) from its
immune twin and decoupled control across `{4} ⊂ {3, 4} ⊂ {3, 4, 12}` after gauge
stripping, while on `delayLoopSys k` over the asymmetric five-cycle the joint repair-and-lift
budget is `D ≥ 1` (vertex 0 surviving) versus `D ≥ k + 4` (only vertex 1 surviving) with
two clocks sufficing.
:::

:::theorem "abelian_compaction" (lean := "Headline.exact_abelian_compaction") (uses := "coprime_clock_catalysis")
Every successor ring compacts into an exact face-equivalent 1-room synchronous fiber
interior; period queries recover room count, minimal repeating block length, and parity,
while variable-word odd-parity periods unify at `2^{v₂(N)}` with the minimum rotation-cover
degree splitting the mod-2 Bockstein cocycle.
:::

:::theorem "commutator_dichotomy" (lean := "Headline.cliff_a_commutator_dichotomy") (uses := "abelian_compaction")
With a return-to-identity bit, full equivalence on `transportFace` classifies finite
generated marked groups up to isomorphism and determines all Pege lending prices; abelian
hyperfocal subgroups force zero lending, finite-support `MGSys`, Heyting–GL frames, and
`Holes.Mutual` cannot realize any nontrivial finite marked group, whereas a countable
two-clock write-once tape realizes every finite marked group including `TwistGamma384`
and `SL(2,3) ∘ C₁₆`.
:::

:::theorem "epistemic_bell" (lean := "Headline.intrinsic_epistemic_bell_and_cliff_b") (uses := "face_bisim")
Every factorized monomial exterior obeys the face pushforward ledger `log f_F ≤ C_F + A_F + S_F`;
across the three-tier hierarchy (`tomographyFace`, `symmetryTomographyFace`, `epistemicBellFace`),
negative controls show raw and static faces remain blind to monomiality or trivial actions,
while the interactive face unconditionally separates every monomial exterior from the
non-monomial reflection bulk.
:::

:::theorem "hopf_horizon" (lean := "Headline.hopf_all_n_local_gauge_and_swap_horizon") (uses := "epistemic_bell")
Intrinsic CPTP `D₄`, `Q₈`, and Sweedler Haar-integral `H₈` twirls are all-`n` locally
gauge-equivalent when unaligned and collapse to complete depolarization at `n = 1`; with
aligned copies (`n* = 2`), a constant 1-state passive query separates `H₈` from `D₄ ≡ Q₈`,
and vacuum-sector coherence on `Unit ⊕ Bits 2` separates all three pairs.
:::
:::::::
