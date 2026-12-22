# synora

Participatory horizon tomography, unified adjoint recovery, and spacetime–gauge
compaction in Lean 4, built over
[`Amalgam`](https://github.com/typhdotcom/amalgam),
[`Anamnesis`](https://github.com/typhdotcom/anamnesis),
[`Descent`](https://github.com/typhdotcom/descent),
[`Holes`](https://github.com/typhdotcom/holes),
[`Incomplete`](https://github.com/typhdotcom/incomplete),
[`Meno`](https://github.com/typhdotcom/meno),
[`Merismos`](https://github.com/typhdotcom/merismos),
[`Parallaxis`](https://github.com/typhdotcom/parallaxis), and
[`Pege`](https://github.com/typhdotcom/pege).

`synora` studies what an observer `R₀(M)` can reconstruct about an unseen exterior `U`
from queries and returned shadows across a face `F` (`R₀(M) ⇌ F ⇌ U`). `FaceEquiv`
compares transcripts under a specified class of protocols, with memory bounds and finite
alphabets stated explicitly in individual results: binary feedback examples bound memory,
while quantum tomography allows matrix queries and exact complex responses. Across this
single interactive boundary, the library proves feedback memory separations, quantum and
Gödel–Heisenberg read–move reciprocity, a unified `RecoverySystem` law covering both
quantum Petz recovery and constructive–classical Friedman translation, four-quadrant
horizon separations, multi-currency reference catalysis (including a kernel-certified
qubit gain and global `SO(9)₂` minimizer classification), exact abelian compaction with
Bockstein covers, the commutator dichotomy for causal realizations, an intrinsic
three-tier Epistemic Bell hierarchy, and the active vs. passive `D₄ / Q₈ / H₈` Hopf
horizon.

## Headline Verified Results

Fourteen flagship theorems are stated independently of their proof modules in
[`comparator/Challenge.lean`](comparator/Challenge.lean) (importing only `Synora.Basic`,
pure `*Defs` modules, upstream definitions, and Mathlib), proved from `Synora` in
[`comparator/Solution.lean`](comparator/Solution.lean), and audited under
`lake env lean --trust=0 comparator/axiom-audit.lean` and `math-verify` (Comparator +
`nanoda`, axioms within `[propext, Classical.choice, Quot.sound]`):

| Result | Challenge | Solution |
| --- | --- | --- |
| Bisimulation soundness, protocol monotonicity, and 1-bit passive-vs.-active separation | [Challenge](comparator/Challenge.lean#L41-L46 "lean:Headline.face_bisimulation_sound_and_passive_separation") | [Solution](comparator/Solution.lean#L14-L19 "lean:Headline.face_bisimulation_sound_and_passive_separation") |
| Open-loop bisimulation completeness (`OpenLoop ↔ FullFaceEquiv ↔ Bisim`), universal `k = 1` three-way collapse, and sharp `k ≥ 2` feedback memory gap | [Challenge](comparator/Challenge.lean#L61-L86 "lean:Headline.open_loop_bisim_and_feedback_memory_gap") | [Solution](comparator/Solution.lean#L24-L49 "lean:Headline.open_loop_bisim_and_feedback_memory_gap") |
| Quantum Read–Move Reciprocity across `F_D` (moving `D` ↔ `H ∉ D + D'` ↔ separating `D'`-agreeing densities) | [Challenge](comparator/Challenge.lean#L95-L115 "lean:Headline.quantum_read_move_reciprocity") | [Solution](comparator/Solution.lean#L65-L85 "lean:Headline.quantum_read_move_reciprocity") |
| Three-tier Epistemic Bell hierarchy (`tomographyFace`, `symmetryTomographyFace`, `epistemicBellFace`), both negative controls, and unconditional Cliff B separation | [Challenge](comparator/Challenge.lean#L132-L207 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") | [Solution](comparator/Solution.lean#L134-L209 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") |
| Intrinsic `D₄ / Q₈ / H₈` `Anamnesis.IsChannel` CPTP twirls (arbitrary finite ancillas, full-algebra trace preservation, Sweedler Haar equalities), all-`n` unaligned local-gauge blindness, two-copy aligned `SWAP` separation (`n* = 2`, 1-state `Unit` query), and vacuum-sector triangle | [Challenge](comparator/Challenge.lean#L238-L327 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") | [Solution](comparator/Solution.lean#L223-L312 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") |
| Unified `RecoverySystem` law & Two-Regime Failure Dichotomy across pinned Petz (`petzFace`) and pinned all-context Friedman (`logicRecoveryFace` / `logicFace`) instances with both controls | [Challenge](comparator/Challenge.lean#L349-L489 "lean:Headline.unified_petz_and_friedman_adjoint_recovery") | [Solution](comparator/Solution.lean#L357-L497 "lean:Headline.unified_petz_and_friedman_adjoint_recovery") |
| Operational `treeQueryFace` protocols (Baire, Kleene, universal König), operational + Choi HaPPY four-quadrant bounds, constructive `Π⁰₃` Skolem extraction, and zero-decoupling internal `clEnv \ natEnv` separations (Baire, Kleene leftmost coordinates, depth modulus) | [Challenge](comparator/Challenge.lean#L527-L672 "lean:Headline.four_quadrant_horizon_and_pure_logical_petz") | [Solution](comparator/Solution.lean#L525-L670 "lean:Headline.four_quadrant_horizon_and_pure_logical_petz") |
| Native `Incomplete` checker-stack face recovery (`natEnv` vs. `clEnv` boxed/`Σ₁` equivalence, `lemBot` separation, normalization ↔ transfer, unique fiberwise-least `RecoverySystem` pullback, and `Commutes` vs. `transfer` obstruction) | [Challenge](comparator/Challenge.lean#L694-L767 "lean:Headline.incomplete_checker_stack_face_recovery") | [Solution](comparator/Solution.lean#L751-L824 "lean:Headline.incomplete_checker_stack_face_recovery") |
| Genuine quantum-reference catalysis (`berta_uncertainty_lower_bound`, arbitrary-basis classical equality, Bell zero-saving control, kernel-certified `refBudget cliffU cliffRefWitness < 6075/10000 ≤ unassistedPrice cliffU`, and `refAccessFace` subalgebra hierarchy) | [Challenge](comparator/Challenge.lean#L795-L853 "lean:Headline.quantum_reference_catalysis_beats_unassisted") | [Solution](comparator/Solution.lean#L861-L919 "lean:Headline.quantum_reference_catalysis_beats_unassisted") |
| Quantum-reference gain mechanisms (KD perturbation family & `refAccessSystem` observability, ALT ladder bounds, Lieb-concavity no-gain rules, finite-level saving and level-2 controls, two commutator mechanisms, and global `SO(9)₂` price + universal KD-independent minimizer classification) | [Challenge](comparator/Challenge.lean#L903-L1086 "lean:Headline.quantum_reference_gain_mechanisms") | [Solution](comparator/Solution.lean#L949-L1132 "lean:Headline.quantum_reference_gain_mechanisms") |
| Coprime-modulus catalysis (`3, 4 → 6` vs. immune order-192 twin & decoupled `GL23Pullback × C₃` across `{4} ⊂ {3, 4} ⊂ {3, 4, 12}`), silent-clock reindexing invariance, capped stream forwarding on `feedbackLoopFace`, exact joint repair-and-lift price law (`D ≥ 1` vs. `D ≥ k + 4` on `asymCycleGraph`), equal-cap control, and `recipSys` disturbance-bound test | [Challenge](comparator/Challenge.lean#L1150 "lean:Headline.coprime_and_clock_catalysis") | [Solution](comparator/Solution.lean#L1206 "lean:Headline.coprime_and_clock_catalysis") |
| Gödel–Heisenberg read–move reciprocity on `Synora.Face`: `O(λ)` Duhamel disturbance bounds through the first differing read, optimal free dwell and repeated passive kicks, clock starvation and hole prediction, and trace-preserving logical frames | [Challenge](comparator/Challenge.lean#L1544 "lean:Headline.godel_heisenberg_read_move_reciprocity") | [Solution](comparator/Solution.lean#L1532 "lean:Headline.godel_heisenberg_read_move_reciprocity") |
| Fixed-cycle abelian compaction (`fixedCycleSystem ≡_F compactedInteriorSystem`), synchronous 1-room fiber interior (`syncInteriorSystem`), cover functoriality, variable-word representative-support recovery, degree-2 Bockstein splitting covers (`2^{v₂(N)}` floor), spatial covers, two-clock compression, and abelian wall | [Challenge](comparator/Challenge.lean#L2529 "lean:Headline.exact_abelian_compaction") | [Solution](comparator/Solution.lean#L2590 "lean:Headline.exact_abelian_compaction") |
| Cliff A commutator dichotomy, observable marked-transport rigidity (`transportFace`), causal realization walls (single-clock, finite-support `MGSys`, arbitrary `HFrame`, evolving `Holes.Mutual`), and countable two-clock tape realization | [Challenge](comparator/Challenge.lean#L3035 "lean:Headline.cliff_a_commutator_dichotomy") | [Solution](comparator/Solution.lean#L3084-L3513 "lean:Headline.cliff_a_commutator_dichotomy") |

## Documentation

- [Interactive Faces, Feedback Memory, and Read–Move Reciprocity](docs/interactive-faces.md) — face coalgebras, protocol strata, feedback memory taxonomy, quantum read–move reciprocity, Duhamel disturbance bounds, clock starvation, and trace-preserving logical frames.
- [Unified Adjoint Recovery and Horizon Quadrants](docs/adjoint-recovery-and-horizons.md) — `RecoverySystem` law across Petz and Friedman translation, four-quadrant tree and HaPPY horizon bounds, constructive `Π⁰₃` Skolem extraction, and native `Incomplete` checker-stack recovery.
- [Multi-Currency Reference Catalysis](docs/reference-catalysis.md) — quantum-reference catalysis (`cliffU` certificate and `refAccessFace`), KD dependence, ALT ladders, Lieb concavity, double-trine and `SO(9)₂` global resolution, coprime-modulus catalysis, and clock catalysis.
- [Spacetime–Gauge Compaction, Commutator Dichotomy, and Quantum/Hopf Horizons](docs/compaction-and-horizons.md) — exact abelian compaction and Bockstein covers, observable transport rigidity, causal walls vs. countable two-clock tape, three-tier Epistemic Bell hierarchy, and the `D₄ / Q₈ / H₈` Hopf horizon.
- Structured findings live in [`docs/Blueprint.lean`](docs/Blueprint.lean) and export to [`docs/findings.json`](docs/findings.json).

## Layout

| Path | Contents |
| --- | --- |
| [`Synora/Basic.lean`](Synora/Basic.lean), [`Synora/Face.lean`](Synora/Face.lean), [`Synora/Feedback.lean`](Synora/Feedback.lean) | Interactive face coalgebras, protocol strata, bisimulation, `RecoverySystem`, three-regime feedback taxonomy |
| [`Synora/ReadMove.lean`](Synora/ReadMove.lean), [`Synora/ReadMoveReciprocity.lean`](Synora/ReadMoveReciprocity.lean), [`Synora/ReadMoveDisturbance.lean`](Synora/ReadMoveDisturbance.lean), [`Synora/ReadMoveClosure.lean`](Synora/ReadMoveClosure.lean) | Quantum read–move reciprocity, Duhamel bounds, conserved flux vs. clock splits, clock starvation, logical frames |
| [`Synora/AdjointRecovery.lean`](Synora/AdjointRecovery.lean), [`Synora/IncompleteFace.lean`](Synora/IncompleteFace.lean), [`Synora/HorizonQuadrants.lean`](Synora/HorizonQuadrants.lean), [`Synora/InternalHorizon.lean`](Synora/InternalHorizon.lean) | Unified Petz/Friedman recovery, `Incomplete` checker-stack face, four-quadrant tree/HaPPY and internal horizon bounds |
| [`Synora/QuantumCatalysis.lean`](Synora/QuantumCatalysis.lean), [`Synora/QuantumCatalysisCert.lean`](Synora/QuantumCatalysisCert.lean), [`Synora/QuantumGain*.lean`](Synora/QuantumGainSO9.lean), [`Synora/SO9Cert/`](Synora/SO9Cert/Core.lean) | Berta bound, `cliffU` certificate, KD criterion, ALT ladders, Lieb concavity, SOS/witness certifications, global `SO(9)₂` proof |
| [`Synora/CoprimeCatalysis.lean`](Synora/CoprimeCatalysis.lean), [`Synora/ClockCatalysis.lean`](Synora/ClockCatalysis.lean) | Coprime-modulus catalysis hierarchy and asymmetric-cycle clock catalysis |
| [`Synora/AbelianCompaction.lean`](Synora/AbelianCompaction.lean), [`Synora/BocksteinCover.lean`](Synora/BocksteinCover.lean), [`Synora/CliffA.lean`](Synora/CliffA.lean), [`Synora/CliffACausal.lean`](Synora/CliffACausal.lean) | Abelian compaction, `2^{v₂(N)}` Bockstein covers, marked-transport rigidity, causal walls, countable two-clock tape |
| [`Synora/EpistemicBell.lean`](Synora/EpistemicBell.lean), [`Synora/HopfHorizon.lean`](Synora/HopfHorizon.lean) | Three-tier Epistemic Bell hierarchy and `D₄ / Q₈ / H₈` Hopf horizon |
| [`comparator/`](comparator/Challenge.lean) | Independent Comparator challenge and solution modules for all fourteen headlines |
| [`recon/`](recon/hopf_horizon.py) | Exploratory numerical recon and certificate-generation scripts (discovery evidence only, distinct from Lean proofs) |

## Building and Verification

Requires a Nix development shell (or Lean matching [`lean-toolchain`](lean-toolchain)):

```nu
nix develop -c lake exe cache get
nix develop -c lake build Synora comparator.Solution --wfail
nix develop -c lake build comparator.Challenge
nix develop -c lake env lean --trust=0 comparator/axiom-audit.lean
nix develop -c math-docs check --built
nix develop -c math-verify
nix flake check
```

Or run the bundled check task:

```nu
nix develop -c nu tasks.nu check
```

Licensed under the [Apache License 2.0](LICENSE). [Formalization metadata](comparator/formalization.yaml).
