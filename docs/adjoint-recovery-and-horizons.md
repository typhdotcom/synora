# Unified Adjoint Recovery and Horizon Quadrants

This guide unifies quantum Petz recovery (from
[`Anamnesis`](https://github.com/typhdotcom/anamnesis)) and constructive–classical
Friedman `A`-translation (across propositional logic and
[`Incomplete`](https://github.com/typhdotcom/incomplete)) under a single
`RecoverySystem` interface over `Synora.Face`. It proves the shared two-regime failure
dichotomy, exhibits all four horizon quadrants separating information sufficiency from
constructive and modulus sufficiency (across recursive trees and
[`Parallaxis`](https://github.com/typhdotcom/parallaxis)'s HaPPY tree channel), and
characterizes recovery on the native `Incomplete` checker-stack face.

## Unified `RecoverySystem` Law

A `RecoverySystem` in [`Synora/Basic.lean`](../Synora/Basic.lean) pairs an exterior
family with a faithful observation face and a recovery map `R`. The universal laws in
[`Synora/Face.lean`](../Synora/Face.lean) show that exact recovery (`R(x) = x`) fails
by exactly two exhaustive regimes: Regime I (recovery does not even reproduce the face
observation) and Regime II (recovery reproduces the face, but distinct exteriors share
the same face transcript).

<!-- finding:adjoint_recovery -->

Quantum Petz recovery and propositional Friedman `A`-translation instantiate a single
`RecoverySystem` law over `Synora.Face`, satisfying the same two-regime failure dichotomy
between non-commuting face reproduction (Regime I) and distinct fiber elements sharing
the same face transcript (Regime II).

<!-- /finding -->

In [`Synora/LogicDefs.lean`](../Synora/LogicDefs.lean) and
[`Synora/AdjointRecovery.lean`](../Synora/AdjointRecovery.lean), both pinned
non-constant instances are constructed and tested against both controls
([challenge](../comparator/Challenge.lean#L349-L489 "lean:Headline.unified_petz_and_friedman_adjoint_recovery") /
[solution](../comparator/Solution.lean#L357-L497 "lean:Headline.unified_petz_and_friedman_adjoint_recovery")):

- **Quantum Petz instance (`petzFace`):** reproduces the two marginals iff `Theta` is
  star-normal (Regime I witness: `Anamnesis.Models.wState`), and recovers the joint
  state iff it is Markov (Regime II witness: independent vs. correlated fair bits).
- **Propositional Friedman instance (`logicRecoveryFace`):** combines `¬¬`-shadows
  with a global classical-validity bit so the recovery map is pinned to Friedman's
  `A`-translation across all contexts, with Regime I at `lem0` and Regime II separating
  `[¬¬p₀]` from `[p₀]`.

## Four-Quadrant Horizon Theorem

Information sufficiency at an infinite horizon (`ΔD_∞ = 0` or classical uniqueness of a
branch) does not imply constructive recovery or a computable convergence modulus.

<!-- finding:four_quadrants -->

Operational `treeQueryFace` protocols and the HaPPY radial tree channel exhibit all four
quadrants separating information sufficiency from constructive/modulus sufficiency across
Baire `Π⁰₁` singletons, Kleene leftmost paths, König trees, constructive `Π⁰₃` Skolem
extraction, and internal `clEnv \ natEnv` separations.

<!-- /finding -->

The [horizon quadrant proofs](../Synora/HorizonQuadrants.lean) and
[internal horizon proofs](../Synora/InternalHorizon.lean) establish all four regimes
([challenge](../comparator/Challenge.lean#L527-L672 "lean:Headline.four_quadrant_horizon_and_pure_logical_petz") /
[solution](../comparator/Solution.lean#L525-L670 "lean:Headline.four_quadrant_horizon_and_pure_logical_petz")):

- **Tree query protocols (`treeQueryFace`):** a universal `T`-independent König decoder
  reconstructs finitely branching trees with a unique path, whereas neither a computable
  Baire `Π⁰₁` singleton nor a Kleene binary tree's leftmost branch admits a computable
  reconstruction protocol.
- **HaPPY radial tree channel:** in `Parallaxis.Quantum.iidHappyTreeChannel`, exact
  discriminating transcript errors and two-sided uniform Choi bounds exhibit all four
  combinations of operational convergence and computable convergence modulus.
- **Internal `Incomplete` horizon:** `Nat.Primrec ↔ Incomplete.PR` is proved both ways;
  constructive `Π⁰₃` Skolem extraction holds in `natEnv`, while identical compiled
  witnesses for halting-depth convergence modulus, Baire branch coordinates, and Kleene
  leftmost coordinates are provable in `clEnv` and unprovable in `natEnv`.

## Native `Incomplete` Checker-Stack Recovery

On [`Synora/IncompleteDefs.lean`](../Synora/IncompleteDefs.lean) and
[`Synora/IncompleteFace.lean`](../Synora/IncompleteFace.lean), the bounded-arithmetic
checker-stack face exposes both provability queries and a global classicality bit.

<!-- finding:checker_stack_recovery -->

On the native `Incomplete` checker-stack face, `natEnv` and `clEnv` coincide on boxed and
`Σ₁` queries yet separate at depth-0 `lemBot`; recovery is pinned uniquely as the
fiberwise least theory, with normalization matching transfer and separating from
commutation.

<!-- /finding -->

Verified in
[challenge](../comparator/Challenge.lean#L694-L767 "lean:Headline.incomplete_checker_stack_face_recovery") /
[solution](../comparator/Solution.lean#L751-L824 "lean:Headline.incomplete_checker_stack_face_recovery"),
`natEnv` and `clEnv` are operationally equivalent on boxed and `Σ₁` queries yet
separated at depth-0 `lemBot`, normalization is equivalent to transfer across the
stack, the pinned `RecoverySystem` pullback is uniquely characterized as the fiberwise
least theory (with Regime I at `clEnv` and Regime II separating `natEnv` from
`natEnv + lemBot`), and `Commutes` separates from `transfer` in both directions.
