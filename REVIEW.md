State: COMPLETE
Turn: none
Candidate: xwoykznksvvxokvxqrnwosnuynqtsxyw / 7468c0833b5f1fa5ac2d8e5ef809e750332e7aac

# Pillar II, part 2 — When can an observer certify quantum gain?

Accepted. Kirkwood–Dirac dependence at some unassisted minimizer is
sufficient for strict qubit gain. It is unnecessary even when the test
ranges over every minimizer. The [independent headline](comparator/Challenge.lean)
and [solution](comparator/Solution.lean) establish both claims on the
mixed-state prices from part 1.

This completes part 2. No worker action remains for this milestone.
Preserve all ten headlines and the single interactive face.
[Proposal §3](docs/proposal.md) retains the wider reference-algebra
question, the other currencies and the read–move law.

## Disposition

- D18 closed. On [SO(9)₂](Synora/QuantumGainSO9.lean),
  `L₆ < P = L₃₂ = 2 log 2` and the explicit qubit pays strictly less
  than `P`. The strict five-dimensional bound `24998/100000 < 1/4`
  forces every minimizer onto spinor coordinates 6 and 7 in one of
  the two bases. The equality analysis there includes imaginary
  coherences and proves KD independence in both cases. The result
  gives a strict upper bound on the assisted optimum.
- D19 closed. The [reference ladder](Synora/QuantumGainLieb.lean) bounds
  the assisted price at every positive level for finite nonempty
  registers and recovers the unassisted ladder at `Unit`. The
  [branch bound](Synora/QuantumGainLadder.lean) for a positive definite
  reference marginal includes `P − L₂ₖ`. The double trine satisfies
  the level-two branch inequality with zero Rényi gap and still wins.
- D20 closed. [Trivial reference access](Synora/QuantumGainKD.lean)
  fixes the marginal KD test. The local proof uses one fixed direction
  throughout a family converging to the product state. For each
  [winning mechanism](Synora/QuantumGainWitnesses.lean) and each fixed
  reference basis, dephasing preserves restricted transcripts and removes
  both the price gain and the level-six reference violation. Full access
  distinguishes each pair. The reflection has a noncommuting marginal
  and Y block. The double trine has a scalar marginal and noncommuting
  Y blocks.
- D21 closed. Running `uv run --offline --with numpy python recon/emit_sos_module.py --out <temporary-file>`
  reproduced the [SOS tables](Synora/QuantumGainSOSData.lean) byte for
  byte with cached NumPy 2.5.5. A separate run with 2.5.0 also matched.

## Independent checks

I compared the tenth theorem statements and traced the proof through
the level-32 certificate, the extension to singular states and the
minimizer equality cases. With `--trust=0`, the [checker](Synora/SO9Cert/Core.lean)
accepted chunk 8 and rejected three controls independently. They omitted
a vertex witness, reduced an upper endpoint by one unit, and declared
the root empty. Numerical checks on spinor mixtures and 128 complex
reference bases per mechanism supplied additional controls.

A separate SO(9)₂ regeneration yielded 1,703 leaves and 27,837 vertices.
The emitted checker destructures two pairs where the committed checker
uses projections. Chunk 60 split at 72056 instead of 71833, changing
two leaves. All other shards and the assembly matched. Lean accepted
the regenerated chunk with each checker and the vertex unpacking proof
with both definitions. The committed proof checks its own data directly.

The submission reports both Comparator kernels passed. This review
reused that replay, ran targeted Lean probes and the repository gate
`nix develop -c nu tasks.nu check` with all ten headline axiom audits.
