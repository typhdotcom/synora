# Spacetime–Gauge Compaction, Commutator Dichotomy, and Quantum/Hopf Horizons

This guide maps the phase boundary trading exterior causal and clock topology for
internal algebraic, cohomological, and quantum twist across `Synora.Face`. It
establishes exact abelian compaction and Bockstein cover splitting, the commutator
dichotomy (`[R, R] ≠ 1`) separating finite-support causal systems from a countable
two-clock tape, the three-tier intrinsic Epistemic Bell hierarchy separating monomial
exteriors from non-monomial quantum bulks, and the active vs. passive `D₄ / Q₈ / H₈`
Hopf horizon.

## Exact Abelian Compaction and Bockstein Covers

A cycle of rooms with local twists can be compacted into a single synchronous room
carrying an internal position coordinate without changing any vertex read under any
tick mask.

<!-- finding:abelian_compaction -->

Every successor ring compacts into an exact face-equivalent 1-room synchronous fiber
interior; period queries recover room count, minimal repeating block length, and parity,
while variable-word odd-parity periods unify at `2^{v₂(N)}` with the minimum rotation-cover
degree splitting the mod-2 Bockstein cocycle.

<!-- /finding -->

[`Synora/AbelianCompactionDefs.lean`](../Synora/AbelianCompactionDefs.lean),
[`Synora/AbelianCompaction.lean`](../Synora/AbelianCompaction.lean), and
[`Synora/BocksteinCover.lean`](../Synora/BocksteinCover.lean) prove exact bisimulation
between the fixed cycle and synchronous fiber interior, show that fair-schedule repair
cost on a repeating period `k ∣ N` is `N / k` (odd block) or `0` (even block) with two
clocks sufficing, prove that all period queries recover exactly `(N, minimal block length, parity)`,
unify the variable-word odd-parity period floor with the `2^{v₂(N)}` minimum rotation-cover
degree splitting the mod-2 Bockstein cocycle, and separate spatial folding from
two-clock temporal compression
([challenge](../comparator/Challenge.lean#L2529 "lean:Headline.exact_abelian_compaction") /
[solution](../comparator/Solution.lean#L2590 "lean:Headline.exact_abelian_compaction")).

## Commutator Dichotomy and Causal Realization Walls

When does a causal clock or modal system realize non-abelian group transport across a
finite face?

<!-- finding:commutator_dichotomy -->

With a return-to-identity bit, full equivalence on `transportFace` classifies finite
generated marked groups up to isomorphism and determines all Pege lending prices; abelian
hyperfocal subgroups force zero lending, finite-support `MGSys`, Heyting–GL frames, and
`Holes.Mutual` cannot realize any nontrivial finite marked group, whereas a countable
two-clock write-once tape realizes every finite marked group including `TwistGamma384`
and `SL(2,3) ∘ C₁₆`.

<!-- /finding -->

[`Synora/CliffADefs.lean`](../Synora/CliffADefs.lean),
[`Synora/CliffA.lean`](../Synora/CliffA.lean), and
[`Synora/CliffACausal.lean`](../Synora/CliffACausal.lean) establish both halves of the
dichotomy
([challenge](../comparator/Challenge.lean#L3035 "lean:Headline.cliff_a_commutator_dichotomy") /
[solution](../comparator/Solution.lean#L3084-L3513 "lean:Headline.cliff_a_commutator_dichotomy")):

- **Observable transport rigidity & lending wall:** a character alone confuses
  `TwistGamma384` with `C₈`, whereas adding the return-to-identity bit classifies
  finite generated marked groups up to isomorphism and determines all
  [`Pege`](https://github.com/typhdotcom/pege) lending floors, modulus floors, index
  gcds, and coprime defects. Abelian hyperfocal subgroups force `μ = ν′ = ν` and zero
  coprime defect; word tests in `TwistGamma384` recover `Q₈` and the `4/6/6` Zarhin
  partition, alongside `SL(2,3) ∘ C₁₆` and `UT₃(ℤ/9ℤ)`.
- **Causal walls vs. two-clock tape:** every realized finite generated group is a
  quotient of reachable label actions. Commuting actions force an abelian quotient
  (including single-clock `MGSys`), fixed finite support `K` yields a discrepancy by
  tick `dK + 1` (and `d(m + 1) + 1` on Heyting–GL frames, tick `1` on `Holes.Mutual`),
  whereas an unbounded countable two-clock write-once tape with a stateless nonlocal
  decoder realizes every finite marked group.

## Intrinsic Epistemic Bell Hierarchy

Every factorized monomial exterior contracts coherence across partial trace and obeys
the face pushforward ledger `log f_F ≤ C_F + A_F + S_F`.

<!-- finding:epistemic_bell -->

Every factorized monomial exterior obeys the face pushforward ledger `log f_F ≤ C_F + A_F + S_F`;
across the three-tier hierarchy (`tomographyFace`, `symmetryTomographyFace`, `epistemicBellFace`),
negative controls show raw and static faces remain blind to monomiality or trivial actions,
while the interactive face unconditionally separates every monomial exterior from the
non-monomial reflection bulk.

<!-- /finding -->

[`Synora/EpistemicBell.lean`](../Synora/EpistemicBell.lean) constructs all three tiers
and both negative controls: raw `tomographyFace` is blind to asymmetry, static
`symmetryTomographyFace` separates fixed-point-free monomial bulks yet remains blind to
`G = 1`, and interactive `epistemicBellFace` unconditionally separates every factorized
monomial bulk (including `G = 1`) from the rational `(3, 4, 5)` reflection bulk even
under `PassiveProtocols`
([challenge](../comparator/Challenge.lean#L132-L207 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") /
[solution](../comparator/Solution.lean#L134-L209 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b")).

## Active vs. Passive Hopf Horizon (`D₄ / Q₈ / H₈`)

[`Synora/HopfDefs.lean`](../Synora/HopfDefs.lean) and
[`Synora/HopfHorizon.lean`](../Synora/HopfHorizon.lean) compare the order-8 groups
`D₄` and `Q₈` against the non-cocommutative Kac–Paljutkin Hopf algebra `H₈` across
`n`-qubit copies.

<!-- finding:hopf_horizon -->

Intrinsic CPTP `D₄`, `Q₈`, and Sweedler Haar-integral `H₈` twirls are all-`n` locally
gauge-equivalent when unaligned and collapse to complete depolarization at `n = 1`; with
aligned copies (`n* = 2`), a constant 1-state passive query separates `H₈` from `D₄ ≡ Q₈`,
and vacuum-sector coherence on `Unit ⊕ Bits 2` separates all three pairs.

<!-- /finding -->

All three twirls satisfy `Anamnesis.IsChannel` (complete positivity under arbitrary
finite ancillas and trace preservation on the full matrix algebra), with `h8Twirl`
proved equal to the Sweedler Haar-integral adjoint action `h8HaarTwirl` for every `n`.
Unaligned copies are locally gauge-equivalent for all `n`, single-copy (`n = 1`) twirls
collapse to complete depolarization, aligned `n = 2` copies separate `H₈` from `D₄ ≡ Q₈`
under a constant 1-state passive query on both singlet and product states, and adding a
vacuum sector (`Unit ⊕ Bits 2`) separates all three pairs (`D₄`, `Q₈`, `H₈`)
([challenge](../comparator/Challenge.lean#L238-L327 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") /
[solution](../comparator/Solution.lean#L223-L312 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon")).

Exploratory scripts for these constructions live in `recon/hopf_horizon.py`,
`recon/hopf_horizon.json`, and `recon/pillar3_cliff_a.py` (discovery evidence only,
separate from the Lean proofs).
