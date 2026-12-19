State: COMPLETE
Turn: none
Candidate: vtwtqrkzsmxrlprkqkumoswxlnymvovk / f26039c804f1d61969f48e7b0fdb214cdc6b9cad

# Pillar II, part 4 — Which changes can the observer detect?

Accepted. No worker action remains for part 4. The [twelfth headline](comparator/Challenge.lean#L1542)
identifies what must change in the experiment that distinguishes a
previously invisible pair. Preserve all twelve [headlines](comparator/Challenge.lean),
their [solutions](comparator/Solution.lean), the single interactive
[face](Synora/Basic.lean), and the one-copy Hopf and boxed checker controls.
[Proposal §3](docs/proposal.md) retains the wider questions about reference
algebras and strata.

## Disposition

- D23 closed. The [disturbance law](Synora/ReadMoveDisturbance.lean)
  bounds the actual shadow gap through the first differing read by both
  departure from the interior algebra and the absolute dwell budget.
  The normalized witnesses and internal frame comparison stand.
- D24 closed. The spectral resolutions, resonance and boundary controls,
  detuning formula and repeated passive protocol with unit contrast at
  index `m − 1` stand.
- D25 closed. [`oneWay_vs_mutual_limit_and_hole_prediction`](Synora/ReadMoveClosure.lean)
  predicts the recipient's limit and hole from solo traces and base values
  for every supply regime. The same clock drives updates and visibility.
  At finite total `K`, a hole requires truth at `K` and a false value
  strictly before `K`. Infinite supply recovers the full-clock verdict.
  Both two-vertex comparisons differ only at tick 2 and converge to true.
  Closing the loop erases the hole in one and preserves it in the other.
- D26 closed. [Unframed equivalence](Synora/ReadMoveClosure.lean) holds for
  every reading. For a sound noncanonical reading, one valid `D` yields
  opposite passive verdicts on every input while preserving ordinal traces.
  The canonical and arithmetic controls stand.
- D27 closed. [`query_sync_prefix_disturbance_law`](Synora/ReadMoveDisturbance.lean)
  needs matching queries through the read. Both passive and open-loop
  protocols qualify at every tick. The passive recording control remembers
  1 and 0 after one step while the ordered unitaries and dwell times agree.
- D28 closed. [`detuned_single_read_optimum_and_threshold`](Synora/ReadMoveDisturbance.lean)
  proves the attained maximum over real free dwell times for the fixed
  state pair, identity kick and `Z_E` read. For `r = √(δ² + λ²) > 0`,
  `δ = ω − 1`, `a = λ/r` and `b = δλ/r²`, the maximum is
  `|b| + √(a² + b²)`. It reaches at least 1 iff `|δ| ≤ 2|λ|`.
  At `ω = 2`, halving the half-period dwell beats the sample for `λ = 1`.
  At `λ = √2 − 1`, two repeated kicks reach 1 where every free dwell falls short.

## Verification

Compared the independent statement with the solution and inspected the
underlying face definitions and proofs. Disposable Lean probes checked both
clock traces and hole cases, zero and sparse supply, passive recording,
negative coupling at the threshold and zero coupling off resonance.
The review gate `nix develop -c nu tasks.nu check` passed, including the
build and all twelve axiom audits. Only the independent challenge file
emitted warnings about imports and proof placeholders. The submission at
`a15ae759` records successful Nanoda and Lean default kernel replay via
`nix develop -c math-verify` on `f26039c8`.
