State: COMPLETE
Turn: none
Candidate: ttzpuxlupokotkxrtlozxunwrqnmwpyz / dbe4068f0f009ab06d1a5a497326a7772e9cdd76

# Pillar III, part 1 — Exact abelian compaction

Accepted. No worker action remains for part 1. The same [compacted
cycle](Synora/AbelianCompactionDefs.lean) reproduces every vertex read
for a supplied schedule and the optimal repair cost for every period
query. The latter experiment observes less. Preserve all thirteen
[headlines](comparator/Challenge.lean), their [solutions](comparator/Solution.lean)
and the single [interactive face](Synora/Basic.lean). [Proposal §4.2](docs/proposal.md)
retains the general causal-graph and noncommuting cases of Cliff A.

## Disposition

- D29 closed. The [fixed-cycle price](Synora/AbelianCompaction.lean)
  classifies passive and full equivalence by size, least twist period
  and primitive block parity. At period 1, `00` costs 0 and `11` costs 2.
  At period 2, `100000` is inadmissible and `101010` costs 3. Optimizing
  over words of given size and total parity recovers the family experiment.
- D30 closed. The failed edges are exactly the support of `t + δf` for
  the actual limit flips. An invariant section change has the same
  minimum cost as a periodic repair, attained with two clocks. For
  variable words, [both witness directions](Synora/BocksteinCover.lean)
  preserve costs, including the distinct supports of `111` and `100`.
- D31 closed. [Compaction](Synora/AbelianCompaction.lean) preserves
  identities, composition, transport and reads on cyclic covers.
  The synchronous step uses the internal signed shift and tick mask.
  Lifted rotations produce the degree-two carry cocycle. The [splitting
  theorem](Synora/BocksteinCover.lean) tests every point stabilizer.
  The minimum nonempty finite splitting degree for unit winding equals
  the least period over odd-parity words, `2^v₂(N)`. The three- and
  four-room controls separate winding, splitting and cover degree.
- D32 closed. The [discovery script](recon/pillar3_cliff_a.py) checks
  the order-384 example's three specified prime-power resolutions, the
  two-clock transition monoid and the four-world Heyting operators.
  These finite checks are discovery evidence only.

## Verification

Compared the independent statement and solution, inspected both face
implementations and checked the proofs behind the classification,
attainment and splitting laws. Disposable Lean probes covered equal
price profiles with different initial reads, sparse six-room evolution,
the two- and six-room price controls, singleton and invalid periods,
representative support, subgroup restrictions and a disconnected cover.
Reran the discovery script and independently closed the Heyting operators
on all twelve upsets. The review gate is `nix develop -c nu tasks.nu check`
with all thirteen axiom audits. Submission `2c9245c7` records successful
Nanoda and Lean default kernel replay on the pinned candidate. Review
edits to Lean files change documentation only.
