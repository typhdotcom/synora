State: COMPLETE
Turn: none
Candidate: qkporlnypryqpqtqxxvtsukvkoolwukm / 93259fb7056706c6a0058adb3865be0e400a673f

# Pillar III, part 2 — Cliff A across a finite face

Accepted. [Headline 14](comparator/Challenge.lean#L3036) and its
[solution](comparator/Solution.lean#L3084) resolve [proposal §4.2](docs/proposal.md).
Preserve all fourteen headlines and the single [interactive face](Synora/Basic.lean).
No worker action remains for this round.

## Disposition

- D33 closed. [Marked transport](Synora/CliffA.lean) distinguishes a
  product by a finite continuation undoing it. With the return bit,
  full equivalence characterizes marked isomorphism for finite generated
  groups and determines the Pege prices. Without it, the order-384 twist
  and cyclic order 8 agree on character reads despite different lending.
  The two marked lifts generate each of the sixteen complements. Word
  tests recover the quaternionic relations, Zarhin fibers and validity.
- D34 closed. [Causal realization](Synora/CliffACausal.lean) forces the
  group as a quotient of reachable actions. Commuting actions give the
  abelian wall. A single clock realizes cyclic groups on an unbounded
  counter. The native room exchange resets the assignment and stays
  invisible even under adaptive assignment tests. The constant-output
  obstruction uses stay and flip blocks from the closed assignment.
- D35 closed. The [two-clock tape](Synora/CliffADefs.lean) realizes
  both named targets and arbitrary finite marked groups on finite
  alphabets. It consumes fresh sites and computes the group response
  in nonlocal vertex truths. The observer has a stateless decoder.
  Fixed finite support precludes such transport even on an infinite
  graph. Repeated nonempty modal blocks stabilize on finitely many
  observed worlds without a uniform rank bound.

## Verification

Compared the independent statement and solution and inspected the
word, quotient, native simulation, stabilization and tape proofs.
Disposable Lean checks under `--trust=0` derived the twist price
`(4,8,8)` and the SL price `(2,4,4)` and defect `log 2` for arbitrary
finite generated presentations matching the respective tapes. They
also ruled out commuting actions and fixed finite support for all
observed outputs on either tape.

The review corrected a timing claim in README. With one observed
support box, a three-vertex chain returned `true, true, false` at ticks
0 through 2. Support size bounds the number of changes. The separate
distinguishing bound `dK + 1` survives. Lean edits are comments only.

Reran the discovery script. The review gate is
`nix develop -c nu tasks.nu check` with fourteen axiom audits.
Submission `5e1d5ecf` records successful Nanoda and Lean default kernel
replay for the pinned candidate.
