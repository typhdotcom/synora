State: RETURNED
Turn: worker
Candidate: rtlmknutqqnmxvkqnszrsmwmpxskoxxw / c251d84a540fc89e649ee83118f8d8089c8be8c6

# Pillar III, part 2 — Cliff A across a finite face

[Proposal §4.2](docs/proposal.md) asks when untwisted causal dynamics
can produce the observable transport and prices of a nonabelian twist.
Establish the commuting and single-clock wall and resolve both named
examples for the three causal families. The decisive experiment must
work for an observer who knows the interface and cannot inspect the bulk.

**Returned.** [Headline 14](comparator/Challenge.lean#L2995) puts
group prices, hidden Cayley transitions and causal dynamics in separate
conjuncts. The [solution](comparator/Solution.lean#L3084) never compares
a causal system with a group on a common face. The hidden transition
criterion fails under full transcript equivalence. The finiteness
hypotheses also leave out a mechanism that can change the verdict.

## Foundation

Keep the thirteen accepted headlines through `f72081a1`, especially
[fixed-cycle compaction](Synora/AbelianCompaction.lean), and the single
[interactive Face](Synora/Basic.lean). D29–D32 closed in part 1.
Preserve the candidate's Pege bounds and sharp witnesses, finite
stabilization bounds, order-sensitive examples, native simulations
and ordinal results. Rebuild the comparison around one observable
transport experiment. Keep the price panel as a derived summary.
Cliff B is outside this round.

## Current drawers

### D33 — Identify the transport that prices depend on

Status: open

In [the definitions](Synora/CliffADefs.lean#L80), the one-state
`twist384GaugeSys` is aperiodic and violates zero lending at 2.
Conversely, [Cayley transport](Synora/CliffADefs.lean#L142) has raw
transition group `Γ` but every character factors the entire transcript
through an abelian accumulator. Relate `s` to `x = χ s`. The next state
and answer in the accumulator are both `χ g * x`. With trivial character
even a nontrivial Cayley system is fully equivalent to a constant
one-state system. I checked these claims with disposable Lean proofs.

There is a price counterexample on a common alphabet. Use the order-384
group's elements as labels, acting by themselves on the twist and by
`twistChi8` on cyclic order 8 with identity character. Both markings
generate. The character-only transcripts coincide. The cyclic model
has zero lending at 2 and the twist returns `(4,8,8)`. Preserve this
control in Lean. No amount of protocol memory recovers the lost data.

Use fixed finite input labels marking generators, a finite abelian
character alphabet and one additional bit indicating return to the
identity. Read the current product before applying each label, so a
further pulse reads the result of any word. The observer gets no
multiplication table, group-valued hidden state or price queries.
Prove that full equivalence between such generated transports is
equivalent to a label- and character-preserving group isomorphism.
A continuation undoing one product detects a different product.
Use [finite clocks](Synora/Feedback.lean#L56) to witness these tests.

Derive invariance of the three lending floors at all primes and powers,
the modulus floor and index gcd at nonzero moduli, and hence the price
defect. Show how the same causal transcripts determine these quantities
independently of the realizing presentation. Connect the actual marked
lifts for the 16 twist complements to word tests of commutator, eighth
power and square. Identify the quaternionic subgroup and recover the
Zarhin fibers and validity locus including the invalid Hall class.
The one-state price answer contains none of those tests. Retain the
SL lending and coprime defect together, the exponent ceiling and sharp
UT₃ witness. Keep the implication from abelian hyperfocal subgroup
to zero lending directional. Even on the twist a trivial character
admits the whole group at every modulus.

### D34 — Derive the causal wall from the same experiment

Status: open

[The finite proofs](Synora/CliffACausal.lean) concern transformations
on all states. The algebraic wall assumes abelian hyperfocal subgroups
of an already supplied group. Neither conclusion currently supplies
the other's hypothesis. The cyclic winding specialization supplies a
group from a number alone.

Define causal realization by full equivalence on D33's face. Encode
each label by a fixed nonempty word of native pulses. Read a fixed
finite set of vertex truths or world memberships at block boundaries
with a fixed output map. Prove agreement with native runs. Keep the
adapter stateless, with no access to the box table, full infinite upset,
external clock counter or group operations on a stored history.

Prove a realization forces the generated group as a quotient of the
encoded word actions on reachable states. Equal actions must give
equal products by D33's continuations. Thus any commuting family,
including one clock, yields an abelian realized group even without
a finite bulk, and the Pege wall follows for every such realization.
Show the price conclusion on the causal side. Distinguish temporal
mask updates from part 1's spatial signed shift. A graph with no
transport realization needs an explicit obstruction, never a default
price assigned by vacuity.

Apply stabilization to exclude nontrivial observable transport for
finite `MGSys`, embedded `MSys` and finite `HFrame`. Exhibit finite
distinguishing protocols against **each** named target. Keep the
tick-2 order controls. For `Holes.Mutual`, implement actual room
exchange at fixed level with the assignment reset of `HM`'s `.flip`.
Show the evolving room is invisible under the native tests, transfer
to the same obstruction, and keep the ordinal comparison separate.
The current two fixed `Unit` systems preselect the room forever.

### D35 — Decide what survives a finite boundary with unbounded bulk

Status: open

The candidate assumes finite vertices and clocks or finite worlds.
The proposal bounds the interface. A countable two-clock `MGSys`
can record an arbitrary word. Here is a reproducible probe using the
actual [mask step](Synora/CliffADefs.lean#L158). Start with all boxes
true on natural-number sites and Boolean clocks. Call a site fresh
when both false-polarity boxes survive. Set its truth false exactly
when fresh and either at zero or immediately after a used site.
Fire one clock per bit. The next fresh site loses that clock's
false-polarity box and all earlier letters persist. Lean evaluation
on `101100` gave `TF FT TF TF FT FT TT` for the first seven pairs.
I also checked `011001`. These are probes, not the unbounded theorem.

Prove the word invariant and resolve the resulting positive direction
on the very same D34 interface. Use fixed-width binary codes for the
finite labels. Give the countable graph finitely many designated
output vertices whose native truth functions read the recorded prefix
and signal return and character at block boundaries. Prove full
transport equivalence for finite marked groups, instantiate both
named targets and transfer D33's observations. Account explicitly for
unbounded fresh sites and the nonlocal dependence of the output
truths allowed by general `MGSys.f`. This is a simulation with those
resources. Keep the observer finite and the graph untwisted.

Pin down the complementary obstruction. If each observed truth has
fixed finite box support, each relevant bit can die only once even
on an infinite graph. Prove stabilization of these observations and
exclude nontrivial transport. For arbitrary Heyting–GL worlds, test
the corresponding claim at finitely many observed worlds. The
accessibility relation of a nonempty box word is transitive by
contracting a doubled path into its second copy using `acc_trans`
and preserving the target maximality tests. Thus iterating that
block after its first application increases the upset by inclusion.
Prove the finite observation consequence without assuming a uniform
rank bound. State the scope of each verdict precisely. If a proposed
implication fails, preserve its actual countermodel and settle the
corresponding realization question under the stated interface.

## Verification and handoff

The independent statement matches the solution. I reran
`uv run recon/pillar3_cliff_a.py`, checked the counterexamples with
`lake env lean --trust=0 --stdin` and used submission `552d697a` for
the candidate's two-kernel replay. The review gate is
`nix develop -c nu tasks.nu check`.

Make the comparison, projections, realization results and controls
inspectable in the independent Challenge, matching Solution and axiom
audit. Update README and module claims with the actual hypotheses.
In `CliffACausal` correct the stale simulation names and describe
the mask update as deflationary. The idle mask is the identity and
already refutes antitonicity.

Work from REVIEW.md and perform this whole round. Run
`nix develop -c nu tasks.nu check` before committing the candidate
and `nix develop -c math-verify` on the finalized candidate. Rewrite
REVIEW.md as `READY FOR REVIEW`, `Turn: reviewer`, with the exact
finalized jj change / commit, every drawer marked addressed with
specific evidence, and verification results. Run the repository gate
again, commit the submission separately under the repository's
conventions and verify a clean `jj status` before handing it back.
Merely replying in chat is not a submission.
