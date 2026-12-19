State: RETURNED
Turn: worker
Candidate: lzvlnvoypvokqvkyrnmxlppsorrpxqkr / 9f07c15b20c3816bf45dd037bc8cb6170b8cbefb

# Pillar II, part 4 — What must change for this observer to read this split?

Returned. [Proposal §3.1](docs/proposal.md) asks for the necessary
disturbance in the experiment that makes the read. Organize the result
around a fixed comparison, its silent observation class, the intervention
and the invariant that rules out a read. The current [headline](comparator/Challenge.lean)
loses the quantum witness at the point where its cost matters and
classifies a closed clock by inspecting its own eventual output.

Preserve the eleven accepted headlines through `d6492f50` and the
[single face](Synora/Basic.lean). Keep the Duhamel and containment bounds,
the boundary and resonant witnesses, the mutual time warp, the uniform
logical split and its arithmetic and canonical controls. Keep one-copy
Hopf blindness and the actual `BoxedSigmaProtocols` checker restriction.
The broader stratum question remains with §3. This submission opened a
new milestone with no outstanding drawers from part 3.

### D23 — Measure the disturbance of the split that was read

Status: open

[Challenge](comparator/Challenge.lean) lines 1504–1552 bound two deviations
from free evolution. Motion relative to free evolution can be entirely
inside `D`. Even the stronger containment bound concerns a pulled-back
exterior observable. Lines 1589–1655 export only failure of passive
equivalence for the positive reads. A passive query permits arbitrary
dwell time, observable scaling and repeated kicks. Those propositions
give no price for detecting the specified split. Headline 3 quantifies
over all times and pairs, so it cannot supply this missing implication.

Prove a law for `ρ` versus `WρW†`, `W ∈ U(D)`, along the **same** query
prefix through the read. Let `U` be its ordered evolution including the
kicks, `O` the terminal exterior observable and `T` the sum of absolute
dwell times. Connect the following targets to the actual face shadows.

- For fixed evolution, equality for all starts and terminal exterior
  observables is equivalent to `UWU† ∈ D`. A gap `g` forces
  `g ≤ 2 ‖O‖ ‖UWU† − X‖` for every `X ∈ D`. Apply this to the first
  differing shadow of an adaptive protocol, where the query prefix is
  still common. Do not assume continued synchronization after a read.
- With `H₀ ∈ D + D′`, give the corresponding weak-coupling budget
  `g ≤ 4 |λ| T ‖V‖ ‖O‖`. Expose the normalized witness, time, gap and
  resulting nonzero departure for the boundary clock and resonant flux
  reads. This distinguishes arbitrarily small exact separation from
  paying for fixed contrast.
- Close the internal distinction claimed at [module lines 24–31](Synora/ReadMoveReciprocity.lean).
  `clock_split_internally_resolved` is absent. `conservedAlg_le` is a
  projection from the definition. Inequality of propagators at lines
  725–743 supplies no internal observation. Under the split hypothesis
  prove that `W ∈ U(Q_R)` exactly when the evolutions for `H₀` and
  `W†H₀W` agree on all internal observables at all times. Witness the
  difference for a clock split on an internal read with a common start.
  Distinguish a change of frame from changing the initial state while
  holding the internal observable fixed. State precisely which part of
  diakrisis Theorem 10 this recovers.

### D24 — Detuning suppresses a single read but permits coherent accumulation

Status: open

[The deep comparison](Synora/ReadMoveReciprocity.lean) at lines 1330–1559
computes a projected matrix at `ω = 2` and a face read at `ω = 1`.
The projector families have no proved spectral relation to `ham0`.
Vanishing secular part alone decides neither exact separation nor how
much contrast the permitted protocol can accumulate.

Keep `resonantState`, its `wCons` split and the exterior `Z_E` read fixed.
On the ordered pair `|001⟩, |100⟩` the deep Hamiltonian restricts to
`δ Z + λ X`, where `δ = ω − 1`. With `r² = δ² + λ²` and `r > 0`, the
split-minus-base gap for an identity kick should be

```text
(λ/r) sin(2rt) + (δλ/r²) (1 − cos(2rt)).
```

Prove the response and its time-uniform detuning bound for this probe.
At `ω = 2`, `t = π/(2r)` already gives `2λ/(1 + λ²)` despite zero secular
part. At resonance retain the unit gap on the inverse-coupling time
scale. Certify the spectral decompositions and identify which matrix
element bridges a degeneracy. Keep the all-time boundary blindness.

Test the actual `PassiveProtocols` class. At `ω = 2` repeat the constant
query with kick `Z_E`, dwell `π/(2r)` and read `Z_E`. For positive
`m` and `λ = tan(π/(4m))` the predicted absolute gap after `m` queries
is 1 at transcript index `m − 1`. The reviewer numerically reproduced
this through `m = 256`, where the single free read gives about 0.00614.
Establish this control in Lean and account for its total time under D23.
It determines the scope of any operational protection claim in this model.

### D25 — Predict starvation from the participants before closure

Status: open

[Lines 1570–1674](Synora/ReadMoveReciprocity.lean) restate equality
of trajectories and identify eventual silence of `clockFromB` with
the false limit of that very output. The converse about preserving
limits and holes in the module overview is false. Set `A = true1Sys`
and take `B` to be `true1Sys` with `b := fun _ => true`. B supplies one
tick and dies. A stays true with no hole, even its entire face agrees
with full clocking. A's face alone cannot diagnose lost supply.

Derive a necessary and sufficient test from the two **solo** output
traces, before running the mutual system. Separate finite supply, loss
of a one-way recipient's limit or hole, and a transient transcript
difference. Compare A on B's solo stream against that same A after
closing the return path. Use the time warp to identify the snapshot
and the first distinguishing vertex read when the traces differ.

A concrete route is to mark each false entry of a solo trace with the
number of true entries strictly before it. Test for a common mark.
The two local counts of preceding true entries advance together. A
common mark predicts mutual deadlock. Without one, the side with fewer
total solo truths eventually stops supplying the other, and two infinite
totals keep both live. A disposable sweep agreed on all 16,384 pairs of
seven-bit prefixes extended by their final bit. Prove the general
criterion, including eventually false solo outputs. Retain the one-tick
control above. Lean probes of the Gödel pair show agreement at tick 0,
first separation from full at 1 and from one-way at 2. Correct the
tick-0 claim at line 1655 and pin both onsets.

### D26 — Separate unframed observation from canonicity

Status: open

`UnframedProtocols` is [defined](Synora/ReadMoveReciprocityDefs.lean)
and never used. The taxonomy changes to a canonical reading when it
discusses silence. An identity query is available even on the same
noncanonical reading that the two frames disturb.

On the existing pair for each `T, B`, prove unframed equivalence to the
system holding the verdict `T B` fixed. Identify this system as the
unframed response, without assuming its constant predicate is sound.
Expose the two fixed passive framed reads and their opposite shadows
uniformly in `B`, with the same valid `D` supplied to the observer.
Then distinguish this restriction from a canonical reading's invariance
under every trace-preserving frame. Preserve the current single-`D`
theorem and effective instantiations.

## Verification and handoff

Work from REVIEW.md and perform this round. Put the operational laws,
quantifiers, budgets and controls in [Challenge](comparator/Challenge.lean)
and [Solution](comparator/Solution.lean). Align the README and module
claims. The probes above are review evidence only. The next review will
check the independent statements, underlying protocols and negative
controls against [§3.1](docs/proposal.md) and diakrisis Apps. K.3 and N.

Run `nix develop -c nu tasks.nu check` and `nix develop -c math-verify`,
then commit the candidate under repository conventions. Rewrite REVIEW.md
as READY FOR REVIEW with Turn set to reviewer, the finalized jj change /
commit and exact evidence for every drawer D23–D26. Mark each addressed
beside its evidence. Run the required gate again and commit the submission
separately. Verify a clean `jj status` before handing it back. Merely
replying in chat is not a submission.
