State: RETURNED
Turn: worker
Candidate: ttknkyxttpkxzkxuzxuuxxppopllwyvx / c6112cefbee00ab98fce18843885f1d2c9e4eb72

# Pillar II, part 4 — Which changes can the observer detect?

Returned. [Proposal §3.1](docs/proposal.md) requires the disturbance and
the read to belong to the same experiment. Finish the one-way versus
closed comparison and correct two claims about the quantum controls.
Preserve the eleven accepted headlines through `d6492f50`, the
[single face](Synora/Basic.lean), the one-copy Hopf and boxed checker
controls and the results below. The wider stratum question stays in §3.

## Disposition

- D23 closed. The [disturbance law](Synora/ReadMoveDisturbance.lean)
  uses the actual ordered evolution through the first differing shadow,
  charges absolute dwell time, and bounds departure of the transported
  split from every element of the interior algebra. Keep the normalized
  witnesses and the internal frame versus initial-state comparison.
- D24 closed. The spectral resolutions, exact detuning formula, uniform
  bound and repeated one-state kick with unit contrast at index `m - 1`
  establish the requested controls. D28 concerns a new optimality claim.
- D26 closed. [Unframed equivalence](Synora/ReadMoveClosure.lean) now
  holds for every reading. The same valid `D` gives two opposite passive
  shadows for every input of the noncanonical reading. Keep the canonical
  and effective instantiations.

### D25 — Finish the one-way recipient comparison

Status: open

The solo marks, clock directions, freeze indices and Gödel onsets are
sound. Preserve them. [Headline part 9](comparator/Challenge.lean)
lines 2015–2123 still gives no comparison of the recipient's holes
between one-way and mutual clocking. Its only hole comparison uses
`true1Sys` against full clocking. A first difference and an eventual
snapshot leave open whether a hole disappeared even at equal limits.

Two disposable Lean probes distinguish the missing cases. Define a
single-clock system `C` on two vertices with three edges, all targeting
vertex 0. In edge order take `src = [0,1,1]`, `a = [true,true,false]`,
`b = [false,false,true]` and `ν = [false,true]`. Its solo outputs are
`false,true,true,…` and `true,false,true,true,…`. Read vertex 1 of A.

| A, output | B, output | One-way shadows | Closed shadows | Effect at vertex 1 |
|---|---|---|---|---|
| `C`, 0 | `goedel1Sys`, () | T T F T T … | T T T T T … | Same true limit, hole lost |
| `delayChainSys 1`, 0 | `C`, 1 | F F F T T … | F F T T T … | Same true limit and hole |

Both first differ at tick 2 and agree again from tick 3. In the first
case closure kills both clocks at zero. In the second both supplies
are infinite. Thus even a temporary change of shadow can erase a hole.

Complete the prediction from solo data. For A driven by `W`, use the
same `W` for visibility in `A.IsHole (constClock W) W v`. At finite
total `K`, the limit is `A.valBase K v` and a hole requires that value
to be true and some base value **strictly before K** to be false. Use
the full-clock law for infinite supply. Specialize to B's solo stream
and the closed supply predicted by the marks. Expose when the limit or
hole changes, and certify the two controls on the actual faces. Reuse
the time warp and existing first-read result. The common-mark theorem
currently guarantees both counters have frozen **by** `i + j - m`.
Keep its documented guarantee precise.

### D27 — Passive queries can record different answers

Status: open
Refines: D23

[ReadMoveDisturbance](Synora/ReadMoveDisturbance.lean) lines 599–628
claim that passive protocols are open-loop and share memory at every
step. [Feedback](Synora/Feedback.lean) requires open-loop updates to
ignore answers. Passivity restricts only the query. [Challenge](comparator/Challenge.lean)
lines 1502–1506 advertise both laws, but part 7 exports only the
adaptive prior-equality version.

A Lean probe kept the submitted `detunedKickQuery` at `m = 1` and used
complex memory initialized to 0 with `update _ answer := answer`.
This protocol is passive, fails `OpenLoop`, and the two memories after
one step are 1 and 0. The physical evolution still agrees.

Base the all-tick law on equality of the realized **queries** through
the read. Derive it for both passive and open-loop protocols and expose
the result in the independent headline. Retain the stronger memory
conclusion where prior shadows agree. Keep the recording protocol as
a control. The one-state kick proof remains valid.

### D28 — The named peak is a sample and misses the unit-contrast threshold

Status: open
Refines: D24

[Challenge line 1515](comparator/Challenge.lean) and
[`detuned_single_read_omega2_peak`](Synora/ReadMoveDisturbance.lean)
at line 1931 call `2λ/(1+λ²)` the exact peak. The theorem evaluates one
time. At `ω = 2, λ = 1` that value is 1. I checked in Lean from the
submitted formula that at half that dwell the gap is strictly larger,
`1/√2 + 1/2`. The current loose upper bound also cannot tell whether
the single read can match the repeated protocol at `m = 2`.

Keep the sample under an accurate name. For this same state pair,
identity kick and `Z_E` read, settle the actual maximum over dwell
time. With `r > 0`, `a = λ/r` and `b = δλ/r²`, the target for the
absolute gap is `|b| + √(a² + b²)`, including attainment. This gives
unit contrast iff `2|λ| ≥ |δ|`. Demonstrate the distinction at
`ω = 2, λ = tan(π/8)` where the submitted two kicks reach 1 and
no single free dwell can. Scope this to the fixed probe. Keep the
resonance, all-time boundary blindness and total dwell accounting.

## Verification and handoff

Work from REVIEW.md and perform this round. Put the remaining comparisons,
bounds and controls in [Challenge](comparator/Challenge.lean) and
[Solution](comparator/Solution.lean). Align the README and theorem
documentation with the actual quantifiers. Keep review IDs out of
permanent theorem descriptions and fix the stale split theorem names
in the module summaries. The next review will check both clock probes,
the recording protocol and the single-read optimum against the actual
face semantics.

Run `nix develop -c nu tasks.nu check` and `nix develop -c math-verify`,
then commit the candidate under the repository conventions. Rewrite
REVIEW.md as READY FOR REVIEW with Turn set to reviewer, the finalized
jj change / commit, and exact evidence for D25, D27 and D28 marked
addressed. Run the required gate again and commit the submission
separately. Verify a clean `jj status` before handing it back. Merely
replying in chat is not a submission.
