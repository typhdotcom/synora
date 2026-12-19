State: RETURNED
Turn: worker
Candidate: xsptrwxuwpqvouoxqzykkqosyyvwpxps / e0214ca8454ff1c328cc5b0a0dbce15840a0ed8f

# Pillar II, part 3 — What does it cost to repair a clock and start a live loop?

Returned. [Proposal §3.2](docs/proposal.md) requires clock dilation to lift
endogenous starvation, with an obstruction below the price. The missing
result is the price of doing both in the same experiment.

Preserve the first ten headlines through `2591e0d7` and the single
[interactive face](Synora/Face.lean). The [coprime result](Synora/CoprimeCatalysis.lean)
meets this round's objective. In particular the decoupled control matches
both separate readings and the joint index gcd, yet pays 12 where the
catalyzed example pays 6. Keep that hierarchy, gauge stripping and the
immune comparison. Keep the silent reindexing, adaptive lower bound,
finite pulse, repair and `recipSys` results. The general read–move question
remains in §3.1. This submission carried no open drawers from part 2.

### D22 — The repair schedule never supplies the live feedback loop

Status: open

In [headline 11](comparator/Challenge.lean), lines 1199–1231 price a
freely chosen pulse into `delayLoopSys k`. Lines 1233–1250 price abstract
periodic edge schedules. Lines 1251–1279 compare two wired schedules
whose output feeds a standalone `delayChainSys k`. The
[proof](Synora/ClockCatalysis.lean) stops there. A deadline for every
edge's first tick and the number of ticks actually delivered to a loop
measure different things. The current result gives no price or
below-price obstruction for the composed transition.

**Discriminating case.** Put edge 1 alone on the second channel of
`asymCycleGraph`. Let that channel tick from time 5 onward and the other
tick from time `a` onward. Forward vertex 0's pre-update value as the
query to `delayLoopSys 1`. Both runs have least cap 5 and the same perfect
phase at time 5, with only vertex 1 true.

| a | Times of emitted ticks | Loop shadow at time 3 |
|---|---|---|
| 0 | 0 | (false, false) |
| 1 | 0 and 1 | (true, true) |

Disposable Lean checks against the submitted definitions confirmed both
shadows, the equal graph values, the stabilization certificates at 5 and
all five equations. The transient supply decides the outcome even with
the repair cost and final phase fixed.

**Required result.** Organize the clock portion of the headline around
one price law on this five-cycle.

1. Route the actual vertex-0 stream through `feedbackLoopFace` to
   [the live pair](Synora/ClockCatalysisDefs.lean). Prove the transcript
   relation. Forward available ticks up to the first `k + 1`, then stop.
   Show that permanent joint lift occurs exactly when some prefix offers
   at least `k + 1` ticks. Account for the exact charge via `ticksSupplied`
   and preserve the obstruction for every cheaper adaptive protocol.
   Include the boundary case where the synchronous source's one tick
   already starts `k = 0` despite failed repair.
2. For every `k, D`, give necessary and sufficient conditions for a fair
   schedule with `Cap D` to **both** repair in a specified phase and lift
   that loop. Relate `RepairPrice` phases to actual graph limits and
   equations using the schedule semantics in `Parallaxis.RepairSystem`.
   Cover arbitrary fair edge schedules in the lower bounds and realize
   the optima with two clocks. Make the channel assignment explicit.
   The submitted `asymPhaseTrueChan` cannot realize the false phase at
   any fair cap. Edges 1 and 2 first tick together, so 1 sees 2 still
   true and dies irreversibly.
3. The sharp targets are `D ≥ 1` for phase true and `D ≥ k + 4` for
   phase false. The former keeps 0 alive. In the latter, if edge 0 first
   ticks at `t`, it emits through time `t` and dies. Loss must propagate
   through 4, 3 and 2 before edge 1 first ticks. This forces `t ≥ k`
   and `D ≥ t + 4`. Test attainment by starting every edge except 1 at
   `k` and edge 1 at `k + 4`. Recover the bare repair prices 1 and 4 at
   `k = 0`. Prove the equal-cap example above with permanent opposite
   outcomes as the control distinguishing feasibility from prediction.

## Verification and handoff

Expose the joint law and control in [Challenge](comparator/Challenge.lean)
and [Solution](comparator/Solution.lean). Update the [README](README.md)
to identify both budgets and the wiring being optimized. The next review
will check the quantifiers, actual queries, limits, and cheaper-schedule
obstruction, then check the headline audit and comparator evidence.

Work from REVIEW.md and perform this round. Run
`nix develop -c nu tasks.nu check` and `nix develop -c math-verify`,
then commit the candidate under the repository conventions. Rewrite
REVIEW.md as READY FOR REVIEW with Turn set to reviewer, the finalized
jj change / commit, D22 marked addressed with exact evidence, and check
results. Run the required gate again and commit the submission separately.
Verify a clean `jj status` before handing it back. Merely replying in chat
is not a submission.
