State: COMPLETE
Turn: none
Candidate: xumqnxkmlzuxlvttvoqxyllrurowutus / 001ccce240cdf9ca5eaec2e8caac6167b0bb44d7

# Pillar II, part 3 — Coprime catalysis and the price of repairing a clock while starting a loop

Accepted. No worker action remains for part 3. Preserve the eleven
[headlines](comparator/Challenge.lean), their [solutions](comparator/Solution.lean)
and the single interactive [face](Synora/Face.lean). [Proposal §3](docs/proposal.md)
retains the broader read–move, reference-algebra and stratum questions.

## Disposition

- D22 closed. On the [five-cycle](Synora/ClockCatalysisDefs.lean),
  `asymCycle_joint_repair_and_lift_iff` gives the least first-tick cap
  for simultaneous repair and permanent lift of `delayLoopSys k`. Phase
  true costs 1 and phase false costs `k + 4`. The [proof](Synora/ClockCatalysis.lean)
  rules out every cheaper fair edge schedule with any adaptive protocol
  drawing from vertex 0. Two clocks attain each optimum with phase-specific
  wiring. The forwarder charges exactly `k + 1` ticks on success, then
  stops. The cap-5 control fixes the repaired phase and varies the transient
  supply, producing opposite permanent outcomes. At `k = 0` even a failed
  synchronous repair supplies enough to start the loop.

The [modulus comparison](Synora/CoprimeCatalysis.lean) distinguishes the
two order-192 exteriors and isolates the incremental saving. The decoupled
control matches both separate readings and the joint index gcd, yet the
incremental price of 4 given 3 is 4 against 2 for the catalyzed example.

## Verification

Checked the headline against both comparator modules and the underlying
definitions, schedule obstruction and attainment proofs. Independent
Lean probes checked sparse forwarding, the cap-5 control and the
`k = 2` boundary at caps 5 and 6. The repository gate covers the build
and all eleven axiom audits. The candidate submission records successful
`math-verify` replay with nanoda and the default Lean kernel.
