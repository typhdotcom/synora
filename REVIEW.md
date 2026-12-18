State: COMPLETE
Turn: none
Candidate: qolvukqptprzvxroqpmovpknlrllkzpu / 8eb541d7d63b79429af797c70b4c7f74d46da36d

# Pillar II, part 1 — A qubit beats every unassisted mixed state

Accepted. This completes the quantum price comparison. No worker action
remains for part 1. The rest of [Pillar II](docs/proposal.md) remains a
research programme. The abandoned implementation has no standing as a
design or a list of required patches.

## What the observer can establish

For the same two measurements related by the rational reflection
`[[3, 4], [4, −3]] / 5`, the [independent statement](comparator/Challenge.lean)
and [solution](comparator/Solution.lean) establish, in nats,

```text
assistedPrice(Fin 2) ≤ refBudget(cliffRefWitness) < 0.6075 ≤ unassistedPrice.
```

Both budgets charge the state entropy term. The [certificate](Synora/QuantumCatalysisCert.lean)
bounds every complex mixed qubit state using the Bloch disk, including
the effect of the omitted imaginary coordinate. Its independent upper
bound uses the four entropies of one explicit rank-two joint state.
The threshold separates the prices. It gives neither optimum exactly.

The [face](Synora/QuantumCatalysisDefs.lean) returns exact expectations of
product operators. For each fixed reference basis, the witness has a
classical counterpart with the same restricted transcripts and a budget
at least as high as the unassisted price. Full access distinguishes them.
The counterpart depends on the basis. The qubit is a reference register,
separate from the observer's protocol memory.

## Disposition

- D1–D9 remain closed. Preserve the eight accepted headlines and the
  [single face](Synora/Basic.lean).
- D10 closed. The Pege and Parallaxis pins restore the warning-strict build.
- D12 closed. The [general bounds](Synora/QuantumCatalysis.lean) cover
  arbitrary finite nonempty dimensions. A one-dimensional reference
  leaves the price unchanged. Embedding into a larger reference cannot
  raise it. Every classical basis gives exact branch averaging, and
  constant branches reproduce any unassisted budget. For complementary
  qubit measurements the Bell state pays `log 2`, which equals the
  optimum at every nonempty finite reference size.
- D11 and D13–D17 withdrawn as obligations to repair the abandoned draft.
  [Proposal §3](docs/proposal.md) owns the broader questions, including
  the mechanism of quantum gain, the other currencies and the read–move
  law. It retains the clock counterexample and the equal-price group
  comparison as tests of future formulations.

## Verification

The review regenerated all 43 leaves and compared the full partition
and rational data against the Lean tree. Two disposable `--trust=0` probes
confirmed that `checkTree` rejects increasing the first quadratic leaf's
endpoint from 482577 to 482578 and discarding the root box as outside the
disk. The separate 0.6085 exploration in `recon/` supplies no premise.

On the candidate, `nix develop -c math-verify` passed all 40 checks.
Both nanoda and Lean's default kernel accepted the solution.
The verdict passed `nix develop -c nu tasks.nu check`, including the
axiom audit of all nine headlines. The former warning path through Pege's
`ChoiceImmune` and `ChoiceAbelian` and the Parallaxis `RepairPrice` and
`RepairSystem` targets also built under `--wfail`.
