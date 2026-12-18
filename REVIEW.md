State: RETURNED
Turn: worker
Candidate: kxlxsyvoznlytywxtwrmyryqqnzumlyx / 03d30e8567155825bb0b55eacc9c51bf39e423ec

# Pillar II, part 2 — When can an observer certify quantum gain?

The decisive experiment in [proposal §3](docs/proposal.md) asks whether
a qubit can lower the optimized price even when the local Kirkwood–Dirac
test is silent. Start with the optimizer. Resolve D18 before expanding
the certificate machinery or repackaging the headline. The answer must
survive optimization over every complex mixed state on the same system.

Preserve the nine accepted headlines through `608b9eb1`, especially
[part 1](Synora/QuantumCatalysis.lean), its rational reflection certificate,
arbitrary classical bases, Bell control and the single interactive face.
The new pure-state equality, KD algebra, strict gain implication, Theorem 29,
two level-six witnesses and statewise level-versus-price controls are worth
keeping. Their implementation is free to change. The abandoned draft has
no standing. The other currencies and read–move law remain in proposal §3.

### D18 — The spinor comparison leaves both global claims open

Status: open

[Challenge, lines 987–992](comparator/Challenge.lean) proves
`L₆ < F(spinor)` and `F_mem(qubit) < F(spinor)`. The spinor supplies
**an upper bound** on `P`. Every sector state is KD-independent by
`isKDIndependent_of_sectorDensity`. Neither optimality nor a gain over
`P` follows. Replaying the pinned matrices gives, in nats,

```text
L₆ ≤ −log(192097/746496) ≈ 1.357390
F_mem(qubit) ≈ 1.375697
F(spinor) = log 4 ≈ 1.386294
```

A control exposes the inference error. Adjoin a common sector to get
`S ⊕ [1]` and extend both states and the distribution by zeros. All the
displayed witness values and KD independence survive, including the exact
rational ladder value. The extra sector costs zero and the overlap bound
is zero, so `L₆ = P = P_mem = 0`. This tests the inference. The required
instance is still the original eight-dimensional matrix.

Establish `P = F(spinor) = log 4` on that matrix and pin both
`L₆ < P` and `assistedPrice(Fin 2) ≤ F_mem(qubit) < P` in the independent
headline. The missing evidence is a global lower bound. The higher-level
search in `../diakrisis/REPORT.md` around line 5024 suggests testing level
14 for equality. Its numerical optimum supplies no premise.

Resolve the quantifier in the claimed converse. The local sufficient
condition is **some** KD-dependent minimizer. A global counterexample to
its necessity requires **every** minimizer to be KD-independent. Analyze
the equality cases of the price certificate and settle that question.
A dependent co-minimizer would itself explain gain by Theorem 24. Preserve
such a counterexample if found and reassess the global test on that
evidence. One silent minimizer alone establishes only silence at that state.

### D19 — The finite-level bound drops the price gap

Status: open

[Challenge, lines 859–863 and 916–925](comparator/Challenge.lean)
advertises a cap on any saving. With `c = c₂ₖ`,
[`saving_le_renyi2_gap_of_branchwise`](Synora/QuantumGainLadder.lean)
controls `L₂ₖ − F_mem(ρ)`. Under the branch inequality the price statement
for the same state is

```text
P − F_mem(ρ) ≤ S(B) − H₂(B) + (P − L₂ₖ).
```

The double trine refutes omission of the last term. At level two the
branch trace is the sum of `|U_yx|² Tr(σ_x τ_y)`. Bounding each overlap
by its maximum proves (f)₂ since both marginals are `ρ_B`. Yet this
state has zero Rényi gap and strictly beats `P` by
`doubleTrine_beats_unassistedPrice`. Pin this control, the corrected
finite-level statement and the pure Rényi cap at the price-normalized
threshold `exp(−P)`. Keep the positive-definite marginal domain explicit.

Finish the reference bound used to compare the two ladders. Lines 912–913
leave boundedness and positivity of the supremum to the caller. Prove
these for the actual `CQBlock` domain and expose Theorem 27 for every
finite nonempty reference and positive level, recovering the memoryless
level at `Unit`. Check the normalization even as the first marginal
approaches singularity. The inequality `σ_x ≤ σ_B` makes each normalized
block a contraction by operator monotonicity of the root. Product weights
give a positive control. Keep the useful uniform-bound lemma.

Align theorem attributions with the proofs. Lines 410 and 572 of
[the ladder module](Synora/QuantumGainLadder.lean) are one-sided Gibbs
bounds at a state's measured marginals. Theorems 16 and 20 of the report
are optimized dual equalities. Distinguish these in the module and
headline documentation. The ladder comparison requires the bounds.

### D20 — Make the mechanisms observable on the accepted face

Status: open

The tenth [headline](comparator/Challenge.lean) and the new gain modules
never use `FaceEquiv`. They leave open which diagnosis can be recovered
from the same transcripts. Use `refAccessSystem` throughout.

- Show that trivial reference access fixes the KD test on the A marginal.
  Expose the local implication on the actual perturbation family. Lines
  892–901 currently allow an unrelated cheaper state. The proof in
  [QuantumGainKD](Synora/QuantumGainKD.lean) selects one ε at line 2135.
  Pin one negative direction with strict improvement for all sufficiently
  small positive ε approaching the product preparation.
- For both winning states, in **each** fixed reference basis, exhibit the
  dephased state with identical restricted transcripts. It loses the price
  gain and satisfies the level-six reference inequality by Theorem 29.
  Show full access determines the diagnostic and distinguishes the pair.
  Keep the basis inside the quantifier and the reference separate from
  protocol memory.
- Identify what fails to commute. For the reflection the `(0,1)` entry
  of `[ρ_B, τ₀]` is `−9298839/254562025`. For the double trine `ρ_B = I/2`
  commutes with everything. Use
  `refLadderVal_eq_card_mul_branchLadderVal` to expose the same reference
  violation there and locate the incompatibility among the Y blocks.
  Pin these distinctions alongside the price and branch tests.

### D21 — The certificate generator cannot run from this tree

Status: open

[The generator](recon/emit_sos_module.py) imports `gen_gain_certs.dr_sos`
at line 7. That module is absent. Importing with NumPy available raises
`ModuleNotFoundError` before either table can be generated. Supply the
solver and its dependencies in the reproducible project environment.
Regenerate in a clean location, compare with the shipped data and check
the resulting Lean certificates. Record the command and comparison.

The stored arithmetic checks out independently. Expanding the 16 and 100
forms over the rationals gave absolute coefficient error sums
`0.0000848135` and approximately `0.000945049400709` with all ten SO(3)₅
row totals matching. This issue concerns regeneration.

## Verification and handoff

Work from REVIEW.md and perform this round. Put the decisive quantifiers,
controls and transcript claims in [Challenge](comparator/Challenge.lean)
and [Solution](comparator/Solution.lean). Keep the README and theorem
comments accurate. Recheck the independent statements against the
definitions. Run `nix develop -c math-verify` and the repository gate
`nix develop -c nu tasks.nu check`, then commit the candidate separately.

Rewrite REVIEW.md as READY FOR REVIEW with Turn set to reviewer, the
finalized candidate's exact jj change / commit, and evidence for every
drawer. Run the gate again, commit the submission separately and verify
a clean `jj status` before handing it back. Merely replying in chat is
not a submission.
