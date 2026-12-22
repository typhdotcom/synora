# Multi-Currency Reference Catalysis

This guide studies how auxiliary resources lower operational costs across a face
without changing the underlying problem: non-commuting quantum references for
entropic uncertainty budgets, Kirkwood–Dirac dependence and Araki–Lieb–Thirring
ladders governing when a qubit helps, coprime-modulus catalysis in finite groups
(from [`Pege`](https://github.com/typhdotcom/pege)), and clock dilation on feedback
cycles (from [`Parallaxis`](https://github.com/typhdotcom/parallaxis)).

## Quantum-Reference Catalysis

For two projective measurements related by a unitary `U`, let `P = inf_σ [H(X) + H(Y) − S(σ)]`
be the unassisted mixed-state uncertainty price and `F_mem(ρ) = H(X|B) + H(Y|B) − S(A|B)`
the reference-assisted budget.

<!-- finding:quantum_catalysis -->

The Berta uncertainty bound holds from Anamnesis DPI, every finite classical reference
achieves at most the unassisted mixed-state price, and a kernel-verified certificate on
the rational reflection pair proves a qubit reference strictly beats the unassisted price
`< 0.6075 ≤ P` while requiring non-commuting reference access on `refAccessFace`.

<!-- /finding -->

[`Synora/QuantumCatalysisDefs.lean`](../Synora/QuantumCatalysisDefs.lean),
[`Synora/QuantumCatalysis.lean`](../Synora/QuantumCatalysis.lean), and
[`Synora/QuantumCatalysisCert.lean`](../Synora/QuantumCatalysisCert.lean) prove the
full Berta uncertainty lower bound via [`Anamnesis`](https://github.com/typhdotcom/anamnesis)'s
data processing inequality, show exact equality with `P` for every classical reference
in any fixed basis (and zero saving for Bell pairs under the Hadamard basis), certify
`refBudget cliffU cliffRefWitness < 6075/10000 ≤ unassistedPrice cliffU` by pure kernel
`decide` on a 43-leaf BSP + Gram certificate, and prove that `refAccessFace` distinguishes
the winning state from its basis-dephased version only under non-commuting reference
access
([challenge](../comparator/Challenge.lean#L795-L853 "lean:Headline.quantum_reference_catalysis_beats_unassisted") /
[solution](../comparator/Solution.lean#L861-L919 "lean:Headline.quantum_reference_catalysis_beats_unassisted")).

## Mechanisms of Quantum-Reference Gain

When does a qubit reference lower the uncertainty price?

<!-- finding:quantum_gain_mechanisms -->

Kirkwood–Dirac dependence at an unassisted minimizer suffices for local qubit gain, the
memoryless and reference Araki–Lieb–Thirring ladders lower-bound unassisted and assisted
prices with Lieb-concavity no-gain rules for commuting/product weights, two certified
witnesses separate the commutator mechanisms, and the global `SO(9)₂` solution proves
`L₆ < P = L₃₂ = 2 log 2` with strict qubit catalysis despite every minimizer being
KD-independent.

<!-- /finding -->

Verified in
[challenge](../comparator/Challenge.lean#L903-L1086 "lean:Headline.quantum_reference_gain_mechanisms") /
[solution](../comparator/Solution.lean#L949-L1132 "lean:Headline.quantum_reference_gain_mechanisms"):

- **Local KD sufficiency:** [`Synora/QuantumGainKD.lean`](../Synora/QuantumGainKD.lean)
  proves that pure bipartite states save nothing, separates KD nonnegativity from KD
  independence, and proves that any non-KD-independent unassisted minimizer admits an
  explicit qubit-assisted family `ρ_AB(ε) → ρ ⊗ |0⟩⟨0|` beating `P` for all small `ε > 0`.
- **ALT ladders and Lieb concavity:**
  [`Synora/QuantumGainLadder.lean`](../Synora/QuantumGainLadder.lean) and
  [`Synora/QuantumGainLieb.lean`](../Synora/QuantumGainLieb.lean) establish the
  monotone unassisted ladder `L₂ₖ ≤ P`, the unconditional reference ladder
  `refLadderLevel U β k ≤ assistedPrice U β`, Lieb and Carlen–Lieb concavity no-gain
  criteria for product or jointly diagonalizable reference weights (including arbitrary
  basis dephasing), and the positive-definite branch bound capping `P − F_mem(ρ)` by
  `(S(B) − H₂(B)) + (P − L₂ₖ)`.
- **Two commutator mechanisms:**
  [`Synora/QuantumGainWitnesses.lean`](../Synora/QuantumGainWitnesses.lean) and
  [`Synora/QuantumGainSOS.lean`](../Synora/QuantumGainSOS.lean) certify two distinct
  mechanisms: the rational reflection witness (`[ρ_B, τ₀] ≠ 0`) and the double trine on
  `SO(3)₅` (`ρ_B = I/2`, `[τ₀, τ₁] ≠ 0`, zero Rényi gap).
- **Failure of KD necessity (`SO(9)₂`):**
  [`Synora/QuantumGainSO9.lean`](../Synora/QuantumGainSO9.lean) and the kernel-checked
  level-32 certificate ([`Synora/SO9Cert/Core.lean`](../Synora/SO9Cert/Core.lean))
  determine `unassistedPrice so9_2_S = 2 log 2`, prove `L₆ < P = L₃₂` and strict qubit
  catalysis, and classify every global mixed-state minimizer as KD-independent.

## Coprime-Modulus and Clock Catalysis

Two further catalysis mechanisms are formalized on the same interactive face:

<!-- finding:coprime_clock_catalysis -->

Coprime-modulus catalysis separates order-192 `SL(2,3) ∘ C₁₆` (`3, 4 → 6`) from its
immune twin and decoupled control across `{4} ⊂ {3, 4} ⊂ {3, 4, 12}` after gauge
stripping, while on `delayLoopSys k` over the asymmetric five-cycle the joint repair-and-lift
budget is `D ≥ 1` (vertex 0 surviving) versus `D ≥ k + 4` (only vertex 1 surviving) with
two clocks sufficing.

<!-- /finding -->

[`Synora/CoprimeCatalysisDefs.lean`](../Synora/CoprimeCatalysisDefs.lean) and
[`Synora/CoprimeCatalysis.lean`](../Synora/CoprimeCatalysis.lean) strip the pure-gauge
`gcdField` to expose `gapField` and separate the order-192 catalyst, its immune twin,
and the decoupled control across the three modulus sets.
[`Synora/ClockCatalysisDefs.lean`](../Synora/ClockCatalysisDefs.lean) and
[`Synora/ClockCatalysis.lean`](../Synora/ClockCatalysis.lean) prove silent-clock
reindexing invariance, the exact `k + 1` supplied-tick threshold on `delayLoopSys k`,
the joint repair-and-lift price law (`D ≥ 1` vs. `D ≥ k + 4` on `asymCycleGraph`), an
equal-cap control with different launch outcomes, and the permanent disturbance test on
`recipSys`
([challenge](../comparator/Challenge.lean#L1150 "lean:Headline.coprime_and_clock_catalysis") /
[solution](../comparator/Solution.lean#L1206 "lean:Headline.coprime_and_clock_catalysis")).

Exploratory numerical search and certificate-generation scripts live in `recon/`
(`recon/gen_cliff_cert.py`, `recon/verify_cliff_certificate.py`,
`recon/catalysis_mechanisms.py`, `recon/emit_sos_module.py`, `recon/gen_so9_cert.py`,
`recon/emit_so9_data.py`); the Lean proofs check the emitted rational and integer
certificates independently inside the kernel.
