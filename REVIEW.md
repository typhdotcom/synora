State: READY FOR REVIEW
Turn: reviewer
Candidate: xwoykznksvvxokvxqrnwosnuynqtsxyw / 7468c0833b5f1fa5ac2d8e5ef809e750332e7aac

# Pillar II, part 2 — When can an observer certify quantum gain?

All four returned drawers (**D18–D21**) are resolved in candidate `xwoykznksvvxokvxqrnwosnuynqtsxyw` (`7468c0833b5f1fa5ac2d8e5ef809e750332e7aac`). All nine accepted headlines through `608b9eb1` are preserved untouched in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean), and the tenth headline `Headline.quantum_reference_gain_mechanisms` pins every strengthened statement, quantifier, control, and `refAccessSystem` transcript claim.

### D18 — `SO(9)₂` global optimization and universal KD-independence of minimizers

Status: addressed

- **Exact global unassisted mixed-state price `P = 2 log 2`:**
  [QuantumGainSO9.lean](Synora/QuantumGainSO9.lean) proves `so9_2_ladderConst_16_le` (`ladderConst so9_2_S 16 ≤ 1 / 4`, line 5219) via the block-symmetry reduction `so9_2_ladderVal_le_V5_V3` (`V₅ ⊕ V₃` with `Z₃` orbit reduction) and a kernel-checked (`decide`, zero `native_decide`) level-32 (`k = 16`) BSP + shifted-`Nat` certificate across 27,837 vertices in [SO9Cert/Core.lean](Synora/SO9Cert/Core.lean), `Synora/SO9Cert/Part0.lean`–`Part7.lean`, and [QuantumGainSO9Data.lean](Synora/QuantumGainSO9Data.lean) (`fullTree_ok`, with generator scripts [gen_so9_cert.py](recon/gen_so9_cert.py) and [emit_so9_data.py](recon/emit_so9_data.py)). Combined with `so9_2_spinorState_noRefBudget`, `so9_2_unassistedPrice_eq` (line 5228) establishes
  `unassistedPrice so9_2_S so9_2_isUnitary = 2 * Real.log 2`.
- **Global loose-level-6 and strict qubit catalysis:**
  `so9_2_level6_lt_unassistedPrice` (line 5244) proves `ladderLevel so9_2_S 3 < unassistedPrice so9_2_S so9_2_isUnitary`, and `so9_2_assistedPrice_lt_unassistedPrice` (line 5251) proves `assistedPrice so9_2_S so9_2_isUnitary (Fin 2) ≤ refBudget so9_2_S so9_2_isUnitary so9_2_qubitWitness < unassistedPrice so9_2_S so9_2_isUnitary`.
- **Universal quantifier resolution (`∀ ρ, noRefBudget = P → IsKDIndependent ρ`):**
  The strict `V₅` margin (`24998 / 100000 < 1 / 4`) yields the per-state mass-defect bound `so9_2_noRefBudget_ge_with_mass` (line 5270): every global minimizer must have `lp * lq = 0`, hence is supported entirely on the spinor subspace `{6, 7}` in either the `X` or `Y` basis. Direct block-entropy classification on `{6, 7}` proves `so9_2_minimizer_isKDIndependent` (line 6245): **every** global unassisted minimizer `ρ : Density (Fin 8)` of `so9_2_S` is Kirkwood–Dirac independent.
- **Pinned in independent headline:** [Challenge](comparator/Challenge.lean#L1070-L1081) and [Solution](comparator/Solution.lean#L1121-L1132).

### D19 — Corrected finite-level bounds, level-2 control, unconditional Theorem 27, and Gibbs attributions

Status: addressed

- **Corrected finite-level price-gap bound, pure Rényi cap, and universal `(f)₂`:**
  In [QuantumGainLadder.lean](Synora/QuantumGainLadder.lean) (explicitly on the positive-definite marginal domain `(traceLeftDensity ρ).val.PosDef`), `price_saving_le_renyi2_gap_add_level_gap` (line 4499) proves
  `unassistedPrice U hU - refBudget U hU ρ ≤ (S(B) - H₂(B)) + (unassistedPrice U hU - ladderLevel U k)` under `(f)₂ₖ`,
  `price_saving_le_renyi2_gap_of_price_threshold` (line 4515) proves the pure Rényi cap `unassistedPrice U hU - refBudget U hU ρ ≤ S(B) - H₂(B)` at threshold `Real.exp (-unassistedPrice U hU)`, and `branchLadderVal_one_le` (line 4533) proves `(f)₂` unconditionally at `k = 1`.
- **Double-trine level-2 control:**
  In [QuantumGainWitnesses.lean](Synora/QuantumGainWitnesses.lean), `doubleTrine_level2_refutes_omitting_price_gap` (line 2336) pins that `doubleTrineState` satisfies `(f)₂` at `k = 1` with zero Rényi gap `S(ρ_B) - H₂(ρ_B) = 0` while strictly beating `unassistedPrice so3_5_S`, refuting any finite-level price bound omitting `P - L₂ₖ`.
- **Unconditional Theorem 27 and `Unit` recovery:**
  In [QuantumGainLieb.lean](Synora/QuantumGainLieb.lean), operator monotonicity of `matPow` and parallel-sum bounds prove `refLadderVal ≤ 1` (`refLadderVal_bddAbove`, line 2645) and `0 < refLadderConst U β k` (`refLadderConst_pos`, line 2651) unconditionally for all finite nonempty `α, β`, unitary `U`, and `k ≥ 1`, removing the caller-side boundedness/positivity hypotheses from `refLadderLevel_le_assistedPrice` (line 2770) while retaining `neg_log_le_assistedPrice_of_refLadderVal_le`. In [QuantumGainLadder.lean](Synora/QuantumGainLadder.lean), `refLadderLevel_unit_eq_ladderLevel` (line 3541) proves `refLadderLevel U Unit k = ladderLevel U k`.
- **Gibbs attributions:**
  [QuantumGainLadder.lean](Synora/QuantumGainLadder.lean), [Challenge](comparator/Challenge.lean), and [README.md](README.md) now explicitly distinguish the one-sided Gibbs lower bounds at a state's measured marginals (`noRefBudget_ge_gibbs_of_posDef`, `refBudget_ge_gibbs`) from the optimized dual equalities of Theorems 16 and 20.
- **Pinned in independent headline:** [Challenge](comparator/Challenge.lean#L934-L984) and [Solution](comparator/Solution.lean#L985-L1035).

### D20 — Mechanisms observable on `refAccessSystem` and explicit commutators

Status: addressed

- **Trivial-access KD invariance and Theorem 24 perturbation family:**
  In [QuantumGainKD.lean](Synora/QuantumGainKD.lean), `refAccess_trivial_preserves_isKDIndependent` (line 1863) proves trivial reference access (`trivialRefAlg β`) fixes `IsKDIndependent` on `traceRightDensity`, and `qubit_gain_family_of_not_isKDIndependent` (line 1879) exposes a single centered negative-curvature direction `G`, a threshold `ε₀ > 0`, and an explicit family `ρ_AB : ℝ → Density (α × Fin 2)` converging to `tensorDensity ρ (sectorDensity 0)` as `ε → 0⁺` with strict gain `refBudget U hU (ρ_AB ε) < noRefBudget U hU ρ` for every `0 < ε < ε₀`. Full-access determination `FaceEquiv (RefAlgebraProtocols (fullRefAlg β)) (refAccessSystem ρ₁) (refAccessSystem ρ₂) ↔ ρ₁ = ρ₂` is also pinned directly in Headline 10.
- **Basis-quantified `refAccessSystem` mechanism for both winning witnesses:**
  In [QuantumGainLieb.lean](Synora/QuantumGainLieb.lean), `dephaseRightDensity_satisfies_refLadder` (line 2854) proves every basis-dephased state preserves positive-definiteness of `ρ_B` and satisfies `(g)₂ₖ` by Theorem 29. In [QuantumGainWitnesses.lean](Synora/QuantumGainWitnesses.lean), `cliffRefWitness_refAccess_mechanism` (line 1979) and `doubleTrine_refAccess_mechanism` (line 2357) prove for **every** unitary basis `V : Matrix (Fin 2) (Fin 2) ℂ` that `dephaseRightDensity V hV ρ` has identical `diagRefAlg V` transcripts on `refAccessSystem`, loses price gain (`unassistedPrice ≤ refBudget`), satisfies `(g)₆` (`refLadderVal ... 3 ≤ ladderConst U 3`), and is distinguished under `fullRefAlg (Fin 2)`.
- **Explicit non-commutativity witnesses and `(g)₆` violation on `doubleTrineState`:**
  In [QuantumGainWitnesses.lean](Synora/QuantumGainWitnesses.lean):
  - `cliffRefWitness_comm_entry` (line 1947): `([ρ_B, τ₀]) 0 1 = -(9298839 / 254562025 : ℂ)` and `ρ_B * τ₀ ≠ τ₀ * ρ_B`.
  - `doubleTrine_comm_and_refLadder_violation` (line 2387): `∀ M, ρ_B * M = M * ρ_B`, `ladderConst so3_5_S 3 < refLadderVal so3_5_S σ τ 3` (via `refLadderVal_eq_card_mul_branchLadderVal`), and `([τ₀, τ₁]) 0 1 = (Real.sqrt 3 / 36 : ℂ)` with `τ₀ * τ₁ ≠ τ₁ * τ₀`.
- **Pinned in independent headline:** [Challenge](comparator/Challenge.lean#L909-L933) and [Challenge](comparator/Challenge.lean#L1011-L1060).

### D21 — Self-contained SOS certificate generator and clean regeneration

Status: addressed

- [recon/emit_sos_module.py](recon/emit_sos_module.py) now contains the self-contained Douglas–Rachford solver `dr_sos` (no missing `gen_gain_certs` import) and `--out <path>` flag, runnable offline with NumPy in the project environment.

- **Regeneration command and comparison:**

  ```sh
  uv run --offline --with numpy python recon/emit_sos_module.py --out /tmp/sos_verify.lean \
    && diff -u Synora/QuantumGainSOSData.lean /tmp/sos_verify.lean \
    && rm -f /tmp/sos_verify.lean
  ```

  Output:

  ```text
  cliffU: 16 forms, tot_err=649247 <= 5000000
  SO(3)_5: 100 forms, tot_err/S_Q = 8.721783e-04 <= 2e-3
  Wrote /tmp/sos_verify.lean (463 lines)
  ```

  `diff -u` exited `0` (byte-for-byte identical to [Synora/QuantumGainSOSData.lean](Synora/QuantumGainSOSData.lean)), and both `cliffU` and `SO(3)₅` SOS certificates compile cleanly in [Synora/QuantumGainSOS.lean](Synora/QuantumGainSOS.lean).

## Verification Evidence

1. **`nix develop -c nu tasks.nu check`** — **PASS (exit 0, 24s):**
   - All 8 flake checks passed (`statix`, `deadnix`, `gitleaks`, `shellcheck`, `actionlint`, `markers`, `docs` / `math-docs check`, `treefmt-check`).
   - `lake build --wfail` compiled `Synora` and `comparator.Solution` with 0 errors, 0 warnings, 0 info messages.
   - `lake env lean --trust=0 comparator/axiom-audit.lean` confirmed all 10 `Headline.*` declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (`Headline.face_bisimulation_sound_and_passive_separation` on `[propext]`).
2. **`nix develop -c math-verify`** — **PASS (exit 0, 19m41s):**
   - `math-docs check`: `54 Total (in 1ms) 51 Unique 54 OK 0 Errors`.
   - `nanoda kernel accepts the solution`.
   - `Lean default kernel accepts the solution`.
   - `Your solution is okay!`
   - *(Note on runtime: `nanoda` verified the solution in ~5.5m across worker threads; Lean's single-threaded default kernel replay of the 27,837-vertex `SO(9)₂` level-32 certificate took ~14m.)*
