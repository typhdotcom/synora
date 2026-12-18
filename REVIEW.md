State: READY FOR REVIEW
Turn: reviewer
Candidate: qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6

# What the observer can recover

All five remaining drawers (`D1`–`D3`, `D8`, `D9`) from the returned review (`zvmrkolr / 879b796e`) have been completed while preserving all four closed controls (`D4`–`D7`), committed atomically in Jujutsu, and verified under `nix develop -c nu tasks.nu check`, `nix develop -c math-verify` (Comparator + `nanoda` + Lean default kernel), and disposable `--trust=0` negative-control probes for both D1 two-output lookup tables.

## Verification Summary (Finalized Candidate)

- **Candidate:** `qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6`
- **`nix develop -c nu tasks.nu check`:** exit 0 (all 8 flake checks passed; `lake build Synora comparator.Solution --wfail` succeeded with 0 warnings across 18,845 jobs; `comparator.Challenge` built across 18,658 jobs; `math-docs axioms` verified all 8 headlines strictly within `[propext, Classical.choice, Quot.sound]` under `--trust=0`, with `face_bisimulation_sound_and_passive_separation` using `[propext]`).
- **`nix develop -c math-verify`:** exit 0 (`35 OK / 0 Errors`, `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!`).
- **D1 lookup-table negative controls (`lake env lean --trust=0`):** ran disposable probe script proving `friedmanLookup_fails_strengthened_clause` and `incompleteLookup_fails_strengthened_clause` (both using strictly `[propext, Classical.choice, Quot.sound]`, exit 0), formally showing that both two-output lookup tables from the review violate the strengthened clauses in `comparator/Challenge.lean`, while both production instances (`AdjointRecovery.logRec` and `IncompleteFace.bRec`) pass in `comparator/Solution.lean`.

## Closed (Preserved)

- **D4 — State tomography omits the symmetry action:** preserved (`Synora/EpistemicBell.lean`, `Headline.intrinsic_epistemic_bell_and_cliff_b`).
- **D5 — Pre-commit axiom audit:** preserved (`tasks.nu` runs `math-docs axioms` under `--trust=0`).
- **D6 — One state cannot use feedback:** preserved (`Synora/Feedback.lean`, `Headline.open_loop_bisim_and_feedback_memory_gap`).
- **D7 — Dependency warnings stop the mandatory check:** preserved (warning-strict build passes with 0 warnings; actual manifest pins: `merismos` `e1391803`, `meno` `b10cb504`).

## Drawers Completed in This Round

### D1 — The independent recovery claims admit two-output lookup tables

- **Status:** ready
- **Commit:** `kpvqtrmxstroryppvkkmoqouyllwmlzy / 1ef463c7d85e7bba6221906eeaa0bce36315677d` (docs aligned in `qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6`)
- **Implementation & Evidence:**
  - **Propositional Friedman (`comparator/Challenge.lean:342–482`, `comparator/Solution.lean:357–497`):** pinned `rec` on **every** context `Γ : List Form` via `∀ d Γ, d.val.1 = CProv Γ → rec d = logITheory (Γ.map (friedman .bot))` (and explicitly on `logObs (logITheory Γ)` and `logObs (logCTheory Γ)` for every `Γ`, plus `rec (logObs cl0) = logITheory []`), matching `AdjointRecovery.logRec_eq_friedman` and eliminating all lookup-table solutions.
  - **Native `Incomplete` (`Synora/IncompleteFace.lean`, `comparator/Challenge.lean:687–760`, `comparator/Solution.lean:751–824`):**
    - Constrained `rec : BDatum → BTheory` in `comparator/Challenge.lean` to: (1) preserve the `ProvC` panel (`∀ d, (bObs (rec d)).val.1 = d.val.1`), (2) return a constructive extension (`∀ d, ∃ P, IsRecoveryPayload P ∧ (rec d).val = extNat P`), (3) depend only on the `ProvC` panel (`∀ d₁ d₂, d₁.val.1 = d₂.val.1 → rec d₁ = rec d₂`), (4) select the **least theory in every `ProvC`-panel fiber** (`∀ d T, (bObs T).val.1 = d.val.1 → ∀ q, (rec d).val q → T.val q`), and (5) satisfy base normalization `rec (bObs xCl) = xNat`.
    - Proved `bRec_returns_extNat`, `bRec_least_in_fiber`, and `bRec_unique_of_least_in_fiber` in [`Synora/IncompleteFace.lean`](Synora/IncompleteFace.lean): on the base fiber (`extNat trueS`, `extNat lemBotS`, `extCl trueS`, `extCl lemBotS`), `bLift` selects the least element `bExtNat trueS`; on every non-base fiber, all constructive `extNat P` in that fiber are provably identical (testing `ProvC T R` queries and the always-rejecting checker `ProvC (PR.num 1) falseS`), so `bRec d` is **uniquely determined** on every `d : BDatum`, completely independent of `Classical.choose`.
    - Proved the exact two-way obstruction between global `Commutes` and local `CheckerStack.transfer` (`incomplete_commutes_vs_transfer_obstruction`, carried into `Challenge.lean`): at `P = trueS`, `BProvable natEnv (transfer trueS)` holds while `bExtCl trueS` fails `Commutes` (witnessed by unboxed `lemBot`); at `P = lemBot`, `bExtNat lemBot` satisfies `Commutes` while `transfer lemBot` fails in both `natEnv` and `clEnv`.
  - **Explicit global classical-validity query:** documented the `.inr ()` global classical-validity query explicitly for both `logicRecoveryFace` and `checkerStackRecoveryFace` in `README.md`, `Synora/AdjointRecovery.lean`, `Synora/IncompleteFace.lean`, and `comparator/Challenge.lean`.
  - **Negative-control probes (`lake env lean --trust=0`):** formally proved `friedmanLookup_fails_strengthened_clause` and `incompleteLookup_fails_strengthened_clause` against the exact two-output lookup tables from the review (both `[propext, Classical.choice, Quot.sound]`, exit 0), while both production instances pass in `comparator/Solution.lean`.

### D2 — The internal Kleene leftmost task is still missing

- **Status:** ready
- **Commit:** `wlsqqmnrpwozyutrktrtlnlutmvyuklk / dc169d8618b8cd56f0d018348e859263038145eb` (docs aligned in `qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6`)
- **Implementation & Evidence:**
  - Proved `kleeneTree_isLeftmost_iff_zero_eval` in [`Synora/HorizonQuadrants.lean`](Synora/HorizonQuadrants.lean): on `kleeneTree`, zero output forces `true`, positive output forces `false`, and an unconstrained divergent coordinate takes `false` on the leftmost path, so `IsLeftmostBranch kleeneTree b ↔ ∀ e, b e = true ↔ ∃ s, evaln s (Denumerable.ofNat Code e) e = some 0`.
  - Compiled Mathlib's exact `evaln` zero-output check bit-for-bit into `Incomplete.PR` (`kleeneZero1`, `kleeneZeroHaltPR`, `kleeneLeftmostRelPR`) in [`Synora/InternalHorizon.lean`](Synora/InternalHorizon.lean), proved `kleeneLeftmostRelPR_iff_isLeftmost` (`IsLeftmostBranch kleeneTree b ↔ ∃ w : ℕ → ℕ, (∀ e, decide (w e ≠ 0) = b e) ∧ ∀ e s, kleeneLeftmostRelPR.eval [e, w e, s] = 0`), and proved `clEnv_vs_natEnv_kleeneLeftmost`: `BProvable clEnv (pi03Sentence kleeneLeftmostRelPR) ∧ ¬ BProvable natEnv (pi03Sentence kleeneLeftmostRelPR)` (via `clEnv_lem` and `natEnv_pi03_skolem_computable` + `kleeneTree_no_computable_branch`).
  - Explicitly distinguished first-order coordinate witness existence (`∀ₒ e, ∃ₒ w, ∀ₒ s, ...`, expressible in first-order bounded arithmetic `natEnv`/`clEnv`) from second-order quantification over arbitrary functions `ℕ → Bool` (`∃ b : ℕ → Bool, ...`), in both `Synora/InternalHorizon.lean` and `docs/proposal.md` §2.
  - Carried `kleeneRelPR`, the exact `IsLeftmostBranch T b ↔ ∃ w, ...` link, and `BProvable clEnv (pi03 kleeneRelPR) ∧ ¬ BProvable natEnv (pi03 kleeneRelPR)` directly inside the same `∃ T : List Bool → Bool` Kleene block of `Headline.four_quadrant_horizon_and_pure_logical_petz` (`comparator/Challenge.lean:520–665`, `comparator/Solution.lean:525–670`).

### D3 — Two aligned copies and observer memory remain conflated in two places

- **Status:** ready
- **Commit:** `qnxktvyrzsrkpzokqklzzxkukmxzqqwv / bd1fc2a47125df3404dc9808846f4ade98d93a69` (docs aligned in `qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6`)
- **Implementation & Evidence:**
  - Removed the stale `d_M* = 2` claims at `Synora/HopfHorizon.lean:707,839` and aligned `docs/proposal.md` §4, `README.md`, and `comparator/Challenge.lean` so the proved resource is stated consistently as the **copy-number threshold `n* = 2`** plus **cross-copy frame alignment** (explicitly distinct from protocol memory `M`, where a constant 1-state `Unit` passive query suffices once aligned).

### D8 — The Hopf channel checks establish positivity on single systems

- **Status:** ready
- **Refines:** D3
- **Commit:** `qnxktvyrzsrkpzokqklzzxkukmxzqqwv / bd1fc2a47125df3404dc9808846f4ade98d93a69`
- **Implementation & Evidence:**
  - Bundled all six ordinary and vacuum twirls as `LinearMap`s (`d4TwirlMap n`, `q8TwirlMap n`, `h8TwirlMap n`, `d4VacTwirlMap`, `q8VacTwirlMap`, `h8VacTwirlMap`) in [`Synora/HopfDefs.lean`](Synora/HopfDefs.lean) and proved pointwise agreement with `d4Twirl`, `q8Twirl`, `h8Twirl`, `d4VacTwirl`, `q8VacTwirl`, `h8VacTwirl` on all matrices (`*_apply`).
  - Proved full `Anamnesis.IsChannel` for all six maps (`isChannel_d4TwirlMap`, `isChannel_q8TwirlMap`, `isChannel_h8TwirlMap`, `isChannel_d4VacTwirlMap`, `isChannel_q8VacTwirlMap`, `isChannel_h8VacTwirlMap`) via the general unitary-average channel theorem `isChannel_unitary_avg` in [`Synora/HopfHorizon.lean`](Synora/HopfHorizon.lean).
  - Exposed `Anamnesis.IsChannel`, complete positivity under arbitrary finite ancillas (`∀ (ιE : Type) [Fintype ιE] [DecidableEq ιE] (M : Matrix (ιE × _) (ιE × _) ℂ), M.PosSemidef → (ampliate ιE Φ M).PosSemidef`), and trace preservation on the full matrix algebra (`∀ X, (Φ X).trace = X.trace`) for both ordinary (`n : ℕ`) and vacuum (`Unit ⊕ Bits 2`) twirls in `Headline.hopf_all_n_local_gauge_and_swap_horizon` (`comparator/Challenge.lean:231–320`, `comparator/Solution.lean:223–312`), preserving all Sweedler Haar equalities (`h8HaarTwirl n X = h8Twirl n X`, `h8VacHaarTwirl X = h8VacTwirl X`).

### D9 — The extraction schema has three unbounded quantifier blocks

- **Status:** ready
- **Refines:** D2
- **Commit:** `rsqqvmnovlrwyqytytzkxpwwlymstvpw / df0db7bac78e0d4a510cac35a33cfe2876e86655` (docs aligned in `qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6`)
- **Implementation & Evidence:**
  - Renamed and reclassified `pi02Sentence` → `pi03Sentence`, `natEnv_pi02_skolem_computable` → `natEnv_pi03_skolem_computable`, and `let pi02` → `let pi03` throughout [`Synora/InternalHorizon.lean`](Synora/InternalHorizon.lean), [`comparator/Challenge.lean`](comparator/Challenge.lean), [`comparator/Solution.lean`](comparator/Solution.lean), and [`README.md`](README.md), retaining the final universal quantifier and the full 3-block Skolem extraction theorem.
  - Explicitly distinguished the uniform syntactic `Π⁰₃` presentation (`∀ₒ m, ∃ₒ N, ∀ₒ n, ev r [m, N, n] =ₒ 0`, three alternating unbounded quantifier blocks over a primitive recursive matrix) from lower-complexity semantic equivalents of particular relations (e.g. `Σ⁰₁` per-coordinate halting decisions for `baireBranchRelPR` and `kleeneLeftmostRelPR`).
