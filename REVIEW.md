State: READY FOR REVIEW
Turn: reviewer
Candidate: unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8

# What the observer can recover

All seven required drawers (`D1`–`D7`) from the returned review (`ktrtuqmoswvrwsonsrsyrukrkkrqtmlk / 2cc0244b6b94f083eb56206edc8abaa242d56782`) plus pre-submission Comparator and Hopf-algebra hardening (`unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`) have been implemented, verified under `nix develop -c nu tasks.nu check` and `nix develop -c math-verify` (Comparator + `nanoda` + Lean default kernel), and committed in atomic Jujutsu changes leading up to the finalized candidate `unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`.

## Verification Summary (Finalized Candidate)

- **Candidate:** `unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`
- **`nix develop -c nu tasks.nu check`:** exit 0 (all 8 flake checks passed; `lake build Synora comparator.Solution --wfail` succeeded with 0 warnings across 18,845 jobs; `comparator.Challenge` built across 18,658 jobs; `math-docs axioms` verified all 8 headlines strictly within `[propext, Classical.choice, Quot.sound]` under `--trust=0`, with `face_bisimulation_sound_and_passive_separation` using `[propext]`).
- **`nix develop -c math-verify`:** exit 0 (`35 OK / 0 Errors`, `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!`).
- **Cached `--wfail` replay (D7):** consecutive runs of `nix develop -c lake build Synora comparator.Solution --wfail` exited 0 with 0 warnings.
- **Axiom-gate negative control (D5):** running `nix develop -c math-docs axioms --audit-file` against a disposable copy of `comparator/axiom-audit.lean` importing `comparator.Challenge` reported `unpermitted axiom(s): sorryAx` for all 8 headlines and exited 1.

## Drawers Addressed

### D1 — Marginal agreement allows different recovery deficits

- **Status:** ready
- **Commits:** `wvzrxrklkzopxprkzqmnollrupukqpvw / 93b9d1ead0d47cfb68bec0eaba7f17dce903fc16`, hardened in `unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`
- **Implementation & Evidence:**
  - Defined the unified `RecoverySystem F C` structure in [`Synora/Basic.lean`](Synora/Basic.lean) (fields `obs`, `recover`, `Commutes`, `obs_eq_iff_faceEquiv`, `commutes_iff_reproduces`, `recover_idem_of_commutes`, and `NonConstant`) and proved the universal laws once in [`Synora/Face.lean`](Synora/Face.lean): `commutes_iff_faceEquiv`, `recover_obs_eq_iff`, and the unified **Two-Regime Failure Dichotomy** (`failure_dichotomy`), splitting every `recover (obs x) ≠ x` into Regime I (face-audible holonomy: `¬ Commutes (obs x) ∧ ¬ FaceEquiv`) vs. Regime II (face-silent fiber multiplicity: `Commutes (obs x) ∧ FaceEquiv` with unique canonical fixed point `recover (obs x)`).
  - Instantiated non-constantly across all three concrete domains with both controls:
    1. *Quantum Petz (`petzFace`):* `petzRecoverySystem` and `petzRecoverySystem_nonConstant` in [`Synora/AdjointRecovery.lean`](Synora/AdjointRecovery.lean); Regime I at `Models.wState` (`¬ IsStarNormal`, `¬ FullFaceEquiv`); Regime II at `quantum_fiber_multiplicity_control` (`diagonalEmbed Models.indep` vs. `diagonalEmbed Models.corr` via `Anamnesis.Models.fair_selection`: `FullFaceEquiv`, both `IsStarNormal`, `recover ∘ compare` returns `indep` for both, `cmi indep = 0 < cmi corr`). In `comparator/Challenge.lean`, `S := Density (Bool × Bool × Bool)`, `O := Datum Bool Bool Bool`, `sys := petzSysB`, `obs := compare`, `recover := recover`, and `Commutes := fun d => IsStarNormal (Theta d)` are all pinned explicitly (quantifying only over the two proof fields `hfaith`, `hcomm`).
    2. *Propositional Friedman (`logicRecoveryFace` over arbitrary contexts `Γ : List Form`):* `logicRecoverySystem`, `logicRecoverySystem_nonConstant` (`[p₀]` vs. `[p₁]` lift to `[¬¬p₀] ≠ [¬¬p₁]`), Regime I at `logic_holonomy_control` (`CProv []` at `lem0`), and Regime II at `logic_fiber_multiplicity_control` (`[¬¬p₀]` vs. `[p₀]`: `FullFaceEquiv` across all formulas, distinct `IProv` theories via the 2-world Kripke model, Friedman pullback returns `[¬¬p₀]` for both) in [`Synora/LogicDefs.lean`](Synora/LogicDefs.lean) and [`Synora/AdjointRecovery.lean`](Synora/AdjointRecovery.lean).
    3. *Native `Incomplete` (`incompleteRecoverySystem` over bounded axiom payloads):* extracted pure proof-free definitions (`trueS`, `lemBotS`, `IsProvCQuery`, `IsRecoveryPayload`, `extNat`, `extCl`, `IsClassicalExt`, `BTheory`, `BDatum`, `bObs`, `checkerStackRecoveryFaceSystem`, `bExtNat`, `bExtCl`) into [`Synora/IncompleteDefs.lean`](Synora/IncompleteDefs.lean), proved non-constancy (`trueS` vs. `BProvN falseS`), Regime I (`incomplete_holonomy_control` at `bExtCl trueS` / `lemBot`), and Regime II (`incomplete_fiber_multiplicity_control` at `bExtNat trueS` vs. `bExtNat lemBot`) in [`Synora/IncompleteFace.lean`](Synora/IncompleteFace.lean), and pinned `S := BTheory`, `O := BDatum`, `sys := checkerStackRecoveryFaceSystem`, `obs := bObs`, and all concrete witnesses (`xNat`, `xBox`, `xCl`, `xLem`) directly in `comparator/Challenge.lean`.
  - Carried the universal `RecoverySystem` laws, pinned `NonConstant` witnesses, and both failure regimes into `Headline.unified_petz_and_friedman_adjoint_recovery` (`comparator/Challenge.lean:314–434`, `comparator/Solution.lean:328–448`) and `Headline.incomplete_checker_stack_face_recovery` (`comparator/Challenge.lean:615–678`, `comparator/Solution.lean:678–741`). Updated [`docs/proposal.md`](docs/proposal.md) §1–§2 to keep marginal reproduction (`IsStarNormal (Theta d)`) distinct from exact joint recovery (`Markov ρ ↔ cmi ρ = 0`).

### D2 — The horizon measures a scalar coefficient

- **Status:** ready
- **Commits:** `snyqqnmqqxozvwsxkprslmltpxrxmrss / 311432f6d806b2e52268220b7aefa4ac23e55877`, hardened in `unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`
- **Implementation & Evidence:**
  - *Operational + Choi HaPPY RG bounds ([`Synora/HorizonQuadrants.lean`](Synora/HorizonQuadrants.lean)):* proved exact discriminating face-transcript errors `happy_coherent_transcript_err_eq` (`= (1 - happyRG^[L] (9/10)) / 2` on `ρ₀ = |0⟩⟨0|`, `O_K = conjMap cliffordK ρ₀`, where simplex weight `b` cancels identically) and `happy_depol_transcript_err_eq` (`= happyRG^[L] (1/2) / 2` on `ρ₀ = |0⟩⟨0|`, `O_Z = ρ₀`), together with two-sided uniform entrywise Choi sandwiches `happy_coherent_choiMaxErr_bounds` (`[(1-a)/4, 1-a]`) and `happy_depol_choiMaxErr_bounds` (`[a/4, (5/4)*a]`). Transferred computable (`4*m` and `2*m`) and non-computable moduli to BOTH operational transcript error and uniform Choi error across all four quadrants (`quadrant1_operational_and_choi_modulus`–`quadrant4_no_operational_or_choi_modulus`).
  - *Operational `treeQueryFace` protocols ([`Synora/HorizonQuadrants.lean`](Synora/HorizonQuadrants.lean)):* proved exact faithfulness `treeFaceSystem_equiv_iff` (`FullFaceEquiv (treeFaceSystem T₁) (treeFaceSystem T₂) ↔ T₁ = T₂`), defined computable adaptive `TreeFaceReconstructs` directly on `Synora.Face`, proved soundness `computable_of_treeFaceReconstructs`, hoisted the **universal `T`-independent computable König tree decoder** `konig_universal_treeFaceDecoder` (`konigTreeProto`, `konigTreeDone`, `konigTreeReadout` quantified *outside* `∀ T b`, terminating and reconstructing `b` for every unique-branch binary tree `T`—even non-computable `T`—with `Computable T → Computable b` as a corollary), and proved per-tree impossibility `baireTree_not_treeFaceReconstructs` and `kleeneTree_not_treeFaceReconstructs`. Kept `unaryStreamFace` and `cantorStreamFace` scoped explicitly as 1-bit branch-oracle faithfulness.
  - *Zero-decoupling internal `natEnv` vs. `clEnv` separation ([`Synora/InternalHorizon.lean`](Synora/InternalHorizon.lean)):* proved two-way extensional equivalence `Nat.Primrec ↔ Incomplete.PR` (`primrec_pr_eval`, `exists_pr_of_nat_primrec`, `nat_primrec_iff_exists_pr`), general constructive `Π⁰₂` Skolem-extraction (`natEnv_pi02_skolem_computable`), bit-for-bit compilation of Mathlib's exact `firstHalt`, `haltingDepth`, and `baireTree` into `Incomplete.PR` (`leastHaltPR`, `haltingDepthPR`, `modRelPR`, `baireBranchRelPR`), and internal `BProvable clEnv` vs. `¬ BProvable natEnv` separations for both the halting-depth modulus (`clEnv_proves_haltingDepth_modulus`, `natEnv_not_proves_haltingDepth_modulus`) and Baire branch existence (`clEnv_vs_natEnv_baireBranch`).
  - Replaced bare scalar inequalities in `Headline.four_quadrant_horizon_and_pure_logical_petz` (`comparator/Challenge.lean:466–602`, `comparator/Solution.lean:472–608`) with operational transcript error, uniform Choi error, hoisted universal König decoder + per-tree Baire/Kleene impossibility, `Nat.Primrec ↔ Incomplete.PR`, `natEnv_pi02_skolem_computable`, and internal `clEnv`/`natEnv` separation bound inside the same `∃ L` and `∃ T` existentials for zero witness decoupling.

### D3 — The Hopf read compares states within one exterior

- **Status:** ready
- **Commits:** `koxlopsroynkytokrqvptvmrpszxzump / 265024d451c80f509ad1275927a27772de6b5493`, hardened in `unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`
- **Implementation & Evidence:**
  - Defined the common physical-state face `hopfCommonFace n := ⟨Density (Bits n) × Matrix (Bits n) (Bits n) ℂ, ℂ⟩`, intrinsic twirls `d4Twirl`, `q8Twirl`, `h8Twirl`, and the **true non-cocommutative Sweedler Hopf Haar-integral adjoint action** `h8SweedlerAdjoint` (`Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})` for `Λ = (1/8)(1 + x + y + xy)(1 + z)` with `Δ(z) = (1/2)(z ⊗ z + z ⊗ xz + yz ⊗ z - yz ⊗ xz)`, `S(az) = za`, `S(axz) = yza`), instantiating `h8HaarTwirl n` on `E^{⊗n}` and `h8VacHaarTwirl` on `Unit ⊕ Bits 2` in [`Synora/HopfDefs.lean`](Synora/HopfDefs.lean).
  - Proved in [`Synora/HopfHorizon.lean`](Synora/HopfHorizon.lean) that `h8HaarTwirl n X = h8Twirl n X` for every `n : ℕ` (both even and odd `n`), `h8VacHaarTwirl X = h8VacTwirl X`, `q8Twirl n X = d4Twirl n X`, all channels on both `Density (Bits n)` and `Density (Unit ⊕ Bits 2)` are CPTP (`d4Twirl_cptp`, `h8Twirl_cptp`, `d4VacTwirl_cptp`, `q8VacTwirl_cptp`, `h8VacTwirl_cptp`), and proved `localGauge_conj_h8Twirl` (`U_n * h8Twirl n X * U_nᴴ = d4Twirl n (U_n * X * U_nᴴ)`) as a genuine theorem about `Δ^{(n)}(z)` via Hilbert–Schmidt orthogonal projection uniqueness.
  - Established the complete four-step operational hierarchy on physical `Density` states:
    1. `n = 1` copy floor (`hopf_one_copy_blindness`): `d4Twirl 1 = q8Twirl 1 = h8Twirl 1` (`FullFaceEquiv` on `Density (Bits 1)`).
    2. All-`n` unaligned blindness (`hopf_all_n_unaligned_blindness`): local product gauge `U_n` yields `FullFaceEquiv` between `H₈`, `D₄`, and `Q₈`, while `D₄ ≡ Q₈` persists for all `n` on `Density (Bits n)`.
    3. `n = 2` aligned physical-state separation (`hopf_two_copy_physical_separation`): `H₈` separates from `D₄ ≡ Q₈` under `PassiveProtocols` on both the singlet `|Ψ⁻⟩⟨Ψ⁻|` (`swap2` shadow `-1` vs. `0`, fidelity `1` vs. `1/2`) and the unentangled product `|++⟩⟨++|` (`swap2` shadow `1` vs. `1/2`).
    4. `n = 2` vacuum-sector coherence (`hopf_vacuum_sector_triangle_separation` on `Density (Unit ⊕ Bits 2)`): `|ψ_Φ⟩` and `|ψ_Ψ⟩` give fidelities `(1, 1/2)` for `D₄`, `(1/2, 1)` for `Q₈`, and `(1, 3/8)` for `H₈`, separating all three pairs under `PassiveProtocols`, with explicit CPTP and Sweedler Haar identities exposed in Comparator.
  - Carried the full hierarchy alongside preserved commutation theorems into `Headline.hopf_all_n_local_gauge_and_swap_horizon` (`comparator/Challenge.lean:226–296`, `comparator/Solution.lean:223–293`).

### D4 — State tomography omits the symmetry action

- **Status:** ready
- **Commits:** `lzqkmrxqsrkxvmsursuponsmqnynvyos / c08c82af2d31c23617ca9e88271e9de045b3d8c6`, cleaned in `unsssrpqqmyvsnskrwmpxywollttvqxl / 265e6935b23bdd530d68e3d9ac41b59ae37515b8`
- **Implementation & Evidence:**
  - Built the three-tier face hierarchy in [`Synora/EpistemicBell.lean`](Synora/EpistemicBell.lean):
    1. *Tier 1 — Raw `tomographyFace Y`:* proved negative control `raw_tomographyFace_blind_to_asymmetry` (`(Perm (Fin 2), ωY = 1, cliffState)` is `FullFaceEquiv` to `(cliffRep, cliffState)` while the permutation twirl maps diagonal `(4/5, 1/5)` to `(1/2, 1/2)` with `A_F > 0` vs. `A_F = 0`), and scoped `monomial_asymmetry_gap_of_faceEquiv` as a conditional cost bound for a known action.
    2. *Tier 2 — Static `symmetryTomographyFace Y`:* proved faithfulness (`symmetryFace_eq_iff_passiveFaceEquiv`), separation of fixed-point-free monomial bulks, AND the second negative control `symmetryFace_blind_to_trivial_monomial` showing trivial `G = 1` (`cliffState ⊗ ρ_B`) is still `FullFaceEquiv` to `(cliffRep, cliffState)` on `symmetryTomographyFace (Fin 2)`.
    3. *Tier 3 — Interactive `epistemicBellFace Y`:* proved faithfulness (`epistemicBellFace_eq_iff_passiveFaceEquiv`) and the **unconditional Cliff B separation with zero orbit-size promise** (`epistemicBellFace_unconditional_cliff_separation`, with unused `[MulAction G B]` dropped): for every finite group `G` (including `G = 1`), action on `Fin 2`, unit phase `ωY`, and bulk state `σ : Density (Fin 2 × B)`, `¬ FaceEquiv (PassiveProtocols (epistemicBellFace (Fin 2))) (bulkBellSystem σ ωY hωY) cliffBellSystem`.
  - Carried both negative controls and the unconditional `epistemicBellFace` separation into `Headline.intrinsic_epistemic_bell_and_cliff_b` (`comparator/Challenge.lean:125–200`, `comparator/Solution.lean:134–209`).

### D5 — The pre-commit axiom audit accepts forbidden dependencies

- **Status:** ready
- **Commit:** `pmkkpzkrqsupzpzvymlpyrkuvrkxvkww / 8333a5e74b8d6f74847178c2ff6e08d818107481`
- **Implementation & Evidence:**
  - Wired `main check` and `main axioms` in [`tasks.nu`](tasks.nu) to invoke `math-docs axioms`, which enforces `comparator/config.json` (`theorem_names` and `permitted_axioms`) under `lake env lean --trust=0`.
  - Verified positive pass on `comparator/axiom-audit.lean` (exit 0) and negative control on a disposable audit file importing `comparator.Challenge` (exit 1 rejecting `sorryAx` for all 8 headlines).

### D6 — One state cannot use feedback

- **Status:** ready
- **Commit:** `utstwlumqzvnyzooksryrkkklqkxpqvp / c1fe5ec28f817952cd1b4ddb61b00e6ba9098ee6`
- **Implementation & Evidence:**
  - Proved the exact universal `k = 1` three-way collapse `one_state_three_way_collapse` (`PassiveProtocols F ↔ OpenLoopBounded F 1 ↔ MemoryAtMost F 1` for every `F, U, V`), `memoryAtMost_mono`, and the sharp `k ≥ 2` equal-budget separation `feedback_beats_equal_budget_openLoop` against `MemoryAtMost bitFace k` in [`Synora/Feedback.lean`](Synora/Feedback.lean), updating the module docstring to the exact three-regime taxonomy (`k = 1`, `k ≥ 2`, `k = ∞`).
  - Exposed both the universal `k = 1` three-way collapse and `k ≥ 2` equal-budget separation in `Headline.open_loop_bisim_and_feedback_memory_gap` (`comparator/Challenge.lean:54–79`, `comparator/Solution.lean:24–49`).

### D7 — Dependency warnings stop the mandatory check

- **Status:** ready
- **Commit:** `pmkkpzkrqsupzpzvymlpyrkuvrkxvkww / 8333a5e74b8d6f74847178c2ff6e08d818107481`
- **Implementation & Evidence:**
  - Updated pinned revisions of `merismos` (`6831ff35`) and `meno` (`00d61dbf`) in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json) to warning-free upstream commits (keeping sibling checkouts untouched during the synora build).
  - Verified `nix develop -c lake build Synora comparator.Solution --wfail` passes cleanly twice in succession (including cached log replay) with 0 warnings.
