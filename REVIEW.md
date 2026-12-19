State: READY FOR REVIEW
Turn: reviewer
Candidate: lzvlnvoypvokqvkyrnmxlppsorrpxqkr / 9f07c15b20c3816bf45dd037bc8cb6170b8cbefb

# Pillar II, part 4 — Gödel–Heisenberg Read–Move Reciprocity across `Synora.Face`

Formalizes [proposal §3.1](docs/proposal.md) through the single interactive [face](Synora/Face.lean) and adds the twelfth flagship theorem [`Headline.godel_heisenberg_read_move_reciprocity`](comparator/Challenge.lean#L1502-L1796) (proved in [`comparator/Solution.lean`](comparator/Solution.lean#L1532-L1864)), preserving all eleven accepted headlines untouched.

## Scope & Evidence

1. **Exact `O(λ)` Duhamel & `D'`-containment bounds (`diakrisis` App. H.1):**

   - Pure operator-norm and Heisenberg-flow definitions in [`Synora/ReadMoveReciprocityDefs.lean`](Synora/ReadMoveReciprocityDefs.lean) (`l2OpNorm`, `heisenbergFlow`, `conservedAlg`, `secularPart`, `quantumMatrixFace`, `quantumMatrixFaceSystem`).
   - Exact finite-dimensional bounds in [`Synora/ReadMoveReciprocity.lean`](Synora/ReadMoveReciprocity.lean):
     - `unitaryFlow_perturbation_opNorm_le`: `‖e^{it(H₀ + λV)} - e^{itH₀}‖_{op} ≤ |t| |λ| ‖V‖_{op}` via Duhamel MVT on `f(s) = e^{-isH₀} e^{is(H₀+λV)}`.
     - `object_algebra_motion_O_lambda`: for `H₀ ∈ D + D'` and `X ∈ D`, `heisenbergFlow H₀ t X ∈ D` and `‖heisenbergFlow (H₀ + λV) t X - heisenbergFlow H₀ t X‖_{op} ≤ 2 |t| |λ| ‖V‖_{op} ‖X‖_{op}`.
     - `trace_density_mul_le_l2OpNorm` & `trace_diff_le_two_mul_l2OpNorm_sub`: for `D'`-agreeing `ρ₁, ρ₂`, any unitary `U`, `O`, and `Y ∈ D'`, `‖Tr((conjDensity U ρ₁ - conjDensity U ρ₂) O)‖ ≤ 2 ‖Uᴴ O U - Y‖_{op}`.
     - `exterior_read_O_lambda`: for `O ∈ D'`, the evolved trace gap under `H₀ + λV` is bounded by `4 |t| |λ| ‖V‖_{op} ‖O‖_{op}` (vanishing identically at `λ = 0`).

2. **General Theorem 10 (`Q_R` vs. clock splits) & secular protection (`diakrisis` App. N):**

   - `conservedAlg_le`, `agreeOnCommutant_conjDensity_interior`, `interior_unitary_world_blind_at_zero`: at `λ = 0` (`H₀ ∈ D + D'`), every interior unitary `W ∈ D` preserves `D'`-expectations and is `FullFaceEquiv` on `quantumMatrixFaceSystem D H₀`.
   - `conserved_unitary_all_orders_blind`: any interior unitary `W ∈ D` commuting with a Hermitian `H` commutes with `e^{itH}` for all `t` and induces `FullFaceEquiv` at all orders.
   - `secular_commutes_of_scalar_on_eigenspaces`: any `X` scalar on every eigenspace projector `P i` commutes with `secularPart P V` for every perturbation `V`.

3. **Concrete 3-qubit model (`Qubit3`) separating clock splits (`wClk`) vs. conserved inner flux (`wCons ∈ Q_R`) under boundary vs. resonant deep probes (`diakrisis` Apps. K.3 & N):**

   - `qubit3_zero_coupling_blindness_and_internal_clock_split`: at `λ = 0` (`ham0 ω = ω Z_I + Z_F Z_E`, `ω ≠ 0`), `wCons ∈ Q_R` and `wClk ∈ intAlg \ Q_R` are both `FullFaceEquiv` on `quantumMatrixFaceSystem intAlg (ham0 ω)`, `wCons` commutes with `e^{itH₀}` for all `t`, while `wClk` is resolved internally at `t = π / (2ω)`.
   - `qubit3_boundary_leak_resolves_clock_preserves_conserved`: under `hamBdry ω lam = H₀(ω) + λ Z_I ⊗ 1_F ⊗ Z_E` (`lam ≠ 0`), exact closed-form evaluation at `t = π / (4λ)` separates `D'`-agreeing `basisPlusState 0` vs. `basisPlusState 1` (`+1` vs. `-1`) and resolves clock split `wClk` (`0` vs. `+1`) passively at tick `0`, while `wCons` remains `FullFaceEquiv` for all `ω, lam, ρ` and commutes with both `secularPart ham0OffResProj vBdry` and `secularPart ham0ResProj vBdry`.
   - `qubit3_deep_leak_off_resonance_vs_resonance`: under `hamDeep ω lam = H₀(ω) + λ X_I ⊗ 1_F ⊗ X_E`:
     - Off-resonance (`ω = 2`): `secularPart ham0OffResProj vDeep = 0` (secularly protected).
     - Exact resonance (`ω = 1`, interior spacing `2ω = 2` matching the face–exterior Bohr frequency): `[xCons, secularPart ham0ResProj vDeep] ≠ 0`, and via exact invariant-subspace dynamics on `span{|0,0,1⟩, |1,0,0⟩}` (`exp_mulVec_swap`), for **every** `lam ≠ 0`, `wCons` on `resonantState` is separated passively at tick `0` at `t = π / (4λ)` on `O = 1_I ⊗ 1_F ⊗ Z_E ∈ intAlg'` (exact shadows `1` vs. `0`).

4. **Clock-loop closure starvation characterization (`Parallaxis.Endogenous` on `msysFace`):**

   - `mutualFaceA_equiv_iff`: `FullFaceEquiv (mutualFaceA A outA B outB) (msysFaceSystem A (constClock fullClock)) ↔ ∀ n v, mutualValA A outA B outB n v = A.valBase n v`.
   - `mutual_starvation_iff_and_rigidity`: exact iff characterization for any finite 1-clock pair `(A, outA)`, `(B, outB)`: `B`'s mutual limit at `outB` is `true` iff `clockFromB` is infinite (preserving every limit and hole of `A`), and `false` iff `clockFromB` eventually dies (freezing `A` at snapshot `A.valBase (ticks clockFromB N)`).
   - `goedel_loop_closure_starves` vs. `true_loop_closure_rigid`: concrete contrast showing `goedel1Sys` stays `true` one-way yet starves to permanent `false` under loop closure (separating passively from `fullClock`), while `true1Sys` stays rigid and `FullFaceEquiv` to `fullClock`.

5. **Noncanonical logical readings & single-`D` framing split (`Holes.LevelRigidity` & `Holes.ReadingArithmetic` on `frameFace`):**

   - `sound_single_D_framing_split`: for any noncanonical sound reading `R : L.Sound P T`, a single valid `D` (`L.Valid D ∧ ¬ T D`) makes both `L.imp D` and `levelConj L D` preserve every ordinal trace while forcing opposite verdicts (`T (L.imp D B) ∧ ¬ T (levelConj L D B)`) and separating `frameFaceSystem T B` under `TracePreservingFrames L` for every `B`.
   - `canonical_iff_frame_invariant`: exact equivalence of `L.Canonical P`, cut truth `∀ A, T A ↔ L.holds θ A`, global `TracePreservingFrames`-invariance, and single-formula framing invariance.
   - `rank_re_noncanonical_splits_every_trace` & `quant_canonical_reading_frame_invariant`: concrete arithmetic instantiations showing every r.e. or co-r.e. `Rank.Reading ℕ` splits every trace via one `D` (with explicit computable-provability witness via `Rank.Reading.exists_computable_provable`), while `Quant.exists_reading_levels` preserves `Quant.Holds θ` and all `TracePreservingFrames Quant.levels`.

6. **Unified silent-observation taxonomy & preserved controls (`silent_observation_taxonomy`):**

   - Distinguishes non-silent `PassiveProtocols` (separates `hamBdry` and `probeHam` at tick `0`) from zero physical coupling (`ham0 1`: `FullFaceEquiv`), silent/disconnected clock (`val1 (fun _ => false) n v = valBase 0 v`), canonical reading (`TracePreservingFrames`-invariant), and preserves the one-copy Hopf (`d4Twirl 1 ≡ q8Twirl 1 ≡ h8Twirl 1`) and depth-`≥ 1` checker (`BoxedSigmaProtocols`) controls.

## Verification

- `nix develop -c nu tasks.nu check`: passed (exit 0) — all 8 flake checks (`statix`, `deadnix`, `gitleaks`, `shellcheck`, `actionlint`, `markers`, `docs`, `formatting`), `lake build --wfail Synora Headlines`, and all 12 `--trust=0` axiom audits (`Headline.godel_heisenberg_read_move_reciprocity` depends strictly on `[propext, Classical.choice, Quot.sound]`).
- `nix develop -c math-verify`: passed (exit 0, 19m29s) — exported all 12 headlines from `comparator.Challenge` and `comparator.Solution`; both `nanoda` kernel and Lean default kernel accepted the solution (`Your solution is okay!`).
- Zero `sorry` (outside `comparator/Challenge.lean`), zero `native_decide`, zero custom `axiom`, zero `match` expressions in `comparator/Challenge.lean`, pure `*Defs.lean` imports only in `comparator/Challenge.lean`.
