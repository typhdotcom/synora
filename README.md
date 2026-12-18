# synora

Participatory horizon tomography, unified adjoint recovery, and spacetime–gauge compaction in Lean 4 (`v4.37.0-rc1`), with dependencies on `Incomplete`, `Holes`, `Parallaxis`, `Pege`, `Anamnesis`, `Merismos`, `Descent`, and `Amalgam`.

`synora` studies what an observer `R₀(M)` can reconstruct about an unseen exterior `U` from queries and returned shadows across a face `F` (`R₀(M) ⇌ F ⇌ U`). `FaceEquiv` compares transcripts under a specified class of protocols. Memory bounds and finite alphabets are explicit choices in individual results. The binary feedback examples bound memory, while quantum tomography allows arbitrary matrix queries and exact complex responses.

An observable must agree on face-equivalent systems. For example, the Petz face determines the two marginals and whether reconstruction reproduces them. Distinct joint states can share both marginals and differ in whether reconstruction recovers the original state.

## Headline Verified Results

Eight flagship theorems are stated independently of their proof modules in [`comparator/Challenge.lean`](comparator/Challenge.lean), proved from `Synora` in [`comparator/Solution.lean`](comparator/Solution.lean), and audited under `lake env lean --trust=0 comparator/axiom-audit.lean` and `math-verify` (Comparator + `nanoda`, axioms strictly within `[propext, Classical.choice, Quot.sound]`):

| Result | Challenge | Solution |
| --- | --- | --- |
| Bisimulation soundness, protocol monotonicity, and 1-bit passive-vs.-active separation | [Challenge](comparator/Challenge.lean#L32-L37 "lean:Headline.face_bisimulation_sound_and_passive_separation") | [Solution](comparator/Solution.lean#L13-L18 "lean:Headline.face_bisimulation_sound_and_passive_separation") |
| Open-loop bisimulation completeness (`OpenLoop ↔ FullFaceEquiv ↔ Bisim`) and sharp `2` vs. `k + 1` memory price of feedback | [Challenge](comparator/Challenge.lean#L52-L77 "lean:Headline.open_loop_bisim_and_feedback_memory_gap") | [Solution](comparator/Solution.lean#L23-L48 "lean:Headline.open_loop_bisim_and_feedback_memory_gap") |
| Quantum Read–Move Reciprocity across `F_D` (moving `D` ↔ `H ∉ D + D'` ↔ separating `D'`-agreeing densities) | [Challenge](comparator/Challenge.lean#L86-L106 "lean:Headline.quantum_read_move_reciprocity") | [Solution](comparator/Solution.lean#L64-L84 "lean:Headline.quantum_read_move_reciprocity") |
| Intrinsic Epistemic Bell Inequality (Face Pushforward Theorem) & Cliff B non-monomial asymmetry gap | [Challenge](comparator/Challenge.lean#L123-L198 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") | [Solution](comparator/Solution.lean#L133-L208 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") |
| `D₄ / Q₈ / H₈` commutants under all-`n` local-unitary conjugation and the two-site `SWAP` commutation test | [Challenge](comparator/Challenge.lean#L208-L222 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") | [Solution](comparator/Solution.lean#L222-L236 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") |
| Petz and Friedman recovery criteria (`petzFace` normality and the `W` state, `logicFace` Glivenko/Friedman commutation and `lem0`) | [Challenge](comparator/Challenge.lean#L240-L338 "lean:Headline.unified_petz_and_friedman_adjoint_recovery") | [Solution](comparator/Solution.lean#L245-L343 "lean:Headline.unified_petz_and_friedman_adjoint_recovery") |
| Baire `Π⁰₁` singleton, Kleene leftmost branch, König contrast, and four combinations of HaPPY channel limits and scalar RG modulus computability | [Challenge](comparator/Challenge.lean#L353-L389 "lean:Headline.four_quadrant_horizon_and_pure_logical_petz") | [Solution](comparator/Solution.lean#L365-L401 "lean:Headline.four_quadrant_horizon_and_pure_logical_petz") |
| Native `Incomplete` checker-stack face recovery (`natEnv` vs. `clEnv` boxed/`Σ₁` equivalence, depth-0 `lemBot` separation, internal normalization ↔ transfer) | [Challenge](comparator/Challenge.lean#L402-L434 "lean:Headline.incomplete_checker_stack_face_recovery") | [Solution](comparator/Solution.lean#L430-L462 "lean:Headline.incomplete_checker_stack_face_recovery") |

## Formalized Results (`Synora/`)

- [`Synora/Basic.lean`](Synora/Basic.lean): interactive face coalgebras `FaceSystem`, adaptive local protocols `Protocol` with memory `M`, coupled transcripts `run` / `transcript`, protocol strata (`PassiveProtocols`, `AllProtocols`), operational behavioral equivalence `FaceEquiv`, and face bisimulations `Bisim`.
- [`Synora/Face.lean`](Synora/Face.lean): equivalence laws (`faceEquiv_refl`, `faceEquiv_symm`, `faceEquiv_trans`), protocol-restriction monotonicity (`faceEquiv_of_sub`), bisimulation soundness (`faceEquiv_of_bisim`), and the 1-bit separation between passive observation and participatory probing (`passive_strictly_coarser_than_active`).
- [`Synora/Feedback.lean`](Synora/Feedback.lean): pure Lean 4 (zero Mathlib imports) proof that open-loop equivalence coincides with `FullFaceEquiv` and `Nonempty (Bisim U V)` under unrestricted memory (`open_iff_bisim`, `open_iff_full`), passive observation is strictly coarser than open-loop probing (`passive_strictly_coarser_than_openLoop`), and genuine feedback has a sharp `2`-state vs. `(n + 1)`-state memory advantage on `deadline n` (`feedback_wins`, `one_state_fails`, `clock_wins`, `memory_floor`, `feedback_beats_bounded_openLoop`).
- [`Synora/ReadMove.lean`](Synora/ReadMove.lean): unitary-flow quantum face `quantumFace D` / `quantumFaceSystem D H hH ρ₀` with active exterior kicks `W ∈ D'`, exact four-way Read–Move Reciprocity (`quantum_read_move_reciprocity`), and the 2-qubit cut contrasting blind `Z ⊗ 1 + 1 ⊗ X` (`blindHam_fullFaceEquiv`) against cross-cut `Z ⊗ X` (`probeHam_moves_and_separates`).
- [`Synora/EpistemicBell.lean`](Synora/EpistemicBell.lean): faithful face tomography (`density_eq_of_passiveFaceEquiv`), partial-trace covariance for dephasing and factorized monomial twirls (`traceRight_dephase`, `traceRight_monomialTwirl`), coherence DPI across `F` (`coherence_traceRight_le`), the monomial Face Pushforward Theorem (`monomial_face_epistemic_bell`), Cliff B violation (`nonmonomial_face_violates_epistemic_bell`), and operational monomial asymmetry gap (`monomial_asymmetry_gap_of_faceEquiv`).
- [`Synora/HopfDefs.lean`](Synora/HopfDefs.lean) & [`Synora/HopfHorizon.lean`](Synora/HopfHorizon.lean): `n`-qubit representations of `D₄`, `Q₈`, and the Kac–Paljutkin Hopf algebra `H₈`; all-`n` diagonal local-unitary gauge `U(n) = ⨂_{k < n} diag(1, e^{i(2k-1)π/4})` conjugating `End_{H₈}(E^{⊗n})` identically onto `End_{D₄}(E^{⊗n}) = End_{Q₈}(E^{⊗n})` (`localGauge_conj_h8Z`, `hopf_localUnitary_commutant_eq`); and the effect of `SWAP` on distinguishability within each two-site quantum face via Read–Move Reciprocity (`hopf_swap_horizon`).
- [`Synora/LogicDefs.lean`](Synora/LogicDefs.lean) & [`Synora/AdjointRecovery.lean`](Synora/AdjointRecovery.lean): two recovery results over `Synora.Face` combining `Anamnesis`'s quantum Petz face (`petzFace`, `petzFaceEquiv_iff_compare_eq`, `petzFaceEquiv_recover_iff_isStarNormal`, `quantum_adjoint_recovery_law`, lossless `indep` vs. non-normal `wState`) with syntactic Friedman `A`-translation recovery across `logicFace` (`friedman_sound`, Glivenko `cprov_iff_iprov_dneg`, exact commutation `iprov_iff_dragRecoverable`, `logicFace_dragRecoverable_equiv`, and 2-world Kripke `lem0` separation `logicFace_lem_separated`).
- [`Synora/IncompleteFace.lean`](Synora/IncompleteFace.lean): native `Incomplete` bounded-arithmetic checker-stack face (`checkerStackFace`, `checkerStackFaceSystem`) proving operational equivalence of `natEnv` and `clEnv` on all boxed and `Σ₁` queries via Friedman's `A`-translation (`checkerStackFace_boxed_equiv`), depth-0 separation at `lemBot` (`checkerStackFace_lemBot_separated`), and internal normalization-vs.-transfer sharpness (`incomplete_checker_stack_recovery_law`).
- [`Synora/HorizonQuadrants.lean`](Synora/HorizonQuadrants.lean): faithful 1-bit stream faces (`cantorStreamFace_equiv_iff`, `unaryStreamFace_equiv_iff`), the Baire-space `Π⁰₁` singleton (`baireTree_unique_noncomputable_branch`), the Kleene binary tree unique leftmost branch (`kleeneTree_unique_leftmost_noncomputable`), König's Computability Contrast (`computable_of_unique_binary_branch`), and coherent and depolarizing limits of `Parallaxis.Quantum.iidHappyTreeChannel` across `qubitStateFace`, each with schedules admitting and precluding a computable modulus for the scalar RG coefficient (`four_quadrant_horizon_theorem`).

Exploratory numerical recon scripts and saved data live in `recon/` (`recon/hopf_horizon.py`, `recon/hopf_horizon.json`); they serve as discovery evidence only, distinct from the Lean proofs.

## Proposal and Open Pillars

See [`docs/proposal.md`](docs/proposal.md) for the research programme built over `Synora.Face`: Pillar I (unified Petz/Friedman adjoint recovery and the four-quadrant Pure Logical Petz Channel), Pillar II (participatory read–move reciprocity and multi-currency reference catalysis), and Pillar III (Epistemic Kaluza–Klein compaction through Cliff A and Cliff B).

## Build and Verification

```nu
nix develop -c lake exe cache get
nix develop -c nu tasks.nu check
nix develop -c math-verify
```

[Formalization metadata](comparator/formalization.yaml) · [Apache License 2.0](LICENSE)
