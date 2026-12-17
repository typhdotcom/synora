# synora

Participatory horizon tomography, unified adjoint recovery, and spacetime–gauge compaction in Lean 4 (`v4.37.0-rc1`), with dependencies on `Incomplete`, `Holes`, `Parallaxis`, `Pege`, `Anamnesis`, `Merismos`, `Descent`, and `Amalgam`.

`synora` studies what a bounded observer `R₀(M)` can reconstruct about an unseen exterior `U` solely by emitting local queries and observing returned shadows across a finite face `F` (`R₀(M) ⇌ F ⇌ U`). Operational equivalence across `F` (`FaceEquiv`) is the single primitive; modal theories, first-failure ordinals, witness-cover degrees, and recovery deficits appear as derived projections.

## Headline Verified Results

Four flagship theorems are stated independently of their proof modules in [`comparator/Challenge.lean`](comparator/Challenge.lean), proved from `Synora` in [`comparator/Solution.lean`](comparator/Solution.lean), and audited under `lake env lean --trust=0 comparator/axiom-audit.lean` and `math-verify` (Comparator + `nanoda`, axioms strictly within `[propext, Classical.choice, Quot.sound]`):

| Result | Challenge | Solution |
| --- | --- | --- |
| Bisimulation soundness, protocol monotonicity, and 1-bit passive-vs.-active separation | [Challenge](comparator/Challenge.lean#L23-L28 "lean:Headline.face_bisimulation_sound_and_passive_separation") | [Solution](comparator/Solution.lean#L13-L18 "lean:Headline.face_bisimulation_sound_and_passive_separation") |
| Quantum Read–Move Reciprocity across `F_D` (moving `D` ↔ `H ∉ D + D'` ↔ separating `D'`-agreeing densities) | [Challenge](comparator/Challenge.lean#L37-L57 "lean:Headline.quantum_read_move_reciprocity") | [Solution](comparator/Solution.lean#L23-L43 "lean:Headline.quantum_read_move_reciprocity") |
| Intrinsic Epistemic Bell Inequality (Face Pushforward Theorem) & Cliff B non-monomial asymmetry gap | [Challenge](comparator/Challenge.lean#L68-L106 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") | [Solution](comparator/Solution.lean#L92-L130 "lean:Headline.intrinsic_epistemic_bell_and_cliff_b") |
| Active vs. passive `D₄ / Q₈ / H₈` Hopf Horizon (all-`n` local-unitary gauge blindness vs. 2-site `SWAP` separation) | [Challenge](comparator/Challenge.lean#L116-L130 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") | [Solution](comparator/Solution.lean#L137-L151 "lean:Headline.hopf_all_n_local_gauge_and_swap_horizon") |

## Formalized Results (`Synora/`)

- [`Synora/Basic.lean`](Synora/Basic.lean): interactive face coalgebras `FaceSystem`, adaptive local protocols `Protocol` with memory `M`, coupled transcripts `run` / `transcript`, protocol strata (`PassiveProtocols`, `AllProtocols`), operational behavioral equivalence `FaceEquiv`, and face bisimulations `Bisim`.
- [`Synora/Face.lean`](Synora/Face.lean): equivalence laws (`faceEquiv_refl`, `faceEquiv_symm`, `faceEquiv_trans`), protocol-restriction monotonicity (`faceEquiv_of_sub`), bisimulation soundness (`faceEquiv_of_bisim`), and the 1-bit separation between passive observation and participatory probing (`passive_strictly_coarser_than_active`).
- [`Synora/ReadMove.lean`](Synora/ReadMove.lean): unitary-flow quantum face `quantumFace D` / `quantumFaceSystem D H hH ρ₀` with active exterior kicks `W ∈ D'`, exact four-way Read–Move Reciprocity (`quantum_read_move_reciprocity`), and the 2-qubit cut contrasting blind `Z ⊗ 1 + 1 ⊗ X` (`blindHam_fullFaceEquiv`) against cross-cut `Z ⊗ X` (`probeHam_moves_and_separates`).
- [`Synora/EpistemicBell.lean`](Synora/EpistemicBell.lean): faithful face tomography (`density_eq_of_passiveFaceEquiv`), partial-trace covariance for dephasing and factorized monomial twirls (`traceRight_dephase`, `traceRight_monomialTwirl`), coherence DPI across `F` (`coherence_traceRight_le`), the monomial Face Pushforward Theorem (`monomial_face_epistemic_bell`), Cliff B violation (`nonmonomial_face_violates_epistemic_bell`), and operational monomial asymmetry gap (`monomial_asymmetry_gap_of_faceEquiv`).
- [`Synora/HopfDefs.lean`](Synora/HopfDefs.lean) & [`Synora/HopfHorizon.lean`](Synora/HopfHorizon.lean): `n`-qubit representations of `D₄`, `Q₈`, and the Kac–Paljutkin Hopf algebra `H₈`; all-`n` diagonal local-unitary gauge `U(n) = ⨂_{k < n} diag(1, e^{i(2k-1)π/4})` conjugating `End_{H₈}(E^{⊗n})` identically onto `End_{D₄}(E^{⊗n}) = End_{Q₈}(E^{⊗n})` (`localGauge_conj_h8Z`, `hopf_localUnitary_commutant_eq`); and 2-site aligned-copy `SWAP` separation wired through Read–Move Reciprocity (`hopf_swap_horizon`).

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
