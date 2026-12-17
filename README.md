# synora

Participatory horizon tomography, unified adjoint recovery, and spacetime–gauge compaction in Lean 4 (`v4.37.0-rc1`), with dependencies on `Incomplete`, `Holes`, `Parallaxis`, `Pege`, `Anamnesis`, `Merismos`, `Descent`, and `Amalgam`.

`synora` studies what a bounded observer `R₀(M)` can reconstruct about an unseen exterior `U` solely by emitting local queries and observing returned shadows across a finite face `F` (`R₀(M) ⇌ F ⇌ U`). Operational equivalence across `F` (`FaceEquiv`) is the single primitive; modal theories, first-failure ordinals, witness-cover degrees, and recovery deficits appear as derived projections.

## Formalized Results (`Synora/`)

All theorems compile under `lake build --wfail` with zero `sorry` outside `comparator/Challenge.lean` and zero custom axioms, audited via `lake env lean --trust=0 comparator/axiom-audit.lean`:

- [`Synora/Basic.lean`](Synora/Basic.lean): interactive face coalgebras `FaceSystem`, adaptive local protocols `Protocol` with memory `M`, coupled transcripts `run` / `transcript`, protocol strata (`PassiveProtocols`, `AllProtocols`), operational behavioral equivalence `FaceEquiv`, and face bisimulations `Bisim`.
- [`Synora/Face.lean`](Synora/Face.lean): equivalence laws (`faceEquiv_refl`, `faceEquiv_symm`, `faceEquiv_trans`), protocol-restriction monotonicity (`faceEquiv_of_sub`), bisimulation soundness (`faceEquiv_of_bisim`), and the 1-bit separation between passive observation and participatory probing (`passive_strictly_coarser_than_active`).
- [`comparator/Challenge.lean`](comparator/Challenge.lean#L16-L21 "lean:Headline.face_bisimulation_sound_and_passive_separation") / [`comparator/Solution.lean`](comparator/Solution.lean#L14-L19 "lean:Headline.face_bisimulation_sound_and_passive_separation"): independent Comparator headline interface (`Headline.face_bisimulation_sound_and_passive_separation`).

## Proposal and Open Pillars

See [`docs/proposal.md`](docs/proposal.md) for the three open research pillars built over `Synora.Face`: unified Petz/Friedman adjoint recovery and the Pure Logical Petz Channel; participatory read–move reciprocity and stratum transmutation; and Epistemic Kaluza–Klein compaction through the commutator (Cliff A) and monomial/Hopf (Cliff B) horizons.

## Build and Verification

```nu
nix develop -c lake exe cache get
nix develop -c nu tasks.nu check
nix develop -c math-verify
```

[Formalization metadata](comparator/formalization.yaml) · [Apache License 2.0](LICENSE)
