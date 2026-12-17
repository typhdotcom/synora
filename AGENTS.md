# synora

Participatory horizon tomography, unified adjoint recovery, and spacetime-gauge compaction in Lean 4 (`v4.37.0-rc1`).

## Gates

`nix flake check` runs lints, formatting, and `math-docs check`, and passes on a library that does not build. The gate before a commit is:

```nu
nix develop -c nu tasks.nu check
```

which runs `nix flake check`, compiles `Synora` and `Headlines` with `lake build --wfail`, and audits every headline declaration in `comparator/axiom-audit.lean` under `lake env lean --trust=0` to depend strictly on `[propext, Classical.choice, Quot.sound]` (or fewer).

## Proof discipline

- No `sorry` (except in `comparator/Challenge.lean`, whose solutions live in `comparator/Solution.lean` strictly outside `Challenge.lean`'s proof imports), no `native_decide`, no custom `axiom`.
- All maintained Markdown prose belongs in `README.md` or under `docs/` (`math-docs check` rejects unmanaged `.md` files elsewhere).
- Exploratory scripts and saved discovery data live in `recon/` and are falsification/discovery evidence, never proof.
- Sibling repositories (`incomplete`, `holes`, `parallaxis`, `pege`, `anamnesis`, `diakrisis`, `hodos`, `descent`, `amalgam`, `merismos`, `theaetetus`, `meno`) are read-only here; edits to them belong in those repos.
- Every core result must flow through the single interactive Face object `R₀(M) ⇌ F ⇌ U` in `Synora/Face.lean` (no ad-hoc multi-repo product tuples).
