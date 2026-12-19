State: READY FOR REVIEW
Turn: reviewer
Candidate: rtlmknutqqnmxvkqnszrsmwmpxskoxxw / c251d84a540fc89e649ee83118f8d8089c8be8c6

# Pillar III, part 2 — Cliff A: The Commutator Dichotomy (`[R, R] ≠ 1`) & Causal Aperiodicity Wall

Completes the final open section of [Proposal §4.2](docs/proposal.md) on `Synora.Face` via Headline 14 ([`Headline.cliff_a_commutator_dichotomy`](comparator/Challenge.lean#L2995)) while preserving all thirteen prior headlines and their solutions.

## Summary of Candidate (`c251d84a`)

1. **Pure Definitions ([`Synora/CliffADefs.lean`](Synora/CliffADefs.lean)):**
   - General transition submonoids (`stepEnd`, `transitionSubmonoid`), aperiodicity (`IsAperiodic`), and Krohn–Rhodes group divisors (`DividesByGroup`) on any `FaceSystem`.
   - Unified operational gauge face `cliffAGaugeFace` combining prime-power lending `(p, k) ↦ (μ_p(k), ν′_p(k), ν_p(k))` and modulus resolution `q ↦ (floor χ q, indexGcd χ q)`, with face-level predicates `GaugeZeroLendingAt`, `GaugeLendingBoundedAt`, `GaugePureAt`, pinned exteriors (`twist384GaugeSys`, `sl23GaugeSys`, `ut3GaugeSys`, `cyclicWindingGaugeSys`), and the Cayley transport coalgebra `cayleyTransportSystem`.
   - Interactive causal-graph `FaceSystem`s for multi-clock `MGSys` (`mgsysFaceSystem`, `msysToMGSys`, `clockMaskProto`, `noncommMGSys`), 2D Heyting–GL frames (`heytingModSystem`, `boxOp`, `noncommHFrame4`, `noncommUpset4`), and mutual observation (`mutualRoomSystem`, `selfRoomSystem`).
2. **Commutator Dichotomy on `cliffAGaugeFace` ([`Synora/CliffA.lean`](Synora/CliffA.lean)):**
   - Proves passive-protocol invariance of `GaugeZeroLendingAt`, `GaugeLendingBoundedAt`, and `GaugePureAt`.
   - Lifts `Pege.Universal.oPrimeFloor_le_sylowFloor_of_exp_commutator` to the universal `exp(R′)` lending ceiling `cliffAGauge_lending_bounded_of_exp_commutator` and proves the global Abelian Compaction Wall (`cliffAGauge_abelian_compaction_wall`, specialized to `cyclicWindingGaugeSys_wall`): whenever every hyperfocal subgroup `P ⊓ O^p(Γ)` is abelian (`[R, R] = 1`), `Complemented Γ`, zero lending (`μ = ν′ = ν`) at every prime, pure gauge (`floor = indexGcd`) at every nonzero modulus, and zero coprime catalysis (`divDefect (priceField χ) a b = 0`) all hold simultaneously.
   - Separates the wall passively on `cliffAGaugeFace` from three non-abelian witnesses:
     - **`TwistGamma384` (`twist384_cliffA_breach`):** exact shadow `(4, 8, 8)` at `(2, 1)`, `oPrimeFloor twistChi8 2 k = 8` for all `k ≥ 1`, tight `e = 1` bound (`twist384_hyperfocal_commutator_sq`), non-abelian `R₂`, Zarhin's `4 / 6 / 6` partition and exact validity locus (`twist384_valid_compSub_iff`, Hall class `0` invalid), and passive separation from every exterior with abelian Sylow-2 hyperfocal subgroup.
     - **`SL(2,3) ∘ C₁₆` (`sl23_cliffA_breach`):** simultaneous Sylow-2 lending `(2, 4, 4)` at `(2, 2)` (`sl23_lending_at_two_two`) and coprime catalysis `(3, 3), (4, 2), (6, 6)` (`divDefect = log 2`), non-abelian `R₂`, and passive separation from every abelian-hyperfocal exterior.
     - **`UT₃(ℤ/9ℤ) ⋊ C₄ ∘ C₂₄₃` (`ut3_lending_two_separation`):** sharp `lending = 2` (`μ₃(2) = 9 < 27 = ν₃(1)`), obeying `GaugeLendingBoundedAt _ 3 2`, violating `GaugeLendingBoundedAt _ 3 1`, and passively separating from every exterior whose Sylow-3 hyperfocal commutator has exponent dividing `3`.
   - Proves `cayley_transitionSubmonoid_equiv` (`Γ ≃* transitionSubmonoid (cayleyTransportSystem χ)`), `cayley_dividesByGroup_self`, and `cayley_not_isAperiodic_of_nontrivial` as the positive counterpart.
3. **Causal-Graph Aperiodicity Wall ([`Synora/CliffACausal.lean`](Synora/CliffACausal.lean)):**
   - Proves the universal Krohn–Rhodes obstruction `subsingleton_of_group_divisor_of_aperiodic`: every group dividing an aperiodic transition submonoid is trivial (`Subsingleton`).
   - **Multi-clock `MGSys` (and embedded `MSys`):** `mgsysFaceSystem_clockMask_run` / `msysToMGSys_boxesAt_and_val` simulate `MGSys`/`MSys` tick-for-tick; `noncommMGSys_face_noncomm` exhibits tick-2 face-shadow separation (`true ≠ false`) and non-commuting clock steps on 1 vertex, 2 clocks; yet `mgsys_transition_pow_stab` (`f ^ (2 * |V| * |C| + 1) = f ^ (2 * |V| * |C|)`) and `mgsys_no_nontrivial_group_divisor` bar every nontrivial group divisor across all finite `MGSys`.
   - **2D Heyting–GL `(□_i, □_c)`:** `boxOp_upward_closed` preserves upsets; `noncommHFrame4_face_noncomm` separates `[□_c, □_i]` from `[□_i, □_c]` at tick 2 (`{0, 1, 2} ≠ Set.univ`) on both `noncommUpset4 = {2, 3}` and `∅`; yet `heyting_nonempty_pow_eq_univ` (`f ^ |W| = const Set.univ` via `rankI_lt_card`) and `heyting_no_nontrivial_group_divisor` bar every nontrivial group divisor across all finite `HFrame`s.
   - **Mutual observation (`Holes.Mutual`):** `mutual_trivial_holonomy_and_ordinal_jump` establishes `FullFaceEquiv (mutualRoomSystem α false) (mutualRoomSystem α true)` and `FullFaceEquiv (mutualRoomSystem α s) (selfRoomSystem α)` for all ordinals `α` (trivial room-exchange holonomy), contrasted with `Observer.exact_tower` (`ω * k`) vs. `Mutual.exists_firstFails_mutual` (`< ω ^ ω`).
4. **Comparator & Documentation:**
   - Exported `Headline.cliff_a_commutator_dichotomy` in [`comparator/Challenge.lean`](comparator/Challenge.lean#L2995) (proof-free `*Defs` imports only, zero `match`), proved in [`comparator/Solution.lean`](comparator/Solution.lean#L3086), audited in [`comparator/axiom-audit.lean`](comparator/axiom-audit.lean), and documented in [`README.md`](README.md).

## Verification Evidence

- `uv run recon/pillar3_cliff_a.py` → exit `0` (finite discovery assertions passed).
- `nix develop -c math-docs update` → `86 Total, 86 OK, 0 Errors`.
- `nix fmt` → exit `0`.
- `nix develop -c nu tasks.nu check` → all 8 flake checks passed (`statix`, `deadnix`, `gitleaks`, `shellcheck`, `actionlint`, `markers`, `docs`, `formatting`); `Synora` (`--wfail`) and `Headlines` built cleanly; all 14 `--trust=0` axiom audits in `comparator/axiom-audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (or `[propext]`).
- `nix develop -c math-verify` (on candidate `c251d84a`) → `86/86 OK`, Comparator export of all 14 headlines, `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!` (22m28s).
