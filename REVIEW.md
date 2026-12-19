State: READY FOR REVIEW
Turn: reviewer
Candidate: qkporlnypryqpqtqxxvtsukvkoolwukm / 93259fb7056706c6a0058adb3865be0e400a673f

# Pillar III, part 2 — Cliff A across a finite face

[Proposal §4.2](docs/proposal.md) asks when untwisted causal dynamics
can produce the observable transport and prices of a nonabelian twist.
Establish the commuting and single-clock wall and resolve both named
examples for the three causal families. The decisive experiment must
work for an observer who knows the interface and cannot inspect the bulk.

## Foundation

All thirteen accepted headlines through `f72081a1` remain untouched on
the single [interactive Face](Synora/Basic.lean). D29–D32 closed in
part 1. All Round 1 Pege bounds and sharp witnesses, finite stabilization
bounds, order-sensitive tick-2 controls, native simulations, and ordinal
results are preserved and integrated around the observable marked
transport face `transportFace L A` in
[Headline 14](comparator/Challenge.lean#L3036) and its matching
[solution](comparator/Solution.lean#L3084). Cliff B remains outside this
round.

## Current drawers

### D33 — Identify the transport that prices depend on

Status: addressed

- **Character-only blindness controls** ([Synora/CliffA.lean](Synora/CliffA.lean#L691-L780)):
  - `cayley_fullFaceEquiv_abelianAccum` (`Synora/CliffA.lean#L691`) proves
    every `cayleyTransportSystem χ` is `FullFaceEquiv` to the abelian
    accumulator `cayleyAbelianAccum χ`; `cayley_trivial_char_equiv_const`
    (`Synora/CliffA.lean#L707`) proves trivial character collapses to the
    constant one-state system `cayleyConstSystem Γ M`;
    `markedCharOnly_fullFaceEquiv_abelianAccum` (`Synora/CliffA.lean#L716`)
    gives the marked-alphabet form.
  - `charOnly_twist384_vs_c8_control` (`Synora/CliffA.lean#L736`)
    preserves the exact common-alphabet control using `TwistGamma384` as
    labels acting by `id` on `TwistGamma384` and by `twistChi8` on `C₈`
    with `MonoidHom.id`: both markings generate, their character-only
    systems are `FullFaceEquiv`, yet `C₈` has zero lending at `2` while
    `TwistGamma384` returns `(4, 8, 8)` and violates zero lending.
- **Observable marked transport & finite-clock rigidity**
  ([Synora/CliffADefs.lean](Synora/CliffADefs.lean#L127-L167),
  [Synora/CliffA.lean](Synora/CliffA.lean#L827-L1224)):
  - `transportFace L A := ⟨L, Bool × A⟩` and `markedTransportSystem gen χ`
    read `(g = 1, χ g)` before applying label `l` (no multiplication
    table, group-valued state, or price queries exposed).
  - `wordClock` is definitionally equal to `Synora.Feedback.clock`
    (`wordClock_eq_feedback_clock`, `Synora/CliffA.lean#L827`), and
    `testWordClock l₀ w` witnesses all word continuations
    (`wordTestShadow_eq_stepWord`, `Synora/CliffA.lean#L855`).
  - `markedTransport_fullFaceEquiv_iff_iso` (`Synora/CliffA.lean#L931`)
    proves that for finite generated marked groups, `FullFaceEquiv` on
    `transportFace L A` holds iff there exists a label- and
    character-preserving group isomorphism `e : Γ₁ ≃* Γ₂`.
  - `pege_invariants_of_mulEquiv` (`Synora/CliffA.lean#L1150`) and
    `markedTransport_fullFaceEquiv_prices_eq` (`Synora/CliffA.lean#L1194`)
    derive presentation-independent invariance of `sylowFloor`,
    `pPowerFloor`, `oPrimeFloor`, `floor`, `indexGcd`, `divDefect`, and
    `FullFaceEquiv (cliffAGaugeSystem χ₁) (cliffAGaugeSystem χ₂)`.
- **Marked lifts, `Q₈` word relations, Zarhin recovery, & directional
  control** ([Synora/CliffADefs.lean](Synora/CliffADefs.lean#L171-L233),
  [Synora/CliffA.lean](Synora/CliffA.lean#L780-L824),
  [Synora/CliffA.lean](Synora/CliffA.lean#L1225-L1649)):
  - `twist384Gen_generates` (`Synora/CliffA.lean#L1225`) and
    `sl23Gen_generates` (`Synora/CliffA.lean#L1307`) prove both explicit
    finite label markings (`Fin 5` and `Fin 3`) generate their full
    groups.
  - `twist384_q8_word_identification` (`Synora/CliffA.lean#L1452`)
    identifies `Subgroup.closure {twist384Gen 2, twist384Gen 3} = twist384Sylow ⊓ oPrime TwistGamma384 2` of order `8` and derives its
    observable return-bit `Q₈` word relations on every `U`
    `FullFaceEquiv` to `twist384TransportSys`.
  - `twist384_word_tests_recover_zarhin` (`Synora/CliffA.lean#L1533`)
    connects the 16 marked complement lifts (`liftAWord`, `liftBWord`) to
    explicit commutator (`commWord`), eighth-power (`pow8Word`), and
    square (`sqBWord`) finite-clock return-bit tests (`zarhinWordRead`),
    recovering `zarhinMap`, the `4 / 6 / 6` fiber sizes, exact validity
    locus (`Valid twistChi8 2 (compSub384 x)`), and invalid Hall class
    `0` on every `U` `FullFaceEquiv` to `twist384TransportSys`.
  - Retained `sl23_cliffA_breach`, `cliffAGauge_lending_bounded_of_exp_commutator`,
    `ut3_lending_two_separation`, and added the directional-implication
    trivial-character control `twist384_trivial_char_zero_lending`
    (`Synora/CliffA.lean#L780`: non-abelian `R₂`, yet `Valid 1 q ⊤`,
    `gaugeShadow = (1, 1, 1)`, zero lending at `2`, and pure gauge).

### D34 — Derive the causal wall from the same experiment

Status: addressed

- **Stateless block-boundary adapters & native run agreement**
  ([Synora/CliffADefs.lean](Synora/CliffADefs.lean#L357-L433),
  [Synora/CliffADefs.lean](Synora/CliffADefs.lean#L533-L570),
  [Synora/CliffACausal.lean](Synora/CliffACausal.lean#L761-L826)):
  - Defined stateless block-boundary adapters `mgsysBlockSystem`,
    `heytingBlockSystem`, and `mutualBlockSystem` directly on
    `transportFace L A`: each label applies a fixed pulse word and reads
    only `m` fixed vertex truths / world memberships / sentence truths
    through a fixed `decode : (Fin m → Bool) → Bool × A`.
  - `mgsysBlock_agrees_with_native` (`Synora/CliffACausal.lean#L761`) and
    `heytingBlock_agrees_with_native` (`Synora/CliffACausal.lean#L807`)
    prove exact agreement with native `MGSys.boxesAt`/`MGSys.val` and
    `heytingModSystem` runs.
- **Realized-group quotient & commuting / single-clock abelian wall
  (arbitrary bulk)** ([Synora/CliffACausal.lean](Synora/CliffACausal.lean#L590-L892),
  [Synora/CliffACausal.lean](Synora/CliffACausal.lean#L1837-L1910)):
  - `realizes_equal_init_action_forces_equal_prod`
    (`Synora/CliffACausal.lean#L590`) and
    `realizes_quotient_of_reachable_actions`
    (`Synora/CliffACausal.lean#L640`) prove any realization `U` of
    `(Γ, gen, χ)` on `transportFace L A` yields `Γ` as a surjective
    homomorphic image of `reachableActionMonoid U`.
  - `realizes_commuting_forces_abelian_and_wall`
    (`Synora/CliffACausal.lean#L719`) proves that any commuting
    realization (`CommutesOnReachable U`, without assuming a finite bulk)
    forces abelian `Γ`, `Complemented Γ`, zero lending at every prime,
    pure gauge, and zero coprime price defect.
  - `mgsysBlock_singleClock_commutes` (`Synora/CliffACausal.lean#L827`)
    and `mgsysBlock_singleClock_abelian_wall`
    (`Synora/CliffACausal.lean#L874`) derive this full wall for every
    single-clock `MGSys V Unit` (finite or infinite `V`);
    `unaryCycleBlockSystem_fullFaceEquiv`
    (`Synora/CliffACausal.lean#L1837`) proves non-vacuity by realizing
    every cyclic `C_N` on `V = ℕ ⊕ Fin (1 + bitWidth C_N)`.
- **Explicit finite `wordClock` obstructions against both named targets
  & evolving `Holes.Mutual`** ([Synora/CliffACausal.lean](Synora/CliffACausal.lean#L893-L1515),
  [Synora/CliffACausal.lean](Synora/CliffACausal.lean#L1925-L1970)):
  - `distinguish_of_repeated_equal_shadow`
    (`Synora/CliffACausal.lean#L893`), `mgsysBlock_finite_obstruction`
    (`Synora/CliffACausal.lean#L1118`), `heytingBlock_arbitrary_obstruction`
    (`Synora/CliffACausal.lean#L1282`), `mutualBlock_obstruction`
    (`Synora/CliffACausal.lean#L1444`), and `named_target_obstructions`
    (`Synora/CliffACausal.lean#L1925`) exclude nontrivial transport with
    explicit finite `wordClock` distinguishing protocols against both
    `twist384TransportSys` and `sl23TransportSys`, while preserving the
    tick-2 non-commutativity controls (`noncommMGSys_face_noncomm`,
    `noncommHFrame4_face_noncomm`) and finite transition-monoid bounds.
  - `mutualEvolvingSystem` / `selfEvolvingSystem` on `mutualFlipFace`
    implement genuine evolving room exchange with `.flip`'s `Mutual.rho0`
    assignment reset; `mutualEvolving_fullFaceEquiv_selfEvolving`
    (`Synora/CliffACausal.lean#L1422`) proves invisibility under all
    adaptive native tests, transferring to the length-`≤ 1` obstruction
    in `mutualBlock_obstruction` while keeping the `ω * k` vs. `< ω ^ ω`
    ordinal separation (`mutual_trivial_holonomy_and_ordinal_jump`)
    distinct.
  - Housekeeping: corrected simulation theorem names and updated all
    module/README descriptions to describe mask updates as deflationary
    (with `mgsysStep_idle` proving the idle mask is the identity, not
    antitone) and distinct from part 1's spatial signed shift.

### D35 — Decide what survives a finite boundary with unbounded bulk

Status: addressed

- **Positive realization on countable two-clock untwisted `MGSys`**
  ([Synora/CliffADefs.lean](Synora/CliffADefs.lean#L574-L660),
  [Synora/CliffACausal.lean](Synora/CliffACausal.lean#L1518-L1835)):
  - Proved the write-once tape invariants `tapeEncodes_step`
    (`Synora/CliffACausal.lean#L1518`), `tapeEncodes_stepWord`
    (`Synora/CliffACausal.lean#L1580`), `tapeEncodes_unique`
    (`Synora/CliffACausal.lean#L1595`), `readTapeBits_of_tapeEncodes`
    (`Synora/CliffACausal.lean#L1621`), and the concrete `101100` probe
    `tape_probe_101100` (`Synora/CliffACausal.lean#L1632`: exact
    `TF, FT, TF, TF, FT, FT, TT` for sites `0..6`).
  - `tapeBlockSystem_fullFaceEquiv` (`Synora/CliffACausal.lean#L1768`)
    realizes *every* finite marked group `(Γ, gen, χ)` on `transportFace L A` via the countable untwisted two-clock `MGSys`
    `tapeGroupMGSys gen χ` (`V = ℕ ⊕ Fin (1 + bitWidth A)`, `C = Bool`,
    nonempty fixed-width binary label codes `tapeLabelEncode`, and
    `1 + bitWidth A` nonlocal output vertices `Sum.inr` read through the
    stateless boundary decoder `tapeOutputDecode`), explicitly accounting
    for unbounded fresh tape sites and nonlocal output truths `MGSys.f`.
  - Instantiated for both named targets: `twist384_tapeBlock_realization`
    (`Synora/CliffACausal.lean#L1814`, transferring `FullFaceEquiv`,
    `zarhinWordRead = zarhinMap`, validity locus, and invalid Hall class
    `0`) and `sl23_tapeBlock_realization`
    (`Synora/CliffACausal.lean#L1828`).
- **Complementary obstructions on infinite bulk**:
  - **Finite box support (`MGSys`)**: `mgsysBlock_finiteSupport_obstruction`
    (`Synora/CliffACausal.lean#L1016`) proves that on any finite or
    infinite `MGSys` where each observed vertex `obs i` has fixed finite
    box support `S i` (union cardinality `K`), repeated-block shadows
    stabilize (changing at most `K` times) and admit an explicit finite
    `wordClock` distinguishing protocol of length
    `≤ orderOf (gen l) * K + 1` against every nontrivial `(Γ, gen, χ)`.
  - **Arbitrary finite or infinite `HFrame` (zero rank bound)**:
    `accWord_trans` (`Synora/CliffACausal.lean#L1176`) proves
    transitivity of composed accessibility along any nonempty modal word
    via `F.acc_trans` (preserving `F.IsMax`), `heyting_block_increasing`
    (`Synora/CliffACausal.lean#L1222`) derives `T S ⊆ T (T S)`, and
    `heytingBlock_arbitrary_obstruction` (`Synora/CliffACausal.lean#L1282`)
    proves eventual stabilization on `m` observed worlds and an explicit
    finite `wordClock` distinguishing protocol of length
    `≤ orderOf (gen l) * (m + 1) + 1` against every nontrivial
    `(Γ, gen, χ)`, with zero finiteness or rank-bound assumption.

## Verification

- `nix develop -c nu tasks.nu check`: **PASSED** — all 8 flake checks
  (`statix`, `deadnix`, `gitleaks`, `shellcheck`, `actionlint`, `markers`,
  `docs`, `formatting`), `Synora` built with `--wfail`, `Headlines` built,
  and all 14 `--trust=0` axiom audits in `comparator/axiom-audit.lean`
  passed strictly within `[propext, Classical.choice, Quot.sound]`.
- `nix develop -c math-verify`: **PASSED** (22m3s) — `math-docs check`
  86/86 OK, Comparator export of all 14 headlines including updated
  `Headline.cliff_a_commutator_dichotomy`, `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!`.
- Updated [README.md](README.md) with accurate hypotheses and ran
  `nix develop -c math-docs update` and `nix fmt`.
