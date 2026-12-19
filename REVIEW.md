State: READY FOR REVIEW
Turn: reviewer
Candidate: ttzpuxlupokotkxrtlozxunwrqnmwpyz / dbe4068f0f009ab06d1a5a497326a7772e9cdd76

# Pillar III, part 1 — Exact abelian compaction

Resubmitted around a single fixed-cycle compaction construction `compactCycle G`
for arbitrary successor rings `G : Graph (Fin N)` (`N > 0`), with all twelve
previously accepted headlines through `ba83542b`, the single interactive face in
[Basic.lean](Synora/Basic.lean), and the prior variable-word, two-clock,
spatial-cover, temporal-compression, and abelian-wall results preserved. All new
compaction laws, converse directions, and separating controls are exported in
[`Headline.exact_abelian_compaction`](comparator/Challenge.lean#L2529) and
proved in [`comparator/Solution.lean`](comparator/Solution.lean#L2590).

### D29 — Keep the input cycle fixed

Status: addressed

- **Fixed-cycle face system and shadow law:** On `cycleCompactionFace`,
  `fixedCycleShadow` and `fixedCycleSystem` in
  [AbelianCompactionDefs.lean](Synora/AbelianCompactionDefs.lean) hold an
  arbitrary successor ring `G : Graph (Fin N)` (`∀ j, G.next j = j + 1`) fixed
  and minimize actual limit failures over fair `k`-periodic schedules.
  [`fixedCycleShadow_eq`](Synora/AbelianCompaction.lean#L968) (using
  `ring_lower` and `ring_optimum` on `G`) proves that a positive divisor `k` is
  admissible iff `G.twist` repeats at `k`, with exact price
  `(N / k) * (count (word G.twist) k % 2)`.
- **Full equivalence to the compacted interior:**
  [`fixedCycle_fullFaceEquiv_compactedInterior`](Synora/AbelianCompaction.lean#L1081)
  proves `FullFaceEquiv (fixedCycleSystem G) (compactedInteriorSystem (compactCycle G))`.
- **Exact equivalence classification:**
  [`fixedCycle_passiveFaceEquiv_iff`](Synora/AbelianCompaction.lean#L1210) and
  [`fixedCycle_fullFaceEquiv_iff`](Synora/AbelianCompaction.lean#L1301) classify
  both passive and full equivalence of fixed successor rings on
  `cycleCompactionFace` by `(N, leastTwistPeriod G, primitiveBlockParity G)`.
- **Separating controls:**
  - [`twoRoom_00_vs_11_control`](Synora/AbelianCompaction.lean#L1328): both
    `zeroCycleGraph 2` (`00`) and `pulseCycleGraph 2 1` (`11`) have `N = 2` and
    even total parity `0`; every fair period-1 schedule has `0` vs. `2` failed
    equations; `fixedCycleShadow` returns `some 0` vs. `some 2` (passive
    separation); shared `fullClock` vertex-0 reads on `msysFace (Fin 2)` give
    `T, T, T, …` vs. `T, F, F, …`; global potential `01` cancels all twists on
    `11` while breaking `rotSubgroup 2 1`-invariance; and `compactCycle G11 = liftInterior (compactCycle (pulseCycleGraph 1 1)) 2` kills total parity while the base block has holonomy `1`.
  - [`sixRoom_100000_vs_101010_control`](Synora/AbelianCompaction.lean#L1448):
    both `pulseCycleGraph 6 6` (`100000`) and `pulseCycleGraph 6 2` (`101010`)
    have `N = 6` and odd total parity `1`, with `leastTwistPeriod = 6` vs. `2`,
    disagreeing at period `2` (`none` vs. `some 3`, passive separation).
- **Variable-word recovery & scope of `2^{v_2(N)}`:**
  `varWordFixedShadow` / `varWordFixedSystem` recover the variable-word
  experiment by minimizing `fixedCycleShadow G k` over fixed rings `G` of size
  `N` and total parity `hol`
  ([`varWordFixedShadow_eq_bocksteinGerbeShadow`](Synora/BocksteinCover.lean#L514),
  [`causalCycle_fullFaceEquiv_bocksteinGerbe`](Synora/BocksteinCover.lean#L713)).
  Both [Challenge.lean](comparator/Challenge.lean#L2529) and [README.md](README.md)
  state explicitly that `2^{v_2(N)}` is the least odd period of the
  variable-word odd-parity experiment (`OddBlock N k`), whereas a fixed cycle
  `G` is governed by `(N, leastTwistPeriod G, primitiveBlockParity G)`.

### D30 — Derive the cost from the representatives that repair produces

Status: addressed

- **Edge-by-edge residual identity:** With internal twist cochain
  `t = (compactCycle G).twist` and actual flip indicator `limitFlip G W`,
  [`erased_failure_iff_residual`](Synora/AbelianCompaction.lean#L732) and
  [`failures_eq_supportCard_residual`](Synora/AbelianCompaction.lean#L797)
  identify failed limit equations edge by edge with
  `cochainResidual t (limitFlip G W) = t + δf` and prove
  `failures G ((G.system id).limit W) = supportCard (cochainResidual t (limitFlip G W))`
  for arbitrary schedules `W`.
- **Period invariance & fixed-cycle constrained orbit:** Period `k` is
  identified with invariance under `rotSubgroup N k` (of index `k` for positive
  divisors `k ∣ N`). `compactedInteriorShadow` requires both `t` and the section
  change `f` to be `rotSubgroup N k`-invariant;
  [`compactedInteriorShadow_eq`](Synora/AbelianCompaction.lean#L1004) derives
  the constrained-orbit minimum support `(N / k) * (count t k % 2)`,
  [`fixedCycle_attains_interior`](Synora/AbelianCompaction.lean#L1097) exhibits
  a fair 2-clock schedule on `G` attaining it via its invariant `limitFlip`, and
  [`twoRoom_00_vs_11_control`](Synora/AbelianCompaction.lean#L1328) witnesses
  that `01` cancels `11` while failing `rotSubgroup 2 1`-invariance.
- **Variable-word representative-support comparison:** `bocksteinGerbeShadow` in
  [AbelianCompactionDefs.lean](Synora/AbelianCompactionDefs.lean) now minimizes
  actual `supportCard s` over `H`-invariant representatives `s` in
  `bocksteinClass N hol` (`H.index = k`). Both witness directions are proved:
  - Direction 1 ([`periodic_repair_to_pege_rep`](Synora/BocksteinCover.lean#L302)):
    any `k`-periodic repair `W` on a fixed ring `G` of parity `hol` produces an
    invariant Pege representative `s = t + δ(limitFlip G W)` with
    `supportCard s = failures G ((G.system id).limit W)`.
  - Direction 2 ([`pege_rep_to_sync_repair`](Synora/BocksteinCover.lean#L357)):
    any `H`-invariant representative `s` in `bocksteinClass N hol` (`H.index = k`)
    gives `G = graphOfCochain s` whose shared synchronous `fullClock` limit has
    `failures = supportCard s`.
- **Derived formulas and `N = k = 3` control:**
  [`bocksteinGerbeShadow_false`](Synora/BocksteinCover.lean#L571) and
  [`bocksteinGerbeShadow_true`](Synora/BocksteinCover.lean#L586) derive the
  `0` / `N / k` subgroup-order formulas for all `N ≥ 1` (including `hol = false`
  and `N = 1`). [`repCost_N3_k3_control`](Synora/BocksteinCover.lean#L804)
  explicitly compares `111` (support `3`) and `100` (support `1`) in
  `bocksteinClass 3 true` via potential `001`, both fixed by `⊥` (`index = 3`),
  with `bocksteinGerbeShadow 3 true 3 = some 1`.

### D31 — Construct the synchronous interior and its degree-two obstruction

Status: addressed

- **Marked cyclic extension & degree-2 cocycle:**
  [`CompactedCycle`](Synora/AbelianCompactionDefs.lean#L67),
  [`signedShift`](Synora/AbelianCompactionDefs.lean#L83),
  [`bocksteinCocycle`](Synora/AbelianCompactionDefs.lean#L89), and
  [`MarkedExt`](Synora/AbelianCompactionDefs.lean#L94) construct the marked
  cyclic extension directly from `G`.
  [`signedShift_iterate_N`](Synora/AbelianCompaction.lean#L293) proves the
  `N`-th iterate adds `holonomy t`, and
  [`signedShift_iterate_add`](Synora/AbelianCompaction.lean#L323) derives
  `bocksteinCocycle N (holonomy t) a b` as the fiber defect of lifted rotations.
- **Independent synchronous 1-room interior:**
  [`syncStep`](Synora/AbelianCompactionDefs.lean#L120),
  [`syncRead`](Synora/AbelianCompactionDefs.lean#L128), and
  [`syncInteriorSystem`](Synora/AbelianCompactionDefs.lean#L134) evolve the
  internal flip field strictly from `I.twist`, `I.initVal`, and the tick mask
  (without invoking `MSys.boxesAt`).
  [`syncInterior_fullFaceEquiv`](Synora/AbelianCompaction.lean#L536) proves
  tick-for-tick bisimulation and `FullFaceEquiv` on `msysFace (Fin N)` with
  `G.system c` for every successor ring `G` and arbitrary schedule `(c, W)`.
- **Cover functoriality:**
  [`GraphCoverHom`](Synora/AbelianCompactionDefs.lean#L377),
  [`CoverHom`](Synora/AbelianCompactionDefs.lean#L404), and
  [`compactCoverHom`](Synora/AbelianCompaction.lean#L560) implement `K` on
  cyclic covers, preserving `id` (`compactCoverHom_id`), `comp`
  (`compactCoverHom_comp`), `liftCycleGraph ↔ liftInterior`
  ([`compactCycle_liftCycleGraph`](Synora/AbelianCompaction.lean#L628)),
  `signedShift` ([`CoverHom.signedShift_comm`](Synora/AbelianCompaction.lean#L654)),
  `syncStep` ([`CoverHom.syncStep_comm`](Synora/AbelianCompaction.lean#L663)),
  `syncRead` ([`CoverHom.syncRead_comm`](Synora/AbelianCompaction.lean#L674)),
  and holonomy scaling
  ([`holonomy_liftInterior`](Synora/AbelianCompaction.lean#L685)).
- **Degree-2 splitting, finite rotation-set covers & controls:**
  - [`bocksteinCocycle_splits_iff`](Synora/BocksteinCover.lean#L841) and
    [`bocksteinCocycle_splits_iff_pege`](Synora/BocksteinCover.lean#L1001) prove
    `CocycleSplitsOn (bocksteinCocycle N 1) H ↔ (Nat.card H).Coprime 2 ↔ Pege.Valid (windingObstruction N) 2 H ∧ ∃ s, obs s = classOf unitWinding ∧ H fixes s`.
  - [`coverSplits_iff_stabilizers`](Synora/BocksteinCover.lean#L1014) proves
    orbit-wise splitting on arbitrary `C_N`-sets `E`,
    [`coverSplits_card_ge`](Synora/BocksteinCover.lean#L1209) proves the
    universal lower bound `2 ^ N.factorization 2 ≤ Fintype.card E` on every
    nonempty finite splitting cover,
    [`bockstein_transitive_cover_attains`](Synora/BocksteinCover.lean#L1245)
    attains it on the transitive cover
    `C_N ⧸ rotSubgroup N (2 ^ N.factorization 2)`,
    [`oddBlock_iff_transitive_cover`](Synora/BocksteinCover.lean#L1313) keeps
    index-`k` probes explicitly transitive, and
    [`oddBlock_floor_eq_all_five`](Synora/BocksteinCover.lean#L1476) unifies all
    five `2^{v_2(N)}` floor characterizations (explicitly documented as a Lean
    model of the mod-2 result in `Hodos.CyclicIndex.bocksteinOrbitFloor`, proved
    directly in Lean without claiming a cross-kernel Agda import).
  - [`c3_bockstein_control`](Synora/BocksteinCover.lean#L1364) verifies that at
    `N = 3`, `unitWinding 3` is nonzero in Pege while `bocksteinCocycle 3 1` is
    the coboundary of `x ↦ x.val % 2` on `⊤`, yet period-1 costs return `some 3`
    vs. `some 0`.
  - [`c4_bockstein_control`](Synora/BocksteinCover.lean#L1401) verifies that at
    `N = 4`, doubling annihilates `bocksteinCocycle 4 1`, yet it fails to split
    on `rotSubgroup 4 2 = {0, 2}` and every nonempty finite splitting cover has
    cardinality at least `4`.

### D32 — Correct the scope of the submitted discovery evidence

Status: addressed

- Removed the dead `pass` loop in [`recon/pillar3_cliff_a.py`](recon/pillar3_cliff_a.py),
  rewrote the module docstring to state the exact scope tested (`TwistGamma384`
  `oPrimeFloor` at `p = 2, k ∈ {1, 2, 3}`, 1-vertex 2-clock `MGSys` monoid size
  7 and aperiodicity index 2, and 4-world Heyting non-commutativity plus
  nilpotence of all nonempty words), and added explicit failing `assert`s for
  every reported check.

## Verification

- `uv run recon/pillar3_cliff_a.py`: exited `0` (all assertions pass).
- `nix develop -c nu tasks.nu check`: all 8 flake checks passed (`statix`,
  `deadnix`, `gitleaks`, `shellcheck`, `actionlint`, `markers`, `docs`,
  `formatting`), `Synora` and `Headlines` built cleanly, and all 13 `--trust=0`
  axiom audits in `comparator/axiom-audit.lean` passed strictly within
  `[propext, Classical.choice, Quot.sound]`.
- `nix develop -c math-verify`: `math-docs check` (`79/79 OK`), Comparator
  export, `nanoda` kernel (`nanoda kernel accepts the solution`), and Lean
  default kernel (`Lean default kernel accepts the solution`,
  `Your solution is okay!`).
