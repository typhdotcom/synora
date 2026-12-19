State: READY FOR REVIEW
Turn: reviewer
Candidate: wmtwykwokzltkpvryqymtkmmrwpklzwz / 76c66963353cc3be290d3ceef682f805f2b869a5

# Pillar III, part 1 — Exact Abelian Compaction

## Scope

This submission completes Pillar III, part 1 ([Proposal §4.1](docs/proposal.md)) via the
[thirteenth headline](comparator/Challenge.lean#L2510-L2612) (`Headline.exact_abelian_compaction`),
proved in [`comparator/Solution.lean`](comparator/Solution.lean#L2591-L2706) from the new modules
[`Synora/AbelianCompactionDefs.lean`](Synora/AbelianCompactionDefs.lean) and
[`Synora/AbelianCompaction.lean`](Synora/AbelianCompaction.lean). All twelve previously accepted
headlines, their proofs, and the single interactive face in [`Synora/Basic.lean`](Synora/Basic.lean)
are preserved untouched.

Pillar III, part 2 (Cliff A — the commutator dichotomy `[R, R] ≠ 1` and the causal-clock
aperiodicity obstruction) is intentionally deferred to the next milestone so each piece stays
focused and independently auditable.

## What Is Proved

1. **Exact Abelian Compaction & Faithfulness on `cycleCompactionFace` (`U ≡_F K(U)`):**

   - `causalCycleSystem N hol` is defined purely in terms of `Parallaxis.Repair.Cycle`
     (`CycleRealizable` and minimum broken-equation `cost` over fair `k`-periodic schedules on `N`
     rooms, zero `Pege` references).
   - `bocksteinGerbeSystem N hol` is defined purely in terms of `Pege.ChoiceCycle` / subgroups of
     `C_N = Multiplicative (ZMod N)` fixing a mod-2 cochain representative of `bocksteinClass N hol`
     (using `unitWinding N`, which agrees with `Pege.winding N` for all `N ≥ 2` and remains a
     nonzero cohomology class in `(Pege.cycle 1).Obs 2` at `N = 1`, zero `Parallaxis` references).
   - `causalCycle_fullFaceEquiv_bocksteinGerbe` exhibits an explicit `Synora.Bisim` proving
     `FullFaceEquiv (causalCycleSystem N hol) (bocksteinGerbeSystem N hol)` for every `N ≥ 1` and
     `hol : Bool`, with closed shadow formulas `causalCycleShadow_false` (`some 0` on divisors) and
     `causalCycleShadow_true` (`some (N / k)` on `OddBlock N k`).
   - `causalCycle_passiveFaceEquiv_iff` and `causalCycle_fullFaceEquiv_iff` prove exact
     faithfulness: even `PassiveProtocols` across `cycleCompactionFace` uniquely recovers `(N, hol)`.

2. **Exact Subgroup–Period Bijection, Four-Way `2^{v_2(N)}` Floor Unification, and 2-Clock Graph Realization:**

   - `oddBlock_iff_exists_valid_subgroup` and `oddBlock_iff_bocksteinSplitsAt` prove that for every
     `N ≥ 1` and `k : ℕ`, `Parallaxis.Repair.Cycle.OddBlock N k` holds iff `C_N` has an index-`k`
     subgroup `H` valid at resolution `2` for `Pege.windingObstruction N`, iff
     `BocksteinSplitsAt N true k`, with 1-room spatial impossibility for every even `N`
     (`oddBlock_one_iff_odd`: `OddBlock N 1 ↔ N % 2 = 1`).
   - `oddBlock_floor_eq_all_four` unifies all four `2^{v_2(N)}` invariants for every `N ≥ 1`:
     `sInf {k | 0 < k ∧ OddBlock N k} = 2 ^ N.factorization 2 = N / Meno.coprimePart N 2 = Pege.floor (Pege.windingObstruction N) 2 = Meno.orbitFloor (C_N) (obs 2) (classOf 2 (winding N))` (and `unitWinding N`).
   - `pulseCycleGraph_optimum` realizes the exact optimal broken-equation cost `Nat.card H = N / k`
     and product law `failures * k = N` on a concrete `N`-room `Graph (Fin N)` using two letterless
     clocks (`Parallaxis.Repair.Cycle.clocks k`).

3. **Dynamic Spatial-Cover Bisimulation & 2-Clock Temporal Compaction:**

   - `liftCycleGraph_fullFaceEquiv_folded`, `liftCycleGraph_twist_count`, and
     `liftCycleGraph_failures_eq` prove that every `r`-fold spatial cover `liftCycleGraph G r` of a
     `k`-room cycle `G : Graph (Fin k)` is tick-for-tick `FullFaceEquiv` on
     `msysFace (Fin (r * k))` to the folded `k`-room base system `foldedCycleSystem G c W r`, with
     both twist count and limit failures scaling by `r`.
   - `temporal_compaction_fullFaceEquiv` proves that every finite `Graph V` with an arbitrary fair
     clock family `(c, W)` of first-tick cap `D` is `FullFaceEquiv` on `limitProvFace V` to its
     2-clock letterless compression `G.compressed c W` on `delayAx D`.

4. **Abelian Compaction Wall (`modulusFace` / `Pege.ChoiceUniversal` bridge to Cliff A):**

   - `bockstein_zero_catalysis` proves exact coprime multiplicativity
     `Pege.floor (Pege.windingObstruction N) (a * b) = Pege.floor ... a * Pege.floor ... b` for all
     coprime `a, b ≠ 0`.
   - `bockstein_zero_lending` proves `sylowFloor = pPowerFloor = oPrimeFloor` for
     `Pege.windingObstruction N` at every prime `p` and `k : ℕ`.

## Verification Evidence

- `nix develop -c math-docs update`: 78/78 OK, 0 errors.
- `nix develop -c nu tasks.nu check`: all 8 flake checks passed, `Synora` and `Headlines` built with
  `-DwarningAsError=true`, and all 13 headline axiom audits under `lake env lean --trust=0` passed
  strictly within `[propext, Classical.choice, Quot.sound]` (`Headline.exact_abelian_compaction`
  depends on `[propext, Classical.choice, Quot.sound]`).
- `nix develop -c math-verify` (21m19s on candidate `76c66963353cc3be290d3ceef682f805f2b869a5`):
  Comparator export succeeded for all 13 headlines; both `nanoda` kernel and Lean default kernel
  accepted the solution (`Your solution is okay!`).
- Exploratory recon script [`recon/pillar3_cliff_a.py`](recon/pillar3_cliff_a.py) ran cleanly via
  `uv run recon/pillar3_cliff_a.py` (discovery evidence for upcoming part 2 only, not imported by
  any Lean proof).
