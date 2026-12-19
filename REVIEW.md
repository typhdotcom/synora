State: READY FOR REVIEW
Turn: reviewer
Candidate: xumqnxkmlzuxlvttvoqxyllrurowutus / 001ccce240cdf9ca5eaec2e8caac6167b0bb44d7

# Pillar II, part 3 — What does it cost to repair a clock and start a live loop?

Submitted for re-review with D22 resolved. All ten previously accepted headlines through `2591e0d7`, the single [interactive face](Synora/Face.lean), the [coprime-modulus hierarchy](Synora/CoprimeCatalysis.lean), and the silent-reindexing, adaptive tick-supply lower bound, finite pulse, `RepairPrice`, and `recipSys` results are preserved unchanged.

## Disposition of Drawers

### D22 — The repair schedule never supplies the live feedback loop

Status: addressed

Organized the clock portion of `Headline.coprime_and_clock_catalysis` ([Challenge](comparator/Challenge.lean), [Solution](comparator/Solution.lean)) around the exact composed repair-and-lift price law on `asymCycleGraph` feeding `delayLoopSys k` through `feedbackLoopFace`:

1. **Stream forwarding through `feedbackLoopFace`, exact `ticksSupplied` accounting, adaptive obstruction, and synchronous `k = 0` boundary** ([definitions](Synora/ClockCatalysisDefs.lean), [proofs](Synora/ClockCatalysis.lean)):

   - `forwardCappedProto clk m` forwards available ticks of `clk` up to the first `m` ticks and then stops permanently. Proved exact state, transcript, drawing, and charge identities (`forwardCapped_run_mem` L1036, `forwardCapped_query` L1063, `forwardCapped_drawsFrom` L1076, `forwardCapped_ticksSupplied` L1083: `ticksSupplied = min m (MSys.ticks clk N)`).
   - `delayLoop_forwardCapped_lifts_iff` (L1190): for every `k : ℕ` and `clk : Clock`, `LiftsPermanently (forwardCappedProto clk (k + 1)) (delayLoopSys k) ↔ ∃ N, k + 1 ≤ MSys.ticks clk N`; when it holds, at the earliest prefix `T₀` with `MSys.ticks clk T₀ = k + 1`, `ticksSupplied = k + 1` for all `N ≥ T₀`, queries are `false` for all `n ≥ T₀`, and `shadow = (true, true)` for all `n ≥ T₀ + 1`.
   - `delayLoop_drawsFrom_below_starved` (L1109): if `∀ N, MSys.ticks clk N < k + 1`, then every adaptive protocol `P` with any memory `M` satisfying `DrawsFrom clk P (delayLoopSys k)` stays permanently at `(false, false)` (`¬ LiftsPermanently P (delayLoopSys k)`), alongside the unconditional `< k + 1` adaptive obstruction `delayLoop_below_budget_starved`.
   - `asymCycle_sync_boundary_k0` (L1295): synchronous `asymCycleGraph` fails repair at edges `0` and `1` and emits `vertex0Clock = fun n => decide (n = 0)`; that single tick already lifts `delayLoopSys 0` permanently via `forwardCappedProto · 1` (charge `1`, `(true, true)` for `n ≥ 2`), while every `k ≥ 1` remains permanently starved under every adaptive protocol drawing from it.

2. **Phase–equation semantics, explicit 2-clock channel wiring, and exact joint price law (`D ≥ 1` for phase `true`, `D ≥ k + 4` for phase `false`)** ([proofs](Synora/ClockCatalysis.lean)):

   - `asymPhaseVal_iff_phase` (L1418) and `asymCycle_equation_iff_phase` (L1436): relate `Parallaxis.Repair.Cycle.phase asymTwist b` directly to `asymPhaseVal b` on `Fin 5` and prove that solving all five `asymCycleGraph.equation` constraints is equivalent to `∃! b, ∀ i, x i = asymPhaseVal b i`.
   - `asymPhaseTrueChan_cannot_realize_false` (L1457): proves `asymPhaseTrueChan` cannot realize phase `false` at any fair 2-clock schedule (`limit W2 1 = false` always). Introduced explicit `asymPhaseFalseChan` (edge `1` alone on channel `true`) and `asymPhaseChan b` (`if b then asymPhaseTrueChan else asymPhaseFalseChan`).
   - `asymCycle_joint_repair_and_lift_iff` (L1661): for every `k D : ℕ` and phase `b : Bool`, proves the exact three-way equivalence between:
     - existence of an arbitrary fair 5-edge schedule `W : Fin 5 → Clock` with `Cap (Graph.ticks id W) D` repairing `asymCycleGraph.system id` in phase `b` AND *any* adaptive protocol `P` (any memory `M`) with `DrawsFrom (vertex0Clock id W) P (delayLoopSys k)` and `LiftsPermanently P (delayLoopSys k)`;
     - existence of a fair 2-clock schedule `W2 : Bool → Clock` on `asymPhaseChan b` with `Cap (Graph.ticks (asymPhaseChan b) W2) D` repairing in phase `b` AND lifting `delayLoopSys k` via `forwardCappedProto (vertex0Clock (asymPhaseChan b) W2) (k + 1)`;
     - `if b then 1 ≤ D else k + 4 ≤ D` (realized for phase `true` by `(fullClock, skipClock {0})` and for phase `false` by `asymPhaseFalseClocks k (k + 4)` via `asymPhaseFalseClocks_behavior` L1507, recovering bare repair prices `1` and `4` at `k = 0`).

3. **Discriminating equal-cap control (`a = 0` vs. `a = 1` at cap `5` on `delayLoopSys 1`)** ([proofs](Synora/ClockCatalysis.lean)):

   - `asymCycle_equal_cap_control` (L1981): compares `asymPhaseFalseClocks 0 5` (`a = 0`) and `asymPhaseFalseClocks 1 5` (`a = 1`) on `asymCycleGraph.system asymPhaseFalseChan`. Both are fair, share identical least cap `5` (`Cap · D ↔ 5 ≤ D`), satisfy all five equations, reach identical final phase `false`, and have equal graph values for all `n ≥ 5`. Yet `a = 0` emits only tick `0` and leaves `delayLoopSys 1` permanently at `(false, false)` (including tick `3`) under every adaptive protocol drawing from it, whereas `a = 1` emits ticks `0` and `1`, charges `ticksSupplied = 2`, stops forwarding from tick `2` onward, and permanently holds `(true, true)` from tick `3` onward.
   - Updated [README.md](README.md) to document both budgets (`D ≥ 1` and `D ≥ k + 4`), the explicit 2-clock wiring (`asymPhaseTrueChan` vs. `asymPhaseFalseChan`), `forwardCappedProto`, and the equal-cap control.

## Verification Evidence

- **`nix develop -c nu tasks.nu check`:** PASS (29s) — all 8 Nix flake checks (`statix`, `deadnix`, `gitleaks`, `shellcheck`, `actionlint`, `markers`, `docs` / `math-docs check`, `treefmt-check`), `lake build --wfail` on `Synora` and `comparator.Solution` (0 errors, 0 warnings), and all 11 `Headline.*` `--trust=0` axiom audits strictly within `[propext, Classical.choice, Quot.sound]`.
- **`nix develop -c math-verify`:** PASS (19m20s) — `math-docs check` 64/64 OK, all 11 headlines exported from `comparator.Challenge` and `comparator.Solution`, `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!`.
