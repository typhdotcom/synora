State: READY FOR REVIEW
Turn: reviewer
Candidate: xsptrwxuwpqvouoxqzykkqosyyvwpxps / e0214ca8454ff1c328cc5b0a0dbce15840a0ed8f

# Pillar II, part 3 — Coprime-modulus catalysis, clock-dilation starvation lifting, and `recipSys`

This submission completes the remaining two catalyst currencies in [Proposal §3.2](docs/proposal.md): coprime-modulus catalysis (`Pege.ChoiceCatalysis` vs. `Pege.ChoiceImmune`) and clock-dilation / tick-supply starvation lifting (`Parallaxis.RepairPrice`, `Parallaxis.Endogenous`, `Parallaxis.TimeWarp`, and `Parallaxis.recipSys`), routed directly through `Synora.Face` and exposed as the eleventh headline theorem `Headline.coprime_and_clock_catalysis` in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean). All ten previously accepted headlines are preserved unchanged.

## Summary of Deliverables

1. **Coprime-modulus catalysis & three-tier hierarchy on `modulusFace`** ([definitions](Synora/CoprimeCatalysisDefs.lean), [proofs](Synora/CoprimeCatalysis.lean)):

   - `choiceFace_equiv_iff`: exact operational faithfulness of `modulusFace := ⟨ℕ, ℕ × ℕ⟩` on every query subset `ModulusSubsetProtocols S`.
   - `coprime_gauge_stripping_and_catalysis`: general gauge-stripping and catalysis calculus for arbitrary finite `(Γ, χ)` and coprime `a, b ≠ 0` (`divDefect (gcdField χ) a b = 0`, exact valuation on `Bool × Bool`, `divDefect (priceField χ) = divDefect (gapField χ) ≥ 0`, `catalyzedCost χ a b = floor χ a * exp (-divDefect)` with strict reduction iff `0 < divDefect`, and `indexGcd χ a ≤ catalyzedCost χ a b` whenever `floor χ b = indexGcd χ b`).
   - `coprime_catalysis_face_hierarchy`: complete three-tier separation across `{4} ⊂ {3, 4} ⊂ {3, 4, 12}` comparing three pinned exteriors:
     - **Order-192 `SL(2,3) ∘ C₁₆`** (`sl23ChoiceSys`, `Nat.card Γ = 192`): `3, 4 → 6`, `indexGcd = (3, 2, 6)`, `divDefect = log 2`, `gapField` square `(0, log 2, 0, 0)`, `catalyzedCost 4 3 = 2`, and sub-gcd `catalyzedCost 3 4 = 3 / 2 < 3`.
     - **Order-192 immune twin `GL23Pullback`** (`immuneChoiceSys`, `Nat.card GL23Pullback = 192`): `ImmuneVacuum gl23Chi4 4` (`gapField 4 = log 2`, `floor 3 = 1`, `floor 4 = 4`, `floor 12 = 4`, `catalyzedCost 4 3 = 4`).
     - **Decoupled control `GL23Pullback × C₃`** (`decoupledChoiceSys`): matches `SL(2,3) ∘ C₁₆` on both `{3, 4}` (`(3, 3)` and `(4, 2)`) and `indexGcd 12 = 6`, yet pays `floor 12 = 12` (`divDefect = 0`, `catalyzedCost 4 3 = 4`).
     - On `{4}`, all three are `FaceEquiv`; on `{3, 4}`, `GL23Pullback` separates while `SL(2,3) ∘ C₁₆` and `GL23Pullback × C₃` remain `FaceEquiv`; on `{3, 4, 12}`, observing the joint / incremental modulus `12` separates genuine catalysis from the uncoupled control.

2. **Silent-clock reindexing invariance & sharp tick-supply pricing on `feedbackLoopFace`** ([definitions](Synora/ClockCatalysisDefs.lean), [proofs](Synora/ClockCatalysis.lean)):

   - `reindexed_silent_clock_faceEquiv` & `mutual_starvation_reindexing_invariant`: for every finite single-clock `MSys V E Unit`, permanently silent clock `W`, and reindexing `f : ℕ → ℕ`, `W ∘ f` stays silent, freezes `S` at `S.valBase 0`, and is `FullFaceEquiv` to `W` on `msysFace V` (including the starved endogenous clock of `(goedel1Sys, goedel1Sys)`).
   - `delayLoop_sharp_tick_price` & `goedelLoop_sharp_tick_price`: on `feedbackLoopFace`, for every `k : ℕ`, `delayLoopSys k` (`delayChainSys k ⇌ goedel1Sys`) has solo limits `true`, starves under `silentSupplyProto`, cannot be moved off `(false, false)` by *any* adaptive protocol `P` with *any* memory `M` supplying `< k + 1` external ticks, and is permanently lifted to `(true, true)` for all `n ≥ k + 2` by `pulseSupplyProto (k + 1)` at exact total cost `k + 1` with zero further external ticks; on `goedelLoopSys`, exact price is `1`.

3. **`Parallaxis.RepairPrice` periodic clock-dilation thresholds & downstream starvation lifting** ([proofs](Synora/ClockCatalysis.lean)):

   - `asymTwist_dilation_thresholds`: on `asymTwist` (`k = 5`, twists at `0, 1`), `price true = 1` and `price false = 4`: `D = 0` admits no perfect repair, `D = 1` repairs phase `true` while failing phase `false`, and `D = 4` repairs both; `period_floor` gives exact minimum odd-block repair period `4` at `n = 12`.
   - `asymCycle_sync_vs_dilated` & `asymCycle_dilation_lifts_downstream_starvation`: on `asymCycleGraph` (`msysFace (Fin 5)`), synchronous clocking breaks both twisted equations and kills vertex `0`'s emitted clock after tick `0` (total tick count `1`), starving every downstream `delayChainSys k` (`k ≥ 1`) to `limit = false`; `D = 1` dilation `(fullClock, skipClock {0})` solves every equation, keeps vertex `0` alive forever (`fullClock`), lifts every downstream `delayChainSys k` to `limit = true`, and separates both faces passively.

4. **Disturbance-bound test on `Parallaxis.recipSys` & 1-clock contrast** ([proofs](Synora/ClockCatalysis.lean)):

   - `recipSys_disturbance_test`: `(fullClock, fullClock)` and `(fullClock, skipClock {0})` differ at a single tick (`n = 0` on clock `true`), are `FaceEquiv` on output-clock channel `VertexSubsetProtocols {0}`, yet separate passively on `msysFace (Fin 3)`, permanently flip `limit 1` (`true → false`), ignite `IsHole · fullClock 2`, and still stabilize completely by tick `2` (tick `1` for full, tick `2` for skip)—contrasting sharply with 1-clock systems, where `skipClock {0}` preserves every limit and every hole universally.

## Verification Evidence

- **`nix develop -c nu tasks.nu check`:** PASS (all 8 Nix flake checks including `math-docs check` and `treefmt-check`, `lake build --wfail` on `Synora` and `comparator.Solution` with 0 warnings/errors, and all 11 `Headline.*` `--trust=0` axiom audits strictly within `[propext, Classical.choice, Quot.sound]`).
- **`nix develop -c math-verify`:** PASS (19m48s) — `math-docs check` 64/64 OK, all 11 headlines exported from `comparator.Challenge` and `comparator.Solution`, `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!`.
