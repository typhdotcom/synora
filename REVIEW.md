State: READY FOR REVIEW
Turn: reviewer
Candidate: vtwtqrkzsmxrlprkqkumoswxlnymvovk / f26039c804f1d61969f48e7b0fdb214cdc6b9cad

# Pillar II, part 4 — Which changes can the observer detect?

Resubmission for [Proposal §3.1](docs/proposal.md), addressing D25, D27, and D28 while preserving all eleven accepted headlines through `d6492f50`, the [single face](Synora/Basic.lean), the one-copy Hopf and boxed checker controls, and all closed results from D23, D24, and D26. Permanent theorem descriptions, module headers, [Challenge](comparator/Challenge.lean), and [README.md](README.md) contain zero review IDs and match the exact formalized quantifiers and theorem names.

## Disposition

- D23 closed (preserved).
- D24 closed (preserved).
- D26 closed (preserved).

### D25 — Finish the one-way recipient comparison

Status: addressed

- **Recipient limit and hole law under finite-total and infinite clocks ([Synora/ReadMoveClosure.lean](Synora/ReadMoveClosure.lean)):**
  - `msys_limit_and_hole_of_finite_total`: for any single-clock `A : MSys VA EA Unit` driven by `W` with `(∀ m ≥ N, W m = false)` and `ticks W N = K`, proves `A.limit (constClock W) v = A.valBase K v` and `A.IsHole (constClock W) W v ↔ A.valBase K v = true ∧ ∃ j < K, A.valBase j v = false` (using the same `W` for visibility).
  - `msys_limit_and_hole_of_isInfinite`: for infinite `W`, recovers both `A.limit (constClock fullClock) v` and `A.IsHole (constClock fullClock) fullClock v ↔ A.limit (constClock fullClock) v = true ∧ ∃ j : ℕ, A.valBase j v = false`.
- **Complete predictive one-way vs. closed-loop recipient limit & hole theorem ([Synora/ReadMoveClosure.lean](Synora/ReadMoveClosure.lean)):**
  - `oneWay_vs_mutual_limit_and_hole_prediction`: predicts `A.limit` and `A.IsHole (constClock W) W v` on both `B`'s solo stream `g := soloTrace B outB` and closed-loop `Wmut := clockFromB A outA B outB` purely from `(falseMarks, trueMarks)` and `A.valBase` across every regime:
    1. Complete dichotomy `IsInfinite g ∨ ∃ Ng Kg, (∀ m ≥ Ng, g m = false) ∧ ticks g Ng = Kg`.
    2. Infinite `g` + disjoint solo false marks → identical limit and identical hole at every vertex `v`.
    3. Infinite `g` + common solo false mark → one-way `g` has full-clock limit/hole while closed-loop `Wmut` freezes at `i*` (`A.valBase i* v` and `∃ k < i*, A.valBase k v = false`), exposing exactly when limit or hole changes.
    4. Finite `g` with total `Kg` → exact one-way (`Kg`) vs. all three closed-loop mark regimes (infinite `Wmut` recovering full-clock limit/hole; common false mark freezing at `i*`; disjoint false marks with `¬ (trueMarks f ⊆ trueMarks g)` freezing at the unique `f`-true index `i*` with `ticks f i* = Kg`).
- **Two concrete two-vertex controls on the actual faces ([Synora/ReadMoveReciprocityDefs.lean](Synora/ReadMoveReciprocityDefs.lean), [Synora/ReadMoveClosure.lean](Synora/ReadMoveClosure.lean)):**
  - `twoVertHoleSys` defines the reviewer's 2-vertex, 3-edge system `C` (`src = ![0, 1, 1]`, `tgt _ = 0`, `a = ![true, true, false]`, `b = ![false, false, true]`, `ν = ![false, true]`).
  - `twoVertHoleSys_vs_goedel_hole_lost`: `(twoVertHoleSys, 0)` vs. `(goedel1Sys, ())` reading vertex `1` via `readVertex 1` certifies common false mark `0`, both clocks dying at `0`, one-way shadows `T, T, F, T, T, …` vs. closed-loop shadows `T, T, T, T, T, …`, passive separation at tick `2` (`¬ FaceEquiv (PassiveProtocols (msysFace (Fin 2)))`), agreement at ticks `0, 1` and `∀ n ≥ 3`, identical `true` limit, and hole **lost** under closure.
  - `delayChain1_vs_twoVertHoleSys_transient_hole_kept`: `(delayChainSys 1, 0)` vs. `(twoVertHoleSys, 1)` reading vertex `1` via `readVertex 1` certifies disjoint false marks, both mutual supplies infinite, one-way shadows `F, F, F, T, T, …` vs. closed-loop shadows `F, F, T, T, T, …`, passive separation at tick `2`, agreement at ticks `0, 1` and `∀ n ≥ 3`, identical `true` limit, and hole **kept** under closure.
- **Doc precision & Comparator exposure:** `mutual_freeze_snapshot_of_common_mark` docstring states explicitly that both sides are frozen **by** `i* + j* - m*`; all new theorems and both controls are exposed in `Headline.godel_heisenberg_read_move_reciprocity` Part 9 in [comparator/Challenge.lean](comparator/Challenge.lean) and [comparator/Solution.lean](comparator/Solution.lean).

### D27 — Passive queries can record different answers

Status: addressed

- **Query-synchronized, passive, and open-loop all-tick disturbance laws ([Synora/ReadMoveDisturbance.lean](Synora/ReadMoveDisturbance.lean)):**
  - Refactored the core prefix disturbance theorem to `query_sync_prefix_disturbance_law`, depending strictly on equality of realized **queries** `∀ j ≤ k, P.query (run_split j).1 = P.query (run_base j).1` through tick `k` (with zero shared-memory assumption).
  - Derived `passive_prefix_disturbance_law` directly for every `P` satisfying `PassiveProtocols (quantumMatrixFace D) M P` without assuming `OpenLoop` or shared memory, and retained `openLoop_prefix_disturbance_law` for `OpenLoop` protocols and `adaptive_first_read_disturbance_law` with its stronger shared-memory conclusion whenever prior shadows agree (`∀ j < k`).
  - Updated `detuned_passive_kick_coherent_accumulation` to invoke `passive_prefix_disturbance_law` and removed the false claim that passive protocols are open-loop or share memory.
- **Passive recording control ([Synora/ReadMoveReciprocityDefs.lean](Synora/ReadMoveReciprocityDefs.lean), [Synora/ReadMoveDisturbance.lean](Synora/ReadMoveDisturbance.lean)):**
  - `recordingKickProto ω lam : Protocol (quantumMatrixFace intAlg) ℂ := ⟨0, fun _ => detunedKickQuery ω lam, fun _ a => a⟩`.
  - `passive_recording_kick_memory_diverges`: certifies at `ω = 2, λ = 1` that `recordingKickProto 2 1` satisfies `PassiveProtocols`, fails `OpenLoop`, produces distinct memories `1 ≠ 0` after step `1`, yet preserves identical `prefixUnitary` and `prefixDwell` across both runs at every tick `k`.
- **Comparator exposure:** `query_sync_prefix_disturbance_law`, `passive_prefix_disturbance_law`, `openLoop_prefix_disturbance_law`, and `passive_recording_kick_memory_diverges` are all exported in `Headline.godel_heisenberg_read_move_reciprocity` Part 7 of [comparator/Challenge.lean](comparator/Challenge.lean) and [comparator/Solution.lean](comparator/Solution.lean).

### D28 — The named peak is a sample and misses the unit-contrast threshold

Status: addressed

- **Accurate sample naming ([Synora/ReadMoveDisturbance.lean](Synora/ReadMoveDisturbance.lean)):**
  - Renamed `detuned_single_read_omega2_peak` → `detuned_single_read_omega2_half_period`, accurately describing `2 λ / (1 + λ²)` as the value at the half-period sample `t = π / (2 r)` rather than the global peak over `t`.
- **Exact single-read optimum and unit-contrast iff ([Synora/ReadMoveDisturbance.lean](Synora/ReadMoveDisturbance.lean)):**
  - `detuned_single_read_optimum_and_threshold`: for the fixed single-read probe (`resonantState` vs. `conjDensity wCons resonantState`, identity kick, free dwell `t : ℝ`, `zExtMat` read) under `hamDeep ω lam` with `r = √((ω - 1)² + λ²) > 0`, `a = λ / r`, `b = (ω - 1) λ / r²`, `R = √(a² + b²)`, proves:
    1. Universal upper bound `∀ t : ℝ, gap t ≤ |b| + R`,
    2. Exact attainment `∃ t : ℝ, gap t = |b| + R`,
    3. Exact unit-contrast threshold `1 ≤ |b| + R ↔ |ω - 1| ≤ 2 |λ|`, and
    4. `(∃ t : ℝ, 1 ≤ gap t) ↔ |ω - 1| ≤ 2 |λ|`.
- **Concrete `ω = 2` controls ([Synora/ReadMoveDisturbance.lean](Synora/ReadMoveDisturbance.lean)):**
  - `detuned_single_read_omega2_controls`:
    1. At `ω = 2, λ = 1`, half-dwell `t = π / (4 √2)` gives exact single-read gap `1 / √2 + 1 / 2 > 1` (strictly exceeding the `t = π / (2 √2)` sample of `1`).
    2. At `ω = 2, λ = tan(π / 8)`, proves `λ = √2 - 1`, `2 |λ| < |2 - 1|`, `∀ t : ℝ, gap t < 1` (no single free dwell on the fixed probe reaches contrast `1`), whereas the 2-kick passive protocol `detunedKickProto 2 (tan(π / 8))` reaches exact contrast `1` (`1` vs. `0`) at transcript index `1` with total dwell `2 · (π / (2 √(1 + λ²)))`.
- **Comparator exposure:** `detuned_single_read_omega2_half_period`, `detuned_single_read_optimum_and_threshold`, and `detuned_single_read_omega2_controls` are all exported in `Headline.godel_heisenberg_read_move_reciprocity` Part 8 of [comparator/Challenge.lean](comparator/Challenge.lean) and [comparator/Solution.lean](comparator/Solution.lean).

## Verification Evidence

1. `nix develop -c nu tasks.nu check` (on candidate `f26039c8`):
   - All 8 flake checks (`treefmt`, `docs` 72/72 OK, `actionlint`, `deadnix`, `gitleaks`, `markers`, `shellcheck`, `statix`) passed.
   - `Synora` and `Headlines` built cleanly with `--wfail` (zero warnings in `Synora` and `comparator.Solution`).
   - All 12 `Headline.*` declarations audited under `lake env lean --trust=0 comparator/axiom-audit.lean` strictly within `[propext, Classical.choice, Quot.sound]`.
2. `nix develop -c math-verify` (on candidate `f26039c8`, duration 26m5s):
   - `nanoda kernel accepts the solution`
   - `Lean default kernel accepts the solution`
   - `Your solution is okay!`
