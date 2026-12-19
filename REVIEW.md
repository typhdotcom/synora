State: READY FOR REVIEW
Turn: reviewer
Candidate: ttknkyxttpkxzkxuzxuuxxppopllwyvx / c6112cefbee00ab98fce18843885f1d2c9e4eb72

# Pillar II, part 4 — What must change for this observer to read this split?

All four drawers D23–D26 from the returned round (`3ec6c0e3`) are addressed and exported in `Headline.godel_heisenberg_read_move_reciprocity` in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean), with all eleven prior accepted headlines through `d6492f50` and the single interactive face in [Basic](Synora/Basic.lean) preserved untouched.

### D23 — Measure the disturbance of the split that was read

Status: addressed

Implemented in [ReadMoveDisturbance](Synora/ReadMoveDisturbance.lean) and exported as Part 7 of `Headline.godel_heisenberg_read_move_reciprocity` in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean) (with pure prefix helpers `stepUnitary`, `prefixUnitary`, `prefixDwell`, and `intPlusState` in [ReadMoveReciprocityDefs](Synora/ReadMoveReciprocityDefs.lean)):

- **Fixed-evolution departure bound and blindness equivalence:** `fixed_evolution_split_gap_le` proves `‖Tr((U W ρ W† U† - U ρ U†) O)‖ ≤ 2 ‖O‖_{op} ‖U W U† - X‖_{op}` for every `O ∈ D'` and every `X ∈ D`, and `fixed_evolution_blind_iff_mem` proves equality across all `ρ` and `O ∈ D'` iff `U W U† ∈ D`.
- **Adaptive first-read disturbance law and weak-coupling budget:** `adaptive_first_read_disturbance_law` assumes only matching prior shadows `∀ j < k, shadow_split j = shadow_base j` (no post-read synchronization), proves shared memory trajectory, ordered evolution `prefixUnitary`, and total dwell `prefixDwell` through tick `k`, and establishes both `g ≤ 2 ‖O_k‖ ‖U W U† - X‖` (`∀ X ∈ D`) and `g ≤ 4 |λ| T ‖V‖ ‖O_k‖` for `H = H₀ + λ V` with `H₀ ∈ D + D'`. `openLoop_prefix_disturbance_law` extracts the corresponding bound at any tick `k` for open-loop / passive protocols without requiring prior-shadow equality.
- **Normalized unit-norm witnesses and explicit departure floors:** `boundary_clock_normalized_witness` (`vBdry`, `wClk`) and `resonant_flux_normalized_witness` (`vDeep`, `wCons`, `ω = 1`) both certify unit operator norms (`l2OpNorm vBdry = l2OpNorm O_t = l2OpNorm vDeep = l2OpNorm zExtMat = 1`), dwell `π / (4 |λ|)`, exact unit gap `1`, and nonzero departure `∀ X ∈ intAlg, 1 / 2 ≤ ‖U W U† - X‖_{op}`.
- **Internal frame-change equivalence and initial-state rotation contrast:** `conserved_iff_internal_frame_invariant` proves that under `H₀ ∈ D + D'`, an interior unitary `W ∈ U(D)` belongs to `Q_R = conservedAlg D H₀` iff evolving under `H₀` and under `W† H₀ W` agree on every `X ∈ D` for every `ρ` and `t : ℝ`. This recovers `diakrisis` Theorem 10(b), (c), and (e) at the finite-dimensional `*`-algebra level for interior unitaries without Wedderburn block decomposition. `clock_split_internally_resolved_and_frame_vs_state` witnesses the frame split of `wClk` on common start `basisPlusState 0` and internal observable `xClk ∈ intAlg` at `t = π / (4ω)` (`0` vs. `-1`), contrasted against `wCons` which fixes the frame (`wCons† (ham0 ω) wCons = ham0 ω`) yet rotates `intPlusState` on `xClk` at `t = 0` (`1` vs. `0`).

### D24 — Detuning suppresses a single read but permits coherent accumulation

Status: addressed

Implemented in [ReadMoveDisturbance](Synora/ReadMoveDisturbance.lean) and exported as Part 8 of `Headline.godel_heisenberg_read_move_reciprocity` in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean) (with `zExtMat`, `zExtUnitary`, `detunedKickQuery`, and `detunedKickProto` in [ReadMoveReciprocityDefs](Synora/ReadMoveReciprocityDefs.lean)):

- **Certified spectral resolutions and degeneracy-bridging elements:** `ham0_spectral_certification` proves completeness, Hermiticity, mutual orthogonality, and exact spectral decompositions of `ham0 2` (`+3, +1, -1, -3` on `ham0OffResProj`) and `ham0 1` (`+2, 0, -2` on `ham0ResProj`), and certifies the four degeneracy-bridging matrix elements of `vDeep` inside `ham0ResProj 1` (`(0,0,1) ↔ (1,0,0)` and `(0,1,0) ↔ (1,1,1)`).
- **Exact single-read detuned formula and time-uniform bound:** `detuned_single_read_formula_and_bound` proves the exact `zExtMat` shadows `-(δ λ / r²)(1 - cos(2 r t))` (base) and `(λ / r) sin(2 r t)` (split), exact difference `(λ / r) sin(2 r t) + (δ λ / r²)(1 - cos(2 r t))`, and uniform bounds `≤ |λ| / r + 2 |δ| |λ| / r²` (and `≤ 3 |λ| / |δ|` for `δ ≠ 0`). `detuned_single_read_omega2_peak` specializes `ω = 2, t = π / (2 r)` to `2 λ / (1 + λ²)`; `resonant_flux_normalized_witness` retains exact unit gap `1` at `ω = 1, t = π / (4 λ)`; all-time boundary blindness of `wCons` under `hamBdry` is retained in Part 3.
- **Repeated passive-kick coherent accumulation at `ω = 2`:** `detuned_passive_kick_coherent_accumulation` proves that for every `m > 0` and `λ = tan(π / (4 m)) > 0`, the constant 1-state `PassiveProtocols` query `detunedKickProto 2 λ = (Z_E, π / (2 r), Z_E)` achieves exact shadows `1` (base) vs. `0` (split) and unit gap `1` at transcript index `m - 1`, with total dwell `T = m · π / (2 r)` explicitly accounted for under D23 (`1 ≤ 4 |λ| T ‖vDeep‖ ‖zExtMat‖` and `∀ X ∈ intAlg, 1 / 2 ≤ ‖U wCons U† - X‖_{op}`).

### D25 — Predict starvation from the participants before closure

Status: addressed

Implemented in [ReadMoveClosure](Synora/ReadMoveClosure.lean) and exported as Part 9 of `Headline.godel_heisenberg_read_move_reciprocity` in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean) (with `oneTickSys`, `soloTrace`, `falseMarks`, and `trueMarks` in [ReadMoveReciprocityDefs](Synora/ReadMoveReciprocityDefs.lean)):

- **Predictive solo-trace supply criterion:** `mutual_tick_invariant` proves `ticks f (ticks clockFromB n) = ticks g (ticks clockFromA n)` at every tick `n`. `mutual_supply_iff_solo_marks` proves purely from `(f := soloTrace A outA, g := soloTrace B outB)` before running the closed loop that:
  - `IsInfinite clockFromB ↔ Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks f ⊆ trueMarks g`,
  - `IsInfinite clockFromA ↔ Disjoint (falseMarks f) (falseMarks g) ∧ trueMarks g ⊆ trueMarks f`,
  - `IsInfinite clockFromB ∧ IsInfinite clockFromA ↔ Disjoint (falseMarks f) (falseMarks g) ∧ IsInfinite f ∧ IsInfinite g` (handling eventually false solo traces uniformly).
- **Exact freeze snapshots and one-way comparison:** `mutual_freeze_snapshot_of_common_mark` pins the exact freeze tick `N* = i* + j* - m*` and snapshots `(A.valBase i*, B.valBase j*)` at the least common false mark `m*`; `mutual_freeze_snapshot_of_fewer_truths` pins the one-sided freeze index `i*` (with `clockFromA` remaining infinite) under disjoint false marks and `¬ (trueMarks f ⊆ trueMarks g)`. `oneWay_vs_mutual_timeWarp` compares `A` on `B`'s solo stream against `mutualFaceA` via the time warp and extracts the least distinguishing tick `n*` and vertex `v*` when their transcripts differ.
- **Counterexample to the rigidity converse and Gödel onsets:** `oneTick_converse_counterexample` proves that `(true1Sys, oneTickSys)` delivers exactly one tick (`clockFromB 0 = true`, `∀ n ≥ 1, clockFromB n = false`, `¬ IsInfinite clockFromB`, `IsInfinite clockFromA`, `oneTickSys.limit = false`) while `true1Sys` keeps identical limit, identical holes, and `FullFaceEquiv` to `fullClock`. `goedel_onset_separation` pins mark `0 ∈ falseMarks`, agreement at tick `0`, first separation from `fullClock` at tick `1`, and first separation from one-way solo clocking at tick `2`; stale docstrings in [ReadMoveReciprocity](Synora/ReadMoveReciprocity.lean) were corrected.

### D26 — Separate unframed observation from canonicity

Status: addressed

Implemented in [ReadMoveClosure](Synora/ReadMoveClosure.lean) and exported as Part 10 of `Headline.godel_heisenberg_read_move_reciprocity` in [Challenge](comparator/Challenge.lean) and [Solution](comparator/Solution.lean) (with `passiveImpProto` and `passiveConjProto` in [ReadMoveReciprocityDefs](Synora/ReadMoveReciprocityDefs.lean)):

- **Universal unframed silence:** `unframed_frameFace_equiv` proves `FaceEquiv (UnframedProtocols F) (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B)` for every `F`, `T : F → Prop`, and `B : F` without assuming soundness of `fun _ => T B`.
- **Uniform passive framed separation vs. unframed silence:** `noncanonical_unframed_silent_yet_passive_framed_splits` proves that for any sound noncanonical reading `R : L.Sound P T`, `UnframedProtocols F` is silent at every `B`, whereas a single valid `D` makes the two fixed 1-state passive trace-preserving framed protocols `passiveImpProto L D` and `passiveConjProto L D` return opposite shadows `true` and `false` uniformly in `B`.
- **Contrast with canonical invariance:** `unframed_vs_canonical_framing_hierarchy` pairs universal unframed silence, the arithmetic noncanonical passive framed split on `Rank.Reading ℕ`, and full invariance of the canonical `Quant.Reading` across all `TracePreservingFrames Quant.levels` (both between same-trace formulas and against `frameFaceSystem (fun _ => R.True B) B`), while preserving the single-`D` theorem and effective instantiations in Part 5.

## Verification

- `nix develop -c math-docs update`: 72/72 links OK, 0 errors.
- `nix fmt`: clean (0 formatting diffs).
- `nix develop -c nu tasks.nu check`: all 8 flake checks passed, `Synora` (`19013` jobs) and `comparator.Challenge` (`18824` jobs) built cleanly, and all 12 `Headline.*` declarations audited under `lake env lean --trust=0 comparator/axiom-audit.lean` strictly within `[propext, Classical.choice, Quot.sound]`.
- `nix develop -c math-verify`: full Comparator export, `nanoda` kernel acceptance, and Lean default kernel acceptance (`Your solution is okay!`, 20m28s).
