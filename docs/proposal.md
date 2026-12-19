# Participatory Horizon Tomography, Unified Adjoint Recovery, and Spacetime–Gauge Compaction

This document specifies the starting object and three research pillars of `synora`. Every construction, theorem, and computational discovery sweep flows through a single interactive boundary interface rather than an ad-hoc product of separate repository invariants.

## 1. The Starting Object: One Face, Zero Tuples

Strip away multi-coordinate invariant tuples. Everything lives in one three-piece interactive diagram:

```text
R₀(M)  ⇌  F  ⇌  U
```

A finitary observer `R₀`, holding a bounded internal reference memory `M`, interacts with an unknown exterior universe `U` strictly across a finite **Face** `F` (formalized in [`Synora/Face.lean`](../Synora/Face.lean)). Across `F`, `R₀` emits local test pulses/queries (at coupling or tick schedule `λ`) and records returned face shadows. `R₀` is not told which category `U` inhabits—whether the bulk behind `F` is a directed graph of constructive/classical rooms with endogenous clocks, a finite group or Kac–Paljutkin Hopf fiber, an open quantum code channel, or an infinite recursive tree.

- **Operational Equivalence (`U₁ ≡_F U₂`):** behavioral indistinguishability across `F` under all admissible local adaptive protocols of `(R₀, M)` (`Synora.FaceEquiv`).
- **Derived projections.** For modal validity, isolated first-failure ordinals below `θ`, witness-cover degrees, endogenous starvation horizons, and recovery deficits, determine which quantities are invariant under the chosen `FaceEquiv`. A projection requires a proof of invariance. On the Petz face the independent and correlated fair-bit states in `Anamnesis.Models.fair_selection` have equal transcripts and different conditional mutual information.
- **Canonical embeddings.** The programme targets four families of native face coalgebras.
  1. `Incomplete` (`BProvN` / `BProv` / `CheckerStack` + Kleene recursive trees),
  2. `Holes` + `Parallaxis` (room-and-clock graphs, `Observer` / `Mutual`, endogenous clocks),
  3. `Anamnesis` + `Parallaxis.QuantumRadial` (CPTP channels and discrete-tick `[[5,1,3]]` HaPPY bulk codes),
  4. `Pege` + `diakrisis` (monomial vs. non-monomial group actions, `ChoiceCatalysis`, `ChoiceTwist`, and Hopf coactions).

## 2. Pillar I: Unified Adjoint-Recovery Law & the Pure Logical Petz Channel

Unify quantum Petz recovery in `Anamnesis` with the constructive–classical boundary in `Incomplete` (`BProvN`, `BProv`, `bsigma_conservative_provC`, `Headline.stack_order`) as two instances of one law on **non-commuting adjoint reversals**. The quantum instance must distinguish two questions for `d = compare ρ`. Exact joint recovery `recover d = ρ` is equivalent to `Markov ρ` and to `cmi ρ = 0`. Reproduction of the observations `compare (recover d) = d` is equivalent to `IsStarNormal (Theta d)`.

1. **Friedman's `A`-Translation as Logical Petz Transpose:**

   - Forward coarse-graining `natEnv → clEnv` erases explicit realizers via double negation.
   - Friedman's `A`-translation (`P ↦ P^A`, substituting drag payload `A` for `⊥`) is the logical transpose attempting to pull a classical proof back into a constructive witness.
   - Lossless recovery (`Δ_logic = 0`) holds precisely where drag-reversal commutes with the logical boundary (`Σ₁` targets via `bsigma_conservative_provC`, and boxed checker stacks of depth `≥ 1` via `CheckerStack.normalize`).
   - Nonzero holonomy (`Δ_logic > 0`) turns on precisely where Friedman's `A`-translation stops: `Π⁰₁` singletons in Baire space (`ℕ^{<ω}`), leftmost extremal paths of Kleene binary trees (`WKL₀` compactness), non-computable convergence moduli (Specker sequences), uniform `Π₁`-preconditioned recovery families, and unboxed depth-0 face disjunctions (`I⊥ ∨ ¬I⊥`).

2. **The Four-Quadrant Horizon Theorem (Information Sufficiency ≠ Constructive Sufficiency):**
   Exhibit all four regimes at the infinite horizon (`n → ∞`) across `F` with concrete Lean 4 models, targeting especially the **top-right quadrant (the Pure Logical Petz Channel)** via four valid witnesses (note that a unique infinite path in a computable finitely branching tree `{0, 1}^{<ω}` is always computable by König dovetailing and is therefore excluded):

   - **Baire-space `Π⁰₁` singleton:** a computable infinitely branching tree `T ⊆ ℕ^{<ω}` with a unique non-computable infinite branch `b*` (streamed in unary/prefix-free binary across a finite face `F`): `ΔD_∞ = 0` and classical `∃!`, yet non-computable and unrecoverable in `natEnv`.
   - **Kleene leftmost branch (binary Cantor space):** a computable binary tree `T ⊆ {0, 1}^{<ω}` with no computable infinite paths and a unique leftmost branch `b_left` (`ΔD_∞ = 0`, non-computable). The first-order sentence asking for a witness at each coordinate is provable in `clEnv` and unprovable in `natEnv`. The external theorem characterizes `b_left` bit-for-bit through the Skolem functions of that sentence.
   - **Holographic / Specker convergence-modulus channel:** a computable sequence of finite-depth channels (e.g., inside `Parallaxis.QuantumRadial.happyRG`'s coherent phase `p < 1 - √(2/3)`) whose Petz error satisfies `ΔD_n → 0` classically (`ΔD_∞ = 0`), yet with a non-computable convergence modulus so uniform error-bound certification (`∀ ε > 0, ∃ N, ∀ n ≥ N, ΔD_n < ε`) fails in `natEnv`.
   - **Native `Incomplete` separation:** direct `clEnv` vs. `natEnv` recovery separation via `PL_nat_lem_imp_box2Bot` + `bdisj_property`, paired with lossless Friedman recovery on `Σ₁` (`bsigma_conservative_provC`) and boxed stacks (`CheckerStack.normalize`).

## 3. Pillar II: Participatory Interferometry & Stratum Transmutation

The target is a law for how changing the coupling or reference changes a boundary obstruction. Track how the same experiment treats an empty global fiber (contextuality), Sunada multiplicity, a connected gauge gerbe, a Logical Petz Deficit, and the universal r.e. framing residue of `Holes`. Specify what a lift of a transcript must preserve, when two lifts count as the same, and which lifts the observer can construct. For each proposed transition, determine the cost and prove what prevents it below that cost. Distinct exteriors with the same measured cost test whether the cost alone determines the transition.

1. **Gödel–Heisenberg Read–Move Reciprocity:**
   Fix the silent observation class first. In Lean, `PassiveProtocols` fixes the query across memory states. A constant query can still couple to the exterior. Distinguish this from zero physical coupling, a disconnected clock, and an unframed reading. Keep the one-copy Hopf and depth-`≥ 1` checker controls with their specified observation classes.

   Determine which disturbances are necessary to resolve a silent split, measuring the change in the experiment that reads it. Establish the `O(λ)` bound on object-algebra motion at fixed time and distinguish clock splits from conserved inner flux `Q_R` under boundary and resonant deep probes (`diakrisis` Apps. K.3 and N). Characterize when closing a clock loop starves a participant (`Parallaxis`). For noncanonical logical readings, find a single valid `D` for which the frames `D → B` and `D ∧ B` preserve every ordinal trace of `B` and force opposite verdicts for all `B` (`Holes.LevelRigidity`). Identify the invariant that survives whenever a proposed disturbance is absent.

2. **Universal Reference Catalysis & Stratum Transmutation:**
   Track exact budget equations across all three distinct catalyst currencies.

   - **Clock dilation** (`Parallaxis.RepairPrice`) must lift endogenous starvation. Price the supply of ticks to a live feedback loop. Reindexing a permanently silent clock leaves it silent. Test any proposed disturbance bound on `recipSys`, which distinguishes two full clocks from a pair with the second clock skipping tick zero, yet stabilizes by tick two.

   - **Coprime-modulus catalysis** (`Pege.ChoiceCatalysis`) must realize `3, 4 → 6` on order-192 `(SL(2,3) × C₁₆)/⟨(-I,8)⟩` and strip the pure gauge `gcdField` to reveal `gapField`. Compare the immune order-192 example in `Pege.ChoiceImmune` on the same face. Both have price 4 and index gcd 2 at modulus 4. Determine what observing the incremental price with modulus 3 adds.

   - **Non-commuting quantum reference `B`** (`diakrisis` App. P). For fixed bases let `P = inf_σ [H(X) + H(Y) − S(σ)]`. Price the assisted experiment by `H(X|B) + H(Y|B) − S(A|B)`. The [quantum certificate](../Synora/QuantumCatalysisCert.lean) gives a strict qubit gain over `P` for the rational reflection. In any fixed reference basis, classical states average the branch prices. With complementary qubit measurements even a Bell pair pays exactly `log 2`. Determine which reference algebras permit a gain for a given pair of measurements, keeping the reference dimension distinct from the protocol memory `M`.

     Kirkwood–Dirac **dependence** (`KD ≠ p ⊗ q`) at a minimizer [suffices for local qubit gain](../Synora/QuantumGainKD.lean). The [SO(9)₂ example](../Synora/QuantumGainSO9.lean) refutes necessity. Every minimizer is KD-independent, yet a qubit beats `P = 2 log 2`. The Araki–Lieb–Thirring bounds satisfy `L₆ < P = L₃₂`. The [reflection and double trine](../Synora/QuantumGainWitnesses.lean) locate noncommutativity in different weights. Theorem 29 restricts gains at a level. A level violation alone leaves the optimized price undecided. For a positive definite reference marginal the finite-level branch bound includes the deficit `P − L₂ₖ`.

## 4. Pillar III: Epistemic Kaluza–Klein Compaction & the Monomial/Hopf Horizon

Map the complete compaction phase diagram trading exterior causal/clock topology for internal algebraic/cohomological/quantum twist across `F`:

1. **Exact Abelian Compaction:**
   Construct the compaction functor `K` collapsing commuting `Γ = 1` multi-room causal-clock cycles into 1-room synchronous interiors carrying cyclic Bockstein gerbes (`U ≡_F K(U)`), unifying `Parallaxis.RepairPrice`'s odd-twist repair period `2^{v_2(n)}` with `Hodos.CyclicIndex`'s splitting cover degree `2^{v_2(n)}`.
2. **Cliff A — The Commutator Dichotomy (`[R, R] ≠ 1`):**
   - Prove the abelian compaction wall: every commuting / single-clock `Γ = 1` causal graph satisfies `μ = ν` across `F` (via `Pege.ChoiceUniversal.hyperfocal_splitting`).
   - Test and resolve whether **non-commuting multi-clock / bimodal `Γ = 1` causal graphs** (`MGSys`, 2D Heyting–GL `(□_i, □_c)`, `Holes.Mutual`) generate non-abelian causal holonomy face-equivalent to `Pege`'s `Q₈` anisotropic twist (`4 < 8`, Zarhin's 4/6/6 genus-2 partition in `ChoiceTwist`) and `SL(2,3)` coprime catalysis (`3, 4 → 6`).
   - Compare native causal tests and group transport on the same finite face. Show which group prices and twist data follow from its transcripts. Distinguish a finite observation alphabet from a finite exterior, and state the dependence of each observed truth on the underlying graph.
3. **Cliff B — The Monomial / Hopf Horizon:**
   - **Intrinsic Epistemic Bell Inequality:** Prove a Face Pushforward Theorem (combining `Anamnesis` DPI and `Pege.QuantumLedger.dephase_monomialTwirl`) showing that every monomial exterior—every classical/transfinite clock graph and every permutation/phase-monomial finite group—obeys `C_F + A_F + S_F ≥ log f_F` at `F`, while an explicit non-monomial quantum bulk (starting from the rational `(3, 4, 5)` reflection) violates it strictly inside `R₀`.
   - **Active vs. Passive Hopf Horizon (`D₄ / Q₈ / H₈`):** Pair `diakrisis`'s passive ontological blindness (`D₄ ≡_F^passive Q₈ ≡_F^passive H₈`, even with Frobenius–Schur indicators) with multi-copy aligned-frame probes and adaptive protocols of `R₀(M)` to separate the non-group Kac–Paljutkin Hopf algebra `H₈` from `D₄` and `Q₈` (establishing the sharp copy-number threshold `n* = 2` with cross-copy alignment—distinct from protocol memory `M`, where 1-state `Unit` constant queries suffice once aligned—and separating `D₄` from `Q₈` via vacuum-sector coherence on `|vac⟩ ⊕ E^{⊗2}`).

## 5. Corpus Provenance

Read directly in sibling repositories prior to creating `synora`:

- `incomplete`: `README.md`, `comparator/Challenge.lean`, `Incomplete/Int/CheckerStack.lean` (`Headline.stack_order`, `own_checker_incomparability`, `bsigma_conservative_provC`, `bex_property`, `bdisj_property`, Kleene realizability compiler).
- `holes`: `README.md`, `comparator/Challenge.lean`, `Holes/Observer.lean`, `Holes/Mutual.lean`, `Holes/Reading.lean`, `Holes/RankReflect.lean`, `Holes/LevelRigidity.lean`, `Holes/ReadingArithmetic.lean` (`exact_tower`, `holds_mutual_iff`, `W_first_flip_omega`, `stabilisation_reflects`, `Sound.split`, `canonical_iff_one_trace`, `samples_required`, `split_trace_of_re`).
- `parallaxis`: `README.md`, `Parallaxis/TimeWarp.lean`, `Parallaxis/Repair.lean`, `Parallaxis/RepairPrice.lean`, `Parallaxis/Endogenous.lean`, `Parallaxis/QuantumRadial.lean` (`val_timeWarp`, `period_floor`, `mutual_rigidity_dichotomy`, `sawtooth_currency_transduction`, `happyRG`, `corrHappyTreeChannel`).
- `pege`: `README.md`, `comparator/Challenge.lean`, `Pege/ChoiceCatalysis.lean`, `Pege/QuantumLedger.lean`, `Pege/ChoiceBiset.lean`, `Pege/ChoiceTwist.lean`, `Pege/ParallaxisGates.lean` (`hyperfocal_splitting`, `character_root_indices`, `nonmonomial_breaks_quantum_ledger`, `q8Sigma_eq_ite`, `twist384_cohomological_gap`).
- `diakrisis`: `README.md`, `REPORT.md` (Abstract, §§1–2, Appendices H–R), `experiments/{transport,focusing,recordflow,parallaxis,history,bridge}.jl` (bare-face blindness, read–move reciprocity, `bridge.jl` clock vs. conserved inner-flux splits, `hopf.jl` `D₄ / Q₈ / H₈`, App. P ALT ladder & KD catalysis, App. Q focusing/clock form, App. R continuous Lindbladian failure & blind bulk tomography).
- `hodos`: `README.md`, `src/Hodos/ConnectedChoice.agda`, `src/Hodos/Index.agda` (`connected-choice-truncation`, `extension-beats-transfer`, `connectivity-wall-boundary`, `subgroup-invisible-V4`, `superadditive-index-interference-V4`, `borromean-typeIII-V8`, `pauli-exponential-gap`, `mermin-peres-contextuality`).
- `anamnesis`, `amalgam`, `descent`, `merismos`, `theaetetus`: indexed via `yang-mills/RELATED.md` (`petzMap_apply_eq_of_relEntropy_eq`, `Markov ρ ↔ cmi ρ = 0`, `Models/MiddleSplit`, diamond blindness, `e8sq_not_isometric_d16plus`, `Models/Multiplicity`).
