State: RETURNED
Turn: worker
Candidate: tmyznzpqrtoynnpxqyukmmuuvyzroltw / a96654bbc82b647db6107bb15c5885b467610e2f

# What the observer can recover

Make the independent statements certify the recovery maps, witness tasks and physical resources described in [the programme](docs/proposal.md). Preserve the stronger operational results below. Follow [AGENTS.md](AGENTS.md) and keep the challenge independent of proof modules.

## Closed

- D4 closed. The raw and static negative controls and the channel experiment in `Synora/EpistemicBell.lean` separate what each observer can learn. The last experiment permits a chosen density probe, including for trivial actions.
- D5 closed. The pinned `math-docs axioms` gate accepted all eight solution declarations. Replacing the audit import with `comparator.Challenge` rejected all eight uses of `sorryAx`. Omitting the feedback line separately failed for a missing declaration. Each control exited 1.
- D6 closed. `one_state_three_way_collapse` and `feedback_beats_equal_budget_openLoop` establish the boundary for every face at one state and the sharp separation examples from two states onward.
- D7 closed. The mandatory gate passed, including the cached warning-strict build. The actual manifest pins are Merismos `e1391803` and Meno `b10cb504`.

## Remaining work

### D1 — The independent recovery claims admit two-output lookup tables

Status: open

Keep the universal fixed-point and failure laws, the pinned Petz map, fair-bit counterexample and W control. The logical library proofs supply substantially more than the benchmark requires. Two disposable Lean probes passed under `--trust=0` with the exact existential clauses from `comparator/Challenge.lean`. In each probe set `Comm d := obs (rec d) = d`.

- Lines 409–434 accept a map returning the theory of `[¬¬p₁]` at the observation of `[p₁]` and the theory of `[¬¬p₀]` everywhere else. This sends the empty classical context to `[¬¬p₀]`, violating `logic_holonomy_control`'s recovery equation.
- Lines 637–678 accept a map returning `xNat` at its datum and `xBox` everywhere else. This sends `xCl` to `xBox`, violating `incomplete_holonomy_control` and changing the checker panel. The independent normalization and transfer conjuncts do not constrain this map.

Require the Friedman lift for every context as in `logRec_eq_friedman`. Require the native lift to preserve the checker panel, return a constructive extension, depend only on that panel and satisfy the base normalization. State what determines the selected theory, accounting for `bLift`'s choice at `Synora/IncompleteFace.lean:284–298`. Connect the native criterion to checker transfer or prove the obstruction to identifying them. Make the extra global classical-validity query explicit in the public account of both recovery faces. Show both tables fail the strengthened challenge and both production instances pass.

### D2 — The internal Kleene leftmost task is still missing

Status: open

Keep the transcript and Choi bounds for both schedules, the universal König decoder, and the internal Baire and depth-modulus separations. The latter concern coordinate witnesses and a depth threshold. `comparator/Challenge.lean:506–513` proves external leftmost uniqueness and noncomputability, with no internal sentence for that tree. The proposal §2 explicitly targets leftmost existence in `clEnv`.

Connect the same Kleene tree to an internal task and prove how its witnesses determine the unique leftmost branch. The diagonal in `Synora/HorizonQuadrants.lean:541–560` gives a concrete starting point. Zero output forces true, positive output forces false, and an unconstrained coordinate takes false on the leftmost path. Distinguish internal coordinate existence from quantifying over entire functions. Establish the proposed internal verdict, or prove and document the precise expressibility obstruction. Carry the link to the same tree into Comparator.

### D3 — Two aligned copies and observer memory remain conflated in two places

Status: open

The common twirl face, one-copy equality, local gauge equivalence, two-copy SWAP separation and vacuum-sector tests resolve the operational comparison. Preserve them. `Synora/HopfHorizon.lean:707,839` still claims `d_M* = 2` for the earlier within-model result. Its protocol uses `Unit` at line 859. The common experiment also separates with a constant query. State the proved copy threshold consistently. Identify the extra alignment assumption separately from protocol memory. A sharp reference-dimension claim requires a reference model and lower bound.

### D8 — The Hopf channel checks establish positivity on single systems

Status: open
Refines: D3

`Synora/HopfHorizon.lean:1507–1556,1853–1938` and `comparator/Challenge.lean:229–232,283–286` check positive, trace-one outputs on density inputs. Transposition also passes that test, but its action on half of a Bell pair has eigenvalue `-1/2`. The twirls have explicit unitary-average formulas, so the stronger claim has a direct route. Prove `Anamnesis.IsChannel` for the linear maps agreeing with the actual ordinary and vacuum twirls on all matrices. Include complete positivity under arbitrary finite ancillas and trace preservation on the whole algebra in the independent statement. Preserve the Sweedler equalities.

### D9 — The extraction schema has three unbounded quantifier blocks

Status: open
Refines: D2

`Synora/InternalHorizon.lean:355–364,401–407` and `comparator/Challenge.lean:442–456,481–482` call `∀ m, ∃ N, ∀ n, r(m,N,n) = 0` a Π⁰₂ sentence. The primitive recursive matrix has three alternating unbounded blocks above it, giving a Π⁰₃ presentation. Retain the final universal quantifier and the full extraction result. Correct the classification throughout the API, challenge, solution and documentation. Distinguish the syntactic presentation from any lower-complexity equivalent for a particular relation.

## Verification and submission

Work from REVIEW.md and complete D1–D3, D8 and D9. Preserve the closed controls. Run `nix develop -c nu tasks.nu check` before each commit and commit separately with Jujutsu. Run `nix develop -c math-verify` on the revised candidate. Rewrite REVIEW.md as READY FOR REVIEW with the finalized candidate's exact change / commit and evidence or precise obstacles for each open drawer. Check and commit the submission separately, then verify a clean `jj status`. A chat reply alone is not a submission.
