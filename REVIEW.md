State: COMPLETE
Turn: none
Candidate: qwuzlxorzrxkowqpquotxllsxuwquwzs / ddb045fcd86f74256ec0b91de19d720d16ad30e6

# What the observer can recover

Accepted. The independent [challenge](comparator/Challenge.lean) and its
[solutions](comparator/Solution.lean) establish which recovery maps the
observations determine, which horizon witnesses can be computed, and which
resources distinguish the twirls. This completes the reviewed milestone.
No worker action remains.

## Accepted foundation

The experiments use the single interactive [Face](Synora/Face.lean).
Keep the distinction between exact recovery of a joint state and reproduction
of the observed marginals, including the fair-bit and W controls. The
[programme](docs/proposal.md) gives the broader research scope. The
[README](README.md) describes the proved results.

## Closed

- D1 closed. Every context fixes its Friedman lift. The native lift preserves
  the checker panel and selects its unique least theory by
  `bRec_unique_of_least_in_fiber`. Both faces expose the global classical
  query. `incomplete_commutes_vs_transfer_obstruction` separates global
  commutation from checker transfer in both directions.
- D2 closed. The same Kleene tree occurs in the branch theorem and the
  characterization by coordinate witnesses. `kleeneLeftmostRelPR_iff_isLeftmost`
  decodes their Skolem functions. `clEnv_vs_natEnv_kleeneLeftmost` separates
  provability of the coordinate sentence. First-order describes that sentence,
  with branch functions quantified in the external theorem.
- D3 closed. One copy is blind for every memory budget. Two aligned copies
  admit a constant SWAP query with one memory state. The independent local
  gauge result accounts for the alignment assumption.
- D4 closed. The Bell experiments separate raw state observations, static
  symmetry data and chosen channel probes, including trivial actions.
- D5 closed. The axiom gate checks all eight headlines. The missing-declaration
  and forbidden-axiom controls both failed as required.
- D6 closed. `one_state_three_way_collapse` covers every face. The equal-budget
  feedback separation starts at two states.
- D7 closed. The warning-strict build passes with Merismos `e1391803` and
  Meno `b10cb504`.
- D8 closed. All six ordinary and vacuum maps agree with the twirls on all
  matrices. The challenge requires complete positivity for every finite
  ancilla, trace preservation on the whole algebra and the Sweedler identities.
- D9 closed. `pi03Sentence` and `natEnv_pi03_skolem_computable` preserve all
  three unbounded blocks of the Π⁰₃ presentation.

## Verification

The review reran `nix develop -c nu tasks.nu check` and independently checked
both former lookup tables with `lake env lean --trust=0`. The Friedman table
fails on the context containing falsehood. The checker table sends `xCl` to
`xBox`, violating base normalization. Both refutations use only the allowed
axioms. The submitted `nix develop -c math-verify` run on the pinned candidate
reported 35 checks passed and acceptance by nanoda and Lean's default kernel.
The review clarified the scope of the coordinate sentence in the proposal
and module documentation. No proof or declaration changed.
