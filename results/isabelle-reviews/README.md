# Isabelle2025/HOL translation reviews

The three reports describe successive stages of development. All three first
appeared together in commit `a315d810b1b2c82d8d28060d98a868f6842b013d`
under `isabelle/`. That commit already includes revisions made after the tests
described in round 3. The repository has no separate snapshot for each round.
Paths in these translations follow the layout introduced in `4e8110c`.

| Record | What the reviewers checked |
|---|---|
| [Round 1](fidelity-review.md) | Definitions, premises and conclusions across 100 tasks, including the closure witness in 037 and backward simulation in 061. |
| [Round 2](fidelity-review-2.md) | Independent rule and statement checks, with particular attention to constructive evidence and the carrier in 064. |
| [Round 3](fidelity-review-3.md) | Six target-level proof experiments, derivation construction in 005 and 077, and the scope of negative decisions in 064. |

## Reading the records against the published tasks

- **Executable functions.** The [ten constructive tasks](../../Benchmarks/isabelle/constructive-targets.md)
  require named implementations checked by SML code generation. The round 3
  experiments for 010, 031, 034 and 089 tested earlier statements. Their proof
  outcomes do not establish that those submissions would pass the published checks.
- **Case 064.** Round 2 describes a restriction to natural numbers. Round 3
  generalized the negative branch while retaining a countability requirement
  for positive witnesses. In the published [Task.thy](../../Benchmarks/isabelle/064__type-outference__validity-decidability/Task.thy),
  solvers choose the positive carrier type. The negative branch ranges over
  arbitrary carriers. The initial `unit` is editable.
- **Cases 032 and 085.** The HOL statements still admit excluded middle.
  The [032 card](../../Benchmarks/isabelle/032__disjoint-switches__subtyping-equivalence/card.md)
  and [085 card](../../Benchmarks/isabelle/085__higher-rank-unions-intersections__worklist-decidability/card.md)
  require justification from the relevant rules. A successful build alone
  cannot check that requirement.

See the [translation notes](../../Benchmarks/isabelle/translation-notes.md)
for the current comparison of the two logics.
