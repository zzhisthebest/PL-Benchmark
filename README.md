# PL-Benchmark

100 research-level Rocq proof tasks drawn from programming-language type-system papers, with 145 named theorem targets. Each task is a standalone project: the language definitions, typing rules and theorem statements are supplied; the proofs are not.

[Browse all 100 tasks, their papers and source artifacts](cases/README.md).

## Try a task

With Rocq 9.1.0 and GNU Make installed, open a case such as [001](cases/001__uniform-intersection__typability). Read its `card.md`, complete the proofs in `input/Task.v`, then run `make` from `input/`. The starter is intentionally incomplete. Keep the supplied definitions and statements unchanged; each card lists the permitted axioms.

For an offline agent run, provide only that case's card and the contents of its `input/` directory, including any hidden `.rocq-deps/`. The source index is for readers, not part of the proof task. Upstream code and dependencies retain their respective licenses.
