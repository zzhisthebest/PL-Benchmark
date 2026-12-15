# Run Isabelle/HOL with Codex

Each task carries the terms of its source artifact. PL-Benchmark translated
definitions and target statements to Isabelle/HOL, adapted notation and theory
structure, and omitted target proofs. Retain the notices in each directory
and check the [license index by task number](../rocq/README.md#licensing-and-redistribution).

On Linux, use the Isabelle2025 bundle with its HOL heap, bubblewrap, and a
local Codex CLI 0.171.0 installation signed into ChatGPT.

```bash
export PLBENCH_ISABELLE=/path/to/Isabelle2025
export PLBENCH_CODEX=/path/to/codex/0.171.0
PYTHONPATH=src python3 -m plbench.codex --benchmark 001 --check-sandbox
./running/run_isabelle_codex.sh 10 18000
```

Add case IDs after the budget to run a subset. The model receives only
`card.md` on both the first turn and continuations. Results are saved under
`benchmarkResults/pl_benchmark_isabelle/<tag>/`.

The grader builds a clean copy offline with only the submitted `Task.thy`
replaced and checks that the original targets and code-generation checks
are intact. It rejects proof holes and commands that declare axioms or
oracles. The verdict is a first pass for manual review.
Constructive tasks still accept implementations in their marked slots.
See [translation notes](translation-notes.md) for proof-difficulty differences
such as the excluded-middle cases 032 and 085.
The [constructive task specifications](constructive-targets.md) describe the ten
code-generation checks. The [review records](../../results/isabelle-reviews/README.md)
document three rounds of comparisons with Rocq.
