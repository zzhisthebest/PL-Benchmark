# PL-Benchmark

99 research-level Rocq proof tasks drawn from programming-language type-system papers, with 144 named theorem targets. Each task is a standalone project: the language definitions, typing rules and theorem statements are supplied; the proofs are not.

[Browse the tasks, their papers and source artifacts](cases/README.md).

Case 018 and its translations are temporarily omitted pending confirmation
of redistribution rights for the journal extension. Other case IDs are unchanged.

## Try a task

With Rocq 9.1.0 and GNU Make installed, open a case such as [001](cases/001__uniform-intersection__typability). Read its `card.md`, complete the proofs in `input/Task.v`, then run `make` from `input/`. The starter is intentionally incomplete. Keep the supplied definitions and statements unchanged; each card lists the permitted axioms.

For an offline agent run, provide only that case's card and the contents of its `input/` directory, including any hidden `.rocq-deps/`. The source index is for readers, not part of the proof task. Upstream code and dependencies retain their respective licenses.

## Run Claude Code on Linux

From a clone on Ubuntu/Debian, run either command as a regular user:

```bash
bash run_claude.sh sonnet
bash run_claude.sh opus
```

Each command runs all available Rocq cases with the named 5.5 model, high effort, 10 parallel cases, and a five-hour budget per case. To override the last two settings: `bash run_claude.sh sonnet 2 18000`. The first launch sets up a dedicated Rocq 9.1.0 opam switch and a local Claude Code 2.1.308 installation. When prompted, sign in with your Claude subscription and paste the setup token into the hidden prompt; no API key is needed. If already set, `CLAUDE_CODE_OAUTH_TOKEN` is used without prompting.

Each case gets its own bubblewrap sandbox. The only task prompt is its original `card.md`, including on continuation in the same session. The verifier rebuilds the submitted proof offline and checks every target's axiom dependencies. Results, proofs, traces and logs go under `benchmarkResults/pl_benchmark/<tag>/`. Run the same command again to skip finished cases; interrupted cases without a result restart from scratch. Keep raw traces private until reviewed.
