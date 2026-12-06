# PL-Benchmark

100 research-level Rocq proof tasks drawn from programming-language type-system papers, with 145 named theorem targets. Each task is a standalone project: the language definitions, typing rules and theorem statements are supplied; the proofs are not.

[Browse all 100 tasks, their papers and source artifacts](cases/README.md).

## Try a task

With Rocq 9.1.0 and GNU Make installed, open a case such as [001](cases/001__uniform-intersection__typability). Read its `card.md`, complete the proofs in `input/Task.v`, then run `make` from `input/`. The starter is intentionally incomplete. Keep the supplied definitions and statements unchanged; each card lists the permitted axioms.

For an offline agent run, provide only that case's card and the contents of its `input/` directory, including any hidden `.rocq-deps/`. The source index is for readers, not part of the proof task. Upstream code and dependencies retain their respective licenses.

## Run Claude Code on Linux

Prepare and check each model configuration before starting any model calls.

```bash
bash run_claude.sh sonnet --prepare
bash run_claude.sh opus --prepare
```

The preflight starts the local Claude Code executable inside the case sandbox and checks that Rocq can build the starter for case `006`. Pass another case ID after `--prepare` to check its inputs. The launcher uses bubblewrap when available and otherwise uses a local Docker daemon. Set `PLBENCH_SANDBOX` to `bwrap` or `docker` to select one explicitly.

The default setup rebuilds bundled dependencies for the local Rocq 9.1.0 switch and caches them under `.tools/rocq-deps/`. It checks the rebuilt proof data against the published files. For MathComp 1.19.0, it compares the opaque proofs up to renumbering of generated universes and checks the rebuilt libraries with the Rocq kernel. To use the published `.vo` files with an existing compatible installation, set `PLBENCH_ROCQ` to that installation's prefix.

From a clone on Ubuntu/Debian, run either command as a regular user:

```bash
bash run_claude.sh sonnet
bash run_claude.sh opus
```

Each command runs all 100 Rocq cases with the named 5.5 model, high effort, 10 parallel cases, and a five-hour budget per case. To override the last two settings: `bash run_claude.sh sonnet 2 18000`. The first launch sets up a dedicated Rocq 9.1.0 opam switch and a local Claude Code 2.1.308 installation. When prompted, sign in with your Claude subscription and paste the setup token into the hidden prompt; no API key is needed. If already set, `CLAUDE_CODE_OAUTH_TOKEN` is used without prompting.

Set `PLBENCH_USE_CLAUDE_LOGIN=1` to use an existing Claude subscription login on this Linux host. Claude Code renews that login on the host as needed. Each case sandbox receives a short-lived access token.

Each case gets its own sandbox. The only task prompt is its original `card.md`, including on continuation in the same session. The verifier rebuilds the submitted proof offline and checks every target's axiom dependencies. Results, proofs, traces and logs go under `benchmarkResults/pl_benchmark/<tag>/`. Run the same command again to skip finished cases. Interrupted cases without a result restart from scratch. Keep raw traces private until reviewed.

See the [Claude Sonnet 5.5 high-effort evaluation](eval/sonnet-5.5-high/) for per-case results, proofs and run logs.

See the [Claude Opus 5.5 high-effort evaluation](eval/opus-5.5-high/) for the corresponding Opus results, proofs and run logs.
