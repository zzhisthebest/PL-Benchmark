# Model runs

Run these commands from the repository root on Linux. Each launcher accepts
the parallelism and time limit in seconds shown below.

| Launcher | Scope |
|---|---|
| `./running/run_claude.sh sonnet --prepare 001` | Check the sandbox, Rocq build and Claude CLI without model calls. The default case is 006. |
| `./running/run_claude.sh opus 2 600 001 002` | Two Rocq cases with Claude Code, ten minutes each. |
| `./running/run_claude.sh sonnet 10 18000` | All Rocq cases with Claude Code. Use `opus` for Opus. |
| `./running/run_isabelle_codex.sh 10 18000 001 018` | Selected Isabelle cases with Codex. Omit the IDs for all cases. |
| `./running/run_repair_followup.sh --list` | List the 38 follow-up runs without calling a model. |

The Claude launcher sources [setup.sh](../setup.sh) to prepare Rocq, the
axiom checker and Claude Code. See the [login instructions](../README.md#run-claude-code-on-linux).
Set `PLBENCH_ROCQ` to an existing compatible opam switch prefix to reuse it.
For the bundled dependencies, check for Rocq 9.1.0 and OCaml 4.14.0 with
`"$PLBENCH_ROCQ/bin/rocq" -v`. Leave it unset to install the dedicated switch.
For unattended Claude runs, supply `CLAUDE_CODE_OAUTH_TOKEN` through the
environment. The launcher supports the Sonnet and Opus configurations.

For Codex, configure [Isabelle and the Codex CLI](../Benchmarks/isabelle/README.md).
The follow-up launcher uses a fixed budget of 18,000 seconds per case and
ten workers. It also needs the Rocq switch in `PLBENCH_ROCQ` for the binding
variants. Use `--check` to verify the sandboxes or omit the option to run.

The launchers set the Python import path for [plbench](../src/plbench).
To invoke a single case directly after setup, run the following in a shell
with the appropriate tool paths and credentials exported.

```bash
PYTHONPATH=src python3 -m plbench.codex --benchmark 001 --tag example
```

For a single Rocq case with Codex, set `PLBENCH_CODEX` to the Codex CLI
0.171.0 installation and sign in with ChatGPT. Use the shared runner with
the Rocq case directory explicitly selected.

```bash
source ./setup.sh
PYTHONPATH=src python3 -m plbench.codex --benchmark-root Benchmarks/rocq \
  --benchmark 001 --model gpt-6.2-sol --reasoning-effort high --timeout 18000 \
  --tag gpt62sol_codex_high_18000s --output-root benchmarkResults/pl_benchmark/gpt62sol_codex_high_18000s
```

The runner redacts literal authentication tokens in JSON string values
and plain-text stderr. It stores incomplete or invalid stdout lines as
JSONL records with `type: trace_error` and the redacted text in `raw`.

The Claude and follow-up launchers accept `PLBENCH_RESULTS_DIR` as the
parent directory for outputs, defaulting to `benchmarkResults/`. Use a fresh
directory for independent repeats. Claude runs save `results_<tag>.json`,
per-case proofs, traces and logs under `pl_benchmark/<tag>/`. The tag includes
the model, effort and budget. Repeating a command skips completed cases.
Check the saved proof and the grading log before recording an audit correction.
See the [archive guide](../results/README.md#reproducing-the-experiments)
for the original Docker configuration and the dependency rebuild tools.
Keep private traces out of the [published results](../results/README.md).
