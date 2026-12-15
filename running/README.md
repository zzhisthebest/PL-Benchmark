# Model runs

Run these commands from the repository root on Linux. Each launcher accepts
the parallelism and time limit in seconds shown below.

| Launcher | Scope |
|---|---|
| `./running/run_claude.sh sonnet 10 18000` | All Rocq cases with Claude Code. Use `opus` for Opus. |
| `./running/run_isabelle_codex.sh 10 18000 001 018` | Selected Isabelle cases with Codex. Omit the IDs for all cases. |
| `./running/run_repair_followup.sh --list` | List the 38 follow-up runs without calling a model. |

The Claude launcher sources [setup.sh](../setup.sh) to prepare Rocq, the
axiom checker and Claude Code. See the [login instructions](../README.md#run-claude-code-on-linux).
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

Local runs continue to use `benchmarkResults/` so existing runs can resume.
Keep private traces out of the [published results](../results/README.md).
