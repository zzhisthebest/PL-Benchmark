# Published results

- [Main experiment](main-experiment/README.md) compares five configurations on the 100 Rocq tasks.
- [Side experiments](side-experiments/README.md) compare proof assistants and binding encodings, including the follow-up runs.
- [Proof size](proof-size.csv) compares each successful Rocq proof with the original authors' proof. Differences are agent counts minus author counts. Percentage changes use the author count as the denominator and omit zero denominators.
- [Isabelle translation reviews](isabelle-reviews/README.md) document three rounds of task comparisons with Rocq and their implications for grading.

The case IDs refer to the [benchmark index](../Benchmarks/rocq/README.md).
New [model runs](../running/README.md) write to the ignored
`benchmarkResults/` directory at the repository root.

## Reproducing the experiments

### Reproduce the paper's results

Run from the repository root with Python 3.9–3.12. Only the published
JSON and CSV files are needed. No model account, proof assistant, or
experiment rerun is required.

```bash
python3 -m venv .tools/plots
.tools/plots/bin/python -m pip install -r results/requirements.txt
export MPLBACKEND=Agg
.tools/plots/bin/python results/plot_main.py
.tools/plots/bin/python results/plot_comparisons.py
.tools/plots/bin/python results/plot_proof_size.py
```

Statistics are printed to the terminal. PDFs go to `benchmarkResults/figures/`.
The filenames retain the original experiment numbering.

| Paper | Script | Output |
|---|---|---|
| RQ1, Table 1 and Figure 2 | [plot_main.py](plot_main.py) | First-turn and five-hour success rates, additional solves after turn one, and cumulative time and token curves (`rq1-comparison.pdf`). |
| RQ2, Figure 3 | [plot_comparisons.py](plot_comparisons.py) | Proof assistant totals, paired times and median per-task ratios (`rq2-comparison.pdf`). |
| RQ2, Figure 4 | [plot_comparisons.py](plot_comparisons.py) | Encoding totals, first-hour solves and fastest counts (`rq3-encodings.pdf`). |
| RQ3, Figure 5 | [plot_proof_size.py](plot_proof_size.py) | Median percentage changes and shares of proofs with fewer lines or functions (`rq4-proof-size.pdf`). |
| Threats to validity | [plot_main.py](plot_main.py) | Success rates on the [six recent tasks and the remaining 94](contamination.md). |

- **RQ1:** A first-turn solve has `status == "proved"` and `turns == 1`.
  Each solved task contributes once at its time to first acceptance and
  its accumulated input plus output tokens. Cached input is already included.
- **RQ2:** Curves and first-hour counts use all tasks. Time comparisons use
  the 86 tasks solved in all three assistants or the 19 solved under all
  five encodings. Divide times per task before taking the median.
- **RQ3:** For each of the 439 proof pairs, compute
  `100 × (agent − author) / author` separately for lines and named functions.
  Exclude zero author counts only for the affected metric. Negative changes
  count as reductions. Boxes in Figures 3–5 show quartiles and the median,
  with whiskers at the 10th and 90th percentiles.

### Retrieve the original runs

Use a Git clone containing the evaluation branches. Each invocation of
[export_experiment.sh](../running/export_experiment.sh) prints a new private
directory under `.tools/archives/`. A partial clone may download objects.
In a shallow clone, fetch the indicated archive branch and the history of
`main` first.

| Command from the repository root | Contents |
|---|---|
| `./running/export_experiment.sh sonnet 001` | Case 001 submission, logs, compressed trace and the Sonnet batch summary. |
| `./running/export_experiment.sh opus 001` | Corresponding Opus files. Omit the ID for all 100 cases of either model. |
| `./running/export_experiment.sh followups` | Per-case JSON for the 38 follow-ups and 10 quota reruns, with the archive README. |
| `./running/export_experiment.sh followups --traces` | Full follow-up archive including saved proofs, checkpoints and batch logs. |

Commit `f464547` on `eval/opus-5.5-high` contains both Claude archives,
including Sonnet commit `d571806`. The follow-ups come from `c5b1798` on
`gpt6.2-sol-high`. A final saved file can contain a partial proof or a later
attempt. Consult the [main](main-experiment/README.md) and
[side](side-experiments/README.md) audit notes for the accepted turn,
timing and token counts. Use the reviewed JSON files in this directory
when reproducing the paper figures.

### Run the archived Claude environment

The two Claude evaluations used the same launcher, Dockerfile and dependency
rebuild tools. Exporting `claude-runner` pairs those files from `f464547` with
the Rocq projects and notices from `b1ae622` under the original `cases/` layout.
The cards and files under `input/` match the archived tasks.

```bash
archive=$(./running/export_experiment.sh claude-runner) && cd "$archive"
unset PLBENCH_ROCQ PLBENCH_ROCQ_DEPS
export PLBENCH_SANDBOX=docker
bash run_claude.sh sonnet --prepare 006
```

Use Linux with a local Docker daemon for this command. The first setup
installs the opam packages, rebuilds and checks the supplied dependencies,
and installs Claude Code 2.1.308. The preflight runs without model calls.
To launch the full experiment from that directory, use
`bash run_claude.sh sonnet 10 18000` or `bash run_claude.sh opus 10 18000`
with Claude subscription credentials. Keep the printed directory for resumes.
