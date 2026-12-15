# Published results

- [Main experiment](main-experiment/README.md) compares five configurations on the 100 Rocq tasks.
- [Side experiments](side-experiments/README.md) compare proof assistants and binding encodings, including the follow-up runs.
- [Proof size](proof-size.csv) compares each successful Rocq proof with the original authors' proof. Differences are agent counts minus author counts. Percentage changes use the author count as the denominator and omit zero denominators.
- [Isabelle translation reviews](isabelle-reviews/README.md) document three rounds of task comparisons with Rocq and their implications for grading.

The case IDs refer to the [benchmark index](../Benchmarks/rocq/README.md).
New [model runs](../running/README.md) write to the ignored
`benchmarkResults/` directory at the repository root.

## Reproducing the experiments

### Plot the published comparisons

Run from the repository root with Python 3.9–3.12. These commands require
no model credentials.

```bash
python3 -m venv .tools/plots
.tools/plots/bin/python -m pip install -r results/requirements.txt
MPLBACKEND=Agg .tools/plots/bin/python results/plot_comparisons.py
```

The [plotting script](plot_comparisons.py) adapts `figures/plot_rq2.py`
and `figures/plot_rq3.py` from manuscript commit `afc3adf` to the audited
JSON files, including HOAS. It writes `rq2-comparison.pdf` and
`rq3-encodings.pdf` under `benchmarkResults/figures/`. Curves count all
successful cases. Boxes use the same cases across configurations, with
10th and 90th percentile whiskers. The expected intersections are 86 tasks
across proof assistants and 19 across binding encodings.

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
