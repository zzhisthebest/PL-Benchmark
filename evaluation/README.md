# Evaluation

Run the following commands from the repository root. The project checks
operate on the [supplied tasks](../Benchmarks/README.md) and accept case
IDs. Omit IDs to check the full collection.

| Check | Command |
|---|---|
| Lean 4.30.0 builds, target holes and axioms | `python3 evaluation/lean4/check_projects.py 001 018` |
| Isabelle2025 session builds and theorem order | `python3 evaluation/isabelle/check_projects.py --isabelle "$PLBENCH_ISABELLE/bin/isabelle" 001 018` |
| Rocq 9.1.0 binding examples for five encodings | `python3 tests/binding-encodings/check_examples.py 009` |

For a Rocq sandbox check on Linux, use the following commands in one Bash
session. The setup step installs the tools and builds the axiom checker.

```bash
source ./setup.sh
PYTHONPATH=src python3 -m plbench.runner --benchmark 006 --check-sandbox
```

Model runs grade submitted proofs inside the [runner](../src/plbench/runner.py).
The [Rocq policy](../src/plbench/research_axioms.py) checks dependencies of
the requested targets after rebuilding from trusted inputs.
The [Isabelle grader](../src/plbench/isabelle_project.py) checks preservation
of the task and builds the submitted theory. Starter checks allow the
specified proof holes. A passing starter build alone does not establish a proof.

See [published results](../results/README.md) for the recorded outcomes.
