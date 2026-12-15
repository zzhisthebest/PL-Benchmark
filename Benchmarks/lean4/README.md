# PL-Benchmark · Lean 4.30.0

Each task retains the license and attribution of the original artifact.
PL-Benchmark translated definitions and target statements into Lean, adapted
notation, modules and proof interfaces, and omitted the target proofs.
When redistributing tasks, keep the licensing materials in each directory
and consult the [license index by task number](../rocq/README.md#licensing-and-redistribution).

The 100 tasks (001–100) correspond one-to-one to the [Rocq tasks](../rocq/).
Each directory contains an independent Lake project. Run `lake build` there to
compile it. Read `card.md` for the requirements and allowed axioms.

These starter projects use `sorry` only for the listed targets. A successful
initial build leaves those targets open.

From the repository root, run `python3 evaluation/lean4/check_projects.py`
to check all tasks or append task IDs to select projects. The script checks
the target list against Rocq, verifies placeholder locations and the toolchain
version, builds the projects and inspects target dependencies with `#print axioms`.
