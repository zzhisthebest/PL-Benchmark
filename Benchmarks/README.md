# Benchmark projects

Use the three-digit case ID to find the same research problem across proof
assistants. Each directory named `NNN__topic__goal` is a standalone project
with its own `card.md`, targets and license notices.

| Collection | Projects | Entry point |
|---|---:|---|
| [Rocq](rocq/README.md) | 100 | `input/Task.v` |
| [Lean 4](lean4/README.md) | 100 | `Task.lean` |
| [Isabelle/HOL](isabelle/README.md) | 100 | `Task.thy` |
| [Binding encodings](binding-encodings/README.md) | 20 × 5 | `<encoding>/<case>/input/Task.v` |

The Rocq index lists the [paper and target for each case](rocq/README.md#tasks-and-sources)
and the [source licenses](rocq/README.md#licensing-and-redistribution). Keep hidden
`input/.rocq-deps/` directories when copying projects.

See [running](../running/README.md) for model runs and
[evaluation](../evaluation/README.md) for project checks.
