# PL-Benchmark

100 research-level Rocq proof tasks drawn from programming-language type-system papers, with 145 named theorem targets. Each task is a standalone project: the language definitions, typing rules and theorem statements are supplied; the proofs are not.

[Browse the tasks, their papers and source artifacts](Benchmarks/rocq/README.md).

## Repository layout

| Directory | Contents |
|---|---|
| [Benchmarks](Benchmarks/README.md) | Rocq, Lean 4 and Isabelle/HOL projects and five variable-binding encodings |
| [running](running/README.md) | Claude Code and Codex launchers and the follow-up queue |
| [evaluation](evaluation/README.md) | Project checks and instructions for verifying submissions |
| [src/plbench](src/plbench) | Model interfaces, isolated workspaces, proof checking and result collection |
| [results](results/README.md) | Published experiment results |
| [tests](tests/README.md) | Regression tests and binding examples |

## Licensing

All original PL-Benchmark content is covered by the [MIT License](LICENSE),
including code, README files, evaluation instructions and original text in
task cards (`card.md`). Research artifacts, material adapted from them and
third-party dependencies retain their applicable upstream terms. See the
[license index](Benchmarks/rocq/README.md#licensing-and-redistribution) for all language versions and
the five binding variants.

Case 018 uses the [MIT-licensed TOPLAS 2022 artifact](Benchmarks/rocq/018__iso-recursive-subtyping__amber-completeness/LICENSE.source).
Keep its copyright and permission notice with the Rocq, Lean and Isabelle versions.

For redistribution, include the [project license](LICENSE) for original
PL-Benchmark content along with the case's license and attribution files, source
headers and any applicable dependency notices, source and rebuild instructions.
For example, 073 and 074 include [MathComp](Benchmarks/rocq/073__dependent-indistinguishability__noninterference/third-party/mathcomp/AUTHORS)
under [CeCILL-B](Benchmarks/rocq/073__dependent-indistinguishability__noninterference/third-party/mathcomp/LICENSE).
The [MathComp source](https://github.com/math-comp/math-comp/tree/mathcomp-1.19.0)
is available from the authors. See Articles 8 and 9 for limits on warranty
and liability.

## Try a task

Use GNU Make and **Rocq 9.1.0 built with OCaml 4.14.0**. The precompiled
`.vo` files in `input/.rocq-deps/` require the OCaml version used to build
the bundled libraries. Run `rocq -v` to check both versions.

Open a case such as [001](Benchmarks/rocq/001__uniform-intersection__typability). Read its `card.md`, complete the proofs in `input/Task.v`, then run `make` from `input/`. The starter is intentionally incomplete. Keep the supplied definitions and statements unchanged. Each card lists the permitted axioms.

For a local offline agent run, expose only that case's card and the contents of its `input/` directory, including any hidden `.rocq-deps/`. Keep the source index and distribution materials outside the agent workspace.

## Evaluate Your Model

The [running guide](running/README.md) covers Claude Code and Codex. For
Claude Sonnet 5.5 on Linux, check case 001 without calling the model, then
run that case with a ten-minute budget.

```bash
./running/run_claude.sh sonnet --prepare 001
./running/run_claude.sh sonnet 1 600 001
```

See [reproducing the experiments](results/README.md#reproducing-the-experiments)
to plot the published results and retrieve archived submissions.

### Run Claude Code on Linux

From a clone on Ubuntu/Debian, run either command as a regular user:

```bash
./running/run_claude.sh sonnet
./running/run_claude.sh opus
```

Each command runs all available Rocq cases with the named 5.5 model, high effort, 10 parallel cases, and a five-hour budget per case. Use `./running/run_claude.sh sonnet 2 18000` for two parallel cases. The launcher runs [setup.sh](setup.sh) to prepare a dedicated Rocq 9.1.0 opam switch and a local Claude Code 2.1.308 installation. When prompted, sign in with your Claude subscription and paste the setup token into the hidden prompt. If already set, `CLAUDE_CODE_OAUTH_TOKEN` is used without prompting.

Each case gets its own bubblewrap sandbox. The only task prompt is its original `card.md`, including on continuation in the same session. The verifier rebuilds the submitted proof offline and checks every target's axiom dependencies. Results, proofs, traces and logs go under `benchmarkResults/pl_benchmark/<tag>/`. Run the same command again to skip finished cases; interrupted cases without a result restart from scratch. Keep raw traces private until reviewed.
