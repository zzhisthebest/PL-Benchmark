# Proof assistant and binding encoding experiments

These experiments use GPT-6.2 Sol + Codex, high reasoning effort, and a five-hour budget per case. This snapshot contains our audited results before the 38 follow-up runs. Pending cases include missing runs and earlier runs on superseded task versions. They are not counted as timeouts.

## Proof assistant

| Proof assistant | Proved | Timed out | Pending |
| --- | ---: | ---: | ---: |
| [Rocq](rocq.json) | 97 | 3 | 0 |
| [Lean 4](lean4.json) | 96 | 4 | 0 |
| [Isabelle/HOL](isabelle.json) | 81 | 4 | 15 |

## Binding encoding

The same 20 Rocq tasks are used for each encoding.

| Encoding | Proved | Timed out | Pending |
| --- | ---: | ---: | ---: |
| [Locally nameless](locally-nameless.json) | 20 | 0 | 0 |
| [de Bruijn indices](de-bruijn.json) | 19 | 1 | 0 |
| [Named variables](named.json) | 12 | 0 | 8 |
| [Nominal](nominal.json) | 16 | 1 | 3 |
| [HOAS](hoas.json) | 8 | 0 | 12 |
