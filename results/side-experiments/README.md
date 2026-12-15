# Proof assistant and binding encoding experiments

These experiments use GPT-6.2 Sol + Codex, high reasoning effort, and a five-hour budget per case. Each case counts once per configuration. Pending cases are excluded from the timeout counts.

## Proof assistant

| Proof assistant | Proved | Timed out | Pending |
| --- | ---: | ---: | ---: |
| [Rocq](rocq.json) | 97 | 3 | 0 |
| [Lean 4](lean4.json) | 96 | 4 | 0 |
| [Isabelle/HOL](isabelle.json) | 84 | 16 | 0 |

## Binding encoding

The same 20 Rocq tasks are used for each encoding.

| Encoding | Proved | Timed out | Pending |
| --- | ---: | ---: | ---: |
| [Locally nameless](locally-nameless.json) | 20 | 0 | 0 |
| [de Bruijn indices](de-bruijn.json) | 19 | 1 | 0 |
| [Named variables](named.json) | 19 | 1 | 0 |
| [Nominal](nominal.json) | 19 | 1 | 0 |
| [HOAS](hoas.json) | 8 | 0 | 12 |

## Follow-up results

The [follow-up archive](https://github.com/zzhisthebest/PL-Benchmark/tree/5129fd4563e25c07238ca9481332cc4b9ca28fea/experiment-results)
supplied 26 results for tasks at benchmark revision `b0b6537`.

| Configuration | Follow-up cases | Proved | Timed out |
| --- | ---: | ---: | ---: |
| Isabelle/HOL | 15 | 3 | 12 |
| Named variables | 8 | 7 | 1 |
| Nominal | 3 | 3 | 0 |

We matched records by configuration and full case name. Eight Isabelle cases
(022, 024, 052, 067, 080, 081, 082 and 089) also appear in the quota recovery
batch. Their final records agree across both batches and count once each.
For these cases, the archived `time_s` is below 18,000 seconds and may cover
only part of the run. We used the published status for scoring and preserved
the recorded duration, turns and token counts.
