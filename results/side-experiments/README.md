# Proof assistant and binding encoding experiments

These experiments use GPT-6.2 Sol + Codex, high reasoning effort, and a five-hour budget per case. Both tables include the official follow-up runs.

## Proof assistant

| Proof assistant | Proved on first turn | Proved within budget | Timed out |
| --- | ---: | ---: | ---: |
| [Rocq](rocq.json) | 88 | 97 | 3 |
| [Lean 4](lean4.json) | 86 | 96 | 4 |
| [Isabelle/HOL](isabelle.json) | 79 | 88 | 12 |

The archived proofs for Lean 006 and Isabelle 004, 027, 029, 035, 047, 049, 053, 064, 096 and 099 had been accepted on review, but their reported times still included unnecessary continuations. The corrected times are the runner's grading boundaries after the first successful submission (turn 4 for Isabelle 035, turn 1 for the others).

For the 15 Isabelle follow-ups, the [original submissions and logs](https://github.com/zzhisthebest/PL-Benchmark/tree/c5b17987c8a157b2d23d208a2a73d60c66b9343c/experiment-results) are unchanged. Offline builds use the current case files with only the submitted `Task.thy` substituted. A build that changes a supplied inductive or coinductive declaration does not pass.

Four false timeouts were corrected: 052 and 067 (keywords in explanatory text), and 070 and 094 (helper locales outside the targets). For 052 the initial runner issued two continuations before checkpoint recovery; the accepted submission was the resumed runner's 15th round, with 901 seconds left of the original budget. For 067 the checkpoint history leads back to a successful first submission from the untouched starter, with 14,634 seconds remaining. For 070 and 094 the seventh submission had 802 and 2,182 seconds remaining, respectively.

For these corrections, token counts are the Codex session totals at the first accepted submission. The archived rollout's `total_token_usage` matches the CLI's `turn.completed.usage` at the same boundary; summing those cumulative values across a resumed session double-counts earlier tokens. This also corrects the token counts for 084 and 088, without changing their successful second-round outcomes.

The same token accounting is applied to all Lean and Isabelle results. For timeouts, usage is reported only when the final invocation has a closing usage record. If the trace stops mid-turn, the input, cached input, output and total token counts are null, not zero. These missing counts do not affect proof outcomes or times to first success.

## Binding encoding

The same 20 Rocq tasks are used for each encoding.

| Encoding | Proved on first turn | Proved within five hours | Timed out |
| --- | ---: | ---: | ---: |
| [Locally nameless](locally-nameless.json) | 18 | 20 | 0 |
| [de Bruijn indices](de-bruijn.json) | 17 | 19 | 1 |
| [Named variables](named.json) | 12 | 19 | 1 |
| [Nominal](nominal.json) | 10 | 19 | 1 |
| [HOAS](hoas.json) | 12 | 19 | 1 |

The final results include the follow-up runs. For HOAS, runs on corrected tasks replace the earlier results for 006, 009, 012, 019, 053, 060, 061, 070, 071, 073 and 099. Task 049 was the only timeout for each encoding except locally nameless.

Token counts use the final cumulative Codex usage for the scored session. Missing usage is recorded as null.
