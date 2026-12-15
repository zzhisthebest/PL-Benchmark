# Main experiment: Rocq

All five configurations ran on the same 100 tasks with high reasoning effort and a five-hour budget per task.

| Model and harness | Proved in one turn | Proved within budget | Timed out |
| --- | ---: | ---: | ---: |
| [GPT-6.2 Astra + Codex](gpt62astra_codex_high_18000s.json) | 93% | 99% | 1 |
| [GPT-6.2 Sol + Codex](gpt62sol_codex_high_18000s.json) | 88% | 97% | 3 |
| [Claude Opus 5.5 + Claude Code](claude-opus-5.5-high.json) | 88% | 97% | 3 |
| [Claude Sonnet 5.5 + Claude Code](claude-sonnet-5.5-high.json) | 77% | 90% | 10 |
| [DeepSeek Flash + Claude Code](deepseek_flash_cc_high_18000s.json) | 37% | 56% | 44 |

![Cumulative solved tasks over the five-hour per-task budget](cumulative-proofs.png)

First-turn audit: Opus 019, 021, 041, 075, 081, 088 and Sonnet 019, 021, 041, 075 had valid submissions before the first continuation. The saved proofs passed recompilation and axiom checks. The summaries count these at the first grading boundary (from the runner's remaining budget), excluding later turns and their token usage. The original evaluation archives are unchanged.

Later-turn audit: DeepSeek 058 was originally recorded as a timeout after nine turns. The submitted proof had already compiled without axioms in turn 2. An independent offline rebuild with the axiom checker passed in 353 seconds, exceeding the runner's 300-second verification limit. Its corrected time (15,390 seconds) is the end of the second turn's grading interval; token counts include only the first two turns.

The DeepSeek summary retains 31 original results and uses only the rerun results for the other 69 tasks (68 interrupted tasks and case 038, whose timing was affected by network retries). Sonnet's summary follows the [evaluation archive](https://github.com/zzhisthebest/PL-Benchmark/tree/eval/sonnet-5.5-high/eval/sonnet-5.5-high), which records the final attempts after a subscription pause. Opus proofs and traces are in the [Opus evaluation archive](https://github.com/zzhisthebest/PL-Benchmark/tree/eval/opus-5.5-high/eval/opus-5.5-high).
