# Training data contamination: publication-date comparison

[plot_main.py](plot_main.py) splits the 100 Rocq tasks by the publication
date of their source paper. The following two papers appeared after the
latest reported cutoff (June 2026). The [task index](../Benchmarks/rocq/README.md)
maps each ID to its theorem.

| Paper | Publication date | Task IDs |
|---|---|---|
| [The Logic of Intersection Subtyping](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.LICS.2026.62) | 2026-07-09 (LICS) | 005, 077 |
| [Transitive, Abstract, and Class Polymorphic Immutability](https://doi.org/10.1145/3839491) | 2026-10 (PACMPL, OOPSLA) | 093, 095, 096, 097 |

| Model | Reported knowledge cutoff | Source |
|---|---|---|
| GPT-6.2 Astra | 2026-05-18 | [OpenAI](https://developers.openai.com/api/docs/models/gpt-6.2-astra) |
| GPT-6.2 Sol | 2026-06-01 | [OpenAI](https://developers.openai.com/api/docs/models/compare?model=gpt-6.2-astra&model=gpt-6.2-sol) |
| Claude Opus 5.5 | 2026-06 | [Anthropic](https://platform.claude.com/docs/en/models/sonnet-5-5/overview) |
| Claude Sonnet 5.5 | 2026-06 | [Anthropic](https://platform.claude.com/docs/en/models/sonnet-5-5/overview) |
| DeepSeek Flash (V4.1 Flash 1017) | 2025-05 | [Baltor's 2026-10-20 snapshot of models.dev](https://status.baltor.ai/models/deepseek-deepseek-flash) (third-party metadata) |

For each model, the script counts tasks with `status == "proved"` in the
five-hour results and divides by the size of each group: 6 for **Recent**
and 94 for **Other**. The grouping uses publication dates, not artifact
upload dates.
