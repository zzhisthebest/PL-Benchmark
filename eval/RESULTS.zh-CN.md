# PL Benchmark 四分支结果汇总

## Rocq 主实验

五组配置都评测相同的 100 道题，推理强度为 high，每题限时 5 小时。按题目 ID 对齐[主实验逐题记录](main-experiment)后，以最终状态为 proved 计为通过。耗时中位数只取各自通过的题，各行对应的题集有所不同。

| 模型与运行工具 | 一轮内通过 | 限时内通过 | 超时 | 通过题耗时中位数（秒） |
| --- | ---: | ---: | ---: | ---: |
| GPT-6.2 Astra + Codex | 93 | 99 | 1 | 728 |
| GPT-6.2 Sol + Codex | 88 | 97 | 3 | 806 |
| Claude Opus 5.5 + Claude Code | 82 | 93 | 7 | 1712 |
| Claude Sonnet 5.5 + Claude Code | 73 | 86 | 14 | 1418 |
| DeepSeek Flash + Claude Code | 37 | 55 | 45 | 4497 |

五组都通过了 53 题，至少一组通过了 99 题。唯一全组超时的是 **051，RoDOT pure methods 的 call-swapping guarantee**。Astra 单独覆盖了这 99 题。与 Sol 逐题比较，Astra 多解出了 049（System F 的 typability reduction）与 068（RoDOT 的 side-effect freedom）。

Opus 覆盖了 Sonnet 通过的全部题目，并多通过 7 题（033、034、035、052、067、068、094）。DeepSeek 从一轮通过 37 题增至限时内通过 55 题，后续轮次多解出 18 题，是五组中增量最大的配置。这些差值描述本次模型与运行工具的组合表现。每题只有一条最终计分记录，无法据此估计重复运行的波动。

## GPT-6.2 Sol 的证明助手与绑定编码实验

按实验条件和完整题名，将[初始快照](side-experiments)的 pending 项与两批补测记录对齐。12 月 5 日的 38 个条目覆盖了全部空缺，12 月 6 日的 10 条按同一键取较晚记录，每题每种条件只计一次。

| 条件 | 初始通过 | 补测通过 / 待补 | 最终通过 | 最终超时 |
| --- | ---: | ---: | ---: | ---: |
| Rocq | 97 | 0 / 0 | 97 / 100 | 3 |
| Lean 4 | 96 | 0 / 0 | 96 / 100 | 4 |
| Isabelle/HOL | 81 | 3 / 15 | 84 / 100 | 16 |
| Locally nameless | 20 | 0 / 0 | 20 / 20 | 0 |
| de Bruijn | 19 | 0 / 0 | 19 / 20 | 1 |
| Named | 12 | 7 / 8 | 19 / 20 | 1 |
| Nominal | 16 | 3 / 3 | 19 / 20 | 1 |
| HOAS | 8 | 0 / 12 | 8 / 20 | 12 |

在 100 题的证明助手实验中，Rocq 与 Lean 4 相差 1 题，Isabelle 比 Rocq 少通过 13 题。在同一组 20 题的 Rocq 编码实验中，Named 补测后与 de Bruijn、Nominal 同为 19/20。HOAS 的 12 个空缺全部以超时收尾，与其余四种编码相差 11 至 12 题。这个结果限于当前题目、形式化方式和 Sol 配置。

## 数据来源与计数口径

| 远端分支 | 提交 | 本分支保留的结果 |
| --- | --- | --- |
| main | 92bead3 | eval/main-experiment 与 eval/side-experiments |
| gpt6.2-sol-high | 60455b8 | experiment-results 下的两批逐题补测；eval 与 main 相同 |
| eval/opus-5.5-high | f464547 | eval/opus-5.5-high 下的结果、证明与运行记录 |
| eval/sonnet-5.5-high | d571806 | eval/sonnet-5.5-high 下的结果、证明与运行记录；Opus 分支也包含同一目录 |

两份 Claude 归档的 results.json 均与主实验对应 JSON 的逐题内容相同。Rocq 的 Sol 主实验与证明助手表中的 Rocq 行表示同一配置。DeepSeek 沿用主实验发布口径（31 条原始结果与 69 条重跑结果），Sonnet 沿用订阅暂停后归档的最终尝试。以上分析使用仓库记录的状态，未重新运行证明检查器。
