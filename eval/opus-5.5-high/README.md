# Claude Opus 5.5 at high effort

Claude Code 2.1.308 ran `claude-opus-5-5` on all 100 Rocq cases with high effort, up to 10 concurrent cases, and a limit of 18,000 seconds (five hours) per case. The run used Rocq 9.1.0 and Docker in a tmux session. It finished on 2026-12-06 at 02:17:37 UTC.

| Outcome | Cases | Share |
| --- | ---: | ---: |
| Proof passed offline verification | 93 | 93% |
| Reached the time limit | 7 | 7% |
| Total | 100 | 100% |

The timed-out cases were 004, 019, 021, 041, 049, 051 and 075.

## Files

- [results.json](results.json) records the status, elapsed time, turns and token counts by case.
- [cases/](cases/) groups the final `Task.v`, losslessly compressed `trace.jsonl.gz`, Claude Code `stderr.log` and benchmark `runner.log` by case. A `Task.v` from a timed-out case is the last saved version.
- [tmux-run.log](tmux-run.log) records the model availability check and the batch timeline.
- [diagnostics/opus-preflight.log](diagnostics/opus-preflight.log) records the Opus environment preflight.

This evaluation used the same case inputs, Rocq environment and verification procedure as the [Sonnet 5.5 evaluation](../sonnet-5.5-high/). See [the runner setup instructions](../../README.md#run-claude-code-on-linux).
