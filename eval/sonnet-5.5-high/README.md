# Claude Sonnet 5.5 at high effort

Claude Code 2.1.308 ran `claude-sonnet-5-5` on all 100 Rocq cases with high effort, up to 10 concurrent cases, and a limit of 18,000 seconds (five hours) per case. The run used Rocq 9.1.0 and Docker in a tmux session. It finished on 2026-12-03 at 23:04:26 UTC.

| Outcome | Cases | Share |
| --- | ---: | ---: |
| Proof passed offline verification | 86 | 86% |
| Reached the time limit | 14 | 14% |
| Total | 100 | 100% |

The timed-out cases were 004, 019, 021, 033, 034, 035, 041, 049, 051, 052, 067, 068, 075 and 094. After a subscription quota pause, the run retried cases 067, 068, 075, 080 and 081 along with the remaining cases. The result file records each case's final attempt. Cases 080 and 081 passed verification on the retry.

## Files

- [results.json](results.json) records the status, elapsed time, turns and token counts by case.
- [cases/](cases/) groups the final `Task.v`, losslessly compressed `trace.jsonl.gz`, Claude Code `stderr.log`, benchmark `runner.log` and Rocq `preflight.log` by case. A `Task.v` from a timed-out case is the last saved version.
- [tmux-run.log](tmux-run.log) records the batch timeline and resumptions.
- [diagnostics/](diagnostics/) contains the initial sandbox startup logs and the successful Sonnet environment preflight.

The branch includes the launcher and dependency rebuild used to set up Rocq 9.1.0, including verification of the rebuilt versions of the supplied libraries. See [the runner setup instructions](../../README.md#run-claude-code-on-linux).
