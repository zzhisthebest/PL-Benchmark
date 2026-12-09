# Repair follow-up artifacts

The [initial follow-up](repair-followup-native-2026-12-05) covers 38 GPT-6.2 Sol runs. The [quota rerun](repair-followup-quota-rerun-2026-12-06) covers 10 of those cases and includes the subsequent resume attempts.

Within each benchmark group, the per-case JSON files record the published outcomes. The files under `runner-results/` preserve the original runner results by batch and stage. For cases whose published outcomes were updated after quota recovery, use the original runner results to identify the outcome associated with a candidate from that stage.

Each `traces/<case>/` directory contains the saved `Task.thy` or `Task.v`, the runner and stderr logs, and the Codex CLI trace. These files record what the runner saved, including partial proofs. The runner logs provide the original paths and the order of invocations.

- `previous-*/` holds trace and stderr files preserved when an invocation restarted.
- `resume-after-quota/` holds the candidate, logs and trace for the resumed invocation.
- `run-logs/` and `connection-interrupted/` hold additional retry logs and traces recovered from the launcher's temporary archive.
- `session-checkpoints/` and `interrupted-workspaces/` hold available proof snapshots and Codex session histories. The session histories have account identifiers and encrypted payloads redacted. An interrupted workspace may contain the original starter if the model had yet to change it.
- `batch-logs/` holds batch launcher and preflight logs.
