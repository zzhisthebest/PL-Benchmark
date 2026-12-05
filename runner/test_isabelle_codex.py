#!/usr/bin/env python3
"""Use the shared benchmark loop with Codex 0.171.0 for Rocq or Isabelle."""

import json
import os
from pathlib import Path
import shutil
import subprocess

import test as runner


class CodexHarness:
    state_path = Path.home() / ".codex"

    def __init__(self, model, effort):
        self.install = Path(os.environ.get("PLBENCH_CODEX", "/data0/zzh/tools/codex/0.171.0")).resolve()
        self.binary = self.install / "bin/codex"
        self.model = model
        self.effort = effort

    def prepare(self, workspace):
        version = subprocess.check_output([self.binary, "--version"], text=True).strip()
        if version != "codex-cli 0.171.0":
            raise SystemExit("Install Codex CLI 0.171.0 and set PLBENCH_CODEX to its directory.")
        state = runner.private_agent_home(workspace)
        auth = Path(os.environ.get("CODEX_HOME", self.state_path)) / "auth.json"
        if not auth.is_file():
            raise SystemExit("Sign into Codex with ChatGPT first.")
        state.mkdir(mode=0o700)
        shutil.copyfile(auth, state / "auth.json")
        (state / "auth.json").chmod(0o600)

    @staticmethod
    def environment():
        keys = ("HOME", "USER", "LOGNAME", "LANG", "HTTPS_PROXY", "HTTP_PROXY",
                "ALL_PROXY", "NO_PROXY", "https_proxy", "http_proxy", "all_proxy", "no_proxy")
        return {key: os.environ[key] for key in keys if key in os.environ}

    def sandbox_args(self, workspace):
        mount = str(self.state_path)
        return [
            "--ro-bind", str(self.install), str(self.install),
            "--dir", mount, "--bind", str(runner.private_agent_home(workspace)), mount,
        ]

    def command(self, session_id):
        command = [
            str(self.binary), "exec", "--json", "--skip-git-repo-check",
            "--ignore-user-config", "--ignore-rules", "--model", self.model,
            "-c", f"model_reasoning_effort={json.dumps(self.effort)}",
            "-c", 'forced_login_method="chatgpt"',
            "-c", 'web_search="disabled"',
            "-c", 'default_permissions="benchmark"',
            "-c", 'permissions.benchmark.extends=":workspace"',
            "-c", 'permissions.benchmark.filesystem={":root"="read",'
                  + json.dumps(str(self.state_path)) + '="deny"}',
            "-c", "permissions.benchmark.network.enabled=false",
            "-c", 'approval_policy="never"',
        ]
        if session_id:
            command += ["resume", session_id]
        return command + ["-"]

    @staticmethod
    def read_result(stdout):
        metrics = runner._empty_metrics()
        session_id = None
        for event in runner.trace_events(stdout.splitlines()):
            if (event.get("type") == "turn.failed"
                    and event.get("error", {}).get("message") == "workspace routing discovery failed"):
                raise runner.AgentConnectionError(
                    "Codex could not reach ChatGPT. Check HTTPS_PROXY, then rerun.")
            if event.get("type") == "thread.started":
                session_id = event["thread_id"]
            if event.get("type") == "turn.completed":
                usage = event["usage"]
                metrics = runner.token_metrics(
                    usage["input_tokens"], usage["cached_input_tokens"], usage["output_tokens"])
        return metrics, session_id


if __name__ == "__main__":
    parser = runner.argument_parser()
    parser.description = __doc__
    parser.set_defaults(benchmark_root=runner.ROOT / "isabelle/cases")
    parser.add_argument("--model", default="gpt-6.2-sol")
    parser.add_argument("--reasoning-effort", default="high")
    args = parser.parse_args()
    runner.main(parser, args, CodexHarness(args.model, args.reasoning_effort))
