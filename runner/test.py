#!/usr/bin/env python3
"""Claude Code runner for the published Rocq cases (Linux)."""

import argparse
import atexit
import fcntl
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import tempfile
import time
from pathlib import Path
from research_sandbox import ResearchProject, keeps_starter
from research_axioms import AxiomPolicy, PLUGIN

ROOT = Path(__file__).resolve().parents[1]
CLAUDE_BINARY = Path(os.environ["PLBENCH_CLAUDE"])
ROCQ_ROOT = Path(os.environ["PLBENCH_ROCQ"])
SANDBOX = os.environ.get("PLBENCH_SANDBOX", "bwrap")
OUTPUT_ROOT = ROOT / "benchmarkResults"
WORKSPACE_ROOT = OUTPUT_ROOT / ".workspaces"
_ACTIVE_WORKSPACES = set()
_RESEARCH_PROJECTS = {}

def _save_trace(trace_dir, problem, raw_stdout):
    trace_dir.mkdir(parents=True, exist_ok=True)
    with (trace_dir / f"{problem}.jsonl").open("a") as stream:
        stream.write(raw_stdout)
        if raw_stdout and not raw_stdout.endswith("\n"):
            stream.write("\n")

def trace_events(lines):
    for line in lines:
        try:
            yield json.loads(line)
        except json.JSONDecodeError:
            continue

def _session_id(raw_stdout):
    for event in trace_events(raw_stdout.splitlines()):
        if event.get("session_id"):
            return event.get("session_id")
    return None

def _parse_result(raw_stdout):
    responses = {}
    for event in trace_events(reversed(raw_stdout.splitlines())):
        if event.get("type") == "result":
            return _usage_metrics(event.get("usage", {}))
        if event.get("type") == "assistant":
            message = event.get("message", {})
            if message.get("id") and message.get("usage"):
                # Several content blocks can repeat the same response's usage.
                responses.setdefault(message["id"], message["usage"])
    if not responses:
        return _empty_metrics()
    # On timeout, count reported responses; an unfinished request may be missing.
    metrics = [_usage_metrics(usage) for usage in responses.values()]
    return {key: sum(item[key] for item in metrics) for key in metrics[0]}

def _usage_metrics(usage):
    cached = usage.get("cache_read_input_tokens", 0)
    created = usage.get("cache_creation_input_tokens", 0)
    inputs = usage.get("input_tokens", 0) + cached + created
    return token_metrics(inputs, cached, usage.get("output_tokens", 0), created)

def token_metrics(inputs, cached, outputs, created=0):
    return {
        "input_tokens": inputs,
        "cached_input_tokens": cached,
        "cache_creation_input_tokens": created,
        "output_tokens": outputs,
        "total_tokens": inputs + outputs,
    }

def _empty_metrics():
    return dict.fromkeys(("input_tokens", "cached_input_tokens",
                         "cache_creation_input_tokens", "output_tokens", "total_tokens"))

def load_results(results_file):
    if not results_file.exists():
        return {}
    return json.loads(results_file.read_text())

def save_results(results, results_file):
    # Parallel cases merge under one lock; readers see only complete JSON.
    results_file.parent.mkdir(parents=True, exist_ok=True)
    with results_file.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        merged = load_results(results_file)
        merged.update(results)
        with tempfile.NamedTemporaryFile(mode="w", dir=results_file.parent,
                                         delete=False) as stream:
            json.dump(dict(sorted(merged.items())), stream, indent=2)
            stream.write("\n")
        os.replace(stream.name, results_file)

def private_agent_home(workspace):
    return workspace.parent / f".{workspace.name}.agent-home"

def cleanup_workspace(workspace):
    _RESEARCH_PROJECTS.pop(workspace, None)
    shutil.rmtree(private_agent_home(workspace), ignore_errors=True)
    shutil.rmtree(workspace, ignore_errors=True)
    _ACTIVE_WORKSPACES.discard(workspace)

def cleanup_active_workspaces():
    for workspace in list(_ACTIVE_WORKSPACES):
        cleanup_workspace(workspace)

def terminate_with_cleanup(signum, _frame):
    raise SystemExit(128 + signum)

def install_cleanup_handlers():
    atexit.register(cleanup_active_workspaces)
    signal.signal(signal.SIGTERM, terminate_with_cleanup)
    signal.signal(signal.SIGHUP, terminate_with_cleanup)

def bwrap_command(mounts, masked, env, offline):
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError("bubblewrap (bwrap) is required for isolated runs")
    args = [bwrap, "--die-with-parent", "--new-session", "--unshare-pid",
            "--unshare-ipc", "--unshare-uts", "--unshare-cgroup"]
    for directory in ("/usr", "/etc", "/bin", "/lib", "/lib64", "/sbin"):
        if Path(directory).exists():
            args += ["--ro-bind", directory, directory]
    if offline:
        args += ["--unshare-net"]
    args += ["--tmpfs", "/tmp", "--tmpfs", "/mnt"]
    for source, target, readonly in mounts:
        args += ["--ro-bind" if readonly else "--bind", str(source), str(target)]
    for directory in masked:
        args += ["--tmpfs", str(directory)]
    for name, value in env.items():
        args += ["--setenv", name, value]
    return args + ["--proc", "/proc", "--dev", "/dev", "--chdir", "/workspace"]

def docker_command(name, mounts, masked, env, offline, interactive):
    args = ["docker", "run", "--rm", "--pull=never", "--name", name,
            "--user", f"{os.getuid()}:{os.getgid()}", "--workdir", "/workspace",
            "--read-only", "--tmpfs", "/tmp:rw,nosuid,nodev,exec,mode=1777",
            "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            "--network", "none" if offline else "bridge", "--log-driver", "none"]
    if interactive:
        args += ["--interactive"]
    for source, target, readonly in mounts:
        args += ["--mount", f"type=bind,source={source},target={target}" + (",readonly" if readonly else "")]
    for directory in masked:
        args += ["--tmpfs", f"{directory}:ro"]
    for key, value in env.items():
        args += ["--env", f"{key}={value}"]
    return args + [os.environ["PLBENCH_DOCKER_IMAGE"]]

def run_isolated(workspace, command, *, offline=False, mounts=(), env=None,
                 input=None, auth_token=None, **kwargs):
    """Give each invocation its own workspace and mount only its inputs and tools."""
    if auth_token:
        # Claude reads the token from a pipe so neither prompt tools nor their
        # subprocesses inherit it as an environment variable or a file.
        if "\n" in auth_token or "\r" in auth_token:
            raise ValueError("The Claude subscription token must fit on one line")
        input = auth_token + "\n" + input
        command = ["/bin/bash", "-c", 'IFS= read -r token || exit 1\n'
                   'exec 3< <(printf "%s\\n" "$token")\nunset token\n'
                   'export CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR=3\nexec "$@"',
                   "plbench-claude", *command]
    project = _RESEARCH_PROJECTS[workspace]
    bindings = [(workspace, "/workspace", False), (ROCQ_ROOT, ROCQ_ROOT, True)]
    if project:
        bindings.extend((workspace / path, Path("/workspace") / path, True)
                        for path in project.read_only_paths())
    bindings.extend(mounts)
    masked = []
    if os.environ.get("PLBENCH_ROCQ_DEPS"):
        # Build-time packages enter the case only through its staged .rocq-deps.
        contributed = ROCQ_ROOT / "lib/coq/user-contrib"
        build_paths = [contributed / name for name in ("Autosubst", "OLlibs", "RecordUpdate", "TLC")]
        build_paths.append(ROCQ_ROOT / ".opam-switch")
        masked = [path for path in build_paths if path.is_dir()]
    settings = {"PATH": f"{ROCQ_ROOT}/bin:/usr/bin:/bin", "HOME": "/tmp"} | (env or {})
    if SANDBOX == "bwrap":
        args = bwrap_command(bindings, masked, settings, offline)
        return subprocess.run(args + command, input=input, env={}, **kwargs)
    if SANDBOX != "docker":
        raise ValueError(f"Unknown sandbox: {SANDBOX}")

    name = f"plbench-{workspace.name}"
    args = docker_command(name, bindings, masked, settings, offline, input is not None)
    try:
        return subprocess.run(args + command, input=input, **kwargs)
    except BaseException:
        # Killing the attached Docker CLI does not stop the container itself.
        subprocess.run(["docker", "rm", "-f", name], stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, timeout=15, check=False)
        raise

def new_workspace(problem):
    WORKSPACE_ROOT.mkdir(parents=True, exist_ok=True)
    workspace = Path(tempfile.mkdtemp(prefix=f"{problem}.", dir=WORKSPACE_ROOT))
    _ACTIVE_WORKSPACES.add(workspace)
    return workspace

def prepare_workspace(benchmark, problem):
    """Copy exactly one problem into a private disposable workspace."""
    workspace = new_workspace(problem)
    try:
        project = ResearchProject(benchmark.resolve())
        _RESEARCH_PROJECTS[workspace] = project
        project.populate(workspace)
    except BaseException:
        cleanup_workspace(workspace)
        raise
    return workspace

def verify_isolation(workspace):
    """Fail closed if the private namespace exposes repository data."""
    probe = run_isolated(workspace, [
        "/bin/bash", "-c",
        "test -f /workspace/Task.v && "
        "test -f /workspace/card.md && "
        "test ! -w /workspace/Task.v.orig && "
        "test ! -w /workspace/card.md && "
        f"test ! -e {shlex.quote(str(ROOT))} && "
        f"test ! -e {shlex.quote(str(WORKSPACE_ROOT))} && "
        f"test ! -e {shlex.quote(str(Path.home() / '.claude'))} && "
        f"test ! -e {shlex.quote(str(Path.home() / '.codex'))} && "
        "touch /workspace/.isolation-write-test"
    ], offline=True, capture_output=True, text=True, timeout=30)
    if probe.returncode:
        raise SystemExit(f"Sandbox preflight: {SANDBOX} isolation check failed\n{probe.stderr}")
    (workspace / ".isolation-write-test").unlink()

class ClaudeHarness:
    binary_mount = (CLAUDE_BINARY, "/mnt/claude", True)
    home = "/mnt/claude-home"

    @staticmethod
    def prepare(workspace):
        private_agent_home(workspace).mkdir(mode=0o700)

    def run(self, workspace, command, card, timeout, token):
        return run_isolated(
            workspace, command, input=card, capture_output=True, text=True, timeout=timeout,
            mounts=(self.binary_mount, (private_agent_home(workspace), self.home, False)),
            env={"HOME": self.home, "CLAUDE_CONFIG_DIR": self.home, "DISABLE_AUTOUPDATER": "1",
                 "CLAUDE_CODE_SUBPROCESS_ENV_SCRUB": "0",
                 "CLAUDE_CODE_EFFORT_LEVEL": os.environ["CLAUDE_CODE_EFFORT_LEVEL"]},
            auth_token=token,
        )

    @staticmethod
    def command(session_id):
        mcp_config = '{"mcpServers":{}}'
        command = [
            "/mnt/claude", "--model", os.environ["PLBENCH_MODEL"], "-p", "--output-format", "stream-json", "--verbose",
            "--dangerously-skip-permissions", "--setting-sources", "",
            "--strict-mcp-config", "--mcp-config", mcp_config,
            "--disable-slash-commands",
            "--disallowedTools", "WebSearch,WebFetch",
        ]
        if session_id:
            command += ["--resume", session_id]
        return command

    @staticmethod
    def read_result(stdout):
        return _parse_result(stdout), _session_id(stdout)


CLAUDE = ClaudeHarness()


def claude_auth(deadline):
    token = os.environ.get("CLAUDE_CODE_OAUTH_TOKEN")
    if token:
        return token, float("inf")
    if os.environ.get("PLBENCH_USE_CLAUDE_LOGIN") != "1":
        raise SystemExit("Set CLAUDE_CODE_OAUTH_TOKEN or select the stored Claude login.")

    config = os.environ.get("CLAUDE_SECURESTORAGE_CONFIG_DIR", os.environ.get("CLAUDE_CONFIG_DIR"))
    credentials = (Path(config) if config else Path.home() / ".claude") / ".credentials.json"

    def read_login():
        try:
            oauth = json.loads(credentials.read_text())["claudeAiOauth"]
            return oauth["accessToken"], oauth["expiresAt"] / 1000 - time.time()
        except (OSError, KeyError, TypeError, ValueError):
            raise SystemExit("The stored Claude subscription login is unavailable.") from None

    with (WORKSPACE_ROOT / ".claude-auth-refresh.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        token, lifetime = read_login()
        if lifetime <= 120 and time.monotonic() < deadline:
            # Let the native CLI renew its login. Only the access token enters a case sandbox.
            env = {key: os.environ[key] for key in ("HOME", "PATH", "CLAUDE_CONFIG_DIR",
                   "CLAUDE_SECURESTORAGE_CONFIG_DIR") if key in os.environ}
            try:
                subprocess.run([
                    str(CLAUDE_BINARY), "--setting-sources", "", "--strict-mcp-config", "--mcp-config",
                    '{"mcpServers":{}}', "--disable-slash-commands", "--tools", "",
                    "--no-session-persistence", "--model", "claude-haiku-5-5", "--effort", "low",
                    "-p", "Reply with OK.",
                ], cwd="/tmp", env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                   timeout=min(45, max(1, deadline - time.monotonic())), check=False)
            except subprocess.TimeoutExpired:
                pass
            token, lifetime = read_login()
        if not token or lifetime <= 60:
            raise SystemExit("Claude Code could not renew the stored subscription login.")
        return token, lifetime - 60


def run_agent(problem, workspace, timeout, trace_dir, session_id=None,
              harness=CLAUDE):
    """Run one agent invocation with the card as its only input text."""
    card = (workspace / "card.md").read_text()
    command = harness.command(session_id)
    start = time.monotonic()
    token, auth_window = claude_auth(start + timeout)
    remaining = timeout - (time.monotonic() - start)
    if remaining <= 0:
        return {"exit": "timeout", "returncode": None, "elapsed": time.monotonic() - start,
                "metrics": _empty_metrics(), "session_id": session_id}
    try:
        process = harness.run(workspace, command, card, min(remaining, auth_window), token)
        stdout, stderr = process.stdout, process.stderr
        exit_status, returncode = "ok", process.returncode
    except subprocess.TimeoutExpired as exc:
        stdout, stderr = exc.stdout or b"", exc.stderr or b""
        if isinstance(stdout, bytes):
            stdout = stdout.decode(errors="replace")
        if isinstance(stderr, bytes):
            stderr = stderr.decode(errors="replace")
        exit_status, returncode = ("reauth" if auth_window < remaining else "timeout"), None
    stdout, stderr = (s.replace(token, "[REDACTED]") for s in (stdout, stderr))
    _save_trace(trace_dir, problem, stdout)
    with (trace_dir / f"{problem}.stderr.log").open("a") as stream:
        stream.write(stderr)
    metrics, next_session = harness.read_result(stdout)
    return {
        "exit": exit_status, "returncode": returncode,
        "elapsed": time.monotonic() - start, "metrics": metrics,
        "session_id": next_session or session_id,
    }

def run_until_done(problem, workspace, timeout, trace_dir, harness=CLAUDE):
    """Resume one private session until verified success or the shared deadline."""
    start = time.monotonic()
    deadline = start + timeout
    original = (workspace / "Task.v.orig").read_bytes()
    session_id = None
    metrics = _empty_metrics()
    raw = {"exit": "timeout", "returncode": None}
    compiled = False
    turns = 0
    trace_dir.mkdir(parents=True, exist_ok=True)
    for suffix in ("jsonl", "stderr.log"):
        (trace_dir / f"{problem}.{suffix}").write_text("")
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raw["exit"] = "timeout"
            break
        raw = run_agent(
            problem, workspace, remaining, trace_dir,
            session_id=session_id,
            harness=harness,
        )
        turns += 1
        session_id = raw["session_id"] or session_id
        # Each CLI invocation reports the usage of that invocation.
        for key, value in raw["metrics"].items():
            if value is not None:
                metrics[key] = (metrics[key] or 0) + value
        if (workspace / "Task.v.orig").read_bytes() != original:
            break
        remaining = deadline - time.monotonic()
        if raw["exit"] == "timeout" or remaining <= 0:
            raw["exit"] = "timeout"
            break
        compiled = check(workspace, timeout=min(300, remaining))
        if compiled:
            raw.update(exit="ok", returncode=0)
            break
        if (raw["returncode"] == 0 or raw["exit"] == "reauth") and not session_id:
            # Never silently replace an existing conversation with a fresh one.
            raw["returncode"] = 1
            print(f"[ERROR] {problem}: no session ID to resume", flush=True)
            break
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raw["exit"] = "timeout"
            break
        print(
            f"[CONTINUE] {problem}: turn {turns + 1}, "
            f"{int(remaining)}s remaining; preserving proof and session",
            flush=True,
        )
        if raw["returncode"] != 0:
            time.sleep(min(1, remaining))
    elapsed = time.monotonic() - start
    if raw["exit"] == "timeout" and (workspace / "Task.v.orig").read_bytes() == original:
        # Stop model work at the deadline, but still grade what it saved.
        print(f"[VERIFY] {problem}: checking the saved proof after timeout", flush=True)
        compiled = check(workspace)
        if compiled:
            raw.update(exit="ok", returncode=0)
    return {**raw, "elapsed": elapsed,
            "metrics": metrics, "compiled": compiled, "turns": turns}

def compile_research(project, source, timeout=300, *, preflight=False):
    """Build from trusted inputs and only the submitted Task.v."""
    workspace = new_workspace("research-check")
    _RESEARCH_PROJECTS[workspace] = project
    try:
        project.populate(workspace)
        (workspace / "Task.v").write_text(source)
        if preflight and project.has_target_checker:
            # A starter need not yet export the names required for submission.
            config = workspace / "_CoqProject"
            config.write_text("".join(
                line for line in config.read_text().splitlines(keepends=True)
                if line.strip() not in {"CheckTargets.v", "./CheckTargets.v"}
            ))
        policy = getattr(project, "axiom_policy", None)
        checker_mounts = ()
        checker_env = {}
        if policy and not preflight:
            nonce = policy.nonce()
            (workspace / "Task.v").write_text(policy.instrument(source, nonce))
            checker_mounts = ((PLUGIN, "/checker", True),)
            checker_env = {"OCAMLPATH": "/checker"}
        built = run_isolated(
            workspace, ["make", "-s"], offline=True, mounts=checker_mounts, env=checker_env,
            capture_output=True, text=True, timeout=timeout,
        )
        if policy and not built.returncode:
            if preflight:
                policy.read_starter(project, workspace)
            else:
                violations = policy.verdict(built.stdout, nonce)
                if violations:
                    print("[AXIOM CHECK] " + "; ".join(violations), flush=True)
                    built.returncode = 1
        return built
    finally:
        cleanup_workspace(workspace)

def check(workspace, timeout=300):
    """Return whether Task.v compiles inside the isolated namespace."""
    task = workspace / "Task.v"
    if task.is_symlink() or not task.is_file():
        return False
    project = _RESEARCH_PROJECTS.get(workspace)
    try:
        submission = task.read_text()
        original = (project.input_dir / "Task.v").read_text()
        return (keeps_starter(original, submission)
                and compile_research(project, submission, timeout).returncode == 0)
    except subprocess.TimeoutExpired:
        return False
    return r.returncode == 0

def resolve_case(root, requested):
    for case in root.glob("*__*/card.md"):
        name = case.parent.name
        if requested in (name, name[:3]):
            return case.parent, name
    raise ValueError(f"Unknown benchmark case: {requested}")

def check_sandbox(workspace, timeout):
    verify_isolation(workspace)
    project = _RESEARCH_PROJECTS.get(workspace)
    if project:
        try:
            build = compile_research(project, project.starter_probe(), timeout, preflight=True)
        except subprocess.TimeoutExpired:
            raise SystemExit("Sandbox preflight: Rocq build timed out") from None
        if build.returncode:
            raise SystemExit(f"Sandbox preflight: Rocq build failed\n{build.stdout}{build.stderr}")

def argument_parser():
    parser = argparse.ArgumentParser(description="Run a Rocq benchmark case")
    parser.add_argument(
        "--benchmark", required=True,
        help="Case ID (001–100) or full name",
    )
    parser.add_argument("--tag", help="Tag for results/proofs")
    parser.add_argument("--check-sandbox", action="store_true",
                        help="Check isolation and research inputs without calling the model")
    parser.add_argument("--timeout", type=int, default=1800)
    parser.add_argument("--output-root", type=Path, default=OUTPUT_ROOT)
    parser.add_argument("--benchmark-root", type=Path, default=ROOT / "cases",
                        help="Input directory; defaults to the standard benchmark collection")
    return parser


def main(parser, args, harness=CLAUDE):
    install_cleanup_handlers()

    try:
        benchmark, args.benchmark = resolve_case(args.benchmark_root, args.benchmark)
    except ValueError as error:
        parser.error(str(error))
    def prepare():
        workspace = prepare_workspace(benchmark, args.benchmark)
        project = _RESEARCH_PROJECTS[workspace]
        project.axiom_policy = AxiomPolicy(project)
        if not (PLUGIN / "plbench_axioms/check_axioms.cmxs").is_file():
            raise SystemExit("Build runner/axiom_checker with make before this run.")
        return workspace

    if args.check_sandbox:
        workspace = prepare()
        try:
            check_sandbox(workspace, min(300, args.timeout))
            cli = run_isolated(workspace, ["/mnt/claude", "--version"], offline=True,
                               mounts=(harness.binary_mount,), capture_output=True,
                               text=True, timeout=30)
            if cli.returncode:
                raise SystemExit(f"Sandbox preflight: Claude Code could not start\n{cli.stderr}")
            print(f"[OK] {args.benchmark}: sandbox preflight passed")
        finally:
            cleanup_workspace(workspace)
        return
    if not args.tag:
        parser.error("--tag is required for model runs")
    result_dir = args.output_root / args.benchmark
    results_file = args.output_root / f"results_{args.tag}.json"
    proof_dir = result_dir / f"proofs_{args.tag}"
    trace_dir = result_dir / f"traces_{args.tag}"

    previous = load_results(results_file).get(args.benchmark)
    if previous is None:
        previous = load_results(result_dir / results_file.name).get(args.benchmark)
        if previous is not None:
            save_results({args.benchmark: previous}, results_file)
    if previous is not None and previous.get("status") != "agent_error":
        print(
            f"[SKIP] {args.benchmark}: {previous.get('status', 'completed')}",
            flush=True,
        )
        return

    result_dir.mkdir(parents=True, exist_ok=True)
    proof_dir.mkdir(parents=True, exist_ok=True)
    trace_dir.mkdir(parents=True, exist_ok=True)

    print(f"Case:    {args.benchmark}")
    print(f"Results: {results_file}")
    print(f"Proofs:  {proof_dir}/")
    print(f"Traces:  {trace_dir}/")

    workspace = prepare()
    task_file = workspace / "Task.v"
    original = (workspace / "Task.v.orig").read_bytes()
    print(f"Isolated workspace: {workspace}")
    try:
        check_sandbox(workspace, min(300, args.timeout))
        harness.prepare(workspace)
        raw = run_until_done(
            args.benchmark, workspace, args.timeout, trace_dir,
            harness=harness,
        )
        proof_path = proof_dir / "Task.v"
        if not task_file.is_symlink() and task_file.is_file():
            shutil.copy2(task_file, proof_path)
        compiled = raw["compiled"]
        orig_untouched = (workspace / "Task.v.orig").read_bytes() == original

        if raw["exit"] == "timeout":
            status = "timeout"
        elif raw["returncode"] != 0:
            status = "agent_error"
        elif not orig_untouched:
            status = "invalid_modified_orig"
        else:
            status = "proved" if compiled else "failed"

        result = {
            "status": status,
            "time_s": int(raw["elapsed"]),
            "turns": raw["turns"],
            **raw["metrics"],
        }
        save_results({args.benchmark: result}, results_file)
        print(
            f"[DONE] {args.benchmark}: {status} "
            f"({int(raw['elapsed'])}s)",
            flush=True,
        )
    finally:
        cleanup_workspace(workspace)


if __name__ == "__main__":
    parser = argument_parser()
    main(parser, parser.parse_args())
