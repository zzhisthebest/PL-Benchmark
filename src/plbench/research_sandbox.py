"""Stage one read-only Rocq project and check submissions in a fresh sandbox."""

import re
import shutil
from pathlib import Path


DEPENDENCIES_DIR = ".rocq-deps"

PENDING_THEOREM = re.compile(r"(?ms)^([ \t]*(?:Local |Global )?Theorem\s+\w.*?\.[ \t]*$)")
TOKEN = re.compile(r'\(\*|\*\)|"(?:[^"]|"")*"|\.(?=\s|$)|[\w\']+|\S')
PROOF_ESCAPE = re.compile(
    r"\b(?:Admitted|admit|Abort|give_up|Axioms?|Parameters?|Conjectures?)\b"
    r"|\bAdmit\s+Obligations?\b"
    r"|\bUnset\s+(?:Guard|Positivity|Universe)\s+Checking\b"
    r"|\b(?:Type\s+in\s+Type|bypass_check)\b"
)


def command_spans(source):
    """Vernacular commands and source offsets; ignore nested comments."""
    depth = 0
    command = []
    for match in TOKEN.finditer(source):
        token = match[0]
        if token == "(*":
            depth += 1
        elif token == "*)" and depth:
            depth -= 1
        elif not depth:
            if not command:
                start = match.start()
            command.append(token)
            if token == "." and (match.end() == len(source) or source[match.end()].isspace()):
                yield start, tuple(command)
                command = []
    if command:
        yield start, tuple(command)


def commands(source):
    return (cmd for _, cmd in command_spans(source))


def is_import(command):
    return (command[0] in {"Require", "Import", "Export"}
            or (command[0] == "From" and "Require" in command))


def keeps_starter(original, submission):
    """Keep non-import starter commands in order."""
    starter = (cmd for cmd in commands(original) if not is_import(cmd))
    expected = next(starter, None)
    for command in commands(submission):
        if command == expected:
            expected = next(starter, None)
        elif PROOF_ESCAPE.search(" ".join(word for word in command if not word.startswith('"'))):
            return False
    return expected is None


class ResearchProject:
    def __init__(self, benchmark):
        self.input_dir = benchmark / "input"
        self.card = benchmark / "card.md"
        self.files = sorted(p.relative_to(self.input_dir) for p in self.input_dir.rglob("*.v"))
        self.has_target_checker = Path("CheckTargets.v") in self.files
        self.files.extend(map(Path, ("_CoqProject", "Makefile")))
        self.dependencies = self.input_dir / DEPENDENCIES_DIR
        if not (self.input_dir / "Makefile").is_file():
            raise SystemExit(f"Missing Makefile in {self.input_dir}")

    def populate(self, workspace):
        # Copy sources, not stale build products from a previous local `make`.
        for path in self.files:
            destination = workspace / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.input_dir / path, destination)
        shutil.copyfile(self.input_dir / "Task.v", workspace / "Task.v.orig")
        shutil.copyfile(self.card, workspace / "card.md")
        if self.dependencies.is_dir():
            shutil.copytree(self.dependencies, workspace / DEPENDENCIES_DIR)

    def mounts(self, workspace):
        args = []
        for path in self.files:
            if path != Path("Task.v"):
                args += ["--ro-bind", str(workspace / path), f"/workspace/{path}"]
        args += ["--ro-bind", str(workspace / "Task.v.orig"), "/workspace/Task.v.orig",
                 "--ro-bind", str(workspace / "card.md"), "/workspace/card.md",
                 "--unsetenv", "ROCQPATH"]
        if self.dependencies.is_dir():
            deps_copy = workspace / DEPENDENCIES_DIR
            args += ["--ro-bind", str(deps_copy), f"/workspace/{DEPENDENCIES_DIR}"]
        return args

    def starter_probe(self):
        source = (self.input_dir / "Task.v").read_text()
        probe, count = PENDING_THEOREM.subn(r"\1\nAbort.", source)
        if not count and not (self.has_target_checker and not list(commands(source))):
            raise ValueError(f"No target theorem in {self.input_dir / 'Task.v'}")
        return probe
