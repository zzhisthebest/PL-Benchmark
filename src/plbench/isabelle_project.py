"""Build and check one Isabelle2025 task in a fresh offline workspace."""

import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


TOKEN = re.compile(r'\(\*|\*\)|"(?:\\.|[^"\\])*"|\\<\w+>|[\w\']+|\S', re.S)
STARTER_COMMANDS = set("""
    theory begin end context locale datatype codatatype typedecl type_synonym
    definition abbreviation fun primrec primcorec inductive coinductive theorem export_code
""".split())
PROOF_START = {"by", "proof", "apply", "using", "unfolding", "supply"}
FORBIDDEN = set("""
    sorry oops axiomatization oracle ML ML_file ML_prf ML_val setup local_setup
    method_setup attribute_setup declaration syntax_declaration parse_translation
    print_translation typed_print_translation simproc_setup code_printing code_abort
    code_reserved code_identifier skip_proofs
""".split())


def tokens(source):
    """Keep quoted HOL text together; ignore Isabelle comments and layout."""
    depth = 0
    for m in TOKEN.finditer(source):
        t = m[0]
        if t == "(*":
            depth += 1
        elif t == "*)" and depth:
            depth -= 1
        elif not depth:
            yield " ".join(t.split()) if t.startswith('"') else t


def starter_commands(code):
    starts = [i for i, t in enumerate(code) if t in STARTER_COMMANDS]
    return [code[a:b] for a, b in zip(starts, starts[1:] + [len(code)])]


def keeps_starter(original, answer):
    code = list(tokens(answer))
    if FORBIDDEN.intersection(code):
        return False
    before = list(tokens(original))
    for command in ("context", "locale", "experiment"):
        if code.count(command) != before.count(command):
            return False
    cursor = 0
    starter = starter_commands(before)
    slots = {name for cmd in starter if cmd[0] == "export_code"
             for name in cmd[1:cmd.index("checking")]}
    for command in starter:
        target = command[0] == "theorem"
        if target:
            command = command[:command.index("sorry")]
        elif command[0] == "definition" and command[1] in slots:
            command = command[:command.index("where") + 1]
        elif command[0] == "type_synonym" and "positive_carrier" in command:
            command = command[:command.index("=") + 1]
        length = len(command)
        for i in range(cursor, len(code) - length + 1):
            if code[i] == command[0] and code[i:i + length] == command:
                cursor = i + length
                if not target or (cursor < len(code) and code[cursor] in PROOF_START):
                    break
        else:
            return False
    return True


class IsabelleProject:
    task = "Task.thy"

    def __init__(self, case):
        self.case = case
        self.card = case / "card.md"
        self.install = Path(os.environ["PLBENCH_ISABELLE"]).resolve()
        self.files = sorted(case.rglob("*.thy")) + [case / "ROOT", self.card]
        self.original = (case / self.task).read_text()

    def populate(self, workspace):
        for path in self.files:
            dest = workspace / path.relative_to(self.case)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
        shutil.copyfile(self.case / self.task, workspace / (self.task + ".orig"))

    def mounts(self, workspace):
        args = [
            "--ro-bind", str(self.install), "/opt/isabelle",
            "--dir", "/tmp/isabelle-home",
            "--setenv", "USER_HOME", "/tmp/isabelle-home",
            "--setenv", "PATH", "/opt/isabelle/bin:/usr/bin:/bin",
        ]
        fixed = [p.relative_to(self.case) for p in self.files if p.name != self.task]
        for path in fixed + [Path(self.task + ".orig")]:
            args += ["--ro-bind", str(workspace / path), f"/workspace/{path}"]
        return args

    def verify(self, source, timeout, isolate, *, preflight=False):
        if not preflight and not keeps_starter(self.original, source):
            print("[ISABELLE CHECK] Changed starter, forbidden command, or unfinished proof.", flush=True)
            return False
        with TemporaryDirectory(prefix="isabelle-grade-") as tmp:
            workspace = Path(tmp)
            self.populate(workspace)
            (workspace / self.task).write_text(source)
            quick = "true" if preflight else "false"
            command = ["isabelle", "build", "-j", "1", "-o", "threads=1",
                       "-o", f"quick_and_dirty={quick}", "-D", "."]
            result = subprocess.run(isolate(workspace, command), timeout=timeout,
                                    capture_output=True, text=True, env={})
            if result.returncode:
                if preflight:
                    raise RuntimeError(result.stdout + result.stderr)
                print((result.stdout + result.stderr)[-2000:], flush=True)
                return False
            return True
