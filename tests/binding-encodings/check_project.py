"""Typecheck an unsolved case and optionally compile a separate binding test.

Extra arguments after the test allow specific, already supplied assumptions.
"""
from pathlib import Path
import re
from shutil import copytree, copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

case = Path(sys.argv[1]).resolve()
with TemporaryDirectory(prefix="binding-check-") as tmp:
    project = Path(tmp) / "input"
    copytree(case / "input", project)
    task = project / "Task.v"
    source = task.read_text()
    # Each benchmark target has a statement but no proof. Abort only in this scratch copy.
    statements = r"(?ms)^Theorem\s+.*?\.(?=\s*(?:\n|$))"
    checked, count = re.subn(statements, lambda m: m[0] + "\nAbort.", source)
    if not count:
        raise ValueError("No target found: " + str(case))
    task.write_text(checked)
    if len(sys.argv) > 2:
        copyfile(sys.argv[2], project / "BindingCheck.v")
        with (project / "_CoqProject").open("a") as files:
            files.write("\nBindingCheck.v\n")
    build = subprocess.run(["make", "-s"], cwd=project, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
    if build.returncode:
        sys.exit(str(case) + "\n" + build.stdout[-4000:])
    if len(sys.argv) > 2:
        allowed = set(sys.argv[3:])
        # Print Assumptions displays a header followed by entry names at
        # column zero. A long type may put the colon on an indented next line.
        used = set()
        for block in build.stdout.split("Axioms:\n")[1:]:
            for line in block.splitlines():
                match = re.match(r"^([\w.']+)(?:\s*:|$)", line)
                if match:
                    used.add(match[1])
                elif not line or not line[0].isspace():
                    break
        unexpected = used - allowed
        if unexpected:
            sys.exit(str(case) + ": unexpected binding-test assumptions: " +
                     ", ".join(sorted(unexpected)))
    print(case.parent.name, case.name, "OK", flush=True)
