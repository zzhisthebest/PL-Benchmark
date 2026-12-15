"""Compare both name-based presentations with the *formal release* of case 081."""
from pathlib import Path
from shutil import copytree, copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import sys
tests = Path(__file__).resolve().parent
repo = tests.parents[2]
original = next((repo / "Benchmarks/rocq").glob("081__*"))
for enc in ("named", "nominal"):
    with TemporaryDirectory(prefix="dhaskell-encoding-") as tmp:
        audit = Path(tmp) / enc / original.name
        copytree(repo / "Benchmarks/binding-encodings" / enc / original.name, audit)
        copyfile(original / "input/Language.v", audit / "input/Original.v")
        with (audit / "input/_CoqProject").open("a") as files:
            files.write("\nOriginal.v\n")
        check = Path(tmp) / "Audit.v"
        check.write_text("\n".join((tests / name).read_text() for name in
            ("representation.v", enc + "-chart.v.inc", "alpha.v.inc")))
        run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
             str(check)], check=True)
