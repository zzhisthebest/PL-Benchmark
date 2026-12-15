"""Compare the binding variants to the actual Rocq release, offline."""
from pathlib import Path
from shutil import copytree, copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import sys

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
original = next((repo / "Benchmarks/rocq").glob("084__*"))
for enc in sys.argv[1:] or ("named", "nominal"):
    with TemporaryDirectory(prefix="worklist-encoding-") as tmp:
        audit = Path(tmp) / enc / original.name
        copytree(repo / "Benchmarks/binding-encodings" / enc / original.name, audit)
        copyfile(original / "input/uni/def_ott.v", audit / "input/uni/official.v")
        with (audit / "input/_CoqProject").open("a") as files:
            files.write("\nuni/official.v\n")
        check = Path(tmp) / "Audit.v"
        check.write_text("\n".join((tests / name).read_text() for name in
            ("representation.v", "charts.v.inc", enc + "-chart.v.inc", "alpha.v.inc", "capture.v.inc")))
        run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
             str(check)], check=True)
