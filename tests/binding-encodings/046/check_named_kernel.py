"""Compare both production binding kernels with the original 046 on the same types."""
from pathlib import Path
from shutil import copytree, copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import sys

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
source = next((repo / "Benchmarks/rocq").glob("046__*"))
for encoding in ("named", "nominal"):
    with TemporaryDirectory(prefix="rfj-names-") as tmp:
        audit = Path(tmp) / encoding / source.name
        copytree(source, audit)
        path = Path("input/src/RFJ/Definitions/Binding.v")
        copyfile(repo / "Benchmarks/binding-encodings" / encoding / source.name / path, audit / path)
        with (audit / "input/_CoqProject").open("a") as manifest:
            manifest.write("\nsrc/RFJ/Definitions/Binding.v\n")
        run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
             str(tests / "named-oracle.v")], check=True)
