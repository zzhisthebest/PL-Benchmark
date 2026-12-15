"""Check the change of representation in a scratch copy, not in the agent's task."""
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
from subprocess import run
import sys

tests = Path(__file__).resolve().parent
case = next((tests.parents[2] / "Benchmarks/binding-encodings/hoas").glob("060__*"))
with TemporaryDirectory(prefix="hoas-erasure-060-") as tmp:
    audit = Path(tmp) / case.name
    copytree(case, audit)
    binding = audit / "input/Binding.v"
    source = binding.read_text()
    marker = "Module Export Syntax : HOAS."
    assert source.count(marker) == 1
    binding.write_text(source.replace(marker, "Module Export Syntax <: HOAS."))
    run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
         str(tests / "hoas-erasure-audit.v")], check=True)
