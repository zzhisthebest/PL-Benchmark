"""Check the stored HOAS representation against the official syntax outside the task."""
from pathlib import Path
from shutil import copytree, copyfile
from tempfile import TemporaryDirectory
from subprocess import run
import sys

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
for number in ["070", "071"]:
    original = next((repo / "Benchmarks/rocq").glob(number + "__*"))
    variant = repo / "Benchmarks/binding-encodings/hoas" / original.name
    with TemporaryDirectory(prefix="oadt-hoas-audit-") as tmp:
        audit = Path(tmp) / variant.name
        copytree(variant, audit)
        lib = Path("input/theories/lang_oadt")
        file = audit / lib / "binding.v"
        src = file.read_text()
        marker = "Module Export Syntax : HigherOrder."
        assert src.count(marker) == 1
        (audit / lib / "binding_witness.v").write_text(src.replace(marker, "Module Export Syntax <: HigherOrder."))
        copyfile(original / lib / "syntax.v", audit / lib / "reference.v")
        with (audit / "input/_CoqProject").open("a") as files:
            files.write("\ntheories/lang_oadt/reference.v\ntheories/lang_oadt/binding_witness.v\n")
        check = Path(tmp) / "Audit.v"
        program = (tests / "hoas-representation-audit.v").read_text()
        if number == "070":
            program += "\n" + (tests / "cofinite-comparison.v.inc").read_text()
        check.write_text(program)
        run([sys.executable, str(tests.parent / "check_project.py"), str(audit), str(check)], check=True)
