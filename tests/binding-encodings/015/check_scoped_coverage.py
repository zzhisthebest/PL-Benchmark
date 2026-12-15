"""Check full input coverage against 015's actual intrinsically scoped syntax."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
source = next((repo / "Benchmarks/rocq").glob("015__*"))
for encoding in ("named", "nominal"):
    variant = repo / "Benchmarks/binding-encodings" / encoding / source.name
    with TemporaryDirectory(prefix="cbpv-scope-audit-") as tmp:
        work = Path(tmp)
        original = work / "Original"
        original.mkdir()
        copyfile(source / "input/fintype.v", original / "fintype.v")
        syntax = (source / "input/Syntax.v").read_text()
        assert syntax.count("Require Export fintype.") == 1
        (original / "Syntax.v").write_text(syntax.replace("Require Export fintype.", "From Ref Require Export fintype."))
        copyfile(variant / "input/Syntax.v", work / "Subject.v")
        copyfile(tests / "scoped-coverage.v", work / "Audit.v")
        for path in ("Original/fintype.v", "Original/Syntax.v", "Subject.v", "Audit.v"):
            run(["coqc", "-Q", str(original), "Ref", path], cwd=work, check=True)
        print(encoding, "015: all original programs covered", flush=True)
