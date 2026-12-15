"""Compare the source rules and every syntax constructor against release 009."""
from pathlib import Path
from shutil import copytree, copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import sys

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
original = next((repo / "Benchmarks/rocq").glob("009__*"))
variant = repo / "Benchmarks/binding-encodings/hoas" / original.name
for file in ("card.md", "input/Task.v"):
    assert (original / file).read_bytes() == (variant / file).read_bytes(), file
src = (original / "input/Rules.v").read_text()
rules = (variant / "input/Rules.v").read_text()
# All judgment constructors must match in order, with only binder applications renamed.
for start, end in (("Inductive rt_type", "Fixpoint Tlookup"), ("Inductive WF", "Fixpoint open_te_rec"),
                   ("Inductive rt_expr", "Fixpoint tlookup"), ("Inductive typing", None)):
    part = src[src.index(start):src.index(end) if end else None]
    assert part.replace("open_tt ", "run_t ").replace("open_te ", "run_e ").strip() in rules, start
with TemporaryDirectory(prefix="recursive-fsub-") as temp:
    audit = Path(temp) / "hoas" / original.name
    copytree(variant, audit)
    copyfile(original / "input/Rules.v", audit / "input/Official.v")
    # Unseal the same implementation only in this private audit. Agents see Binding.v sealed.
    impl = (variant / "input/Binding.v").read_text()
    assert impl.count("Module Export Syntax : HigherOrder.") == 1
    (audit / "input/Inspect.v").write_text(impl.replace("Syntax : HigherOrder.", "Syntax <: HigherOrder."))
    with (audit / "input/_CoqProject").open("a") as f:
        f.write("\nOfficial.v\nInspect.v\n")
    run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
         str(tests / "hoas_representation.v")], check=True)
