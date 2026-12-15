"""Audit the public HOAS task against the official 012 source. No target proof is shipped."""
from pathlib import Path
from shutil import copyfile, copytree
from subprocess import run
from tempfile import TemporaryDirectory
import sys

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
original = next((repo / "Benchmarks/rocq").glob("012__*"))
variant = repo / "Benchmarks/binding-encodings/hoas" / original.name
for file in ("card.md", "input/Task.v", "input/Infrastructure.v", "input/rules_inf.v"):
    assert (original / file).read_bytes() == (variant / file).read_bytes(), file
# Undo binder-argument types and the constant function in the two top-arrow rules.
# With those exceptions all judgment text must be identical, including premises.
def judgments(project):
    text = (project / "input/syntax_ott.v").read_text()
    return text[text.index("Inductive lc_typ"):].strip()
restored = judgments(variant).replace(":binder)", ":exp)").replace("e_abs t_top (bind (fun _=>e_top))", "e_abs t_top e_top")
assert restored == judgments(original)
with TemporaryDirectory(prefix="compositional-calculus-") as temp:
    audit = Path(temp) / "hoas" / original.name
    copytree(variant, audit)
    copyfile(original / "input/syntax_ott.v", audit / "input/Official.v")
    impl = (variant / "input/Binding.v").read_text()
    assert impl.count("Module Export Syntax : HigherOrder.") == 1
    (audit / "input/Inspect.v").write_text(impl.replace("Syntax : HigherOrder.", "Syntax <: HigherOrder."))
    with (audit / "input/_CoqProject").open("a") as f:
        f.write("\nOfficial.v\nInspect.v\n")
    run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
         str(tests / "hoas_representation.v")], check=True)
