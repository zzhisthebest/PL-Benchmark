"""Compare HOAS 015 with the original CBPV system, on arbitrary open terms."""
from pathlib import Path
from shutil import copyfile, copytree
from subprocess import run
from tempfile import TemporaryDirectory
import sys

tests = Path(__file__).resolve().parent
repo = tests.parents[2]
original = next((repo / "Benchmarks/rocq").glob("015__*"))
variant = repo / "Benchmarks/binding-encodings/hoas" / original.name
for name in ("card.md", "input/Task.v", "input/Terms.v", "input/fintype.v", "input/AbstractReductionSystems.v"):
    assert (original / name).read_bytes() == (variant / name).read_bytes(), name
syntax = (original / "input/Syntax.v").read_text()
# Bisimulation below shares the *same* carrier. First verify its constructors,
# weakening and simultaneous substitutions are exactly the official implementation.
raw = syntax.split("Require Export fintype.")[1].split("Instance Subst_comp")[0].strip()
impl = (variant / "input/Syntax.v").read_text()
assert impl.split("Module R.\n")[1].split("\nEnd R.")[0] == raw
assert impl.count("Module Export Syntax : HigherOrder.") == 1

with TemporaryDirectory(prefix="cbpv-hoas-") as temp:
    audit = Path(temp) / "hoas" / original.name
    copytree(variant, audit)
    (audit / "input/Syntax.v").write_text(impl.replace("Syntax : HigherOrder.", "Syntax <: HigherOrder."))
    # After unsealing, Rocq recognizes the underlying inductive as the source
    # class of this notation. Its function remains exactly the same constructor.
    terms = audit / "input/Terms.v"
    terms.write_text(terms.read_text().replace("Coercion app : comp", "Coercion R.app : R.comp"))
    # Compile the unedited release rules under fresh module names. Both sets of
    # judgments now use exactly the same indexed syntax and types.
    for dst, src in (("OrigPrim", "Semantics"), ("OrigTyping", "SyntacticTyping"), ("OrigStrong", "StrongReduction")):
        contents = (original / ("input/" + src + ".v")).read_text()
        (audit / ("input/" + dst + ".v")).write_text(contents.replace("CBPV.Semantics", "CBPV.OrigPrim"))
    with (audit / "input/_CoqProject").open("a") as f:
        f.write("\nOrigPrim.v\nOrigTyping.v\nOrigStrong.v\n")
    run([sys.executable, str(tests.parent / "check_project.py"), str(audit),
         str(tests / "hoas_rules.v")], check=True)
