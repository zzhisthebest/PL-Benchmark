"""Check every released rule, not just a successful derivation of an example."""
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
from subprocess import run
import re
import sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
src = next((repo / "Benchmarks/rocq").glob("084__*"))
new = repo / "Benchmarks/binding-encodings/hoas" / src.name
u = src / "input/uni"
v = new / "input/uni"
official = (u / "def_ott.v").read_text()
kernel = (v / "Binding.v").read_text()


def between(text, start, end):
    return text[text.index(start):text.index(end, text.index(start))]


def rule_tokens(text):
    # Splitting grouped [forall (A B : typ)] does not change a rule.
    text = re.sub(r"\b(tbinder|ebinder)\b", lambda m: {"tbinder": "typ", "ebinder": "exp"}[m[0]], text)
    text = re.sub(r"\(([\w\s]+):\s*(typ|exp)\)", lambda m: "".join(
        f"({name}:{m[2]})" for name in m[1].split()), text)
    # annotated_body is universally the original annotated expression under this
    # binder (see hoas_bridge.v). The source uses extra parentheses in two rules.
    text = text.replace("annotated_body", "exp_anno")
    text = re.sub(r"\(\s*\(\s*exp_anno\s+e\s+A\s*\)\s*\)", "(exp_anno e A)", text)
    return re.findall(r"[\w']+|[^\w\s]", text)


raw = (between(official, "Inductive typ :", "Inductive conts") +
       between(official, "Fixpoint open_typ_wrt_typ_rec", "Inductive lc_typ") +
       between(official, "Fixpoint ftvar_in_typ", "Fixpoint subst_typ_in_contd"))
assert raw.split() == between(kernel, "Module R.", "End R.").split()[2:], "private raw syntax or operation differs"

remaining = (between(official, "Inductive conts", "Fixpoint open_typ_wrt_typ_rec") +
             between(official, "Inductive lc_typ", "Fixpoint ftvar_in_typ") +
             official[official.index("Fixpoint subst_typ_in_contd"):])
assert rule_tokens(remaining) == rule_tokens((v / "def_ott.v").read_text().removeprefix("Require Export uni.Binding.")), "worklists or well-formedness"
for rel in ("algo_worklist/def_extra.v", "decl/def_extra.v"):
    assert rule_tokens((u / rel).read_text()) == rule_tokens((v / rel).read_text()), rel

changed = {"uni/def_ott.v", "uni/decl/def_extra.v", "uni/algo_worklist/def_extra.v"}
for original in (src / "input").rglob("*.v"):
    rel = original.relative_to(src / "input")
    if str(rel) not in changed:
        assert original.read_bytes() == (new / "input" / rel).read_bytes(), rel
assert (src / "card.md").read_bytes() == (new / "card.md").read_bytes()
run([sys.executable, str(here.parent / "check_project.py"), str(new), str(here / "hoas.v")], check=True)

# Unseal only the audit copy so Rocq can check the public implementation
# against the exact raw definitions compared above.
with TemporaryDirectory(prefix="worklist-hoas-") as tmp:
    audit = Path(tmp) / "hoas" / src.name
    copytree(new, audit)
    binding = audit / "input/uni/Binding.v"
    assert kernel.count("Module Export Syntax : HigherOrder.") == 1
    binding.write_text(kernel.replace("Module Export Syntax : HigherOrder.", "Module Export Syntax <: HigherOrder."))
    run([sys.executable, str(here.parent / "check_project.py"), str(audit), str(here / "hoas_bridge.v")], check=True)
