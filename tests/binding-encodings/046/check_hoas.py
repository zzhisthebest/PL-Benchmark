"""Check the 046 HOAS translation against the official Rocq problem offline."""
from pathlib import Path
import difflib
import re
from shutil import copyfile, copytree
from subprocess import run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = here.parents[2]
official = next((repo / "Benchmarks/rocq").glob("046__*"))
hoas = repo / "Benchmarks/binding-encodings/hoas" / official.name
defs = Path("input/src/RFJ/Definitions")


def read(case, stem):
    return (case / defs / (stem + ".v")).read_text()


def between(source, start, stop):
    i = source.index(start)
    return source[i:source.index(stop, i)]


def equal(before, after, label):
    def tokens(text):
        text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
        return re.findall(r"[\w']+|[^\s]", text)
    a, b = tokens(before), tokens(after)
    if a != b:
        diff = " ".join(difflib.unified_diff(a, b, n=5))
        raise ValueError(label + ": " + diff)


def as_original(source):
    # The actual identities used in these translations are checked by Rocq
    # in hoas-oracle.v, including primitive types and two-argument application.
    source = re.sub(r"\b(ebody|method_body)\b", "expr", source)
    source = re.sub(r"\b(tbody|return_body)\b", "type", source)
    source = re.sub(r"\bpbody\b", "preds", source)
    for operand in ("(ty' op)", "(snd (intype2 op))", "(ty'2 op)"):
        source = source.replace(f"(inspectT {operand})", operand)
        source = source.replace(f"(inspectT2 {operand})", operand)
    source = re.sub(r"\((?:inspectT2|inspectT|inspectE2) (\w+)\)", r"\1", source)
    source = source.replace("emptyP", "PEmpty")
    for new, old in [
        ("applyE2 e v (ExpNew C es)", "subBV_at 1 (ExpNew C es) (subBV v e)"),
        ("applyE e v", "subBV v e"),
        ("applyT (ty' op) e", "tsubBV e (ty' op)"),
        ("applyT (snd (intype2 op)) e1", "tsubBV e1 (snd (intype2 op))"),
        ("applyT2 (ty'2 op) e2 e1", "tsubBV_at 1 e1 (tsubBV e2 (ty'2 op))"),
        ("applyT (ReffieldType fi) e", "tsubBV e (ReffieldType fi)"),
        ("applyT t e1", "tsubBV e1 t"),
        ("applyT2 rt e2 e1", "tsubBV_at 1 e1 (tsubBV e2 rt)"),
        ("map (fun b=>applyT b (ExpNew C es))", "map (tsubBV (ExpNew C es))"),
        ("map (fun b=>applyT b (ExpNew c es))", "map (tsubBV (ExpNew c es))"),
        ("map (fun b=>erase b)", "map erase"),
        ("(e_x e_x' : expr) (e : expr)", "(e_x e_x' e : expr)"),
        ("applyE e (FV y)", "unbind y e"),
        ("applyT (asBodyT b') (FV y)", "unbindT y b'"),
        ("applyE2 e (FV y') (FV y)", "open_at 1 y (open_at 0 y' e)"),
        ("map (fun f=>bindE (fun _ receiver=>ExpFieldAccess receiver f))",
         "map (ExpFieldAccess (BV 0))"),
        ("map (fun x=>bindE (fun env _=>env x))", "map FV"),
    ]:
        source = source.replace(new, old)
    for operand in ("ps", "p1", "p2"):
        source = source.replace(f"applyP {operand} (FV y)", f"unbindP y {operand}")
    for operand in ("e", "(Ic i)", "(Bc bol)", "(ExpNew c es)"):
        source = source.replace(f"applyP ps {operand}", f"psubBV {operand} ps")
    for operand in ("t", "Cs", "Ds"):
        source = source.replace(f"applyT {operand} (FV y)", f"openT_at 0 y {operand}")
    for operand in ("rt", "Ds", "C0", "D0"):
        source = source.replace(f"applyT2 {operand} (FV y') (FV y)",
                                f"openT_at 1 y (openT_at 0 y' {operand})")
    return source


raw = read(official, "Syntax")
names = read(official, "Names")
sem = read(official, "Semantics")
binding = read(hoas, "Binding")
parameters = ("Parameter this: vname.", "Parameter v: vname.")
prefix = raw[:raw.index("Inductive expr")]
public = read(hoas, "Syntax")
for declaration in parameters:
    assert declaration in public, declaration
    prefix = prefix.replace(declaration, "")
equal(prefix, binding[:binding.index("From Stdlib")],
      "names and primitive syntax")
equal(between(raw, "Inductive expr", "Inductive RefFieldDecl"),
      between(binding, "Module R.", "Fixpoint fv").removeprefix("Module R."),
      "private syntax and substitution")
equal(between(names, "Fixpoint fv", "Inductive env"),
      between(binding, "Fixpoint fv", "Fixpoint veq"), "free variables")
equal(between(names, "Definition names", "Fixpoint fv"),
      between(binding, "Definition names", "Inductive formE"), "sets of names")
equal(between(sem, "Fixpoint veq", "Definition udelta"),
      between(binding, "Fixpoint veq", "(* The two callbacks"), "value equality")
for stem, start in [("Syntax", "Inductive RefFieldDecl"), ("Names", "Inductive env"),
                    ("FJTyping", "Inductive HasFJtype")]:
    old, new = read(official, stem), read(hoas, stem)
    equal(old[old.index(start):], as_original(new[new.index(start):]), stem)
equal(sem.replace(between(sem, "Fixpoint veq", "Definition udelta"), ""),
      as_original(read(hoas, "Semantics")), "evaluation")
for stem in ("Typing", "SubDenotation", "CTSanity"):
    equal(read(official, stem), as_original(read(hoas, stem)), stem)
equal((official / "input/Task.v").read_text(), as_original((hoas / "input/Task.v").read_text()),
      "target and imports")
assert (official / "card.md").read_bytes() == (hoas / "card.md").read_bytes()
for f in (official / "input/src").rglob("*.v"):
    if (official / defs) not in f.parents:
        assert f.read_bytes() == (hoas / f.relative_to(official)).read_bytes(), f


def build(project, test, allowed):
    copyfile(test, project / "BindingCheck.v")
    with (project / "_CoqProject").open("a") as coqproject:
        coqproject.write("\nBindingCheck.v\n")
    result = run(["make", "-s"], cwd=project, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    axioms = set()
    for block in result.stdout.split("Axioms:\n")[1:]:
        for line in block.splitlines():
            match = re.match(r"^([\w.']+)(?:\s*:|$)", line)
            if match:
                axioms.add(match[1])
            elif line and not line[0].isspace():
                break
    if axioms != allowed:
        raise ValueError(f"Unexpected assumptions in {test.name}: {axioms}\n{result.stdout}")


with TemporaryDirectory(prefix="rfj-hoas-check-") as tmp:
    project = Path(tmp) / "public"
    copytree(hoas / "input", project)
    with (project / "Task.v").open("a") as task:
        task.write("\nAbort.\n")
    build(project, here / "hoas.v", {"Object", "RefCT", "RefIT"})
    equivalence = Path(tmp) / "audit"
    copytree(hoas / "input", equivalence)
    with (equivalence / "Task.v").open("a") as task:
        task.write("\nAbort.\n")
    path = equivalence / defs.relative_to("input") / "Binding.v"
    path.write_text(binding.replace("Module Export H : Interface.", "Module Export H <: Interface."))
    test = Path(tmp) / "oracle.v"
    primitives = between(read(official, "FJTyping"), "Definition tybc", "Inductive HasFJtype")
    prelude = ("Require Import Definitions.FJTyping.\n"
               "From Stdlib Require Import List Arith Lia ZArith.\n"
               "Module Original. Import H.R.\n" + primitives + "\nEnd Original.\n")
    test.write_text(prelude + (here / "hoas-oracle.v").read_text())
    build(equivalence, test, set())
print("046 HOAS: original rules, binder identities, public regressions and axiom set checked")
