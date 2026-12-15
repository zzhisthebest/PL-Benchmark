"""Audit both McTT variants against their own Rocq originals."""
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
changed = {
    "Syntactic/Syntax.v",
    "Semantic/Domain.v",
    "Semantic/Evaluation/Definitions.v",
    "Semantic/Readback/Definitions.v",
}


def eq(old, new, label):
    if old.split() != new.split():
        raise ValueError(f"{label} differs beyond binding notation or opening")


for i in ("027", "028"):
    old = next((repo / "Benchmarks/rocq").glob(i + "__*"))
    new = repo / "Benchmarks/binding-encodings/hoas" / old.name
    for path in old.rglob("*"):
        rel = path.relative_to(old)
        if path.is_file() and str(rel).removeprefix("input/theories/Core/") not in changed:
            assert path.read_bytes() == (new / rel).read_bytes(), rel
    for name in sorted(changed):
        rel = "input/theories/Core/" + name
        a = (old / rel).read_text()
        b = (new / rel).read_text()
        if name == "Syntactic/Syntax.v":
            raw = b.split("Module R.\n", 1)[1].split("(* The subject", 1)[0]
            eq(a[a.index("Reserved Notation"):a.index("Definition q")]
               .replace("Notation ctx := (list exp).", "")
               .replace("Coercion nf_to_exp : nf >-> exp.", "")
               .replace("Coercion ne_to_exp : ne >-> exp.", ""), raw, i + " syntax kernel")
            eq(a[a.index("Definition q"):],
               re.sub(r"\(scope_(term|normal) [123] ([\w']+)\)", r"\2",
                      b[b.index("Definition q"):]), i + " syntax notation")
        elif name == "Semantic/Domain.v":
            b = (b.replace("env -> term_scope 1 -> domain -> term_scope 2", "env -> typ -> domain -> exp")
                 .replace("env -> domain -> term_scope 3 -> term_scope 1", "env -> domain -> typ -> exp")
                 .replace("env -> term_scope 1", "env -> exp"))
            eq(a.replace("From Equations Require Import Equations.", ""), b, i + " semantic values")
        else:
            b = re.sub(r"\^\(inspect_term ([A-Z]+)\)", r"\1", b)
            for source, target in [
                ("a_pi A B", "Π A B"), ("a_fn A M", "λ A M"), ("a_sigma A B", "Σ A B"),
                ("a_natrec A MZ MS M", "rec M return A | zero -> MZ | succ -> MS end"),
                ("a_eqrec A B BR M1 M2 N", "eqrec N as Eq A M1 M2 return B | refl -> BR end"),
            ]:
                b = b.replace("^(" + source + ")", target)
            b = re.sub(r"term_scope [123]", "exp", b)
            eq(a, b, i + " " + name)

    subprocess.run([sys.executable, str(here.parent / "check_project.py"), str(new),
                    str(here.parent / i / "hoas.v")], check=True)
