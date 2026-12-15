"""Audit the term-only HOAS translation of 081."""
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
case = next((repo / "Benchmarks/rocq").glob("081__*"))
variant = repo / "Benchmarks/binding-encodings/hoas" / case.name
a = (case / "input/Language.v").read_text()
b = (variant / "input/Language.v").read_text()


def take(text, start, stop):
    head = text.index(start)
    return text[head:text.index(stop, head)]


def normalize(text):
    text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
    text = re.sub(r"\b(mk_)(?=(a_|g_))", "", text)
    text = re.sub(r"\b(tm|co)_scope\b", r"\1", text)
    text = re.sub(r"\bapply_(tm|co)\b", r"open_\1_wrt_tm", text)
    text = re.sub(r"\(([\w ']+):(tm|co)\)", lambda m:
                  " ".join(f"({v}:{m[2]})" for v in m[1].split()), text)
    return re.findall(r"\w[\w']*|[^\s]", text)


def same(before, after, label):
    x, y = normalize(before), normalize(after)
    if x != y:
        j = next((j for j, (l, r) in enumerate(zip(x, y)) if l != r), min(len(x), len(y)))
        raise ValueError(f"{label} differs: {x[max(0, j-5):j+12]} vs {y[max(0, j-5):j+12]}")


raw = take(b, "Module R.\n", "End R.")
same(take(a, "Inductive tm", "Inductive sort"), take(raw, "Inductive tm", "Fixpoint open_brs"),
     "original syntax, including the coercion representation")
same(take(a, "Fixpoint open_brs_wrt_tm_rec", "(** terms are locally-closed"),
     take(raw, "Fixpoint open_brs_wrt_tm_rec", "Fixpoint fv_tm_tm_co"),
     "original openings of both variable sorts")
same(take(a, "Fixpoint fv_tm_tm_co", "Definition erase_sort"),
     take(raw, "Fixpoint fv_tm_tm_co", "Fixpoint map_brs"), "free variables and erasure")
same(take(a, "Inductive sort", "(* EXPERIMENTAL *)"),
     take(b, "Inductive sort", "(** terms are locally-closed"), "contexts and signature")
same(take(a, "(** terms are locally-closed", "Fixpoint fv_tm_tm_co"),
     take(b, "(** terms are locally-closed", "Definition erase_sort"), "local closure")
same(a[a.index("Definition erase_sort"):], b[b.index("Definition erase_sort"):],
     "values, reduction, typing, equality, congruence and signatures")
for path in case.rglob("*"):
    rel = path.relative_to(case)
    if path.is_file() and rel.as_posix() != "input/Language.v":
        assert path.read_bytes() == (variant / rel).read_bytes(), rel

subprocess.run([sys.executable, str(here.parent / "check_project.py"), str(variant),
                str(here / "hoas.v")], check=True)
print("081 HOAS: rule correspondence, erasure and both binding spaces checked")
