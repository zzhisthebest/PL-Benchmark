"""Rerun the binding examples for the selected IDs, or all IDs if omitted."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
import re
import sys

here = Path(__file__).resolve().parent
repo = here.parents[1]
encodings = ("locally-nameless", "de-bruijn", "named", "nominal", "hoas")
root = repo / "Benchmarks/binding-encodings"
names = {p.name[:3]: p.name for p in (root / "hoas").glob("[0-9][0-9][0-9]__*")}
ids = sys.argv[1:] or sorted(names)

# Only the external example gets these names. The cards and target
# acceptance rules are unchanged. The source project of 046 is
# parameterized by its tables and Object; 060's native example uses TLC.
supplied = {
    **{("019", mode): ("Grade.grade", "q_Bot", "sort_sig.sort") for mode in encodings},
    ("046", "hoas"): ("RefCT", "RefIT", "Object"),
    ("054", "de-bruijn"): ("Lin", "usage"),
    ("060", "locally-nameless"): ("fun_ext_dep", "indefinite_description", "prop_ext"),
    ("073", "hoas"): ("grade", "sort_sig.sort"),
}


def check(pair):
    i, mode = pair
    case = root / mode / names[i]
    original = repo / "Benchmarks/rocq" / names[i]
    assert (case / "card.md").read_bytes() == (original / "card.md").read_bytes(), case
    # These are examples of translations, not the answers to the benchmark.
    # Verify the original target names/order are carried through the variants.
    def targets(p):
        return re.findall(r"(?m)^Theorem\s+(\w+)", (p / "input/Task.v").read_text())

    assert targets(case) == targets(original), case
    examples = [here / i / (mode + ".v")]
    if i == "060" and mode in ("named", "nominal"):
        examples.append(here / i / "context-alpha.v")
    return all(run([sys.executable, str(here / "check_project.py"), str(case),
                    str(example), *supplied.get(pair, ())]).returncode == 0 for example in examples)


with ThreadPoolExecutor(max_workers=4) as pool:
    passed = list(pool.map(check, [(i, mode) for i in ids for mode in encodings]))
print(f"{sum(passed)}/{len(passed)} binding-example builds passed")
sys.exit(0 if all(passed) else 1)
