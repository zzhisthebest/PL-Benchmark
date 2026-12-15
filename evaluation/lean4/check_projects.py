"""Build the selected Lean task projects and check the location of each proof hole.

Run outside the model sandbox: python check_projects.py [001 010 ...]
This checks scaffolding, not mathematical equivalence to the Rocq source.
"""
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2] / "Benchmarks"
ids = set(sys.argv[1:])
source_names = {p.parent.name for p in (root / "rocq").glob("*/card.md")}
lean_names = {p.name for p in (root / "lean4").glob("*__*") if p.is_dir()}
if not ids:
    assert lean_names == source_names, (source_names - lean_names, lean_names - source_names)
    assert {n[:3] for n in lean_names} == {f"{i:03d}" for i in range(1, 101)}
    assert len(lean_names) == 100
projects = sorted(root / "lean4" / n for n in lean_names if not ids or n[:3] in ids)
if not projects or ids - {p.name[:3] for p in projects}:
    sys.exit("No matching project for one or more requested IDs")

for project in projects:
    case = project.name[:3]
    rocq = (root / "rocq" / project.name / "card.md").read_text()
    target_line = next(line for line in rocq.splitlines() if line.startswith("Prove in "))
    targets = re.findall(r"`([\w']+)`", target_line.partition(":")[2])
    assert targets, case
    card = (project / "card.md").read_text()
    assert all(f"`{name}`" in card for name in targets) and "**Allowed axioms:**" in card, case
    assert (project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.30.0", case
    version = subprocess.check_output(["lean", "--version"], cwd=project, text=True)
    assert "version 4.30.0," in version, (case, version)
    for path in sorted(project.glob("*.lean")):
        source = path.read_text()
        holes = re.findall(r"\b(?:sorry|admit)\b", source)
        # Record names with a hole, not merely the total number of holes.
        blocks = re.split(r"(?=^(?:theorem|def)\s+)", source, flags=re.M)
        unfinished = [re.match(r"(?:theorem|def)\s+([\w']+)", block)[1]
                      for block in blocks if re.search(r"\b(?:sorry|admit)\b", block)]
        expected = targets if path.name == "Task.lean" else []
        assert unfinished == expected and len(holes) == len(expected), (case, path, unfinished)
    subprocess.run(["lake", "build"], cwd=project, check=True)
    axiom_line = next(line for line in card.splitlines() if line.startswith("**Allowed axioms:**"))
    allowed = set(re.findall(r"`([\w.]+)`", axiom_line.split("(", 1)[0]))
    namespace = re.search(r"^namespace ([\w.]+)", (project / "Task.lean").read_text(), re.M)
    scope = namespace[1] + "." if namespace else ""
    names = [scope + name for name in targets]
    query = "import Task\n" + "\n".join("#print axioms " + name for name in names)
    report = subprocess.check_output(["lake", "env", "lean", "--stdin"], input=query,
                                     cwd=project, text=True)
    for name in names:
        deps = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", report)
        assert deps, (name, report)
        extra = set(deps[1].split(", ")) - allowed - {"sorryAx"}
        assert not extra, (name, "unlisted axioms", extra)
    print(f"{case}: build and axioms OK; target holes: {', '.join(targets)}", flush=True)
