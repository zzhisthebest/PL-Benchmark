"""Check Rocq target names/order and build the corresponding Isabelle sessions."""
import argparse
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ids", nargs="*", help="Defaults to all 100 Rocq cases")
    parser.add_argument("--isabelle", default="isabelle")
    parser.add_argument("-j", type=int, default=2, help="Parallel builds")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2] / "Benchmarks"
    source = sorted((root / "rocq").glob("*/card.md"))
    by_id = {p.parent.name[:3]: p for p in source}
    assert len(by_id) == 100
    if subprocess.check_output([args.isabelle, "version"], text=True).strip() != "Isabelle2025":
        raise SystemExit("Use Isabelle2025 (not 2025-1 or 2025-2).")
    dirs = []
    for i in args.ids or by_id:
        src = by_id[i]
        line = next(l for l in src.read_text().splitlines() if l.startswith("Prove in "))
        targets = re.findall(r"`([\w']+)`", line.partition(":")[2])
        case = root / "isabelle" / src.parent.name
        card = (case / "card.md").read_text()
        for name in targets:
            assert f"`{name}`" in card, (i, name)
        assert "**Allowed additional axioms:**" in card and "Sledgehammer" in card, i
        task = (case / "Task.thy").read_text()
        assert re.findall(r"^theorem\s+([\w']+)\s*:", task, re.M) == targets, i
        for theory in case.rglob("*.thy"):
            holes = re.findall(r"^\s*sorry\s*$", theory.read_text(), re.M)
            assert len(holes) == (len(targets) if theory.name == "Task.thy" else 0), theory
        dirs.extend(["-D", str(case)])
    # Only the starter build permits sorry. The submitted solution must build
    # without this option, and no project ROOT enables it.
    subprocess.run([args.isabelle, "build", "-o", "quick_and_dirty=true",
                    "-j", str(args.j), *dirs], check=True)


if __name__ == "__main__":
    main()
