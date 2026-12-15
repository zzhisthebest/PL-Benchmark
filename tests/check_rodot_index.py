"""Verify the Rocq-to-Isabelle successor translation without proving the targets."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from shutil import copytree, copyfile

here = Path(__file__).resolve().parent
cases = here.parent / "Benchmarks/isabelle"
isabelle = Path(os.environ["PLBENCH_ISABELLE"]) / "bin/isabelle"


def check(i):
    case = next(cases.glob(i + "__*"))
    with TemporaryDirectory(prefix="rodot-index-") as directory:
        work = Path(directory) / "case"
        copytree(case, work)
        task = work / "Task.thy"
        task.write_text(re.sub(r"(?m)^(\s*)sorry[ \t]*$", r"\1oops", task.read_text()))
        copyfile(here / "rodot-index-regression.thy", work / "Rodot_Index_Regression.thy")
        root = work / "ROOT"
        root.write_text(re.sub(r"(?m)^(\s+Task)[ \t]*$", r"\1\n    Rodot_Index_Regression", root.read_text()))
        result = subprocess.run(
            [isabelle, "build", "-j", "1", "-o", "threads=1", "-o", "quick_and_dirty=false", "-D", work],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        print(i, "OK" if not result.returncode else result.stdout[-3000:], flush=True)
        return result.returncode == 0


with ThreadPoolExecutor(max_workers=2) as pool:
    sys.exit(0 if all(list(pool.map(check, ("051", "052", "067", "068")))) else 1)
