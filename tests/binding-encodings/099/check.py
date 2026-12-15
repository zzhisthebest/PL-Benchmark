"""Check the five 099 inputs and their binding regressions, outside the agent sandbox."""
from pathlib import Path
from shutil import copytree, copyfile
from subprocess import run
from tempfile import TemporaryDirectory

tests = Path(__file__).resolve().parent
variants = tests.parents[2] / "Benchmarks/binding-encodings"
case = "099__typed-tree-calculus__type-preservation"

for encoding in ("de-bruijn", "locally-nameless", "named", "nominal", "hoas"):
    with TemporaryDirectory() as tmp:
        project = Path(tmp) / "input"
        copytree(variants / encoding / case / "input", project)
        # Only check that the target is well-typed. It is deliberately unsolved.
        with (project / "Task.v").open("a") as task:
            task.write("\nAbort.\n")
        run(["make", "-s"], cwd=project, check=True, stdout=-1)
        copyfile(tests / (encoding + ".v"), project / "Check.v")
        result = run(["rocq", "compile", "-R", ".", "Triage", "Check.v"],
                     cwd=project, check=True, capture_output=True, text=True)
        if "Axioms:" in result.stdout or "Axioms:" in result.stderr:
            raise RuntimeError(encoding + ": regression depends on axioms")
        print(encoding + ": OK", flush=True)
