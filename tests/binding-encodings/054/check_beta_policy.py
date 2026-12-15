"""Check qualified assumptions using the same kernel query as the runner."""
import os
import re
from pathlib import Path
from shutil import copytree
from subprocess import run
from tempfile import TemporaryDirectory

repo = Path(__file__).resolve().parents[3]
name = "054__grad__dependent-type-safety"
env = os.environ.copy()
plugin = str(repo / "src/plbench/axiom_checker/build")
env["OCAMLPATH"] = os.pathsep.join(filter(None, (plugin, env.get("OCAMLPATH"))))
nonce = "BETA_POLICY"

roots = [repo / "Benchmarks/rocq"]
roots += [repo / "Benchmarks/binding-encodings" / enc for enc in
          ("locally-nameless", "de-bruijn", "named", "nominal", "hoas")]
bad = []
allowed = set()
for root in roots:
    relation = "@beta_mod_alpha" if root.name in ("named", "nominal") else "@Beta"
    probes = {"beta_relation": relation, "beta_reflexivity": "@B_Refl"}
    with TemporaryDirectory(prefix="beta-policy-") as tmp:
        project = Path(tmp) / "input"
        copytree(root / name / "input", project)
        task = project / "Task.v"
        task.write_text(task.read_text().replace(".\n\nTheorem progress", ".\nAbort.\n\nTheorem progress") + "\nAbort.\n")
        (project / "BetaPolicy.v").write_text(
            'Declare ML Module "plbench_axioms".\n'
            'From Top Require Import dqtt_ott beta.\n' + "".join(
                f'Definition {probe} := {expr}.\n'
                f'PLBenchCheck "Top.BetaPolicy.{probe}" "{nonce}" "yes".\n'
                for probe, expr in probes.items()))
        with (project / "_CoqProject").open("a") as files:
            files.write("\nBetaPolicy.v\n")
        result = run(["make", "-s"], cwd=project, env=env, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        reports = [line.split()[1:] for line in result.stdout.splitlines()
                   if line.startswith(nonce + " ")]
        assert {p for p, kind, _ in reports if kind == "done"} == {
            "Top.BetaPolicy." + probe for probe in probes}
        used = {name for _, kind, name in reports if kind == "axiom"}
        if root == repo / "Benchmarks/rocq":
            for glob in project.glob("*.glob"):
                lines = glob.read_text().splitlines()
                library = next(line[1:] for line in lines if line.startswith("F"))
                for line in lines:
                    match = re.fullmatch(r"ax \d+:\d+ (\S+) (\S+)", line)
                    if match:
                        module, assumption = match.groups()
                        parts = [] if module == "<>" else [module]
                        allowed.add(".".join([library, *parts, assumption]))
        unexpected = used - allowed
        if unexpected or "Top.dqtt_ott.Beta" not in used:
            bad.append((root.name, sorted(used), sorted(unexpected)))
        else:
            print(root.name, "conversion interface accepted", flush=True)

if bad:
    raise SystemExit("Conversion grading mismatches: " + str(bad))
