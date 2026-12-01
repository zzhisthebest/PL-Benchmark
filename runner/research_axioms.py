"""Axiom policy for the published PL-Benchmark. Never part of the agent prompt."""
from pathlib import Path
import re
import secrets
from research_sandbox import command_spans

PLUGIN = Path(__file__).parent.resolve() / "axiom_checker/build"


def current_name(name):
    if name.startswith("Coq."):
        return "Stdlib." + name[4:]
    if name.startswith("LibAxioms."):
        # TLC renamed func_ext_dep to fun_ext_dep, with the same statement.
        return "TLC." + name.replace(".func_ext_dep", ".fun_ext_dep")
    return name


class AxiomPolicy:
    def __init__(self, project):
        card = project.card.read_text()
        targets = re.search(r"^Prove in `Task.v`: (.+)\.$", card, re.M)[1]
        self.names = re.findall(r"`([^`]+)`", targets)
        rule = re.search(r"^\*\*Allowed axioms:\*\* (.+)\.$", card, re.M)[1]
        self.allowed = {current_name(s) for s in re.findall(r"`([^`]+)`", rule)}
        if not self.names or (not self.allowed and rule != "None"):
            raise ValueError(f"Invalid grading policy: {project.card}")
        self.interfaces = "supplied language parameters and interface laws may be used" in card
        source = (project.input_dir / "Task.v").read_text()
        functor = re.search(r"^Module (\w+)\s*\(", source, re.M)
        self.functor = functor[1] if functor else None
        self.targets = {}

    def read_starter(self, project, workspace):
        """Use only trusted preflight .glob files, never the submitted .glob."""
        for path in project.files:
            if path.suffix != ".v":
                continue
            lines = (workspace / path.with_suffix(".glob")).read_text().splitlines()
            library = next(line[1:] for line in lines if line.startswith("F"))
            for line in lines:
                match = re.fullmatch(r"(ax|prf) \d+:\d+ (\S+) (\S+)", line)
                if not match:
                    continue
                kind, module, name = match.groups()
                full = ".".join([library, *([] if module == "<>" else [module]), name])
                if kind == "ax" and self.interfaces:
                    self.allowed.add(full)
                if kind == "prf" and path == Path("Task.v") and name in self.names:
                    self.targets[name] = full
        if set(self.names) != self.targets.keys():
            raise ValueError(f"Target names disagree with the card: {project.card}")

    def instrument(self, source, nonce):
        flag = "yes" if "Stdlib.Logic.JMeq.JMeq_eq" in self.allowed else "no"
        probes = "\n".join(f'PLBenchCheck "{self.targets[n]}" "{nonce}" "{flag}".'
                           for n in self.names)
        # An unapplied functor's fields are visible only inside the functor.
        if self.functor:
            ends = [i for i, cmd in command_spans(source) if cmd == ("End", self.functor, ".")]
            if len(ends) != 1:
                return source  # missing reports fail closed
            i = ends[0]
            source = source[:i] + "\n" + probes + "\n" + source[i:]
        else:
            source += "\n" + probes + "\n"
        return 'Declare ML Module "plbench_axioms".\n' + source

    def verdict(self, stdout, nonce):
        done, violations = [], []
        for line in stdout.splitlines():
            if not line.startswith(nonce + " "):
                continue
            _, target, kind, name = line.split()
            if kind == "done":
                done.append(target)
            elif kind == "bound" and self.functor:
                continue  # the original module's formal argument
            elif kind != "axiom" or name not in self.allowed:
                violations.append(f"{target}: {name}")
        if done != [self.targets[n] for n in self.names]:
            violations.append("incomplete target audit")
        return violations

    def nonce(self):
        return "PLBENCH_" + secrets.token_hex(16)
