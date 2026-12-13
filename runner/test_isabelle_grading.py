"""Offline tests of the Isabelle runner; no Codex account is used."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from isabelle_project import IsabelleProject, keeps_starter
import test as runner


STARTER = """theory Task imports Main begin
definition dec :: "bool => bool" where "dec x = False"
theorem correct: "dec x = x"
  sorry
export_code dec checking SML
end
"""

GOOD = (STARTER.replace("dec x = False", "dec x = x")
        .replace("  sorry", "  by (simp add: dec_def) (* sorry is just a comment *)"))


def main():
    cases = sorted((runner.ROOT / "isabelle/cases").glob("*/Task.thy"))
    rocq = sorted((runner.ROOT / "cases").glob("*__*/card.md"))
    assert rocq and [p.parent.name for p in cases] == [p.parent.name for p in rocq]
    for path in cases:
        original = path.read_text()
        assert keeps_starter(original, re.sub(r"(?m)^[ \t]+sorry$", "  by simp", original)), path

    with TemporaryDirectory(prefix="isabelle-grader-test-") as tmp:
        root = Path(tmp)
        (root / "Task.thy").write_text(STARTER)
        (root / "ROOT").write_text("session GraderTest = HOL +\n  theories Task\n")
        (root / "card.md").write_text("Prove correct.\n")
        project = IsabelleProject(root)

        def verify(body, *, preflight=False):
            return project.verify(body, 90, lambda w, cmd: runner.isolated_command(
                w, cmd, offline=True, project=project), preflight=preflight)

        assert verify(STARTER, preflight=True)
        assert verify(GOOD)
        assert not verify(GOOD.replace('"dec x = x"\n  by', '"True"\n  by'))
        assert not verify(GOOD.replace("by (simp add: dec_def)", "sorry"))
        assert not verify(GOOD.replace("by (simp add: dec_def)", "by (rule FalseE)"))
        assert not verify(GOOD.replace("export_code dec checking SML\n", ""))
        assert not verify(GOOD.replace("definition dec", 'axiomatization where escape: "False"\ndefinition dec'))
        weakened = (GOOD.replace('theorem correct:', 'context assumes bad: "False"\nbegin\ntheorem correct:')
                    .replace("by (simp add: dec_def)", "by (rule FalseE[OF bad])")
                    .replace("export_code dec", "end\nexport_code dec"))
        assert not verify(weakened)
    print(f"{len(cases)} starter guards, executable-slot success, and negative grading checks passed")


if __name__ == "__main__":
    main()
