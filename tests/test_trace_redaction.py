import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from plbench.runner import ROOT, _save_trace


class TraceTests(unittest.TestCase):
    def test_trace_redaction(self):
        source = ROOT / "results/main-experiment/claude-opus-5.5-high.json"
        case = json.loads(source.read_text())["001__uniform-intersection__typability"]
        line = json.dumps([case])
        tokens = [case["status"], str(case["time_s"])]
        scratch = ROOT / ".tools/tmp"
        scratch.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=scratch) as directory:
            trace_dir = Path(directory)
            _save_trace(trace_dir, "001", line + "\n" + line[:-1], tokens)
            _save_trace(trace_dir, "001", line, tokens)
            with (trace_dir / "001.jsonl").open() as stream:
                first, error, last = [json.loads(record) for record in stream]
        self.assertEqual(first, [dict(case, status="[REDACTED]")])
        self.assertEqual(last, first)
        self.assertEqual(error["type"], "trace_error")
        self.assertNotIn(case["status"], error["raw"])
        self.assertNotIn(str(case["time_s"]), error["raw"])


if __name__ == "__main__":
    unittest.main()
