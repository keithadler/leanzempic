"""Check that partial reference output or a late crash can never count as a pass."""
from pathlib import Path
from subprocess import CompletedProcess
import sys
import tempfile
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import fuzz


def result(text, code=0):
    return CompletedProcess([], code, stdout=text, stderr="")


rows = [f"0 {i} 1" for i in fuzz.NS]
good = "\n".join(rows)
with tempfile.TemporaryDirectory() as out, patch.object(fuzz, "OUT", out):
    cases = [
        ("lean", [result("\n".join(rows[:-1]))]),
        ("lean", [result("\n".join(reversed(rows)))]),
        ("runtime", [result(good), result(""), result(good, 1)]),
        ("mismatch", [result(good), result(""), result(good + "0")]),
        ("ok", [result(good), result(""), result(good)]),
    ]
    for expected, responses in cases:
        with patch.object(fuzz, "run", side_effect=responses):
            status, _ = fuzz.one(1, 1)
            if status != expected:
                raise RuntimeError(f"expected {expected}, got {status}")
print("ok fuzzer failure handling")
