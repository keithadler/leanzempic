"""Small acceptance and rejection tests for the generated RUP checker."""
import subprocess
import tempfile
from pathlib import Path

with tempfile.TemporaryDirectory() as tmp:
    cnf = Path(tmp) / "test.cnf"
    proof = Path(tmp) / "test.lrat"
    cnf.write_text("p cnf 2 3\n1 0\n-1 2 0\n-2 0\n")
    for expected, text in [
        (True, "4 0 1 2 3 0\n"),
        (True, "4 2 0 1 2 0\n4 d 1 2 0\n5 0 4 3 0\n"),
        (False, "4 2 0 1 2 0\n"),
        (False, "4 0 1 3 0\n"),
        (False, "4 0 2 1 3 0\n"),
        (False, "4 0 1 1 2 3 0\n"),
        (False, "3 d 2 0\n4 0 1 2 3 0\n"),
        (False, "4 0 4 0\n"),
        (False, "4 0 1 2 -3 0\n"),
        (False, "4 2 0 1 2 0\n5 0 3 0\n"),
    ]:
        proof.write_text(text)
        p = subprocess.run(["build/sat/check-lrat", cnf, proof], capture_output=True)
        assert p.returncode == (0 if expected else 1), (text, p)
        assert (b"s VERIFIED" in p.stdout) == expected, (text, p)
