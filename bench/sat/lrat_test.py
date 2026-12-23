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

    valid = "4 0 1 2 3 0\n"
    original = cnf.read_text()
    for formula, text in [
        (original, "4294967300 0 1 2 3 0\n"),
        (original, "4 0 1 2 18446744073709551619 0\n"),
        (original, "4 0 1 2 3 0 0\n"),
        (original, "4 0 1 2 3\n"),
        (original, "4 0 1 2 3x 0\n"),
        (original, "4 3 0 1 2 3 0\n5 0 1 2 3 0\n"),
        (original.replace("2 3", "2 4") + "3 0\n", "5 0 1 2 3 0\n"),
        (original.replace("2 3", "2 4"), valid),
        (original.replace("2 3", "2 18446744073709551619"), valid),
    ]:
        cnf.write_text(formula)
        proof.write_text(text)
        p = subprocess.run(["build/sat/check-lrat", cnf, proof], capture_output=True)
        assert p.returncode == 1 and b"s VERIFIED" not in p.stdout, (formula, text, p)

# Optional negative control on the actual proofs. Keep the final addition ID
# but remove the evidence for the empty clause.
if __name__ == "__main__":
    import csv
    import sys
    if "--corpus" in sys.argv:
        d = Path("build/sat")
        with tempfile.TemporaryDirectory() as tmp, (d / "lrat/generation.csv").open() as src:
            damaged = Path(tmp) / "damaged.lrat"
            rejected = 0
            for r in csv.DictReader(src):
                if r["answer"] != "UNSAT":
                    continue
                name = r["instance"]
                data = (d / "lrat" / (name + ".lrat")).read_bytes().rstrip()
                start = data.rfind(b"\n") + 1
                last = data[start:].split()
                assert last[1] == b"0" and len(last) > 3
                damaged.write_bytes(data[:start] + last[0] + b" 0 0\n")
                p = subprocess.run([d / "check-lrat", d / name, damaged],
                                   capture_output=True, timeout=5)
                assert p.returncode == 1 and p.stdout.strip() == b"s REJECTED", (name, p)
                rejected += 1
            print(f"Rejected {rejected} damaged proofs")
