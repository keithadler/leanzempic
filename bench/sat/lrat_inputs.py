"""Generate LRAT evidence separately from the timed SAT competition."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--replay", action="store_true",
                    help="regenerate the recorded UNSAT set and require identical proof hashes")
args = parser.parse_args()
d = Path("build/sat")
out = d / "lrat"
out.mkdir(exist_ok=True)
if args.replay:
    with Path("bench/sat/lrat_inputs.csv").open() as src:
        recorded = {r[0]: r for r in list(csv.reader(src))[1:]}

with (d / "manifest.csv").open() as manifest, (out / "generation.csv").open("w") as results:
    w = csv.writer(results, lineterminator="\n")
    w.writerow(["instance", "cnf_sha256", "answer", "bytes", "proof_sha256"])
    for name, _, _, digest in csv.reader(manifest):
        path = d / name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        if args.replay:
            assert recorded[name][1] == digest
            if recorded[name][2] != "UNSAT":
                w.writerow(recorded[name])
                continue
        proof = out / (name + ".lrat")
        try:
            r = subprocess.run(["cadical", "-q", "-n", "--lrat", "--no-binary", path, proof],
                               capture_output=True, timeout=30 if args.replay else 1)
            status = {10: "SAT", 20: "UNSAT"}[r.returncode]
        except subprocess.TimeoutExpired:
            status = "timeout"
        data = proof.read_bytes() if status == "UNSAT" else b""
        if status != "UNSAT":
            proof.unlink(missing_ok=True)
        row = [name, digest, status, str(len(data)), hashlib.sha256(data).hexdigest() if data else ""]
        if args.replay and row != recorded[name]:
            raise ValueError(f"failed to reproduce {name}")
        w.writerow(row)
        results.flush()
