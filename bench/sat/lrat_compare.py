"""Time independent checker processes on identical hashed inputs."""
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import time

d = Path("build/sat")
proofs = d / "lrat"
tenet = [os.getenv("DOTNET", "dotnet"),
         d / "tenet/src/TenetSat/bin/Release/net10.0/tenetsat.dll", "check"]
engines = [
    ("Leanzempic", [d / "check-lrat"], []),
    ("Tenet-1", tenet, ["--threads", "1"]),
    ("Tenet-default", tenet, []),
]

with (proofs / "generation.csv").open() as src, (proofs / "times.csv").open("w") as out:
    rows = list(csv.DictReader(src))
    assert len({r["instance"] for r in rows}) == len(rows) == 183
    w = csv.writer(out, lineterminator="\n")
    w.writerow(["instance", "engine", "result", "ms"])
    for i, row in enumerate(r for r in rows if r["answer"] == "UNSAT"):
        name = row["instance"]
        cnf, proof = d / name, proofs / (name + ".lrat")
        for path, key in [(cnf, "cnf_sha256"), (proof, "proof_sha256")]:
            assert hashlib.sha256(path.read_bytes()).hexdigest() == row[key]
        shift = i % len(engines)
        for engine, cmd, flags in engines[shift:] + engines[:shift]:
            start = time.monotonic()
            try:
                p = subprocess.run([*cmd, cnf, proof, *flags], capture_output=True, timeout=5)
                elapsed = time.monotonic() - start
                ok = p.returncode == 0 and b"s VERIFIED" in p.stdout.splitlines()
                status = "verified" if ok else "failed"
                if not ok:
                    print(name, engine, p.stdout[-150:], p.stderr[-150:], flush=True)
            except subprocess.TimeoutExpired:
                elapsed = time.monotonic() - start
                status = "timeout"
            w.writerow([name, engine, status, round(elapsed * 1000, 3)])
            out.flush()
