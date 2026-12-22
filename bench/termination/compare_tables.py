"""Compare exact generated Haskell with and without packed tables, serially."""
import csv
import statistics
import subprocess

from batch import expected
from full import METHODS, OUT, ROOT, run, ENGINES


def main():
    # Change only the emitter option. Use an isolated build directory
    # because both copies generate a module called FullCheck.
    temp = OUT.parent / "plain"
    temp.mkdir(exist_ok=True)
    source = (ROOT / "bench/termination/Full.lean").read_text()
    option = "set_option zempic.packTables true in"
    if source.count(option) != 1:
        raise ValueError("Expected exactly one packed-table option")
    plain = source.replace(option, "set_option zempic.packTables false in")
    plain = plain.replace('to "build/termination/FullCheck.hs"', 'to "build/termination/plain/FullCheck.hs"')
    path = temp / "Plain.lean"
    path.write_text(plain)
    subprocess.run(["lake", "env", "lean", path], check=True, cwd=ROOT)
    subprocess.run(["ghc", "-O2", "-iruntime", f"-i{temp}", "-outputdir", temp,
                    "bench/termination/FullMain.hs", "-o", temp / "check"], cwd=ROOT, check=True)
    ENGINES["Plain"] = [temp / "check", "generated"]
    answers = expected()
    engines = ["Plain", "Generated"]
    samples = {e: [] for e in engines}
    with (OUT / "table_comparison.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["round", "method", "first", "plain_ns", "packed_ns"])
        for rnd in range(8):
            totals = dict.fromkeys(engines, 0)
            for j, method in enumerate(METHODS):
                order = engines if (rnd+j) % 2 == 0 else engines[::-1]
                ns = {}
                for e in order:
                    ns[e] = sum(run(e, OUT / "systems.txt", OUT / (method + ".txt"),
                                    method, answers[method]))
                    totals[e] += ns[e]
                if rnd:
                    writer.writerow([rnd, method, order[0], ns["Plain"], ns["Generated"]])
            print("paired", rnd, {k: round(v/1e6, 2) for k,v in totals.items()}, flush=True)
            if rnd:
                for e in engines:
                    samples[e].append(totals[e])
    print("median ms", {e: statistics.median(samples[e])/1e6 for e in engines})


if __name__ == "__main__":
    main()
