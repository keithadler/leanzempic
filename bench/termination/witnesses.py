"""Export one replayable certificate per successful system from a completed run."""
import csv
from full import DB, OUT, METHODS, ENGINES, run, parse, write_cases


def main():
    hits = {}
    with (OUT / "results.csv").open() as f:
        for row in csv.DictReader(f):
            p = row["problem"]
            hits.setdefault(p, {})
            mask = int(row["accepted_mask_hex"], 16)
            if mask:
                hits[p][row["method"]] = (mask & -mask).bit_length() - 1
    systems = (OUT / "systems.txt").read_text().splitlines()
    tables = {m: (OUT / (m+".txt")).read_text().splitlines() for m in METHODS}
    if len(hits) != len(systems):
        raise ValueError("Incomplete results")
    dest = OUT / "witnesses"
    dest.mkdir(exist_ok=True)
    with (dest / "index.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["problem", "method", "candidate_index", "all_successful_methods", "file_id"])
        for j, (p, methods) in enumerate(hits.items()):
            if not methods:
                continue
            method = next(iter(methods))
            name = f"{j:04d}"
            case = dest / (name+".rules")
            table = dest / (name+".coeff")
            # Re-read the original XML so a stale or reordered systems file fails.
            write_cases(case, [parse(DB / p, indexed=True)])
            if case.read_text() != systems[j]+"\n":
                raise ValueError(f"XML and benchmark differ for {p}")
            table.write_text(tables[method][j if method in ("plan","extended","target","loop") else methods[method]]+"\n")
            for engine in ENGINES:
                run(engine, case, table, method, [1])
            writer.writerow([p, "plan" if method in ("extended","target") else method, methods[method], " ".join(methods), name])
    print("Replayed", sum(map(bool, hits.values())), "witnesses on all three engines")


if __name__ == "__main__":
    main()
