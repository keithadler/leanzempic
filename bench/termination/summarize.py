"""Audit the measured rounds and break down new coverage by proof source."""
import csv
import statistics
from collections import Counter, defaultdict
from full import ENGINES, METHODS, OUT


def main():
    origins = (OUT/"sources.txt").read_text().splitlines()
    new = (OUT/"target_sources.txt").read_text().splitlines()
    successful = {}
    counts = defaultdict(Counter)
    seen = set()
    timings = defaultdict(lambda: defaultdict(Counter))
    masks = {}
    with (OUT/"results.csv").open() as f:
        for row in csv.DictReader(f):
            path, method, rnd = row["problem"], row["method"], int(row["round"])
            mask = int(row["accepted_mask_hex"], 16)
            key = path, method, rnd
            if method not in METHODS or not 1 <= rnd <= 7 or key in seen:
                raise ValueError(key)
            seen.add(key)
            if masks.setdefault((path,method),mask) != mask:
                raise ValueError("Round mismatch")
            for mode in ENGINES:
                ns = int(row[mode+"_ns"])
                timings[method][mode][rnd] += ns
                timings["total"][mode][rnd] += ns
            successful.setdefault(path, set())
            if mask:
                successful[path].add(method)
    if len(seen) != 7*1658*len(METHODS) or len(successful) != 1658:
        raise ValueError("Incomplete benchmark")
    add = Counter()
    with (OUT/"coverage.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["problem","baseline","certified","verdict","source","methods"])
        for (path,methods),origin,source in zip(successful.items(),origins,new,strict=True):
            old = bool(methods - {"target","loop"})
            if ("extended" in methods) != (origin != "unknown"):
                raise ValueError((path,origin))
            if "loop" in methods and len(methods)>1:
                raise ValueError(f"Conflicting verdicts on {path}")
            if ("loop" in methods)!=(source=="loop") or ("target" in methods)!=(source in ("dual","matrix","automaton","arctic","block","transfer","context","cascade")):
                raise ValueError((path,source))
            verdict="nonterminating" if "loop" in methods else "terminating" if methods else "undecided"
            writer.writerow([path,int(old),int(bool(methods)),verdict,origin if old else source,
                             " ".join(m for m in METHODS if m in methods)])
            fam=counts[path.split("/")[1]]
            fam["total"]+=1
            fam["before"]+=old
            fam[verdict]+=1
            if methods and not old:
                add[source]+=1
    print("Additional proofs",add)
    with (OUT/"families.csv").open("w") as f:
        writer=csv.writer(f)
        writer.writerow(["family","total","before","terminating","nonterminating","after","gain","undecided"])
        for k,c in counts.items():
            after=c["terminating"]+c["nonterminating"]
            writer.writerow([k,c["total"],c["before"],c["terminating"],c["nonterminating"],after,
                             after-c["before"],c["undecided"]])
    with (OUT/"timings.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["method","engine","median_ms","min_ms","max_ms"])
        for m in (*METHODS,"total"):
            for engine in ENGINES:
                v = list(timings[m][engine].values())
                writer.writerow([m,engine,statistics.median(v)/1e6,min(v)/1e6,max(v)/1e6])


if __name__ == "__main__":
    main()
