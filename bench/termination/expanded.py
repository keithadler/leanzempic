"""Construct the extended proposal portfolio or replay its saved inputs."""
import time
import subprocess
from collections import Counter
from plans import replay


def discover(out, systems):
    from guided import guided

    def search(name, executable, source="systems.txt", args=()):
        start = time.perf_counter()
        with (out/source).open() as f:
            data = subprocess.check_output([out/executable, *args], stdin=f, text=True)
        print(name, round(time.perf_counter()-start,3), "seconds", flush=True)
        (out/(name+".raw")).write_text(data)
        return data.splitlines()

    cubes = search("cubes","cube")
    guided(out, systems, cubes)
    search("tune","tune")
    search("tune3","tune3")
    assemble(out, systems, prepare=True)
    search("deep","tune3","deep.in",["deep"])
    assemble(out, systems)


def assemble(out, systems, prepare=False):
    labels = (out/"origins.txt").read_text().splitlines()
    plans = (out/"guided.txt").read_text().splitlines()
    for name in (["tune","tune3"] if prepare else ["tune","tune3","deep"]):
        attempts = (out/(name+".raw")).read_text().splitlines()
        for i,(rs,proposal) in enumerate(zip(systems,attempts,strict=True)):
            if proposal != "-" and labels[i]=="unknown" and replay(rs,proposal):
                plans[i] = proposal
                labels[i] = name
    if prepare:
        rows = (out/"systems.txt").read_text().splitlines()
        with (out/"deep.in").open("w") as f:
            for i,row in enumerate(rows):
                print(row if labels[i]=="unknown" and len(systems[i])>1 else "", file=f)
        return
    print("Exact portfolio",Counter(labels),flush=True)
    (out/"extended.txt").write_text("\n".join(plans)+"\n")
    (out/"sources.txt").write_text("\n".join(labels)+"\n")


def validate_file(path, systems):
    rows = path.read_text().splitlines()
    return [int(replay(rs,p)) for rs,p in zip(systems,rows,strict=True)]
