"""Exercise a pinned, unmodified Batteries dependency in a separate Lake project."""
import hashlib
import json
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PIN = "b4b25a3886a16daacaf6615c2eea7170a6e8f458"
CASES = [*range(129), 255, 512, 1024]


def run(path, *args):
    return subprocess.check_output(args, cwd=path, text=True)


def oracle(n):
    value = 1
    for item in sorted((37 * i + n) % 53 for i in range(n)):
        value = value * 54 + item + 1
    return str(value)


def check(app, batteries):
    (app / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    (app / "lakefile.toml").write_text(f'''name = "adopter"
[[require]]
name = "leanzempic"
path = {json.dumps(str(ROOT))}
[[require]]
name = "batteries"
path = {json.dumps(str(batteries))}
[[lean_lib]]
name = "Queue"
''')
    (app / "Queue.lean").write_text("""import Batteries.Data.PairingHeap

def priorityOrder (n : Nat) : Nat :=
  let entries := (List.range n).map fun i => (37 * i + n) % 53
  let q := Batteries.PairingHeap.ofList Nat.ble entries
  q.toList.foldl (fun r x => 54 * r + x + 1) 1
""")
    (app / "Export.lean").write_text('import Queue\nimport Zempic\n'
                                     '#zempic priorityOrder to "build/QueueOut.hs"\n')
    (app / "Reference.lean").write_text(f"""import Queue
def main : IO Unit := do
  for n in {CASES} do IO.println (priorityOrder n)
""")
    (app / "Main.hs").write_text(f"""import QueueOut
main :: IO ()
main = mapM_ (print . z_priorityOrder) {CASES}
""")
    (app / "build").mkdir()
    subprocess.run(["lake", "build", "leanzempic/Zempic", "Queue"], cwd=app, check=True)
    run(app, "lake", "env", "lean", "Export.lean")
    run(app, ROOT / "tools/zghc", "-v0", "-ibuild", "-outputdir", "build/obj",
        "Main.hs", "-o", "build/main")
    expected = [oracle(n) for n in CASES]
    for label, command in [("Lean", ["lake", "env", "lean", "--run", "Reference.lean"]),
                           ("GHC", ["./build/main"])]:
        rows = run(app, *command).splitlines()
        if len(rows) != len(expected):
            sys.exit(f"{label} returned {len(rows)} rows, expected {len(expected)}")
        for n, actual, want in zip(CASES, rows, expected):
            if actual != want:
                sys.exit(f"{label} disagrees with sorted order for n={n}")
    return hashlib.sha256("\n".join(expected).encode()).hexdigest()


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: python3 tests/adoption.py BATTERIES_CHECKOUT REPORT.json")
    batteries = Path(sys.argv[1]).resolve()
    report = Path(sys.argv[2])
    if run(batteries, "git", "rev-parse", "HEAD").strip() != PIN or run(
            batteries, "git", "status", "--porcelain"):
        sys.exit(f"Expected a clean Batteries checkout at {PIN}")
    with tempfile.TemporaryDirectory(prefix="Lean adopter ") as folder:
        digest = check(Path(folder), batteries)
    data = dict(commit=run(ROOT, "git", "rev-parse", "HEAD").strip(),
                tracked_changes=bool(run(ROOT, "git", "status", "--porcelain", "-uno")),
                batteries=PIN, os=platform.system(), arch=platform.machine(),
                lean=run(ROOT, "lean", "--version").strip(),
                ghc=run(ROOT, "ghc", "--numeric-version").strip(),
                cases=len(CASES), sha256=digest)
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(json.dumps(data, indent=2) + "\n")
    print(report.read_text())


if __name__ == "__main__":
    main()
