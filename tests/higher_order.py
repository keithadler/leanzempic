"""Compare the checked core, printed Haskell and ordinary closure exports."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(*cmd, capture=False):
    return subprocess.run(cmd, cwd=ROOT, check=True, text=True, timeout=300,
                          stdout=subprocess.PIPE if capture else None).stdout


def check(label, output):
    rows = output.splitlines()
    if len(rows) != 129:
        raise ValueError(f"{label} produced {len(rows)} rows")
    for n, row in enumerate(rows):
        want = [1-n%2, n%2, n, n%2, n, n, 3, 5, n-1 if n else 77]
        if list(map(int, row.split())) != want:
            raise ValueError(f"{label} at {n}: expected {want}, got {row}")
    print(f"{label}: 1161 observations passed", flush=True)


def main():
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as folder:
        d = Path(folder)
        body = (ROOT / "tests/ClosureExport.lean").read_text()
        (d/"Export.lean").write_text("import Zempic\n" + body +
            (ROOT / "tests/Decoded.lean.in").read_text() +
            f'\n#zempic probeHO to "{d}/Probe.hs"\n'
            f'set_option zempic.typedCore false in\n#zempic probeHO to "{d}/Legacy.hs"\n')
        (d/"Native.lean").write_text(body + """
def main : IO Unit := do
  for n in [:129] do
    IO.println (" ".intercalate ((List.range 9).map fun i => toString (probeHO n i)))
""")
        (d/"Main.hs").write_text("""module Main where
import qualified Probe as A
import qualified Probe.Exact as E
import qualified Legacy as L
import qualified Legacy.Exact as LE
import qualified Slots
import System.Environment (getArgs)
main :: IO ()
main = do
  [mode] <- getArgs
  let f = case mode of
        "auto" -> A.z_probeHO
        "legacy" -> L.z_probeHO
        "legacy-exact" -> LE.z_probeHO
        _ -> E.z_probeHO
      row n = if mode == "slots" then Slots.values n else map (f n) [0..8]
  let large = [2^64-2, 2^64-1, 2^64, 2^128]
  if mode == "slots" || all (\\n -> f n 9 == n + 2) large
    then pure () else error "callback overflow mismatch"
  mapM_ (putStrLn . unwords . map show . row) [0..128]
""")
        check("Interpreters", run("lake", "env", "lean", "--run",
                                  ROOT/"tests/HigherOrder.lean", d, capture=True))
        run("lean", "-c", d/"native.c", d/"Native.lean")
        run("leanc", "-O3", "-o", d/"native", d/"native.c")
        check("Native", run(d/"native", capture=True))
        run("lake", "env", "lean", d/"Export.lean")
        for worker in ("Fast", "Exact"):
            source = (d/"Probe"/f"{worker}.hs").read_text()
            for name in ("twiceHO", "callHO", "evenHO", "oddHO"):
                block = re.search(rf"^z_{name} :: .*?(?=\n\n|\Z)", source, re.M | re.S)
                if not block or "{- typed core -}" not in block[0] or "zap " in block[0]:
                    raise RuntimeError(f"{worker}: missing typed core for {name}")
                if name in ("evenHO", "oddHO") and "zu " in block[0]:
                    raise RuntimeError(f"{worker}: unexpected cast in {name}")
            legacy = (d/"Legacy"/f"{worker}.hs").read_text()
            if "{- typed core -}" in legacy or "(zap (zap " not in legacy:
                raise RuntimeError(f"{worker} did not exercise curried zap")
        run(ROOT/"tools/zghc", "-v0", f"-i{d}", "-outputdir", d/"obj", d/"Main.hs", "-o", d/"hs")
        for mode in ("slots", "auto", "exact", "legacy", "legacy-exact"):
            check(mode, run(d/"hs", mode, capture=True))


if __name__ == "__main__":
    main()
