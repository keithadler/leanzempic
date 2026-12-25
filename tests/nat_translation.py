"""Check native Lean, auto fallback and exact Haskell against unbounded integers."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VALUES = [0, 1, 2, 17, 63, 64, 65, 127, 128, 129, 2**63-1, 2**63,
          2**64-1, 2**64, 2**64+1, 2**128+3]


def oracle(x, y):
    a = (x+y)*max(0, x-y) + (x//y if y else 0) + (x%y if y else x)
    return f"{a} {x >> y}"


def run(*args, capture=False):
    return subprocess.run(args, check=True, cwd=ROOT, timeout=300, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    cases = [(x, y) for x in VALUES for y in VALUES]
    body = (ROOT / "tests/NatTranslation.lean").read_text()
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        d = Path(tmp)
        (d / "Native.lean").write_text(body + f"""
def main : IO Unit := do
  let values : List Nat := {VALUES}
  for x in values do
    for y in values do
      IO.println s!"{{natCase x y}} {{shiftCase x y}}"
""")
        (d / "Export.lean").write_text("import Zempic\n" + body +
            f'\n#zempic natCase shiftCase to "{d}/Arithmetic.hs"\n')
        (d / "Main.hs").write_text(f"""module Main where
import qualified PrintedFast as W
import qualified PrintedExact as N
import Zempic.Auto (tryFast)
import qualified Arithmetic as A
import qualified Arithmetic.Exact as E
import System.Environment (getArgs)
main :: IO ()
main = do
  [mode] <- getArgs
  let (arith, shr) = if mode == "auto" then (A.z_natCase, A.z_shiftCase)
                     else (E.z_natCase, E.z_shiftCase)
      values = {VALUES}
  if mode == "printed"
    then mapM_ print (zipWith (tryFast fromIntegral) W.values N.values)
    else sequence_ [putStrLn (show (arith x y) ++ " " ++ show (shr x y)) | x <- values, y <- values]
""")
        run("lean", "-c", d/"native.c", d/"Native.lean")
        run("leanc", "-O3", "-o", d/"native", d/"native.c")
        run("lake", "env", "lean", d/"Export.lean")
        run("lake", "env", "lean", "--run", ROOT/"tests/Printed.lean", d)
        run(ROOT/"tools/zghc", "-v0", f"-i{d}", "-outputdir", d/"obj", d/"Main.hs", "-o", d/"hs")
        printed = run(d/"hs", "printed", capture=True).splitlines()
        if len(printed) != 9 or printed != (d/"answers").read_text().splitlines():
            raise ValueError(f"printed expressions disagree with Lean: {printed}")
        print("GHC evaluated all 9 printed expressions correctly")
        for mode in ("native", "auto", "exact"):
            cmd = [d/"native"] if mode == "native" else [d/"hs", mode]
            rows = run(*cmd, capture=True).splitlines()
            if len(rows) != len(cases):
                raise RuntimeError(f"{mode}: expected {len(cases)} rows, got {len(rows)}")
            for (x, y), row in zip(cases, rows):
                expected = oracle(x, y)
                if row != expected:
                    raise ValueError(f"{mode} ({x}, {y}): expected {expected}, got {row}")
            print(f"{mode}: {len(cases)} Nat cases passed")


if __name__ == "__main__":
    main()
