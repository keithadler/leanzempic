"""Run both sides of captured_loop as Lean and generated Haskell."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = list(range(35)) + [48, 63, 64, 65, 96, 127, 128]


def expected(k):
    saved = tuple(range(3 + k % 13))
    a = list(saved)
    z = 7
    for n in range(4 * k, 0, -1):
        i = n % len(saved)
        v = saved[i]
        z = (z * 257 + v * 17 + a[i]) % 1000000007
        if n % 4 == 0:
            a.append(v + n)
        elif n % 4 == 1:
            a[i] = v + n
        elif n % 4 == 2:
            a[i], a[-1] = a[-1], a[i]
        else:
            a.pop()
    for y in a:
        z = (z * 257 + y) % 1000000007
    return f"{z} {z}"


def run(*cmd, capture=False):
    return subprocess.run(cmd, cwd=ROOT, text=True, check=True, timeout=600,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as folder:
        d = Path(folder)
        body = (ROOT / "tests/Captured.lean").read_text()
        (d/"Reference.lean").write_text(body + f"""
def main : IO Unit := do
  for k in {CASES} do IO.println s!"{{capturedCase k}} {{reversedCase k}}"
""")
        (d/"Export.lean").write_text("import Zempic\n" + body +
            f'\n#zempic capturedCase reversedCase to "{d}/Captured.hs"\n')
        (d/"Main.hs").write_text(f"""module Main where
import qualified CapturedRuntime
import qualified Captured as A
import qualified Captured.Exact as E
import System.Environment (getArgs)
main :: IO ()
main = do
  [mode] <- getArgs
  let (f,g) = if mode == "auto" then (A.z_capturedCase, A.z_reversedCase)
              else (E.z_capturedCase, E.z_reversedCase)
  if mode == "auto" then mapM_ CapturedRuntime.check {CASES} else pure ()
  sequence_ [putStrLn (show (f k) ++ " " ++ show (g k)) | k <- {CASES}]
""")
        run("lake", "env", "lean", d/"Export.lean")
        run(ROOT/"tools/zghc", "-v0", f"-i{d}", "-itests", "-outputdir", d/"obj", d/"Main.hs", "-o", d/"hs")
        for mode in ("lean", "auto", "exact"):
            cmd = ["lake", "env", "lean", "--run", d/"Reference.lean"] if mode == "lean" else [d/"hs", mode]
            rows = run(*cmd, capture=True).splitlines()
            if mode == "auto":
                print(f"boxed and Word runtime traces: {8 * sum(CASES)} edits passed")
            if len(rows) != len(CASES):
                raise RuntimeError(f"{mode} produced {len(rows)} rows, expected {len(CASES)}")
            for k, row in zip(CASES, rows):
                if row != expected(k):
                    raise ValueError(f"{mode} at {k}: expected {expected(k)}, got {row}")
            print(f"{mode}: {len(rows)} pairs passed", flush=True)


if __name__ == "__main__":
    main()
