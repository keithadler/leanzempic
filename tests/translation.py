"""Compare compiled Lean, auto and exact code with a separate bytes model."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
build = ROOT / 'build'
build.mkdir(exist_ok=True)
N = 4096


def fingerprint(data):
    value = 1
    for b in data:
        value = value * 257 + b
    return value


def reference(n):
    a = bytes([0, 255, 128, n % 256])
    dst = a if n // 512 % 2 == 0 else bytes([254, 1])
    i, j, length = n % 8, n // 8 % 8, n // 64 % 8
    chunk = a[i:i+length]
    c = dst[:j] + chunk + dst[j+len(chunk):]
    d = c[1:6] + a
    saved = bytes([17]) + c[1:] if c else c
    v = bytes([42]) + c[1:] if c else c
    r = (fingerprint(c) * 2 + (c == dst)) * 2 + (c == a)
    for bits, value in [(80, d), (72, saved), (72, v), (40, a), (40, dst)]:
        r = (r << bits) + fingerprint(value)
    return str(r)


def small(n):
    a = bytes([0, 255, 128, n % 256])
    i, j, length = n % 8, n // 8 % 8, n // 64 % 8
    chunk = a[i:i+length]
    b = a[:j] + chunk + a[j+len(chunk):]
    r = len(b)
    for v in b:
        r = (r * 257 + v) % 1000000007
    return str(r)


def run(*args, capture=False):
    return subprocess.run(args, cwd=ROOT, check=True, timeout=900, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    expected = [reference(i) + " " + small(i) for i in range(N)]
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        d = Path(tmp)
        body = (ROOT/'tests/Bytes.lean').read_text()
        (d/'Native.lean').write_text(body + f"""
def main : IO Unit := do
  for i in [0:{N}] do IO.println s!"{{byteCase i}} {{byteSmall i}}"
""")
        (d/'Export.lean').write_text('import Zempic\n' + body + f'\n#zempic byteCase byteSmall to "{d}/Bytes.hs"\n')
        (d/'Main.hs').write_text(f"""module Main where
import qualified Bytes as A
import qualified Bytes.Exact as E
import qualified Bytes.Fast as F
import System.Environment (getArgs)
main :: IO ()
main = do
  [mode] <- getArgs
  let large = if mode == "auto" then A.z_byteCase else E.z_byteCase
      small = if mode == "auto" then fromIntegral . F.z_byteSmall . fromIntegral else E.z_byteSmall
  mapM_ (\\i -> putStrLn (show (large i) ++ " " ++ show (small i))) [0..{N-1}]
""")
        run('lean', '-c', d/'native.c', d/'Native.lean')
        run('leanc', '-O3', '-o', d/'native', d/'native.c')
        run('lake', 'env', 'lean', d/'Export.lean')
        run(ROOT/'tools/zghc', '-v0', f'-i{d}', '-outputdir', d/'obj', d/'Main.hs', '-o', d/'hs')
        for mode in ('native', 'auto', 'exact'):
            cmd = [d/'native'] if mode == 'native' else [d/'hs', mode]
            got = run(*cmd, capture=True).splitlines()
            if len(got) != N:
                raise RuntimeError(f'{mode}: expected {N} lines, got {len(got)}')
            for i, (a, b) in enumerate(zip(expected, got)):
                if a != b:
                    raise ValueError(f'{mode}: byteCase {i}, expected {a}, got {b}')
            print(f'{mode}: {N} byte-array cases agreed with Python', flush=True)


if __name__ == '__main__':
    main()
