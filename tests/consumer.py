"""Build a fresh downstream project from a path with spaces, outside this checkout."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tool = root / "tools/zempic"
# The starter should also work when the caller did not launch it inside Lake.
env = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
    env.pop(key, None)
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp).resolve()
    bindir = work / "local bin"
    for _ in range(2):
        subprocess.run([tool, "install", "--bin-dir", bindir], cwd=work, env=env, check=True)
    original = tool
    tool = bindir / "zempic"
    occupied = work / "occupied"
    occupied.mkdir()
    (occupied / "zempic").write_text("existing app")
    refused = subprocess.run([original, "install", "--bin-dir", occupied], capture_output=True)
    assert refused.returncode and (occupied / "zempic").read_text() == "existing app"
    dest = work / "Lean consumer"
    subprocess.run([tool, "new", dest.name], cwd=work, env=env, check=True)
    example = dest / "Example.lean"
    example.write_text(example.read_text() + "\n-- local edit\n")
    retry = subprocess.run([tool, "new", dest], cwd=work, env=env, capture_output=True)
    assert retry.returncode and b"Refusing to overwrite" in retry.stderr
    assert example.read_text().endswith("-- local edit\n")
    subprocess.run(["sh", dest / "run.sh"], cwd=work, env=env, check=True)
    assert (dest / "build/haskell.txt").read_text().splitlines() == [
        "1", "3628800", "15511210043330985984000000"]
print("ok downstream Lake project and exact fallback")
