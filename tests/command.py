"""Exercise the real command elaborator and verify its filesystem effects."""
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
build = root / "build"
build.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=build) as tmp:
    d = Path(tmp).relative_to(root)
    (root / d / "Blocked").mkdir()
    (root / d / "Blocked/Exact.hs").mkdir()
    for rel in ("Blocked.hs", "Blocked/Fast.hs", "Blocked.core"):
        (root / d / rel).write_text("last good build")
    src = d / "Diagnostics.lean"
    (root / src).write_text(f'''import Zempic
def twice (n : Nat) := n + n
#zempic twice to "{d}/Out.hs"
#zempic twice to "{d}/Out.hs"
#zempic twice to "{d}/One.hs" mode exact
#zempic twice twice to "{d}/Duplicate.hs"
#zempic twice to "{d}/wrong-name.hs"
#zempic twice to "{d}/Unexpected.lean"
#zempic twice to "{d}/Bad.Path.hs"
#zempic twice to "{d}/Mode.hs" mode invalid
#zempic twice to "{d}/Blocked.hs"
''')
    run = subprocess.run(["lake", "env", "lean", src], cwd=root, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode == 0:
        raise RuntimeError("expected invalid commands to fail")
    for message, count in [("duplicate export", 1), ("invalid output", 3),
                           ("unknown mode", 1), ("expected a file at", 1)]:
        if run.stdout.count(message) != count:
            raise RuntimeError(run.stdout)
    for rel in ("Blocked.hs", "Blocked/Fast.hs", "Blocked.core"):
        assert (root / d / rel).read_text() == "last good build", rel
    for rel in ("Out.hs", "Out/Fast.hs", "Out/Exact.hs", "Out.core", "One.hs", "One.core"):
        assert (root / d / rel).stat().st_size, rel
    assert {p.name for p in (root/d).iterdir()} == {
        "Out.hs", "Out.core", "Out", "One.hs", "One.core", "Diagnostics.lean",
        "Blocked", "Blocked.hs", "Blocked.core"}
print("ok command diagnostics, repeated emission and blocked output")
