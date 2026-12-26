"""Check optimized, polymorphic runtime laws and a type-correct negative control."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ABI = ROOT / "tests/abi"


def compile_laws(source, out):
    return subprocess.run(
        [ROOT / "tools/zghc", "--make", "-v0", "-fforce-recomp", "-dcore-lint",
         "-package", "ghc", "-dynamic-too", f"-i{ABI}", "-outputdir", out, source],
        cwd=ROOT, text=True, timeout=180, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    source = ABI / "Laws.hs"
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        check = compile_laws(source, d / "good")
        if check.returncode or "Checked runtime ABI normal forms" not in check.stdout:
            raise RuntimeError(f"Core checks failed or did not run\n{check.stdout}")
        # This still typechecks because zap erases both operand types.
        bad = d / "Laws.hs"
        bad.write_text(source.read_text().replace(
            "zap (zap (zo f) (zo x)) (zo y)", "zap (zap (zo f) (zo y)) (zo x)", 1))
        check = compile_laws(bad, d / "bad")
        if not check.returncode or "ABI mismatch: apply2 " not in check.stdout:
            raise RuntimeError(f"Expected rejection of reversed arguments\n{check.stdout}")
        print("Seven optimized runtime laws passed and reversed arguments were rejected")


if __name__ == "__main__":
    main()
