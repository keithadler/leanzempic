"""Generate local reproduction evidence. Human feedback is collected separately."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DIGEST = "dc4b28fd51f102fb86b93151a1ea10af4c90a5a3f3e84bce17311864518e96bf"


def clean_head():
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT):
        sys.exit("Run from a clean clone with no untracked files")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def main():
    head = clean_head()
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as folder:
        d = Path(folder)
        batteries = d / "batteries"
        if len(sys.argv) == 2:
            batteries = Path(sys.argv[1]).resolve()
        elif len(sys.argv) == 1:
            subprocess.run(["git", "clone", "--depth", "1", "--branch", "v4.36.0",
                            "https://github.com/leanprover-community/batteries.git",
                            batteries], check=True)
        else:
            sys.exit("usage: python3 tests/reproduce.py [clean-batteries-checkout]")
        subprocess.run(["tools/zempic", "doctor"], cwd=ROOT, check=True)
        for test in ("consumer", "runtime_abi"):
            subprocess.run([sys.executable, "-B", f"tests/{test}.py"], cwd=ROOT, check=True)
        report = d / "adoption.json"
        subprocess.run([sys.executable, "-B", "tests/adoption.py", batteries, report],
                       cwd=ROOT, check=True)
        data = json.loads(report.read_text())
        if (head != clean_head() or data["commit"] != head or data["tracked_changes"]
                or data["sha256"] != DIGEST or data["cases"] != 132
                or data["ghc"] != "9.14.1" or "version 4.36.0," not in data["lean"]):
            sys.exit("Candidate, tools or results do not match the release checks")
        data.update(starter="passed", runtime_abi="passed")
        result = build / f"reproduction-{head}.json"
        report.write_text(json.dumps(data, indent=2) + "\n")
        report.replace(result)
        print(f"Local evidence saved to {result}. No report was sent.")


if __name__ == "__main__":
    main()
