#!/usr/bin/env python3
"""Check adapter answers against the upstream fixtures. Exit nonzero on disagreement."""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
UP = HERE / "upstream"
BASE = 1 << 40
NAMES = ("binarytrees", "const_fold", "deriv", "qsort", "rbmap", "rbmap_checkpoint", "unionfind")


def fixture(name):
    arg = int((UP / f"{name}.lean.args").read_text().split()[0])
    if name == "rbmap_checkpoint":
        # No published answer. At interval 10 the map includes one extra final snapshot.
        return arg, ((arg + 9) // 10 + 1) * BASE + (arg + 9) // 10
    text = (UP / f"{name}.lean.expected.out").read_text()
    if name == "qsort":
        if text.strip():
            raise ValueError("upstream qsort expected output must be empty")
        return arg, arg * arg
    if name == "rbmap":
        return arg, int(text)
    if name == "unionfind":
        return arg, int(text.split()[1])
    if name == "const_fold":
        if arg != 15:
            raise ValueError("const_fold adapter requires upstream depth 15")
        arg, values = 1, text.split()
    else:
        label = {"binarytrees": "check", "deriv": "count"}[name]
        values = re.findall(label + r":\s*(\d+)", text)
    if not values:
        raise ValueError(f"missing expected values for {name}")
    result = 0
    for value in values:
        result = result * BASE + int(value)
    return arg, result


def check(exe, arg, expected):
    out = subprocess.check_output([exe, str(arg)], text=True, timeout=180).strip()
    if out != str(expected):
        raise ValueError(f"{exe} {arg}: expected {expected}, got {out!r}")


if __name__ == "__main__":
    for name in sys.argv[1:] or NAMES:
        arg, expected = fixture(name)
        for binary in ("native", "default/m", "recommended/m"):
            check(HERE / "out" / name / binary, arg, expected)
        print(f"{name} at {arg} matched on all three builds")
