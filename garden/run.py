#!/usr/bin/env python3
"""Garden driver: for each program in programs.py, run it under native Lean, compile it with
leanzempic + GHC, and compare. Prints one line per program.

    python3 garden/run.py [name ...]        (default: all)

Statuses: OK (outputs equal), NATIVE (my program does not run under Lean), EMIT (leanzempic cannot
compile it; the message is shown), GHC (generated Haskell does not compile), DIFF (outputs differ),
RUNERR (the Haskell program crashed)."""
import os, subprocess, sys, re, json
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from programs import P

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
B = os.path.join(ROOT, "build", "garden")
NS = [0, 1, 2, 5, 10, 25]
# GHC optimization level for the generated code. -O0 hides bugs that only optimization exposes (a type
# mismatch in a data declaration crashed at -O1 and above), so CI uses -O1, which compiles faster than -O2.
OPT = os.environ.get("GARDEN_OPT", "-O2")

def sh(cmd, env=None, cwd=ROOT, timeout=600):
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True, cwd=cwd, env=env, timeout=timeout)
    return r.returncode, r.stdout + r.stderr

lake_env = dict(os.environ)
for line in subprocess.run(["lake", "env", "printenv"], capture_output=True, text=True, cwd=ROOT).stdout.splitlines():
    if "=" in line:
        k, v = line.split("=", 1)
        if k in ("LEAN_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"): lake_env[k] = v
lean = subprocess.run(["lake", "env", "which", "lean"], capture_output=True, text=True, cwd=ROOT).stdout.strip()
sysenv = dict(os.environ)
sysenv["PATH"] = ":".join(p for p in os.environ["PATH"].split(":") if "elan" not in p)

def split_imports(src):
    imps = [l for l in src.splitlines() if l.startswith("import ")]
    body = "\n".join(l for l in src.splitlines() if not l.startswith("import "))
    return imps, body

def one(name):
    d = os.path.join(B, name); os.makedirs(d, exist_ok=True)
    imps, body = split_imports(P[name])
    head = "import Zempic\n" + "\n".join(imps) + "\n"
    prn = "\n".join(f'  IO.println s!"{n} {{entry {n}}}"' for n in NS)
    open(f"{d}/{name}.lean", "w").write(head + body + "\n\ndef main : IO Unit := do\n" + prn + "\n")
    # GARDEN_FUSE=1 compiles the program with the list-fusion pass on; the option must be set before the
    # definitions, because the pass runs when Lean compiles them, not when #zempic prints them.
    fuse = "set_option zempic.fuse true\n" if os.environ.get("GARDEN_FUSE") == "1" else ""
    open(f"{d}/emit.lean", "w").write(head + fuse + body + f'\n\n#zempic entry to "build/garden/{name}/Out.hs"\n')
    rc, out = sh(f"{lean} --run {d}/{name}.lean", env=lake_env)
    want = "\n".join(l for l in out.splitlines() if re.match(r"^\d+ \d+$", l.strip())).strip()
    if rc != 0 or [int(line.split()[0]) for line in want.splitlines()] != NS:
        return name, "NATIVE", out.strip().splitlines()[:2]
    rc, out = sh(f"{lean} {d}/emit.lean", env=lake_env)
    if rc != 0 or "wrote" not in out:
        msgs = [l.strip() for l in out.splitlines() if l.strip()]
        i = next((k for k, l in enumerate(msgs) if "unsupported" in l), 0)
        return name, "EMIT", msgs[i:i + 4]
    prn_hs = "\n".join(f'  putStrLn ("{n} " ++ show (z_entry {n}))' for n in NS)
    open(f"{d}/Main.hs", "w").write("import Out\nimport Numeric.Natural\nmain :: IO ()\nmain = do\n" + prn_hs + "\n")
    rc, out = sh(f"ghc {OPT} -i{ROOT}/runtime -i{d} -outputdir {d}/o -o {d}/m {d}/Main.hs +RTS -M6g -RTS", env=sysenv)
    if rc != 0:
        errs = [l for l in out.splitlines() if "error" in l.lower()]
        i = next((k for k, l in enumerate(out.splitlines()) if "error" in l.lower()), 0)
        return name, "GHC", out.splitlines()[i:i + 4]
    rc, got = sh(f"{d}/m", env=sysenv)
    if rc != 0:
        return name, "RUNERR", got.strip().splitlines()[:2]
    if got.strip() != want:
        return name, "DIFF", [f"lean: {want.splitlines()}", f"hs:   {got.strip().splitlines()}"]
    return name, "OK", []

# A subset that touches every feature area, for CI (the full garden is about 15 CPU-minutes).
CI_SET = ["shared_rare_write", "shared_twice", "int_arith", "int_match", "float_math", "string_split", "string_chars", "string_pos", "str_ops",
          "str_map_any", "hashmap", "hashmap_collisions", "hashmap_str", "hashset", "array_funcs", "array_word_paths", "array_same_cap", "array_narrow_paths", "array_misc", "array_qsort",
          "subarray", "bytearray", "list_mergesort", "list_funcs", "state_monad", "except_monad",
          "state_except_stack", "hoist_set_uint8", "hoist_set_nat", "hoist_set_bool", "hoist_cell_loop_uint8", "hoist_cell_move_uint8", "hoist_push_uint8", "hoist_pop_uint8", "hoist_persist_uint8",
          "hoist_join_uint8", "hoist_join_bool", "hoist_twice_uint8", "struct_update", "typeclass", "expr_tree", "functor_tree", "vec_indexed",
          "mutual_rec", "partial_def", "deriving", "thunk_lazy", "bignum", "uint_conv", "closures",
          "variant_poly_const", "parser_monad", "early_return", "nested_loops_break"]

if __name__ == "__main__":
    names = sys.argv[1:] or (CI_SET if os.environ.get("GARDEN_SET") == "ci" else sorted(P))
    with ThreadPoolExecutor(4) as ex:
        res = list(ex.map(one, names))
    counts = {}
    for name, st, info in res:
        counts[st] = counts.get(st, 0) + 1
        print(f"{st:7} {name}")
        for l in info: print(f"          {l[:200]}")
    print(counts)
    json.dump([(n, s, i) for n, s, i in res], open(os.path.join(B, "results.json"), "w"), indent=1)
    if not names or counts.get("OK", 0) != len(names):
        sys.exit(1)
