import SatBench

-- Canonical DIMACS, one zero-terminated clause per line.
def main (args : List String) : IO Unit := do
  let lines := (← IO.FS.lines args.head!).toList
  let n := ((lines.head!.splitOn " ")[2]!).toNat!
  let f := lines.tail!.map fun s => ((s.splitOn " ").dropLast).map fun w =>
    let i := w.toInt!
    Lit.mk i.natAbs (i > 0)
  IO.println (if solve n f then "SAT" else "UNSAT")
