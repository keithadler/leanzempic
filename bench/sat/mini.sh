#!/bin/sh
set -eu
mkdir -p build/sat
cd build/sat
if [ ! -d minisat ]; then git clone https://github.com/niklasso/minisat.git; fi
cd minisat
git checkout 37dc6c67e2af26379d88ce349eb9c4c6160e8543
python3 - <<'PY'
from pathlib import Path
p=Path('minisat/core/SolverTypes.h')
p.write_text(p.read_text().replace('bool sign = false);','bool sign);').replace('bool sign) { Lit p;', 'bool sign = false) { Lit p;'))
p=Path('minisat/utils/System.cc')
p.write_text(p.read_text().replace('Minisat::memUsedPeak()', 'Minisat::memUsedPeak(bool)'))
PY
c++ -O3 -DNDEBUG -std=c++11 -Wno-reserved-user-defined-literal -I. minisat/core/Solver.cc minisat/simp/Main.cc minisat/simp/SimpSolver.cc minisat/utils/Options.cc minisat/utils/System.cc -lz -o ../mini
