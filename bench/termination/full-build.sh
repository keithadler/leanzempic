#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
mkdir -p build/termination/full
if ! grep -q "^batch_z_searchC ::" build/termination/FullCheck.hs 2>/dev/null; then
  lake build Zempic
  lake env lean bench/termination/Full.lean
fi
lake build fullcheck
ghc -O2 -iruntime -ibuild/termination -outputdir build/termination/full \
  bench/termination/FullMain.hs -o build/termination/full/check +RTS -M5g -RTS
ghc -O2 -threaded -rtsopts -iruntime -ibuild/termination -outputdir build/termination/full \
  bench/termination/FullMain.hs -o build/termination/full/check-batch +RTS -M5g -RTS
c++ -O3 -std=c++17 bench/termination/plan.cpp -o build/termination/full/plan
c++ -O3 -std=c++17 bench/termination/cube.cpp -o build/termination/full/cube
c++ -O3 -std=c++17 bench/termination/tune2.cpp -o build/termination/full/tune
c++ -O3 -std=c++17 bench/termination/tune.cpp -o build/termination/full/tune3
c++ -O3 -std=c++17 bench/termination/loops.cpp -o build/termination/full/loops
c++ -O3 -std=c++17 bench/termination/priority.cpp -o build/termination/full/priority
c++ -O3 -std=c++17 bench/termination/cycles.cpp -o build/termination/full/cycles
c++ -O3 -std=c++17 bench/termination/affine.cpp -o build/termination/full/affine
c++ -O3 -std=c++17 bench/termination/substitute.cpp -o build/termination/full/substitute
c++ -O3 -std=c++17 bench/termination/parser.cpp -o build/termination/full/parser
