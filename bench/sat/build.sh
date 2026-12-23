#!/bin/sh
# Run from the repository root.
set -eu
mkdir -p build/sat
lake build Zempic
lake env lean bench/sat/SatBench.lean
lake build satbench
lake env lean bench/sat/Proof.lean
ghc -O2 -iruntime -ibuild/sat -outputdir build/sat bench/sat/Main.hs -o build/sat/check
sh bench/sat/mini.sh
lake build cdcl
if [ ! -f build/sat/Search/Exact.hs ] || [ ! -f build/sat/Search/Fast.hs ]; then lake env lean bench/sat/Cdcl.lean; fi
lake env lean bench/sat/Sound.lean
ghc -O2 -rtsopts -with-rtsopts="-A16m -O256m" -iruntime -ibench/sat -ibuild/sat -outputdir build/sat/cobj bench/sat/CdMain.hs -o build/sat/cdcheck
