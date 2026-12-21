#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
mkdir -p build/termination
# Lake may cache the Lean module even if generated files were cleaned.
if [ ! -f build/termination/Checker.hs ]; then
  lake build Zempic
  lake env lean bench/termination/Termination.lean
fi
lake build termination
ghc -O2 -iruntime -ibuild/termination -outputdir build/termination \
  bench/termination/Main.hs -o build/termination/check
