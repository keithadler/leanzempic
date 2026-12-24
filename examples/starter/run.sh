#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build leanzempic/Zempic Example
# Run the export command every time, even if Lake cached the library.
lake env lean Export.lean
lake env lean --run Reference.lean > build/lean.txt
@ZGHC@ -ibuild -outputdir build/obj Main.hs -o build/main
build/main > build/haskell.txt
diff -u build/lean.txt build/haskell.txt
cat build/haskell.txt
echo 'Lean and Haskell agree.'
