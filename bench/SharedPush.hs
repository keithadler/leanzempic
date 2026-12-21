-- Run from the project root with ghc -O2 -iruntime bench/SharedPush.hs
-- and use +RTS -s to compare allocation for appending to full shared arrays.
module Main (main) where

import Control.Monad (foldM)
import Unsafe.Coerce (unsafeCoerce)
import qualified Zempic.Arr as A

main :: IO ()
main = do
  let n = 131072
  base <- A.aReplicateK 5 n (unsafeCoerce (7 :: Word))
  let append acc x = do
        copy <- A.aShare base
        result <- A.aPushUW copy x
        first <- A.aGet result 0 undefined
        lastValue <- A.aGet result n undefined
        let total = acc + unsafeCoerce first + unsafeCoerce lastValue :: Word
        total `seq` pure total
  checksum <- foldM append 0 [1..128]
  print checksum
