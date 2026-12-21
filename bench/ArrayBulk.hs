-- Copyright 2026 Keith Adler. Licensed under the Apache License, Version 2.0.
-- Exercise full-buffer operations separately from Lean code generation.
module Main (main) where

import Data.List (foldl')
import System.Environment (getArgs)
import Unsafe.Coerce (unsafeCoerce)
import qualified Zempic.Arr as A

main :: IO ()
main = do
  [mode, size] <- getArgs
  let n = read size
      word x = unsafeCoerce x :: Word
  case mode of
    "list" -> do
      array <- A.aRangeW n
      xs <- A.aToList array
      print (foldl' (\acc x -> acc + word x) 0 xs)
    "fill" -> do
      array <- A.aReplicateK 5 n (unsafeCoerce (42 :: Word))
      x <- A.aGet array (n - 1) (unsafeCoerce (0 :: Word))
      print (word x)
    _ -> fail "expected list or fill"
