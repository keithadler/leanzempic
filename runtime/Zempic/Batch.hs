{-# LANGUAGE BangPatterns #-}
-- Copyright 2026 Keith Adler. Licensed under the Apache License, Version 2.0.
module Zempic.Batch (mapBatch) where

import GHC.Conc (par)

-- Finite batches of independent pure scalar calls. A spark evaluates an
-- entire chunk, including each result, rather than only its list spine.
-- Spark the remaining chunks before the caller demands the first one.
mapBatch :: Int -> (a -> b) -> [a] -> [b]
mapBatch grain f xs = concat (launch xs [])
  where
    !width = max 1 grain
    launch [] acc = reverse acc
    launch ys acc =
      let (chunk, rest) = splitAt width ys
          output = strictMap chunk
      in output `par` launch rest (output:acc)
    strictMap [] = []
    strictMap (y:ys) =
      let !z = f y
          !zs = strictMap ys
      in z:zs
{-# INLINE mapBatch #-}
