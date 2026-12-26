-- Drive the actual IORef runtime with the same edit schedule as Captured.lean.
-- Read the captured snapshot and the current buffer in turn after every edit.
module CapturedRuntime (check) where

import Control.Monad (foldM, forM_, unless)
import qualified Zempic.Arr as A
import Zempic.Runtime (zo)

check :: Int -> IO ()
check k = forM_ [0,5] $ \kind -> do
  let size = 3 + k `mod` 13
      saved = [0 .. fromIntegral size - 1] :: [Word]
  empty <- A.aEmptyK kind size
  root <- foldM (\a v -> A.aPushU a (zo v)) empty saved
  let verify n label a xs = do
        actual <- mapM (\i -> A.aGetW a i maxBound) [0 .. A.aLength a - 1]
        unless (actual == xs) $
          fail (show (kind,k,n,label,actual,xs))
      snapshot n = verify n "captured" root saved
      loop 0 _ _ = snapshot 0
      loop n a xs = do
        let i = n `mod` size
            v = saved !! i + fromIntegral n
            replace y = take i xs ++ [y] ++ drop (i+1) xs
        (b,ys) <- case n `mod` 4 of
          0 -> do b <- A.aPush a (zo v)
                  return (b,xs ++ [v])
          1 -> do b <- A.aSet a i (zo v)
                  return (b,replace v)
          2 -> do b <- A.aSwap a i (length xs - 1)
                  return (b,init (replace (last xs)) ++ [xs !! i])
          _ -> do b <- A.aPop a
                  return (b,init xs)
        snapshot n
        verify n "current" b ys
        loop (n-1) b ys
  loop (4*k) root saved
