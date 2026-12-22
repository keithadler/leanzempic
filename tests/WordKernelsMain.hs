module Main where

import Control.Monad (forM_, unless)
import WordKernels

main :: IO ()
main = do
  let vals = [0,1,2,3,4,5,2^32,2^64-1,2^64,2^101]
  -- The batch wrapper preserves order, duplicates and partial final chunks.
  let tuples = [(x,y,z,x) | x <- vals, y <- vals, z <- vals]
      reference = [a*b+c*d | (a,b,c,d) <- tuples]
  forM_ [-1,0,1,4,17,1024] $ \grain -> do
    unless (null (batch_z_zeroK grain []) &&
            batch_z_zeroK grain vals == map (==0) vals &&
            batch_z_dotK grain tuples == reference) $
      error ("batch mismatch at grain " ++ show grain)
  -- Empty and singleton tables take the generic branch. The empty case
  -- returns the residual index, including after one or two consumed keys.
  forM_ [0..3] $ \len -> forM_ vals $ \i -> do
    let t = foldr ZC_EnvK_put ZC_EnvK_nil (replicate len (ZC_AffineK_mk 1 42))
        ZC_AffineK_mk _ value = z_atK t i
        expected = if i < fromIntegral len then 42 else i - fromIntegral len
    unless (value == expected && z_addK t (ZC_KeysK_more i ZC_KeysK_nil) == expected + 7) $
      error (show (len,i))
  forM_ vals $ \a -> forM_ vals $ \b -> do
    let entries = [(a,b),(b,a),(1,2),(3,4)]
        t = foldr (ZC_EnvK_put . uncurry ZC_AffineK_mk) ZC_EnvK_nil entries
        entry [] i = (1,i)
        entry (e:_) 0 = e
        entry (_:es) i = entry es (i-1)
        step i (x,y) = let (m,d) = entry entries i in (m*x,m*y+d)
    forM_ vals $ \i -> do
      let keys = [i,0,1,2,i,3]
          w = foldr ZC_KeysK_more ZC_KeysK_nil keys
          ZC_AffineK_mk u v = z_atK t i
          ZC_AffineK_mk x y = z_foldK t w
          ZC_AffineK_mk _ alt = z_otherK t i
      unless ((u,v) == entry entries i &&
              (x,y) == foldr step (1,0) keys &&
              z_addK t w == 7 + sum (map (snd . entry entries) keys) &&
              z_dotK a i b a == a*i + b*a &&
              alt == (if i == 0 then b else i+4)) $
        error (show (a,b,i))
  putStrLn "ok exact Nat kernels (1000 arithmetic and 40 short-table cases)"
