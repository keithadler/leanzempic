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
  forM_ [0,1,2,255,256] $ \scale -> forM_ [0,1,255] $ \bias -> do
    let entries = [(scale,if i == 7 then bias else 0) | i <- [0..7]]
        t = foldr (ZC_EnvK_put . uncurry ZC_AffineK_mk) ZC_EnvK_nil entries
        keys = take 40 (cycle [0..7])
        step i (x,y) = let (a,b) = entries !! i in (a*x+b*y+b,a*y+x)
        ZC_PairK_mk u v = z_pairK t (foldr (ZC_KeysK_more . fromIntegral) ZC_KeysK_nil keys)
    unless ((u,v) == foldr step (0,1) keys) $ error "zero propagation"
  -- Check packed lanes, residual indices and exact restart on overflow.
  forM_ [7,8,9,16] $ \len -> forM_ [0,1,255,256,2^100] $ \scale -> do
    let entries = take len [(scale,255-i) | i <- [0..15]]
        t = foldr (ZC_EnvK_put . uncurry ZC_AffineK_mk) ZC_EnvK_nil entries
        entry [] k = (1,k)
        entry (e:_) 0 = e
        entry (_:es) k = entry es (k-1)
        step k (x,y) = let (a,b) = entry entries k in (a*x,a*y+b)
    forM_ [[],[0..7],[7,0,4,2],[8,9],[2^100],replicate 40 7] $ \keys -> do
      let w = foldr ZC_KeysK_more ZC_KeysK_nil keys
          ZC_AffineK_mk x y = z_foldK t w
      unless ((x,y) == foldr step (1,0) keys &&
              z_addK t w == 7 + sum (map (snd . entry entries) keys) &&
              z_allZeroK t == (scale == 0)) $
        error (show (len,scale,keys))
  let late = replicate 8 (ZC_AffineK_mk 0 1) ++ [ZC_AffineK_mk 1 1]
  unless (not (z_allZeroK (foldr ZC_EnvK_put ZC_EnvK_nil late))) $
    error "predicate ignored the uncached tail"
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
  putStrLn "ok exact Nat kernels (1000 arithmetic plus 120 packed, 15 zero-column and 40 short-table cases)"
