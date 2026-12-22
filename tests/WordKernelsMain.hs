module Main where

import Control.Monad (forM_, unless)
import WordKernels

main :: IO ()
main = do
  let vals = [0,1,2,3,4,5,2^32,2^64-1,2^64,2^101]
  let pack = foldr ZC_KeysK_more ZC_KeysK_nil
      unpack ZC_KeysK_nil = []
      unpack (ZC_KeysK_more x xs) = x : unpack xs
      rows = [[],[63,7],[64],[2^100],[0],[63]]
      table = foldr (\xs -> ZC_RowsK_add (pack xs) (pack [3])) ZC_RowsK_done rows
  forM_ (vals ++ [7,62,63,64,65,2^100]) $ \i -> do
    unless (z_containsK i table == elem i [0,63,64,2^100]) $ error "membership"
    unless (z_unguardedK 0 i == 2*i*i) $ error "nonzero branch"
    unless (z_guardK i i == (if i == 0 then 0 else i+2*i*i)) $ error "guard"
  forM_ [[],vals,take 10000 (cycle vals)] $ \xs ->
    unless (unpack (z_reverseK (pack xs)) == reverse xs &&
            unpack (z_keepK (pack xs)) == xs) $ error "reverse"
  forM_ [0,1,2,255,2^30-1,2^30,2^64-1,2^100] $ \n -> do
    let entries = [(n,7),(2,1),(5,4),(0,n)] ++ replicate 4 (3,2)
        t = foldr (ZC_EnvK_put . uncurry ZC_AffineK_mk) ZC_EnvK_nil entries
        get i = entries !! fromIntegral i
        shear i (a,b,c) = let (x,y) = get i in (a+x,b+x*c,c+y)
        wide i xs = let (x,y) = get i in zipWith (\a b -> x*a+y*b) xs (drop 1 (cycle xs))
    forM_ [[],[0],[0,1,2,3],[3,2,1,0],take 40 (cycle [0,1,7])] $ \ks -> do
      let ZC_TripleK_mk a b c = z_shearK t (pack ks)
          ZC_WideK_mk d e f g h j = z_wideK t (pack ks)
      unless ((a,b,c) == foldr shear (0,0,0) ks && [d,e,f,g,h,j] == foldr wide [1..6] ks) $
        error ("composition or checked block " ++ show (n,ks))
  let indexed = ZC_IndexK_mk (pack [2^100]) (pack [10..4110])
  forM_ [0,1,4095,4096,4101,2^101] $ \i -> do
    let left = if i == 0 then 2^100 else i-1+17
        right = if i <= 4100 then i+10 else i-4101+17
    unless (z_sumAtK indexed i == left+right) $ error "indexed projection"
  let affine = foldr ZC_EnvK_put ZC_EnvK_nil (replicate 8 (ZC_AffineK_mk 255 9))
  forM_ [[],[8],[2^100]] $ \suffix -> do
    let keys = replicate 32 0 ++ suffix
        step i (a,b) = if i < 8 then (255*a,255*b+9) else (a,b+i-8)
        ZC_AffineK_mk x y = z_foldK affine (pack keys)
    unless ((x,y) == foldr step (1,0) keys) $ error "exact affine continuation"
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
