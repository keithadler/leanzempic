{-# LANGUAGE BangPatterns #-}
module Main where

import Lrat.Fast (ZT_ProofLine(..), z_checkLR)
import Zempic.Runtime (zo)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as C
import qualified Data.ByteString.Unsafe as U
import System.Environment (getArgs)
import System.Exit (exitFailure)

-- Canonical DIMACS and text LRAT, one space between tokens. Bound input
-- fields to 32 bits on a 64-bit host so doubling literal indices is safe.
{-# INLINE decimal #-}
decimal :: B.ByteString -> Int -> (Word, Int)
decimal s start = go start 0
  where
    !end = B.length s
    go !i !x
      | i >= end = finish i x
      | otherwise = case U.unsafeIndex s i of
          32 -> finish i x
          b | b-48 <= 9 && x <= 429496729 -> go (i+1) (10*x + fromIntegral (b-48))
            | otherwise -> error "bad decimal"
    finish i x
      | i > start && x <= 4294967295 = (x,i)
      | otherwise = error "invalid or oversized field"

-- Clause order is immaterial. Accumulate strictly so the clause database
-- retains neither token slices nor suspended conversions.
clause :: Word -> B.ByteString -> Int -> ([Word], Int)
clause n s = go []
  where
    go !acc !i =
      let neg = B.index s i == 45
          (!x,!j) = decimal s (if neg then i+1 else i)
          !l = 2*x + if neg then 1 else 0
      in if x == 0 && not neg then (acc,j)
         else if x == 0 || x > n then error "bad literal"
         else go (l:acc) (j+1)

-- Keep hints in proof order. The generated replay loop consumes them once.
hints :: B.ByteString -> Int -> [Word]
hints s i = case decimal s i of
  (0,j) | j == B.length s -> []
        | otherwise -> error "extra hint fields"
  (x,j) -> x : hints s (j+1)

row :: Word -> B.ByteString -> ZT_ProofLine
row n s = case decimal s 0 of
  (i,j)
    | B.index s (j+1) == 100 && B.index s (j+2) == 32 ->
        ZC_ProofLine_mk 0 (zo ([] :: [Word])) (zo (hints s (j+3)))
    | i > 0 -> case clause n s (j+1) of
        (ls,k) -> ZC_ProofLine_mk i (zo ls) (zo (hints s (k+1)))
    | otherwise -> error "invalid addition id"

main :: IO ()
main = do
  [cnf,proof] <- getArgs
  h:cs <- C.lines <$> B.readFile cnf
  ps <- C.lines <$> B.readFile proof
  let ["p","cnf",v,c] = words (C.unpack h)
      n = read v :: Integer
      -- Parse even clauses never cited in the proof. Check the declared
      -- count as the generated fold builds the table in a single pass.
      originals 0 [] = []
      originals k (s:ss) | k > 0 = case clause (fromInteger n) s 0 of
        (ls,j) | j == B.length s -> ls : originals (k-1) ss
        _ -> error "extra clause fields"
      originals _ _ = error "incorrect clause count"
  if maxBound > (4294967295 :: Word) && n >= 0 && n <= 4294967295
     && (read c :: Integer) >= 0 && (read c :: Integer) <= 4294967295
     && z_checkLR (fromInteger n) (zo (originals (read c :: Int) cs)) (zo (map (row (fromInteger n)) ps))
    then putStrLn "s VERIFIED"
    else putStrLn "s REJECTED" >> exitFailure
