{-# LANGUAGE BangPatterns #-}
module Main where

import Checker (ZT_Chain(..), ZT_Rules(..), z_sweep, z_grid)
import Control.Exception (evaluate)
import Control.Monad (forM_)
import GHC.Clock (getMonotonicTimeNSec)
import Numeric.Natural (Natural)
import System.Environment (getArgs)

-- Share strict input types only. The reference uses no generated arithmetic or logic.
check :: Natural -> Natural -> Natural -> ZT_Rules -> Bool
check !x !y !z = go
  where
    cost = sumWord 0
    sumWord !acc ZC_Chain_nil = acc
    sumWord !acc (ZC_Chain_a w) = sumWord (acc + x) w
    sumWord !acc (ZC_Chain_b w) = sumWord (acc + y) w
    sumWord !acc (ZC_Chain_c w) = sumWord (acc + z) w
    go ZC_Rules_nil = True
    go (ZC_Rules_rule l r rest) = cost r < cost l && go rest

type Sweep = ZT_Rules -> Natural -> Natural -> Natural -> Natural -> Natural -> Natural

manual :: Sweep
manual rs !x !y !z = loop
  where
    loop !acc 0 = acc
    loop !acc n =
      let k = n - 1
      in loop (if check (x+k) (y+k) (z+k) rs then acc+1 else acc) k

manualGrid :: Sweep
manualGrid rs !x !y !z = loop
  where
    loop !acc 0 = acc
    loop !acc n =
      let k = n - 1
          ok = check (x + k `div` 256) (y + k `div` 16 `mod` 16) (z + k `mod` 16) rs
      in loop (if ok then acc+1 else acc) k

wordOf :: String -> ZT_Chain
wordOf = foldr symbol ZC_Chain_nil
  where
    symbol 'a' = ZC_Chain_a
    symbol 'b' = ZC_Chain_b
    symbol 'c' = ZC_Chain_c
    symbol _ = error "invalid symbol"

rule :: String -> ZT_Rules -> ZT_Rules
rule s = case break (== '>') s of
  (l, '>':r) -> ZC_Rules_rule (wordOf l) (wordOf r)
  _ -> error "bad rule"

main :: IO ()
main = do
  (mode:path:opts) <- getArgs
  let run = case (mode, opts) of
        ("generated", ["grid"]) -> z_grid
        ("manual", ["grid"]) -> manualGrid
        ("generated", []) -> z_sweep
        ("manual", []) -> manual
        _ -> error "expected generated or manual"
  input <- readFile path
  forM_ (lines input) $ \line -> do
    let a:b:c:n:rules = words line
    [x,y,z,count] <- mapM (evaluate . read) [a,b,c,n]
    rs <- evaluate (foldr rule ZC_Rules_nil rules)
    start <- getMonotonicTimeNSec
    result <- evaluate (run rs x y z 0 count)
    stop <- getMonotonicTimeNSec
    putStrLn (show result ++ " " ++ show (stop-start))
