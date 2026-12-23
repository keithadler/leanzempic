module Main where
import Extract.Exact
import Zempic.Runtime (zo)
import System.Environment
import Data.List (find)
import Numeric.Natural

manual :: Natural -> [[ZT_Lit]] -> Bool
manual _ [] = True
manual 0 _ = False
manual n f
  | any null f = False
  | Just [ZC_Lit_mk v b] <- find singletonClause f = branch v b
  | otherwise = case head (head f) of
      ZC_Lit_mk v b -> branch v b || branch v (not b)
  where
    singletonClause [_] = True
    singletonClause _ = False
    branch v b = manual (n-1)
      [ filter (\(ZC_Lit_mk x _) -> x /= v) c | c <- f,
        not (any (\(ZC_Lit_mk x y) -> x == v && y == b) c) ]

main :: IO ()
main = do
  [mode,path] <- getArgs
  h:cs <- lines <$> readFile path
  let n = read (words h !! 2)
      lit s = let i = read s :: Integer in ZC_Lit_mk (fromInteger (abs i)) (i>0)
      f = map (map lit . init . words) cs
      answer = if mode == "generated" then z_solve n (zo f) else manual n f
  putStrLn (if answer then "SAT" else "UNSAT")
