module Main where
import Search.Exact (ZT_Lit(..), z_cdSolve)
import Zempic.Runtime (zo)
import System.Environment
import qualified Manual

main :: IO ()
main = do
  [mode,path] <- getArgs
  h:cs <- lines <$> readFile path
  let n = read (words h !! 2)
      f = map (map read . init . words) cs :: [[Int]]
      lit i = ZC_Lit_mk (fromIntegral (abs i)) (i>0)
      answer = if mode == "generated" then z_cdSolve n (zo (map (map lit) f))
               else Manual.solve f
  putStrLn (case answer of 1 -> "SAT"; 2 -> "UNSAT"; _ -> "UNKNOWN")
