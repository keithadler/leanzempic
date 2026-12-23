module Main where
import qualified Search.Fast as Fast
import Control.Exception (evaluate, catch)
import Zempic.Nat.Word (ZOverflow(..))
import Search.Exact (ZT_Lit(..), z_cdSolve)
import Zempic.Runtime (zo)
import System.Environment
import qualified Data.ByteString.Char8 as B
import qualified Manual

-- Input has already been checked and normalized to single-space DIMACS.
clause :: (Int -> a) -> B.ByteString -> [a]
clause lit s = case B.readInt s of
  Just (0,rest) | B.null rest -> []
  Just (i,rest) | i /= 0 -> lit i : clause lit (B.drop 1 rest)
  _ -> error "expected a canonical DIMACS clause"

main :: IO ()
main = do
  [mode,path] <- getArgs
  h:cs <- B.lines <$> B.readFile path
  let n = read (words (B.unpack h) !! 2)
      lit i = ZC_Lit_mk (fromIntegral (abs i)) (i>0)
      fast i = Fast.ZC_Lit_mk (fromIntegral (abs i)) (i>0)
      exact = z_cdSolve n (zo (map (clause lit) cs))
      word = Fast.z_cdSolve (fromIntegral n) (zo (map (clause fast) cs))
  answer <- case mode of
    "generated" -> evaluate (fromIntegral word) `catch` (\ZOverflow -> evaluate exact)
    "exact" -> evaluate exact
    "manual" -> evaluate (Manual.solve (map (clause id) cs))
    _ -> fail "unknown solver mode"
  putStrLn (case answer of 1 -> "SAT"; 2 -> "UNSAT"; _ -> "UNKNOWN")
