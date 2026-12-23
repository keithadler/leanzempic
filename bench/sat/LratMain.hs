module Main where
import Lrat.Exact (ZT_ProofLine(..), z_checkLR)
import Zempic.Runtime (zo)
import Numeric.Natural (Natural)
import qualified Data.ByteString.Char8 as B
import System.Environment (getArgs)
import System.Exit (exitFailure)

number :: B.ByteString -> Integer
number s = case B.readInteger s of
  Just (n,r) | B.null r -> n
  _ -> error "invalid number"

lit :: Integer -> Integer -> Natural
lit n x | x /= 0 && abs x <= n = fromInteger (2 * abs x + if x < 0 then 1 else 0)
        | otherwise = error "bad literal"

terminated :: [Integer] -> [Integer]
terminated [0] = []
terminated (x:xs) | x /= 0 = x : terminated xs
terminated _ = error "expected final zero"

hint :: Integer -> Natural
hint i | i > 0 = fromInteger i
       | otherwise = error "expected a positive hint"

row :: Integer -> B.ByteString -> ZT_ProofLine
row n line = case B.words line of
  (i:d:xs) | d == B.pack "d" && number i >= 0 ->
    ZC_ProofLine_mk 0 (zo ([] :: [Natural])) (zo (map hint (terminated (map number xs))))
  (i:xs) | number i > 0 -> case break (==0) (map number xs) of
    (ls,0:hs) -> ZC_ProofLine_mk (hint (number i)) (zo (map (lit n) ls))
                   (zo (map hint (terminated hs)))
    _ -> error "missing clause terminator"
  _ -> error "invalid proof line"

main :: IO ()
main = do
  [cnf,proof] <- getArgs
  h:cs <- B.lines <$> B.readFile cnf
  ps <- B.lines <$> B.readFile proof
  let ["p","cnf",v,c] = words (B.unpack h)
      n = read v
      f = map (map (lit n) . terminated . map number . B.words) cs
  if length cs == read c && z_checkLR (fromInteger n) (zo f) (zo (map (row n) ps))
    then putStrLn "s VERIFIED"
    else putStrLn "s REJECTED" >> exitFailure
