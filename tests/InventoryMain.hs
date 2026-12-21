-- Test the generated code against an independent all-or-nothing model.
module Main (main) where

import Control.Monad (forM_, unless)
import Inventory (z_grant, z_twoOrders)
import Numeric.Natural (Natural)

main :: IO ()
main = do
  let values = [0..20] ++ [2^64 - 1, 2^64, 2^100] :: [Natural]
      model stock request = if request > stock then 0 else request
  forM_ values $ \stock -> forM_ values $ \first -> do
    let sale = model stock first
    unless (z_grant stock first == sale) (fail (show (stock, first)))
    forM_ values $ \second -> do
      let total = z_twoOrders stock first second
      unless (total == sale + model (stock - sale) second && total <= stock)
        (fail (show (stock, first, second)))
  putStrLn ("ok inventory: " ++ show (length values ^ (3 :: Int)) ++ " order combinations")
