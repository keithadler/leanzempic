module Main where
import Out (z_fact)

main :: IO ()
main = mapM_ (print . z_fact) [0, 10, 25]
