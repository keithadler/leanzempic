{-# LANGUAGE BangPatterns #-}
module Main where

import Zempic.Batch (mapBatch)
import FullCheck (batch_z_searchC, batch_z_replayW, batch_z_Loops_check, ZT_StrW(..), ZT_TableC(..), ZT_SystemR(..), ZT_Candidates(..),
                  ZT_Coeff(..), ZT_PlanW(..), ZT_Scorer(..), ZT_BlockTable(..), ZT_LoopW(..), ZT_PathW(..), z_Loops_check, ZT_Three_Tables(..), ZT_Three_Matrix(..), z_replayW, z_searchC)
import Data.List (transpose)
import Control.Exception (evaluate)
import Control.Monad (forM_)
import GHC.Clock (getMonotonicTimeNSec)
import Numeric.Natural (Natural)
import System.Environment (getArgs)

data Aff = Aff !Natural !Natural !Natural !Natural

manual :: ZT_SystemR -> Bool -> ZT_Candidates -> Natural
manual rules dp = search
  where
    search ZC_Candidates_stop = 0
    search (ZC_Candidates_more t ts) =
      2 * search ts + if check t then 1 else 0
    check t | additive t = scalar t rules
            | otherwise = verify t rules
    additive ZC_TableC_empty = True
    additive (ZC_TableC_entry (ZC_Coeff_mk 0 0 _ 0 _ _) rest) = additive rest
    additive _ = False
    weight t = go 0
      where
        go !acc ZC_StrW_endW = acc
        go !acc (ZC_StrW_sym i w) = case coeff t i of
          ZC_Coeff_mk _ _ u _ _ _ -> go (acc+u) w
    scalar _ ZC_SystemR_done = True
    scalar _ (ZC_SystemR_add ZC_StrW_endW _ _) = False
    scalar t (ZC_SystemR_add (ZC_StrW_sym i w) r rest) =
      let ZC_Coeff_mk _ _ u _ m d = coeff t i
          !suffix = weight t w
          !right = weight t r
          !left = u + suffix
          valid | dp = left >= right && scanPairs t m (m*suffix+d) right r
                | otherwise = left > right
      in valid && scalar t rest
    -- Remaining weight includes this symbol, so subtraction is exact.
    scanPairs _ _ _ _ ZC_StrW_endW = True
    scanPairs t m !bound !remaining (ZC_StrW_sym i w) =
      let ZC_Coeff_mk _ _ u _ n d = coeff t i
          !suffix = remaining - u
      in (not (defined i rules) || (m >= n && bound > n*suffix+d)) &&
         scanPairs t m bound suffix w
    verify _ ZC_SystemR_done = True
    verify _ (ZC_SystemR_add ZC_StrW_endW _ _) = False
    verify t (ZC_SystemR_add l@(ZC_StrW_sym i w) r rest) =
      let !left@(Aff _ _ _ v) = form t l
          !right@(Aff _ _ _ v') = form t r
      in above (not dp) left right && v >= v' &&
         (not dp || pairs t (mark t i w) r) && verify t rest
    pairs _ _ ZC_StrW_endW = True
    pairs t f (ZC_StrW_sym i w) =
      (not (defined i rules) || above True f (mark t i w)) && pairs t f w
    defined _ ZC_SystemR_done = False
    defined i (ZC_SystemR_add (ZC_StrW_sym j _) _ rest) = i == j || defined i rest
    defined i (ZC_SystemR_add _ _ rest) = defined i rest
    above strict (Aff a b u _) (Aff c d x _) =
      a >= c && b >= d && (if strict then u > x else u >= x)
    coeff ZC_TableC_empty _ = ZC_Coeff_mk 0 0 0 0 0 0
    coeff (ZC_TableC_entry c _) 0 = c
    coeff (ZC_TableC_entry _ rest) n = coeff rest (n-1)
    mark t i w = case (coeff t i, form t w) of
      (ZC_Coeff_mk _ _ _ _ m d, Aff a b u v) -> Aff (m*a) (m*b) (m*u+d) v
    form _ ZC_StrW_endW = Aff 1 0 0 0
    form t (ZC_StrW_sym i w) = case (coeff t i, form t w) of
      (ZC_Coeff_mk a b u v _ _, Aff p q x y) ->
        Aff ((a+1)*p) ((a+1)*q+b) ((a+1)*x+b*y+u) (y+v)

nums :: String -> [Natural]
nums = map read . words . map (\c -> if c == ',' then ' ' else c)

wordOf :: String -> ZT_StrW
wordOf = foldr ZC_StrW_sym ZC_StrW_endW . nums

rule :: String -> ZT_SystemR -> ZT_SystemR
rule token = case break (=='>') token of
  (l,'>':r) -> ZC_SystemR_add (wordOf l) (wordOf r)
  _ -> error "bad rule"

data Matrix = Mat !Natural !Natural !Natural !Natural !Natural !Natural

-- Compose a running matrix from the left. Check each rule once, carrying
-- forward only rules whose first coordinate can remain unchanged.
wide :: ZT_TableC -> ZT_StrW -> Matrix
wide table = go (Mat 1 0 0 0 1 0)
  where
    at ZC_TableC_empty _ = ZC_Coeff_mk 0 0 0 0 0 0
    at (ZC_TableC_entry x _) 0 = x
    at (ZC_TableC_entry _ xs) n = at xs (n-1)
    go !acc ZC_StrW_endW = acc
    go (Mat a b u c d v) (ZC_StrW_sym i w) =
      case at table i of
        ZC_Coeff_mk p q x y r s ->
          go (Mat (a*(p+1)+b*r) (a*q+b*s) (a*x+b*y+u)
                  (c*(p+1)+d*r) (c*q+d*s) (c*x+d*y+v)) w

mirror :: ZT_StrW -> ZT_StrW
mirror = go ZC_StrW_endW
  where
    go !acc ZC_StrW_endW = acc
    go !acc (ZC_StrW_sym i w) = go (ZC_StrW_sym i acc) w

data Row = Row !Natural !Natural !Natural !Natural
data Cube = Cube !Row !Row !Row

cube :: ZT_Three_Tables -> ZT_StrW -> Cube
cube t = go (Cube (Row 1 0 0 0) (Row 0 1 0 0) (Row 0 0 1 0))
  where
    at ZC_Three_Tables_empty _ = ZC_Three_Matrix_mk 0 0 0 0 0 1 0 0 0 0 1 0
    at (ZC_Three_Tables_entry x _) 0 = x
    at (ZC_Three_Tables_entry _ xs) n = at xs (n-1)
    go !acc ZC_StrW_endW = acc
    go (Cube p q r) (ZC_StrW_sym i tailW) =
      case at t i of
        ZC_Three_Matrix_mk a b c u d e f v g h j w ->
          let apply (Row x y z s) = Row (x*(a+1)+y*d+z*g) (x*b+y*e+z*h)
                                       (x*c+y*f+z*j) (x*u+y*v+z*w+s)
          in go (Cube (apply p) (apply q) (apply r)) tailW

rowGE :: Row -> Row -> Bool
rowGE (Row a b c u) (Row d e f v) = a>=d && b>=e && c>=f && u>=v

cubeTable :: [String] -> ZT_Three_Tables
cubeTable = foldr entry ZC_Three_Tables_empty
  where
    entry token = case nums token of
      [a,b,c,u,d,e,f,v,g,h,i,w] ->
        ZC_Three_Tables_entry (ZC_Three_Matrix_mk a b c u d e f v g h i w)
      _ -> error "bad cube"

atN :: ZT_StrW -> Natural -> Natural
atN ZC_StrW_endW _ = 0
atN (ZC_StrW_sym x _) 0 = x
atN (ZC_StrW_sym _ w) n = atN w (n-1)

-- Check both neighbours of a redex. Exit states must match so that
-- the unexamined context contributes the same continuation score.
dual :: Natural -> ZT_Scorer -> ZT_Scorer -> ZT_SystemR -> Bool
dual n f@(ZC_Scorer_mk m _ _ _ _ _) g@(ZC_Scorer_mk k _ _ _ _ _) = safe
  where
    scan (ZC_Scorer_mk bound _ _ edges costs _) = go 0
      where
        go !v !q [] = (q,v)
        go !v !q (a:as) =
          let i = q*(n+1) + a `mod` (n+1)
          in go (v + atN costs i) (atN edges i `mod` (bound+1)) as
    letters ZC_StrW_endW = []
    letters (ZC_StrW_sym x xs) = x : letters xs
    safe ZC_SystemR_done = True
    safe (ZC_SystemR_add l r rs) =
      let test a b =
            let left = a : letters l ++ [b]
                right = a : letters r ++ [b]
                backward j = let (u,x) = scan g j (reverse left)
                                 (v,y) = scan g j (reverse right)
                             in u == v && x > y
                ties = all backward [0..k]
                forward i = let (u,x) = scan f i left
                                (v,y) = scan f i right
                            in u == v && (x > y || (x == y && ties))
            in all forward [0..m]
      in and [test a b | a <- [0..n], b <- [0..n]] && safe rs

score :: Bool -> ZT_Scorer -> ZT_SystemR -> Bool
score rev (ZC_Scorer_mk m n b edges costs gaps) rs = stable && safe rs
  where
    advance q a = q*(n+1) + a `mod` (n+1)
    dest q a = atN edges (advance q a) `mod` (m+1)
    cost q a = atN costs (advance q a)
    gap i j = atN gaps (i*(m+1)+j)
    stable = and [gap i j + cost i a >= cost j a + (b+1)*gap (dest i a) (dest j a)
                 | i <- [0..m], j <- [0..m], a <- [0..n]]
    flow !q !v !p ZC_StrW_endW = (q,v,p)
    flow !q !v !p (ZC_StrW_sym a w) =
      flow (dest q a) (v+p*cost q a) (p*(b+1)) w
    orient = if rev then mirror else id
    safe ZC_SystemR_done = True
    safe (ZC_SystemR_add l r rest) =
      let check q =
            let (i,x,p) = flow q 0 1 (orient l)
                (j,y,t) = flow q 0 1 (orient r)
            in p>=t && x>y+t*gap i j
      in all check [0..m] && safe rest

splitOn :: Char -> String -> [String]
splitOn c s = case break (==c) s of
  (x,[]) -> [x]
  (x,_:more) -> x : splitOn c more

readLoop :: String -> ZT_LoopW
readLoop "-" = ZC_LoopW_mk ZC_StrW_endW ZC_StrW_endW ZC_StrW_endW ZC_PathW_done
readLoop s = case splitOn ';' s of
  x:l:r:steps -> ZC_LoopW_mk (wordOf x) (wordOf l) (wordOf r) (foldr entry ZC_PathW_done steps)
  _ -> error "bad loop"
  where
    entry token = case map wordOf (splitOn '/' token) of
      [p,a,b,suffix] -> ZC_PathW_take p a b suffix
      _ -> error "bad trace"

loopCheck :: ZT_SystemR -> ZT_LoopW -> Bool
loopCheck rules (ZC_LoopW_mk start left right path) =
  case path of
    ZC_PathW_done -> False
    _ -> go (word start) path
  where
    word ZC_StrW_endW = []
    word (ZC_StrW_sym x w) = x:word w
    pairs ZC_SystemR_done = []
    pairs (ZC_SystemR_add l r rs) = (word l,word r) : pairs rs
    allowed = pairs rules
    go w ZC_PathW_done = w == word left ++ word start ++ word right
    go w (ZC_PathW_take p l r s rest) =
      (word l, word r) `elem` allowed && w == word p ++ word l ++ word s &&
      go (word p ++ word r ++ word s) rest

replay :: ZT_SystemR -> ZT_PlanW -> Bool
replay ZC_SystemR_done ZC_PlanW_finish = True
replay _ ZC_PlanW_finish = False
replay rules (ZC_PlanW_block rev (ZC_BlockTable_mk m n edges costs scales)) = checkRules rules
  where
    run !q !v !p ZC_StrW_endW = (q,v,p)
    run !q !v !p (ZC_StrW_sym a w) =
      let k = q*(n+1) + a `mod` (n+1)
      in run (atN edges k `mod` (m+1)) (v+p*atN costs k) (p*(1+atN scales k)) w
    orient = if rev then mirror else id
    checkRules ZC_SystemR_done = True
    checkRules (ZC_SystemR_add l r rest) =
      let check q =
            let (i,x,p) = run q 0 1 (orient l)
                (j,y,t) = run q 0 1 (orient r)
            in i==j && x>y && p>=t
      in all check [0..m] && checkRules rest
replay rules (ZC_PlanW_dual n f g) = dual n f g rules
replay rules (ZC_PlanW_state rev t) = score rev t rules
replay rules (ZC_PlanW_graph rev t) =
  manual (if rev then backwards rules else rules) True (ZC_Candidates_more t ZC_Candidates_stop) == 1
  where
    backwards ZC_SystemR_done = ZC_SystemR_done
    backwards (ZC_SystemR_add l r rs) = ZC_SystemR_add (mirror l) (mirror r) (backwards rs)
replay rules (ZC_PlanW_arctic tableW rest) = maybe False (\rs -> replay rs rest) (remove rules)
  where
    word ZC_StrW_endW = []
    word (ZC_StrW_sym x w) = x:word w
    coeff = word tableW ++ repeat 0
    times a b = if a==0 || b==0 then 0 else a+b-1
    form w = foldr applyMatrix identity (word w)
    identity = [[if i==j then 1 else 0 | j <- [0..5]] | i <- [0..5::Int]]
    applyMatrix a m =
      [[maximum (zipWith times row col) | col <- transpose m]
        | i <- [0..4], let row = take 6 (drop (30*fromIntegral a+6*i) coeff)] ++ [last m]
    remove ZC_SystemR_done = Just ZC_SystemR_done
    remove (ZC_SystemR_add l r rs) =
      let left = mirror l
          right = mirror r
          x = form left
          y = form right
          strict = last (head x)>0 && and (zipWith (\a b -> b==0 || a>b) (head x) (head y))
      in if not (and (zipWith (>=) (concat x) (concat y))) then Nothing
         else case (word left,word right) of
           (0:u,0:v) | 0 `notElem` (u++v) && strict -> remove rs
           (u,v) | 0 `notElem` (u++v) -> ZC_SystemR_add left right <$> remove rs
           _ -> Nothing
replay rules (ZC_PlanW_cube rev t rest) = maybe False (\rs -> replay rs rest) (remove rules)
  where
    orient = if rev then mirror else id
    remove ZC_SystemR_done = Just ZC_SystemR_done
    remove (ZC_SystemR_add l r rs) =
      let left = orient l
          right = orient r
          Cube a@(Row _ _ _ u) b c = cube t left
          Cube d@(Row _ _ _ v) e f = cube t right
      in if rowGE a d && rowGE b e && rowGE c f
         then if u>v then remove rs else ZC_SystemR_add left right <$> remove rs
         else Nothing
replay rules (ZC_PlanW_stage rev t rest) = maybe False (\rs -> replay rs rest) (remove rules)
  where
    orient = if rev then mirror else id
    remove ZC_SystemR_done = Just ZC_SystemR_done
    remove (ZC_SystemR_add l r rs) =
      let left = orient l
          right = orient r
          Mat a b u c d v = wide t left
          Mat p q x j k y = wide t right
      in if a<p || b<q || u<x || c<j || d<k || v<y then Nothing
         else if u>x then remove rs
         else ZC_SystemR_add left right <$> remove rs

table :: [String] -> ZT_TableC
table = foldr entry ZC_TableC_empty
  where
    entry token = case nums token of
      [a,b,u,v,m,d] -> ZC_TableC_entry (ZC_Coeff_mk a b u v m d)
      _ -> error "bad coefficients"

readPlan :: String -> ZT_PlanW
readPlan "-" = ZC_PlanW_finish
readPlan s =
  let (stage,more) = break (==';') s
      next = if null more then ZC_PlanW_finish else readPlan (drop 1 more)
  in case words stage of
    [flag,m,n,e,c,f] | flag `elem` ["U","V"] && null more && (read m::Natural)>0 && (read n::Natural)>0 ->
      ZC_PlanW_block (flag=="V") (ZC_BlockTable_mk (read m-1) (read n-1)
                                   (wordOf e) (wordOf c) (wordOf f))
    ["J",token] -> ZC_PlanW_arctic (wordOf token) next
    flag:tokens | flag `elem` ["R","F"] -> ZC_PlanW_stage (flag=="R") (table tokens) next
    flag:tokens | flag `elem` ["C","B"] -> ZC_PlanW_cube (flag=="B") (cubeTable tokens) next
    flag:tokens | flag `elem` ["G","H"] && null more -> ZC_PlanW_graph (flag=="H") (table tokens)
    ["D",n,m,e,c,k,h,d] | null more && all ((>0) . (read :: String -> Natural)) [n,m,k] ->
      let machine size edges costs = ZC_Scorer_mk (read size-1) (read n-1) 0
                                        (wordOf edges) (wordOf costs) ZC_StrW_endW
      in ZC_PlanW_dual (read n-1) (machine m e c) (machine k h d)
    [flag,m,n,b,e,c,g] | flag `elem` ["S","T"] && null more ->
      ZC_PlanW_state (flag=="T") (ZC_Scorer_mk (read m-1) (read n-1) (read b-1)
                                   (wordOf e) (wordOf c) (wordOf g))
    _ -> error "bad stage"

main :: IO ()
main = do
  (mode:file:coeffs:method:extra) <- getArgs
  let (run,check,loop) = case mode of
        "generated" -> (z_searchC,z_replayW,z_Loops_check)
        "manual" -> (manual,replay,loopCheck)
        _ -> error "bad mode"
  rows <- lines <$> readFile coeffs
  input <- lines <$> readFile file
  let plans = method == "plan"
  let byRow = plans || method=="loop"
  if byRow && length rows /= length input then error "expected one plan per system" else pure ()
  batch <- evaluate (if byRow then ZC_Candidates_stop else
    foldr (ZC_Candidates_more . table . words) ZC_Candidates_stop rows)
  let pairs = zip input (if byRow then rows else repeat "-")
      parseJob (line,proposal) = do
        rs <- evaluate (foldr rule ZC_SystemR_done (words line))
        plan <- evaluate (readPlan (if plans then proposal else "-"))
        cert <- evaluate (readLoop (if method=="loop" then proposal else "-"))
        pure (rs,plan,cert)
  case extra of
    [width] -> do
      grain <- evaluate (read width :: Int)
      if grain < 1 then error "expected positive grain" else pure ()
      jobs <- mapM parseJob pairs
      let generated = mode == "generated"
          runMany = if generated then batch_z_searchC grain
                    else mapBatch grain (\(r,d,t) -> manual r d t)
          plansMany = if generated then batch_z_replayW grain
                      else mapBatch grain (uncurry replay)
          loopsMany = if generated then batch_z_Loops_check grain
                      else mapBatch grain (uncurry loopCheck)
      start <- getMonotonicTimeNSec
      let answers
            | plans = map bit (plansMany [(r,p) | (r,p,_) <- jobs])
            | method == "loop" = map bit (loopsMany [(r,c) | (r,_,c) <- jobs])
            | otherwise = runMany [(r,method == "dp",batch) | (r,_,_) <- jobs]
          bit ok = if ok then 1 else 0
      evaluate (foldr seq () answers)
      stop <- getMonotonicTimeNSec
      print (stop-start)
      mapM_ print answers
    [] -> forM_ pairs $ \pair -> do
      (rs,plan,cert) <- parseJob pair
      start <- getMonotonicTimeNSec
      result <- evaluate (if plans then (if check rs plan then 1 else 0)
                          else if method=="loop" then (if loop rs cert then 1 else 0)
                          else run rs (method == "dp") batch)
      stop <- getMonotonicTimeNSec
      putStrLn (show result ++ " " ++ show (stop-start))
    _ -> error "expected an optional batch grain"
