{-# LANGUAGE BangPatterns #-}
module Manual (solve) where
import Data.List (nub,find,foldl')
import qualified Data.IntMap.Strict as M
import Numeric.Natural
import qualified Data.Map.Strict as Map
import qualified Data.IntSet as I

type Clause = [Int]
type Entry = (Int,Int,Int)
data S = S { db :: !(M.IntMap Clause), watches :: !(M.IntMap [Int]),
             vals :: !(M.IntMap Int), trail :: [Entry], queue :: [Int],
             depth :: !Int, conflict :: !Int, steps :: [(Int,Int,Int)],
             levels :: !(M.IntMap Int), scores :: [(Int,Int)],
             fast :: !Int, slow :: !Int, age :: !Int,
             phases :: !(M.IntMap Int), cursor :: [Clause],
             recent :: [Int], older :: [Int], ticks :: !Int }

watch x i s = s{watches=M.insertWith (++) x [i] (watches s)}
val s x = M.findWithDefault 0 (abs x) (vals s)
assign x i s
  | conflict s /= 0 || val s x == x = s
  | val s x /= 0 = s{conflict=i}
  | otherwise = s{vals=M.insert (abs x) x (vals s),queue=(-x):queue s,
                  levels=M.insert (abs x) (depth s) (levels s),
                  trail=(x,depth s,i):trail s}
attach i [] s = s{conflict=i}
attach i [a] s = assign a i s
attach i (a:b:_) s = watch b i (watch a i s)

visit x !s [] = s
visit x !s ids@(i:is)
  | conflict s /= 0 = s{watches=M.insertWith (++) x ids (watches s)}
  | otherwise = case db s M.! i of
      a:b:rest ->
        let y = if x==a then b else a
            next = if val s y==y then watch x i s else
              case find (\z -> val s z /= -z) rest of
                Nothing -> assign y i (watch x i s)
                Just z -> watch z i s{db=M.insert i (y:z:x:filter (/=z) rest) (db s)}
        in visit x next is
      _ -> error "short watched clause"

resolve a b p = nub (filter (/=p) a ++ filter (/= -p) b)
analyze s i [] = (s,i)
analyze !s !i ((x,_,j):es)
  | depth s /= 0 && length [v | v<-c, levels s M.! abs v==depth s]==1 = (s,i)
  | j==0 || -x `notElem` c = analyze s i es
  | otherwise = analyze s{db=M.insert k (resolve c (db s M.! j) (-x)) (db s),
                           steps=(i,j,-x):steps s} k es
  where c=db s M.! i
        k=M.size (db s)+1

update s ds = s{scores=foldl' bump decayed (map fst ds),
                fast=avg 8 (fast s), slow=avg 64 (slow s), age=age s+1}
  where q=256*length (nub (map snd ds))
        avg k v=if v==0 then q else ((k-1)*v+q) `div` k
        decayed=[(x,d) | (x,v)<-scores s, let d=v*95 `div` 100, d>0]
        bump xs l=hi ++ (l,score):lo
          where score=1024+sum [v | (x,v)<-xs,abs x==abs l]
                (hi,lo)=span ((>score).snd) (filter ((/=abs l).abs.fst) xs)

decide s x = assign (M.findWithDefault x (abs x) (phases s)) 0 s{depth=depth s+1}

-- Preserve proof indices, even after removing both watches.
retire s i
  | any (\(_,_,j) -> i==j) (trail s) = s
  | a:b:_ <- db s M.! i =
      s{db=M.insert i [] (db s), watches=remove b (remove a (watches s))}
  | otherwise = s
  where remove = M.adjust (filter (/=i))

maintain s i oldSize ds
  | ticks s<63 = s{recent=rs,ticks=ticks s+1}
  | otherwise = t{recent=[],older=rs++locked,ticks=0}
  where rs=if i>oldSize && length (nub (map snd ds))>2 then i:recent s else recent s
        t=foldl' retire s (older s)
        locked=filter (not.null.(db t M.!)) (older s)

replay original s i = null (foldl' step original (reverse (steps s)) M.! i)
  where step m (a,b,p) = M.insert (M.size m+1) (resolve (m M.! a) (m M.! b) p) m

-- Signed AND recognition and congruence closure in dependency order.
gateCheck :: [Clause] -> Bool
gateCheck f = all ((>=2).length) f && length (filter ((>3).length) f)==1
              && any (all blocked) f
  where
    rotate [x,y] = [(x,y,y),(y,x,x)]
    rotate [x,y,z] = [(x,y,z),(y,z,x),(z,x,y)]
    rotate _ = []
    facts = M.fromListWith (++) [(x,[(y,z)]) | c<-f,(x,y,z)<-rotate c]
    bucket x = M.findWithDefault [] x facts
    binary x y = (y,y) `elem` bucket x
    defs = M.fromList [(abs x,(x,-y,-z)) | c@[_,_,_]<-f,(x,y,z)<-rotate c,
                       binary (-x) (-y),binary (-x) (-z)]
    walk st@(!seen,!out) v
      | I.member v seen = st
      | Just g@(_,a,b) <- M.lookup v defs =
          let (seen',out')=walk (walk (I.insert v seen,out) (abs a)) (abs b)
          in (seen',g:out')
      | otherwise = st
    order = reverse (snd (foldl' walk (I.empty,[]) (reverse (map abs (concat f)))))
    rep r x = M.findWithDefault x x r
    merge (!r,!m) (x,y,z) =
      let a=rep r y; b=rep r z; k=(min a b,max a b)
      in case Map.lookup k m of
        Nothing -> (r,Map.insert k x m)
        Just q -> (M.insert (-x) (-q) (M.insert x q r),m)
    aliases = fst (foldl' merge (M.empty,Map.empty) order)
    blocked x = any (\(y,z) -> rep aliases y==rep aliases z &&
                   ((-y,-z) `elem` bucket (-x) || (-z,-y) `elem` bucket (-x))) (bucket (-x))

-- First-fit grouping by pairwise binary exclusions. Every long clause
-- needs one true occurrence and each group can supply at most one.
countCheck :: [Clause] -> Bool
countCheck f = length demands>1 && sum (map length demands)<=1024 &&
               length (foldl' (flip place) [] (concat demands)) < length demands
  where
    demands=filter ((>2).length) f
    excl=M.fromListWith I.union [(a,I.singleton b) | [x,y]<-f,(a,b)<-[(-x,-y),(-y,-x)]]
    place x [] = [[x]]
    place x (g:gs)
      | all (\y -> I.member y (M.findWithDefault I.empty x excl)) g = (x:g):gs
      | otherwise = g:place x gs

solve :: [Clause] -> Natural
solve f | gateCheck f || countCheck f = 2
solve f = go (100000000::Int) initial where
  original=M.fromDistinctAscList (zip [1..] f)
  start=S (M.map nub original) M.empty M.empty [] [] 0 0 [] M.empty [] 0 0 0 M.empty f [] [] 0
  initial=M.foldlWithKey' (\s i c -> attach i c s) start (db start)
  go 0 _ = 0
  go n !s
    | conflict s /= 0 =
      let (t,i)=analyze s (conflict s) (trail s)
          c=db t M.! i
          ds=[(-x,l) | (x,l,_)<-trail t, -x `elem` c]
      in if null c then if replay original t i then 2 else 0
         else case ds of
           [] -> 0
           (x,_):xs ->
             let h=update t ds
                 back=case xs of []->0; (_,l):_->l
                 restart=back/=0 && age h>=32 && 4*fast h>5*slow h
                 d=if restart then 0 else back
                 next=if restart then h{age=0,fast=slow h} else h
                 (gone,keep)=span (\(_,l,_) -> l>d) (trail t)
                 u=next{depth=d,queue=[],conflict=0,trail=keep,cursor=f,
                     phases=foldl' (\m (v,_,_) -> M.insert (abs v) v m) (phases t) gone,
                     vals=foldl' (\m (v,_,_) -> M.delete (abs v) m) (vals t) gone}
                 learned=map fst ds
                 w=if i<=M.size (db s) then u else attach i learned u{db=M.insert i learned (db u)}
             in go (n-1) (maintain (if restart then w else assign x i w) i (M.size (db s)) ds)
    | x:xs <- queue s =
      go (n-1) (visit x s{queue=xs,watches=M.delete x (watches s)} (M.findWithDefault [] x (watches s)))
    | Just (x,_) <- find (\(v,_) -> val s v==0) (scores s) = go (n-1) (decide s x)
    | rest@(c:_) <- dropWhile (any (\x -> val s x==x)) (cursor s) =
      case find (\x -> val s x==0) c of
        Nothing -> 0
        Just x -> go (n-1) (decide s{cursor=rest} x)
    | otherwise = if all (any (\x -> M.findWithDefault (-abs x) (abs x) (vals s)==x)) f then 1 else 0
