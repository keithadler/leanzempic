{-# OPTIONS_GHC -fplugin=CheckABI #-}
module Laws where
import Zempic.Runtime
roundTrip :: a -> a
roundTrip x = zu (zo x)
apply :: (a -> b) -> a -> b
apply f x = zu (zap (zo f) (zo x))
apply2 :: (a -> b -> c) -> a -> b -> c
apply2 f x y = zu (zap (zap (zo f) (zo x)) (zo y))
asTyped :: (a -> b) -> a -> b
asTyped f x = (zu (zo f)) x

apply3 :: (a -> b -> c -> d) -> a -> b -> c -> d
apply3 f x y z = zu (zap (zap (zap (zo f) (zo x)) (zo y)) (zo z))

arrayMark :: a -> b -> b
arrayMark x y = zu (propagateMark erased erased (zo x) (zo y))

stringMark :: a -> b -> b
stringMark x y = zu (propagateMark2 (zo x) (zo y))
