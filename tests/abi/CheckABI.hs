-- Inspect actual optimized Core, without relying on pretty-printed names.
module CheckABI (plugin) where

import Control.Monad (forM_, unless)
import GHC.Plugins

plugin :: Plugin
plugin = defaultPlugin
  { installCoreToDos = \_ passes -> pure (passes ++ [CoreDoPluginPass "check-abi" check])
  , pluginRecompile = purePlugin }

-- For example, apply2 must be exactly /\\a b c. \\f x y -> f x y.
-- Accept references to another proven normal form after commoning.
check :: ModGuts -> CoreM ModGuts
check guts = do
  let bindings = flattenBinds (mg_binds guts)
      norm seen (Var v) | v `notElem` seen, Just rhs <- lookup v bindings =
        norm (v:seen) rhs
      norm _ rhs = rhs
      laws = [("roundTrip",1,0), ("apply",2,0), ("apply2",3,0),
              ("apply3",4,0), ("asTyped",2,0),
              ("arrayMark",2,1), ("stringMark",2,1)]
  forM_ laws $ \(name,n,skip) -> do
    case [rhs | (b,rhs) <- bindings, getOccString b == name] of
      [rhs] -> do
        let (bs,body) = collectBinders (norm [] rhs)
            (tys,vs) = span isTyVar bs
            (hd,args) = collectArgs body
            matches (Var x) y = x == y
            matches _ _ = False
        unless (length tys == n && length vs == n && all isId vs &&
                length args + 1 == n - skip && and (zipWith matches (hd:args) (drop skip vs))) $
          error ("ABI mismatch: " ++ name ++ " " ++ showSDocUnsafe (ppr rhs))
      _ -> error ("ABI binding missing or ambiguous: " ++ name)
  putMsgS "Checked runtime ABI normal forms"
  pure guts
