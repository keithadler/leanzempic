import Zempic.WordBridge
import Zempic.HigherOrderPrint

open Zempic.HigherOrder

-- Globals 0 and 1 recurse through each other. Global 2 returns a function.
-- Global 3 consumes a function and returns a closure applying it twice.
def defs : Nat → Term
  | 0 => .natCase (.var 0) (.num 1) (.app (.global 1) (.var 0))
  | 1 => .natCase (.var 0) (.num 0) (.app (.global 0) (.var 0))
  | 2 => .lam (.var 1)
  | _ => .lam (.app (.var 1) (.app (.var 1) (.var 0)))

def probes : List Term :=
  [ .app (.global 0) (.var 0)
  , .app (.global 1) (.var 0)
  , .app (.app (.global 2) (.var 0)) (.num 100)
  , .app (.app (.global 3) (.global 0)) (.var 0)
  , .app (.app (.global 3) (.app (.global 2) (.var 0))) (.num 99)
  , .app (.app (.lam (.lam (.var 2))) (.num 3)) (.num 5)
  , .app (.app (.lam (.lam (.var 1))) (.num 3)) (.num 5)
  , .app (.app (.lam (.lam (.var 0))) (.num 3)) (.num 5)
  , .app (.lam (.natCase (.var 0) (.num 77) (.var 0))) (.var 0) ]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  let big := 2^64
  let saved : List (Value Code) := [.closure (.slot 0) [.num big]]
  let call := Code.zap (.slot 0) (.lit 0)
  unless (Bridge.packEnv saved).isNone && (Bridge.wordRun (link defs) 4 [] (.lit big)).isNone do
    throw (IO.userError "overflow missed")
  for (env, code) in [(saved, call), ([], Code.lit big)] do
    let .ok (.num v) := Bridge.autoRun (link defs) 4 env code
      | throw (IO.userError "exact fallback failed")
    unless v == big do throw (IO.userError "fallback truncated")
  let mut hs := "{-# LANGUAGE BangPatterns #-}\nmodule Slots (values) where\nimport Zempic.Runtime\nimport Zempic.Nat.Exact\n"
  for i in [:4] do
    hs := hs ++ s!"g{i} :: Any -> Any\ng{i} v0 = {printCode 1 (link defs i)}\n"
  let entries := probes.map fun e => "zu (" ++ printCode 1 (compile 1 e) ++ ")"
  IO.FS.writeFile (dir ++ "/Slots.hs") (hs ++
    "values :: ZNat -> [ZNat]\nvalues n = let { v0 = zo n } in [ " ++
    ", ".intercalate entries ++ " ]\n")
  for n in [:129] do
    let mut row := #[]
    for e in probes do
      let fuel := 2*n + 20
      let .ok (.num x) := eval defs fuel [.num n] e | throw (IO.userError "source failed")
      let .ok (.num y) := run (link defs) fuel [.num n] (compile 1 e)
        | throw (IO.userError "target failed")
      let .ok (.num w) := Bridge.autoRun (link defs) fuel [.num n] (compile 1 e)
        | throw (IO.userError "word target failed")
      unless x == y && y == w do throw (IO.userError "interpreter mismatch")
      row := row.push (toString x)
    IO.println (" ".intercalate row.toList)
