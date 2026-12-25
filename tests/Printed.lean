import Zempic.Translation

open Zempic.Checked

-- Exercise the very strings in Expr.translation, including when an early
-- overflow is hidden by a subsequent operation in the mathematical result.
def examples : List Expr :=
  [ .bin .sub (.lit 4) (.lit 7)
  , .bin .div (.lit 13) (.lit 0)
  , .bin .rem (.lit 13) (.lit 0)
  , .bin .div (.lit 18) (.lit 7)
  , .bin .rem (.lit 18) (.lit 7)
  , .bin .mul (.bin .add (.lit (2^64-1)) (.lit 1)) (.lit 0)
  , .bin .sub (.bin .mul (.lit (2^32)) (.lit (2^32))) (.lit 1)
  , .bin .add (.lit (2^128)) (.lit 3)
  , .bin .mul (.bin .sub (.lit 13) (.lit 4)) (.lit 7) ]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for (hs,rt,mode) in [("PrintedFast","Word",true), ("PrintedExact","Exact",false)] do
    let body := ",\n  ".intercalate (examples.map fun e => (e.emit mode).1)
    IO.FS.writeFile (dir ++ "/" ++ hs ++ ".hs")
      s!"module {hs} where\nimport Zempic.Nat.{rt}\nvalues :: [ZNat]\nvalues = [ {body} ]\n"
  IO.FS.writeFile (dir ++ "/answers") ("\n".intercalate (examples.map fun e => toString e.exact))
