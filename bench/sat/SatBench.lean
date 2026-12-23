import Zempic

structure Lit where
  v : Nat
  b : Bool

abbrev CNF := List (List Lit)

def reduce (x : Nat) (b : Bool) : CNF → CNF
  | [] => []
  | c :: cs =>
    if c.any (fun l => l.v == x && l.b == b) then reduce x b cs
    else (c.filter fun l => l.v != x) :: reduce x b cs

def unitLit : CNF → Option Lit
  | [] => none
  | [l] :: _ => some l
  | _ :: cs => unitLit cs

def solve : Nat → CNF → Bool
  | _, [] => true
  | _, [] :: _ => false
  | 0, _ => false
  | n+1, (l :: ls) :: cs =>
    let f := (l :: ls) :: cs
    if f.any List.isEmpty then false
    else match unitLit f with
      | some u => solve n (reduce u.v u.b f)
      | none => solve n (reduce l.v l.b f) || solve n (reduce l.v (!l.b) f)

#zempic solve to "build/sat/Extract.hs"
