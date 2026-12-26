import Zempic.Execution

open Zempic.Execution

-- Every fourth step reads an element that was in the original snapshot.
-- Preserve enough history in the checksum to expose accidental aliasing.
@[noinline] def nextEdit (saved a : Array Nat) (s : Nat × Nat) :
    Option (Edit Nat × (Nat × Nat)) :=
  let (n,z) := s
  if n = 0 then none else
    let i := n % saved.size
    let v := saved[i]!
    let t := (n - 1, (z * 257 + v * 17 + a[i]!) % 1000000007)
    match n % 4 with
    | 0 => some (.push (v + n), t)
    | 1 => some (.set i (v + n), t)
    | 2 => some (.swap i (a.size - 1), t)
    | _ => some (.pop, t)

def digest : Result Nat (Nat × Nat) → Nat
  | .done (_,z) a => a.foldl (fun x y => (x * 257 + y) % 1000000007) z
  | .invalid => 1
  | .timeout => 2

def capturedCase (k : Nat) : Nat :=
  let a := (List.range (3 + k % 13)).toArray
  let n := 4*k
  digest (source (nextEdit a) (n+1) a (n,7))

def reversedCase (k : Nat) : Nat :=
  let a := (List.range (3 + k % 13)).toArray
  let n := 4*k
  digest (target nextEdit (n+1) a [] (n,7))

theorem sameCase (k : Nat) : reversedCase k = capturedCase k := by
  simp only [reversedCase,capturedCase,captured_loop]
