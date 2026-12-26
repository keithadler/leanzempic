mutual
  partial def evenHO (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | k+1 => oddHO k
  partial def oddHO (n : Nat) : Nat :=
    match n with
    | 0 => 0
    | k+1 => evenHO k
end

@[noinline] def keepHO (n : Nat) : Nat → Nat := fun _ => n
@[noinline] def twiceHO (f : Nat → Nat) (n : Nat) := f (f n)
@[noinline] def callHO (f : Nat → Nat → Nat) (a b : Nat) := f a b

def probeHO (n i : Nat) : Nat :=
  if i == 9 then twiceHO (fun x => x + 1) n else
  let xs := [evenHO n, oddHO n, keepHO n 100, twiceHO evenHO n,
   twiceHO (keepHO n) 99, callHO (fun _ _ => n) 3 5,
   callHO (fun x _ => x) 3 5, callHO (fun _ y => y) 3 5,
   match n with | 0 => 77 | k+1 => k]
  xs.getD i 0
