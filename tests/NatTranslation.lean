-- Exercise every arithmetic primitive covered by Translation.lean.
def natCase (x y : Nat) : Nat :=
  ((x + y) * (x - y)) + x / y + x % y

def shiftCase (x y : Nat) : Nat :=
  Nat.shiftRight x y + Nat.shiftLeft (x % 1) y
