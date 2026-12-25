-- Exercise both map implementations with the same inserts, updates and lookups.
def runTree (n : Nat) : Nat := Id.run do
  let mut m : Std.TreeMap Nat Nat := {}
  for i in [0:n] do m := m.insert (i % 4093) (i + 1)
  let mut total := 0
  for i in [0:4094] do total := total + (i + 1) * m.getD i 0
  return total

def runHash (n : Nat) : Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  for i in [0:n] do m := m.insert (i % 4093) (i + 1)
  let mut total := 0
  for i in [0:4094] do total := total + (i + 1) * m.getD i 0
  return total

def benchEntry (i n : Nat) : Nat := if i == 0 then runTree n else runHash n
