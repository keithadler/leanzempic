import Example

def main : IO Unit := do
  for n in [0, 10, 25] do
    IO.println (fact n)
