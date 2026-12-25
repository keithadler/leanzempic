private def fingerprint (a : ByteArray) : Nat := Id.run do
  let mut acc := 1
  for i in [0:a.size] do
    acc := acc * 257 + a[i]!.toNat
  return acc

def byteCase (n : Nat) : Nat := Id.run do
  let a := (((ByteArray.empty.push 0).push 255).push 128).push n.toUInt8
  let dst := if n / 512 % 2 == 0 then a else (ByteArray.empty.push 254).push 1
  let i := n % 8
  let j := n / 8 % 8
  let len := n / 64 % 8
  let c := a.copySlice i dst j len (n / 1024 % 2 == 0)
  let d := (c.extract 1 6) ++ a
  let mut v := c
  if h : 0 < c.size then v := c.set 0 17 h
  let saved := v
  if h : (0 : USize).toNat < v.size then v := v.uset 0 42 h
  let eq := if c == dst then 1 else 0
  let dec := if c = a then 1 else 0
  return ((((((fingerprint c * 2 + eq) * 2 + dec) * 2^80 + fingerprint d) * 2^72 +
    fingerprint saved) * 2^72 + fingerprint v) * 2^40 + fingerprint a) * 2^40 + fingerprint dst

-- Small result for a word-only run, with no exact fallback.
def byteSmall (n : Nat) : Nat := Id.run do
  let a := (((ByteArray.empty.push 0).push 255).push 128).push n.toUInt8
  let b := a.copySlice (n % 8) a (n / 8 % 8) (n / 64 % 8)
  let mut r := b.usize.toNat
  for i in [0:b.size] do
    r := (r * 257 + b[i]!.toNat) % 1000000007
  return r
