/-
Copyright 2026 Keith Adler. Licensed under the Apache License, Version 2.0.

Machine-checked facts about the printer. `mangleV1_collides` is a bug the proof attempt found;
`mangle_injective` (in `Zempic.Names`) is the fix.
-/
import Zempic.Emit
import Zempic.Config

namespace Zempic.Proofs

/-- One character of the `mangle` that shipped in v0.1, kept so its flaw stays on record. -/
def mangleV1Char (c : Char) : List Char :=
  if c.isAlphanum && c.toNat < 128 then [c]
  else if c == '_' then ['_', '_']
  else if c == '.' then ['_']
  else ['_', 'x'] ++ Nat.toDigits 16 c.toNat ++ ['_']

/-- The v0.1 name mangling, on character lists. -/
def mangleV1 (s : List Char) : List Char := s.flatMap mangleV1Char

/-- Two different Lean names, `foo._lam` and `foo_.lam`, got the same Haskell name. -/
theorem mangleV1_collides :
    mangleV1 "foo._lam".toList = mangleV1 "foo_.lam".toList ∧
      "foo._lam".toList ≠ "foo_.lam".toList := by
  decide +kernel

/-- So v0.1's `mangle` was not injective. -/
theorem mangleV1_not_injective : ¬ Function.Injective mangleV1 :=
  fun h => mangleV1_collides.2 (h mangleV1_collides.1)

/-- A cast between equal types is the identity, so typed code gets no casts. -/
theorem coerce_self (x t : String) : coerce x t t = x := by
  simp [coerce]

/-- Casting into `Any` is the only cast that adds `zo`. -/
theorem coerce_to_any (x t : String) (h : t ≠ "Any") : coerce x t "Any" = s!"(zo {x})" := by
  simp [coerce, h]

/-- Casting out of `Any` to a real type adds `zu`. -/
theorem coerce_from_any (x t : String) (h : t ≠ "Any") : coerce x "Any" t = s!"(zu {x})" := by
  simp [coerce, h, Ne.symm h]

/-- The supported Lean version is accepted. -/
theorem checkLean_supported : (checkLean 4 36 false).toBool = true := by decide

/-- Another version is refused unless the user opts in. -/
theorem checkLean_other : (checkLean 4 29 false).toBool = false := by decide

/-- ... and accepted when they do. -/
theorem checkLean_override : (checkLean 4 29 true).toBool = true := by decide

/-- A mistyped mode is an error, not silently `auto`. -/
theorem checkMode_typo : (checkMode "exatc").toBool = false := by decide

/-- Every real mode is accepted. -/
theorem checkMode_valid : validModes.all (fun m => (checkMode m).toBool) = true := by decide

/-- Bytes copied by the runtime after clipping both offsets. -/
def sliceModel (src dst : Array UInt8) (i j len : Nat) : Array UInt8 :=
  let start := min i src.size
  let atDst := min j dst.size
  let count := min len (src.size - start)
  dst.extract 0 atDst ++ src.extract start (start + count) ++
    dst.extract (atDst + count) dst.size

private theorem clip_extract (a : Array UInt8) (i j : Nat) :
    a.extract (min i a.size) (min j a.size) = a.extract i j := by
  by_cases hi : a.size < i
  · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]
  rw [Nat.min_eq_left (by omega : i ≤ a.size)]
  by_cases hj : a.size < j
  · rw [Nat.min_eq_right (by omega : a.size ≤ j), Array.extract_of_size_lt hj]
  rw [Nat.min_eq_left (by omega : j ≤ a.size)]

theorem sliceModel_eq (src dst : ByteArray) (i j len : Nat) (exact : Bool) :
    sliceModel src.data dst.data i j len = (src.copySlice i dst j len exact).data := by
  unfold sliceModel ByteArray.copySlice
  dsimp only
  congr 1
  · congr 1
    · simpa only [Nat.zero_min] using clip_extract dst.data 0 j
    · rw [← clip_extract src.data i (i + len)]
      congr 1
      omega
  · by_cases h : j ≤ dst.data.size
    · rw [Nat.min_eq_left h, show src.data.size - min i src.data.size = src.data.size - i by omega]
    · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]

end Zempic.Proofs
