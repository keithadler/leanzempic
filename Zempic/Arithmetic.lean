import Init

/- Models the checked Word operations in runtime/Zempic/Nat/Word.hs.
   GHC's addWordC# returns the low word and carry. timesWord2# returns
   the high and low halves. The checked worker succeeds only with zero high part. -/
namespace Zempic.Checked

def checked (high : Nat) (low : UInt64) : Option UInt64 :=
  if high == 0 then some low else none

def add (x y : UInt64) := checked ((x.toNat + y.toNat) / 2^64) (x+y)
def mul (x y : UInt64) := checked ((x.toNat * y.toNat) / 2^64) (x*y)
def sub (x y : UInt64) := if y ≤ x then x-y else 0
def div (x y : UInt64) := if y == 0 then 0 else x/y
def rem (x y : UInt64) := if y == 0 then x else x%y

def spec (n : Nat) : Option Nat := if n < 2^64 then some n else none

private theorem checked_spec (n : Nat) (lo : UInt64) (h : lo.toNat = n % 2^64) :
    (checked (n / 2^64) lo).map UInt64.toNat = spec n := by
  unfold spec checked
  by_cases hn : n < 2^64
  · simp [hn, Nat.div_eq_of_lt hn, h, Nat.mod_eq_of_lt hn]
  · have hn' : n / 2^64 ≠ 0 := by omega
    simp [hn, hn']

theorem add_spec (x y : UInt64) :
    (add x y).map UInt64.toNat = spec (x.toNat + y.toNat) :=
  checked_spec _ _ (UInt64.toNat_add x y)

theorem mul_spec (x y : UInt64) :
    (mul x y).map UInt64.toNat = spec (x.toNat * y.toNat) :=
  checked_spec _ _ (UInt64.toNat_mul x y)

theorem sub_spec (x y : UInt64) : (sub x y).toNat = x.toNat - y.toNat := by
  unfold sub
  split
  · exact UInt64.toNat_sub_of_le _ _ (by assumption)
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]

theorem div_spec (x y : UInt64) : (div x y).toNat = x.toNat / y.toNat := by
  by_cases h : y = 0
  · simp [div, h]
  · simp [div, h, UInt64.toNat_div]

theorem rem_spec (x y : UInt64) : (rem x y).toNat = x.toNat % y.toNat := by
  by_cases h : y = 0
  · simp [rem, h]
  · simp [rem, h, UInt64.toNat_mod]

/-- A finite expression model includes overflow in intermediate results, even
    when the final mathematical result would fit again. -/
inductive Op where
  | add | mul | sub | div | rem

def Op.exact : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .mul => Nat.mul
  | .sub => Nat.sub
  | .div => Nat.div
  | .rem => Nat.mod

def Op.fast : Op → UInt64 → UInt64 → Option UInt64
  | .add => Zempic.Checked.add
  | .mul => Zempic.Checked.mul
  | .sub => fun x y => some (Zempic.Checked.sub x y)
  | .div => fun x y => some (Zempic.Checked.div x y)
  | .rem => fun x y => some (Zempic.Checked.rem x y)

theorem fast_ok (op : Op) (x y z : UInt64) (h : op.fast x y = some z) :
    z.toNat = op.exact x.toNat y.toNat := by
  have hm := congrArg (Option.map UInt64.toNat) h
  cases op <;> simp only [Op.fast, Op.exact, add_spec, mul_spec, Option.map_some,
    sub_spec, div_spec, rem_spec, spec] at hm ⊢
  all_goals first | exact (Option.some.inj hm).symm | split at hm <;> simp_all

inductive Expr where
  | lit (n : Nat)
  | bin (op : Op) (l r : Expr)

def Expr.exact : Expr → Nat
  | .lit n => n
  | .bin op l r => op.exact l.exact r.exact

def Expr.fast : Expr → Option UInt64
  | .lit n => if n < 2^64 then some (UInt64.ofNat n) else none
  | .bin op l r => do op.fast (← l.fast) (← r.fast)

theorem Expr.correct (e : Expr) (z : UInt64) (h : e.fast = some z) : z.toNat = e.exact := by
  induction e generalizing z with
  | lit n =>
    simp only [fast] at h
    split at h
    · rename_i hn
      cases h
      simp [exact, Nat.mod_eq_of_lt hn]
    · contradiction
  | bin op l r hl hr =>
    cases a : l.fast <;> cases b : r.fast <;> simp [fast, a, b] at h
    rw [exact, ← hl _ a, ← hr _ b]
    exact fast_ok op _ _ _ h

theorem Expr.with_fallback (e : Expr) :
    (e.fast.map UInt64.toNat).getD e.exact = e.exact := by
  cases h : e.fast with
  | none => rfl
  | some z => exact e.correct z h

end Zempic.Checked
