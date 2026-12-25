import Zempic.Arithmetic
import Zempic.Emit

/- A translation theorem for the closed binary Nat fragment. The target syntax
   describes fully applied runtime calls, with atomized operands. -/
namespace Zempic.Checked

def Op.source : Op → Lean.Name
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .div => ``Nat.div
  | .rem => ``Nat.mod

/-- Target syntax. Only calls with a known runtime meaning are admitted. -/
inductive HOp where
  | plus | minus | times | quot | mod

def HOp.name : HOp → String
  | .plus => "natAdd"
  | .minus => "natSub"
  | .times => "natMul"
  | .quot => "natDiv"
  | .mod => "natMod"

def Op.lower : Op → HOp
  | .add => .plus
  | .sub => .minus
  | .mul => .times
  | .div => .quot
  | .rem => .mod

theorem lookup_correct (op : Op) :
    primitive? op.source = some (op.source, op.lower.name, ["ZNat","ZNat"], "ZNat") := by
  cases op <;> rfl

/-- Production application printer on typed operands. -/
def printCall (op : Op) (x y : String) : String × String :=
  match primitive? op.source with
  | some (_,hs,tys,ret) => Zempic.apply hs tys ret #[(x,"ZNat"),(y,"ZNat")] false
  | none => ("","")

theorem printCall_correct (op : Op) (x y : String) :
    printCall op x y = (op.lower.name ++ " " ++ x ++ " " ++ y, "ZNat") := by
  unfold printCall
  rw [lookup_correct]
  simp [Zempic.apply, coerce, List.zipIdx, String.intercalate, String.append_assoc]
  exact @String.append_assoc x " " y

inductive HExpr where
  | literal (n : Nat)
  | overflow
  | call (op : HOp) (l r : HExpr)

def HExpr.render : HExpr → String
  | .literal n => s!"({n} :: ZNat)"
  | .overflow => "(overflow :: ZNat)"
  | .call op l r => op.name ++ " " ++ ("(" ++ l.render ++ ")") ++ " " ++ ("(" ++ r.render ++ ")")

def Expr.lower (fastMode : Bool) : Expr → HExpr
  | .lit n => if fastMode && n ≥ 2^64 then .overflow else .literal n
  | .bin op l r => .call op.lower (l.lower fastMode) (r.lower fastMode)

/-- Compose the real literal and application printers on expression trees. -/
def Expr.emit (fastMode : Bool) : Expr → String × String
  | .lit n => natLiteral fastMode n
  | .bin op l r => printCall op ("(" ++ (l.emit fastMode).1 ++ ")") ("(" ++ (r.emit fastMode).1 ++ ")")

theorem Expr.print_correct (e : Expr) (mode : Bool) :
    e.emit mode = ((e.lower mode).render,"ZNat") := by
  induction e with
  | lit n => simp only [emit, natLiteral, lower]; split <;> rfl
  | bin op l r hl hr => simp only [emit,hl,hr,printCall_correct,lower,HExpr.render]

/-- Natural operations with the runtime's explicit zero-divisor branches. -/
def HOp.natural : HOp → Nat → Nat → Nat
  | .plus => (· + ·)
  | .minus => fun a b => if a ≥ b then a - b else 0
  | .times => (· * ·)
  | .quot => fun a b => if b = 0 then 0 else a / b
  | .mod => fun a b => if b = 0 then a else a % b

def HOp.word : HOp → UInt64 → UInt64 → Option UInt64
  | .plus => add
  | .minus => fun a b => some (sub a b)
  | .times => mul
  | .quot => fun a b => some (div a b)
  | .mod => fun a b => some (rem a b)

theorem Op.natural_correct (op : Op) (a b : Nat) :
    op.lower.natural a b = op.exact a b := by
  cases op <;> simp [lower,HOp.natural,exact]
  · omega
  · split
    · subst b; exact (Nat.div_zero a).symm
    · rfl
  · split
    · subst b; exact (Nat.mod_zero a).symm
    · rfl

theorem Op.word_correct (op : Op) : op.lower.word = op.fast := by cases op <;> rfl

def HExpr.natural : HExpr → Option Nat
  | .literal n => some n
  | .overflow => none
  | .call op l r => do return op.natural (← l.natural) (← r.natural)

def HExpr.word : HExpr → Option UInt64
  | .literal n => if n < 2^64 then some (UInt64.ofNat n) else none
  | .overflow => none
  | .call op l r => do op.word (← l.word) (← r.word)

theorem Expr.exact_correct (e : Expr) : (e.lower false).natural = some e.exact := by
  induction e with
  | lit n => simp [lower,HExpr.natural,exact]
  | bin op l r hl hr => simp [lower,HExpr.natural,hl,hr,Op.natural_correct,exact]

theorem Expr.word_correct (e : Expr) : (e.lower true).word = e.fast := by
  induction e with
  | lit n =>
    by_cases h : n < 2^64
    · simp [lower,HExpr.word,fast,h,Nat.not_le.mpr h]
    · simp [lower,HExpr.word,fast,h,Nat.le_of_not_lt h]
  | bin op l r hl hr => simp only [lower,HExpr.word,hl,hr,Op.word_correct,fast]

/-- Both printed expressions have the declared target syntax. Evaluating the
checked worker and retrying the exact worker on overflow gives the source value. -/
theorem Expr.translation (e : Expr) :
    ∃ w n : HExpr, e.emit true = (w.render,"ZNat") ∧
      e.emit false = (n.render,"ZNat") ∧
      (w.word.map UInt64.toNat).orElse (fun _ => n.natural) = some e.exact := by
  refine ⟨e.lower true, e.lower false, e.print_correct true, e.print_correct false, ?_⟩
  rw [e.word_correct,e.exact_correct]
  cases h : e.fast with
  | none => rfl
  | some z => exact congrArg some (e.correct z h)

/-- A model of the exact runtime on a 64-bit host. Every call to shiftR
uses a count representable as a signed Int. -/
def shiftChunks (x y : Nat) : Nat :=
  if y ≤ 2^63 - 1 then x >>> y
  else if x = 0 then 0
  else shiftChunks (x >>> (2^63 - 1)) (y - (2^63 - 1))
termination_by y
decreasing_by omega

theorem shiftChunks_correct (x y : Nat) : shiftChunks x y = x >>> y := by
  induction x, y using shiftChunks.induct with
  | case1 x y small => rw [shiftChunks, ite_eq_left small]
  | case2 y big =>
    rw [shiftChunks, ite_eq_right big, ite_eq_left rfl, Nat.zero_shiftRight]
  | case3 x y big nz ih =>
    rw [shiftChunks, ite_eq_right big, ite_eq_right nz, ih, ← Nat.shiftRight_add,
        Nat.add_sub_of_le (Nat.le_of_not_ge big)]

end Zempic.Checked
