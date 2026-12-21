import Zempic

inductive Chain where
  | nil
  | a (tail : Chain)
  | b (tail : Chain)
  | c (tail : Chain)

inductive Rules where
  | nil
  | rule (lhs rhs : Chain) (rest : Rules)

def weight (x y z : Nat) : Chain → Nat
  | .nil => 0
  | .a t => x + weight x y z t
  | .b t => y + weight x y z t
  | .c t => z + weight x y z t

def certify (x y z : Nat) : Rules → Bool
  | .nil => true
  | .rule l r rs =>
    if weight x y z r < weight x y z l then certify x y z rs else false

-- A rewrite can replace a matching left side anywhere in a word.
def joinWord : Chain → Chain → Chain
  | .nil, s => s
  | .a t, s => .a (joinWord t s)
  | .b t, s => .b (joinWord t s)
  | .c t, s => .c (joinWord t s)

def Contains (l r : Chain) : Rules → Prop
  | .nil => False
  | .rule u v rs => (l = u ∧ r = v) ∨ Contains l r rs

def Reduces (rs : Rules) (after before : Chain) : Prop :=
  ∃ p l r s, Contains l r rs ∧ before = joinWord p (joinWord l s) ∧
    after = joinWord p (joinWord r s)

theorem weight_join (x y z : Nat) (p s : Chain) :
    weight x y z (joinWord p s) = weight x y z p + weight x y z s := by
  induction p <;> simp_all [weight, joinWord, Nat.add_assoc]

theorem rule_decreases {x y z : Nat} {rs : Rules} {l r : Chain}
    (ok : certify x y z rs = true) (mem : Contains l r rs) :
    weight x y z r < weight x y z l := by
  induction rs with
  | nil => contradiction
  | rule u v rest ih =>
    simp only [certify] at ok
    split at ok
    · rcases mem with ⟨rfl, rfl⟩ | later
      · assumption
      · exact ih ok later
    · contradiction

theorem termination_sound {x y z : Nat} {rs : Rules}
    (ok : certify x y z rs = true) : WellFounded (Reduces rs) := by
  apply Subrelation.wf _ (measure (weight x y z)).wf
  rintro _ _ ⟨p, l, r, s, mem, rfl, rfl⟩
  change weight x y z _ < weight x y z _
  simp only [weight_join]
  have := rule_decreases ok mem
  omega

-- Count accepted candidate certificates. Vary weights on every iteration.
def sweep (rs : Rules) (x y z acc : Nat) : Nat → Nat
  | 0 => acc
  | k+1 => sweep rs x y z (if certify (x+k) (y+k) (z+k) rs then acc+1 else acc) k

-- Enumerate a 16 × 16 × 16 cube of successive natural weights.
def grid (rs : Rules) (x y z acc : Nat) : Nat → Nat
  | 0 => acc
  | k+1 =>
    let ok := certify (x + k / 256) (y + k / 16 % 16) (z + k % 16) rs
    grid rs x y z (if ok then acc+1 else acc) k

#zempic certify sweep grid to "build/termination/Checker.hs" mode exact

def parseWord (s : String) : IO Chain := do
  let mut w := Chain.nil
  for ch in s.toList.reverse do
    w ← match ch with
      | 'a' => pure (.a w)
      | 'b' => pure (.b w)
      | 'c' => pure (.c w)
      | _ => throw (IO.userError "invalid symbol")
  return w

def main (args : List String) : IO Unit := do
  let path :: opts := args | throw (IO.userError "expected input file")
  let run := if opts == ["grid"] then grid else sweep
  for line in (← IO.FS.lines path) do
    let a :: b :: c :: n :: rules := line.splitOn " " | throw (IO.userError "bad header")
    let [some x, some y, some z, some count] := [a,b,c,n].map String.toNat?
      | throw (IO.userError "expected natural numbers")
    let mut rs := Rules.nil
    for pair in rules.reverse do
      let [l,r] := pair.splitOn ">" | throw (IO.userError "bad rule")
      rs := .rule (← parseWord l) (← parseWord r) rs
    let start ← IO.monoNanosNow
    let result := run rs x y z 0 count
    let stop ← IO.monoNanosNow
    IO.println s!"{result} {stop-start}"
