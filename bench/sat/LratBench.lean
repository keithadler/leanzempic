import Zempic

-- Positive-hint LRAT subset. Literals are 2*v + sign, with v starting at 1.
-- Id zero represents a deletion. The reader validates bounds and syntax.
structure ProofLine where
  id : Nat
  lits : List Nat
  hints : List Nat

def opposite (l : Nat) := if l % 2 == 0 then l+1 else l-1

-- The current addition id timestamps the literals assumed false.
-- Zero means conflict, one means satisfied or non-unit.
def unitLit (marks : Array Nat) (stamp : Nat) : List Nat → Nat → Nat
  | [], u => u
  | l::ls, u =>
    if l < 2 || marks[opposite l]! == stamp then 1
    else if marks[l]! == stamp then unitLit marks stamp ls u
    else if u == 0 then unitLit marks stamp ls l
    else 1

structure Assignment where
  stamp : Nat
  marks : Array Nat

def replay (db : Array (List Nat)) (a : Assignment) :
    List Nat → Option (Array Nat)
  | [] => none
  | h::hs =>
    if h == 0 || h >= db.size then none else
    let u := unitLit a.marks a.stamp db[h]! 0
    if u == 0 then (if hs.isEmpty then some a.marks else none)
    else if u == 1 then none
    else replay db ⟨a.stamp, a.marks.set! (opposite u) a.stamp⟩ hs

structure Table where
  db : Array (List Nat)
  marks : Array Nat

def forgetClauses (t : Table) : List Nat → Table
  | [] => t
  | h::hs => forgetClauses ⟨t.db.set! h [0], t.marks⟩ hs

def assumeFalse (a : Assignment) : List Nat → Assignment
  | [] => a
  | l::ls => assumeFalse ⟨a.stamp, a.marks.set! l a.stamp⟩ ls

def runLines (t : Table) : List ProofLine → Bool
  | [] => false
  | r::rs =>
    let db := t.db
    let marks := t.marks
    if r.id == 0 then
      if r.hints.any (fun h => h == 0 || h >= db.size) then false
      else runLines (forgetClauses t r.hints) rs
    else if r.id != db.size then false
    else
      let m := assumeFalse ⟨r.id, marks⟩ r.lits
      match replay db m r.hints with
      | none => false
      | some m =>
        if r.lits.isEmpty then rs.isEmpty
        else runLines ⟨db.push r.lits, m⟩ rs

def checkLR (n : Nat) (f : List (List Nat)) (rows : List ProofLine) : Bool :=
  runLines ⟨f.foldl (fun a c => a.push c) #[[]], Array.replicate (2*n+2) 0⟩ rows

#zempic checkLR to "build/sat/Lrat.hs"
