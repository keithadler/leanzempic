import Lean
import Zempic.HigherOrder

/- A proof-carrying recognizer for monomorphic LCNF. A miss leaves the
ordinary emitter in charge. No runtime casts are needed inside the core. -/
namespace Zempic.HigherOrder.Bridge
open Lean (Name FVarId)
open Lean.Compiler

abbrev Locals := List (FVarId × Ty)
def types (xs : Locals) := xs.map Prod.snd
def sig : Signature := fun _ => (.nat,.nat)

structure Checked (xs : Locals) where
  term : Term
  ty : Ty
  evidence : Has sig (types xs) term ty

def readVar (xs : Locals) (x : FVarId) : Option (Checked xs) := do
  let i ← (xs.map Prod.fst).idxOf? x
  match h : (types xs)[i]? with
  | some t => return ⟨.var i,t,.var h⟩
  | none => none

def call (xs : Locals) (f x : Checked xs) : Option (Checked xs) := do
  match h : f.ty with
  | .nat => none
  | .arrow a b =>
    if hx : x.ty = a then
      return ⟨.app f.term x.term,b,.app (h ▸ f.evidence) (hx ▸ x.evidence)⟩
    else none

def bindLet (xs : Locals) (id : FVarId) (v : Checked xs)
    (body : Checked ((id,v.ty)::xs)) : Checked xs :=
  ⟨.app (.lam body.term) v.term,body.ty,.app (.lam body.evidence) v.evidence⟩

def readValue (labels : List Name) (xs : Locals) (v : LCNF.LetValue .pure) :
    Option (Checked xs) := do
  match v with
  | .lit (.nat n) => return ⟨.num n,.nat,.num⟩
  | .fvar f args =>
    let mut acc ← readVar xs f
    for a in args do
      let .fvar x := a | none
      acc ← call xs acc (← readVar xs x)
    return acc
  | .const n _ #[.fvar x] =>
    let i ← labels.idxOf? n
    call xs ⟨.global i,.arrow .nat .nat,.global⟩ (← readVar xs x)
  | _ => none

/-- Only the compiler's canonical zero test and predecessor pattern. -/
def splitNat (zero : FVarId) (k : LCNF.Code .pure) :
    Option (FVarId × LCNF.Code .pure × FVarId × LCNF.Code .pure) := do
  let .let eq (.cases cs) := k | none
  let .const `Nat.decEq _ #[.fvar n, .fvar z] := eq.value | none
  guard (z == zero && cs.typeName == `Bool && cs.discr == eq.fvarId)
  let #[.alt `Bool.true #[] yes, .alt `Bool.false #[] no] := cs.alts | none
  let .let one (.let pred rest) := no | none
  let .lit (.nat 1) := one.value | none
  let .const `Nat.sub _ #[.fvar m, .fvar o] := pred.value | none
  guard (n == m && o == one.fvarId)
  return (n,yes,pred.fvarId,rest)

def decode (labels : List Name) : Nat → (xs : Locals) → LCNF.Code .pure → Option (Checked xs)
  | 0, _, _ => none
  | _+1, xs, .return x => readVar xs x
  | fuel+1, xs, .let d k => do
    if let .lit (.nat 0) := d.value then
      if let some (n,yes,pred,rest) := splitNat d.fvarId k then
        let ys := (d.fvarId,Ty.nat)::xs
        let test ← readVar ys n
        let z ← decode labels fuel ys yes
        let s ← decode labels fuel ((pred,.nat)::ys) rest
        if ht : test.ty = .nat then
          if hs : s.ty = z.ty then
            let c : Checked ys := ⟨.natCase test.term z.term s.term,z.ty,
              .natCase (ht ▸ test.evidence) z.evidence (hs ▸ s.evidence)⟩
            return bindLet xs d.fvarId ⟨.num 0,.nat,.num⟩ c
    let rhs ← readValue labels xs d.value
    let body ← decode labels fuel ((d.fvarId,rhs.ty)::xs) k
    return bindLet xs d.fvarId rhs body
  | _, _, _ => none

/-- Only unboxed natural results and first-order natural callbacks can
cross this boundary. Reject dependent functions and unknown types. -/
def paramTy : Lean.Expr → Option Ty
  | .const `Nat [] => some .nat
  | .forallE _ (.const `Nat []) b _ => (paramTy b).map (.arrow .nat)
  | _ => none

structure Plan (xs : Locals) where
  term : Term
  typed : Has sig (types xs) term .nat

def plan (labels : List Name) (xs : Locals) (body : LCNF.Code .pure) : Option (Plan xs) := do
  let c ← decode labels 128 xs body
  if h : c.ty = .nat then return ⟨c.term, h ▸ c.evidence⟩
  else none

def Plan.code {xs : Locals} (p : Plan xs) := compile xs.length p.term

theorem matches_length {ρ Γ} (env : Matches sig ρ Γ) : ρ.length = Γ.length := by
  induction ρ generalizing Γ with
  | nil => cases env; rfl
  | cons v vs ih =>
    cases env with
    | cons _ rest => simp [ih rest]

/-- A successful decode produces a typed source term. For any well-typed
link environment and matching incoming values, the compiled code either
runs out of fuel or returns exactly the same natural number. -/
theorem accepted {xs : Locals} (c : Plan xs)
    {g : Nat → Term} (defs : ∀ i, Has sig [.nat] (g i) .nat)
    {ρ} (env : Matches sig ρ (types xs)) (k : Nat) :
    (run (link g) k (slots ρ) c.code = .timeout ∧ eval g k ρ c.term = .timeout) ∨
    ∃ n, run (link g) k (slots ρ) c.code = .ok (.num n) ∧
      eval g k ρ c.term = .ok (.num n) := by
  have len : xs.length = ρ.length := by simpa [types] using (matches_length env).symm
  have ok := safety (sig := sig) (g := g) defs env c.typed k
  rw [Plan.code,len,simulation]
  generalize eval g k ρ c.term = r at ok ⊢
  cases r with
  | timeout => exact .inl ⟨rfl,rfl⟩
  | stuck => exact False.elim ok
  | ok v =>
    change Fits sig v .nat at ok
    cases ok with
    | num => exact .inr ⟨_,by simp [translate,lower],rfl⟩

def slotName (i : Nat) := s!"slot{i}"

def hsTy : Ty → String
  | .nat => "ZNat"
  | .arrow a b => s!"({hsTy a} -> {hsTy b})"

/-- Let bindings are encoded as immediate lambda applications by decode.
The target uses strict native Haskell bindings. Calls use ordinary typed
application, avoiding zap and unsafeCoerce inside the body. -/
def render (lit : Nat → String) (names : List String) (d : Nat) : Code → Option String
  | .slot i => if i < d then some (slotName i) else none
  | .lit n => some (lit n)
  | .ref i => names[i]?
  | .box _ => none
  | .zap (.box b) a => do
    let rhs ← render lit names d a
    let k ← render lit names (d+1) b
    return s!"(let \{ !{slotName d} = {rhs} } in {k})"
  | .zap f x => do
    return s!"({← render lit names d f} {← render lit names d x})"
  | .test n z s => do
    let a ← render lit names d n
    let b ← render lit names d z
    let c ← render lit names (d+1) s
    return s!"(case ({a} :: ZNat) of \{ 0 -> {b}; nz -> let \{ !{slotName d} = natSub nz 1 } in {c} })"

end Zempic.HigherOrder.Bridge
