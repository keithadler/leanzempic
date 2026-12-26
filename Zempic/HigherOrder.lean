import Init

/- Strict higher-order core. Source variables are distances from the newest
binder. Target slots are numbered from the outermost binder. A global label
names a unary body and can refer to any other label, including itself. -/
namespace Zempic.HigherOrder

inductive Term where
  | num (n : Nat)
  | var (i : Nat)
  | global (label : Nat)
  | lam (body : Term)
  | app (f arg : Term)
  | natCase (scrut zero succ : Term)

inductive Code where
  | lit (n : Nat)
  | slot (i : Nat)
  | ref (label : Nat)
  | box (body : Code)
  | zap (f arg : Code)
  | test (scrut zero succ : Code)

def compile (depth : Nat) : Term → Code
  | .num n => .lit n
  | .var i => .slot (if i < depth then depth - 1 - i else depth)
  | .global i => .ref i
  | .lam b => .box (compile (depth+1) b)
  | .app f x => .zap (compile depth f) (compile depth x)
  | .natCase n z s => .test (compile depth n) (compile depth z) (compile (depth+1) s)

inductive Value (α : Type) where
  | num (n : Nat)
  | closure (body : α) (captured : List (Value α))

inductive Outcome (α : Type) where
  | timeout
  | stuck
  | ok (v : Value α)

abbrev Env (α : Type) := List (Value α)

def lower : Value Term → Value Code
  | .num n => .num n
  | .closure b xs => .closure (compile (xs.length+1) b)
      (xs.attach.map (fun ⟨v,_⟩ => lower v)).reverse
termination_by v => sizeOf v
decreasing_by
  have h := List.sizeOf_lt_of_mem (by assumption : _ ∈ xs)
  simp only [Value.closure.sizeOf_spec]
  omega

def slots (ρ : Env Term) := (ρ.map lower).reverse

theorem lower_closure (b : Term) (ρ : Env Term) :
    lower (.closure b ρ) = .closure (compile (ρ.length+1) b) (slots ρ) := by
  rw [lower]
  simp [slots]

def translate : Outcome Term → Outcome Code
  | .ok v => .ok (lower v)
  | .timeout => .timeout
  | .stuck => .stuck

theorem lookup (ρ : Env Term) (i : Nat) :
    (slots ρ)[if i < ρ.length then ρ.length-1-i else ρ.length]? =
      ρ[i]?.map lower := by
  unfold slots
  split
  · rename_i h
    rw [List.getElem?_reverse (by simp; omega), List.length_map]
    rw [show ρ.length - 1 - (ρ.length - 1 - i) = i by omega, List.getElem?_map]
  · rename_i h
    rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by omega)]
    rfl

def eval (globals : Nat → Term) : Nat → Env Term → Term → Outcome Term
  | 0, _, _ => .timeout
  | _+1, _, .num n => .ok (.num n)
  | _+1, ρ, .var i => (ρ[i]?.map Outcome.ok).getD .stuck
  | _+1, _, .global i => .ok (.closure (globals i) [])
  | _+1, ρ, .lam b => .ok (.closure b ρ)
  | k+1, ρ, .app f x =>
    match eval globals k ρ f with
    | .timeout => .timeout
    | .ok (.closure body saved) =>
      match eval globals k ρ x with
      | .ok v => eval globals k (v :: saved) body
      | .timeout => .timeout
      | .stuck => .stuck
    | _ => .stuck
  | k+1, ρ, .natCase n z s =>
    match eval globals k ρ n with
    | .ok (.num 0) => eval globals k ρ z
    | .ok (.num (i+1)) => eval globals k (.num i :: ρ) s
    | .timeout => .timeout
    | _ => .stuck

def run (globals : Nat → Code) : Nat → Env Code → Code → Outcome Code
  | 0, _, _ => .timeout
  | _+1, _, .lit n => .ok (.num n)
  | _+1, ρ, .slot i => (ρ[i]?.map Outcome.ok).getD .stuck
  | _+1, _, .ref i => .ok (.closure (globals i) [])
  | _+1, ρ, .box b => .ok (.closure b ρ)
  | k+1, ρ, .zap f x =>
    match run globals k ρ f with
    | .timeout => .timeout
    | .ok (.closure body saved) =>
      match run globals k ρ x with
      | .ok v => run globals k (saved ++ [v]) body
      | .timeout => .timeout
      | .stuck => .stuck
    | _ => .stuck
  | k+1, ρ, .test n z s =>
    match run globals k ρ n with
    | .ok (.num 0) => run globals k ρ z
    | .ok (.num (i+1)) => run globals k (ρ ++ [.num i]) s
    | .timeout => .timeout
    | _ => .stuck


def link (g : Nat → Term) (i : Nat) := compile 1 (g i)

theorem slots_cons (v : Value Term) (ρ : Env Term) :
    slots (v :: ρ) = slots ρ ++ [lower v] := by simp [slots]

/-- Fuel measures call-tree depth. No termination assumption on globals or
on functions passed as values. The statement includes escaping closures. -/
theorem simulation (g : Nat → Term) (k : Nat) (ρ : Env Term) (e : Term) :
    run (link g) k (slots ρ) (compile ρ.length e) = translate (eval g k ρ e) := by
  induction k generalizing ρ e with
  | zero => rfl
  | succ k ih =>
    cases e with
    | num n => simp [compile,run,eval,translate,lower]
    | var i =>
      simp only [compile,run,eval,lookup]
      cases ρ[i]? <;> rfl
    | global i => simp [compile,run,eval,translate,lower_closure,link,slots]
    | lam b => simp [compile,run,eval,translate,lower_closure]
    | app f x =>
      simp only [compile,run,eval,ih]
      cases eval g k ρ f with
      | ok vf =>
        cases vf with
        | num n => simp [translate,lower]
        | closure body saved =>
          simp only [translate,lower_closure]
          cases eval g k ρ x with
          | ok vx => simpa only [translate,slots_cons,List.length_cons] using ih (vx::saved) body
          | _ => rfl
      | _ => rfl
    | natCase n z s =>
      simp only [compile,run,eval,ih]
      cases eval g k ρ n with
      | ok v =>
        cases v with
        | closure => simp [translate,lower_closure]
        | num i =>
          cases i with
          | zero => simp [translate,lower]
          | succ i =>
            simp only [translate,lower]
            simpa only [translate,slots_cons,List.length_cons,lower] using ih (.num i::ρ) s
      | _ => rfl


/-- Divergence here means that no finite derivation returns or gets stuck.
It is distinguished from an attempted application of a non-function. -/
theorem divergence_iff (g : Nat → Term) (e : Term) :
    (∀ k, run (link g) k [] (compile 0 e) = .timeout) ↔
    (∀ k, eval g k [] e = .timeout) := by
  apply forall_congr'
  intro k
  rw [show run (link g) k [] (compile 0 e) = _ from simulation g k [] e]
  cases eval g k [] e <;> simp [translate]

theorem returns_iff (g : Nat → Term) (e : Term) (n : Nat) :
    (∃ k, run (link g) k [] (compile 0 e) = .ok (.num n)) ↔
    (∃ k, eval g k [] e = .ok (.num n)) := by
  apply exists_congr
  intro k
  rw [show run (link g) k [] (compile 0 e) = _ from simulation g k [] e]
  cases eval g k [] e with
  | ok v => cases v <;> simp [translate,lower,lower_closure]
  | _ => simp [translate]

/-- An unguarded recursive global really does time out at every bound. -/
theorem unguarded (g : Nat → Term) (i : Nat)
    (cycle : g i = .app (.global i) (.var 0)) (k : Nat) (v : Value Term) :
    eval g k [v] (g i) = .timeout := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv => lhs; arg 4; rw [cycle]
    cases k with
    | zero => rfl
    | succ k => exact ih


inductive Ty where
  | nat
  | arrow (dom cod : Ty)
  deriving DecidableEq

abbrev Signature := Nat → Ty × Ty

inductive Has (sig : Signature) : List Ty → Term → Ty → Prop where
  | num {Γ n} : Has sig Γ (.num n) .nat
  | var {Γ : List Ty} {i t} : Γ[i]? = some t → Has sig Γ (.var i) t
  | global {Γ i} : Has sig Γ (.global i) (.arrow (sig i).1 (sig i).2)
  | lam {Γ b s t} : Has sig (s::Γ) b t → Has sig Γ (.lam b) (.arrow s t)
  | app {Γ f x s t} : Has sig Γ f (.arrow s t) → Has sig Γ x s → Has sig Γ (.app f x) t
  | natCase {Γ n z s t} : Has sig Γ n .nat → Has sig Γ z t → Has sig (.nat::Γ) s t →
      Has sig Γ (.natCase n z s) t

mutual
inductive Fits (sig : Signature) : Value Term → Ty → Prop where
  | num {n} : Fits sig (.num n) .nat
  | closure {Γ ρ b s t} : Matches sig ρ Γ → Has sig (s::Γ) b t →
      Fits sig (.closure b ρ) (.arrow s t)

inductive Matches (sig : Signature) : Env Term → List Ty → Prop where
  | nil : Matches sig [] []
  | cons {v t ρ Γ} : Fits sig v t → Matches sig ρ Γ → Matches sig (v::ρ) (t::Γ)
end

variable {sig : Signature} {g : Nat → Term}

theorem Matches.lookup {ρ Γ} {i : Nat} {t} (env : Matches sig ρ Γ) (h : Γ[i]? = some t) :
    ∃ v, ρ[i]? = some v ∧ Fits sig v t := by
  induction i generalizing Γ ρ with
  | zero =>
    cases env with
    | nil => cases h
    | cons v _ => cases h; exact ⟨_,rfl,v⟩
  | succ i ih =>
    cases env with
    | nil => cases h
    | cons _ rest => exact ih rest h

def Safe (sig : Signature) (t : Ty) : Outcome Term → Prop
  | .timeout => True
  | .stuck => False
  | .ok v => Fits sig v t

theorem safety (defs : ∀ i, Has sig [(sig i).1] (g i) (sig i).2)
    {Γ ρ e t} (env : Matches sig ρ Γ) (typed : Has sig Γ e t) (k : Nat) :
    Safe sig t (eval g k ρ e) := by
  induction k generalizing Γ ρ e t with
  | zero => trivial
  | succ k ih =>
    cases typed with
    | num => exact Fits.num
    | var h =>
      obtain ⟨v,hv,ok⟩ := env.lookup h
      simp [eval,hv,Safe,ok]
    | global => exact Fits.closure .nil (defs _)
    | lam body => exact Fits.closure env body
    | @app _ f x _ _ hf hx =>
      have funOk := ih env hf
      have argOk := ih env hx
      rw [eval]
      generalize eval g k ρ f = res at funOk ⊢
      cases res with
      | timeout => trivial
      | stuck => assumption
      | ok v =>
        change Fits .. at funOk
        cases funOk with
        | closure saved body =>
          generalize eval g k ρ x = res at argOk ⊢
          cases res with
          | timeout => trivial
          | stuck => assumption
          | ok w => exact ih (.cons argOk saved) body
    | @natCase _ n z s _ hn hz hs =>
      have numOk := ih env hn
      rw [eval]
      generalize eval g k ρ n = res at numOk ⊢
      cases res with
      | timeout => trivial
      | stuck => assumption
      | ok v =>
        change Fits .. at numOk
        cases numOk with
        | @num i =>
          cases i with
          | zero => exact ih env hz
          | succ i => exact ih (.cons .num env) hs


/-- The modeled target cannot misapply a number or inspect a function as
a natural number, provided the global definitions and the input are typed. -/
theorem no_stuck (defs : ∀ i, Has sig [(sig i).1] (g i) (sig i).2)
    {e t} (typed : Has sig [] e t) (k : Nat) :
    run (link g) k [] (compile 0 e) ≠ .stuck := by
  have h := safety defs .nil typed k
  rw [show run (link g) k [] (compile 0 e) = _ from simulation g k [] e]
  generalize eval g k [] e = res at h ⊢
  cases res <;> simp_all [Safe,translate]

end Zempic.HigherOrder
