import Zempic.Bridge
import Zempic.Arithmetic

namespace Zempic.HigherOrder.Bridge

/-- Word-mode values, including recursively captured environments. -/
inductive Packed where
  | word (n : UInt64)
  | fn (body : Code) (saved : List Packed)

def unpack : Packed → Value Code
  | .word w => .num w.toNat
  | .fn b xs => .closure b (xs.attach.map fun ⟨x,_⟩ => unpack x)
termination_by x => sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem (by assumption : _ ∈ xs)
  simp only [Packed.fn.sizeOf_spec]
  omega

theorem unpack_fn (b : Code) (xs : List Packed) :
    unpack (.fn b xs) = .closure b (xs.map unpack) := by
  rw [unpack]
  simp

/-- None requests exact fallback. Timeout and invalid code stay distinct. -/
inductive Answer where
  | timeout
  | stuck
  | ok (v : Packed)

def widen : Answer → Outcome Code
  | .timeout => .timeout
  | .stuck => .stuck
  | .ok v => .ok (unpack v)

def wordRun (g : Nat → Code) : Nat → List Packed → Code → Option Answer
  | 0, _, _ => some .timeout
  | _+1, _, .lit n => if n < 2^64 then some (.ok (.word (UInt64.ofNat n))) else none
  | _+1, ρ, .slot i => some ((ρ[i]?.map Answer.ok).getD .stuck)
  | _+1, _, .ref i => some (.ok (.fn (g i) []))
  | _+1, ρ, .box b => some (.ok (.fn b ρ))
  | k+1, ρ, .zap f x =>
    match wordRun g k ρ f with
    | none => none
    | some .timeout => some .timeout
    | some (.ok (.fn body saved)) =>
      match wordRun g k ρ x with
      | some (.ok v) => wordRun g k (saved ++ [v]) body
      | other => other
    | _ => some .stuck
  | k+1, ρ, .test n z s =>
    match wordRun g k ρ n with
    | none => none
    | some .timeout => some .timeout
    | some (.ok (.word w)) =>
      if w = 0 then wordRun g k ρ z
      else wordRun g k (ρ ++ [.word (Checked.sub w 1)]) s
    | _ => some .stuck

theorem word_correct (g : Nat → Code) (k : Nat) (ρ : List Packed) (c : Code)
    {a : Answer} (h : wordRun g k ρ c = some a) :
    run g k (ρ.map unpack) c = widen a := by
  induction k generalizing ρ c a with
  | zero => cases h; rfl
  | succ k ih =>
    cases c with
    | lit n =>
      simp only [wordRun] at h
      split at h
      · rename_i small
        cases h
        simp [run,widen,unpack,Nat.mod_eq_of_lt small]
      · contradiction
    | slot i =>
      cases h
      simp only [run,List.getElem?_map]
      cases ρ[i]? <;> rfl
    | ref i => cases h; simp [run,widen,unpack_fn]
    | box b => cases h; simp [run,widen,unpack_fn]
    | zap f x =>
      simp only [wordRun] at h
      rw [run]
      cases hf : wordRun g k ρ f with
      | none => simp [hf] at h
      | some af =>
        rw [ih _ _ hf]
        rw [hf] at h
        cases af with
        | timeout | stuck => cases h; rfl
        | ok vf =>
          cases vf with
          | word => cases h; simp [widen,unpack]
          | fn body saved =>
            simp only [widen,unpack_fn] at *
            cases hx : wordRun g k ρ x with
            | none => simp [hx] at h
            | some ax =>
              rw [ih _ _ hx]
              rw [hx] at h
              cases ax with
              | timeout | stuck => cases h; rfl
              | ok v =>
                simpa only [List.map_append,List.map_cons,List.map_nil,widen] using ih (saved ++ [v]) body h
    | test n z s =>
      simp only [wordRun] at h
      rw [run]
      cases hn : wordRun g k ρ n with
      | none => simp [hn] at h
      | some an =>
        rw [ih _ _ hn]
        rw [hn] at h
        cases an with
        | timeout | stuck => cases h; rfl
        | ok v =>
          cases v with
          | fn => cases h; simp [widen,unpack_fn]
          | word w =>
            simp only [widen,unpack]
            by_cases hz : w = 0
            · subst w
              exact ih ρ z h
            · simp [hz] at h
              have pos : 0 < w.toNat := Nat.pos_of_ne_zero (fun eq => hz (UInt64.toNat_inj.mp eq))
              have recStep := ih _ _ h
              simp only [List.map_append,List.map_cons,List.map_nil,unpack,
                Checked.sub_spec,UInt64.toNat_one] at recStep
              rw [show w.toNat = (w.toNat-1)+1 by omega]
              exact recStep

mutual
  def pack : Value Code → Option Packed
    | .num n => if n < 2^64 then some (.word (UInt64.ofNat n)) else none
    | .closure b vs => (packEnv vs).map (.fn b)

  def packEnv : List (Value Code) → Option (List Packed)
    | [] => some []
    | x :: xs => (pack x).bind fun p => (packEnv xs).map (p :: ·)
end

mutual
  theorem unpack_pack (v : Value Code) (p : Packed) (h : pack v = some p) : unpack p = v := by
    cases v with
    | num n =>
      simp only [pack] at h
      split at h
      · rename_i small
        cases h
        simp [unpack,Nat.mod_eq_of_lt small]
      · contradiction
    | closure b vs =>
      simp only [pack,Option.map_eq_some_iff] at h
      obtain ⟨xs,h,rfl⟩ := h
      rw [unpack_fn,unpack_env vs xs h]

  theorem unpack_env (vs : List (Value Code)) (ps : List Packed) (h : packEnv vs = some ps) :
      ps.map unpack = vs := by
    cases vs with
    | nil => cases h; rfl
    | cons v vs =>
      simp only [packEnv,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
      obtain ⟨p,hp,xs,hxs,rfl⟩ := h
      rw [List.map_cons,unpack_pack v p hp,unpack_env vs xs hxs]
end

def autoRun (g : Nat → Code) (k : Nat) (ρ : List (Value Code)) (c : Code) : Outcome Code :=
  match (packEnv ρ).bind (fun ps => wordRun g k ps c) with
  | some a => widen a
  | none => run g k ρ c

theorem auto_correct (g : Nat → Code) (k : Nat) (ρ : List (Value Code)) (c : Code) :
    autoRun g k ρ c = run g k ρ c := by
  unfold autoRun
  cases h : packEnv ρ with
  | none => rfl
  | some ps =>
    simp only [Option.bind_some]
    cases hw : wordRun g k ps c with
    | none => rfl
    | some a =>
      have eq := word_correct g k ps c hw
      rw [unpack_env ρ ps h] at eq
      exact eq.symm

theorem plan_correct {xs : Locals} (p : Plan xs)
    {g : Nat → Term} (defs : ∀ i, Has sig [.nat] (g i) .nat)
    {ρ} (env : Matches sig ρ (types xs)) (k : Nat) :
    (autoRun (link g) k (slots ρ) p.code = .timeout ∧ eval g k ρ p.term = .timeout) ∨
    ∃ n, autoRun (link g) k (slots ρ) p.code = .ok (.num n) ∧
      eval g k ρ p.term = .ok (.num n) := by
  rw [auto_correct]
  exact accepted p defs env k

end Zempic.HigherOrder.Bridge
