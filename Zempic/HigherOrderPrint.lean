import Zempic.Emit
import Zempic.HigherOrder

namespace Zempic.HigherOrder

def localName (i : Nat) := s!"v{i}"

-- The two strict bindings preserve the order of evaluation in the core.
-- Their names cannot collide with named slots (vN) or globals (gN).
def printCode (d : Nat) : Code → String
  | .lit n => s!"(zo { (natLiteral false n).1 })"
  | .slot i => localName i
  | .ref i => s!"(zo g{i})"
  | .box b => "(" ++ closureLet "boxed" (localName d) (printCode (d+1) b) "boxed" 1 ++ ")"
  | .zap f x =>
    s!"(let \{ !fn = {printCode d f} } in let \{ !arg = {printCode d x} } in {zapArg "fn" ("arg","Any")})"
  | .test n z s =>
    s!"(case (zu ({printCode d n}) :: ZNat) of \{ 0 -> {printCode d z}; k -> let \{ !{localName d} = zo (natSub k 1) } in {printCode (d+1) s} })"

/-- Surface grammar, spelling out lambda binding and boxed application
independently of the production helper definitions. -/
inductive Renders : Nat → Code → String → Prop where
  | lit {d n} : Renders d (.lit n) s!"(zo {s!"({n} :: ZNat)"})"
  | slot {d i} : Renders d (.slot i) s!"v{i}"
  | ref {d i} : Renders d (.ref i) s!"(zo g{i})"
  | box {d b text} : Renders (d+1) b text →
      Renders d (.box b) ("(" ++ s!"let \{ {"boxed"} = zo (\\{s!"v{d}"} ->\n{"      "}{text}) } in\n{"  "}{"boxed"}" ++ ")")
  | zap {d f x a b} : Renders d f a → Renders d x b →
      Renders d (.zap f x) s!"(let \{ !fn = {a} } in let \{ !arg = {b} } in {"(zap fn arg)"})"
  | test {d n z s a b c} : Renders d n a → Renders d z b → Renders (d+1) s c →
      Renders d (.test n z s)
        s!"(case (zu ({a}) :: ZNat) of \{ 0 -> {b}; k -> let \{ !{s!"v{d}"} = zo (natSub k 1) } in {c} })"

theorem printed (d : Nat) (e : Code) : Renders d e (printCode d e) := by
  induction e generalizing d with
  | lit => exact .lit
  | slot => exact .slot
  | ref => exact .ref
  | box b ih =>
    rw [printCode,closureLet,show pad (1+2) = "      " by decide,show pad 1 = "  " by decide]
    exact .box (ih (d+1))
  | zap f x hf hx =>
    rw [printCode,show zapArg "fn" ("arg","Any") = "(zap fn arg)" by decide]
    exact .zap (hf d) (hx d)
  | test _ _ _ hn hz hs => exact .test (hn d) (hz d) (hs (d+1))

/-- The normal emitter folds zapArg over an arbitrary array of typed
operands. Each step boxes a concrete operand once and leaves Any alone. -/
inductive Spine : String → List (String × String) → String → Prop where
  | nil {f} : Spine f [] f
  | boxed {f x xs out} : Spine s!"(zap {f} {x})" xs out →
      Spine f ((x,"Any")::xs) out
  | concrete {f x t xs out} : t ≠ "Any" →
      Spine s!"(zap {f} {s!"(zo {x})"})" xs out →
      Spine f ((x,t)::xs) out

theorem zap_spine (args : Array (String × String)) (f : String) :
    Spine f args.toList (args.foldl zapArg f) := by
  rw [← Array.foldl_toList]
  generalize args.toList = xs
  induction xs generalizing f with
  | nil => exact .nil
  | cons pair xs ih =>
    obtain ⟨x,t⟩ := pair
    rw [List.foldl_cons]
    by_cases h : t = "Any"
    · subst t
      apply Spine.boxed
      simp only [zapArg,coerce,beq_self_eq_true,ite_true]
      exact ih _
    · apply Spine.concrete h
      simp [zapArg,coerce,h]
      exact ih _

end Zempic.HigherOrder
