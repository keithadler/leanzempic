import Zempic.FlowProofs

open Lean Compiler LCNF
namespace Zempic.Own

local instance : LawfulBEq FVarId where
  rfl := by intro a; cases a with | mk n => change (n == n) = true; simp
  eq_of_beq := by
    intro a b hab
    cases a; cases b
    rename_i n m
    change (n == m) = true at hab
    simp_all

private theorem union_spec {s t : FVS} {x : FVarId} :
    x ∈ s.union t ↔ x ∈ s ∨ x ∈ t := by
  change x ∈ s ∪ t ↔ _
  simpa only [Std.HashSet.contains_iff_mem] using
    (Std.HashSet.mem_union_iff (m₁ := s) (m₂ := t) (k := x))

abbrev Outside (x : FVarId) (ps : Array (Param .pure)) :=
  ∀ p ∈ ps, p.fvarId ≠ x

private theorem unbound {x : FVarId} {ps : Array (Param .pure)} {s : FVS}
    (out : Outside x ps) (h : x ∈ s) :
    x ∈ ps.foldl (fun t p => t.erase p.fvarId) s := by
  rw [← Array.foldl_toList]
  unfold Outside at out
  simp only [← Array.mem_toList_iff] at out
  generalize ps.toList = xs at *
  induction xs generalizing s with
  | nil => exact h
  | cons y ys ih =>
    simp at out
    exact ih (by simp [out.1,h]) out.2

private theorem accum {β : Type} (xs : Array β) (f : FVS → β → FVS)
    (adds : β → Prop) (x : FVarId)
    (step : ∀ s a, x ∈ s ∨ adds a → x ∈ f s a)
    (s : FVS) (h : x ∈ s ∨ ∃ a ∈ xs, adds a) : x ∈ xs.foldl f s := by
  rw [← Array.foldl_toList]
  simp only [← Array.mem_toList_iff] at h
  generalize xs.toList = l at *
  induction l generalizing s with
  | nil => simpa using h
  | cons y ys ih =>
    apply ih
    rcases h with h|⟨a,ha,h⟩
    · exact .inl (step s y (.inl h))
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .inl (step _ _ (.inr h))
    · exact .inr ⟨a,ha,h⟩

private theorem args_live (x : FVarId) (s : FVS) (args : Array (Arg .pure))
    (h : x ∈ s ∨ Arg.fvar x ∈ args) :
    x ∈ args.foldl (fun t a => argFv a t) s := by
  apply accum args _ (fun a => a = .fvar x)
  · intro t a ha
    rcases ha with old | rfl
    · cases a <;> simp [argFv,old]
    · simp [argFv]
  · simpa using h

/-- Occurrences in the computational arguments of a pure binding. -/
inductive Reads (x : FVarId) : LetValue .pure → Prop where
  | callee {args} : Reads x (.fvar x args)
  | actual {f args} : Arg.fvar x ∈ args → Reads x (.fvar f args)
  | constArg {c us args} : Arg.fvar x ∈ args → Reads x (.const c us args)
  | projection {c i} : Reads x (.proj c i x)

theorem Reads.live {x v} (h : Reads x v) : x ∈ valFv v := by
  cases h with
  | callee => exact args_live _ _ _ (.inl (by simp))
  | actual mem | constArg mem => exact args_live _ _ _ (.inr mem)
  | projection => simp [valFv]

/-- A witness of a lexical use, independent of the hash-set traversal.
The predicate j marks jumps whose bodies require x. -/
inductive Uses (x : FVarId) : (FVarId → Prop) → Code .pure → Prop where
  | rhs {j d k} : Reads x d.value → Uses x j (.let d k)
  | cont {j d k} : d.fvarId ≠ x → Uses x j k → Uses x j (.let d k)
  | closure {j d k} : Outside x d.params → Uses x j d.value → Uses x j (.fun d k)
  | rest {j d k} : Uses x j k → Uses x j (.fun d k)
  | join {j d k} : Uses x (fun i => i ≠ d.fvarId ∧ j i) k → Uses x j (.jp d k)
  | through {j d k} : Outside x d.params → Uses x j d.value →
      Uses x (fun i => i = d.fvarId ∨ j i) k → Uses x j (.jp d k)
  | jump {j i args} : j i → Uses x j (.jmp i args)
  | arg {j i args} : Arg.fvar x ∈ args → Uses x j (.jmp i args)
  | test {j cs} : cs.discr = x → Uses x j (.cases cs)
  | branch {j cs n ps k} : Alt.alt n ps k ∈ cs.alts → Outside x ps → Uses x j k →
      Uses x j (.cases cs)
  | fallback {j cs k} : Alt.default k ∈ cs.alts → Uses x j k → Uses x j (.cases cs)
  | result {j} : Uses x j (.return x)

theorem Uses.live {x j c} (use : Uses x j c)
    (jf : Std.HashMap FVarId FVS) (ok : ∀ i, j i → x ∈ jf.getD i {}) :
    x ∈ fvCode jf c := by
  induction use generalizing jf with
  | rhs h => rw [fvCode]; exact union_spec.mpr (.inr h.live)
  | cont ne _ ih =>
    rw [fvCode]
    exact union_spec.mpr (.inl (by simp [ne,ih jf ok]))
  | closure out _ ih =>
    rw [fvCode,fvFun]
    exact union_spec.mpr (.inl (unbound out (ih jf ok)))
  | rest _ ih => rw [fvCode]; exact union_spec.mpr (.inr (ih jf ok))
  | join _ ih =>
    rw [fvCode]
    apply ih
    intro i hi
    rw [Std.HashMap.getD_insert, ite_eq_right (by simpa using Ne.symm hi.1)]
    exact ok i hi.2
  | through out _ _ body ih =>
    rw [fvCode]
    apply ih
    intro i hi
    rw [Std.HashMap.getD_insert]
    split
    · rw [fvFun]; exact unbound out (body jf ok)
    · exact ok i (by grind)
  | jump h => rw [fvCode]; exact args_live _ _ _ (.inl (ok _ h))
  | arg h => rw [fvCode]; exact args_live _ _ _ (.inr h)
  | result => simp [fvCode]
  | test eq | branch mem out _ ih | fallback mem _ ih =>
    rw [fvCode]
    apply accum _ _ (fun a => match a.val with
      | .alt _ ps k => Outside x ps ∧ x ∈ fvCode jf k
      | .default k => x ∈ fvCode jf k)
    · intro s a h
      obtain ⟨a,ha⟩ := a
      cases a <;> try contradiction
      all_goals simp only [union_spec] at *
      all_goals first | exact h.symm | exact h.elim Or.inr (fun q => .inl (unbound q.1 q.2))
    first
    | exact .inr ⟨⟨_,mem⟩, Array.mem_attach _ _, out,ih jf ok⟩
    | exact .inr ⟨⟨_,mem⟩, Array.mem_attach _ _, ih jf ok⟩
    | exact .inl (by simp [eq])

/-- A lexical capture is removed from the actual ownership environment.
No jump summary is required for uses that do not rely on outer jumps. -/
theorem capture_blocks_update (env : Env) (jf : Std.HashMap FVarId FVS)
    (d : FunDecl .pure) (x : FVarId) (outside : Outside x d.params)
    (use : Uses x (fun _ => False) d.value)
    (args : Array (Arg .pure)) (later : FVS) :
    canUpdate (forgetCaptured env (fvFun jf d)) args later x = false := by
  have live : x ∈ fvFun jf d := by
    rw [fvFun]
    exact unbound outside (use.live jf (by simp))
  simp [canUpdate, closure_spec, live]

theorem later_blocks_update (env : Env) (jf : Std.HashMap FVarId FVS)
    (x : FVarId) (k : Code .pure) (use : Uses x (fun _ => False) k)
    (args : Array (Arg .pure)) :
    canUpdate env args (fvCode jf k) x = false := by
  have live := use.live jf (by simp)
  exact Bool.eq_false_iff.mpr (by simp [canUpdate_spec,live])

end Zempic.Own
