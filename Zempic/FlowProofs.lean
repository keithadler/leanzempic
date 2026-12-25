import Zempic.OwnershipProofs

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

private theorem forget_list (xs : List FVarId) (env : Env) (x : FVarId) :
    (xs.foldl (fun e k => e.erase k) env).getD x .top =
      if x ∈ xs then .top else env.getD x .top := by
  induction xs generalizing env with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_erase]
    grind

theorem closure_spec (captured : FVS) (env : Env) (x : FVarId) :
    (forgetCaptured env captured).getD x .top =
      if x ∈ captured then .top else env.getD x .top := by
  simp [forgetCaptured, Std.HashSet.fold_eq_foldl_toList, forget_list]


/-- No field reachable via a surviving parent may be updated through either alias. -/
theorem shared_projection (env : Env) (later : FVS) (x dst : FVarId) (i : Nat)
    (live : later.contains x = true) (c : Name) (p : List (Name × Nat)) :
    let out := projectField env later x dst i
    out.getD dst .top = .top ∧ ¬ (out.getD x .top).owns ((c,i)::p) := by
  unfold projectField
  cases hx : env.getD x .top with
  | con d fs =>
    by_cases hi : i < fs.size
    · simp [hi,live,Std.HashMap.getD_insert]
      split
      · simp
      · simp [AV.owns]
    · simp [hi,Std.HashMap.getD_erase]
  | top | own =>
    simp [Std.HashMap.getD_erase,hx] <;> split <;> simp [AV.owns]

/-- Every transferred claim came from exactly the selected field of a dead parent. -/
theorem moved_projection {env : Env} {later : FVS} {x dst : FVarId} {i p}
    (claim : ((projectField env later x dst i).getD dst .top).owns p) :
    later.contains x = false ∧ ∃ c, (env.getD x .top).owns ((c,i)::p) := by
  unfold projectField at claim
  cases hx : env.getD x .top <;>
    simp [hx] at claim
  split at claim
  · rename_i hi
    split at claim
    · simp at claim
    · rename_i dead
      simp at claim
      exact ⟨by simpa using dead,_,rfl,hi,claim⟩
  · simp at claim

theorem constructor_origin {fields : Array (Arg .pure)} {env : Env} {later : FVS}
    {c d : Name} {i p}
    (claim : ((AV.con c (fields.map (handOver env fields later))).cap maxDepth).owns
      ((d,i)::p)) :
    c = d ∧ ∃ (hi : i < fields.size) (x : FVarId), fields[i] = .fvar x ∧
      occurrences fields x = 1 ∧ later.contains x = false ∧ (env.getD x .top).owns p := by
  have h := cap_sound claim
  simp only [AV.owns,Array.size_map,Array.getElem_map] at h
  obtain ⟨eq,hi,hv⟩ := h
  refine ⟨eq,hi,?_⟩
  cases ha : fields[i] <;> rw [ha] at hv <;> try solve | simp [handOver] at hv
  obtain ⟨once,dead,source,_⟩ := transfer_sound hv
  exact ⟨_,rfl,once,dead,source⟩


theorem erase_no_gain (env : Env) (args : Array (Arg .pure)) (x : FVarId) :
    (eraseArgs env args).getD x .top = .own → env.getD x .top = .own := by
  unfold eraseArgs
  rw [← Array.foldl_toList]
  generalize args.toList = xs
  induction xs generalizing env with
  | nil => exact id
  | cons a xs ih =>
    intro h
    have step := ih _ h
    cases a <;> simp [Std.HashMap.getD_erase] at step
    all_goals first | exact step | grind

/-- No live, tracked array shares its location with any other live root. -/
def Separated {Cell : Type} (env : Env) (live : FVarId → Prop) (loc : FVarId → Cell) :=
  ∀ x, live x → env.getD x .top = .own → ∀ y, live y → loc y = loc x → y = x

/-- An allocation or a move replaces a dead binding with a private result.
All roots in keep survive the step. -/
theorem bind_private {Cell : Type} {env : Env} {live keep : FVarId → Prop}
    {loc : FVarId → Cell} (sep : Separated env live loc)
    (subset : ∀ x, keep x → live x) (args : Array (Arg .pure)) (dst : FVarId)
    (fresh : ¬keep dst) (cell : Cell) (privateCell : ∀ y, keep y → loc y ≠ cell) :
    Separated (bindOwned env args dst) (fun x => x = dst ∨ keep x)
      (fun x => if x == dst then cell else loc x) := by
  intro x hx own y hy eq
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · exact absurd (by simpa [show y ≠ x by grind] using eq) (privateCell y hy)
  · exact absurd (by simpa [show x ≠ y by grind] using eq.symm) (privateCell x hx)
  · have dx : dst ≠ x := by grind
    have dy : dst ≠ y := by grind
    simp [bindOwned,Std.HashMap.getD_insert,dx] at own
    exact sep x (subset _ hx) (erase_no_gain _ _ _ own) y (subset _ hy)
      (by simpa [Ne.symm dx,Ne.symm dy] using eq)


/-- Finite histories of the root-array fragment. Parameters initially have
arbitrary locations, including aliases, and no ownership claims. -/
inductive History {Cell : Type} : Env → (FVarId → Prop) → (FVarId → Cell) → Prop where
  | start (live loc) : History {} live loc
  | alloc {env live loc} (prev : History env live loc) (keep : FVarId → Prop)
      (subset : ∀ x, keep x → live x) (args : Array (Arg .pure)) (dst : FVarId)
      (fresh : ¬keep dst) (cell : Cell) (newCell : ∀ y, keep y → loc y ≠ cell) :
      History (bindOwned env args dst) (fun x => x = dst ∨ keep x)
        (fun x => if x == dst then cell else loc x)
  | update {env live loc} (prev : History env live loc) (later : FVS)
      (subset : ∀ x, later.contains x = true → live x) (args : Array (Arg .pure))
      (x dst : FVarId) (used : live x) (fresh : ¬later.contains dst = true)
      (ok : canUpdate env args later x = true) :
      History (bindOwned env args dst)
        (fun y => y = dst ∨ later.contains y = true)
        (fun y => if y == dst then loc x else loc y)
  | capture {env live loc} (prev : History env live loc) (captured : FVS) :
      History (forgetCaptured env captured) live loc

theorem History.separated {Cell : Type} {env live} {loc : FVarId → Cell}
    (h : History env live loc) : Separated env live loc := by
  induction h with
  | start => intro x _ own; simp at own
  | alloc _ _ subset args dst fresh cell newCell ih =>
    exact bind_private ih subset args dst fresh cell newCell
  | update _ later subset args x dst used fresh ok ih =>
    obtain ⟨own, dead, _⟩ := (canUpdate_spec ..).mp ok
    apply bind_private ih subset args dst fresh
    intro y hy eq
    have same := ih x used own y (subset y hy) eq
    rw [same,dead] at hy
    contradiction
  | capture _ captured ih =>
    intro x hx own
    rw [closure_spec] at own
    split at own
    · contradiction
    · exact ih x hx own

/-- No input uniqueness hypothesis is needed for a write after such a history. -/
theorem History.frame {Cell Value : Type} [DecidableEq Cell] {env live}
    {loc : FVarId → Cell} (h : History env live loc)
    (later : FVS) (subset : ∀ x, later.contains x = true → live x)
    (args : Array (Arg .pure)) (x : FVarId) (used : live x)
    (ok : canUpdate env args later x = true) (heap : Cell → Value) (v : Value)
    (b : FVarId) (hb : later.contains b = true) :
    (if loc b = loc x then v else heap (loc b)) = heap (loc b) :=
  update_preserves_live env args later x loc heap v
    (fun own y hy => h.separated x used own y (subset y hy)) ok b hb


/-- Composing the real constructor and projection transfers traces a
surviving nested claim all the way to its unique source argument. -/
theorem roundtrip_origin {env atProjection : Env} {fields : Array (Arg .pure)}
    {afterBuild afterProjection : FVS} {parent dst : FVarId} {c : Name} {i p}
    (stored : atProjection.getD parent .top =
      (AV.con c (fields.map (handOver env fields afterBuild))).cap maxDepth)
    (claim : ((projectField atProjection afterProjection parent dst i).getD dst .top).owns p) :
    afterProjection.contains parent = false ∧
    ∃ (hi : i < fields.size) (x : FVarId), fields[i] = .fvar x ∧
      occurrences fields x = 1 ∧ afterBuild.contains x = false ∧ (env.getD x .top).owns p := by
  obtain ⟨dead,_,source⟩ := moved_projection claim
  rw [stored] at source
  exact ⟨dead,(constructor_origin source).2⟩

theorem invalid_projection {env : Env} {later : FVS} {x dst : FVarId}
    {c : Name} {fs : Array AV} {i : Nat}
    (known : env.getD x .top = .con c fs) (bad : fs.size ≤ i) :
    let out := projectField env later x dst i
    out.getD dst .top = .top ∧ out.getD x .top = .top := by
  simp [projectField,known,Nat.not_lt.mpr bad,Std.HashMap.getD_erase]

end Zempic.Own
