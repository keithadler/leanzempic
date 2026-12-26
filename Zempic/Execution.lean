import Init

/- Logical array contents and undo records in Zempic.Arr.rerootN.
   Paths are written in execution order, starting at the live buffer. -/
namespace Zempic.Execution

variable {α : Type}

inductive Edit (α : Type) where
  | set (i : Nat) (x : α)
  | push (x : α)
  | pop
  | swap (i j : Nat)

/-- Apply one record and compute its reverse. Reject invalid records. -/
def flip (a : Array α) : Edit α → Option (Array α × Edit α)
  | .set i x => if h : i < a.size then some (a.set i x, .set i a[i]) else none
  | .push x => some (a.push x, .pop)
  | .pop => a.back?.map fun x => (a.pop, .push x)
  | .swap i j => if h : i < a.size ∧ j < a.size then
      some (a.swap i j h.1 h.2, .swap i j) else none

theorem flip_back {a b : Array α} {e r : Edit α} (h : flip a e = some (b,r)) :
    flip b r = some (a,e) := by
  cases e with
  | set i x =>
    simp only [flip] at h
    split at h
    · rename_i hi
      cases h
      simp [flip,hi,Array.set_set]
    · contradiction
  | push x =>
    cases h
    simp [flip]
  | pop =>
    by_cases hn : 0 < a.size
    · obtain ⟨xs,x,rfl⟩ := Array.exists_push_of_size_pos hn
      simp [flip] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · have empty : a = #[] := Array.ext (by change a.size = 0; omega) (by intros; omega)
      simp [empty,flip] at h
  | swap i j =>
    simp only [flip] at h
    split at h
    · rename_i valid
      cases h
      simp [flip,valid,Array.swap_swap]
    · contradiction

def reroot (a : Array α) (path undo : List (Edit α)) :
    Option (Array α × List (Edit α)) :=
  match path with
  | [] => some (a,undo)
  | e::es => do
    let (b,r) ← flip a e
    reroot b es (r::undo)

/-- Reversing a path restores the start and rebuilds all original records,
even with an existing continuation at either end. -/
theorem reverse_path {a b : Array α} {path undo back : List (Edit α)}
    (h : reroot a path undo = some (b,back)) (tail : List (Edit α)) :
    reroot b back tail = reroot a undo (path ++ tail) := by
  induction path generalizing a undo with
  | nil => cases h; rfl
  | cons e es ih =>
    cases he : flip a e with
    | none => simp [reroot,he] at h
    | some pair =>
      obtain ⟨c,r⟩ := pair
      simp [reroot,he] at h
      rw [ih h]
      simp [reroot,flip_back he]

theorem restore {a b : Array α} {path back : List (Edit α)}
    (h : reroot a path [] = some (b,back)) :
    reroot b back [] = some (a,path) := by
  simpa [reroot] using reverse_path h []


/-- Pure array semantics, without undo records. -/
def edit (a : Array α) : Edit α → Option (Array α)
  | .set i x => if h : i < a.size then some (a.set i x) else none
  | .push x => some (a.push x)
  | .pop => if a.size = 0 then none else some a.pop
  | .swap i j => if h : i < a.size ∧ j < a.size then some (a.swap i j h.1 h.2) else none

theorem edit_correct (a : Array α) (e : Edit α) :
    (flip a e).map Prod.fst = edit a e := by
  cases e with
  | pop =>
    by_cases hn : 0 < a.size
    · obtain ⟨xs,x,rfl⟩ := Array.exists_push_of_size_pos hn
      simp [flip,edit]
    · have empty : a = #[] := Array.ext (by change a.size = 0; omega) (by intros; omega)
      simp [empty,flip,edit]
  | push => rfl
  | set | swap => simp only [flip,edit]; split <;> rfl

variable {σ : Type}

/-- A tail call passes a new state and performs one edit. A return exposes
the final state and current array. -/
abbrev Body (α σ : Type) := Array α → Array α → σ → Option (Edit α × σ)

inductive Result (α σ : Type) where
  | timeout
  | invalid
  | done (s : σ) (a : Array α)

/-- The source closure retains the immutable snapshot by lexical scope. -/
def source (f : Array α → σ → Option (Edit α × σ)) :
    Nat → Array α → σ → Result α σ
  | 0, _, _ => .timeout
  | n+1, a, s =>
    match f a s with
    | none => .done s a
    | some (e,t) =>
      match edit a e with
      | none => .invalid
      | some b => source f n b t

/-- The target environment holds a path back to the captured version.
Reroot to read it, then restore the caller before the next write. -/
def target (body : Body α σ) : Nat → Array α → List (Edit α) → σ → Result α σ
  | 0, _, _, _ => .timeout
  | n+1, a, path, s =>
    match reroot a path [] with
    | none => .invalid
    | some (saved,back) =>
      match reroot saved back [] with
      | none => .invalid
      | some (current,restored) =>
        match body saved current s with
        | none => .done s current
        | some (e,t) =>
          match flip current e with
          | none => .invalid
          | some (b,r) => target body n b (r::restored) t

theorem simulate (body : Body α σ) (fuel : Nat) (s : σ)
    {a saved : Array α} {path back : List (Edit α)}
    (env : reroot a path [] = some (saved,back)) :
    target body fuel a path s = source (body saved) fuel a s := by
  induction fuel generalizing a path back s with
  | zero => rfl
  | succ n ih =>
    simp only [target,env,restore env,source]
    cases call : body saved a s with
    | none => rfl
    | some pair =>
      obtain ⟨e,t⟩ := pair
      simp only [← edit_correct]
      cases step : flip a e with
      | none => rfl
      | some pair =>
        obtain ⟨b,r⟩ := pair
        have valid : reroot b (r::path) [] = some (saved,back ++ [e]) := by
          simp [reroot,flip_back step]
          have h := reverse_path (restore env) [e]
          simpa [reroot] using h
        exact ih t valid

theorem captured_loop (body : Body α σ) (fuel : Nat) (s : σ) (a : Array α) :
    target body fuel a [] s = source (body a) fuel a s :=
  simulate body fuel s (back := []) rfl

end Zempic.Execution
