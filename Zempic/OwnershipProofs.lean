import Zempic.Own

open Lean Compiler LCNF
namespace Zempic.Own

/-- An array claim at a path of constructor names and field indices. -/
def AV.owns : AV → List (Name × Nat) → Prop
  | a, [] => a = .own
  | .con c fs, (d,i)::p => c = d ∧ ∃ hi : i < fs.size, AV.owns fs[i] p
  | _, _::_ => False

@[simp] theorem top_never (p) : ¬ AV.top.owns p := by
  cases p <;> simp [AV.owns]

theorem meet_sound {x y : AV} {p} (h : (x.meet y).owns p) :
    x.owns p ∧ y.owns p := by
  induction p generalizing x y with
  | nil =>
    cases x <;> cases y <;> rw [AV.meet] at h <;> simp [AV.owns] at *
    split at h
    · split at h <;> contradiction
    · contradiction
  | cons a p ih =>
    obtain ⟨d,i⟩ := a
    cases x <;> cases y <;> simp [AV.meet, AV.owns] at h
    rename_i c fs b gs
    split at h
    · rename_i same
      split at h
      · exact absurd h (top_never _)
      simp only [AV.owns, Array.size_mapFinIdx, Array.getElem_mapFinIdx] at h
      obtain ⟨rfl, hi, hv⟩ := h
      obtain ⟨hl,hr⟩ := ih hv
      exact ⟨⟨rfl,hi,hl⟩,same.1.symm,by omega,hr⟩
    · exact absurd h (top_never _)

theorem cap_sound {x : AV} {p d} (h : (x.cap d).owns p) : x.owns p := by
  induction p generalizing x d with
  | nil => cases d <;> cases x <;> simp_all [AV.cap, AV.owns]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    cases d <;> cases x <;> simp [AV.cap, AV.owns] at h ⊢
    obtain ⟨eq, hi, hv⟩ := h
    exact ⟨eq,hi,ih hv⟩

/-- A populated summary can only claim paths present on every supplied edge. -/
theorem all_incoming {p} (vs : List AV) (old : Option AV) (out : AV)
    (result : vs.foldl (fun s v => (meetOpt s v).1) old = some out)
    (claim : out.owns p) :
    (∀ v ∈ old, v.owns p) ∧ ∀ v ∈ vs, v.owns p := by
  induction vs generalizing old with
  | nil =>
    simp only [List.foldl_nil] at result
    subst old
    simp [claim]
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := ih _ result
    cases old with
    | none =>
      have hx := cap_sound (first (x.cap maxDepth) rfl)
      simp [hx]
      exact rest
    | some y =>
      obtain ⟨hy,hx⟩ := meet_sound (cap_sound (first ((y.meet x).cap maxDepth) rfl))
      simp [hy,hx]
      exact rest

theorem transfer_sound {env : Env} {args later x p}
    (claim : (handOver env args later (.fvar x)).owns p) :
    occurrences args x = 1 ∧ later.contains x = false ∧
    (env.getD x .top).owns p ∧ captureValue env args x = .top := by
  simp only [handOver] at claim
  split at claim
  · rename_i guard
    simp at guard
    exact ⟨guard.1,by simpa using guard.2,claim,by simp [captureValue,guard.1]⟩
  · exact absurd claim (top_never _)

/-- One actual argument on an incoming call or jump. -/
structure Edge where
  env : Env
  args : Array (Arg .pure)
  later : FVS
  x : FVarId

def Edge.value (e : Edge) := handOver e.env e.args e.later (.fvar e.x)

/-- A claimed parameter cannot have an incoming variable that is duplicated,
still live, or retained by the same jump as a capture. -/
theorem join_transfer (edges : List Edge) (out : AV) {p}
    (result : (edges.map Edge.value).foldl (fun s v => (meetOpt s v).1) none = some out)
    (claim : out.owns p) (e : Edge) (incoming : e ∈ edges) :
    occurrences e.args e.x = 1 ∧ e.later.contains e.x = false ∧
    (e.env.getD e.x .top).owns p ∧ captureValue e.env e.args e.x = .top :=
  transfer_sound ((all_incoming _ _ _ result claim).2 e.value (List.mem_map_of_mem incoming))

/-- An array passed through a join is disjoint from each caller's surviving
roots, assuming the caller's initial ownership information was valid. -/
theorem join_preserves_live {Cell Value : Type} [DecidableEq Cell]
    (edges : List Edge)
    (result : (edges.map Edge.value).foldl (fun s v => (meetOpt s v).1) none = some .own)
    (e : Edge) (incoming : e ∈ edges) (loc : FVarId → Cell) (heap : Cell → Value) (v : Value)
    (unique : e.env.getD e.x .top = .own → ∀ b, e.later.contains b = true →
      loc b = loc e.x → b = e.x) (b : FVarId) (live : e.later.contains b = true) :
    (if loc b = loc e.x then v else heap (loc b)) = heap (loc b) := by
  obtain ⟨once,dead,owned,_⟩ := join_transfer edges .own (p := []) result rfl e incoming
  exact update_preserves_live e.env e.args e.later e.x loc heap v unique
    ((canUpdate_spec ..).mpr ⟨owned, dead, once⟩) b live

end Zempic.Own
