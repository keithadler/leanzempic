import Cdcl

def Good (a : Nat → Bool) (c : Clause) := ∃ l ∈ c, a l.v = l.b
def Model (a : Nat → Bool) (f : CNF) := ∀ c ∈ f, Good a c

theorem memUnique (l : Lit) (c : Clause) : l ∈ unique c ↔ l ∈ c := by
  induction c with
  | nil => simp [unique]
  | cons x xs ih =>
    unfold unique at *
    rw [List.foldr_cons]
    split
    · rename_i h
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp h
      simp [same] at e
      have he : x = y := by cases x; cases y; simp_all
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => ih.mp ((eq.trans he).symm ▸ hy)) id⟩
    · simp only [List.mem_cons,ih]

theorem resGood (a : Nat → Bool) (c d : Clause) (p : Lit)
    (hc : Good a c) (hd : Good a d) : Good a (resolve c d p) := by
  obtain ⟨l,hl,el⟩ := hc
  obtain ⟨r,hr,er⟩ := hd
  by_cases h : same l p = true
  · simp [same] at h
    have hn : same r (neg p) = false := by
      simp [same,neg]
      intro e
      rw [h.1,h.2] at el
      rw [e,el] at er
      simp [← er]
    exact ⟨r,by simp [resolve,memUnique,hr,hn],er⟩
  · exact ⟨l,by simp [resolve,memUnique,hl,h],el⟩

theorem getGood (a : Nat → Bool) (db : Array Clause)
    (ok : ∀ c ∈ db, Good a c) (i : Nat) : Good a (lookup db i) := by
  unfold lookup
  split
  · rename_i h
    rw [getElem!_pos db i h]
    exact ok _ (Array.getElem_mem h)
  · cases h : a 0 <;> simp [Good,h]

theorem replaySound (a : Nat → Bool) (db : Array Clause) (steps : List Step)
    (i : Nat) (ok : ∀ c ∈ db, Good a c) : replay db steps i = false := by
  induction steps generalizing db with
  | nil =>
    have h := getGood a db ok i
    rw [replay]
    cases e : lookup db i with
    | nil => simp [e,Good] at h
    | cons => rfl
  | cons s ss ih =>
    rw [replay]
    apply ih
    intro c hc
    rcases Array.mem_push.mp hc with h | h
    · exact ok c h
    · subst c
      exact resGood a _ _ _ (getGood a db ok _) (getGood a db ok _)

def SoundC (f : CNF) (r : Nat) :=
  (r = 1 → ∃ a, Model a f) ∧ (r = 2 → ¬ ∃ a, Model a f)

theorem validSound (f : CNF) (a : Array Nat) (ss : List Step) (i : Nat) (b : Bool) :
    SoundC f (validate f a ss i b) := by
  unfold validate SoundC
  split
  · split
    · rename_i h
      refine ⟨fun _ => ⟨value a, ?_⟩, by simp⟩
      intro c hc
      obtain ⟨l,hl,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
      exact ⟨l,hl,beq_iff_eq.mp e⟩
    · simp
  · split
    · rename_i h
      refine ⟨by simp, ?_⟩
      rintro _ ⟨v,hv⟩
      have hf := replaySound v f.toArray ss.reverse i (by simpa [Model] using hv)
      simp [hf] at h
    · simp

theorem loopSound (f : CNF) (s : StateC) (n : Nat) : SoundC f (cdLoop f s n) := by
  induction n generalizing s with
  | zero => simp [cdLoop,SoundC]
  | succ n ih =>
    rw [cdLoop]
    split
    · simp only
      split
      · apply validSound
      · split
        · simp [SoundC]
        · apply ih
    · split
      · apply ih
      · split
        · apply validSound
        · apply ih

theorem cdSolve_sound (n : Nat) (f : CNF) : SoundC f (cdSolve n f) :=
  loopSound _ _ _

#print axioms cdSolve_sound

-- Malformed proof indices must never manufacture an empty clause.
#guard validate [[⟨1,true⟩]] #[] [] 17 false == 0
#guard validate [[⟨1,true⟩]] #[] [⟨0,0,⟨1,true⟩⟩] 1 false == 0
#guard validate [[⟨1,true⟩]] #[0,2] [] 0 true == 0
#guard validate [[⟨1,true⟩],[⟨1,false⟩]] #[] [⟨0,1,⟨1,true⟩⟩] 2 false == 2

-- A level-three conflict depends only on levels one and three.
private def jumpTest : Bool :=
  let f : CNF := [[⟨1,false⟩,⟨3,false⟩,⟨4,true⟩],[⟨1,false⟩,⟨3,false⟩,⟨4,false⟩]]
  let s : StateC := ⟨f.toArray,Array.replicate 10 [],#[0,3,5,7,9],
    [⟨⟨4,true⟩,3,1⟩,⟨⟨3,true⟩,3,0⟩,⟨⟨2,true⟩,2,0⟩,⟨⟨1,true⟩,1,0⟩],[],3,2,[],#[0,1,2,3,3],⟨[],0,0,0⟩,Array.replicate 5 0,f,[],[],0⟩
  let (t,i) := analyze s 1 s.trail
  let c := t.db[i]!
  let ds := t.trail.filter fun e => e.why == 0 && c.any (same (neg e.lit))
  let u := undoC 1 t t.trail
  ds.map Entry.level == [3,1] && u.vals == #[0,3,0,0,0] && t.proofLog.length == 1
#guard jumpTest

-- The first UIP (3) is implied by 2. Decision-cut analysis would
-- resolve through 3, eliminating it from the learned clause.
private def uipTest : Bool :=
  let f : CNF := [[⟨3,false⟩,⟨4,true⟩],[⟨3,false⟩,⟨4,false⟩],[⟨2,false⟩,⟨3,true⟩]]
  let s : StateC := ⟨f.toArray,Array.replicate 10 [],#[0,0,5,7,9],
    [⟨⟨4,true⟩,1,1⟩,⟨⟨3,true⟩,1,3⟩,⟨⟨2,true⟩,1,0⟩],[],1,2,[],#[0,0,1,1,1],⟨[],0,0,0⟩,Array.replicate 5 0,f,[],[],0⟩
  let (t,i) := analyze s 1 s.trail
  match t.db[i]! with
  | [l] => same l ⟨3,false⟩ && t.proofLog.length == 1
  | _ => false
#guard uipTest

private def heuristicTest : Bool :=
  let h := updateH ⟨[(⟨1,true⟩,1000)],512,256,31⟩ [⟨2,false⟩] 2
  let s : StateC := ⟨#[],Array.replicate 6 [],#[0,0,0],[],[],0,0,[],#[0,0,0],h,#[0,0,0],[],[],[],0⟩
  h.scores.map Prod.snd == [1024,950] &&
    (branchC s).any (fun p => same ⟨2,false⟩ p.1) &&
    (branchC (assignC s ⟨2,true⟩ 0)).any (fun p => same ⟨1,true⟩ p.1) &&
    restartDue h && !(restartDue {h with age := 31}) &&
    !(restartDue {h with fast := h.slow})
#guard heuristicTest

-- A saved phase may disagree with the literal that caused a fallback
-- decision. The next search must revisit that clause before advancing.
private def phaseTest : Bool :=
  let f : CNF := [[⟨1,true⟩],[⟨2,true⟩,⟨3,false⟩]]
  let s : StateC := ⟨f.toArray,Array.replicate 8 [],#[0,3,0,0],[],[],0,0,[],
    #[0,0,0,0],⟨[],0,0,0⟩,#[0,0,0,0],f,[],[],0⟩
  let t := assignC {s with depth := 1} ⟨2,false⟩ 0
  let u := undoC 0 {t with depth := 0, pending := []} t.trail
  match branchC u with
  | none => false
  | some (l,cs) =>
    same l ⟨2,false⟩ && cs.length == 1 &&
      (branchC (assignC {u with cursor := cs} l 0)).any (fun p => same p.1 ⟨3,false⟩)
#guard phaseTest

-- Two high-LBD learned clauses reach retirement. One is still a reason.
-- Its watches must survive the sweep until its dependent assignment is undone.
private def sweepTest : Bool :=
  let c : Clause := [⟨1,true⟩,⟨2,false⟩,⟨3,false⟩]
  let s : StateC := ⟨#[c,c,c],Array.replicate 8 [],#[0,3,5,7],[⟨⟨1,true⟩,2,2⟩],[],2,0,[],
    #[0,2,1,0],⟨[],0,0,0⟩,#[0,0,0,0],[],[],[0,1],63⟩
  let t := attach (attach (attach s 0 c) 1 c) 2 c
  let u := maintain t 2 2 3
  let w := maintain {u with trail := [], ticks := 63} 2 3 1
  u.db.size == 3 && u.db[0]!.isEmpty && u.db[1]!.length == 3 &&
    u.watch[3]! == [2,1] && u.watch[4]! == [2,1] &&
    w.db[1]!.isEmpty && w.db[2]!.isEmpty && w.watch[3]!.isEmpty && w.watch[4]!.isEmpty
#guard sweepTest
