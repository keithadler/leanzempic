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
    refine ⟨r, ?_, er⟩
    let left := c.filter fun l => !same l p
    by_cases he : left.any (same r) = true
    · obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp he
      have ex : r = x := by cases x; cases r; simp [same] at eq; simp [eq]
      exact List.mem_append_left _ (ex.symm ▸ hx : r ∈ left)
    · have hf : left.any (same r) = false := by cases heq : left.any (same r) <;> simp_all
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨hr,?_⟩)
      change (!same r (neg p) && !left.any (same r)) = true
      rw [hn,hf]; rfl
  · exact ⟨l,by simp [resolve,hl,h],el⟩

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
  unfold replay
  induction steps generalizing db with
  | nil =>
    have h := getGood a db ok i
    rw [replaySteps]
    dsimp only
    cases e : lookup db i with
    | nil => simp [e,Good] at h
    | cons => rfl
  | cons s ss ih =>
    rw [replaySteps]
    dsimp only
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

namespace Propagation

-- A true literal cannot be marked permanently or at a live timestamp.
def Safe (a : Nat → Bool) (k : Nat) (m : Array Nat) :=
  ∀ x : Lit, a x.v = x.b → m[key x]?.getD 0 ≠ 1 ∧ m[key x]?.getD 0 < k

variable {a : Nat → Bool} {m : Array Nat} {k s : Nat} {x : Lit}

theorem mark (ok : Safe a k m) (h : a x.v ≠ x.b ∨ (s ≠ 1 ∧ s < k)) :
    Safe a k (setFlag m s x) := by
  unfold setFlag
  split
  · rename_i hx
    intro l hl
    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_def, dite_eq_left hx]
    by_cases e : key x = key l
    · have eq : x = l := by
        cases x with | mk i b =>
          cases l with | mk j d =>
            cases b <;> cases d <;> simp [key] at e ⊢ <;> omega
      subst l
      simpa [hx] using h.resolve_left (fun hn => hn hl)
    · simpa [Array.getElem?_set, e, Ne.symm e] using ok l hl
  · exact ok

theorem forced {t : CheckDB} {i : Nat}
    (db : ∀ c ∈ t.db, Good a c) (ok : Safe a k t.marks)
    (live : s = 1 ∨ k ≤ s) (h : implied t s x i = true) : a (neg x).v ≠ (neg x).b := by
  obtain ⟨l,hl,el⟩ := getGood a t.db db i
  have f := List.all_eq_true.mp h l hl
  rcases Bool.or_eq_true_iff.mp f with e|e
  · have eq : x = l := by cases x; cases l; simp [same] at e; simp [e]
    subst l
    simp [neg,el]
  · have u := ok l el
    simp [flagged] at e
    omega

theorem assumeSafe (t : CheckDB) (c : Clause) (ok : Safe a k t.marks)
    (h : ¬Good a c ∨ (s ≠ 1 ∧ s < k)) :
    (assumptions t s c).db = t.db ∧ Safe a k (assumptions t s c).marks := by
  induction c generalizing t with
  | nil => exact ⟨rfl,ok⟩
  | cons l ls ih =>
    rw [assumptions]
    apply ih
    · apply mark ok
      exact h.imp_left fun hn e => hn ⟨l,by simp,e⟩
    · exact h.imp_left fun hn ⟨x,hx,e⟩ => hn ⟨x,List.mem_cons_of_mem _ hx,e⟩

theorem chainSafe (t u : CheckDB) (hs : List Imp)
    (db : ∀ c ∈ t.db, Good a c) (ok : Safe a k t.marks)
    (tag : k ≤ s ∨ (s ≠ 1 ∧ s < k))
    (h : propagateProof t s hs = some u) :
    u.db = t.db ∧ Safe a k u.marks := by
  induction hs generalizing t with
  | nil => simp [propagateProof] at h; subst u; exact ⟨rfl,ok⟩
  | cons p ps ih =>
    obtain ⟨x,i⟩ := p
    rw [propagateProof] at h
    split at h
    · rename_i he
      exact ih {t with marks := setFlag t.marks s (neg x)} db (mark ok (tag.imp_left fun e => forced db ok (.inr e) he)) h
    · contradiction

theorem logSound (t : CheckDB) (rs : List Evidence) (db : ∀ c ∈ t.db, Good a c)
    (ok : Safe a (t.db.size+2) t.marks) : checkLog t rs = false := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | root x i =>
      rw [checkLog]
      cases he : implied t 1 x i with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        exact ih _ db (mark ok (.inl (forced db ok (.inl rfl) he)))
    | learn c hs i =>
      rw [checkLog]
      split
      · rfl
      · rename_i u hu
        cases hf : (lookup u.db i).all (flagged u.marks (t.db.size+2)) with
        | false => rfl
        | true =>
          have good : Good a c := by
            apply Classical.byContradiction; intro hn
            obtain ⟨hd,ha⟩ := assumeSafe t c ok (s := t.db.size+2) (.inl hn)
            obtain ⟨ed,hm⟩ := chainSafe _ _ hs (by rw [hd]; exact db) ha (.inl (Nat.le_refl _)) hu
            obtain ⟨l,hl,el⟩ := getGood a u.db (by rw [ed,hd]; exact db) i
            have h := List.all_eq_true.mp hf l hl
            have h' := hm l el
            simp [flagged] at h
            omega
          have hne : c.isEmpty = false := by cases c <;> simp_all [Good]
          simp only [Bool.true_and,hne,Bool.false_or]
          have bigger : Safe a (t.db.size+3) t.marks := by
            intro l e
            exact ⟨(ok l e).1,Nat.lt_succ_of_lt (ok l e).2⟩
          obtain ⟨hd,ha⟩ := assumeSafe t c bigger (s := t.db.size+2) (.inr (by omega))
          obtain ⟨ed,hm⟩ := chainSafe _ _ hs (by rw [hd]; exact db) ha (.inr (by omega)) hu
          apply ih
          · intro d h
            rcases Array.mem_push.mp h with hd'|rfl
            · rw [ed,hd] at hd'; exact db d hd'
            · exact good
          · simpa [ed,hd] using hm

theorem refuteSound (f : CNF) (size : Nat) (log : List Evidence) :
    SoundC f (refute f size log) := by
  unfold refute
  split
  · rename_i h
    refine ⟨by simp,?_⟩
    rintro _ ⟨a,ha⟩
    have hs : Safe a (f.toArray.size+2) (Array.replicate size 0) := by
      intro l _
      simp [Array.getElem?_replicate]
      split <;> simp
    have e := logSound ⟨f.toArray,Array.replicate size 0⟩ log.reverse
      (by simpa [Model] using ha) hs
    simp [e] at h
  · simp [SoundC]

end Propagation

theorem loopSound (f base : CNF) (ext : Extension) (s : StateC) (n : Nat) : SoundC f (cdLoop f base ext s n) := by
  induction n generalizing s with
  | zero => simp [cdLoop,SoundC]
  | succ n ih =>
    rw [cdLoop]
    split
    · simp only
      split
      · apply Propagation.refuteSound
      · apply ih
    · split
      · apply ih
      · simp only
        split
        · apply ih
        split
        · apply validSound
        · apply ih

namespace Circuit

def Known (p : Tri → Prop) (t : Buckets) := ∀ i g, g ∈ fetch t i → p g

theorem initK (p : Tri → Prop) (n : Nat) : Known p (Array.replicate n []) := by
  intro i g h
  unfold fetch at h
  split at h
  · rename_i hi
    rw [getElem!_pos (Array.replicate n ([] : List Tri)) i hi] at h
    simp at h
  · simp at h

theorem putK {p : Tri → Prop} {t : Buckets} (ok : Known p t) (j : Nat)
    (g : Tri) (hg : p g) : Known p (putT t j g) := by
  unfold putT
  split
  · rename_i hj
    intro i x hx
    rw [Array.set!_eq_setIfInBounds] at hx
    unfold fetch at hx
    split at hx
    · rename_i hi
      have h : i < t.size := by simpa using hi
      rw [getElem!_pos (t.setIfInBounds j (g :: t[j]!)) i hi,Array.getElem_setIfInBounds h] at hx
      apply Or.elim (show x = g ∨ x ∈ fetch t i from by
        unfold fetch
        rw [ite_eq_left h,getElem!_pos t i h]
        split at hx
        · rename_i e
          subst j
          simpa [getElem!_pos t i h] using hx
        · exact Or.inr hx)
      · exact fun e => e.symm ▸ hg
      · exact ok i x
    · simp at hx
  · exact ok

variable (a : Nat → Bool)
def V (l : Lit) := a l.v = l.b
@[simp] theorem vneg (x : Lit) : V a (neg x) ↔ ¬ V a x := by
  simp [V,neg]; cases a x.v <;> cases x.b <;> decide
theorem eqLit {x y : Lit} (h : same x y = true) : x = y := by
  cases x; cases y; simp [same] at h; simp [h]

def Fact (g : Tri) := V a g.x ∨ V a g.y ∨ V a g.z
def Alias (g : Tri) := V a g.x ↔ V a g.y
def Gate (g : Tri) := V a g.x ↔ V a g.y ∧ V a g.z

theorem indexK (f : CNF) (t : Buckets) (ok : Known (Fact a) t)
    (m : Model a f) : Known (Fact a) (f.foldl addFacts t) := by
  induction f generalizing t with
  | nil => exact ok
  | cons c cs ih =>
    apply ih _ _ (fun d hd => m d (by simp [hd]))
    have h := m c (by simp)
    match c with
    | [] | [_] | _ :: _ :: _ :: _ :: _ => exact ok
    | [x,y] =>
      simp [Good] at h
      apply putK (putK ok _ _ _) <;> simp [Fact,V] <;> grind only
    | [x,y,z] =>
      simp [Good] at h
      apply putK (putK (putK ok _ _ _) _ _ _) <;> simp [Fact,V] <;> grind only

variable {t : Buckets}
theorem factK (ok : Known (Fact a) t) {x y z : Lit}
    (h : hasFact t x y z = true) : V a x ∨ V a y ∨ V a z := by
  obtain ⟨g,hm,e⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at e
  rw [← eqLit e.1.1,← eqLit e.1.2,← eqLit e.2]
  exact ok _ _ hm

theorem defK (ok : Known (Fact a) t) (g : Tri) (h : defines t g = true) :
    V a g.x ↔ V a (neg g.y) ∧ V a (neg g.z) := by
  simp only [defines,Bool.and_eq_true] at h
  have h1 := factK a ok h.1.1
  have h2 := factK a ok h.1.2
  have h3 := factK a ok h.2
  simp only [vneg] at *
  grind only

theorem reprK (ok : Known (Alias a) t) (l : Lit) : V a (reprL t l) ↔ V a l := by
  unfold reprL
  split
  · rfl
  · rename_i p hp
    have he := List.find?_some hp
    have eq : p.x = l := eqLit he
    exact (ok _ _ (List.mem_of_find?_eq_some hp)).symm.trans (by rw [eq])

def Inv (s : Gates) := Known (Alias a) s.aliases ∧ Known (Gate a) s.gates

theorem mergeK (ok : Known (Fact a) t) (s : Gates) (g : Tri) (inv : Inv a s) :
    Inv a (mergeGate t s g) := by
  unfold mergeGate
  split
  · rename_i hg
    have hx := defK a ok g hg
    have hy := reprK a inv.1 (neg g.y)
    have hz := reprK a inv.1 (neg g.z)
    dsimp only
    split
    · refine ⟨inv.1,putK inv.2 _ _ ?_⟩
      simp only [Gate,hy,hz,hx]
    · rename_i q hq
      have h1 : Gate a q := inv.2 _ _ (List.mem_of_find?_eq_some hq)
      have h2 := List.find?_some hq
      simp only [inputsMatch,Bool.or_eq_true,Bool.and_eq_true] at h2
      have e : V a g.x ↔ V a q.x := by
        unfold Gate at h1
        rcases h2 with h | h <;> rw [eqLit h.1,eqLit h.2,hy,hz] at h1 <;> grind only
      refine ⟨putK (putK inv.1 _ ⟨g.x,q.x,q.x⟩ e) _ _ ?_,inv.2⟩
      simp only [Alias,vneg,e]
  · exact inv

theorem foldK (ok : Known (Fact a) t) (s : Gates) (inv : Inv a s) (gs : List Tri) :
    Inv a (gs.foldl (mergeGate t) s) := by
  induction gs generalizing s with
  | nil => exact inv
  | cons g gs ih => exact ih _ (mergeK a ok s g inv)

theorem blockK (ok : Known (Fact a) t) {r : Buckets} (hr : Known (Alias a) r)
    (x : Lit) (h : blockedL t r x = true) : ¬ V a x := by
  obtain ⟨g,hm,e⟩ := List.any_eq_true.mp h
  have h1 := ok _ _ hm
  simp only [Bool.and_eq_true,Bool.or_eq_true] at e
  have he := reprK a hr g.y
  rw [eqLit e.1.2,reprK a hr] at he
  unfold Fact at h1
  rw [eqLit e.1.1,vneg] at h1
  rcases e.2 with h | h <;> have h2 := factK a ok h <;> simp only [vneg] at h2 <;> grind only

theorem gateSound (n : Nat) (f : CNF) (h : gateCheck n f = true) : ¬ ∃ a, Model a f := by
  rintro ⟨v,hv⟩
  have ok := indexK v f _ (initK _ (2*n+2)) hv
  let empty : Buckets := Array.replicate (2*n+2) []
  have inv : Inv v ⟨empty,empty⟩ := ⟨initK _ _,initK _ _⟩
  unfold gateCheck at h
  dsimp only at h
  obtain ⟨c,hc,allc⟩ := List.any_eq_true.mp h
  obtain ⟨l,hl,el⟩ := hv c hc
  exact blockK v ok (foldK v ok _ inv _).1 l (List.all_eq_true.mp allc l hl) el

-- Count groups containing a true literal under an arbitrary model. A true
-- occurrence cannot join an occupied group because of the binary exclusions.
open Classical in
noncomputable def occupied : CNF → Nat
  | [] => 0
  | g :: gs => (if Good a g then 1 else 0) + occupied gs

theorem capacity (gs : CNF) : occupied a gs ≤ gs.length := by
  induction gs with
  | nil => simp [occupied]
  | cons g gs ih =>
    rw [occupied,List.length_cons]
    split <;> omega

theorem placeK (ok : Known (Fact a) t) (x : Lit) (gs : CNF) :
    occupied a (placeLit t x gs) = occupied a gs + (if a x.v = x.b then 1 else 0) := by
  classical
  induction gs with
  | nil => simp [placeLit,occupied,Good]
  | cons g gs ih =>
    rw [placeLit]
    split
    · rename_i compat
      have excl : a x.v = x.b → ¬ Good a g := by
        rintro hx ⟨y,hy,vy⟩
        have h := factK a ok (List.all_eq_true.mp compat y hy)
        simp only [vneg] at h
        simp [V,hx,vy] at h
      have eq : Good a (x::g) ↔ a x.v = x.b ∨ Good a g := by simp [Good]
      rw [occupied,occupied]
      by_cases hx : a x.v = x.b
      · simp [eq,hx,excl hx,Nat.add_comm]
      · simp [eq,hx]
    · rw [occupied,occupied,ih,Nat.add_assoc]

theorem packK (ok : Known (Fact a) t) (c : Clause) (gs : CNF) :
    occupied a gs ≤ occupied a (packClause t gs c) ∧
    (Good a c → occupied a gs < occupied a (packClause t gs c)) := by
  induction c generalizing gs with
  | nil => simp [packClause,Good]
  | cons x xs ih =>
    specialize ih (placeLit t x gs)
    have hp := placeK a ok x gs
    change occupied a gs ≤ occupied a (packClause t (placeLit t x gs) xs) ∧
      (Good a (x::xs) → occupied a gs < occupied a (packClause t (placeLit t x gs) xs))
    refine ⟨by omega, ?_⟩
    intro h
    have eq : Good a (x::xs) ↔ a x.v = x.b ∨ Good a xs := by simp [Good]
    rcases eq.mp h with hx | hxs
    · rw [ite_eq_left hx] at hp
      omega
    · have := ih.2 hxs
      omega

theorem demandK (ok : Known (Fact a) t) (cs gs : CNF) (m : Model a cs) :
    occupied a gs + cs.length ≤ occupied a (cs.foldl (packClause t) gs) := by
  induction cs generalizing gs with
  | nil => simp
  | cons c cs ih =>
    have inc := (packK a ok c gs).2 (m c (by simp))
    specialize ih (packClause t gs c) (fun d hd => m d (by simp [hd]))
    rw [List.foldl_cons,List.length_cons]
    omega

theorem localSound (n : Nat) (ok : Known (Fact a) t) (cs : CNF)
    (m : Model a cs) : localPacking n t cs = false := by
  have db : ∀ c ∈ cs.toArray, Good a c := by simpa [Model] using m
  apply Bool.eq_false_iff.mpr
  intro h
  unfold localPacking at h
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp hc
  dsimp only at hx
  split at hx
  · contradiction
  · let rows := (growClique t x).map (fun l =>
      lookup cs.toArray (ownerIndex (Array.replicate (2*n+2) 0) 0 cs)[key l]!)
    have rowOK : Model a rows := by
      intro r hr
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hr
      apply getGood a _ db
    have lower := demandK a ok rows [] rowOK
    have upper := capacity a (rows.foldl (packClause t) [])
    have lt : (rows.foldl (packClause t) []).length < rows.length := of_decide_eq_true hx
    omega

theorem countSound (n : Nat) (f : CNF) (h : countCheck n f = true) : ¬ ∃ v, Model v f := by
  rintro ⟨v,hv⟩
  have ok := indexK v f _ (initK _ (2*n+2)) hv
  let cs := f.filter (fun c => c.length > 2)
  have lower := demandK v ok cs [] (fun c hc => hv c (List.mem_filter.mp hc).1)
  have upper := capacity v (cs.foldl (packClause (f.foldl addFacts (Array.replicate (2*n+2) []))) [])
  unfold countCheck at h
  dsimp only at h
  split at h
  · have lt := of_decide_eq_true h
    unfold cs at lower upper
    omega
  · split at h
    · have z := localSound v n ok cs (fun c hc => hv c (List.mem_filter.mp hc).1)
      unfold cs at z
      simp [z] at h
    · contradiction

end Circuit

theorem cdSolve_sound (n : Nat) (f : CNF) : SoundC f (cdSolve n f) := by
  unfold cdSolve
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact ⟨by simp, fun _ => Circuit.gateSound n f h.2⟩
  · split
    · rename_i h
      exact ⟨by simp, fun _ => Circuit.countSound n f h⟩
    · split <;> apply loopSound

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
    [⟨⟨4,true⟩,3,1⟩,⟨⟨3,true⟩,3,0⟩,⟨⟨2,true⟩,2,0⟩,⟨⟨1,true⟩,1,0⟩],[],3,2,[],#[0,1,2,3,3],⟨0,0,0⟩,Array.replicate 5 0,f,[],[],0,Array.replicate 5 0,Array.replicate 10 [],newActivity 5,Array.replicate 6 0⟩
  let (t,_,ds) := findCut s 1
  let u := undoC 1 t t.trail
  ds.map Entry.level == [3,1] && u.vals == #[0,3,0,0,0] && t.proofLog.length == 1
#guard jumpTest

-- The first UIP (3) is implied by 2. Decision-cut analysis would
-- resolve through 3, eliminating it from the learned clause.
private def uipTest : Bool :=
  let f : CNF := [[⟨3,false⟩,⟨4,true⟩],[⟨3,false⟩,⟨4,false⟩],[⟨2,false⟩,⟨3,true⟩]]
  let s : StateC := ⟨f.toArray,Array.replicate 10 [],#[0,0,5,7,9],
    [⟨⟨4,true⟩,1,1⟩,⟨⟨3,true⟩,1,3⟩,⟨⟨2,true⟩,1,0⟩],[],1,2,[],#[0,0,1,1,1],⟨0,0,0⟩,Array.replicate 5 0,f,[],[],0,Array.replicate 5 0,Array.replicate 10 [],newActivity 5,Array.replicate 6 0⟩
  let (t,_,ds) := findCut s 1
  match ds.map (fun e => neg e.lit) with
  | [l] => same l ⟨3,false⟩ && t.proofLog.length == 1
  | _ => false
#guard uipTest

private def heuristicTest : Bool :=
  let h := updateH ⟨512,256,31⟩ 2
  let a := seedHeap (newActivity 3) [[⟨1,true⟩,⟨2,false⟩,⟨3,true⟩]]
  let b := bumpVars a [⟨2,false⟩]
  let c := freeTop #[0,0,5,0] b b.heap.size
  let d := queueVar c 2
  b.heap[1]! == 2 && c.pos[2]! == 0 && d.heap[1]! == 2 &&
    restartDue h && !(restartDue {h with age := 31}) &&
    !(restartDue {h with fast := h.slow})
#guard heuristicTest

-- A saved phase may disagree with the literal that caused a fallback
-- decision. The next search must revisit that clause before advancing.
private def phaseTest : Bool :=
  let f : CNF := [[⟨1,true⟩],[⟨2,true⟩,⟨3,false⟩]]
  let s : StateC := ⟨f.toArray,Array.replicate 8 [],#[0,3,0,0],[],[],0,0,[],
    #[0,0,0,0],⟨0,0,0⟩,#[0,0,0,0],f,[],[],0,Array.replicate 5 0,Array.replicate 10 [],newActivity 5,Array.replicate 6 0⟩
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
    #[0,2,1,0],⟨0,0,0⟩,#[0,0,0,0],[],[],[0,1],511,Array.replicate 5 0,Array.replicate 10 [],newActivity 5,#[0,2,0,0]⟩
  let t := attach (attach (attach s 0 c) 1 c) 2 c
  let u := maintain t 2 2 4
  let w := maintain {u with trail := [], ticks := 511, vals := #[0,0,0,0]} 2 3 1
  u.db.size == 3 && u.db[0]!.isEmpty && u.db[1]!.length == 3 &&
    u.watch[3]! == [2,1] && u.watch[4]! == [2,1] &&
    w.db[1]!.isEmpty && w.db[2]!.isEmpty && w.watch[3]!.isEmpty && w.watch[4]!.isEmpty
#guard sweepTest

-- Exercise the counting path directly. Removing a single exclusion
-- permits a shared hole. Repeated occurrences must not be deduplicated.
private def packingTest : Bool :=
  let rows := (List.range 4).map fun i =>
    (List.range 3).map fun j => Lit.mk (1 + 3*i + j) true
  let bans := (List.range 4).flatMap fun i =>
    (List.range i).flatMap fun k =>
      (List.range 3).map fun j => [Lit.mk (1+3*i+j) false, Lit.mk (1+3*k+j) false]
  let dup := [Lit.mk 1 true,Lit.mk 2 true,Lit.mk 3 true]
  countCheck 12 (rows ++ bans) &&
    !(countCheck 12 (rows ++ bans.drop 1)) &&
    !(countCheck 3 [dup,dup,dup,dup])
#guard packingTest

-- The new checker must reject missing reasons, circular references and
-- stale assumptions. A learned unit is not itself a contradiction.
#guard refute [[⟨1,true⟩]] 4 [.learn [] [] 0] == 0
#guard refute [[⟨1,true⟩]] 4 [.learn [] [] 2] == 0
#guard refute [[⟨1,true⟩]] 4 [.learn [] [] 0, .learn [⟨1,true⟩] [] 0] == 0
#guard refute [[⟨1,true⟩],[⟨1,false⟩]] 4 [.learn [] [] 1, .root ⟨1,true⟩ 0] == 2

-- Resolution must retain a pivot reintroduced by a tautological
-- second parent, and cannot refute a satisfiable pair of clauses.
#guard !replay #[[⟨1,true⟩],[⟨1,false⟩,⟨1,true⟩]] [⟨0,1,⟨1,true⟩⟩] 2

-- A proposed local subset is checked from the original demands, even
-- when the selector returns the same row more than once.
private def localTest : Bool :=
  let rows := [[Lit.mk 1 true,Lit.mk 2 true],[Lit.mk 3 true,Lit.mk 4 true],
               [Lit.mk 5 true,Lit.mk 6 true]]
  let bans := (List.range 3).flatMap fun i =>
    (List.range i).flatMap fun j =>
      (List.range 2).map fun k => [Lit.mk (1+2*i+k) false,Lit.mk (1+2*j+k) false]
  let t := bans.foldl addFacts (Array.replicate 14 [])
  localPacking 6 t rows && !(localPacking 6 t (rows.take 2))
#guard localTest
