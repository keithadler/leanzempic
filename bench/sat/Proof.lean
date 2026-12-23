import SatBench

def Holds (a : Nat → Bool) (f : CNF) :=
  ∀ c ∈ f, ∃ l ∈ c, a l.v = l.b

def Fits (vs : List Nat) (f : CNF) :=
  ∀ c ∈ f, ∀ l ∈ c, l.v ∈ vs

theorem reduced (x : Nat) (b : Bool) (f : CNF) (a : Nat → Bool) :
    Holds a (reduce x b f) ↔ Holds (fun y => if y = x then b else a y) f := by
  induction f with
  | nil => simp [reduce,Holds]
  | cons c cs ih =>
    simp only [Holds,List.forall_mem_cons] at *
    rw [reduce]
    split
    · rename_i h
      simp at h
      obtain ⟨l,hl,hx,hb⟩ := h
      rw [ih]
      exact iff_and_self.mpr fun _ => ⟨l,hl,by simp [hx,hb]⟩
    · rename_i h
      simp at h
      simp only [List.forall_mem_cons,ih,List.mem_filter,bne_iff_ne]
      apply and_congr_left
      intro _
      constructor
      · rintro ⟨l,⟨hl,hn⟩,e⟩
        exact ⟨l,hl,by simpa [hn] using e⟩
      · rintro ⟨l,hl,e⟩
        by_cases he : l.v = x
        · simp [he] at e
          exact False.elim (h l hl he e.symm)
        · exact ⟨l,⟨hl,he⟩,by simpa [he] using e⟩

theorem smaller (x : Nat) (b : Bool) (f : CNF) (vs : List Nat) (h : Fits vs f) :
    Fits (vs.filter (· != x)) (reduce x b f) := by
  induction f with
  | nil => simp [Fits,reduce]
  | cons c cs ih =>
    simp only [Fits,List.forall_mem_cons] at *
    specialize ih h.2
    rw [reduce]
    split
    · exact ih
    · simp only [List.forall_mem_cons,List.mem_filter]
      simp only [List.mem_filter] at ih
      exact ⟨fun l hl => ⟨h.1 l hl.1, hl.2⟩,ih⟩

theorem unitMem (f : CNF) (u : Lit) (h : unitLit f = some u) : [u] ∈ f := by
  induction f with
  | nil => simp [unitLit] at h
  | cons c cs ih =>
    cases c with
    | nil => exact List.mem_cons_of_mem _ (ih h)
    | cons l ls =>
      cases ls with
      | nil => simp [unitLit] at h; simp [h]
      | cons => exact List.mem_cons_of_mem _ (ih h)

theorem correct (n : Nat) (f : CNF) (vs : List Nat) (len : vs.length ≤ n)
    (fit : Fits vs f) : solve n f = true ↔ ∃ a, Holds a f := by
  induction n generalizing f vs with
  | zero =>
    have e : vs = [] := by simpa using len
    subst vs
    match f with
    | [] => simp [solve,Holds]
    | [] :: _ => simp [solve,Holds]
    | (l :: ls) :: cs => simpa using fit _ (by exact List.mem_cons_self) l (by simp)
  | succ n ih =>
    have branch (x : Nat) (b : Bool) (hx : x ∈ vs) :
        solve n (reduce x b f) = true ↔ ∃ a, Holds a f ∧ a x = b := by
      have lt : (vs.filter (· != x)).length < vs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp⟩
      rw [ih _ _ (by omega : (vs.filter (· != x)).length ≤ n) (smaller x b f vs fit)]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨_, (reduced x b f a).mp ha, by simp⟩
      · rintro ⟨a,ha,hx⟩
        refine ⟨a,(reduced x b f a).mpr ?_⟩
        have eq : (fun y => if y = x then b else a y) = a := by
          funext y
          split <;> simp_all only [← hx]
        rwa [eq]
    match f with
    | [] => simp [solve,Holds]
    | [] :: _ => simp [solve,Holds]
    | (l :: ls) :: cs =>
      rw [solve]
      split
      · rename_i h
        obtain ⟨c,hc,he⟩ := List.any_eq_true.mp h
        have : c = [] := by simpa using he
        subst c
        simp only [Bool.false_eq_true,false_iff]
        rintro ⟨a,ha⟩
        simpa using ha [] hc
      · split
        · rename_i u hu
          have hm := unitMem _ u hu
          rw [branch _ _ (fit _ hm u (by simp))]
          constructor
          · exact fun ⟨a,h,_⟩ => ⟨a,h⟩
          · rintro ⟨a,h⟩
            exact ⟨a,h,by simpa using h _ hm⟩
        · have hv := fit (l :: ls) (by simp) l (by simp)
          rw [Bool.or_eq_true,branch _ _ hv,branch _ _ hv]
          constructor
          · rintro (⟨a,h,_⟩ | ⟨a,h,_⟩) <;> exact ⟨a,h⟩
          · rintro ⟨a,h⟩
            by_cases e : a l.v = l.b
            · exact Or.inl ⟨a,h,e⟩
            · exact Or.inr ⟨a,h,by simp [Bool.eq_not_of_ne e]⟩

#print axioms correct

theorem dimacs_correct (n : Nat) (f : CNF)
    (valid : ∀ c ∈ f, ∀ l ∈ c, 1 ≤ l.v ∧ l.v ≤ n) :
    solve n f = true ↔ ∃ a, Holds a f := by
  apply correct n f (List.range' 1 n) (by simp)
  intro c hc l hl
  have := valid c hc l hl
  rw [List.mem_range']
  exact ⟨l.v - 1, by omega, by simp; omega⟩

#print axioms dimacs_correct
