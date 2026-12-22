import Zempic

inductive StrW where
  | endW
  | sym (id : Nat) (tail : StrW)

inductive SystemR where
  | done
  | add (lhs rhs : StrW) (rest : SystemR)

-- (x,y) ↦ ((a+1)x + by + u, y + v). Marked heads use mx + d.
structure Coeff where
  a : Nat
  b : Nat
  u : Nat
  v : Nat
  m : Nat
  d : Nat

inductive TableC where
  | empty
  | entry (c : Coeff) (rest : TableC)

def lookupC : TableC → Nat → Coeff
  | .empty, _ => ⟨0,0,0,0,0,0⟩
  | .entry c _, 0 => c
  | .entry _ t, i+1 => lookupC t i

structure Form where
  a : Nat
  b : Nat
  u : Nat
  v : Nat

def composeF (a b u v : Nat) (f : Form) : Form :=
  ⟨a*f.a, a*f.b+b, a*f.u+b*f.v+u, f.v+v⟩

def interp (t : TableC) : StrW → Form
  | .endW => ⟨1,0,0,0⟩
  | .sym i w =>
    let c := lookupC t i
    composeF (c.a+1) c.b c.u c.v (interp t w)

def marked (t : TableC) (i : Nat) (w : StrW) : Form :=
  let c := lookupC t i
  composeF c.m 0 c.d 0 (interp t w)

def dominates (l r : Form) (strict : Bool) : Bool :=
  l.a >= r.a && l.b >= r.b && (if strict then l.u > r.u else l.u >= r.u)

def definedAt (i : Nat) : SystemR → Bool
  | .done => false
  | .add (.sym j _) _ rs => i == j || definedAt i rs
  | .add .endW _ rs => definedAt i rs

-- Every defined head in the right side yields a dependency pair.
def pairsOK (t : TableC) (allR : SystemR) (l : Form) : StrW → Bool
  | .endW => true
  | .sym i w =>
    (!definedAt i allR || dominates l (marked t i w) true) && pairsOK t allR l w

def checkR (t : TableC) (dp : Bool) (allR : SystemR) : SystemR → Bool
  | .done => true
  | .add .endW _ _ => false
  | .add (.sym i w) r rs =>
    let f := interp t (.sym i w)
    let g := interp t r
    dominates f g (!dp) && decide (f.v ≥ g.v) &&
      (!dp || pairsOK t allR (marked t i w) r) && checkR t dp allR rs

def accepts (t : TableC) (dp : Bool) (rs : SystemR) : Bool := checkR t dp rs rs

-- Specialize by actual table contents. These tests apply to arbitrary inputs.
namespace Fast
def additive : TableC → Bool
  | .empty => true
  | .entry c t => c.a == 0 && c.b == 0 && c.v == 0 && additive t

def weight (t : TableC) : StrW → Nat
  | .endW => 0
  | .sym i w => (lookupC t i).u + weight t w

def direct (t : TableC) : SystemR → Bool
  | .done => true
  | .add .endW _ _ => false
  | .add l r rest => weight t r < weight t l && direct t rest

-- Carry the weight of the remaining suffix. Subtracting the head cost
-- is exact, and a dependency-pair failure can still stop the scan early.
def pairs (t : TableC) (allR : SystemR) (m d : Nat) : StrW → Nat → Bool
  | .endW, _ => true
  | .sym i w, total =>
    let c := lookupC t i
    let rem := total - c.u
    (!definedAt i allR || (m ≥ c.m && d > c.m*rem+c.d)) &&
      pairs t allR m d w rem

def deps (t : TableC) (allR : SystemR) : SystemR → Bool
  | .done => true
  | .add .endW _ _ => false
  | .add (.sym i w) r rest =>
    let c := lookupC t i
    let x := weight t w
    let y := weight t r
    c.u+x ≥ y && pairs t allR c.m (c.m*x+c.d) r y && deps t allR rest

def check (t : TableC) (dp : Bool) (rs : SystemR) :=
  if additive t then
    if dp then deps t rs rs else direct t rs
  else accepts t dp rs

variable {t : TableC}

theorem coeff (h : additive t = true) (i : Nat) :
    (lookupC t i).a = 0 ∧ (lookupC t i).b = 0 ∧ (lookupC t i).v = 0 := by
  induction t generalizing i with
  | empty => simp [lookupC]
  | entry c rest ih =>
    simp [additive] at h
    cases i with
    | zero => exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩
    | succ i => exact ih h.2 i

theorem form (h : additive t = true) (w : StrW) :
    interp t w = ⟨1,0,weight t w,0⟩ := by
  induction w with
  | endW => rfl
  | sym i w ih =>
    obtain ⟨a,b,v⟩ := coeff h i
    simp [interp,composeF,ih,a,b,v,weight,Nat.add_comm]

theorem pairs_eq (h : additive t = true) (rs : SystemR) (m d : Nat) (r : StrW) :
    pairs t rs m d r (weight t r) = pairsOK t rs ⟨m,0,d,0⟩ r := by
  induction r with
  | endW => rfl
  | sym i w ih =>
    simp [pairs,weight,pairsOK,marked,form h,composeF,dominates,ih]

theorem check_eq (t : TableC) (dp : Bool) (rs : SystemR) :
    check t dp rs = accepts t dp rs := by
  unfold check accepts
  split
  · rename_i h
    generalize rs = sub
    suffices aux : ∀ r, (if dp then deps t sub r else direct t r) = checkR t dp sub r from aux sub
    intro r
    induction r with
    | done => cases dp <;> rfl
    | add l r rest ih =>
      cases l with
      | endW => cases dp <;> rfl
      | sym i w =>
        cases dp <;> simp [direct,deps,checkR,form h,dominates,marked,composeF,
          weight,pairs_eq h] at ih ⊢ <;> simp [ih] <;> rfl
  · rfl
end Fast

inductive Candidates where
  | stop
  | more (t : TableC) (rest : Candidates)

-- Encode the exact set of successful indices, not just the count.
def searchC (rs : SystemR) (dp : Bool) : Candidates → Nat
  | .stop => 0
  | .more t rest => 2 * searchC rs dp rest + (if Fast.check t dp rs then 1 else 0)


def appW : StrW → StrW → StrW
  | .endW, s => s
  | .sym i w, s => .sym i (appW w s)

inductive HasRule : SystemR → StrW → StrW → Prop where
  | here : HasRule (.add l r rs) l r
  | later : HasRule rs l r → HasRule (.add x y rs) l r

inductive StepW (rs : SystemR) : StrW → StrW → Prop where
  | root : HasRule rs l r → StepW rs (appW r s) (appW l s)
  | under : StepW rs u v → StepW rs (.sym i u) (.sym i v)

namespace Sound
variable {t : TableC} {rs sub : SystemR} {dp : Bool} {l r s : StrW}

def value (f g : Form) := f.a*g.u + f.b*g.v + f.u

theorem app (t : TableC) (s w : StrW) :
    (interp t (appW w s)).u = value (interp t w) (interp t s) ∧
    (interp t (appW w s)).v = (interp t s).v + (interp t w).v := by
  induction w with
  | endW => simp [appW, interp, value]
  | sym i w ih =>
    simp only [appW, interp, composeF, ih.1, ih.2, value, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    constructor <;> ac_rfl

theorem markApp (t : TableC) (s w : StrW) (i : Nat) :
    (marked t i (appW w s)).u = value (marked t i w) (interp t s) := by
  simp [marked, composeF, (app t s w).1, value, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem cmp {f g : Form} {b : Bool} (h : dominates f g b = true) (q : Form) :
    value g q ≤ value f q ∧ (b = true → value g q < value f q) := by
  simp only [dominates, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha := Nat.mul_le_mul_right q.u h.1.1
  have hb := Nat.mul_le_mul_right q.v h.1.2
  unfold value
  cases b <;> simp at h ⊢ <;> omega

theorem getRule (h : checkR t dp rs sub = true) (mem : HasRule sub l r) :
    ∃ i w, l = .sym i w ∧ dominates (interp t l) (interp t r) (!dp) = true ∧
      (interp t r).v ≤ (interp t l).v ∧
      (dp = true → pairsOK t rs (marked t i w) r = true) := by
  induction mem with
  | @here l r rest =>
    cases l with
    | endW => simp [checkR] at h
    | sym i w =>
      refine ⟨i,w,rfl,?_⟩
      cases dp <;> simp [checkR] at h ⊢ <;> grind
  | @later _ _ _ x y rest ih =>
    cases x <;> simp [checkR] at h
    exact ih h.2

theorem decreases (ok : accepts t dp rs = true) (step : StepW rs r l) :
    (interp t r).u ≤ (interp t l).u ∧ (interp t r).v ≤ (interp t l).v ∧
    (dp = false → (interp t r).u < (interp t l).u) := by
  induction step with
  | @root l r s mem =>
    obtain ⟨_,_,_,d,v,_⟩ := getRule ok mem
    simp only [(app t s r).1, (app t s l).1, (app t s r).2, (app t s l).2]
    exact ⟨(cmp d _).1, Nat.add_le_add_left v _, fun e => (cmp d _).2 (by simp [e])⟩
  | @under u v i _ ih =>
    simp only [interp, composeF]
    have a := Nat.mul_le_mul_left ((lookupC t i).a+1) ih.1
    have b := Nat.mul_le_mul_left (lookupC t i).b ih.2.1
    refine ⟨by omega, by omega, fun e => ?_⟩
    have := Nat.mul_lt_mul_of_pos_left (ih.2.2 e) (show 0 < (lookupC t i).a + 1 by omega)
    omega

theorem direct (ok : accepts t false rs = true) : WellFounded (StepW rs) := by
  apply Subrelation.wf _ (measure fun w => (interp t w).u).wf
  exact fun h => (decreases ok h).2.2 rfl

theorem defined {i : Nat} (mem : HasRule rs (.sym i l) r) : definedAt i rs = true := by
  generalize eq : StrW.sym i l = w at mem
  induction mem with
  | here => subst_vars; simp [definedAt]
  | @later _ _ _ x _ _ ih => cases x <;> simp [definedAt, ih eq]

theorem tailAcc {i : Nat} (h : Acc (StepW rs) (.sym i l)) : Acc (StepW rs) l := by
  generalize eq : StrW.sym i l = w at h
  induction h generalizing l with
  | intro x _ ih =>
    subst x
    exact Acc.intro _ fun y step => ih (.sym i y) (.under step) rfl

theorem strip (w : StrW) (h : Acc (StepW rs) (appW w s)) : Acc (StepW rs) s := by
  induction w with
  | endW => exact h
  | sym _ _ ih => exact ih (tailAcc h)

theorem dpHead (ok : accepts t true rs = true) (n : Nat) :
    ∀ i w, Acc (StepW rs) w → (marked t i w).u ≤ n → Acc (StepW rs) (.sym i w) := by
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    intro i w hw
    induction hw with
    | intro w prev ih =>
      intro bound
      have hw := Acc.intro w prev
      constructor
      intro y step
      generalize he : StrW.sym i w = src at step
      cases step with
      | @under u _ _ h =>
        cases he
        apply ih u h
        have hle := Nat.mul_le_mul_left (lookupC t i).m (decreases ok h).1
        simp [marked, composeF] at bound ⊢
        omega
      | @root l r s mem =>
        obtain ⟨j,z,eq,dom,vle,pairs⟩ := getRule ok mem
        subst l
        simp only [appW] at *
        injection he with e1 e2
        subst j
        subst w
        have hs := strip z hw
        have good := pairs trivial
        clear pairs mem dom vle
        induction r with
        | endW => exact hs
        | sym k v rec =>
          simp only [pairsOK, Bool.and_eq_true] at good
          have tail := rec good.2
          by_cases hd : definedAt k rs = true
          · have d : dominates (marked t i z) (marked t k v) true = true := by
              simpa [hd] using good.1
            have lt := (cmp d (interp t s)).2 rfl
            rw [markApp] at bound
            have less : (marked t k (appW v s)).u < n := by rw [markApp]; omega
            exact smaller _ less k _ tail (Nat.le_refl _)
          · clear good rec
            simp only [appW]
            generalize appW v s = q at tail ⊢
            change Acc (StepW rs) (StrW.sym k q)
            induction tail with
            | intro q _ inner =>
              constructor
              intro a h
              generalize he : StrW.sym k q = src at h
              cases h with
              | under h => cases he; exact inner _ h
              | @root l r s mem =>
                obtain ⟨j,w,eq,_⟩ := getRule ok mem
                subst l
                simp only [appW] at *
                grind [defined]

theorem dependency (ok : accepts t true rs = true) : WellFounded (StepW rs) := by
  constructor
  intro w
  induction w with
  | endW =>
    constructor
    intro a h
    generalize he : StrW.endW = src at h
    cases h with
    | under _ => contradiction
    | root mem =>
      obtain ⟨_,_,eq,_⟩ := getRule ok mem
      subst_vars
      simp [appW] at *
  | sym i w ih => exact dpHead ok _ i w ih (Nat.le_refl _)
end Sound

theorem full_sound {t : TableC} {dp : Bool} {rs : SystemR}
    (ok : accepts t dp rs = true) : WellFounded (StepW rs) := by
  cases dp
  · exact Sound.direct ok
  · exact Sound.dependency ok


-- A separate proof format for sequences of unrestricted 2x2 affine
-- interpretations. Here m and d encode the second row of the linear part.
structure Wide where
  a : Nat
  b : Nat
  u : Nat
  c : Nat
  d : Nat
  v : Nat

def wide (t : TableC) : StrW → Wide
  | .endW => ⟨1,0,0,0,1,0⟩
  | .sym i w =>
    let x := lookupC t i
    let y := wide t w
    ⟨(x.a+1)*y.a+x.b*y.c, (x.a+1)*y.b+x.b*y.d, (x.a+1)*y.u+x.b*y.v+x.u,
     x.m*y.a+x.d*y.c, x.m*y.b+x.d*y.d, x.m*y.u+x.d*y.v+x.v⟩

def weakAll (t : TableC) : SystemR → Bool
  | .done => true
  | .add l r rs =>
    let x := wide t l
    let y := wide t r
    x.a ≥ y.a && x.b ≥ y.b && x.u ≥ y.u &&
    x.c ≥ y.c && x.d ≥ y.d && x.v ≥ y.v && weakAll t rs

def keep (t : TableC) : SystemR → SystemR
  | .done => .done
  | .add l r rs =>
    if (wide t r).u < (wide t l).u then keep t rs else .add l r (keep t rs)

def flipW : StrW → StrW
  | .endW => .endW
  | .sym i w => appW (flipW w) (.sym i .endW)

def flipR : SystemR → SystemR
  | .done => .done
  | .add l r rs => .add (flipW l) (flipW r) (flipR rs)

namespace Removal
variable {rs : SystemR} {t : TableC} {l r : StrW}

theorem assoc (u v w : StrW) : appW (appW u v) w = appW u (appW v w) := by
  induction u <;> simp_all [appW]

theorem flipApp (u v : StrW) : flipW (appW u v) = appW (flipW v) (flipW u) := by
  induction u with
  | endW =>
    simp only [appW, flipW]
    generalize flipW v = w
    induction w with
    | endW => rfl
    | sym i w ih => exact congrArg (StrW.sym i) ih
  | sym i u ih => simp only [appW, flipW, ih, assoc]

theorem flipHas (h : HasRule rs l r) : HasRule (flipR rs) (flipW l) (flipW r) := by
  induction h with
  | here => exact .here
  | later _ ih => exact .later ih

theorem prefixStep (p : StrW) (h : StepW rs r l) :
    StepW rs (appW p r) (appW p l) := by
  induction p with
  | endW => exact h
  | sym _ _ ih => exact .under ih

theorem suffixStep (w : StrW) (h : StepW rs r l) :
    StepW rs (appW r w) (appW l w) := by
  induction h with
  | root mem => rw [assoc,assoc]; exact .root mem
  | under _ ih => exact .under ih

theorem reverseStep (h : StepW rs r l) : StepW (flipR rs) (flipW r) (flipW l) := by
  induction h with
  | root mem =>
    rw [flipApp,flipApp]
    apply prefixStep
    have he (w : StrW) : appW w .endW = w := by induction w <;> simp_all [appW]
    simpa only [he] using (StepW.root (s := .endW) (flipHas mem))
  | under _ ih => exact suffixStep _ ih

theorem unflip (wf : WellFounded (StepW (flipR rs))) : WellFounded (StepW rs) := by
  apply Subrelation.wf _ (InvImage.wf flipW wf)
  exact fun h => reverseStep h

theorem action (t : TableC) (w s : StrW) :
    let f := wide t w
    let x := wide t s
    (wide t (appW w s)).u = f.a*x.u + f.b*x.v + f.u ∧
    (wide t (appW w s)).v = f.c*x.u + f.d*x.v + f.v := by
  induction w with
  | endW => simp [appW,wide]
  | sym i w ih =>
    simp only [appW,wide,ih.1,ih.2,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    constructor <;> ac_rfl

theorem localStep (h : weakAll t rs = true) (mem : HasRule rs l r) :
    let x := wide t l
    let y := wide t r
    y.a ≤ x.a ∧ y.b ≤ x.b ∧ y.u ≤ x.u ∧ y.c ≤ x.c ∧ y.d ≤ x.d ∧ y.v ≤ x.v ∧
    (y.u < x.u ∨ HasRule (keep t rs) l r) := by
  induction mem with
  | here =>
    simp only [weakAll, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [keep]
    split
    · exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,.inl (by assumption)⟩
    · exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,.inr .here⟩
  | later _ ih =>
    simp only [weakAll, Bool.and_eq_true] at h
    obtain ⟨a,b,c,d,e,f,g⟩ := ih h.2
    refine ⟨a,b,c,d,e,f,?_⟩
    simp only [keep]
    split
    · exact g
    · exact g.imp_right HasRule.later

theorem progress (h : weakAll t rs = true) (step : StepW rs r l) :
    (wide t r).u ≤ (wide t l).u ∧ (wide t r).v ≤ (wide t l).v ∧
    ((wide t r).u < (wide t l).u ∨ StepW (keep t rs) r l) := by
  induction step with
  | @root l r s mem =>
    obtain ⟨a,b,c,d,e,f,g⟩ := localStep h mem
    have ha := Nat.mul_le_mul_right (wide t s).u a
    have hb := Nat.mul_le_mul_right (wide t s).v b
    have hd := Nat.mul_le_mul_right (wide t s).u d
    have he := Nat.mul_le_mul_right (wide t s).v e
    simp only [(action t r s).1,(action t l s).1,(action t r s).2,(action t l s).2]
    refine ⟨by omega, by omega, ?_⟩
    exact g.imp (fun _ => by omega) StepW.root
  | @under u v i _ ih =>
    simp only [wide]
    have ha := Nat.mul_le_mul_left ((lookupC t i).a+1) ih.1
    have hb := Nat.mul_le_mul_left (lookupC t i).b ih.2.1
    have hc := Nat.mul_le_mul_left (lookupC t i).m ih.1
    have hd := Nat.mul_le_mul_left (lookupC t i).d ih.2.1
    refine ⟨by omega,by omega,?_⟩
    rcases ih.2.2 with lt|step
    · have := Nat.mul_lt_mul_of_pos_left lt (show 0 < (lookupC t i).a+1 by omega)
      left; omega
    · exact .inr (.under step)

theorem liftStage (h : weakAll t rs = true) (wf : WellFounded (StepW (keep t rs))) :
    WellFounded (StepW rs) := by
  have aux (n : Nat) : ∀ w, (wide t w).u ≤ n → Acc (StepW rs) w := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro w
      induction w using wf.induction with
      | h w ih =>
        intro bound
        constructor
        intro u step
        obtain ⟨le,_,alt⟩ := progress h step
        rcases alt with lt|mem
        · exact smaller _ (show (wide t u).u < n by omega) u (Nat.le_refl _)
        · exact ih _ mem (by omega)
  exact ⟨fun w => aux _ w (Nat.le_refl _)⟩

end Removal

namespace Three
structure Matrix where
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  d : Nat
  e : Nat
  f : Nat
  v : Nat
  g : Nat
  h : Nat
  i : Nat
  w : Nat

inductive Tables where
  | empty
  | entry (m : Matrix) (rest : Tables)

def lookup : Tables → Nat → Matrix
  | .empty, _ => ⟨0,0,0,0,0,1,0,0,0,0,1,0⟩
  | .entry m _, 0 => m
  | .entry _ rest, n+1 => lookup rest n

-- Keep exact multiplication branches local when GHC optimizes the matrix loop.
@[noinline] def dot (a b c x y z : Nat) := a*x+b*y+c*z

def wide (t : Tables) : StrW → Matrix
  | .endW => ⟨1,0,0,0,0,1,0,0,0,0,1,0⟩
  | .sym i w =>
    let x := lookup t i
    let y := wide t w
    ⟨dot (x.a+1) x.b x.c y.a y.d y.g,
     dot (x.a+1) x.b x.c y.b y.e y.h,
     dot (x.a+1) x.b x.c y.c y.f y.i,
     dot (x.a+1) x.b x.c y.u y.v y.w+x.u,
     dot x.d x.e x.f y.a y.d y.g,
     dot x.d x.e x.f y.b y.e y.h,
     dot x.d x.e x.f y.c y.f y.i,
     dot x.d x.e x.f y.u y.v y.w+x.v,
     dot x.g x.h x.i y.a y.d y.g,
     dot x.g x.h x.i y.b y.e y.h,
     dot x.g x.h x.i y.c y.f y.i,
     dot x.g x.h x.i y.u y.v y.w+x.w⟩

def weakAll (t : Tables) : SystemR → Bool
  | .done => true
  | .add l r rs =>
    let x := wide t l
    let y := wide t r
    x.a ≥ y.a && x.b ≥ y.b && x.c ≥ y.c && x.u ≥ y.u && x.d ≥ y.d && x.e ≥ y.e && x.f ≥ y.f && x.v ≥ y.v && x.g ≥ y.g && x.h ≥ y.h && x.i ≥ y.i && x.w ≥ y.w && weakAll t rs

def keep (t : Tables) : SystemR → SystemR
  | .done => .done
  | .add l r rs =>
    if (wide t r).u < (wide t l).u then keep t rs else .add l r (keep t rs)

variable {rs : SystemR} {t : Tables} {l r : StrW}

set_option maxHeartbeats 2000000 in
theorem action (t : Tables) (w s : StrW) :
    let f := wide t w
    let x := wide t s
    (wide t (appW w s)).u = f.a*x.u + f.b*x.v + f.c*x.w + f.u ∧
    (wide t (appW w s)).v = f.d*x.u + f.e*x.v + f.f*x.w + f.v ∧
    (wide t (appW w s)).w = f.g*x.u + f.h*x.v + f.i*x.w + f.w := by
  induction w with
  | endW => simp [appW,wide]
  | sym i w ih =>
    simp only [appW,wide,dot,ih.1,ih.2.1,ih.2.2,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩

theorem localStep (h : weakAll t rs = true) (mem : HasRule rs l r) :
    let x := wide t l
    let y := wide t r
    y.a ≤ x.a ∧ y.b ≤ x.b ∧ y.c ≤ x.c ∧ y.u ≤ x.u ∧ y.d ≤ x.d ∧ y.e ≤ x.e ∧ y.f ≤ x.f ∧ y.v ≤ x.v ∧ y.g ≤ x.g ∧ y.h ≤ x.h ∧ y.i ≤ x.i ∧ y.w ≤ x.w ∧
    (y.u < x.u ∨ HasRule (keep t rs) l r) := by
  induction mem with
  | here =>
    simp only [weakAll, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,u⟩,d⟩,e⟩,f⟩,v⟩,g⟩,h⟩,i⟩,w⟩,_⟩ := h
    refine ⟨a,b,c,u,d,e,f,v,g,h,i,w,?_⟩
    simp only [keep]
    split
    · exact .inl (by assumption)
    · exact .inr .here
  | later _ ih =>
    simp only [weakAll, Bool.and_eq_true] at h
    obtain ⟨a,b,c,u,d,e,f,v,g,h,i,w,alt⟩ := ih h.2
    refine ⟨a,b,c,u,d,e,f,v,g,h,i,w,?_⟩
    simp only [keep]
    split
    · exact alt
    · exact alt.imp_right HasRule.later

set_option maxHeartbeats 2000000 in
theorem progress (h : weakAll t rs = true) (step : StepW rs r l) :
    (wide t r).u ≤ (wide t l).u ∧ (wide t r).v ≤ (wide t l).v ∧
    (wide t r).w ≤ (wide t l).w ∧
    ((wide t r).u < (wide t l).u ∨ StepW (keep t rs) r l) := by
  induction step with
  | @root l r s mem =>
    obtain ⟨a,b,c,u,d,e,f,v,g,h,i,w,alt⟩ := localStep h mem
    have ha := Nat.mul_le_mul_right (wide t s).u a
    have hb := Nat.mul_le_mul_right (wide t s).v b
    have hc := Nat.mul_le_mul_right (wide t s).w c
    have hd := Nat.mul_le_mul_right (wide t s).u d
    have he := Nat.mul_le_mul_right (wide t s).v e
    have hf := Nat.mul_le_mul_right (wide t s).w f
    have hg := Nat.mul_le_mul_right (wide t s).u g
    have hh := Nat.mul_le_mul_right (wide t s).v h
    have hi := Nat.mul_le_mul_right (wide t s).w i
    simp only [(action t r s).1,(action t l s).1,(action t r s).2.1,(action t l s).2.1,
               (action t r s).2.2,(action t l s).2.2]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact alt.imp (fun _ => by omega) StepW.root
  | @under u v i _ ih =>
    simp only [wide,dot]
    have ha := Nat.mul_le_mul_left ((lookup t i).a+1) ih.1
    have hb := Nat.mul_le_mul_left ((lookup t i).b) ih.2.1
    have hc := Nat.mul_le_mul_left ((lookup t i).c) ih.2.2.1
    have hd := Nat.mul_le_mul_left ((lookup t i).d) ih.1
    have he := Nat.mul_le_mul_left ((lookup t i).e) ih.2.1
    have hf := Nat.mul_le_mul_left ((lookup t i).f) ih.2.2.1
    have hg := Nat.mul_le_mul_left ((lookup t i).g) ih.1
    have hh := Nat.mul_le_mul_left ((lookup t i).h) ih.2.1
    have hi := Nat.mul_le_mul_left ((lookup t i).i) ih.2.2.1
    refine ⟨by omega,by omega,by omega,?_⟩
    rcases ih.2.2.2 with lt|step
    · have := Nat.mul_lt_mul_of_pos_left lt (show 0 < (lookup t i).a+1 by omega)
      left; omega
    · exact .inr (.under step)

theorem liftStage (h : weakAll t rs = true) (wf : WellFounded (StepW (keep t rs))) :
    WellFounded (StepW rs) := by
  have aux (n : Nat) : ∀ w, (wide t w).u ≤ n → Acc (StepW rs) w := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro w
      induction w using wf.induction with
      | h w ih =>
        intro bound
        constructor
        intro u step
        obtain ⟨le,_,_,alt⟩ := progress h step
        rcases alt with lt|mem
        · exact smaller _ (show (wide t u).u < n by omega) u (Nat.le_refl _)
        · exact ih _ mem (by omega)
  exact ⟨fun w => aux _ w (Nat.le_refl _)⟩

end Three

-- The state, alphabet and multiplier fields store their predecessor.
structure Scorer where
  states : Nat
  letters : Nat
  base : Nat
  edges : StrW
  costs : StrW
  gaps : StrW

namespace Scoring
def getN : StrW → Nat → Nat
  | .endW, _ => 0
  | .sym i _, 0 => i
  | .sym _ rest, n+1 => getN rest n

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allN f n

def edge (t : Scorer) (q a : Nat) := q*(t.letters+1) + a%(t.letters+1)
def nextQ (t : Scorer) (q a : Nat) :=
  getN t.edges (edge t q a) % (t.states+1)
def cost (t : Scorer) (q a : Nat) := getN t.costs (edge t q a)
def gap (t : Scorer) (i j : Nat) := getN t.gaps (i*(t.states+1)+j)

structure Flow where
  q : Nat
  mul : Nat
  val : Nat

def flow (t : Scorer) (q : Nat) : StrW → Flow
  | .endW => ⟨q,1,0⟩
  | .sym a w =>
    let rest := flow t (nextQ t q a) w
    ⟨rest.q,(t.base+1)*rest.mul,cost t q a+(t.base+1)*rest.val⟩

def stable (t : Scorer) : Bool :=
  allN (fun i => allN (fun j => allN (fun a =>
    decide (cost t j a + (t.base+1)*gap t (nextQ t i a) (nextQ t j a) ≤
            gap t i j + cost t i a)) (t.letters+1)) (t.states+1)) (t.states+1)

def safe (t : Scorer) : SystemR → Bool
  | .done => true
  | .add l r rest =>
    allN (fun q =>
      let x := flow t q l
      let y := flow t q r
      decide (y.mul ≤ x.mul) && decide (y.val+y.mul*gap t x.q y.q < x.val))
      (t.states+1) && safe t rest

def valid (t : Scorer) (rs : SystemR) := stable t && safe t rs

variable {t : Scorer} {i j q : Nat} {rs : SystemR} {r l : StrW}

theorem selectN {f : Nat → Bool} {n k : Nat} (ok : allN f n = true) (h : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allN, Bool.and_eq_true] at ok
    by_cases e : k = n
    · exact e.symm ▸ ok.1
    · exact ih ok.2 (by omega)

theorem bounded (w : StrW) (hq : q < t.states+1) : (flow t q w).q < t.states+1 := by
  induction w generalizing q with
  | endW => exact hq
  | sym a w ih => exact ih (Nat.mod_lt _ (Nat.succ_pos _))

theorem continuation (ok : stable t = true) (hi : i < t.states+1) (hj : j < t.states+1)
    (s : StrW) : (flow t j s).val ≤ gap t i j + (flow t i s).val := by
  induction s generalizing i j with
  | endW => simp [flow]
  | sym a s ih =>
    unfold stable at ok
    have hi1 := selectN ok hi
    have hj1 := selectN hi1 hj
    have ha := selectN hj1 (Nat.mod_lt a (Nat.succ_pos t.letters))
    simp only [decide_eq_true_eq, cost, nextQ, edge, Nat.mod_mod] at ha
    have recBound := ih (i := nextQ t i a) (j := nextQ t j a)
      (Nat.mod_lt _ (Nat.succ_pos _)) (Nat.mod_lt _ (Nat.succ_pos _))
    have bound := Nat.mul_le_mul_left (t.base+1) recBound
    simp only [flow, cost, nextQ, edge, Nat.mul_add] at ha bound ⊢
    omega

theorem appendVal (t : Scorer) (q : Nat) (w s : StrW) :
    (flow t q (appW w s)).val =
      (flow t q w).val + (flow t q w).mul * (flow t (flow t q w).q s).val := by
  induction w generalizing q with
  | endW => simp [flow,appW]
  | sym a w ih => simp only [appW,flow,ih,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem oriented (ok : safe t rs = true) (mem : HasRule rs l r) (hq : q < t.states+1) :
    let x := flow t q l
    let y := flow t q r
    y.mul ≤ x.mul ∧ y.val+y.mul*gap t x.q y.q < x.val := by
  induction mem with
  | here =>
    simp only [safe,Bool.and_eq_true] at ok
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using selectN ok.1 hq
  | later _ ih =>
    simp only [safe,Bool.and_eq_true] at ok
    exact ih ok.2

theorem drop (ok : valid t rs = true) (h : StepW rs r l) (hq : q < t.states+1) :
    (flow t q r).val < (flow t q l).val := by
  induction h generalizing q with
  | @root l r s mem =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨hm,hv⟩ := oriented ok.2 mem hq
    have bound := Nat.mul_le_mul_left (flow t q r).mul
      (continuation ok.1 (bounded l hq) (bounded r hq) s)
    have more := Nat.mul_le_mul_right (flow t (flow t q l).q s).val hm
    rw [Nat.mul_add] at bound
    rw [appendVal,appendVal]
    omega
  | @under u v i _ ih =>
    simp only [flow]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (ih (q := nextQ t q i) (Nat.mod_lt _ (Nat.succ_pos _))) (Nat.succ_pos _)) _

theorem sound (ok : valid t rs = true) : WellFounded (StepW rs) := by
  apply Subrelation.wf _ (measure fun w => (flow t 0 w).val).wf
  exact fun h => drop ok h (Nat.succ_pos _)
end Scoring

-- Max-plus matrices with a homogeneous last coordinate. Zero denotes
-- minus infinity, n+1 denotes n. Score every suffix beginning with marker 0.
namespace Arctic
open Scoring
def times (x y : Nat) := if x = 0 ∨ y = 0 then 0 else x+y-1
def peak (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (f n) (peak f n)

theorem bound {f : Nat → Nat} {n b : Nat} :
    peak f n ≤ b ↔ ∀ i, i < n → f i ≤ b := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak, Nat.max_le, ih]
    exact ⟨fun ⟨a,h⟩ i hi => if e : i = n then e.symm ▸ a else h i (by omega),
      fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩⟩

theorem below {f : Nat → Nat} {i n : Nat} (h : i < n) : f i ≤ peak f n :=
  bound.mp (Nat.le_refl _) i h

theorem dist (x : Nat) (f : Nat → Nat) (n : Nat) :
    times x (peak f n) = peak (fun i => times x (f i)) n := by
  induction n with
  | zero => simp [peak,times]
  | succ n ih =>
    rw [peak,peak,← ih]
    unfold times
    (repeat' split) <;> omega

theorem dot (x : Nat → Nat) (y : Nat → Nat → Nat) (z : Nat → Nat) :
    peak (fun k => times (x k) (peak (fun j => times (y k j) (z j)) 6)) 6 =
    peak (fun j => times (peak (fun k => times (x k) (y k j)) 6) (z j)) 6 := by
  have assoc (a b c) : times a (times b c) = times c (times a b) := by
    unfold times
    (repeat' split) <;> omega
  have eq (a b) : times a b = times b a := by unfold times; (repeat' split) <;> omega
  apply Nat.le_antisymm
  · apply bound.mpr
    intro k hk
    rw [dist]
    apply bound.mpr
    intro j hj
    apply Nat.le_trans _ (below hj)
    rw [assoc,eq _ (z j),dist]
    exact below (f := fun i => times (z j) (times (x i) (y i j))) hk
  · apply bound.mpr
    intro j hj
    rw [eq _ (z j),dist]
    apply bound.mpr
    intro k hk
    apply Nat.le_trans _ (below hk)
    rw [← assoc,dist]
    exact below (f := fun i => times (x k) (times (y k i) (z i))) hj

def entry (t : StrW) (a i j : Nat) :=
  if i = 5 then if 5 = j then 1 else 0 else getN t (30*a+6*i+j)

def mat (t : StrW) : StrW → Nat → Nat → Nat
  | .endW,i,j => if i = j then 1 else 0
  | .sym a w,i,j => peak (fun k => times (entry t a i k) (mat t w k j)) 6

def val (t w : StrW) (i : Nat) := mat t w i 5

theorem unit (f : Nat → Nat) {i : Nat} (hi : i < 6) :
    peak (fun j => times (if i = j then 1 else 0) (f j)) 6 = f i := by
  apply Nat.le_antisymm
  · apply bound.mpr
    intro j _
    by_cases h : i = j
    · subst j; unfold times; (repeat' split) <;> omega
    · simp [h,times]
  · apply Nat.le_trans _ (below hi)
    simp [times]; split <;> omega

theorem last (t w : StrW) : val t w 5 = 1 := by
  induction w with
  | endW => rfl
  | sym a w ih =>
    change peak (fun j => times (if 5 = j then 1 else 0) (val t w j)) 6 = 1
    rw [unit _ (by decide),ih]

theorem app (t w s : StrW) {i : Nat} (hi : i < 6) :
    val t (appW w s) i = peak (fun j => times (mat t w i j) (val t s j)) 6 := by
  induction w generalizing i with
  | endW => exact (unit (val t s) hi).symm
  | sym a w ih =>
    change peak (fun k => times (entry t a i k) (val t (appW w s) k)) 6 = _
    conv => rhs; simp only [mat]
    rw [← dot (entry t a i) (mat t w) (val t s)] <;> try rfl
    apply Nat.le_antisymm <;> apply bound.mpr <;> intro k hk <;>
      apply Nat.le_trans _ (below hk) <;> rw [ih hk] <;> exact Nat.le_refl _

def free : StrW → Bool
  | .endW => true
  | .sym i w => i != 0 && free w

def marked : StrW → Bool
  | .sym 0 w => free w
  | _ => false

def score (t : StrW) : StrW → Nat
  | .endW => 0
  | .sym i w => score t w + if i = 0 then val t (.sym i w) 0 else 0

def check (t : StrW) (l r : StrW) :=
  allN (fun i => allN (fun j => decide (mat t r i j ≤ mat t l i j)) 6) 6 &&
  ((free l && free r) ||
   (marked l && marked r && decide (0 < val t l 0) &&
    allN (fun j => mat t r 0 j == 0 || decide (mat t r 0 j < mat t l 0 j)) 6))

def valid (t : StrW) : SystemR → Bool
  | .done => true
  | .add l r rs => check t l r && valid t rs

def keep : SystemR → SystemR
  | .done => .done
  | .add l r rs => if free l then .add l r (keep rs) else keep rs

variable {t l r : StrW} {rs : SystemR}

theorem member (h : valid t rs = true) (m : HasRule rs l r) :
    check t l r = true ∧ (free l = true → HasRule (keep rs) l r) := by
  induction m with
  | here =>
    simp only [valid,Bool.and_eq_true] at h
    exact ⟨h.1,fun e => by rw [keep,ite_eq_left e]; exact .here⟩
  | later _ ih =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := ih h.2
    refine ⟨a,fun e => ?_⟩
    rw [keep]; split
    · exact .later (b e)
    · exact b e

theorem plain (t s : StrW) (h : free l = true) : score t (appW l s) = score t s := by
  induction l with
  | endW => rfl
  | sym i w ih =>
    simp [free] at h
    simp [appW,score,h.1,ih h.2]

theorem mark (t s : StrW) (h : marked l = true) :
    score t (appW l s) = score t s + val t (appW l s) 0 := by
  cases l with
  | endW => contradiction
  | sym i w =>
    cases i with
    | succ => contradiction
    | zero => simp [appW,score,plain t s (l := w) h]

theorem mono {x y z : Nat} (h : y ≤ z) : times x y ≤ times x z := by
  unfold times; (repeat' split) <;> omega

theorem progress {u v : StrW} (h : valid t rs = true) (st : StepW rs u v) :
    (∀ i, i < 6 → val t u i ≤ val t v i) ∧ score t u ≤ score t v ∧
    (score t u < score t v ∨ StepW (keep rs) u v) := by
  induction st with
  | @root l r s m =>
    obtain ⟨ok,mem⟩ := member h m
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    constructor
    · intro i hi
      rw [app _ _ _ hi,app _ _ _ hi]
      apply bound.mpr
      intro j hj
      apply Nat.le_trans _ (below hj)
      have row := selectN ok.1 hi
      have cmp := selectN row hj
      simp at cmp
      unfold times; (repeat' split) <;> omega
    rcases ok.2 with a|⟨⟨⟨a,b⟩,pos⟩,d⟩
    · rw [plain t s a.1,plain t s a.2]
      exact ⟨Nat.le_refl _,.inr (.root (mem a.1))⟩
    have lt : val t (appW r s) 0 < val t (appW l s) 0 := by
      rw [app _ _ _ (by decide : 0 < 6),app _ _ _ (by decide : 0 < 6)]
      let z := peak (fun j => times (mat t l 0 j) (val t s j)) 6
      have zp : 0 < z := by
        apply Nat.lt_of_lt_of_le _ (below (by decide : 5 < 6))
        rw [last]; unfold val at pos; unfold times; (repeat' split) <;> omega
      apply Nat.lt_of_le_of_lt _ (show z-1 < z by omega)
      apply bound.mpr
      intro j hj
      have hj' : times (mat t l 0 j) (val t s j) ≤ z := below (f := fun k => times (mat t l 0 k) (val t s k)) hj
      have dj := selectN d hj
      simp at dj
      unfold times at hj' ⊢
      (repeat' split at *) <;> omega
    rw [mark t s a,mark t s b]
    exact ⟨by omega,.inl (by omega)⟩
  | @under u v i _ ih =>
    have le (j : Nat) (_ : j < 6) : val t (.sym i u) j ≤ val t (.sym i v) j := by
      unfold val; rw [mat,mat]
      apply bound.mpr
      intro k hk
      apply Nat.le_trans _ (below hk)
      exact mono (ih.1 k hk)
    refine ⟨le,?_⟩
    rw [score,score]
    have := le 0 (by decide)
    obtain ⟨_,a,b⟩ := ih
    constructor
    · split <;> omega
    · rcases b with lt|step
      · left; split <;> omega
      · exact .inr (.under step)
theorem liftStage (h : valid t rs = true) (wf : WellFounded (StepW (keep rs))) :
    WellFounded (StepW rs) := by
  have aux (n : Nat) : ∀ w, score t w ≤ n → Acc (StepW rs) w := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro w
      induction w using wf.induction with
      | h w ih =>
        intro bound
        constructor
        intro u step
        obtain ⟨_,le,alt⟩ := progress h step
        rcases alt with lt|mem
        · exact smaller _ (show score t u < n by omega) u (Nat.le_refl _)
        · exact ih _ mem (by omega)
  exact ⟨fun w => aux _ w (Nat.le_refl _)⟩

end Arctic


-- Each edge maps a continuation score x to cost + (scale + 1) * x.
-- Matching exit states make the continuation identical on both sides.
structure BlockTable where
  states : Nat
  letters : Nat
  edges : StrW
  costs : StrW
  scales : StrW

namespace Block
open Scoring
def edge (t : BlockTable) (q a : Nat) := q*(t.letters+1) + a%(t.letters+1)
def nextQ (t : BlockTable) (q a : Nat) :=
  getN t.edges (edge t q a) % (t.states+1)
def cost (t : BlockTable) (q a : Nat) := getN t.costs (edge t q a)

def scale (t : BlockTable) (q a : Nat) := getN t.scales (edge t q a) + 1

def flow (t : BlockTable) (q : Nat) : StrW → Flow
  | .endW => ⟨q,1,0⟩
  | .sym a w =>
    let rest := flow t (nextQ t q a) w
    ⟨rest.q,(scale t q a)*rest.mul,cost t q a+(scale t q a)*rest.val⟩

def safe (t : BlockTable) : SystemR → Bool
  | .done => true
  | .add l r rest =>
    allN (fun q =>
      let x := flow t q l
      let y := flow t q r
      decide (y.mul ≤ x.mul) && (decide (y.q = x.q) && decide (y.val < x.val)))
      (t.states+1) && safe t rest


variable {t : BlockTable} {q : Nat} {rs : SystemR} {r l : StrW}

theorem appendVal (t : BlockTable) (q : Nat) (w s : StrW) :
    (flow t q (appW w s)).val =
      (flow t q w).val + (flow t q w).mul * (flow t (flow t q w).q s).val := by
  induction w generalizing q with
  | endW => simp [flow,appW]
  | sym a w ih => simp only [appW,flow,ih,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem oriented (ok : safe t rs = true) (mem : HasRule rs l r) (hq : q < t.states+1) :
    let x := flow t q l
    let y := flow t q r
    y.mul ≤ x.mul ∧ y.q = x.q ∧ y.val < x.val := by
  induction mem with
  | here =>
    simp only [safe,Bool.and_eq_true] at ok
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using selectN ok.1 hq
  | later _ ih =>
    simp only [safe,Bool.and_eq_true] at ok
    exact ih ok.2

theorem drop (ok : safe t rs = true) (h : StepW rs r l) (hq : q < t.states+1) :
    (flow t q r).val < (flow t q l).val := by
  induction h generalizing q with
  | @root l r s mem =>
    obtain ⟨hm,he,hv⟩ := oriented ok mem hq
    have more := Nat.mul_le_mul_right (flow t (flow t q l).q s).val hm
    rw [appendVal,appendVal,he]
    omega
  | @under u v i _ ih =>
    simp only [flow]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (ih (q := nextQ t q i) (Nat.mod_lt _ (Nat.succ_pos _))) (Nat.succ_pos _)) _

theorem sound (ok : safe t rs = true) : WellFounded (StepW rs) := by
  apply Subrelation.wf _ (measure fun w => (flow t 0 w).val).wf
  exact fun h => drop ok h (Nat.succ_pos _)
end Block

-- A lexicographic pair of additive machines, reading in opposite directions.
-- One symbol of padding on either end lets every step expose both neighbours.
namespace Dual
open Scoring Removal

structure Result where
  q : Nat
  val : Nat

def run (n : Nat) (t : Scorer) (q : Nat) : StrW → Result
  | .endW => ⟨q,0⟩
  | .sym a w =>
    let k := q*(n+1) + a%(n+1)
    let r := run n t (getN t.edges k % (t.states+1)) w
    ⟨r.q,getN t.costs k + r.val⟩

def last (w : StrW) (b : Nat) := appW w (.sym b .endW)
def pad (a b : Nat) (w : StrW) := StrW.sym a (last w b)

def check (n : Nat) (f g : Scorer) (l r : StrW) :=
  let u := flipW l
  let v := flipW r
  allN (fun a => allN (fun b =>
    allN (fun i =>
      let x := run n f i (pad a b l)
      let y := run n f i (pad a b r)
      x.q == y.q && (decide (y.val < x.val) || (x.val == y.val &&
        allN (fun j =>
          let s := run n g j (pad b a u)
          let t := run n g j (pad b a v)
          s.q == t.q && decide (t.val < s.val)) (g.states+1)))) (f.states+1))
    (n+1)) (n+1)

def safe (n : Nat) (f g : Scorer) : SystemR → Bool
  | .done => true
  | .add l r rest => check n f g l r && safe n f g rest

variable {n a b : Nat} {f g : Scorer} {l r : StrW} {rs : SystemR}

def Dom (n : Nat) (f g : Scorer) (l r : StrW) : Prop :=
  ∀ i j, i < f.states+1 → j < g.states+1 →
    let x := run n f i l
    let y := run n f i r
    let u := run n g j (flipW l)
    let v := run n g j (flipW r)
    x.q = y.q ∧ (y.val < x.val ∨ (x.val = y.val ∧ u.q = v.q ∧ v.val < u.val))

theorem snoc (n : Nat) (t : Scorer) (i : Nat) (w : StrW) (c : Nat) :
    run n t i (last w c) =
      let x := run n t i w
      let k := x.q*(n+1)+c%(n+1)
      Result.mk (getN t.edges k % (t.states+1)) (x.val + getN t.costs k) := by
  induction w generalizing i with
  | endW => simp [last,appW,run]
  | sym a w ih =>
    change run n t i (.sym a (last w c)) = _
    simp only [run, ih, Nat.add_assoc]

theorem flipLast (w : StrW) (c : Nat) : flipW (last w c) = .sym c (flipW w) := by
  simp [last,flipApp,flipW,appW]

theorem modPad (n : Nat) (t : Scorer) (i a b : Nat) (w : StrW) :
    run n t i (pad (a%(n+1)) (b%(n+1)) w) = run n t i (pad a b w) := by
  simp only [pad,run,snoc,Nat.mod_mod]

theorem localDrop (ok : safe n f g rs = true) (mem : HasRule rs l r) (a b : Nat) :
    Dom n f g (pad a b l) (pad a b r) := by
  have h : check n f g l r = true := by
    induction mem with
    | here => exact (Bool.and_eq_true _ _ |>.mp ok).1
    | later _ ih => exact ih (Bool.and_eq_true _ _ |>.mp ok).2
  intro i j hi hj
  unfold check at h
  have ta := selectN (k := a%(n+1)) h (Nat.mod_lt _ (Nat.succ_pos _))
  have tb := selectN (k := b%(n+1)) (n := n+1) ta (Nat.mod_lt _ (Nat.succ_pos _))
  have t := selectN (n := f.states+1) tb hi
  have fp (x : StrW) : flipW (pad a b x) = pad b a (flipW x) := by
    simp only [pad,flipW,last,flipApp,appW]
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,modPad] at t
  simp only [fp]
  refine ⟨t.1, t.2.imp_right ?_⟩
  intro u
  have v := selectN u.2 hj
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  exact ⟨u.1,v⟩

theorem left (h : Dom n f g l r) (c : Nat) : Dom n f g (.sym c l) (.sym c r) := by
  intro i j hi hj
  have t := h (getN f.edges (i*(n+1)+c%(n+1)) % (f.states+1)) j
    (Nat.mod_lt _ (Nat.succ_pos _)) hj
  change _ ∧ (_ ∨ (_ ∧ (run n g j (last (flipW l) c)).q =
    (run n g j (last (flipW r) c)).q ∧ (run n g j (last (flipW r) c)).val <
    (run n g j (last (flipW l) c)).val))
  dsimp only at t
  simp only [run,snoc]
  refine ⟨t.1, t.2.imp (Nat.add_lt_add_left · _) ?_⟩
  rintro ⟨e,q,v⟩
  simp only [e,q]
  exact ⟨trivial,trivial,Nat.add_lt_add_right v _⟩

theorem right (h : Dom n f g l r) (c : Nat) : Dom n f g (last l c) (last r c) := by
  intro i j hi hj
  have t := h i (getN g.edges (j*(n+1)+c%(n+1)) % (g.states+1)) hi
    (Nat.mod_lt _ (Nat.succ_pos _))
  dsimp only at t
  simp only [snoc,flipLast,run,t.1]
  refine ⟨trivial,t.2.imp (Nat.add_lt_add_right · _) ?_⟩
  rintro ⟨e,q,v⟩
  exact ⟨congrArg (· + _) e,q,Nat.add_lt_add_left v _⟩

theorem suffix (h : Dom n f g l r) (s : StrW) :
    Dom n f g (appW l s) (appW r s) := by
  induction s generalizing l r with
  | endW =>
    have e (x : StrW) : appW x .endW = x := by
      induction x with
      | endW => rfl
      | sym _ _ ih => simp only [appW,ih]
    rw [e,e]
    exact h
  | sym a s ih =>
    have t := ih (right h a)
    simp only [last,assoc,appW] at t
    exact t

theorem step (ok : safe n f g rs = true) (h : StepW rs r l) (a b : Nat) :
    Dom n f g (pad a b l) (pad a b r) := by
  induction h generalizing a b with
  | under _ ih => exact left (ih _ b) a
  | @root l r s mem =>
    cases s with
    | endW =>
      simpa only [pad,last,assoc,appW] using localDrop ok mem a b
    | sym c w =>
      have t := suffix (localDrop ok mem a c) (last w b)
      simp only [pad,last,assoc,appW] at t ⊢
      exact t

theorem sound (ok : safe n f g rs = true) : WellFounded (StepW rs) := by
  let rank := fun w => ((run n f 0 (pad 0 0 w)).val,(run n g 0 (flipW (pad 0 0 w))).val)
  apply Subrelation.wf _ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro u v h
  have t := step ok h 0 0 0 0 (Nat.succ_pos _) (Nat.succ_pos _)
  change Prod.Lex (· < ·) (· < ·) (rank u) (rank v)
  unfold rank
  rcases t.2 with lt | ⟨eq,_,lt⟩
  · exact Prod.Lex.left _ _ lt
  · rw [eq]
    exact Prod.Lex.right _ lt
end Dual

inductive PlanW where
  | dual (n : Nat) (f g : Scorer)
  | block (rev : Bool) (t : BlockTable)
  | arctic (t : StrW) (rest : PlanW)
  | state (rev : Bool) (t : Scorer)
  | cube (rev : Bool) (t : Three.Tables) (rest : PlanW)
  | graph (rev : Bool) (t : TableC)
  | finish
  | stage (rev : Bool) (t : TableC) (rest : PlanW)


-- Keep validation and the residual system together to avoid reinterpreting
-- each side twice on a successful matrix stage.
inductive Residue where
  | invalid
  | valid (rs : SystemR)

def Residue.cons (l r : StrW) : Residue → Residue
  | .invalid => .invalid
  | .valid tail => .valid (.add l r tail)

def reduceStage (t : TableC) : SystemR → Residue
  | .done => .valid .done
  | .add l r rs =>
    let x := wide t l
    let y := wide t r
    if x.a ≥ y.a && x.b ≥ y.b && x.u ≥ y.u && x.c ≥ y.c && x.d ≥ y.d && x.v ≥ y.v then
      if y.u < x.u then reduceStage t rs
      else (reduceStage t rs).cons l r
    else .invalid

theorem reduce_eq (t : TableC) (rs : SystemR) :
    reduceStage t rs = if weakAll t rs then .valid (keep t rs) else .invalid := by
  induction rs with
  | done => rfl
  | add l r rs ih =>
    simp only [reduceStage, weakAll, keep, ih, Bool.and_eq_true]
    split
    · rename_i ok
      simp only [ok, true_and]
      split <;> split <;> rfl
    · rename_i bad
      simp only [bad, false_and, ite_false]

def Three.reduceStage (t : Three.Tables) : SystemR → Residue
  | .done => .valid .done
  | .add l r rs =>
    let x := Three.wide t l
    let y := Three.wide t r
    if x.a ≥ y.a && x.b ≥ y.b && x.c ≥ y.c && x.u ≥ y.u && x.d ≥ y.d && x.e ≥ y.e && x.f ≥ y.f && x.v ≥ y.v && x.g ≥ y.g && x.h ≥ y.h && x.i ≥ y.i && x.w ≥ y.w then
      if y.u < x.u then Three.reduceStage t rs
      else (Three.reduceStage t rs).cons l r
    else .invalid

theorem Three.reduce_eq (t : Three.Tables) (rs : SystemR) :
    Three.reduceStage t rs = if Three.weakAll t rs then .valid (Three.keep t rs) else .invalid := by
  induction rs with
  | done => rfl
  | add l r rs ih =>
    simp only [Three.reduceStage, Three.weakAll, Three.keep, ih, Bool.and_eq_true]
    split
    · rename_i ok
      simp only [ok, true_and]
      split <;> split <;> rfl
    · rename_i bad
      simp only [bad, false_and, ite_false]

def replayW (rs : SystemR) : PlanW → Bool
  | .finish => match rs with
    | .done => true
    | .add .. => false
  | .stage rev t rest =>
    let sys := if rev then flipR rs else rs
    match reduceStage t sys with
    | .invalid => false
    | .valid tail => replayW tail rest

  | .arctic t rest => Arctic.valid t (flipR rs) && replayW (Arctic.keep (flipR rs)) rest
  | .cube rev t rest =>
    let sys := if rev then flipR rs else rs
    match Three.reduceStage t sys with
    | .invalid => false
    | .valid tail => replayW tail rest
  | .dual n f g => Dual.safe n f g rs
  | .block rev t => Block.safe t (if rev then flipR rs else rs)
  | .state rev t => Scoring.valid t (if rev then flipR rs else rs)
  | .graph rev t => accepts t true (if rev then flipR rs else rs)

namespace Removal
variable {rs : SystemR}
theorem sound {p : PlanW} (ok : replayW rs p = true) : WellFounded (StepW rs) := by
  induction p generalizing rs with
  | finish =>
    cases rs with
    | add => contradiction
    | done =>
      have noStep {u v} (s : StepW .done u v) : False := by
        induction s with
        | root mem => cases mem
        | under _ ih => exact ih
      exact ⟨fun _ => .intro _ fun _ s => False.elim (noStep s)⟩
  | stage rev t rest ih =>
    by_cases good : weakAll t (if rev then flipR rs else rs) = true
    · simp only [replayW, reduce_eq, good, ite_true] at ok
      have wf := liftStage good (ih ok)
      cases rev
      · exact wf
      · exact unflip wf
    · simp only [replayW, reduce_eq, good] at ok
      contradiction
  | arctic t rest ih =>
    simp only [replayW, Bool.and_eq_true] at ok
    exact unflip (Arctic.liftStage ok.1 (ih ok.2))
  | cube rev t rest ih =>
    by_cases good : Three.weakAll t (if rev then flipR rs else rs) = true
    · simp only [replayW, Three.reduce_eq, good, ite_true] at ok
      have wf := Three.liftStage good (ih ok)
      cases rev
      · exact wf
      · exact unflip wf
    · simp only [replayW, Three.reduce_eq, good] at ok
      contradiction
  | dual n f g => exact Dual.sound (n := n) (f := f) (g := g) ok
  | block rev t =>
    cases rev
    · exact Block.sound (t := t) ok
    · exact unflip (Block.sound (t := t) ok)
  | state rev t =>
    cases rev
    · exact Scoring.sound (t := t) ok
    · exact unflip (Scoring.sound (t := t) ok)
  | graph rev t =>
    cases rev
    · exact Sound.dependency (t := t) ok
    · exact unflip (Sound.dependency (t := t) ok)

end Removal

-- Nontermination has its own verdict. Each trace entry supplies a rule
-- and both contexts. A nonempty derivation must return to a superword.
inductive PathW where
  | done
  | take (p l r s : StrW) (rest : PathW)

structure LoopW where
  start : StrW
  left : StrW
  right : StrW
  path : PathW

namespace Loops

def same : StrW → StrW → Bool
  | .endW, .endW => true
  | .sym i w, .sym j v => i == j && same w v
  | _, _ => false

def member (l r : StrW) : SystemR → Bool
  | .done => false
  | .add a b rs => (same l a && same r b) || member l r rs

def traceOK (rs : SystemR) (start finish : StrW) : PathW → Bool
  | .done => same start finish
  | .take p l r s rest =>
    same start (appW p (appW l s)) && member l r rs &&
      traceOK rs (appW p (appW r s)) finish rest

def check (rs : SystemR) (cert : LoopW) : Bool :=
  match cert.path with
  | .done => false
  | .take .. => traceOK rs cert.start (appW cert.left (appW cert.start cert.right)) cert.path

variable {rs : SystemR} {x y : StrW}

theorem equal (h : same x y = true) : x = y := by
  induction x generalizing y with
  | endW => cases y <;> simp [same] at *
  | sym i w ih =>
    cases y with
    | endW => contradiction
    | sym j v =>
      simp only [same,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1, ih h.2]

theorem rule (h : member x y rs = true) : HasRule rs x y := by
  induction rs with
  | done => contradiction
  | add a b rs ih =>
    simp only [member,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨l,r⟩|rest
    · rw [equal l,equal r]; exact .here
    · exact .later (ih rest)

def wrap (p s w : StrW) := appW p (appW w s)

-- A validated suffix transports any predicate closed under descendants.
theorem transport (p s : StrW) (path : PathW)
    (h : traceOK rs x y path = true) (P : StrW → Prop)
    (closed : ∀ a b, P a → StepW rs b a → P b) (init : P (wrap p s x)) :
    P (wrap p s y) := by
  induction path generalizing x with
  | done => rw [← equal (show same x y = true from h)]; exact init
  | take u l r v path ih =>
    simp only [traceOK,Bool.and_eq_true] at h
    rw [equal h.1.1] at init
    apply ih h.2
    exact closed _ _ init (Removal.prefixStep p (Removal.suffixStep s
      (Removal.prefixStep u (.root (rule h.1.2)))))

inductive Down (rs : SystemR) : StrW → StrW → Prop where
  | refl : Down rs w w
  | more : StepW rs u v → Down rs w u → Down rs w v

theorem sound {cert : LoopW} (ok : check rs cert = true) : ¬WellFounded (StepW rs) := by
  rcases cert with ⟨start,left,right,path⟩
  cases path with
  | done => contradiction
  | take u l r v rest =>
    simp only [check,traceOK,Bool.and_eq_true] at ok
    intro wf
    let P := fun a => ∀ p s, a ≠ wrap p s start
    let Q := fun a => ∀ b, Down rs b a → P b
    have closed (a b : StrW) (ha : Q a) (step : StepW rs b a) : Q b :=
      fun c path => ha c (.more step path)
    have all (a : StrW) : Q a := by
      induction a using wf.induction with
      | h a ih =>
        intro b path
        cases path with
        | more step path => exact ih _ step _ path
        | refl =>
          intro p s eq
          subst a
          have first : StepW rs (wrap p s (wrap u v r)) (wrap p s start) := by
            rw [equal ok.1.1]
            exact Removal.prefixStep p (Removal.suffixStep s
              (Removal.prefixStep u (.root (rule ok.1.2))))
          have final := transport p s rest ok.2 Q closed (ih _ first)
          apply final _ .refl (appW p left) (appW right s)
          simp only [wrap, Removal.assoc]
    exact all (wrap .endW .endW start) _ .refl .endW .endW rfl
end Loops

set_option zempic.packTables true in
#zempic accepts searchC replayW Loops.check to "build/termination/FullCheck.hs" mode batch

def nums (s : String) : IO (List Nat) := do
  if s == "" then return []
  (s.splitOn ",").mapM fun n => do
    let some x := n.toNat? | throw (IO.userError "expected natural")
    return x

def readW (w : String) : IO StrW := do
  return (← nums w).foldr StrW.sym .endW

def readTable (tokens : List String) : IO TableC := do
  let mut t := TableC.empty
  for token in tokens.reverse do
    let [a,b,u,v,m,d] ← nums token | throw (IO.userError "bad coefficients")
    t := .entry ⟨a,b,u,v,m,d⟩ t
  return t

def readPlan (line : String) : IO PlanW := do
  let mut plan := PlanW.finish
  if line == "-" then return plan
  for stage in (line.splitOn ";").reverse do
    let flag :: tokens := stage.splitOn " " | throw (IO.userError "bad stage")
    if flag == "D" then
      let .finish := plan | throw (IO.userError "dual must be last")
      let [n,m,e,c,k,h,d] := tokens | throw (IO.userError "bad dual table")
      let [some (n+1),some (m+1),some (k+1)] := [n,m,k].map String.toNat?
        | throw (IO.userError "bad dimensions")
      plan := .dual n ⟨m,n,0,← readW e,← readW c,.endW⟩ ⟨k,n,0,← readW h,← readW d,.endW⟩
    else if flag == "U" || flag == "V" then
      let .finish := plan | throw (IO.userError "block must be last")
      let [m,n,e,c,f] := tokens | throw (IO.userError "bad block table")
      let [some (m+1),some (n+1)] := [m,n].map String.toNat?
        | throw (IO.userError "bad dimensions")
      plan := .block (flag == "V") ⟨m,n,← readW e,← readW c,← readW f⟩
    else if flag == "S" || flag == "T" then
      let .finish := plan | throw (IO.userError "score must be last")
      let [m,n,b,e,c,g] := tokens | throw (IO.userError "bad score")
      let [some (m+1),some (n+1),some (b+1)] := [m,n,b].map String.toNat?
        | throw (IO.userError "bad dimensions")
      plan := .state (flag == "T") ⟨m,n,b,← readW e,← readW c,← readW g⟩
    else if flag == "J" then
      let [token] := tokens | throw (IO.userError "bad arctic table")
      plan := .arctic (← readW token) plan
    else if flag == "C" || flag == "B" then
      let mut t := Three.Tables.empty
      for token in tokens.reverse do
        let [a,b,c,u,d,e,f,v,g,h,i,w] ← nums token | throw (IO.userError "bad 3D matrix")
        t := .entry ⟨a,b,c,u,d,e,f,v,g,h,i,w⟩ t
      plan := .cube (flag == "B") t plan
    else if flag == "G" || flag == "H" then
      let .finish := plan | throw (IO.userError "graph must be last")
      plan := .graph (flag == "H") (← readTable tokens)
    else
      unless flag == "F" || flag == "R" do throw (IO.userError "bad direction")
      plan := .stage (flag == "R") (← readTable tokens) plan
  return plan

def readLoop (line : String) : IO LoopW := do
  if line == "-" then return ⟨.endW,.endW,.endW,.done⟩
  let x::l::r::steps := line.splitOn ";" | throw (IO.userError "bad loop")
  let mut path := PathW.done
  for entry in steps.reverse do
    let [p,a,b,s] := entry.splitOn "/" | throw (IO.userError "bad trace")
    path := .take (← readW p) (← readW a) (← readW b) (← readW s) path
  return ⟨← readW x, ← readW l, ← readW r, path⟩

-- Throughput mode keeps the same pure roots. Parse all inputs before
-- timing, then include task creation, evaluation and joining in wall time.
private def runBatch (jobs : Array (SystemR × PlanW × LoopW)) (batch : Candidates)
    (method : String) (grain : Nat) : IO Unit := do
  if grain == 0 then throw (IO.userError "expected positive grain")
  let start ← IO.monoNanosNow
  let mut tasks := #[]
  for j in [:(jobs.size+grain-1)/grain] do
    let i := j * grain
    let task ← IO.asTask do
      let mut answers := #[]
      for (rs, plan, cert) in jobs[i:min jobs.size (i+grain)] do
        let n := if method == "plan" then (if replayW rs plan then 1 else 0)
                 else if method == "loop" then (if Loops.check rs cert then 1 else 0)
                 else searchC rs (method == "dp") batch
        answers := answers.push n
      return answers
    tasks := tasks.push task
  let mut out := #[]
  for task in tasks do
    out := out.push (← IO.ofExcept task.get)
  let stop ← IO.monoNanosNow
  IO.println (stop-start)
  for chunk in out do
    for n in chunk do IO.println n

def main (args : List String) : IO Unit := do
  let [file, coeffs, method] := args.take 3 | throw (IO.userError "systems candidates method")
  let grain ← match args.drop 3 with
    | [] => pure none
    | [n] => pure (some (n.toNat?.getD 0))
    | _ => throw (IO.userError "expected an optional batch grain")
  let mut jobs := #[]
  let rows ← IO.FS.lines coeffs
  let systems ← IO.FS.lines file
  let mut batch := Candidates.stop
  if method == "plan" || method == "loop" then
    unless rows.size == systems.size do throw (IO.userError "expected one plan per system")
  else
    for line in rows.reverse do
      batch := .more (← readTable (line.splitOn " ")) batch
  for line in systems, i in [:systems.size] do
    let mut rs := SystemR.done
    for token in (line.splitOn " ").reverse do
      let [l,r] := token.splitOn ">" | throw (IO.userError "bad rule")
      rs := .add (← readW l) (← readW r) rs
    let dp := method == "dp"
    let plan ← if method == "plan" then readPlan rows[i]! else pure PlanW.finish
    let loopCert ← readLoop (if method == "loop" then rows[i]! else "-")
    if grain.isSome then
      jobs := jobs.push (rs,plan,loopCert)
      continue
    let start ← IO.monoNanosNow
    let result := if method == "plan" then (if replayW rs plan then 1 else 0)
                  else if method == "loop" then (if Loops.check rs loopCert then 1 else 0)
                  else searchC rs dp batch
    let stop ← IO.monoNanosNow
    IO.println s!"{result} {stop-start}"
  if let some g := grain then runBatch jobs batch method g
