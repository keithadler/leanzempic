import SatBench

abbrev Clause := List Lit
def key (l : Lit) := l.v * 2 + if l.b then 1 else 0
def neg (l : Lit) : Lit := ⟨l.v,!l.b⟩
def same (a b : Lit) := a.v == b.v && a.b == b.b

def unique (c : Clause) := c.foldr (fun l acc =>
  if acc.any (same l) then acc else l :: acc) ([] : Clause)

structure Step where
  left : Nat
  right : Nat
  pivot : Lit

def resolve (a b : Clause) (p : Lit) :=
  let left := a.filter fun l => !same l p
  left ++ (b.filter fun l => !same l (neg p) && !left.any (same l))

def lookup (db : Array Clause) (i : Nat) : Clause :=
  if i < db.size then db[i]! else [⟨0,true⟩,⟨0,false⟩]

-- Keep the growing proof table in a state record so the generated
-- recursive call can pass the new version without sharing every prefix.
structure ReplayTable where
  db : Array Clause
  last : Nat

def replaySteps (t : ReplayTable) : List Step → Bool
  | [] => (lookup t.db t.last).isEmpty
  | s :: ss =>
    let c := resolve (lookup t.db s.left) (lookup t.db s.right) s.pivot
    replaySteps ⟨t.db.push c,t.last⟩ ss

def replay (db : Array Clause) (ss : List Step) (i : Nat) :=
  replaySteps ⟨db,i⟩ ss

def value (a : Array Nat) (v : Nat) := if v < a.size then a[v]! == 2*v+1 else false

def validate (f : CNF) (a : Array Nat) (steps : List Step) (last : Nat) (sat : Bool) :=
  if sat then
    if f.all (fun c => c.any fun l => value a l.v == l.b) then 1 else 0
  else if replay f.toArray steps.reverse last then 2 else 0

-- An implication records the literal assigned and its zero-based reason.
-- Root implications are permanent. Learned clauses carry a propagation
-- trace ordered from the UIP towards the original conflict.
abbrev Imp := Lit × Nat
inductive Evidence where
  | root (x : Lit) (reason : Nat)
  | learn (c : Clause) (chain : List Imp) (conflict : Nat)

structure CheckDB where
  db : Array Clause
  marks : Array Nat

def flagged (m : Array Nat) (stamp : Nat) (l : Lit) :=
  let v := m[key l]?.getD 0
  v == 1 || v == stamp

@[inline] def setFlag (m : Array Nat) (stamp : Nat) (l : Lit) :=
  if key l < m.size then m.set! (key l) stamp else m

def implied (t : CheckDB) (stamp : Nat) (x : Lit) (i : Nat) :=
  (lookup t.db i).all fun l => same x l || flagged t.marks stamp l

def propagateProof (t : CheckDB) (stamp : Nat) : List Imp → Option CheckDB
  | [] => some t
  | (x,i)::hs =>
    if implied t stamp x i then
      propagateProof {t with marks := setFlag t.marks stamp (neg x)} stamp hs
    else none

def assumptions (t : CheckDB) (stamp : Nat) : Clause → CheckDB
  | [] => t
  | l :: ls => assumptions {t with marks := setFlag t.marks stamp l} stamp ls

def checkLog (t : CheckDB) : List Evidence → Bool
  | [] => false
  | .root x i :: rs =>
    implied t 1 x i && checkLog {t with marks := setFlag t.marks 1 (neg x)} rs
  | .learn c hs i :: rs =>
    let stamp := t.db.size + 2
    match propagateProof (assumptions t stamp c) stamp hs with
    | none => false
    | some u =>
      (lookup u.db i).all (flagged u.marks stamp) &&
        (c.isEmpty || checkLog {u with db := u.db.push c} rs)

def refute (f : CNF) (size : Nat) (log : List Evidence) :=
  if checkLog ⟨f.toArray,Array.replicate size 0⟩ log.reverse then 2 else 0

structure Entry where
  lit : Lit
  level : Nat
  why : Nat -- one-based proof index, zero for decisions

structure Heuristic where
  fast : Nat
  slow : Nat
  age : Nat

def updateH (h : Heuristic) (lbd : Nat) : Heuristic :=
  let q := lbd*256
  let fast := if h.fast == 0 then q else (7*h.fast+q)/8
  let slow := if h.slow == 0 then q else (63*h.slow+q)/64
  ⟨fast,slow,h.age+1⟩

def restartDue (h : Heuristic) := h.age >= 32 && (h.fast*10 > h.slow*11 || h.age >= 256)

-- Indexed max-heap. Position zero means absent. Remove assigned
-- variables lazily and put them back when the trail is unwound.
structure Activity where
  scores : Array Nat
  heap : Array Nat
  pos : Array Nat
  inc : Nat

def swapHeap (h : Activity) (i j : Nat) :=
  let u := h.heap[i]!
  let v := h.heap[j]!
  let heap := (h.heap.set! i v).set! j u
  let pos := (h.pos.set! u j).set! v i
  {h with heap, pos}

def liftScore (h : Activity) (i : Nat) : Nat → Activity
  | 0 => h
  | k+1 =>
    let j := i/2
    if i <= 1 || h.scores[h.heap[j]!]! >= h.scores[h.heap[i]!]! then h
    else liftScore (swapHeap h i j) j k

def sinkScore (h : Activity) (i : Nat) : Nat → Activity
  | 0 => h
  | k+1 =>
    let j := 2*i
    if j >= h.heap.size then h else
    let j := if j+1 < h.heap.size && h.scores[h.heap[j+1]!]! > h.scores[h.heap[j]!]! then j+1 else j
    if h.scores[h.heap[j]!]! <= h.scores[h.heap[i]!]! then h
    else sinkScore (swapHeap h i j) j k

def queueVar (h : Activity) (v : Nat) :=
  if h.pos[v]! != 0 then h else
  let i := h.heap.size
  liftScore {h with heap := h.heap.push v, pos := h.pos.set! v i} i 64

def bumpVars (h : Activity) : Clause → Activity
  | [] => h
  | l::ls =>
    let j := h.pos[l.v]!
    let u := {h with scores := h.scores.set! l.v (h.scores[l.v]! + h.inc)}
    bumpVars (if j == 0 then u else liftScore u j 64) ls

def shrinkScores (h : Activity) : Nat → Activity
  | 0 => h
  | k+1 => shrinkScores {h with scores := h.scores.set! k (h.scores[k]! / 1048576)} k

def decay (h : Activity) :=
  let n := h.inc * 100 / 95
  if n > 1099511627776 then shrinkScores {h with inc := n / 1048576} h.scores.size
  else {h with inc := n}

def freeTop (vals : Array Nat) (h : Activity) : Nat → Activity
  | 0 => h
  | k+1 =>
    if h.heap.size <= 1 || vals[h.heap[1]!]! == 0 then h
    else
      let v := h.heap[1]!
      let u := swapHeap h 1 (h.heap.size-1)
      let w := sinkScore {u with heap := u.heap.pop, pos := u.pos.set! v 0} 1 64
      freeTop vals w k

def seedHeap (h : Activity) : CNF → Activity
  | [] => h
  | c::cs => seedHeap (c.foldl (fun a l => queueVar a l.v) h) cs

def newActivity (n : Nat) : Activity :=
  ⟨Array.replicate (n+5) 0,#[0],Array.replicate (n+6) 0,1048576⟩

structure StateC where
  db : Array Clause
  watch : Array (List Nat)
  vals : Array Nat
  trail : List Entry
  pending : Clause
  depth : Nat
  conflict : Nat
  proofLog : List Evidence
  levels : Array Nat
  heur : Heuristic
  phases : Array Nat
  cursor : CNF
  recent : List Nat
  older : List Nat
  ticks : Nat
  seen : Array Nat
  binary : Array (List Imp)
  activity : Activity
  reasons : Array Nat

def addWatch (s : StateC) (l : Lit) (i : Nat) :=
  {s with watch := s.watch.set! (key l) (i :: s.watch[key l]!)}

def assignC (s : StateC) (l : Lit) (why : Nat) : StateC :=
  if s.conflict != 0 || s.vals[l.v]! == key l then s
  else if s.vals[l.v]! != 0 then {s with conflict := why}
  else {s with vals := s.vals.set! l.v (key l), pending := neg l :: s.pending,
               levels := s.levels.set! l.v s.depth,
               reasons := s.reasons.set! l.v why,
               trail := ⟨l,s.depth,why⟩ :: s.trail,
               proofLog := if s.depth == 0 then .root l (why-1) :: s.proofLog else s.proofLog}

def addBinary (s : StateC) (x y : Lit) (i : Nat) :=
  {s with binary := s.binary.set! (key x) ((y,i+1) :: s.binary[key x]!)}

def visitBinary (s : StateC) : List Imp → StateC
  | [] => s
  | (l,i)::is =>
    if s.vals[l.v]! == key l then visitBinary s is
    else if s.vals[l.v]! != 0 then {s with conflict := i}
    else visitBinary (assignC s l i) is

def attach (s : StateC) (i : Nat) (c : Clause) : StateC :=
  match c with
  | [] => {s with conflict := i+1}
  | [a] => assignC s a (i+1)
  | [a,b] => addBinary (addBinary s a b i) b a i
  | a :: b :: _ => addWatch (addWatch s a i) b i

def initC (s : StateC) : CNF → StateC
  | [] => s
  | c :: cs =>
    let u := unique c
    initC (attach {s with db := s.db.push u} s.db.size u) cs

-- Drain the bucket of a newly false literal. Preserve the unvisited suffix on conflict.
def visit (x : Lit) (s : StateC) : List Nat → StateC
  | [] => s
  | i :: ids =>
    if s.conflict != 0 then
      {s with watch := s.watch.set! (key x) ((i::ids) ++ s.watch[key x]!)}
    else match s.db[i]! with
    | a :: b :: rest =>
      let y := if same x a then b else a
      if s.vals[y.v]! == key y then visit x (addWatch s x i) ids
      else match rest.find? (fun z => s.vals[z.v]! != key (neg z)) with
      | none => visit x (assignC (addWatch s x i) y (i+1)) ids
      | some z =>
        let c := y :: z :: x :: rest.filter (fun t => !same t z)
        visit x (addWatch {s with db := s.db.set! i c} z i) ids
    | _ => visit x s ids

-- Mark only the variables touched in this conflict. Lower-level literals
-- enter the learned clause immediately, keeping the jump target first.
structure Cut where
  marks : Array Nat
  stamp : Nat
  active : Nat
  lower : List Entry
  chain : List Imp

def insertLower (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x::xs => if x.level >= e.level then x::e::xs else e::x::xs

def markClause (levels : Array Nat) (d skip : Nat) (a : Cut) : Clause → Cut
  | [] => a
  | l :: ls =>
    let k := levels[l.v]!
    if l.v == skip || k == 0 || a.marks[l.v]! == a.stamp then markClause levels d skip a ls
    else
      let b := {a with marks := a.marks.set! l.v a.stamp}
      if k == d then markClause levels d skip {b with active := a.active+1} ls
      else markClause levels d skip {b with lower := insertLower ⟨neg l,k,0⟩ a.lower} ls

def traceCut (s : StateC) (a : Cut) : List Entry → Cut
  | [] => a
  | e :: es =>
    if a.active == 0 then a
    else if a.marks[e.lit.v]! != a.stamp then traceCut s a es
    else if a.active == 1 || e.why == 0 then {a with lower := e :: a.lower}
    else
      let j := e.why-1
      let b := {a with active := a.active-1, chain := (e.lit,j) :: a.chain}
      traceCut s (markClause s.levels s.depth e.lit.v b s.db[j]!) es

-- A reason supported solely by retained lower-level assumptions
-- lets replay derive the assignment instead of assuming it. Clear its
-- mark before testing further removals. Replay in reverse removal order.
def minimizeCut (s : StateC) (a : Cut) (kept : List Entry) : List Entry → Cut
  | [] => {a with lower := kept}
  | e :: es =>
    let i := s.reasons[e.lit.v]!
    if i != 0 && s.db[i-1]!.all (fun l =>
        l.v == e.lit.v || s.levels[l.v]! == 0 ||
          (s.levels[l.v]! < s.depth && a.marks[l.v]! == a.stamp)) then
      let b := {a with marks := a.marks.set! e.lit.v 0,
                       chain := (e.lit,i-1) :: a.chain}
      minimizeCut s b kept es
    else minimizeCut s a (insertLower e kept) es

def reduceCut (s : StateC) (a : Cut) :=
  match a.lower with
  | [] => a
  | e :: es =>
    let b := minimizeCut s a [] es
    {b with lower := e :: b.lower}

def findCut (s : StateC) (i : Nat) :=
  let a : Cut := ⟨s.seen,s.db.size+1,0,[],[]⟩
  let b := traceCut s (markClause s.levels s.depth 0 a s.db[i]!) s.trail
  let b := reduceCut s b
  let c := b.lower.map fun r => neg r.lit
  let t := {s with proofLog := Evidence.learn c b.chain i :: s.proofLog, seen := b.marks}
  (t,s.db.size,b.lower)

def undoC (d : Nat) (s : StateC) : List Entry → StateC
  | [] => {s with trail := []}
  | e :: es =>
    if e.level ≤ d then {s with trail := e::es}
    else
      let saved := s.phases.set! e.lit.v (key e.lit)
      undoC d {s with vals := s.vals.set! e.lit.v 0, phases := saved, activity := queueVar s.activity e.lit.v} es

-- Between backjumps a satisfied clause stays satisfied. Keep the
-- current clause in the suffix in case its chosen phase is negative.
def choose (a : Array Nat) : CNF → Option (Lit × CNF)
  | [] => none
  | c :: cs =>
    if c.any (fun l => a[l.v]! == key l) then choose a cs
    else match c.find? (fun l => a[l.v]! == 0) with
    | none => none
    | some l => some (l,c :: cs)

def branchC (s : StateC) : Option (Lit × CNF) :=
  match choose s.vals s.cursor with
  | none => none
  | some (l,cs) =>
    let v := s.phases[l.v]!
    some ((if v == 0 then l else Lit.mk l.v (v == 2*l.v+1)),cs)

-- Proof indices are permanent. Detach retired clauses and release their
-- literals, keeping the propagation log intact for independent replay.
def retire (s : StateC) (i : Nat) : StateC :=
  if s.db[i]!.any (fun l => s.vals[l.v]! == key l && s.reasons[l.v]! == i+1) then s
  else match s.db[i]! with
    | a :: b :: _ =>
      let w := s.watch.set! (key a) (s.watch[key a]!.filter (· != i))
      let w := w.set! (key b) (w[key b]!.filter (· != i))
      {s with db := s.db.set! i [], watch := w}
    | _ => s

def maintain (s : StateC) (i oldSize lbd : Nat) :=
  let recent := if i >= oldSize && lbd > 3 then i :: s.recent else s.recent
  if s.ticks < 511 then {s with recent, ticks := s.ticks+1}
  else
    let t := s.older.foldl retire s
    let locked := s.older.filter (fun j => !t.db[j]!.isEmpty)
    {t with recent := [], older := recent ++ locked, ticks := 0}

-- Bump resolved variables as well as the final learned clause.
def bumpSet (t : StateC) (c : Clause) : Clause :=
  match t.proofLog with
  | .learn _ hs _ :: _ => c ++ (hs.take 32).map (fun p => neg p.1)
  | _ => c

def recover (t : StateC) (i oldSize : Nat) (e : Entry) (es : List Entry) :=
  let d := match es with | [] => 0 | h :: _ => h.level
  let learned := (e :: es).map fun r => neg r.lit
  let lbd := ((e :: es).foldl (fun ls r =>
    if ls.contains r.level then ls else r.level :: ls) ([] : List Nat)).length
  let h := updateH t.heur lbd
  let a := decay (bumpVars t.activity (bumpSet t learned))
  let restart := d != 0 && restartDue h
  let target := if restart then 0 else d
  let nextH := if restart then {h with fast := h.slow, age := 0} else h
  let u := undoC target {t with depth := target, pending := [], conflict := 0, heur := nextH, activity := a} t.trail
  let v := {u with db := u.db.push learned}
  let w := if i < oldSize then u else attach v i learned
  -- With a restart both watched literals become free.
  maintain (if restart then w else assignC w (neg e.lit) (i+1)) i oldSize lbd

-- Bounded Davis-Putnam elimination. A bucket holds clause IDs. Stale
-- occurrences are filtered on access, keeping all proof IDs stable.
abbrev Extension := List (Lit × CNF)
structure Elim where
  db : Array Clause
  occ : Array (List Nat)
  dead : Array Bool
  log : List Evidence
  ext : Extension

def indexLits (t : Elim) (i : Nat) : Clause → Elim
  | [] => t
  | x::xs => indexLits {t with occ := t.occ.set! (key x) (i::t.occ[key x]!)} i xs

def addRow (t : Elim) (c : Clause) :=
  let i := t.db.size
  indexLits {t with db := t.db.push c, dead := t.dead.push false} i c

def buildIndex (t : Elim) : CNF → Elim
  | [] => t
  | c::cs =>
    let u := unique c
    let taut := u.any fun x => u.any (same (neg x))
    let q := if taut then {t with db := t.db.push [], dead := t.dead.push true} else addRow t u
    buildIndex q cs

def liveIds (t : Elim) (x : Lit) := t.occ[key x]!.filter fun i => !t.dead[i]!

def dropRows (t : Elim) : List Nat → Elim
  | [] => t
  | i::is => dropRows {t with dead := t.dead.set! i true, db := t.db.set! i []} is

abbrev PairRow := Clause × Nat × Nat
def crossRows (db : Array Clause) (x : Lit) (pos negs : List Nat) : List PairRow :=
  pos.flatMap fun i =>
    let a := db[i]!.filter fun l => l.v != x.v
    negs.filterMap fun j =>
      let b := db[j]!.filter fun l => l.v != x.v
      if a.any (fun l => b.any (same (neg l))) then none
      else some (a ++ b.filter (fun l => !a.any (same l)),i,j)

def addPairs (t : Elim) (x : Lit) : List PairRow → Elim
  | [] => t
  | (c,i,j)::rs =>
    let u := addRow {t with log := .learn c [(x,i)] j :: t.log} c
    addPairs u x rs

-- Remove unit assignments by resolving only against the unit clause.
def forceVar (t : Elim) (x : Lit) (i : Nat) (ps ns : List Nat) : Elim :=
  let rows := crossRows t.db x [i] ns
  let u := dropRows (dropRows {t with ext := (neg x,[]) :: t.ext} ps) ns
  addPairs u x rows

def eliminate (t : Elim) (v cap : Nat) : Elim :=
  let x := Lit.mk v true
  let ps := liveIds t x
  let ns := liveIds t (neg x)
  let p := ps.length
  let n := ns.length
  if p+n == 0 then t else
  match ps.find? (fun i => t.db[i]!.length == 1) with
  | some i => forceVar t x i ps ns
  | none =>
  match ns.find? (fun i => t.db[i]!.length == 1) with
  | some i => forceVar t (neg x) i ns ps
  | none =>
  if p*n > cap then t else
  let rows := crossRows t.db x ps ns
  if rows.length > p+n || rows.any (fun r => r.1.length > 12) then t else
  let (sign,ids) := if p <= n then (x,ps) else (neg x,ns)
  let save := ids.map fun i => t.db[i]!
  let u := dropRows (dropRows {t with ext := (sign,save)::t.ext} ps) ns
  addPairs u x rows

def elimPass (t : Elim) (cap : Nat) : Nat → Elim
  | 0 => t
  | v+1 => elimPass (eliminate t (v+1) cap) cap v

def rebuildModel (s : StateC) : Extension → Array Nat
  | [] => s.vals
  | (x,cs)::es =>
    let vals := s.vals
    let need := cs.any fun c => c.all fun l => l.v == x.v || value vals l.v != l.b
    rebuildModel {s with vals := vals.set! x.v (key (if need then x else neg x))} es

def installRows (s : StateC) (dead : Array Bool) : Nat → StateC
  | 0 => s
  | i+1 =>
    if dead[i]! then installRows s dead i
    else
      let c := s.db[i]!
      installRows (attach {s with cursor := c :: s.cursor} i c) dead i

def cdLoop (f base : CNF) (ext : Extension) (s : StateC) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if s.conflict != 0 then
      let (t,i,ds) := findCut s (s.conflict-1)
      match ds with
      | [] => refute f t.watch.size t.proofLog
      | e :: es => cdLoop f base ext (recover {t with cursor := base} i s.db.size e es) n
    else match s.pending with
    | x :: xs =>
      let u := visitBinary {s with pending := xs} s.binary[key x]!
      let ids := u.watch[key x]!
      let t := if u.conflict != 0 || ids.isEmpty then u
        else visit x {u with watch := u.watch.set! (key x) []} ids
      cdLoop f base ext t n
    | [] =>
      let a := freeTop s.vals s.activity s.activity.heap.size
      let t := {s with activity := a}
      if a.heap.size > 1 then
        let v := a.heap[1]!
        let l := Lit.mk v (s.phases[v]! == 2*v+1)
        cdLoop f base ext (assignC {t with depth := t.depth+1} l 0) n
      else match branchC t with
      | none => validate f (rebuildModel s ext) [] 0 true
      | some pair => cdLoop f base ext (assignC {t with depth := t.depth+1, cursor := pair.2} pair.1 0) n

-- A triple represents a disjunction in the occurrence index, an AND
-- definition in the gate table, or an equivalence in the alias table.
structure Tri where
  x : Lit
  y : Lit
  z : Lit

abbrev Buckets := Array (List Tri)

def fetch (t : Buckets) (i : Nat) := if i < t.size then t[i]! else []
def putT (t : Buckets) (i : Nat) (g : Tri) :=
  if i < t.size then t.set! i (g :: t[i]!) else t

def rotateIn (t : Buckets) (x y z : Lit) := putT t (key x) ⟨x,y,z⟩
def addFacts (t : Buckets) : Clause → Buckets
  | [x,y] => rotateIn (rotateIn t x y y) y x x
  | [x,y,z] => rotateIn (rotateIn (rotateIn t x y z) y z x) z x y
  | _ => t

def hasFact (t : Buckets) (x y z : Lit) :=
  (fetch t (key x)).any fun g => same g.x x && same g.y y && same g.z z

-- Clause x ∨ y ∨ z together with ¬x ∨ ¬y and ¬x ∨ ¬z
-- defines the signed literal x as (¬y ∧ ¬z).
def defines (t : Buckets) (g : Tri) :=
  hasFact t g.x g.y g.z &&
  hasFact t (neg g.x) (neg g.y) (neg g.y) &&
  hasFact t (neg g.x) (neg g.z) (neg g.z)

def inputsFor (t : Buckets) (defs : Buckets) (x y z : Lit) :=
  let g := Tri.mk x y z
  if defines t g then putT defs x.v g else defs

def definitions (t defs : Buckets) : Clause → Buckets
  | [x,y,z] => inputsFor t (inputsFor t (inputsFor t defs x y z) y z x) z x y
  | _ => defs

-- Postorder only guides search. Cycles and duplicate definitions cannot
-- establish equivalence without passing the checked gate rule below.
def schedule (defs : Buckets) (seen : Array Bool) (work : List (Nat × Bool))
    (out : List Tri) : Nat → List Tri
  | 0 => out.reverse
  | k+1 =>
    match work with
    | [] => out.reverse
    | (v,done) :: rest =>
      match fetch defs v with
      | [] => schedule defs seen rest out k
      | g :: _ =>
        if done then schedule defs seen rest (g :: out) k
        else if seen[v]! then schedule defs seen rest out k
        else schedule defs (seen.set! v true)
          ((g.y.v,false) :: (g.z.v,false) :: (v,true) :: rest) out k

def roots : CNF → List (Nat × Bool) → List (Nat × Bool)
  | [], acc => acc
  | c :: cs, acc => roots cs (c.foldl (fun a l => (l.v,false) :: a) acc)

def reprL (r : Buckets) (x : Lit) :=
  match (fetch r (key x)).find? (fun p => same p.x x) with
  | none => x
  | some p => p.y

structure Gates where
  aliases : Buckets
  gates : Buckets

def inputsMatch (y z : Lit) (q : Tri) :=
  (same q.y y && same q.z z) || (same q.y z && same q.z y)

def mergeGate (t : Buckets) (s : Gates) (g : Tri) : Gates :=
  if defines t g then
    let y := reprL s.aliases (neg g.y)
    let z := reprL s.aliases (neg g.z)
    let slot := ((key y + key z)*31 + key y * key z) % s.gates.size
    match (fetch s.gates slot).find? (inputsMatch y z) with
    | none => ⟨s.aliases, putT s.gates slot ⟨g.x,y,z⟩⟩
    | some q =>
      let r := putT s.aliases (key g.x) ⟨g.x,q.x,q.x⟩
      ⟨putT r (key (neg g.x)) ⟨neg g.x,neg q.x,neg q.x⟩,s.gates⟩
  else s

-- Two clauses force contradictory values if x is true.
def blockedL (t r : Buckets) (x : Lit) :=
  (fetch t (key (neg x))).any fun g =>
    same g.x (neg x) && same (reprL r g.y) (reprL r g.z) &&
    (hasFact t (neg x) (neg g.y) (neg g.z) || hasFact t (neg x) (neg g.z) (neg g.y))

def gateCheck (n : Nat) (f : CNF) :=
  let empty : Buckets := Array.replicate (2*n+2) []
  let t := f.foldl addFacts empty
  let defs := f.foldl (definitions t) empty
  let work := roots f []
  let order := schedule defs (Array.replicate (2*n+2) false) work [] (work.length+3*n+4)
  let s := order.foldl (mergeGate t) (Gates.mk empty empty)
  f.any fun c => c.all (blockedL t s.aliases)

def circuitShape (f : CNF) :=
  f.all (fun c => c.length >= 2) && f.any (fun c => c.length > 3) &&
    (f.filter (fun c => c.length > 3)).length == 1

-- A binary clause ¬x ∨ ¬y certifies that x and y cannot both be true.
-- Group literal occurrences, including duplicates, never just variable IDs.
def placeLit (t : Buckets) (x : Lit) : CNF → CNF
  | [] => [[x]]
  | g :: gs =>
    if g.all (fun y => hasFact t (neg x) (neg y) (neg y)) then (x :: g) :: gs
    else g :: placeLit t x gs

def packClause (t : Buckets) (gs : CNF) (c : Clause) :=
  c.foldl (fun acc l => placeLit t l acc) gs

-- In packing instances a small subset of demands can already be
-- impossible. A greedy clique proposes indices. Only the final packing
-- inequality on the original clauses can certify a contradiction.
def ownerIndex (owners : Array Nat) (i : Nat) : CNF → Array Nat
  | [] => owners
  | c::cs =>
    let a := c.foldl (fun acc l => acc.set! (key l) i) owners
    ownerIndex a (i+1) cs

def growClique (t : Buckets) (x : Lit) :=
  (fetch t (key (neg x))).foldl (fun g r =>
    let y := neg r.y
    if g.all (fun l => hasFact t (neg l) r.y r.y) then y::g else g) [x]

def localPacking (n : Nat) (t : Buckets) (cs : CNF) :=
  let owners := ownerIndex (Array.replicate (2*n+2) 0) 0 cs
  let a := cs.toArray
  cs.any fun c => c.any fun x =>
    let clique := growClique t x
    if clique.length <= c.length then false else
    let rows := clique.map (fun l => lookup a owners[key l]!)
    decide ((rows.foldl (packClause t) []).length < rows.length)

def countCheck (n : Nat) (f : CNF) :=
  let demands := f.filter (fun c => c.length > 2)
  -- Limit quadratic grouping work. Skipping the check leaves CDCL intact.
  let volume := demands.foldl (fun k c => k+c.length) 0
  if demands.length > 1 && volume <= 1024 then
    let t := f.foldl addFacts (Array.replicate (2*n+2) [])
    decide ((demands.foldl (packClause t) []).length < demands.length)
  else if volume <= n && volume > 1024 && f.all (fun c => c.length >= 2) then
    localPacking n (f.foldl addFacts (Array.replicate (2*n+2) [])) demands
  else false

-- Identically sized initial tables may share one persistent backing
-- store. Keep independent, simultaneously updated tables disjoint.
def cdSolve (n : Nat) (f : CNF) :=
  let s : StateC := ⟨#[],Array.replicate (2*n+2) [],Array.replicate (n+1) 0,[],[],0,0,[],
    Array.replicate (n+2) 0,⟨0,0,0⟩,Array.replicate (n+3) 0,f,[],[],0,Array.replicate (n+4) 0,Array.replicate (2*n+3) [],newActivity n,Array.replicate (n+7) 0⟩
  if circuitShape f && gateCheck n f then 2
  else if countCheck n f then 2
  else if f.any (fun c => c.length == 1) then
    let t := buildIndex ⟨#[],Array.replicate (2*n+4) [],Array.mkEmpty 32,[],[]⟩ f
    let t := elimPass (elimPass (elimPass t 2 n) 6 n) 12 n
    let t := elimPass (elimPass t 16 n) 16 n
    let u := installRows {s with db := t.db, proofLog := t.log, cursor := []} t.dead t.db.size
    cdLoop f u.cursor t.ext {u with activity := seedHeap u.activity u.cursor} 100000000
  else cdLoop f f [] (initC {s with activity := seedHeap s.activity f} f) 100000000

#zempic cdSolve to "build/sat/Search.hs"

-- Canonical DIMACS, one zero-terminated clause per line.
def main (args : List String) : IO Unit := do
  let lines := (← IO.FS.lines args.head!).toList
  let n := ((lines.head!.splitOn " ")[2]!).toNat!
  let f := lines.tail!.map fun s => ((s.splitOn " ").dropLast).map fun w =>
    let i := w.toInt!
    Lit.mk i.natAbs (i > 0)
  IO.println (match cdSolve n f with | 1 => "SAT" | 2 => "UNSAT" | _ => "UNKNOWN")
