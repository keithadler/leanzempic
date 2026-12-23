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

structure Entry where
  lit : Lit
  level : Nat
  why : Nat -- one-based proof index, zero for decisions

-- Scores are kept only for variables with positive activity.
structure Heuristic where
  scores : List (Lit × Nat)
  fast : Nat
  slow : Nat
  age : Nat

-- Uniform decay preserves the order. Only bumped variables need reinsertion.
def rankScore (p : Lit × Nat) : List (Lit × Nat) → List (Lit × Nat)
  | [] => [p]
  | x :: xs => if p.2 >= x.2 then p :: x :: xs else x :: rankScore p xs

def mergeRank (xs ys : List (Lit × Nat)) : Nat → List (Lit × Nat)
  | 0 => xs ++ ys
  | n+1 =>
    match xs,ys with
    | [],_ => ys
    | _,[] => xs
    | x :: xt,y :: yt =>
      if x.2 > y.2 then x :: mergeRank xt ys n else y :: mergeRank xs yt n

-- Rebuild the ranked prefix in one pass over the old activity list.
-- Newly bumped variables are a small subset. Keep ties in reverse
-- learned-clause order as in successive front insertions.
def rankedUpdate (n : Nat) (old : List (Lit × Nat)) (c : Clause) :=
  let index := c.foldl (fun (a : Array Bool) l => a.set! l.v true)
    (Array.replicate n false)
  let vals := old.foldl (fun (a : Array Nat) p => a.set! p.1.v (p.2*95/100))
    (Array.replicate n 0)
  let keep := old.filterMap fun (l,_) =>
    if index[l.v]! || vals[l.v]! == 0 then none else some (l,vals[l.v]!)
  let added := c.foldl (fun xs l => rankScore (l,vals[l.v]!+1024) xs) []
  mergeRank keep added (old.length + c.length)

def updateH (h : Heuristic) (c : Clause) (lbd : Nat) (n : Nat) : Heuristic :=
  let scores := rankedUpdate n h.scores c
  let q := lbd*256
  let fast := if h.fast == 0 then q else (7*h.fast+q)/8
  let slow := if h.slow == 0 then q else (63*h.slow+q)/64
  ⟨scores,fast,slow,h.age+1⟩

def restartDue (h : Heuristic) := h.age >= 32 && h.fast*4 > h.slow*5

structure StateC where
  db : Array Clause
  watch : Array (List Nat)
  vals : Array Nat
  trail : List Entry
  pending : Clause
  depth : Nat
  conflict : Nat
  proofLog : List Step
  levels : Array Nat
  heur : Heuristic
  phases : Array Nat
  cursor : CNF
  recent : List Nat
  older : List Nat
  ticks : Nat

def addWatch (s : StateC) (l : Lit) (i : Nat) :=
  {s with watch := s.watch.set! (key l) (i :: s.watch[key l]!)}

def assignC (s : StateC) (l : Lit) (why : Nat) : StateC :=
  if s.conflict != 0 || s.vals[l.v]! == key l then s
  else if s.vals[l.v]! != 0 then {s with conflict := why}
  else {s with vals := s.vals.set! l.v (key l), pending := neg l :: s.pending,
               levels := s.levels.set! l.v s.depth,
               trail := ⟨l,s.depth,why⟩ :: s.trail}

def attach (s : StateC) (i : Nat) (c : Clause) : StateC :=
  match c with
  | [] => {s with conflict := i+1}
  | [a] => assignC s a (i+1)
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

-- Mark the current resolvent by variable. Every literal in a conflicting
-- clause is false, so its sign is determined by the trail. Keep proof
-- indices for the replay checker, but materialize only the learned clause.
structure Cut where
  marks : Array Bool
  active : Nat
  index : Nat
  next : Nat
  log : List Step

def markClause (levels : Array Nat) (d skip : Nat) (a : Cut) : Clause → Cut
  | [] => a
  | l :: ls =>
    if l.v == skip || a.marks[l.v]! then markClause levels d skip a ls
    else
      let cnt := if levels[l.v]! == d then a.active + 1 else a.active
      markClause levels d skip {a with marks := a.marks.set! l.v true, active := cnt} ls

def traceCut (s : StateC) (a : Cut) (ds : List Entry) : List Entry → Cut × List Entry
  | [] => (a,ds.reverse)
  | e :: es =>
    if !a.marks[e.lit.v]! then traceCut s a ds es
    else if e.level == s.depth && e.why != 0 && (s.depth == 0 || a.active > 1) then
      let j := e.why-1
      let b : Cut := ⟨a.marks,a.active-1,a.next,a.next+1,⟨a.index,j,neg e.lit⟩ :: a.log⟩
      traceCut s (markClause s.levels s.depth e.lit.v b s.db[j]!) ds es
    else traceCut s a (e :: ds) es

def reserveRows (s : StateC) : Nat → StateC
  | 0 => s
  | k+1 => reserveRows {s with db := s.db.push []} k

def findCut (s : StateC) (i : Nat) :=
  let a : Cut := ⟨Array.replicate s.vals.size false,0,i,s.db.size,s.proofLog⟩
  let (b,ds) := traceCut s (markClause s.levels s.depth 0 a s.db[i]!) [] s.trail
  let t := reserveRows {s with proofLog := b.log} (b.next-s.db.size)
  (t,b.index,ds)

def undoC (d : Nat) (s : StateC) : List Entry → StateC
  | [] => {s with trail := []}
  | e :: es =>
    if e.level ≤ d then {s with trail := e::es}
    else
      let saved := s.phases.set! e.lit.v (key e.lit)
      undoC d {s with vals := s.vals.set! e.lit.v 0, phases := saved} es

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
  let candidate := match s.heur.scores.find? (fun p => s.vals[p.1.v]! == 0) with
    | none => choose s.vals s.cursor
    | some p => some (p.1,s.cursor)
  match candidate with
  | none => none
  | some (l,cs) =>
    let v := s.phases[l.v]!
    some ((if v == 0 then l else Lit.mk l.v (v == 2*l.v+1)),cs)

-- Proof indices are permanent. Detach retired clauses and release their
-- literals, keeping the resolution log intact for independent replay.
def retire (s : StateC) (i : Nat) : StateC :=
  if s.trail.any (fun e => e.why == i+1) then s
  else match s.db[i]! with
    | a :: b :: _ =>
      let w := s.watch.set! (key a) (s.watch[key a]!.filter (· != i))
      let w := w.set! (key b) (w[key b]!.filter (· != i))
      {s with db := s.db.set! i [], watch := w}
    | _ => s

def maintain (s : StateC) (i oldSize lbd : Nat) :=
  let recent := if i >= oldSize && lbd > 2 then i :: s.recent else s.recent
  if s.ticks < 63 then {s with recent, ticks := s.ticks+1}
  else
    let t := s.older.foldl retire s
    let locked := s.older.filter (fun j => !t.db[j]!.isEmpty)
    {t with recent := [], older := recent ++ locked, ticks := 0}

def recover (t : StateC) (i oldSize : Nat) (e : Entry) (es : List Entry) :=
  let d := match es with | [] => 0 | h :: _ => h.level
  let learned := (e :: es).map fun r => neg r.lit
  let lbd := ((e :: es).foldl (fun ls r =>
    if ls.contains r.level then ls else r.level :: ls) ([] : List Nat)).length
  let h := updateH t.heur learned lbd t.vals.size
  let restart := d != 0 && restartDue h
  let target := if restart then 0 else d
  let nextH := if restart then {h with fast := h.slow, age := 0} else h
  let u := undoC target {t with depth := target, pending := [], conflict := 0, heur := nextH} t.trail
  let v := {u with db := u.db.set! i learned}
  let w := if i < oldSize then u else attach v i learned
  -- With a restart both watched literals become free.
  maintain (if restart then w else assignC w (neg e.lit) (i+1)) i oldSize lbd

def cdLoop (f : CNF) (s : StateC) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if s.conflict != 0 then
      let (t,i,ds) := findCut s (s.conflict-1)
      match ds with
      | [] => validate f t.vals t.proofLog i false
      | e :: es => cdLoop f (recover {t with cursor := f} i s.db.size e es) n
    else match s.pending with
    | x :: xs =>
      let ids := s.watch[key x]!
      let t := {s with pending := xs, watch := s.watch.set! (key x) []}
      cdLoop f (visit x t ids) n
    | [] =>
      match branchC s with
      | none => validate f s.vals [] 0 true
      | some pair => cdLoop f (assignC {s with depth := s.depth+1, cursor := pair.2} pair.1 0) n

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

def countCheck (n : Nat) (f : CNF) :=
  let demands := f.filter (fun c => c.length > 2)
  -- Limit quadratic grouping work. Skipping the check leaves CDCL intact.
  let volume := demands.foldl (fun k c => k+c.length) 0
  if demands.length > 1 && volume <= 1024 then
    let t := f.foldl addFacts (Array.replicate (2*n+2) [])
    decide ((demands.foldl (packClause t) []).length < demands.length)
  else false

def cdSolve (n : Nat) (f : CNF) :=
  let s : StateC := ⟨#[],Array.replicate (2*n+2) [],Array.replicate (n+1) 0,[],[],0,0,[],
    Array.replicate (n+1) 0,⟨[],0,0,0⟩,Array.replicate (n+1) 0,f,[],[],0⟩
  if circuitShape f && gateCheck n f then 2
  else if countCheck n f then 2 else cdLoop f (initC s f) 100000000

#zempic cdSolve to "build/sat/Search.hs"

-- Canonical DIMACS, one zero-terminated clause per line.
def main (args : List String) : IO Unit := do
  let lines := (← IO.FS.lines args.head!).toList
  let n := ((lines.head!.splitOn " ")[2]!).toNat!
  let f := lines.tail!.map fun s => ((s.splitOn " ").dropLast).map fun w =>
    let i := w.toInt!
    Lit.mk i.natAbs (i > 0)
  IO.println (match cdSolve n f with | 1 => "SAT" | 2 => "UNSAT" | _ => "UNKNOWN")
