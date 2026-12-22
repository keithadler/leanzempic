import Zempic

structure AffineK where
  scale : Nat
  bias : Nat

inductive EnvK where
  | nil
  | put (val : AffineK) (tail : EnvK)

inductive KeysK where
  | nil
  | more (index : Nat) (tail : KeysK)

-- A short table must preserve the residual index, even beyond Word range.
def atK : EnvK → Nat → AffineK
  | .nil, i => ⟨1, i⟩
  | .put a _, 0 => a
  | .put _ rest, i+1 => atK rest i

def addK (t : EnvK) : KeysK → Nat
  | .nil => 7
  | .more i tail => (atK t i).bias + addK t tail

def foldK (t : EnvK) : KeysK → AffineK
  | .nil => ⟨1, 0⟩
  | .more i tail =>
    let a := atK t i
    let b := foldK t tail
    ⟨a.scale * b.scale, a.scale * b.bias + a.bias⟩

structure PairK where
  x : Nat
  y : Nat

-- x stays zero for a zero bias. y has a nonzero seed and must still
-- accumulate the product, including values beyond the host word size.
def pairK (t : EnvK) : KeysK → PairK
  | .nil => ⟨0, 1⟩
  | .more i tail =>
    let a := atK t i
    let r := pairK t tail
    ⟨a.scale*r.x + a.bias*r.y + a.bias, a.scale*r.y + r.x⟩

def dotK (a b c d : Nat) := a*b + c*d

-- Similar shape but the successor case must not be replaced by indexing.
def otherK : EnvK → Nat → AffineK
  | .nil, i => ⟨1, i⟩
  | .put a _, 0 => a
  | .put _ rest, i+1 => otherK rest (i+2)

def zeroK (n : Nat) := n == 0

def allZeroK : EnvK → Bool
  | .nil => true
  | .put a xs => a.scale == 0 && allZeroK xs

def appendK : KeysK → KeysK → KeysK
  | .nil, s => s
  | .more i w, s => .more i (appendK w s)

def reverseK : KeysK → KeysK
  | .nil => .nil
  | .more i w => appendK (reverseK w) (.more i .nil)

def keepK : KeysK → KeysK
  | .nil => .nil
  | .more i w => appendK (.more i .nil) (keepK w)

inductive RowsK where
  | done
  | add (left right : KeysK) (rest : RowsK)

def containsK (i : Nat) : RowsK → Bool
  | .done => false
  | .add (.more j _) _ rs => i == j || containsK i rs
  | .add .nil _ rs => containsK i rs

def mulK (a b : Nat) := if a == 0 then 0 else a + b
def guardK (a b : Nat) := mulK a (dotK b b b b)

-- Returning the second input for zero must keep the computation.
def keepZeroK (a b : Nat) := if a == 0 then b else a + b
def unguardedK (a b : Nat) := keepZeroK a (dotK b b b b)

structure TripleK where
  a : Nat
  b : Nat
  c : Nat

-- The cross term makes order observable.
def shearK (t : EnvK) : KeysK → TripleK
  | .nil => ⟨0,0,0⟩
  | .more i tail =>
    let f := atK t i
    let r := shearK t tail
    ⟨f.scale + r.a, r.b + f.scale * r.c, r.c + f.bias⟩

structure WideK where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def wideK (t : EnvK) : KeysK → WideK
  | .nil => ⟨1,2,3,4,5,6⟩
  | .more i tail =>
    let r := wideK t tail
    let x := atK t i
    ⟨x.scale*r.a + x.bias*r.b, x.scale*r.b + x.bias*r.c,
     x.scale*r.c + x.bias*r.d, x.scale*r.d + x.bias*r.e,
     x.scale*r.e + x.bias*r.f, x.scale*r.f + x.bias*r.a⟩

structure IndexK where
  left : KeysK
  right : KeysK

def readK : KeysK → Nat → Nat
  | .nil, i => i+17
  | .more x _, 0 => x
  | .more _ tail, i+1 => readK tail i

def sumAtK (t : IndexK) (i : Nat) := readK t.left i + readK t.right i

set_option zempic.packTables true in
#zempic sumAtK shearK wideK reverseK keepK containsK guardK unguardedK pairK allZeroK zeroK atK addK foldK dotK otherK to "build/WordKernels.hs" mode batch
