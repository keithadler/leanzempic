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

set_option zempic.packTables true in
#zempic pairK allZeroK zeroK atK addK foldK dotK otherK to "build/WordKernels.hs" mode batch
