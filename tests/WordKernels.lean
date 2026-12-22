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

def dotK (a b c d : Nat) := a*b + c*d

-- Similar shape but the successor case must not be replaced by indexing.
def otherK : EnvK → Nat → AffineK
  | .nil, i => ⟨1, i⟩
  | .put a _, 0 => a
  | .put _ rest, i+1 => otherK rest (i+2)

def zeroK (n : Nat) := n == 0

#zempic zeroK atK addK foldK dotK otherK to "build/WordKernels.hs" mode batch
