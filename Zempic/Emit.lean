/-
Copyright 2026 Keith Adler. Licensed under the Apache License, Version 2.0.

Printers over Lean's LCNF (mono phase) terms. LCNF is already erased, in
A-normal form, with explicit join points and Lean's strict evaluation order, so
printing it gives GHC input that is shaped like Core: every `let` is a strict
`case`-binding, every join point is a local function in tail position, and
nothing is left lazy by accident.
-/
import Lean
import Zempic.Names
import Zempic.Own
import Zempic.Bridge

open Lean Compiler LCNF

namespace Zempic

/-- Largest literal that a recursive call's counter may have for the call to be unrolled. -/
register_option zempic.unroll : Nat := {
  defValue := 16
  descr := "(leanzempic) unroll self-recursive calls whose Nat argument is a literal up to this; 0 = off"
}

/-- Give arrays of numeric and `Bool` elements an unboxed buffer when the element type is known. -/
register_option zempic.typedArrays : Bool := {
  defValue := true
  descr := "(leanzempic) store arrays of UInt8/16/32/64, Bool, Char, USize and Nat as unboxed buffers"
}

register_option zempic.packTables : Bool := {
  defValue := false
  descr := "(leanzempic) specialize immutable Nat table folds, membership scans and zero guards in exact code"
}

/-! ## Names -/

/-- Haskell name of a compiled Lean function. -/
def fnName (n : Name) : String := "z_" ++ mangle n.toString
/-- Haskell name of a Lean constructor. -/
def ctorName (n : Name) : String := "ZC_" ++ mangle n.toString
/-- Haskell name of the `data` type generated for a Lean inductive. -/
def typeName (n : Name) : String := "ZT_" ++ mangle n.toString

/-- A Haskell string literal for `s`, escaping everything outside printable ASCII. -/
def hsStr (s : String) : String :=
  "\"" ++ s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c.toNat >= 32 && c.toNat < 127 then acc.push c
    else acc ++ s!"\\{c.toNat}\\&") "" ++ "\""

/-! ## Primitives that the runtime implements -/

/-- Lean constants implemented by the Haskell runtime (`runtime/Zempic/*.hs`): Haskell name,
argument types, result type. -/
def prims : List (Name × String × List String × String) :=
  let n2 := ["ZNat", "ZNat"]
  [ (`Nat.add, "natAdd", n2, "ZNat"), (`Nat.sub, "natSub", n2, "ZNat")
  , (`Nat.mul, "natMul", n2, "ZNat"), (`Nat.div, "natDiv", n2, "ZNat")
  , (`Nat.mod, "natMod", n2, "ZNat"), (`Nat.pow, "natPow", n2, "ZNat")
  , (`Nat.decEq, "natEq", n2, "Bool"), (`Nat.beq, "natEq", n2, "Bool")
  , (`Nat.decLt, "natLt", n2, "Bool"), (`Nat.blt, "natLt", n2, "Bool")
  , (`Nat.decLe, "natLe", n2, "Bool"), (`Nat.ble, "natLe", n2, "Bool")
  , (`Nat.shiftRight, "natShr", n2, "ZNat"), (`Nat.shiftLeft, "natShl", n2, "ZNat")
  , (`Nat.land, "natAnd", n2, "ZNat"), (`Nat.lor, "natOr", n2, "ZNat")
  , (`Nat.xor, "natXor", n2, "ZNat"), (`Nat.gcd, "natGcd", n2, "ZNat")
  , (`Nat.succ, "natSucc", ["ZNat"], "ZNat"), (`Nat.zero, "natZero", [], "ZNat")
  , (`List.nil, "zNil", ["Any"], "[Any]"), (`List.cons, "zCons", ["Any", "Any", "[Any]"], "[Any]")
  , (`Zempic.Fuse.map._redArg, "zMap", ["Any -> Any", "[Any]"], "[Any]")
  , (`Zempic.Fuse.filter._redArg, "zFilter", ["Any -> Any", "[Any]"], "[Any]")
  , (`Zempic.Fuse.foldl._redArg, "zFoldl", ["Any -> Any -> Any", "Any", "[Any]"], "Any")
  , (`Zempic.Fuse.range, "zRange", ["ZNat"], "[Any]")
  , (`Zempic.Fuse.range._redArg, "zRange", ["ZNat"], "[Any]")
  , (`Zempic.Fuse.length._redArg, "zLength", ["[Any]"], "ZNat")
  , (`Zempic.Fuse.sum, "zSum", ["[Any]"], "ZNat")
  , (`Zempic.Fuse.take._redArg, "zTake", ["ZNat", "[Any]"], "[Any]")
  , (`Zempic.Fuse.append._redArg, "zAppend", ["[Any]", "[Any]"], "[Any]")
  , (`Zempic.Fuse.foldr._redArg, "zFoldr", ["Any -> Any -> Any", "Any", "[Any]"], "Any")
  , (`Zempic.Fuse.any._redArg, "zAny", ["Any -> Any", "[Any]"], "Bool")
  , (`Zempic.Fuse.all._redArg, "zAll", ["Any -> Any", "[Any]"], "Bool")
  , (`Zempic.Fuse.zip._redArg, "zZip", ["[Any]", "[Any]"], "[Any]")
  , (`Prod.mk, "zPair", ["Any", "Any", "Any", "Any"], "(Any, Any)")
  , (`Array.mkEmpty, "arrMkEmpty", ["Any", "ZNat"], "Any")
  , (`Array.emptyWithCapacity, "arrMkEmpty", ["Any", "ZNat"], "Any")
  , (`Array.replicate, "arrReplicate", ["Any", "ZNat", "Any"], "Any")
  , (`Array.range, "arrRange", ["ZNat"], "Any")
  , (`Zempic.pushUget, "arrPushUget", ["Any", "Any", "Any", "Word"], "Any")
  , (`Zempic.pushGetI, "arrPushGetI", ["Any", "Any", "Any", "ZNat"], "Any")
  , (`Array.size, "arrSize", ["Any", "Any"], "ZNat")
  , (`Array.usize, "arrUSize", ["Any", "Any"], "Word")
  , (`Array.push, "arrPush", ["Any", "Any", "Any"], "Any")
  , (`Array.get!Internal, "arrGetD", ["Any", "Any", "Any", "ZNat"], "Any")
  , (`Array.getInternal, "arrGetI", ["Any", "Any", "ZNat", "Any"], "Any")
  , (`Array.uget, "arrUGet", ["Any", "Any", "Word", "Any"], "Any")
  , (`Array.set!, "arrSet", ["Any", "Any", "ZNat", "Any"], "Any")
  , (`Array.uset, "arrUSet", ["Any", "Any", "Word", "Any", "Any"], "Any")
  , (`Array.swapIfInBounds, "arrSwap", ["Any", "Any", "ZNat", "ZNat"], "Any")
  , (`Array.pop, "arrPop", ["Any", "Any"], "Any")
  -- Lean 4.36: moves a linearity marker of Lean's runtime; the identity on the second array here.
  , (`Array.propagateMark, "propagateMark", ["Any", "Any", "Any", "Any"], "Any")
  , (`String.propagateMark, "propagateMark2", ["Any", "Any"], "Any")
  , (`ByteArray.propagateMark, "propagateMark2", ["Any", "Any"], "Any")
  , (`String.length, "strLen", ["Any"], "ZNat")
  , (`String.utf8ByteSize, "strBytes", ["Any"], "ZNat")
  , (`String.append, "strAppend", ["Any", "Any"], "Any")
  , (`String.Internal.append, "strAppend", ["Any", "Any"], "Any")
  , (`panicCore, "panicCore", ["Any", "Any", "Any"], "Any")
  , (`String.push, "strPush", ["Any", "Word32"], "Any")
  , (`String.decEq, "strEq", ["Any", "Any"], "Bool")
  , (`String.decidableLT, "strLt", ["Any", "Any"], "Bool")
  , (`String.toList, "strToList", ["Any"], "[Any]")
  , (`String.ofList, "strOfList", ["[Any]"], "Any")
  , (`String.mk, "strOfList", ["[Any]"], "Any")
  , (`Nat.reprFast, "natRepr", ["ZNat"], "Any")
  , (`Nat.repr, "natRepr", ["ZNat"], "Any")
  , (`Array.mk, "arrOfList", ["Any", "[Any]"], "Any")
  , (`List.toArray, "arrOfList", ["Any", "[Any]"], "Any")
  , (`List.toArrayImpl, "arrOfList", ["Any", "[Any]"], "Any")
  , (`Array.toList, "arrToList", ["Any", "Any"], "[Any]")
  , (`Array.swap, "arrSwapP", ["Any", "Any", "ZNat", "ZNat", "Any", "Any"], "Any")
  , (`Char.ofNat, "charOfNat", ["ZNat"], "Word32")
  , (`Char.ofNatAux, "charOfNatAux", ["ZNat", "Any"], "Word32")
  , (`Char.toNat, "u32ToNat", ["Word32"], "ZNat")
  , (`Array.set, "arrSetH", ["Any", "Any", "ZNat", "Any", "Any"], "Any")
  , (`String.get, "strGet", ["Any", "ZNat"], "Word32")
  , (`String.Pos.Raw.get, "strGet", ["Any", "ZNat"], "Word32")
  , (`String.Internal.get, "strGet", ["Any", "ZNat"], "Word32")
  , (`String.next, "strNext", ["Any", "ZNat"], "ZNat")
  , (`String.Pos.Raw.next, "strNext", ["Any", "ZNat"], "ZNat")
  , (`String.Internal.next, "strNext", ["Any", "ZNat"], "ZNat")
  , (`String.prev, "strPrev", ["Any", "ZNat"], "ZNat")
  , (`String.Pos.Raw.prev, "strPrev", ["Any", "ZNat"], "ZNat")
  , (`String.Internal.prev, "strPrev", ["Any", "ZNat"], "ZNat")
  , (`String.atEnd, "strAtEnd", ["Any", "ZNat"], "Bool")
  , (`String.Pos.Raw.atEnd, "strAtEnd", ["Any", "ZNat"], "Bool")
  , (`String.Internal.atEnd, "strAtEnd", ["Any", "ZNat"], "Bool")
  , (`String.extract, "strExtract", ["Any", "ZNat", "ZNat"], "Any")
  , (`String.Pos.Raw.extract, "strExtract", ["Any", "ZNat", "ZNat"], "Any")
  , (`String.Internal.extract, "strExtract", ["Any", "ZNat", "ZNat"], "Any")
  , (`String.pushn, "strPushn", ["Any", "Word32", "ZNat"], "Any")
  , (`String.Internal.pushn, "strPushn", ["Any", "Word32", "ZNat"], "Any")
  , (`String.decodeChar, "strDecodeChar", ["Any", "ZNat", "Any"], "Word32")
  , (`String.Pos.next, "strPosNext", ["Any", "ZNat", "Any"], "ZNat")
  , (`String.getUTF8Byte, "strGetByte", ["Any", "ZNat", "Any"], "Word8")
  , (`String.isEmpty, "strIsEmpty", ["Any"], "Bool")
  , (`String.hash, "strHash", ["Any"], "Word64")
  , (`String.Slice.Pattern.Internal.memcmpStr, "strMemcmp", ["Any", "Any", "ZNat", "ZNat", "ZNat", "Any", "Any"], "Bool")
  , (`String.Pos.set, "strSetAtH", ["Any", "ZNat", "Word32", "Any"], "Any"), (`String.Pos.Raw.set, "strSetAt", ["Any", "ZNat", "Word32"], "Any")
  , (`String.set, "strSetAt", ["Any", "ZNat", "Word32"], "Any")
  , (`String.get!, "strGet", ["Any", "ZNat"], "Word32"), (`String.Pos.Raw.get!, "strGet", ["Any", "ZNat"], "Word32")
  , (`Nat.log2, "natLog2", ["ZNat"], "ZNat"), (`Nat.pred, "natPred", ["ZNat"], "ZNat")
  , (`String.Internal.length, "strLen", ["Any"], "ZNat")
  , (`String.Internal.posOf, "strPosOf", ["Any", "Word32"], "ZNat"), (`String.posOf, "strPosOf", ["Any", "Word32"], "ZNat")
  , (`String.Internal.offsetOfPos, "strOffsetOfPos", ["Any", "ZNat"], "ZNat")
  , (`String.offsetOfPos, "strOffsetOfPos", ["Any", "ZNat"], "ZNat")
  , (`Int.ofNat, "intOfNat", ["ZNat"], "Integer"), (`Int.negSucc, "intNegSucc", ["ZNat"], "Integer")
  , (`Int.add, "intAdd", ["Integer", "Integer"], "Integer"), (`Int.sub, "intSub", ["Integer", "Integer"], "Integer")
  , (`Int.mul, "intMul", ["Integer", "Integer"], "Integer"), (`Int.neg, "intNeg", ["Integer"], "Integer")
  , (`Int.ediv, "intEDiv", ["Integer", "Integer"], "Integer"), (`Int.emod, "intEMod", ["Integer", "Integer"], "Integer")
  , (`Int.div, "intTDiv", ["Integer", "Integer"], "Integer"), (`Int.mod, "intTMod", ["Integer", "Integer"], "Integer")
  , (`Int.tdiv, "intTDiv", ["Integer", "Integer"], "Integer"), (`Int.tmod, "intTMod", ["Integer", "Integer"], "Integer")
  , (`Int.fdiv, "intFDiv", ["Integer", "Integer"], "Integer"), (`Int.fmod, "intFMod", ["Integer", "Integer"], "Integer")
  , (`Int.decEq, "intEq", ["Integer", "Integer"], "Bool"), (`Int.decLt, "intLt", ["Integer", "Integer"], "Bool")
  , (`Int.decLe, "intLe", ["Integer", "Integer"], "Bool")
  , (`Int.natAbs, "intNatAbs", ["Integer"], "ZNat"), (`Int.toNat, "intToNat", ["Integer"], "ZNat")
  , (`Int.pow, "intPow", ["Integer", "ZNat"], "Integer")
  , (`Float.add, "floatAdd", ["Double", "Double"], "Double"), (`Float.sub, "floatSub", ["Double", "Double"], "Double")
  , (`Float.mul, "floatMul", ["Double", "Double"], "Double"), (`Float.div, "floatDiv", ["Double", "Double"], "Double")
  , (`Float.neg, "floatNeg", ["Double"], "Double")
  , (`Float.beq, "floatEq", ["Double", "Double"], "Bool"), (`Float.decLt, "floatLt", ["Double", "Double"], "Bool")
  , (`Float.decLe, "floatLe", ["Double", "Double"], "Bool")
  , (`Float.lt, "floatLt", ["Double", "Double"], "Bool"), (`Float.le, "floatLe", ["Double", "Double"], "Bool")
  , (`Float.sqrt, "floatSqrt", ["Double"], "Double"), (`Float.sin, "floatSin", ["Double"], "Double")
  , (`Float.cos, "floatCos", ["Double"], "Double"), (`Float.tan, "floatTan", ["Double"], "Double")
  , (`Float.exp, "floatExp", ["Double"], "Double"), (`Float.log, "floatLog", ["Double"], "Double")
  , (`Float.log2, "floatLog2", ["Double"], "Double"), (`Float.log10, "floatLog10", ["Double"], "Double")
  , (`Float.exp2, "floatExp2", ["Double"], "Double"), (`Float.abs, "floatAbs", ["Double"], "Double")
  , (`Float.floor, "floatFloor", ["Double"], "Double"), (`Float.ceil, "floatCeil", ["Double"], "Double")
  , (`Float.round, "floatRound", ["Double"], "Double"), (`Float.atan, "floatAtan", ["Double"], "Double")
  , (`Float.asin, "floatAsin", ["Double"], "Double"), (`Float.acos, "floatAcos", ["Double"], "Double")
  , (`Float.sinh, "floatSinh", ["Double"], "Double"), (`Float.cosh, "floatCosh", ["Double"], "Double")
  , (`Float.tanh, "floatTanh", ["Double"], "Double")
  , (`Float.pow, "floatPow", ["Double", "Double"], "Double"), (`Float.atan2, "floatAtan2", ["Double", "Double"], "Double")
  , (`Float.isNaN, "floatIsNaN", ["Double"], "Bool"), (`Float.isInf, "floatIsInf", ["Double"], "Bool")
  , (`Float.isFinite, "floatIsFinite", ["Double"], "Bool")
  , (`Float.ofNat, "floatOfNat", ["ZNat"], "Double"), (`Nat.toFloat, "floatOfNat", ["ZNat"], "Double")
  , (`Float.ofInt, "floatOfInt", ["Integer"], "Double")
  , (`Float.ofScientific, "floatOfSciN", ["ZNat", "Bool", "ZNat"], "Double")
  , (`Float.toUInt8, "floatToU8", ["Double"], "Word8"), (`Float.toUInt16, "floatToU16", ["Double"], "Word16")
  , (`Float.toUInt32, "floatToU32", ["Double"], "Word32"), (`Float.toUInt64, "floatToU64", ["Double"], "Word64")
  , (`Float.toUSize, "floatToUsz", ["Double"], "Word")
  , (`Thunk.mk, "thunkMk", ["Any", "Any"], "Any"), (`Thunk.pure, "thunkPure", ["Any", "Any"], "Any")
  , (`Thunk.get, "thunkGet", ["Any", "Any"], "Any")
  , (`mixHash, "mixHash", ["Word64", "Word64"], "Word64")
  , (`ByteArray.emptyWithCapacity, "baEmpty", ["ZNat"], "Any"), (`ByteArray.mkEmpty, "baEmpty", ["ZNat"], "Any")
  , (`ByteArray.size, "baSize", ["Any"], "ZNat"), (`ByteArray.usize, "baUSize", ["Any"], "Word")
  , (`ByteArray.beq, "strEq", ["Any", "Any"], "Bool")
  , (`ByteArray.decEq, "strEq", ["Any", "Any"], "Bool")
  , (`ByteArray.copySlice, "baCopySlice", ["Any", "ZNat", "Any", "ZNat", "ZNat", "Bool"], "Any")
  , (`ByteArray.push, "baPush", ["Any", "Word8"], "Any")
  , (`ByteArray.get!, "baGet", ["Any", "ZNat"], "Word8"), (`ByteArray.get, "baGetF", ["Any", "ZNat", "Any"], "Word8")
  , (`ByteArray.uget, "baUGet", ["Any", "Word", "Any"], "Word8")
  , (`ByteArray.set!, "baSet", ["Any", "ZNat", "Word8"], "Any"), (`ByteArray.set, "baSetF", ["Any", "ZNat", "Word8", "Any"], "Any")
  , (`ByteArray.uset, "baUSet", ["Any", "Word", "Word8", "Any"], "Any")
  , (`Bool.true, "True", [], "Bool"), (`Bool.false, "False", [], "Bool") ]

/-- Fixed-width integer types: Lean name, runtime prefix, Haskell type. Must match
`tools/gen_runtime.py`. -/
def uintTypes : List (String × String × String) :=
  [("UInt8", "u8", "Word8"), ("UInt16", "u16", "Word16"), ("UInt32", "u32", "Word32"),
   ("UInt64", "u64", "Word64"), ("USize", "usz", "Word")]

/-- The runtime name suffix for converting to the type with prefix `p` (`u8` becomes `U8`). -/
def capPrefix (p : String) : String := p.capitalize

/-- Operations on fixed-width integers, generated from `uintTypes`. -/
def uintPrims : List (Name × String × List String × String) :=
  uintTypes.flatMap fun (L, s, h) =>
    let bin := fun (op : String) (hs : String) => (s!"{L}.{op}".toName, s!"{s}{hs}", [h, h], h)
    let cmp := fun (op : String) (hs : String) => (s!"{L}.{op}".toName, s!"{s}{hs}", [h, h], "Bool")
    [ bin "add" "Add", bin "sub" "Sub", bin "mul" "Mul", bin "div" "Div", bin "mod" "Mod"
    , bin "land" "Land", bin "lor" "Lor", bin "xor" "Xor"
    , bin "shiftLeft" "Shl", bin "shiftRight" "Shr"
    , (s!"{L}.complement".toName, s!"{s}Compl", [h], h), (s!"{L}.neg".toName, s!"{s}Neg", [h], h)
    , cmp "decEq" "Eq", cmp "decLt" "Lt", cmp "decLe" "Le"
    , (s!"{L}.ofNat".toName, s!"{s}OfNat", ["ZNat"], h)
    , (s!"{L}.ofNatLT".toName, s!"{s}OfNatLT", ["ZNat", "Any"], h)
    , (s!"Nat.to{L}".toName, s!"{s}OfNat", ["ZNat"], h)
    , (s!"{L}.toNat".toName, s!"{s}ToNat", [h], "ZNat") ] ++
    (uintTypes.filter (·.2.1 != s)).map fun (L2, s2, h2) =>
      (s!"{L}.to{L2}".toName, s!"{s}To{capPrefix s2}", [h], h2)

/-- Types with a builtin runtime representation; building or matching them is not supported yet. -/
def builtinTypes : List Name :=
  [`Nat, `Int, `String, `Array, `ByteArray, `FloatArray, `UInt8, `UInt16, `UInt32, `UInt64,
   `USize, `Char, `Float, `Thunk, `Task]

/-! ## Emitter state -/

/-- A function whose array is resolved to its raw buffer once (see "Hoisted buffers" in `Zempic.Arr`):
parameter `kidx` holds the array, either as the parameter itself or inside nested loop-state cells
(`MProd`, `Prod`) at the field `path` (`cells` names the cell type at each step); `kind` is the buffer kind
(`"8"`, `"16"`, `"32"`, `"64"`, `"W"` for a `Word` buffer, `"Bool"`), `sfx` the suffix the ordinary array
primitives get at this element type (`""` for `Bool`), `hty` the Haskell element type of the raw buffer, and
`amap` every variable of the function that is that array or a cell holding it, with the path to the array
inside it (`[]` for the array itself). -/
structure Hoist where
  kidx : Nat
  path : List Nat
  cells : List Name
  kind : String
  sfx : String
  hty : String
  amap : Std.HashMap FVarId (List Nat)
  /-- The function never writes the array (`hoistReadOnly`); its worker is named `_hr`, not `_h`. -/
  ro : Bool := false
  deriving Inhabited

/-- The suffix of the worker's name. -/
def Hoist.suffix (h : Hoist) : String := if h.ro then "_hr" else "_h"

/-- A concrete linked table whose elements are single-constructor Nat records.
The original strict fields are retained. The extra fields are lazy and shared
by all consumers of a given table, including repeated calls to exported roots. -/
structure PackedTable where
  empty : String
  entry : String
  record : String
  rowTy : String
  width : Nat
  deriving Inhabited

/-- Emitter state: variable names and types, join points, the queue of constants still to
compile, and what is unsupported. -/
structure St where
  projections : Std.HashMap String (String × Name × Nat) := {}
  indexes : Std.HashMap Name (Array (Nat × String)) := {}
  usesBounded : Bool := false
  packTables : Bool := false
  packed : Std.HashMap String PackedTable := {}
  scans : Array (String × String × Nat) := #[]
  usesWordKernels : Bool := false
  /-- Haskell name of each variable. -/
  names : Std.HashMap FVarId String := {}
  /-- Haskell type of each variable. -/
  tys : Std.HashMap FVarId String := {}
  /-- Parameter types of each join point. -/
  jpTys : Std.HashMap FVarId (List String) := {}
  /-- Join points seen. -/
  jps : Std.HashSet FVarId := {}
  /-- Counter for fresh names. -/
  next : Nat := 0
  /-- Constants still to compile. -/
  queue : Array Name := #[]
  /-- Constants ever queued. -/
  seen : NameSet := {}
  /-- Inductive types that need a `data` declaration. -/
  types : Array Name := #[]
  /-- Everything that could not be compiled. -/
  unsupported : Array String := #[]
  /-- The Lean type of each variable, to recover the type arguments of generic data. -/
  exprTys : Std.HashMap FVarId Expr := {}
  /-- Word-sized Nat: literals above 2^64 - 1 must raise `ZOverflow`. -/
  fast : Bool := false
  /-- Let bindings whose array operation the ownership analysis proved may update in place. -/
  destr : Std.HashSet (Name × FVarId) := {}
  /-- Call arguments to wrap in a lazy copy (`Own.Sums.shares`). -/
  shares : Std.HashSet (Name × FVarId × Nat) := {}
  /-- The function being printed (variable ids repeat across functions). -/
  cur : Name := Name.anonymous
  /-- Fresh arrays whose uses disagree about the element type (Lean's CSE merged two `Array.mkEmpty`
  calls of different element types): they get a boxed buffer. -/
  mixedArrs : Std.HashSet FVarId := {}
  /-- Variables known to be this `Nat` literal in the function being printed. -/
  known : Std.HashMap FVarId Nat := {}
  /-- Variables known to be this `Bool` (a comparison of known numbers). -/
  knownB : Std.HashMap FVarId Bool := {}
  /-- Largest literal counter a recursive call is specialized on; 0 turns specializing off. -/
  unrollMax : Nat := 16
  /-- Specialized copies of recursive functions still to print: function and, per parameter, the
  literal it is fixed to. -/
  vqueue : Array (Name × Array (Option Nat)) := #[]
  /-- Names of the specialized copies ever queued. -/
  vseen : Std.HashSet String := {}
  /-- How many copies each function has, to bound code growth. -/
  vcount : Std.HashMap Name Nat := {}
  /-- Unboxed array buffers are on (`zempic.typedArrays`). -/
  typedArrays : Bool := true
  /-- Array reads whose value is later used as a `Word`: read without a box. -/
  wordGets : Std.HashSet FVarId := {}
  /-- Set while printing the hoisted worker of a function (see `hoistPlan`). -/
  hoist : Option Hoist := none

/-- The emitter monad. -/
abbrev EmitM := StateRefT St CoreM

/-- Record that `what` cannot be compiled yet; reported together at the end. -/
def unsupported (what : String) : EmitM Unit :=
  modify fun s =>
    if s.unsupported.contains what then s
    else { s with unsupported := s.unsupported.push what }

/-- Give a fresh Haskell name and type to the variable `id`. -/
def bindT (id : FVarId) (base : Name) (ty : String) : EmitM String := do
  let s ← get
  let ok := fun (c : Char) => c.isAlphanum && c.toNat < 128
  let short := String.ofList ((base.toString.toList.filter ok).take 10)
  let nm := s!"v{s.next}_{short}"
  set { s with next := s.next + 1, names := s.names.insert id nm, tys := s.tys.insert id ty }
  return nm

/-- `bindT` at type `Any`. -/
def bind (id : FVarId) (base : Name) : EmitM String := bindT id base "Any"

/-- The Haskell type for `Nat` and `Bool`, and `Any` for everything else. Pure, so the auto-mode
wrapper can use it; the emitter proper uses `hsTyM`, which also types user inductives. -/
def basicTy : Expr → String
  | .const `Nat _ => "ZNat"
  | .const `Bool _ => "Bool"
  | _ => "Any"

/-- The Haskell name of a variable. -/
def lookup (id : FVarId) : EmitM String := do
  match (← get).names[id]? with
  | some n => return n
  | none => unsupported s!"unbound variable {id.name}"; return "undefined"

/-- The Haskell type recorded for a variable (`Any` if unknown). -/
def tyOf (id : FVarId) : EmitM String := do
  return (← get).tys[id]?.getD "Any"

/-- The component types of a Haskell pair type `(A, B)`; `Any` for both when `t` is not a pair type
(a value of unknown type, which has the layout of a pair of `Any`). -/
def pairTys (t : String) : String × String := Id.run do
  if !(t.startsWith "(" && t.endsWith ")") then return ("Any", "Any")
  let cs := ((t.drop 1).dropEnd 1).toString.toList
  let mut depth := 0
  let mut i := 0
  for c in cs do
    if c == '(' then depth := depth + 1
    else if c == ')' then depth := depth - 1
    else if c == ',' && depth == 0 then
      let a := String.ofList (cs.take i)
      let b := String.ofList (cs.drop (i + 1))
      return (a.trimAscii.toString, b.trimAscii.toString)
    i := i + 1
  return ("Any", "Any")

/-- Cast `x` of Haskell type `have` to `want`. Casts between `Any` and a real type are free in
Core. -/
def coerce (x have_ want : String) : String :=
  if have_ == want then x
  else if want == "Any" then s!"(zo {x})"
  else if have_ == "Any" then s!"(zu {x})"
  else s!"(zu (zo {x}))"

/-- Use variable `id` at Haskell type `want`, casting if needed. -/
def useAs (id : FVarId) (want : String) : EmitM String := do
  return coerce (← lookup id) (← tyOf id) want

/-- Producers whose result may stay lazy so GHC can fuse them into their consumer. -/
def fuseProducers : List Name :=
  [`Zempic.Fuse.map, `Zempic.Fuse.map._redArg, `Zempic.Fuse.filter, `Zempic.Fuse.filter._redArg,
   `Zempic.Fuse.range, `Zempic.Fuse.range._redArg, `Zempic.Fuse.take, `Zempic.Fuse.take._redArg,
   `Zempic.Fuse.append, `Zempic.Fuse.append._redArg, `Zempic.Fuse.zip, `Zempic.Fuse.zip._redArg]

/-- Remember that the `data` type for `t` must be generated (builtin types are rejected). -/
def noteType (t : Name) : EmitM Unit := do
  if t == `Bool || t == `List || t == `Prod then return
  if builtinTypes.contains t then unsupported s!"builtin type {t}"; return
  modify fun s => if s.types.contains t then s else { s with types := s.types.push t }

/-- Is the inductive type `v` a proposition? Its values are proofs and carry no data. -/
def isPropInduct (v : InductiveVal) : Bool :=
  match v.type.getForallBody with
  | .sort .zero => true
  | _ => false

/-- Remember the Lean type of a variable. -/
def noteExpr (id : FVarId) (e : Expr) : EmitM Unit :=
  modify fun s => { s with exprTys := s.exprTys.insert id e }

/-- Which of the first `numParams` parameters of an inductive are types (and so become Haskell
type variables)? Value parameters and higher-kinded ones are not. -/
def typeParamMask (v : InductiveVal) : Array Bool := Id.run do
  let mut ty := v.type
  let mut out : Array Bool := #[]
  for _ in [0:v.numParams] do
    match ty with
    | .forallE _ dom body _ =>
      out := out.push (match dom with | .sort _ => true | _ => false)
      ty := body
    | _ => out := out.push false
  return out

/-- Parenthesize a type that is an application, so it can be an argument. -/
def paren (t : String) : String := if t.contains ' ' then s!"({t})" else t

mutual
/-- Haskell type for a Lean type. `Nat` and `Bool` are `ZNat` and `Bool`; a user inductive is its
generated `data` type applied to the Haskell types of its type arguments (noted so that it gets
declared); lists, pairs, functions, builtin types and everything else are `Any`. `env` gives the
Haskell type of each enclosing bound variable, innermost first. -/
partial def hsTyWith (env : List String) (e : Expr) : EmitM String := do
  match e.getAppFn with
  | .bvar i => return env.getD i "Any"
  | .const `Nat _ => return "ZNat"
  | .const `Bool _ => return "Bool"
  | .const `Char _ => return "Word32"
  | .const `Int _ => return "Integer"
  | .const `Float _ => return "Double"
  | .const n _ =>
    if let some (_, _, h) := uintTypes.find? (·.1.toName == n) then return h
    if n == `Prod then
      -- A pair is a Haskell pair of its components' types. It has the layout of a pair of `Any`s (a
      -- component is a pointer to its value either way), so the two are interchangeable by a free cast;
      -- the typed one lets GHC return the components unboxed from a function that builds a pair.
      let args := e.getAppArgs
      if args.size == 2 then
        return s!"({← hsTyWith env args[0]!}, {← hsTyWith env args[1]!})"
      return "Any"
    if n == `List || builtinTypes.contains n then return "Any"
    match (← getEnv).find? n with
    | some (.inductInfo v) =>
      if isPropInduct v then return "Any"
      let mask := typeParamMask v
      let args := e.getAppArgs
      let mut ts : Array String := #[]
      let mut raw : Array String := #[]
      for k in [0:v.numParams] do
        if mask[k]! then
          let t ← match args[k]? with
            | some a => hsTyWith env a
            | none => pure "Any"
          ts := ts.push (paren t)
          raw := raw.push t
      -- Lean stores a structure with one relevant field as that field (`String.Pos` is a `Nat`);
      -- values built by the compiled code are the bare field, so the type must be too.
      if let some info ← liftM (m := CoreM) (hasTrivialStructure? n) then
        return (← ctorFieldTys info.ctorName raw).getD info.fieldIdx "Any"
      noteType n
      return if ts.isEmpty then typeName n else typeName n ++ " " ++ " ".intercalate ts.toList
    | some (.defnInfo d) =>
      -- A type alias (`abbrev Byte := UInt8`) has the layout of what it abbreviates.
      if getReducibilityStatusCore (← getEnv) n == .reducible then
        let body := (d.value.instantiateLevelParams d.levelParams e.getAppFn.constLevels!).beta e.getAppArgs
        hsTyWith env body
      else return "Any"
    | _ => return "Any"
  | _ => return "Any"

/-- Haskell types of the fields of constructor `c`, read from its signature. `targs` are the
Haskell types of the inductive's type parameters (a missing one is `Any`). -/
partial def ctorFieldTys (c : Name) (targs : Array String := #[]) : EmitM (List String) := do
  let some (.ctorInfo v) := (← getEnv).find? c | return []
  let some (.inductInfo iv) := (← getEnv).find? v.induct | return []
  let mask := typeParamMask iv
  let mut ty := v.type
  let mut env : List String := []
  let mut out : Array String := #[]
  let mut i := 0
  let mut ti := 0
  repeat
    match ty with
    | .forallE _ dom body _ =>
      if i < v.numParams then
        if mask[i]! then
          env := targs.getD ti "Any" :: env
          ti := ti + 1
        else env := "Any" :: env
      else
        out := out.push (← hsTyWith env dom)
        env := "Any" :: env
      i := i + 1
      ty := body
    | _ => break
  return out.toList
end

/-- `hsTyWith` outside any binder. -/
def hsTyM (e : Expr) : EmitM String := hsTyWith [] e

/-- The Haskell types of the type arguments of `e`, an application of inductive `ind`; empty when
`e` is something else (the fields then default to `Any`, which has the same layout). -/
def typeArgsOf (e : Expr) (ind : Name) : EmitM (Array String) := do
  match e.getAppFn, (← getEnv).find? ind with
  | .const n _, some (.inductInfo v) =>
    if n != ind then return #[]
    let mask := typeParamMask v
    let args := e.getAppArgs
    let mut out : Array String := #[]
    for k in [0:v.numParams] do
      if mask[k]! then
        out := out.push (← match args[k]? with
          | some a => hsTyWith [] a
          | none => pure "Any")
    return out
  | _, _ => return #[]

/-- The type `ind` applied to `Any` for every type parameter: how a value of unknown type
arguments is typed. -/
def genericTy (ind : Name) : EmitM String := do
  noteType ind
  match (← getEnv).find? ind with
  | some (.inductInfo v) =>
    let k := (typeParamMask v).foldl (fun n b => if b then n + 1 else n) 0
    return " ".intercalate (typeName ind :: List.replicate k "Any")
  | _ => return typeName ind

/-- The Haskell type of `e` as a value of inductive `ind`, falling back to the generic type. -/
def instTy (e : Expr) (ind : Name) : EmitM String := do
  match e.getAppFn with
  | .const n _ => if n == ind then hsTyWith [] e else genericTy ind
  | _ => genericTy ind

/-- Bind a parameter at its mapped type. -/
def bindP (p : Param .pure) : EmitM String := do
  noteExpr p.fvarId p.type
  bindT p.fvarId p.binderName (← hsTyM p.type)

/-- Queue constant `n` for compilation unless already seen. -/
def request (n : Name) : EmitM Unit :=
  modify fun s =>
    if s.seen.contains n then s
    else { s with seen := s.seen.insert n, queue := s.queue.push n }

/-- Haskell name of an argument; erased arguments become `erased`. -/
def atom : Arg .pure → EmitM String
  | .fvar id => lookup id
  | _ => return "erased"

/-- The mono-phase declaration of `n`, if Lean compiled one. -/
def monoDecl? (n : Name) : EmitM (Option (Decl .pure)) := do
  match ← getDeclAt? n .mono with
  | some d => return some d
  | none => return none

/-- How a constant is called. -/
inductive Head
  /-- A function from the Haskell runtime. -/
  | prim (hs : String) (ptys : List String) (ret : String)
  /-- A constructor: its Haskell name, field types, type, and (dropped) parameter count. -/
  | ctor (hs : String) (ptys : List String) (ret : String) (numParams : Nat)
  /-- A function compiled from Lean. -/
  | decl (hs : String) (ptys : List String) (ret : String)
  /-- Not supported; already recorded as such. -/
  | bad

/-- Result type of a declaration as `Nat`/`Bool`/`Any`, for the wrapper. -/
def declRetBasic (d : Decl .pure) : String :=
  basicTy (d.type.getForallBodyMaxDepth d.params.size)

/-- Haskell result type of a declaration, read from its Lean type. -/
def declRetM (d : Decl .pure) : EmitM String :=
  hsTyM (d.type.getForallBodyMaxDepth d.params.size)

/-- Shared by the compiler and the primitive translation proofs. -/
def primitive? (c : Name) := (prims ++ uintPrims).find? (·.1 == c)

def natLiteral (fast : Bool) (n : Nat) : String × String :=
  if fast && n ≥ 2 ^ 64 then ("(overflow :: ZNat)", "ZNat")
  else (s!"({n} :: ZNat)", "ZNat")

/-- Decide how constant `c` is called: runtime primitive, constructor, compiled function or
unsupported. -/
def resolve (c : Name) (ty : Expr) : EmitM Head := do
  if let some (_, hs, ptys, ret) := primitive? c then
    return .prim hs ptys ret
  match (← getEnv).find? c with
  | some (.ctorInfo v) =>
    noteType v.induct
    let targs ← typeArgsOf ty v.induct
    return .ctor (ctorName c) (← ctorFieldTys c targs) (← instTy ty v.induct) v.numParams
  | _ =>
    match ← monoDecl? c with
    | some d =>
      match d.value with
      | .code _ =>
        request c
        let ptys ← d.params.toList.mapM (hsTyM ·.type)
        return .decl (fnName c) ptys (← declRetM d)
      | .extern _ => unsupported s!"extern {c}"; return .bad
    | none => unsupported s!"constant {c}"; return .bad

/-- Apply a boxed function to one atom using the runtime ABI. -/
def zapArg (acc : String) (a : String × String) : String :=
  s!"(zap {acc} {coerce a.1 a.2 "Any"})"

/-- Apply `head` (parameter types `ptys`, result `ret`) to typed atoms; returns the expression and
its type. -/
def apply (head : String) (ptys : List String) (ret : String) (args : Array (String × String))
    (ctor : Bool) : String × String :=
  let arity := ptys.length
  let call (xs : List String) := if xs.isEmpty then head else head ++ " " ++ " ".intercalate xs
  let cast := fun (i : Nat) (a : String × String) => coerce a.1 a.2 (ptys.getD i "Any")
  if args.size ≤ arity then
    let e := call ((args.toList.zipIdx.map fun (a, i) => cast i a))
    if ctor || args.size < arity then (s!"(zo ({e}))", "Any")
    else if arity == 0 then (head, ret) else (e, ret)
  else
    let sat := call (((args.extract 0 arity).toList.zipIdx.map fun (a, i) => cast i a))
    let sat := if ctor || ret != "Any" then s!"(zo ({sat}))" else s!"({sat})"
    let rest := args.extract arity args.size
    (rest.foldl zapArg sat, "Any")

/-- The constructor and field types of a single-constructor structure, or `none`. -/
def single (t : Name) (targs : Array String := #[]) : EmitM (Option (Name × List String)) := do
  noteType t
  match (← getEnv).find? t with
  | some (.inductInfo v) =>
    match v.ctors with
    | [c] => return some (c, ← ctorFieldTys c targs)
    | _ => return none
  | _ => return none

/-- Indentation of `n` levels. -/
def pad (n : Nat) : String := "".pushn ' ' (2 * n)

/-- Bind the local closure using the same boxing convention as zapArg. -/
def closureLet (f lam body rest : String) (ind : Nat) : String :=
  s!"let \{ {f} = zo (\\{lam} ->\n{pad (ind + 2)}{body}) } in\n{pad ind}{rest}"

/-! ## Haskell printer -/

/-- An argument with its Haskell name and type. -/
def atomT : Arg .pure → EmitM (String × String)
  | .fvar id => return (← lookup id, ← tyOf id)
  | _ => return ("erased", "Any")

/-- Does the code call constant `n`? -/
partial def callsConst (n : Name) : Code .pure → Bool
  | .let d k => (match d.value with | .const c _ _ => c == n | _ => false) || callsConst n k
  | .fun d k => callsConst n d.value || callsConst n k
  | .jp d k => callsConst n d.value || callsConst n k
  | .cases cs => cs.alts.any fun
    | .alt _ _ k => callsConst n k
    | .default k => callsConst n k
  | _ => false

/-- How many times the code calls constant `n`. -/
partial def countCallsTo (n : Name) : Code .pure → Nat
  | .let d k => (match d.value with | .const c _ _ => if c == n then 1 else 0 | _ => 0) + countCallsTo n k
  | .fun d k => countCallsTo n d.value + countCallsTo n k
  | .jp d k => countCallsTo n d.value + countCallsTo n k
  | .cases cs => cs.alts.foldl (fun a alt => a + match alt with
      | .alt _ _ k => countCallsTo n k
      | .default k => countCallsTo n k) 0
  | _ => 0

/-- Largest estimated size of an unrolled chain: GHC inlines each copy into the next, so a body with `c`
recursive call sites unrolled `k` deep becomes about `size * c^k`. Without this bound a loop with two
branches and a counter of 16 made GHC run out of memory compiling the result. -/
def unrollChainBudget : Nat := 8000

/-- Number of bindings in the code, and the constants it calls. -/
partial def sizeCalls (c : Code .pure) (acc : Nat × Array Name) : Nat × Array Name :=
  match c with
  | .let d k =>
    let acc := (acc.1 + 1, match d.value with
      | .const n _ _ => if acc.2.contains n then acc.2 else acc.2.push n
      | _ => acc.2)
    sizeCalls k acc
  | .fun d k => sizeCalls k (sizeCalls d.value (acc.1 + 1, acc.2))
  | .jp d k => sizeCalls k (sizeCalls d.value (acc.1 + 1, acc.2))
  | .cases cs => cs.alts.foldl (fun a alt => match alt with
      | .alt _ _ k => sizeCalls k (a.1 + 1, a.2)
      | .default k => sizeCalls k (a.1 + 1, a.2)) acc
  | _ => acc

/-- Size of function `c` with everything it calls that we compile, to depth 3: GHC inlines small
callees into an unrolled copy, so the copy's real size is theirs too. -/
partial def deepSize (c : Name) (depth : Nat) (seen : Array Name) : EmitM (Nat × Array Name) := do
  if seen.contains c || depth == 0 then return (0, seen)
  let seen := seen.push c
  let some d ← monoDecl? c | return (0, seen)
  let .code body := d.value | return (0, seen)
  let (n, calls) := sizeCalls body (0, #[])
  let mut total := n
  let mut seen := seen
  for k in calls do
    let (m, s') ← deepSize k (depth - 1) seen
    total := total + m
    seen := s'
  return (total, seen)

/-- Most bindings (counting what it calls) a function may have to be unrolled: bigger bodies
would multiply into code GHC cannot compile in reasonable time. -/
def unrollBudget : Nat := 60

/-- Haskell name of the copy of `c` with its parameters fixed to `ks` (`none`: left free). -/
def variantName (c : Name) (ks : Array (Option Nat)) : String :=
  fnName c ++ "_u" ++ "_".intercalate (ks.toList.map fun | some v => toString v | none => "x")

/-- Remember the value of a `let` when it is a literal or arithmetic or a comparison of known
numbers. In word mode a value of 2^64 or more is left unknown, so it still raises `ZOverflow`. -/
def noteKnown (d : LetDecl .pure) : EmitM Unit := do
  let s ← get
  let lim := if s.fast then 2 ^ 64 else 2 ^ 128
  let kn (a : Arg .pure) : Option Nat := match a with | .fvar f => s.known[f]? | _ => none
  match d.value with
  | .lit (.nat n) => if n < lim then modify fun s => { s with known := s.known.insert d.fvarId n }
  | .const c _ #[a, b] =>
    let (some x, some y) := (kn a, kn b) | return
    let r? : Option Nat :=
      if c == ``Nat.add then some (x + y) else if c == ``Nat.sub then some (x - y)
      else if c == ``Nat.mul then some (x * y) else none
    if let some r := r? then
      if r < lim then modify fun s => { s with known := s.known.insert d.fvarId r }
    let b? : Option Bool :=
      if c == ``Nat.decEq || c == ``Nat.beq then some (x == y)
      else if c == ``Nat.decLt || c == ``Nat.blt then some (decide (x < y))
      else if c == ``Nat.decLe || c == ``Nat.ble then some (decide (x ≤ y)) else none
    if let some v := b? then modify fun s => { s with knownB := s.knownB.insert d.fvarId v }
  | _ => pure ()

/-- An argument the ownership analysis passes as a lazy copy of a shared array. -/
def shareArg (letId : FVarId) (j : Nat) (a : String × String) : EmitM (String × String) := do
  let s ← get
  if s.shares.contains (s.cur, letId, j) then
    return (s!"(arrShare {coerce a.1 a.2 "Any"})", "Any")
  return a

/-- A call to a self-recursive function with a small literal for some `Nat` argument becomes a
call to a copy of it with that argument fixed (queued for printing). Its recursive calls are then
calls with smaller literals, so a loop that counts down from a constant unrolls completely and
GHC sees straight-line code, as the C compiler does. Returns the copy's name, the types of the
arguments it still takes, its result type and those arguments. -/
def tryUnroll (c : Name) (letId : FVarId) (args : Array (Arg .pure)) :
    EmitM (Option (String × List String × String × Array (String × String))) := do
  let s ← get
  if s.unrollMax == 0 then return none
  let ks : Array (Option Nat) := args.map fun
    | .fvar f => match s.known[f]? with | some v => if v ≤ s.unrollMax then some v else none | none => none
    | _ => none
  unless ks.any (·.isSome) do return none
  let some d ← monoDecl? c | return none
  let .code body := d.value | return none
  if args.size != d.params.size || !callsConst c body then return none
  let name := variantName c ks
  unless s.vseen.contains name do
    let size := (← deepSize c 3 #[]).1
    if size > unrollBudget then return none
    -- Depth of the chain: the largest literal fixed to a parameter (a loop counts down to zero or up
    -- from it); then the copies GHC will inline into each other number about calls^depth.
    let depth := ks.foldl (fun m o => max m (o.getD 0)) 0
    let calls := countCallsTo c body
    if size * calls ^ depth > unrollChainBudget then return none
    let cnt := s.vcount.getD c 0
    if cnt ≥ 64 then return none
    modify fun s => { s with vseen := s.vseen.insert name, vqueue := s.vqueue.push (c, ks),
                             vcount := s.vcount.insert c (cnt + 1) }
  let tys ← d.params.toList.mapM (hsTyM ·.type)
  let mut ptys : List String := []
  let mut free : Array (String × String) := #[]
  let mut j := 0
  for a in args, k in ks, t in tys do
    if k.isNone then
      ptys := ptys ++ [t]
      free := free.push (← shareArg letId j (← atomT a))
    j := j + 1
  return some (name, ptys, ← declRetM d, free)

/-- The unboxed buffer kind for arrays of this element type (see `Zempic.Arr`): 1 `Word8`, 2 `Word16`,
3 `Word32` (also `Char`), 4 `Word64`, 5 `Word` (`USize`, and `Nat` in word mode), 6 `Bool`; 0 means the
elements stay boxed (any other type, `Nat` in exact mode where it is a `Natural`, or the option is off). -/
def elemKind (elem : Expr) : EmitM Nat := do
  unless (← get).typedArrays do return 0
  match ← hsTyM elem with
  | "Word8" => return 1
  | "Word16" => return 2
  | "Word32" => return 3
  | "Word64" => return 4
  | "Word" => return 5
  | "Bool" => return 6
  | "ZNat" => return (if (← get).fast then 5 else 0)
  | _ => return 0

/-- Is `x` somewhere passed to a primitive that takes a `Word` there (a `Nat` in word mode, or a
`USize`)? Then `x` holds a `Word` whatever type the code gives it. It finds the real element type
of the read in Lean's in-place `Array.map`, where the view as `NonScalar` hides it. -/
partial def usedAsWord (fast : Bool) (x : FVarId) : Code .pure → Bool
  | .let d k =>
    (match d.value with
     | .const c _ args =>
       match (prims ++ uintPrims).find? (·.1 == c) with
       | some (_, _, ptys, _) =>
         args.zipIdx.any fun (a, i) =>
           (match a with | .fvar y => y == x | _ => false) &&
             (let t := ptys.getD i "Any"; t == "Word" || (fast && t == "ZNat"))
       | none => false
     | _ => false) || usedAsWord fast x k
  | .fun d k => usedAsWord fast x d.value || usedAsWord fast x k
  | .jp d k => usedAsWord fast x d.value || usedAsWord fast x k
  | .cases cs => cs.alts.any fun
    | .alt _ _ k => usedAsWord fast x k
    | .default k => usedAsWord fast x k
  | _ => false

/-! ### Hoisted array buffers

A function with an array parameter that the ownership analysis proved unshared, and that inside the function
is only read and updated in place without changing its length, can resolve the array's buffer once instead of
at every access (`Zempic.Arr`, "Hoisted buffers"). `hoistPlan` decides when. The array may be the parameter
itself or lie inside the loop-state cells (`MProd`, `Prod`) that a `for` or `while` loop passes around. The
conditions, all of which must hold:

* the array is `Array e` with `e` a `UInt8/16/32/64`, `Char`, `USize`, `Bool` or (in word mode) `Nat`; or the
  function is the in-place `Array.map` (typed `Array NonScalar`), and every write to the array is of a `Word`
  value (`hoistMapWords`);
* every use of the array, and of every variable that is the array or a cell holding it (the parameter; the
  result of each in-place update; the fields of a cell that is taken apart; a cell built from such a variable;
  a join point's parameter that every jump fills with such a variable) is a read (`size`, `get`, `uget`,
  `toList`), an in-place update that keeps its length (`swap`, `set`, `uset`) that the analysis marked in
  place, building or taking apart a cell, a jump to a join point whose parameter is then the same kind of
  variable, or a use after which no such variable is used again on that path (passed to another function,
  stored, returned, jumped with). Nothing that changes the node of the array (push, pop, a persistent update,
  a copy) is followed by a raw access;
* at least one update is marked in place (so the analysis proved the array owned at entry), and either the
  function calls itself passing the array in the same place (so there is a loop to speed up) or it reads or
  updates the array in place at three or more places.

The hoisted worker then runs only while the array stays a live buffer, which nothing can change: it is
owned, so no other reference can reroot or copy it, and the worker does not push, pop or hand it on. -/

/-- Position of the array among the Lean arguments of an `Array.*` primitive that hoisting understands. -/
def hoistArrIdx (c : Name) : Option Nat :=
  if c == `Array.get!Internal then some 2
  else if [`Array.size, `Array.usize, `Array.getInternal, `Array.uget, `Array.toList,
           `Array.swapIfInBounds, `Array.swap, `Array.set!, `Array.set, `Array.uset].contains c then some 1
  else none

/-- Primitives that only read the array. -/
def hoistIsRead (c : Name) : Bool :=
  [`Array.size, `Array.usize, `Array.get!Internal, `Array.getInternal, `Array.uget, `Array.toList].contains c

/-- Primitives that update the array in place without changing its length. -/
def hoistIsSet (c : Name) : Bool :=
  [`Array.swapIfInBounds, `Array.swap, `Array.set!, `Array.set, `Array.uset].contains c

/-- The constructors of the loop-state cells that hoisting looks through. Both have two type parameters. -/
def hoistIsCell (c : Name) : Bool := c == `MProd.mk || c == `Prod.mk

/-- What the scan found. -/
structure HScan where
  amap : Std.HashMap FVarId (List Nat) := {}
  /-- For each join point, the path of the array in each parameter (none: not the array or a cell holding it). -/
  jpar : Std.HashMap FVarId (Array (Option (List Nat))) := {}
  ok : Bool := true
  destr : Bool := false
  loops : Bool := false
  raws : Nat := 0

/-- How many of the arguments are the array or a cell holding it? -/
def hoistCount (a : Std.HashMap FVarId (List Nat)) (args : Array (Arg .pure)) : Nat :=
  args.foldl (fun n x => match x with | .fvar y => if a.contains y then n + 1 else n | _ => n) 0

/-- Is the argument at position `i` the array itself, and the only argument that is the array or holds it? -/
def hoistSimple (a : Std.HashMap FVarId (List Nat)) (args : Array (Arg .pure)) (i : Nat) : Bool :=
  hoistCount a args == 1 && (match args[i]? with | some (.fvar y) => a[y]? == some [] | _ => false)

/-- Is the argument at position `i` a variable holding the array at `path`, and the only argument that is the
array or holds it? -/
def hoistSimpleAt (a : Std.HashMap FVarId (List Nat)) (path : List Nat) (args : Array (Arg .pure))
    (i : Nat) : Bool :=
  hoistCount a args == 1 && (match args[i]? with | some (.fvar y) => a[y]? == some path | _ => false)

/-- All the jumps to each join point of `c`, with their arguments. -/
partial def hoistJumps (c : Code .pure) (acc : Std.HashMap FVarId (Array (Array (Arg .pure)))) :
    Std.HashMap FVarId (Array (Array (Arg .pure))) :=
  match c with
  | .let _ k => hoistJumps k acc
  | .fun d k => hoistJumps k (hoistJumps d.value acc)
  | .jp d k => hoistJumps k (hoistJumps d.value acc)
  | .jmp j args => acc.insert j ((acc.getD j #[]).push args)
  | .cases cs => cs.alts.foldl (fun a alt => match alt with
      | .alt _ _ k => hoistJumps k a
      | .default k => hoistJumps k a) acc
  | _ => acc

/-- Record that `x` is the array (or a cell holding it) at `path`. Two different paths for one variable is a
case the scan does not understand. -/
def hoistSet (x : FVarId) (path : List Nat) : StateM HScan Unit :=
  modify fun s => match s.amap[x]? with
    | none => { s with amap := s.amap.insert x path }
    | some q => if q == path then s else { s with ok := false }

/-- First pass: which variables are the array or a cell holding it? (Repeated until nothing new is found.) -/
partial def hoistInfer (f : Name) (destr : Std.HashSet (Name × FVarId))
    (jumps : Std.HashMap FVarId (Array (Array (Arg .pure)))) (c : Code .pure) : StateM HScan Unit := do
  match c with
  | .let d k =>
    let a := (← get).amap
    match d.value with
    | .const g _ args =>
      if hoistCount a args == 0 then pure ()
      else if hoistIsSet g && (hoistArrIdx g).any (hoistSimple a args) && destr.contains (f, d.fvarId) then
        hoistSet d.fvarId []
      else if hoistIsCell g then
        let fields := args.extract 2 args.size
        if hoistCount a fields == 1 then
          for fld in fields, j in [0:fields.size] do
            if let .fvar y := fld then
              if let some q := a[y]? then hoistSet d.fvarId (j :: q)
      else pure ()
    | .proj _ i x =>
      if let some (j :: q) := a[x]? then
        if i == j then hoistSet d.fvarId q
    | _ => pure ()
    hoistInfer f destr jumps k
  | .fun d k =>
    hoistInfer f destr jumps d.value
    hoistInfer f destr jumps k
  | .jp d k =>
    -- A parameter is the array (or a cell holding it) if every jump fills it with that.
    let js := jumps.getD d.fvarId #[]
    let mut pars : Array (Option (List Nat)) := #[]
    for _ in d.params, i in [0:d.params.size] do
      let a := (← get).amap
      let ps := js.map fun args => match args[i]? with
        | some (.fvar y) => a[y]?
        | _ => none
      let first := (ps[0]?).getD none
      let allSame := !ps.isEmpty && first.isSome && ps.all (· == first)
      let par := if allSame then first else none
      pars := pars.push par
      if let some q := par then hoistSet (d.params[i]!).fvarId q
    modify fun s => { s with jpar := s.jpar.insert d.fvarId pars }
    hoistInfer f destr jumps d.value
    hoistInfer f destr jumps k
  | .cases cs =>
    let a := (← get).amap
    for alt in cs.alts do
      match alt with
      | .alt c ps k =>
        if let some (j :: q) := a[cs.discr]? then
          if hoistIsCell c && ps.size == 2 then
            if let some pj := ps[j]? then hoistSet pj.fvarId q
        hoistInfer f destr jumps k
      | .default k => hoistInfer f destr jumps k
  | _ => pure ()

/-- Second pass, with every such variable known: do the uses allow the hoist? `path` is where the array lies in
parameter `kidx`. -/
partial def hoistCheck (f : Name) (kidx : Nat) (path : List Nat) (destr : Std.HashSet (Name × FVarId))
    (jf : Std.HashMap FVarId Own.FVS) (c : Code .pure) : StateM HScan Unit := do
  -- After this point none of the variables may be used: the array was handed on.
  let gone := fun (later : Own.FVS) => do
    let st ← get
    if st.amap.toList.any (fun (x, _) => later.contains x) then modify fun s => { s with ok := false }
  match c with
  | .let d k =>
    let a := (← get).amap
    match d.value with
    | .const g _ args =>
      if hoistCount a args == 0 then pure ()
      else if hoistIsRead g && (hoistArrIdx g).any (hoistSimple a args) then
        modify fun s => { s with raws := s.raws + 1 }
      else if hoistIsSet g && (hoistArrIdx g).any (hoistSimple a args) && destr.contains (f, d.fvarId) then
        modify fun s => { s with destr := true, raws := s.raws + 1 }
      else if hoistIsCell g && hoistCount a (args.extract 2 args.size) == 1 then pure ()
      else
        if g == f && hoistSimpleAt a path args kidx then modify fun s => { s with loops := true }
        gone (Own.fvCode jf k)
    | .fvar g args =>
      if a.contains g || hoistCount a args > 0 then gone (Own.fvCode jf k)
    | _ => pure ()
    hoistCheck f kidx path destr jf k
  | .fun d k =>
    let st ← get
    if st.amap.toList.any (fun (x, _) => (Own.fvFun jf d).contains x) then modify fun s => { s with ok := false }
    hoistCheck f kidx path destr jf k
  | .jp d k =>
    hoistCheck f kidx path destr jf d.value
    hoistCheck f kidx path destr jf k
  | .jmp j args =>
    let st ← get
    let pars := st.jpar.getD j #[]
    -- an argument that is the array or holds it must land in a parameter that is the same
    let mut bad := false
    for x in args, i in [0:args.size] do
      if let .fvar y := x then
        if let some q := st.amap[y]? then
          if (pars[i]?).getD none != some q then bad := true
    -- A mixed join parameter can escape through a persistent update. A
    -- second argument may still hold the same buffer even if the join body
    -- captures no variables (hoist_join_bool). Reject both kinds of alias.
    if bad then
      if hoistCount st.amap args > 1 then modify fun s => { s with ok := false }
      gone (jf.getD j {})
  | .cases cs =>
    if (← get).amap[cs.discr]? == some [] then modify fun s => { s with ok := false }
    for alt in cs.alts do
      match alt with
      | .alt _ _ k => hoistCheck f kidx path destr jf k
      | .default k => hoistCheck f kidx path destr jf k
  | _ => pure ()

/-- The buffer kind of an `Array` element type, if the buffer is an unboxed one: the kind name, the suffix of
the ordinary primitives, and the Haskell type of the raw buffer's elements. -/
def hoistKind (e : Expr) : EmitM (Option (String × String × String)) := do
  match ← elemKind e with
  | 1 => return some ("8", "8", "Word8")
  | 2 => return some ("16", "16", "Word16")
  | 3 => return some ("32", "32", "Word32")
  | 4 => return some ("64", "64", "Word64")
  | 5 => return some ("W", "W", "Word")
  | 6 => return some ("Bool", "", "Word8")
  | _ => return none

/-- Where in a parameter of this type an array with an unboxed buffer lies: the path of field indices, the
cell types along it, and the buffer kind. -/
partial def hoistSlots (ty : Expr) (pun : Bool := false) :
    EmitM (List (List Nat × List Name × String × String × String)) := do
  match ty with
  | .app (.const `Array _) e =>
    -- Inside Lean's in-place `Array.map` the array is typed as `Array NonScalar` and the real element
    -- type is hidden; it is taken to be a `Word`, which `hoistMapWords` then checks against the code.
    if pun && (e.isConstOf `Zempic.NonScalar || e.isConstOf `NonScalar) then
      return [([], [], "W", "W", "Word")]
    match ← hoistKind e with
    | some (k, sfx, hty) => return [([], [], k, sfx, hty)]
    | none => return []
  | _ =>
    match ty.getAppFn, ty.getAppArgs with
    | .const c _, #[a, b] =>
      if c == `MProd || c == `Prod then
        let mut out := []
        for (t, j) in [(a, 0), (b, 1)] do
          for (path, cells, k, sfx, hty) in ← hoistSlots t pun do
            out := out ++ [(j :: path, c :: cells, k, sfx, hty)]
        return out
      else return []
    | _, _ => return []

/-- In Lean's in-place `Array.map` the array is typed `Array NonScalar`, so nothing in its type says what the
buffer holds. The hoisted worker writes raw `Word`s into the buffer, and a write of any other value would have
to make the buffer boxed (a change of the array's node that the worker must never cause). So the hoist is allowed
only if every write to the array in the function is an `Array.uset` of a value that the emitter has typed as a
`Word` (a `Nat` in word mode, or a `USize`) and every read is a `Word` read. A `Word` buffer then stays a `Word` buffer; any other kind of
buffer fails the run-time check of `aHoistW` and runs the ordinary code. -/
partial def hoistMapWords (a : Std.HashMap FVarId (List Nat)) (c : Code .pure) : EmitM Bool := do
  let fast := (← get).fast
  match c with
  | .let d k =>
    let here ← match d.value with
      | .const g _ args =>
        -- a read that is not a `Word` read says the buffer is not a word buffer (a map over pairs, say), where the
        -- hoist could only fail its run-time check at every step
        if g == `Array.uget && hoistCount a args > 0 then
          pure ((← get).wordGets.contains d.fvarId)
        else if hoistCount a args > 0 && hoistIsSet g then
          match args[3]? with
          | some (Arg.fvar v) =>
            let t ← tyOf v
            pure (g == `Array.uset && hoistSimple a args 1 && (t == "Word" || (fast && t == "ZNat")))
          | _ => pure false
        else pure true
      | _ => pure true
    return here && (← hoistMapWords a k)
  | .fun d k => return (← hoistMapWords a d.value) && (← hoistMapWords a k)
  | .jp d k => return (← hoistMapWords a d.value) && (← hoistMapWords a k)
  | .cases cs =>
    let mut ok := true
    for alt in cs.alts do
      match alt with
      | .alt _ _ k => ok := ok && (← hoistMapWords a k)
      | .default k => ok := ok && (← hoistMapWords a k)
    return ok
  | _ => return true

/-- Constants that cannot touch any array: arithmetic and comparisons on numbers, characters and booleans. -/
def hoistScalarPrim (g : Name) : Bool :=
  [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Bool, `Char, `Float].contains g.getRoot

/-- A function that never writes the array can read its buffer raw only if nothing that runs during the
loop can change the array's node. A node changes when a persistent update of the array or of a version in
its family runs, or when a read of an older version reroots the buffer. So the whole function may call
only: itself, passing the array on at its place; reads of the array itself; the cell constructors; and
`hoistScalarPrim` constants on arguments that are not the array. No closure is called, no join point
parameter or local function holds a closure that could be, and no other array is touched. -/
partial def hoistReadOnly (f : Name) (kidx : Nat) (path : List Nat) (a : Std.HashMap FVarId (List Nat)) :
    Code .pure → Bool
  | .let d k =>
    (match d.value with
     | .const g _ args =>
       hoistCount a args == 0 && hoistScalarPrim g
       || (hoistIsRead g && (hoistArrIdx g).any (hoistSimple a args))
       || (hoistIsCell g && hoistCount a (args.extract 2 args.size) == 1)
       || (g == f && hoistSimpleAt a path args kidx)
     | .fvar _ _ => false
     | _ => true) && hoistReadOnly f kidx path a k
  | .fun _ _ => false
  | .jp d k => hoistReadOnly f kidx path a d.value && hoistReadOnly f kidx path a k
  | .cases cs => cs.alts.all fun
    | .alt _ _ k => hoistReadOnly f kidx path a k
    | .default k => hoistReadOnly f kidx path a k
  | _ => true

/-- Is function `d` a loop whose array parameter can be hoisted? (See above.) -/
def hoistPlan (d : Decl .pure) (body : Code .pure) : EmitM (Option Hoist) := do
  let pun := ((← get).cur.toString.splitOn "Array.mapMUnsafe").length > 1
  let jf := Own.jpFvs body
  let jumps := hoistJumps body {}
  let destr := (← get).destr
  for p in d.params, k in [0:d.params.size] do
    for (path, cells, kind, sfx, hty) in ← hoistSlots p.type pun do
      -- the first pass is repeated until no new variable turns up
      let mut sc : HScan := { amap := ({} : Std.HashMap FVarId (List Nat)).insert p.fvarId path }
      let mut settled := false
      for _ in [0:64] do
        let n := sc.amap.size
        let (_, sc') := (hoistInfer d.name destr jumps body).run sc
        sc := sc'
        if sc.amap.size == n then
          settled := true
          break
      -- a variable that was not found would be used without being checked: give up if it is not settled
      let (_, sc') := (hoistCheck d.name k path destr jf body).run { sc with ok := sc.ok && settled }
      if sc'.ok && (sc'.loops || sc'.raws ≥ 3) && !pun && !sc'.destr
          && hoistReadOnly d.name k path sc'.amap body then
        -- a function that only reads the array: see `hoistReadOnly`
        return some { kidx := k, path, cells, kind, sfx, hty, amap := sc'.amap, ro := true }
      if sc'.ok && sc'.destr && (sc'.loops || sc'.raws ≥ 3) && (!pun || (← hoistMapWords sc'.amap body)) then
        return some { kidx := k, path, cells, kind, sfx, hty, amap := sc'.amap }
  return none

/-- The array of a hoisted function's parameter `x`, as a Haskell expression of type `Arr`: the parameter
itself, or taken out of the loop-state cells (typed loosely: a cell has the same layout whatever its type
arguments are). -/
def hoistExtract (x : String) (path : List Nat) (cells : List Name) : String :=
  let e := (path.zip cells).foldl (fun acc (i, c) =>
    let ps := (List.range 2).map (s!"p{·}")
    if c == `Prod then s!"(case (zu (zo {acc}) :: (Any, Any)) of \{ (p0, p1) -> p{i} })"
    else s!"(case (zu (zo {acc}) :: {typeName c} Any Any) of \{ {ctorName (c ++ `mk)} {" ".intercalate ps} -> p{i} })") x
  s!"(zu (zo {e}))"

/-- Expression and its Haskell type. -/
def hsLetValue (v : LetValue .pure) (letTy : Expr) (letId : FVarId) : EmitM (String × String) :=
  match v with
  | .lit (.nat n) => do
    return natLiteral (← get).fast n
  | .lit (.str s) => return (s!"(strLit {hsStr s})", "Any")
  | .lit (.uint8 n) => return (s!"({n} :: Word8)", "Word8")
  | .lit (.uint16 n) => return (s!"({n} :: Word16)", "Word16")
  | .lit (.uint32 n) => return (s!"({n} :: Word32)", "Word32")
  | .lit (.uint64 n) => return (s!"({n} :: Word64)", "Word64")
  | .lit (.usize n) => return (s!"({n} :: Word)", "Word")
  | .erased => return ("erased", "Any")
  | .fvar f args => do
    let f ← useAs f "Any"
    let args ← args.mapM atomT
    return (args.foldl zapArg f, "Any")
  | .proj `Prod i x => do
    let xt ← tyOf x
    let (t0, t1) := pairTys xt
    let ty := if xt.startsWith "(" then xt else "(Any, Any)"
    let x ← useAs x ty
    return (s!"(case {x} of \{ (p0, p1) -> p{i} })", if i == 0 then t0 else t1)
  | .proj t i x => do
    let (targs, full) ← match (← get).exprTys[x]? with
      | some e => pure (← typeArgsOf e t, ← instTy e t)
      | none => pure (#[], ← genericTy t)
    let x ← useAs x full
    match ← single t targs with
    | some (c, ftys) =>
      let ps := (List.range ftys.length).map (s!"p{·}")
      let pat := s!"{ctorName c} {" ".intercalate ps}"
      return (s!"(case ({x} :: {full}) of \{ {pat} -> p{i} })", ftys.getD i "Any")
    | none => unsupported s!"projection on {t}"; return ("erased", "Any")
  | .const c _ argsRaw => do
    -- Lean 4.36 implements a derived `T.ctorIdx` (several constructors, not a runtime built-in) as
    -- `getObjTagNat T x`, the object's tag. Here every such `T` is a generated `data` type (or `Bool`,
    -- or a list), so the tag is the constructor's position, found by a `case`.
    if c == `getObjTagNat then
      -- The type argument is usually erased by now; the value's own recorded type names it.
      let tyOf? : Option Expr ← match argsRaw with
        | #[.type e, .fvar _] => pure (some e)
        | #[_, .fvar x] => pure (← get).exprTys[x]?
        | _ => pure none
      if let (some tyE, #[_, .fvar x]) := (tyOf?, argsRaw) then
        if let .const ind _ := tyE.getAppFn then
          if let some (.inductInfo v) := (← getEnv).find? ind then
            if ind == `Bool then
              return (s!"(if {← useAs x "Bool"} then (1 :: ZNat) else 0)", "ZNat")
            if ind == `List then
              return (s!"(case ({← useAs x "[Any]"} :: [Any]) of \{ [] -> (0 :: ZNat); _ -> 1 })", "ZNat")
            if v.ctors.length ≥ 2 && !isPropInduct v then
              let ty ← instTy tyE ind
              let x ← useAs x ty
              let alts := v.ctors.zipIdx.map fun (k, i) => s!"{ctorName k}\{} -> ({i} :: ZNat)"
              return (s!"(case ({x} :: {ty}) of \{ {"; ".intercalate alts} })", "ZNat")
      let shape := argsRaw.map fun a => match a with
        | .type e => "type " ++ toString e
        | .fvar f => "fvar " ++ toString f.name
        | .erased => "erased"
      unsupported s!"getObjTagNat with arguments {shape.toList}"
      return ("erased", "ZNat")
    -- A call to the function being printed that hands on the hoisted array: it stays in the hoisted worker.
    let hoist? := (← get).hoist
    let cur := (← get).cur
    -- A lazy copy can detach on the first write. Re-enter through the
    -- checked wrapper instead of carrying the old buffer across that call.
    let shares := (← get).shares
    let selfH := match hoist? with
      | some h => c == cur && !shares.contains (cur, letId, h.kidx) &&
          hoistSimpleAt h.amap h.path argsRaw h.kidx
      | none => false
    let unrolled ← tryUnroll c letId argsRaw
    if let some (hs, ptys, ret, free) := unrolled then
      -- a copy of the loop fixed to literals: inside a hoisted worker, the copy's worker
      if selfH then
        let h := hoist?.get!
        return apply (hs ++ h.suffix) (s!"HB {h.hty}" :: ptys) ret (#[("hb", s!"HB {h.hty}")] ++ free) false
      return apply hs ptys ret free false
    let mut args : Array (String × String) := #[]
    let mut j := 0
    for a in argsRaw do
      args := args.push (← shareArg letId j (← atomT a))
      j := j + 1
    match ← resolve c letTy with
    | .prim hs ptys ret =>
      -- A pair is built at the component types of its Lean type.
      let (ptys, ret) ← if hs == "zPair" then
          match letTy.getAppFn, letTy.getAppArgs with
          | .const `Prod _, #[a, b] =>
            let ta ← hsTyM a
            let tb ← hsTyM b
            pure (["Any", "Any", ta, tb], s!"({ta}, {tb})")
          | _, _ => pure (ptys, ret)
        else pure (ptys, ret)
      let elem? : Option Expr := match letTy.getAppFn, letTy.getAppArgs with
        | .const `Array _, #[elem] => some elem
        | _, _ => none
      -- Lean's in-place `Array.map` (`Array.mapMUnsafe`) views an `Array Nat` as `Array NonScalar` and
      -- stores results of any type; the compiler erases `NonScalar` to `Nat`, so the type cannot show
      -- it. It is the only library function that changes an array's element type in place (checked in
      -- Init/Data/Array), so a write inside it makes the buffer boxed first.
      let punned := ((← get).cur.toString.splitOn "Array.mapMUnsafe").length > 1
      let hs := if punned && ["arrSet", "arrSetH", "arrUSet", "arrPush"].contains hs then hs ++ "B" else hs
      -- The analysis proved this array operation may update in place: use the in-place primitive.
      let hs := if (← get).destr.contains ((← get).cur, letId) then hs ++ "U" else hs
      -- An in-place swap on an array of a known word-like element type exchanges in line.
      let swapSfx? ← match hs, elem? with
        | "arrSwapU", some elem | "arrSwapPU", some elem =>
          match ← hsTyM elem with
          | "Word8" => pure (some "8") | "Word16" => pure (some "16") | "Word32" => pure (some "32")
          | "Word64" => pure (some "64") | "Word" => pure (some "W")
          | "ZNat" => pure (if (← get).fast then some "W" else none)
          | _ => pure none
        | _, _ => pure none
      let hs := match swapSfx? with | some sfx => hs ++ sfx | none => hs
      -- A new array of a known numeric element type gets an unboxed buffer.
      let hs ← if hs == "arrMkEmpty" || hs == "arrReplicate" || hs == "arrOfList" then
          match elem? with
          | some elem =>
            let k ← if (← get).mixedArrs.contains letId then pure 0 else elemKind elem
            pure (if k == 0 then hs else s!"{hs}K {k}")
          | none => pure hs
        else pure hs
      -- A new range of naturals gets a word buffer in word mode (and no per-element box).
      let hs ← if hs == "arrRange" then
          pure s!"arrRangeK {← elemKind (.const `Nat [])}"
        else pure hs
      -- An element known to be a `Word` (a `Nat` in word mode, or a `USize`) is read and written
      -- without a box. The type must be the value's own, so a read inside the in-place `Array.map`
      -- (where the view as `NonScalar` hides the real element type) stays boxed.
      let fast := (← get).fast
      let isW := fun (t : String) => t == "Word" || (fast && t == "ZNat")
      let letHs ← hsTyM letTy
      let isWordGet := (← get).wordGets.contains letId
      let valT := fun (k : Nat) => (args[k]?).map (·.2)
      let valW := fun (k : Nat) => match args[k]? with | some a => isW a.2 | none => false
      let setW := ["arrPushU", "arrSetU", "arrUSetU", "arrUSetBU"]
      -- `get!` hands over its default as a `Word` too, so it is not boxed at every read.
      let getPtys := fun (h : String) (ps : List String) =>
        if h == "arrGetD" then ps.set 1 (if fast then "ZNat" else "Word") else ps
      -- An element of a narrow integer type (`UInt8/16/32/64`, `Char`) is read and written in line from a
      -- buffer of its own kind, again with no box. Not inside the in-place `Array.map` (a pun).
      let narrow? : Option String := match letHs with
        | "Word8" => some "8" | "Word16" => some "16" | "Word32" => some "32" | "Word64" => some "64"
        | _ => none
      let narrowOf := fun (t : String) => match t with
        | "Word8" => some "8" | "Word16" => some "16" | "Word32" => some "32" | "Word64" => some "64"
        | _ => (none : Option String)
      let narrowSet := ["arrPushU", "arrSetU", "arrUSetU"]
      let narrowK := if hs.startsWith "arrPush" then 2 else 3
      let narrowV : Option String := (valT narrowK).bind narrowOf
      let (hs, ptys, ret) :=
        if ["arrGetD", "arrGetI", "arrUGet"].contains hs && !punned && narrow?.isSome then
          (hs ++ narrow?.get!, (if hs == "arrGetD" then ptys.set 1 letHs else ptys), letHs)
        else if narrowSet.contains hs && !punned && narrowV.isSome then
          (hs ++ narrowV.get!, ptys.set narrowK (valT narrowK).get!, ret)
        else if ["arrGetD", "arrGetI", "arrUGet"].contains hs && !punned && isW letHs then
          (hs ++ "W", getPtys hs ptys, letHs)
        else if ["arrGetD", "arrGetI", "arrUGet"].contains hs && isWordGet then
          (hs ++ "W", getPtys hs ptys, if fast then "ZNat" else "Word")
        else if setW.contains hs && valW (if hs.startsWith "arrPush" then 2 else 3) then
          let k := if hs.startsWith "arrPush" then 2 else 3
          (hs ++ "W", ptys.set k (args[k]!).2, ret)
        else (hs, ptys, ret)
      -- Inside a hoisted worker the array's accesses go to the raw buffer.
      if let some h := (← get).hoist then
        if let some i := hoistArrIdx c then
          let base? := ["arrGetD", "arrGetI", "arrUGet", "arrSetU", "arrUSetU", "arrUSetBU", "arrSwapU", "arrSwapPU"].find?
            (fun b => hs == b ++ h.sfx)
          if let some b := base? then
           if (match argsRaw[i]? with | some (.fvar y) => h.amap[y]? == some [] | _ => false) then
            return apply (b ++ h.kind ++ "H") (s!"HB {h.hty}" :: ptys) ret (#[("hb", s!"HB {h.hty}")] ++ args) false
      return apply hs ptys ret args false
    | .decl hs ptys ret =>
      if selfH then
        let h := (← get).hoist.get!
        return apply (hs ++ h.suffix) (s!"HB {h.hty}" :: ptys) ret (#[("hb", s!"HB {h.hty}")] ++ args) false
      else return apply hs ptys ret args false
    | .ctor hs ptys ret np => return apply hs ptys ret (args.extract np args.size) false
    | .bad => return ("erased", "Any")

/-- How many times variable `x` is used in the code (any use counts; unknown forms count as many). -/
partial def useCount (x : FVarId) : Code .pure → Nat
  | .let d k =>
    (match d.value with
     | .const _ _ args => Own.occurrences args x
     | .fvar f args => (if f == x then 1 else 0) + Own.occurrences args x
     | .proj _ _ f => if f == x then 1 else 0
     | .lit _ => 0
     | .erased => 0) + useCount x k
  | .fun d k => useCount x d.value + useCount x k
  | .jp d k => useCount x d.value + useCount x k
  | .jmp _ args => Own.occurrences args x
  | .return y => if y == x then 1 else 0
  | .cases cs => (if cs.discr == x then 1 else 0) + cs.alts.foldl (fun a alt => a + match alt with
      | .alt _ _ k => useCount x k
      | .default k => useCount x k) 0
  | .unreach _ => 0

/-- Is the only use of `x` in the code an `Array.uset` of index `i` on it? Then a write of `x`'s
slot `i` just before is dead: nothing can read it. -/
partial def onlyOverwrittenAt (x i : FVarId) : Code .pure → Bool
  | .let d k =>
    (match d.value with
     | .const `Array.uset _ #[_, .fvar a, .fvar j, _, _] => a == x && j == i
     | _ => false) || onlyOverwrittenAt x i k
  | .fun _ k => onlyOverwrittenAt x i k
  | .jp _ k => onlyOverwrittenAt x i k
  | .cases cs => cs.alts.any fun
    | .alt _ _ k => onlyOverwrittenAt x i k
    | .default k => onlyOverwrittenAt x i k
  | _ => false

/-- The element kinds (see `elemKind`) that the code demands of array variable `x`, from the type
argument of an `Array.*` primitive that takes it and from the parameter type of a function it is
passed to. A use whose element type is erased, unknown or the `NonScalar` pun of the in-place
`Array.map` says nothing and is skipped. -/
partial def useKinds (x : FVarId) : Code .pure → EmitM (List Nat)
  | .let d k => do
    let here : List Nat ← match d.value with
      | .const c _ args => do
        let mut out : List Nat := []
        let isEl := fun (e : Expr) => !e.isErased && !(e.isConstOf `Zempic.NonScalar) && !(e.isConstOf `NonScalar)
        for a in args, i in [0:args.size] do
          if let .fvar y := a then
            if y == x then
              if c.getPrefix == `Array then
                if let some (Arg.type e _) := args[0]? then
                  if isEl e then out := (← elemKind e) :: out
              else if let some cd ← monoDecl? c then
                if let some prm := cd.params[i]? then
                  if let .app (.const `Array _) e := prm.type then
                    if isEl e then out := (← elemKind e) :: out
        pure out
      | _ => pure []
    return here ++ (← useKinds x k)
  | .fun d k => return (← useKinds x d.value) ++ (← useKinds x k)
  | .jp d k => return (← useKinds x d.value) ++ (← useKinds x k)
  | .cases cs => do
    let mut out : List Nat := []
    for alt in cs.alts do
      match alt with
      | .alt _ _ k => out := out ++ (← useKinds x k)
      | .default k => out := out ++ (← useKinds x k)
    return out
  | _ => return []


/-- A bounded straight-line Nat kernel ending in a scalar or constructor.
    Restrict the exit so we never duplicate an arbitrary continuation. -/
private def natKernel (body : Code .pure) : EmitM (Array (LetDecl .pure) × Code .pure) := do
  let mut ds := #[]
  let mut rest := body
  for _ in [:32] do
    let .let d k := rest | break
    let .const op _ #[.fvar _, .fvar _] := d.value | break
    unless op == `Nat.add || op == `Nat.mul do break
    ds := ds.push d
    rest := k
  if ds.size >= 3 then
    match rest with
    | .return _ => return (ds, rest)
    | .let d (.return x) =>
      if d.fvarId == x then
        if let .const c _ _ := d.value then
          if let some (.ctorInfo _) := (← getEnv).find? c then return (ds, rest)
    | _ => pure ()
  return (#[], body)

/-- Recognize the exact zero/head, successor/tail recurrence. Leave the
    empty case to the source function: its result may depend on the index. -/
private def indexCtor? (d : Decl .pure) (body : Code .pure) : EmitM (Option String) := do
  let #[t,i] := d.params | return none
  let .cases cs := body | return none
  let #[.alt _ #[] _, .alt cons #[x,xs] k] := cs.alts | return none
  let .let z (.let test (.cases cond)) := k | return none
  let .lit (.nat 0) := z.value | return none
  let .const `Nat.decEq _ #[.fvar a,.fvar b] := test.value | return none
  unless cs.discr == t.fvarId && a == i.fvarId && b == z.fvarId &&
      cond.discr == test.fvarId do return none
  let #[.alt `Bool.true #[] (.return head), .alt `Bool.false #[] no] := cond.alts | return none
  let .let one (.let pred (.let call (.return r))) := no | return none
  let .lit (.nat 1) := one.value | return none
  let .const `Nat.sub _ #[.fvar ix,.fvar y] := pred.value | return none
  let .const self _ #[.fvar tail,.fvar j] := call.value | return none
  unless head == x.fvarId && ix == i.fvarId && y == one.fvarId && self == d.name &&
      tail == xs.fvarId && j == pred.fvarId && r == call.fvarId &&
      (← hsTyM i.type) == "ZNat" && (← ctorFieldTys cons) == [← declRetM d, ← hsTyM t.type] &&
      (← hsTyM t.type) == typeName cs.typeName do return none
  return some (ctorName cons)

-- Cache only a list projected from a concrete record. Adding an index to
-- every cons cell would impose the cost on ordinary traversals too.
private def cachedRead (value : LetValue .pure) (rhs : String) : EmitM String := do
  unless (← get).packTables do return rhs
  let .const f _ #[.fvar arg,.fvar i] := value | return rhs
  let some (owner,record,pos) := (← get).projections[← lookup arg]? | return rhs
  let some d ← monoDecl? f | return rhs
  let .code body := d.value | return rhs
  let some cons ← indexCtor? d body | return rhs
  unless (← declRetM d) == "ZNat" && (← tyOf i) == "ZNat" do return rhs
  let some (.inductInfo ti) := (← getEnv).find? record | return rhs
  let [ctor] := ti.ctors | return rhs
  unless ti.numParams == 0 && ti.numIndices == 0 do return rhs
  let fields ← ctorFieldTys ctor
  unless fields[pos]? == some (← hsTyM d.params[0]!.type) do return rhs
  let ty := typeName record
  let indexes := (← get).indexes.getD record #[]
  unless indexes.any (fun (j,_) => j == pos) do
    modify fun s => {s with indexes := s.indexes.insert record (indexes.push (pos,cons))}
  return s!"index_{ty}_{pos} ({owner}) {← lookup i} ({rhs})"

private def indexedRecord (ty ctor : String) (fields : List String)
    (indexes : Array (Nat × String)) : String := Id.run do
  let join := fun xs => " ".intercalate xs
  let hidden := "WithIndex_" ++ ty
  let args := join ((List.range fields.length).map fun i => s!"x{i}")
  let dataFields := join (fields.map (s!"!{paren ·}"))
  let cache := join (List.replicate indexes.size "(ZA.Array Int ZNat)")
  let slots := join (List.replicate indexes.size "_")
  let build := join (indexes.toList.map fun (i,_) => s!"(array_{ty}_{i} x{i})")
  let mut text := s!"data {ty} = {hidden} {dataFields} {cache}\n" ++
    s!"pattern {ctor} {args} <- {hidden} {args} {slots} where\n" ++
    s!"  {ctor} {args} = {hidden} {args} {build}\n\{-# COMPLETE {ctor} #-}\n"
  for (i,cons) in indexes, j in [:indexes.size] do
    let pat := join ((List.range (fields.length+indexes.size)).map fun k =>
      if k == fields.length+j then "a" else "_")
    text := text ++ s!"array_{ty}_{i} word = let xs = take 4096 (go word) in ZA.listArray (0,length xs-1) xs
  where
    go ({cons} x rest) = x : go rest
    go _ = []
\{-# INLINE index_{ty}_{i} #-}
index_{ty}_{i} :: {ty} -> ZNat -> ZNat -> ZNat
index_{ty}_{i} ({hidden} {pat}) i fallback
  | i < 4096, j <- fromIntegral i, j <= snd (ZA.bounds a) = a ZA.! j
  | otherwise = fallback
"
  return text

-- For a final g x (f ...), skip a total scalar computation only when g's
-- zero branch returns the literal zero independently of its second argument.
private def zeroGuard (d : LetDecl .pure) (k : Code .pure) (rhs : String) : EmitM String := do
  unless (← get).packTables do return rhs
  let .const f _ _ := d.value | return rhs
  let .let call (.return out) := k | return rhs
  let .const g _ #[.fvar x,.fvar y] := call.value | return rhs
  unless out == call.fvarId && y == d.fvarId && x != y do return rhs
  let some (.defnInfo info) := (← getEnv).find? f | return rhs
  unless info.safety == .safe do return rhs
  let some gd ← monoDecl? g | return rhs
  let #[a,b] := gd.params | return rhs
  let .code (.let z (.let eq (.cases cs))) := gd.value | return rhs
  let .lit (.nat 0) := z.value | return rhs
  let .const cmp _ #[.fvar l,.fvar r] := eq.value | return rhs
  let #[.alt `Bool.false #[] _, .alt `Bool.true #[] (.return v)] := cs.alts | return rhs
  unless (cmp == `Nat.decEq || cmp == `Nat.beq) && l == a.fvarId && r == z.fvarId &&
      cs.discr == eq.fvarId && v == z.fvarId && (← hsTyM a.type) == "ZNat" &&
      (← hsTyM b.type) == "ZNat" do return rhs
  return s!"if natEq {← useAs x "ZNat"} 0 then 0 else {rhs}"

-- Recognize reverse by singleton append. Verify both recurrences before
-- substituting the linear accumulator loop, including the argument order.
private def linearReverse? (d : Decl .pure) (body : Code .pure) : EmitM (Option String) := do
  let #[w] := d.params | return none
  let .cases cs := body | return none
  let #[.alt nil #[] (.return base), .alt cons #[x,xs] step] := cs.alts | return none
  let .let r (.let z (.let one (.let call (.return out)))) := step | return none
  let .const self _ #[.fvar tail] := r.value | return none
  let .const zero _ #[] := z.value | return none
  let .const push _ #[.fvar hd, .fvar endId] := one.value | return none
  let .const app _ #[.fvar left,.fvar right] := call.value | return none
  unless cs.discr == w.fvarId && base == w.fvarId && self == d.name && tail == xs.fvarId &&
      zero == nil && push == cons && hd == x.fvarId && endId == z.fvarId &&
      left == r.fvarId && right == one.fvarId && out == call.fvarId &&
      (← hsTyM w.type) == typeName cs.typeName &&
      (← ctorFieldTys cons) == ["ZNat",typeName cs.typeName] do return none
  let some ad ← monoDecl? app | return none
  let #[p,q] := ad.params | return none
  let .code (.cases ac) := ad.value | return none
  let #[.alt n0 #[] (.return b),.alt n1 #[a,rest] (.let recCall (.let build (.return res)))] := ac.alts | return none
  let .const f _ #[.fvar u,.fvar v] := recCall.value | return none
  let .const c _ #[.fvar i,.fvar j] := build.value | return none
  unless ac.discr == p.fvarId && n0 == nil && b == q.fvarId && n1 == cons &&
      f == app && u == rest.fvarId && v == q.fvarId && c == cons && i == a.fvarId &&
      j == recCall.fvarId && res == build.fvarId do return none
  return some s!"go {ctorName nil}\n  where\n    go !acc {ctorName nil} = acc\n    go !acc ({ctorName cons} x xs) = go ({ctorName cons} x acc) xs"

mutual
/-- Evaluate small inputs as Word# with a checked carry/high half at every step.
    The first large input or overflow jumps to one shared exact fallback. -/
partial def hsNatKernel (ds : Array (LetDecl .pure)) (exit : Code .pure)
    (ind : Nat) (ret : String) : EmitM String := do
  modify fun s => {s with usesWordKernels := true}
  let mut inputs : Array FVarId := #[]
  let mut bound : Array FVarId := #[]
  let mut slow := ""
  let mut fast := ""
  let mut box := ""
  for d in ds do
    let .const op _ #[.fvar a, .fvar b] := d.value | unreachable!
    for id in [a,b] do
      unless bound.contains id || inputs.contains id do inputs := inputs.push id
    let x ← lookup a
    let y ← lookup b
    let rhs := if op == `Nat.mul then "natMul" else "natAdd"
    let z ← bindT d.fvarId d.binderName "ZNat"
    slow := slow ++ s!"let \{ !{z} = {rhs} {← useAs a "ZNat"} {← useAs b "ZNat"} } in\n{pad ind}"
    noteExpr d.fvarId d.type
    bound := bound.push d.fvarId
    let call := if op == `Nat.mul then s!"timesWord2# {x}# {y}# of \{ (# 0##, {z}# #)"
                else s!"addWordC# {x}# {y}# of \{ (# {z}#, 0# #)"
    fast := fast ++ s!"case {call} ->\n{pad ind}"
    if useCount d.fvarId exit > 0 then box := box ++ s!"let \{ !{z} = NS {z}# } in "
  let mut guards := ""
  for id in inputs do
    guards := guards ++ s!"case {← useAs id "ZNat"} of \{ NS {← lookup id}# ->\n{pad ind}"
  let result ← hsCode exit ind ret
  let fallback := "big_" ++ (← lookup ds[0]!.fvarId)
  let ends := String.join (List.replicate (inputs.size + ds.size) s!"; _ -> {fallback} }")
  return s!"let \{ {fallback} = {slow}{result} } in\n{pad ind}{guards}{fast}{box}{result}{ends}"

/-- Print LCNF code as a Haskell expression whose result has type `ret`. -/
partial def hsCode (c : Code .pure) (ind : Nat) (ret : String) : EmitM String := do
  match c with
  | .let d k =>
    if !(← get).fast then
      let (ds, tail) ← natKernel c
      unless ds.isEmpty do return ← hsNatKernel ds tail ind ret
    -- A decimal string consumed immediately by append needs no intermediate
    -- buffer. Require a single use so no later expression loses its binding.
    if let .const repr _ #[.fvar n] := d.value then
      if repr == `Nat.repr || repr == `Nat.reprFast then
        if let .let dest rest := k then
          if let .const app _ #[.fvar lhs, .fvar rhs] := dest.value then
            if (app == `String.append || app == `String.Internal.append) &&
                rhs == d.fvarId && useCount d.fvarId k == 1 then
              let call := s!"strAppendNat {← useAs lhs "Any"} {← useAs n "ZNat"}"
              noteExpr dest.fvarId dest.type
              let x ← bindT dest.fvarId dest.binderName "Any"
              return s!"let \{ !{x} = {call} } in\n{pad ind}{← hsCode rest ind ret}"
    -- A placeholder write that the loop overwrites at once (`Array.map`) is skipped: the array passes through.
    let d := match d.value with
      | .const `Array.uset _ #[_, .fvar a, .fvar i, _, _] =>
        if useCount d.fvarId k == 1 && onlyOverwrittenAt d.fvarId i k then { d with value := .fvar a #[] } else d
      | _ => d
    match d.value with
    | .const c _ _ =>
      if [`Array.uget, `Array.getInternal, `Array.get!Internal].contains c then
        -- Variables are unique only within a function, so the mark is set or cleared at every read.
        let w := usedAsWord (← get).fast d.fvarId k
        modify fun s => { s with wordGets := if w then s.wordGets.insert d.fvarId
                                              else s.wordGets.erase d.fvarId }
    | _ => pure ()
    -- An element read whose only use is to be pushed (in place) on another array is moved in one
    -- step.
    let st ← get
    let (d, k) := match d.value, k with
      | .const g gu #[_, .fvar src, idx, _], .let d2 k2 =>
        match d2.value with
        | .const `Array.push _ #[t, .fvar arr, .fvar v] =>
          if (g == `Array.uget || g == `Array.getInternal) && v == d.fvarId && arr != d.fvarId
              && src != arr && useCount d.fvarId k2 == 0
              && st.destr.contains (st.cur, d2.fvarId) then
            let fused := if g == `Array.uget then `Zempic.pushUget else `Zempic.pushGetI
            let newArgs : Array (Arg .pure) := #[t, .fvar arr, .fvar src, idx]
            ({ d2 with value := .const fused gu newArgs }, k2)
          else (d, k)
        | _ => (d, k)
      | _, _ => (d, k)
    -- Lean's CSE merges `Array.mkEmpty` calls of different element types into one variable, and the
    -- type on the `let` is only the first one's. Pick an unboxed buffer only if every use agrees.
    match d.value with
    | .const c _ _ =>
      if [`Array.mkEmpty, `Array.emptyWithCapacity, `Array.replicate, `List.toArray, `List.toArrayImpl, `Array.mk].contains c then
        let ks ← useKinds d.fvarId k
        let want ← match d.type.getAppFn, d.type.getAppArgs with
          | .const `Array _, #[elem] => elemKind elem
          | _, _ => pure 0
        if ks.any (· != want) then modify fun s => { s with mixedArrs := s.mixedArrs.insert d.fvarId }
    | _ => pure ()
    let (rhs, ty) ← hsLetValue d.value d.type d.fvarId
    let rhs ← if ty == "ZNat" then cachedRead d.value rhs else pure rhs
    let rhs ← if ty == "ZNat" then zeroGuard d k rhs else pure rhs
    noteExpr d.fvarId d.type
    let x ← bindT d.fvarId d.binderName ty
    noteKnown d
    let lazy := match d.value with | .const c _ _ => fuseProducers.contains c | _ => false
    let bang := if lazy then "" else "!"
    return s!"let \{ {bang}{x} = {rhs} } in\n{pad ind}{← hsCode k ind ret}"
  | .fun d k =>
    for p in d.params do noteExpr p.fvarId p.type
    let ps ← d.params.mapM fun p => bind p.fvarId p.binderName
    let f ← bind d.fvarId d.binderName
    let body ← hsCode d.value (ind + 2) "Any"
    let lam := " ".intercalate ps.toList
    let rest ← hsCode k ind ret
    return closureLet f lam body rest ind
  | .jp d k =>
    let tys ← d.params.toList.mapM (hsTyM ·.type)
    let ps ← d.params.mapM fun p => bindP p
    let ps := (ps.toList.zip tys).map fun (p, t) => s!"({p} :: {t})"
    let j ← bind d.fvarId d.binderName
    modify fun s => { s with jps := s.jps.insert d.fvarId, jpTys := s.jpTys.insert d.fvarId tys }
    let body ← hsCode d.value (ind + 2) ret
    let rest ← hsCode k ind ret
    return s!"let \{ {j} {" ".intercalate ps} =\n{pad (ind + 2)}{body} } in\n{pad ind}{rest}"
  | .jmp j args =>
    let tys := (← get).jpTys[j]?.getD []
    let j ← lookup j
    let args ← args.mapM atomT
    let args := args.toList.zipIdx.map fun (a, i) => coerce a.1 a.2 (tys.getD i "Any")
    return " ".intercalate (j :: args)
  | .return x => useAs x ret
  | .unreach _ => return "error \"leanzempic: unreachable\""
  | .cases cs =>
    -- A test of known numbers has one possible answer: print only that branch.
    if cs.typeName == `Bool then
      if let some b := (← get).knownB[cs.discr]? then
        let want := if b then `Bool.true else `Bool.false
        let mut pick : Option (Code .pure) := none
        for a in cs.alts do
          match a with
          | .alt n _ k => if n == want then pick := some k
          | .default k => if pick.isNone then pick := some k
        if let some k := pick then return ← hsCode k ind ret
    if cs.typeName == `Int then
      -- Int is an Integer: `ofNat n` for non-negative values, `negSucc n` (= -n-1) otherwise.
      let x ← useAs cs.discr "Integer"
      let mut pos : Option String := none
      let mut neg : Option String := none
      let mut dflt : Option String := none
      for a in cs.alts do
        match a with
        | .alt n ps k =>
          let v ← bindT ps[0]!.fvarId ps[0]!.binderName "ZNat"
          let body ← hsCode k (ind + 2) ret
          if n == `Int.ofNat then pos := some s!"let \{ !{v} = intToNat {x} } in\n{pad (ind + 2)}{body}"
          else neg := some s!"let \{ !{v} = intNatAbs ({x} + 1) } in\n{pad (ind + 2)}{body}"
        | .default k => dflt := some (← hsCode k (ind + 2) ret)
      let p := pos.getD (dflt.getD "error \"leanzempic: unreachable\"")
      let n := neg.getD (dflt.getD "error \"leanzempic: unreachable\"")
      return s!"if intIsNeg {x}\n{pad (ind + 1)}then {n}\n{pad (ind + 1)}else {p}"
    noteType cs.typeName
    let dty? := (← get).exprTys[cs.discr]?
    let targs ← match dty? with
      | some e => typeArgsOf e cs.typeName
      | none => pure #[]
    let ty ← if cs.typeName == `Bool then pure "Bool"
      else if cs.typeName == `List then pure "[Any]"
      else if cs.typeName == `Prod then
        pure (let t := (← tyOf cs.discr); if t.startsWith "(" then t else "(Any, Any)")
      else match dty? with
        | some e => instTy e cs.typeName
        | none => genericTy cs.typeName
    let x ← useAs cs.discr ty
    let mut alts : Array String := #[]
    for a in cs.alts do
      match a with
      | .alt n ps k =>
        let pat ←
          if n == `Bool.true then pure "True"
          else if n == `Bool.false then pure "False"
          else if n == `Prod.mk then do
            let (t0, t1) := pairTys ty
            noteExpr ps[0]!.fvarId ps[0]!.type
            noteExpr ps[1]!.fvarId ps[1]!.type
            let a ← bindT ps[0]!.fvarId ps[0]!.binderName t0
            let b ← bindT ps[1]!.fvarId ps[1]!.binderName t1
            pure s!"({a}, {b})"
          else if n == `List.nil then pure "[]"
          else if n == `List.cons then do
            let h ← bind ps[0]!.fvarId ps[0]!.binderName
            let t ← bindT ps[1]!.fvarId ps[1]!.binderName "[Any]"
            pure s!"({h} : {t})"
          else do
            let ftys ← ctorFieldTys n targs
            let mut bs : Array String := #[]
            for p in ps, i in [0:ps.size] do
              noteExpr p.fvarId p.type
              let name ← bindT p.fvarId p.binderName (ftys.getD i "Any")
              if (← get).packTables && cs.alts.size == 1 && (ftys.getD i "").startsWith "ZT_" then
                modify fun st => {st with projections := st.projections.insert name (x,cs.typeName,i)}
              bs := bs.push name
            pure (" ".intercalate (ctorName n :: bs.toList))
        alts := alts.push s!"{pat} ->\n{pad (ind + 2)}{← hsCode k (ind + 2) ret}"
      | .default k => alts := alts.push s!"_ ->\n{pad (ind + 2)}{← hsCode k (ind + 2) ret}"
    let sep := s!";\n{pad (ind + 1)}"
    return s!"case ({x} :: {ty}) of \{\n{pad (ind + 1)}{sep.intercalate alts.toList} }"
end

/-- The parameter names, with a bang on each one whose type is a machine word (`ZNat`, `Word`). -/
def bangWords (tys : List String) (ps : Array String) : Array String :=
  (ps.toList.zip tys).toArray.map fun (p, t) => if t == "ZNat" || t == "Word" then "!" ++ p else p

private def indexWorker (n sig cons : String) : String :=
  s!"\{-# INLINE {n} #-}\n{n} :: {sig}\n" ++
  s!"{n} ({cons} a t) (NS i) = case i of\n" ++
  "  0## -> a\n  _ -> case t of\n" ++
  s!"    {cons} b u -> case i of\n      1## -> b\n      _ -> case u of\n" ++
  s!"        {cons} c v -> case i of\n          2## -> c\n" ++
  s!"          _ -> big_{n} v (NS (minusWord# i 3##))\n" ++
  s!"        _ -> big_{n} u (NS (minusWord# i 2##))\n" ++
  s!"    _ -> big_{n} t (NS (minusWord# i 1##))\n{n} t i = big_{n} t i\n"

/- Recognize a structural right fold over a two-constructor chain. Each step
   reads a record using an invariant environment and a key, then combines
   its Nat fields with the recursive result. Compile just the straight-line
   arithmetic fragment. A failed guard restarts the original exact fold. -/
private structure SmallValue where
  ctor : Option Name
  fields : Array String
  deriving Inhabited

private structure FoldPlan where
  arith : Array (Bool × String × String × String) := #[]
  simplifyZero : Bool := false
  vars : Std.HashMap FVarId SmallValue := {}
  ops : Array String := #[]
  recResult : Option (Name × FVarId × FVarId × SmallValue) := none
  usedRec : Bool := false
  addField : Option String := none

private def scalar (v : String) : SmallValue := ⟨none, #[v]⟩

private def foldArgs (st : FoldPlan) (args : Array (Arg .pure)) : Option (Array SmallValue) :=
  args.mapM fun a => do
    let .fvar id := a | none
    st.vars[id]?

-- Inline at most one layer of arithmetic helpers. Each emitted operation
-- has a separate high-word/carry guard, including intermediate products.
mutual
private partial def planFold (c : Code .pure) (st : FoldPlan) (depth := 0) :
    EmitM (Option (FoldPlan × SmallValue)) := do
  if st.ops.size > 72 then return none
  match c with
  | .return id => return st.vars[id]?.map (st, ·)
  | .cases cs =>
    let #[.alt n ps k] := cs.alts | return none
    let some v := st.vars[cs.discr]? | return none
    unless v.ctor == some n && v.fields.size == ps.size do return none
    let mut vars := st.vars
    for p in ps, f in v.fields do vars := vars.insert p.fvarId (scalar f)
    planFold k {st with vars} depth
  | .let d k =>
    let mut next := st
    let val ← match d.value with
      | .lit (.nat n) => do
        if n > 0xffffffff then return none
        pure (scalar s!"{n}##")
      | .const n _ args => do
        if let some (self,env,tail,r) := st.recResult then
          if n == self then
            unless depth == 0 && !st.usedRec do return none
            let #[.fvar a,.fvar b] := args | return none
            unless a == env && b == tail do return none
            next := {st with usedRec := true, ops := st.ops.push "recurse"}
            pure r
          else
            let some (s,v) ← planCall n args st depth | return none
            next := s
            pure v
        else
          let some (s,v) ← planCall n args st depth | return none
          next := s
          pure v
      | _ => return none
    planFold k {next with vars := next.vars.insert d.fvarId val} depth
  | _ => return none

private partial def planCall (n : Name) (args : Array (Arg .pure)) (st : FoldPlan) (depth : Nat) :
    EmitM (Option (FoldPlan × SmallValue)) := do
  let some vs := foldArgs st args | return none
  if n == `Nat.add || n == `Nat.mul then
    let #[⟨none,#[x]⟩,⟨none,#[y]⟩] := vs | return none
    if st.simplifyZero && (x == "0##" || y == "0##") then
      let value := if n == `Nat.mul then "0##" else if x == "0##" then y else x
      return some (st, scalar value)
    if st.simplifyZero && n == `Nat.mul && (x == "1##" || y == "1##") then
      return some (st, scalar (if x == "1##" then y else x))
    let z := s!"r{st.ops.size}#"
    let op := if n == `Nat.mul then s!"timesWord2# {x} {y} of \{ (# 0##, {z} #)"
              else s!"addWordC# {x} {y} of \{ (# {z}, 0# #)"
    let addField := if n == `Nat.add && st.ops == #["recurse"] then
        if x == "s0#" && y != x then some y else if y == "s0#" && x != y then some x else none
      else none
    return some ({st with ops := st.ops.push op, arith := st.arith.push (n == `Nat.mul,x,y,z), addField}, scalar z)
  if let some (.ctorInfo info) := (← getEnv).find? n then
    unless info.numParams == 0 && info.numFields == vs.size &&
        (← ctorFieldTys n).all (· == "ZNat") do return none
    let mut fs := #[]
    for v in vs do
      let ⟨none,#[x]⟩ := v | return none
      fs := fs.push x
    return some (st, ⟨some n, fs⟩)
  if depth != 0 then return none
  let some d ← monoDecl? n | return none
  let .code body := d.value | return none
  unless d.params.size == vs.size do return none
  let mut vars := {}
  for p in d.params, v in vs do vars := Std.HashMap.insert vars p.fvarId v
  let some (s,v) ← planFold body {st with vars} 1 | return none
  return some ({s with vars := st.vars}, v)
end

private def wordTuple (xs : Array String) : String :=
  "(# " ++ ", ".intercalate xs.toList ++ " #)"

/-- Store eight byte-sized rows, transposed into one word per field. The
private representation is hidden behind the original constructor names.
Packing is bounded and optional. Neither a failed guard nor a machine
with narrow words may expose a truncated value. -/
private def packedData (ty : String) (p : PackedTable) (memo : Option String) : String := Id.run do
  let ids := List.range p.width
  let join := fun xs => " ".intercalate xs
  let fields := join (ids.map fun _ => "!Word")
  let zeros := join (ids.map fun _ => "0##")
  let boxed := join (ids.map fun i => s!"(W# a{i})")
  let pats := join (ids.map fun i => s!"(NS f{i})")
  let check := ids.foldl (fun prev i => s!"(or# {prev} f{i})") "0##"
  let step := join (ids.map fun i => s!"(or# a{i} (uncheckedShiftL# f{i} sh))")
  let acc := join (ids.map fun i => s!"a{i}")
  let pred := memo.map (fun f => s!"(memo_{f} t)") |>.getD "False"
  return s!"data {ty} = {p.empty} | Row_{ty} !{p.rowTy} !{ty} Pack_{ty} Bool\n" ++
    s!"data Pack_{ty} = Miss_{ty} | Hit_{ty} {fields}\n" ++
    s!"pattern {p.entry} :: {p.rowTy} -> {ty} -> {ty}\n" ++
    s!"pattern {p.entry} x xs <- Row_{ty} x xs _ _ where\n" ++
    s!"  {p.entry} x xs = let t = Row_{ty} x xs (pack_{ty} t) {pred} in t\n" ++
    s!"\{-# COMPLETE {p.empty}, {p.entry} #-}\n" ++
    s!"pack_{ty} :: {ty} -> Pack_{ty}\n" ++
    s!"pack_{ty} t | finiteBitSize (0 :: Word) < 64 = Miss_{ty}\n" ++
    s!"          | otherwise = go t 0# {zeros}\n" ++
    s!"  where\n    go _ 64# {acc} = Hit_{ty} {boxed}\n" ++
    s!"    go (Row_{ty} ({p.record} {pats}) xs _ _) sh {acc} = case ltWord# {check} 256## of\n" ++
    s!"      1# -> go xs (sh +# 8#) {step}\n      _ -> Miss_{ty}\n" ++
    s!"    go _ _ {join (ids.map fun _ => "_")} = Miss_{ty}\n"

/-- Only cache predicates built from pure comparisons, pattern matching
and self calls. No array, foreign or higher-order operations qualify. -/
private partial def pureScan (self : Name) : Code .pure → Bool
  | .return _ => true
  | .cases cs => cs.alts.all fun alt => match alt with
    | .alt _ _ k | .default k => pureScan self k
  | .let d k =>
    let ok := match d.value with
      | .lit (.nat _) => true
      | .const n _ _ => n == self || [`Nat.beq, `Nat.decEq, `Bool.true, `Bool.false].contains n
      | _ => false
    ok && pureScan self k
  | _ => false

private def registerPacked (table recName : Name) (entry : String) (width : Nat) :
    EmitM (Option String) := do
  unless (← get).packTables && width > 0 && width <= 8 do return none
  let some (.inductInfo ti) := (← getEnv).find? table | return none
  let some (.ctorInfo ci) := (← getEnv).find? recName | return none
  let [empty,more] := ti.ctors | return none
  unless ti.numParams == 0 && ci.numParams == 0 && ctorName more == entry &&
      (← ctorFieldTys empty).isEmpty do return none
  let ty := typeName table
  let layout := {empty := ctorName empty, entry, record := ctorName recName,
                 rowTy := typeName ci.induct, width : PackedTable}
  modify fun s => {s with packed := s.packed.insert ty layout}
  return some ty

-- Bound each intermediate in the arithmetic DAG, including expressions
-- which are not returned. One OR test then guards the entire straight-line
-- block. The ordinary checked worker remains available for larger operands.
private def boundedBlock? (plan : FoldPlan) (output checked : String) : Option String := do
  unless plan.arith.size >= 16 do failure
  let mut bounds : Std.HashMap String Nat := {}
  let mut inputs : List String := []
  let mut bindings := #[]
  for (mul,x,y,z) in plan.arith do
    for arg in [x,y] do
      unless bounds.contains arg do
        if arg.endsWith "##" then
          let some v := (arg.dropEnd 2).toString.toNat? | failure
          bounds := bounds.insert arg v
        else
          unless arg.startsWith "s" || arg.startsWith "f" do failure
          inputs := arg :: inputs
          bounds := bounds.insert arg (2^30-1)
    let n := if mul then bounds[x]! * bounds[y]! else bounds[x]! + bounds[y]!
    if n >= 2^64 then failure
    bounds := bounds.insert z n
    let op := if mul then "timesWord#" else "plusWord#"
    bindings := bindings.push s!"{z} = {op} {x} {y}"
  let mask := inputs.foldl (fun a x => s!"(or# {x} {a})") "0##"
  return s!"case finiteBitSize (0 :: Word) == 64 && isTrue# (ltWord# {mask} 1073741824##) of \{ True -> let \{ {"; ".intercalate bindings.toList} } in {output}; _ -> {checked} }"

-- Identify an associative composition on the live components. For affine
-- maps (a,b) <> (u,v) = (a*u, a*v+b). For unit upper triangular matrices
-- (a,b,c) <> (u,v,w) = (a+u, b+v+a*w, c+w). In both cases the initial
-- record is the identity. Accumulate the prefix on the LEFT, preserving
-- order even when successive elements do not commute.
private def prefixFold? (plan : FoldPlan) (init out : SmallValue)
    (nil cons bindings input fail : String) : Option String := do
  let some ctor := init.ctor | failure
  let active := (Array.range out.fields.size).filter fun i =>
    out.fields[i]! != s!"s{i}#" && !(init.fields[i]! == "0##" && out.fields[i]! == "0##")
  let seed := active.map fun i => init.fields[i]!
  let res := active.map fun i => out.fields[i]!
  let vars := active.map fun i => s!"s{i}#"
  let field := fun (x : String) => x.startsWith "f"
  let mut args := ""
  let mut body := ""
  let mut large := ""
  let mut asPattern := ""
  if let #[scale,bias] := vars then
    unless seed == #["1##","0##"] do failure
    let (factor,ops) ← match plan.arith.toList with
      | (false,x,"1##",r) :: rest => do
        unless field x do failure
        pure (s!"(plusWord# {x} 1##)", (r,rest))
      | (true,x,_,_) :: _ => do
        unless field x do failure
        pure (x,(x,plan.arith.toList))
      | _ => none
    let (m,[(true,p,q,u),(true,r,s,v),(false,t,b,w)]) := ops | failure
    unless p == m && r == m && q == scale && s == bias && t == v && field b &&
        res == #[u,w] do failure
    args := "a b"
    -- If a prefix outgrows a word, resume at this element with Naturals.
    -- An out-of-range key still requires the original table lookup.
    let resume := "large word (NS a) (NS b)"
    asPattern := "word@"
    body := s!"case timesWord2# a {factor} of \{ (# 0##, x #) -> " ++
      s!"case timesWord2# a {b} of \{ (# 0##, y #) -> " ++
      s!"case addWordC# b y of \{ (# z, 0# #) -> go rest x z; _ -> {resume} }; _ -> {resume} }; _ -> {resume} }"
    let result := init.fields.mapIdx fun idx f =>
      if idx == active[0]! then "a" else if idx == active[1]! then "b" else s!"(NS {f})"
    large := s!"          large {nil} a b = {ctorName ctor} {" ".intercalate result.toList}\n" ++
      s!"          large ({cons} (NS ix) rest) !a !b | isTrue# (ltWord# ix 8##) =\n" ++
      s!"            let \{ {bindings} } in large rest (natMul a (NS {factor})) (natAdd b (natMul a (NS {b})))\n" ++
      s!"          large _ _ _ = {fail}\n"
  else
    let #[i,j,k] := vars | failure
    unless seed == #["0##","0##","0##"] do failure
    let #[(false,p,u,x),(true,q,r,y),(false,s,t,z),(false,v,w,h)] := plan.arith | failure
    unless ((p == i && u == q) || (u == i && p == q)) && field q && r == k && s == j && t == y &&
        v == k && field w && res == #[x,z,h] do failure
    args := "a b c"
    body := s!"case addWordC# a {q} of \{ (# x, 0# #) -> " ++
      s!"case timesWord2# a {w} of \{ (# 0##, y #) -> " ++
      s!"case addWordC# b y of \{ (# z, 0# #) -> " ++
      s!"case addWordC# c {w} of \{ (# d, 0# #) -> go rest x z d; _ -> {fail} }; _ -> {fail} }; _ -> {fail} }; _ -> {fail} }"
  let mut values := init.fields
  for i in active, x in ["a","b","c"] do values := values.set! i x
  let boxed := " ".intercalate (values.toList.map fun x => s!"(NS {x})")
  let ignored := " ".intercalate (List.replicate active.size "_")
  return s!"      let go {nil} {args} = {ctorName ctor} {boxed}\n" ++
    s!"          go {asPattern}({cons} (NS ix) rest) {args} | isTrue# (ltWord# ix 8##) =\n" ++
    s!"            let \{ {bindings} } in {body}\n          go _ {ignored} = {fail}\n" ++ large ++
    s!"      in go {input} {" ".intercalate seed.toList}\n"

private def smallFold? (d : Decl .pure) (body : Code .pure) (ps : Array String)
    (ret : String) : EmitM (Option String) := do
  if (← get).fast then return none
  let #[env,w] := d.params | return none
  let .cases cs := body | return none
  unless cs.discr == w.fvarId do return none
  let #[.alt nil #[] base, .alt cons #[key,tail] step] := cs.alts | return none
  let .let read (.cases fields) := step | return none
  let .const getEntry _ #[.fvar t,.fvar i] := read.value | return none
  unless t == env.fvarId && i == key.fvarId && fields.discr == read.fvarId do return none
  let #[.alt record params combine] := fields.alts | return none
  let some helper ← monoDecl? getEntry | return none
  let .code lookupBody := helper.value | return none
  let some entry ← indexCtor? helper lookupBody | return none
  let .cases tableCases := lookupBody | return none
  unless (← hsTyM w.type) == typeName cs.typeName &&
      (← declRetM helper) == typeName fields.typeName do return none
  let #[a,b] := helper.params | return none
  unless (← hsTyM a.type) == (← hsTyM env.type) && (← hsTyM b.type) == "ZNat" &&
      (← ctorFieldTys cons) == ["ZNat", ← hsTyM w.type] &&
      (← ctorFieldTys record) == List.replicate params.size "ZNat" do return none
  let some (init,v) ← planFold base {} | return none
  let size := v.fields.size
  unless init.ops.isEmpty && size > 0 && size <= 12 do return none
  if let some n := v.ctor then
    let .ctor _ _ ty _ ← resolve n d.type | return none
    unless ty == ret do return none
  else unless ret == "ZNat" do return none
  let recVars := (Array.range size).map fun j => s!"s{j}#"
  let mut st : FoldPlan := {recResult := some (d.name,t,tail.fvarId,{v with fields := recVars})}
  let mut pats := #[]
  for p in params, j in [:params.size] do
    let x := s!"f{j}#"
    st := {st with vars := st.vars.insert p.fvarId (scalar x)}
    pats := pats.push (if useCount p.fvarId combine == 0 then "_" else s!"(NS {x})")
  let some (plan,out) ← planFold combine st | return none
  unless plan.usedRec && out.ctor == v.ctor && out.fields.size == size do return none
  let packed ← if size <= 4 then registerPacked tableCases.typeName record entry params.size else pure none
  -- For a scalar sum, associativity allows a strict tail loop. Carry or
  -- a large field still restarts from the original argument, not the suffix.
  if let some field := plan.addField then
    if plan.ops.size == 2 && out.ctor.isNone && out.fields == #["r1#"] then
      let fail := "big_" ++ fnName d.name ++ " " ++ " ".intercalate ps.toList
      -- Pull two invariant entries out of the loop. Beyond them, pass the
      -- remaining table and residual index to the unmodified lookup.
      if let some j := (Array.range params.size).find? (fun j => field == s!"f{j}#") then
        if let some ty := packed then
          let cols := " ".intercalate ((Array.replicate params.size "_").set! j "(W# bits)").toList
          return some <| s!"case {ps[0]!} of\n" ++
            s!"    Row_{ty} _ _ (Hit_{ty} {cols}) _ -> go bits {ps[1]!} {v.fields[0]!}\n" ++
            s!"    _ -> {fail}\n  where\n    go _ {ctorName nil} acc = NS acc\n" ++
            s!"    go bits ({ctorName cons} (NS i) rest) acc = case ltWord# i 8## of\n" ++
            "      1# -> case addWordC# (and# (uncheckedShiftRL# bits (word2Int# i *# 8#)) 255##) acc of\n" ++
            s!"        (# r, 0# #) -> go bits rest r\n        _ -> {fail}\n      _ -> {fail}\n" ++
            s!"    go _ _ _ = {fail}"
        let pat := fun x =>
          let fields := (Array.replicate params.size "_").set! j s!"(NS {x})"
          s!"({ctorName record} {" ".intercalate fields.toList})"
        let start := s!"{entry} {pat "x"} ({entry} {pat "y"} xs)"
        return some <| s!"case {ps[0]!} of \{ {start} -> go x y xs {ps[1]!} {v.fields[0]!}; _ -> {fail} }\n" ++
          s!"  where\n    go _ _ _ {ctorName nil} acc = NS acc\n" ++
          s!"    go x y xs ({ctorName cons} key rest) acc =\n" ++
          "      let step delta = case addWordC# delta acc of\n" ++
          s!"            (# r, 0# #) -> go x y xs rest r\n            _ -> {fail}\n" ++
          "      in case key of\n        NS 0## -> step x\n        NS 1## -> step y\n" ++
          s!"        NS i -> case big_{fnName getEntry} xs (NS (minusWord# i 2##)) of\n" ++
          s!"          {pat "z"} -> step z\n          _ -> {fail}\n        _ -> {fail}"
      return some <| s!"go {ps[1]!} {v.fields[0]!}\n  where\n" ++
        s!"    go {ctorName nil} acc = NS acc\n" ++
        s!"    go ({ctorName cons} key rest) acc = case {fnName getEntry} {ps[0]!} key of \{\n" ++
        s!"      {ctorName record} {" ".intercalate pats.toList} -> case addWordC# {field} acc of \{\n" ++
        s!"        (# r, 0# #) -> go rest r; _ -> {fail} }; _ -> {fail} }"
  let ok := fun xs => wordTuple (#["1##"] ++ xs)
  let bad := wordTuple (Array.replicate (size+1) "0##")
  let mut expr := ok out.fields
  for op in plan.ops.reverse do
    let test := if op == "recurse" then s!"go rest of \{ {ok recVars}" else op
    if op == "recurse" && plan.ops[0]? == some "recurse" && (← get).packTables then
      if let some fast := boundedBlock? plan (ok out.fields) expr then
        modify fun state => {state with usesBounded := true}
        expr := fast
    expr := s!"case {test} ->\n        {expr}; _ -> {bad} }"
  let boxed := " ".intercalate (recVars.toList.map fun x => s!"(NS {x})")
  let result := match v.ctor with | some n => ctorName n ++ " " ++ boxed | none => boxed
  let args := " ".intercalate ps.toList
  let slow := "big_" ++ fnName d.name
  if let some ty := packed then
    let used := (List.range params.size).filter (fun j => pats[j]! != "_")
    let cols := " ".intercalate ((List.range params.size).map fun j =>
        if used.contains j then s!"(W# col{j})" else "_")
    let bindings := "; ".intercalate (used.map fun j =>
        s!"f{j}# = and# (uncheckedShiftRL# col{j} (word2Int# ix *# 8#)) 255##")
    let render := fun (expr : String) =>
      s!"      let go {ctorName nil} = {ok v.fields}\n" ++
      s!"          go ({ctorName cons} (NS ix) rest) = case ltWord# ix 8## of\n" ++
      s!"            1# -> let \{ {bindings} } in\n              {expr.replace "\n" "\n      "}\n" ++
      s!"            _ -> {bad}\n          go _ = {bad}\n" ++
      s!"      in case go {ps[1]!} of \{ {ok recVars} -> {result}; _ -> {slow} {args} }\n"
    -- A zero column can force an accumulator to stay zero throughout the
    -- fold. Start with all zero initial fields and drop assumptions until
    -- the step preserves every remaining one. Guard at the table boundary.
    let forward := fun p o => prefixFold? p v o (ctorName nil) (ctorName cons) bindings ps[1]! (slow ++ " " ++ args)
    let mut branches := ""
    if used.length <= 4 && size > 1 && plan.ops.size >= 6 then
      let mut variants : List (Nat × String) := []
      for i in used do
        for j in used do
          if j < i then continue
          let mut zero := (Array.range size).filter (fun k => v.fields[k]! == "0##")
          for _ in [:size+1] do
            let mut spec := {st with simplifyZero := true}
            for col in [i,j] do
              spec := {spec with vars := spec.vars.insert params[col]!.fvarId (scalar "0##")}
            let vars := recVars.mapIdx (fun k x => if zero.contains k then "0##" else x)
            spec := {spec with recResult := some (d.name,t,tail.fvarId,{v with fields := vars})}
            let some (sp,o) ← planFold combine spec | break
            let keep := zero.filter fun k => o.fields[k]! == "0##"
            if keep.size < zero.size then
              zero := keep
              continue
            let direct := forward sp o
            if direct.isNone && (zero.isEmpty || sp.ops.size + 3 > plan.ops.size) then break
            let mut body := ok o.fields
            for op in sp.ops.reverse do
              let test := if op == "recurse" then s!"go rest of \{ {ok recVars}" else op
              body := s!"case {test} ->\n        {body}; _ -> {bad} }"
            let guard := if i == j then s!"col{i}" else s!"(or# col{i} col{j})"
            let code := s!"      | isTrue# (eqWord# {guard} 0##) ->\n" ++ direct.getD (render body)
            variants := (if direct.isSome then 0 else sp.ops.size,code) :: variants
            break
      branches := String.join (((variants.mergeSort fun a b => a.1 <= b.1).take 4).map Prod.snd)
    let defaultCase := if branches.isEmpty then " ->\n" else "\n" ++ branches ++ "      | otherwise ->\n"
    return some <| s!"case {ps[0]!} of\n    Row_{ty} _ _ (Hit_{ty} {cols}) _" ++
      defaultCase ++ (forward plan out).getD (render expr) ++ s!"    _ -> {slow} {args}"
  return some <| s!"case go {ps[1]!} of \{ {ok recVars} -> {result}; _ -> {slow} {args} }\n" ++
    s!"  where\n    go {ctorName nil} = {ok v.fields}\n" ++
    s!"    go ({ctorName cons} key rest) = case {fnName getEntry} {ps[0]!} key of \{\n" ++
    s!"      {ctorName record} {" ".intercalate pats.toList} ->\n        {expr}; _ -> {bad} }"

register_option zempic.typedCore : Bool := {
  defValue := true
  descr := "lower supported natural-number calls through the typed core"
}

/-- Try the typed core before ordinary code generation. Only enter for
callback applications and canonical Nat recursion. Resolve globals before
publishing dependencies, so a rejected plan leaves the queue untouched. -/
private def coreBody? (d : Decl .pure) (body : Code .pure)
    (ps : Array String) (ptys : List String) (ret : String) : EmitM (Option String) := do
  unless zempic.typedCore.get (← getOptions) do return none
  let .let first k := body | return none
  match first.value with
  | .fvar .. => pure ()
  | .lit (.nat 0) =>
    unless (HigherOrder.Bridge.splitNat first.fvarId k).isSome do return none
  | _ => return none
  unless ret == "ZNat" do return none
  let mut xs : HigherOrder.Bridge.Locals := []
  let mut bindings := ""
  for p in d.params, arg in ps, actual in ptys, i in [:d.params.size] do
    let some t := HigherOrder.Bridge.paramTy p.type | return none
    let value ← match t with
      | .nat =>
        unless actual == "ZNat" do return none
        pure arg
      | .arrow .. =>
        unless actual == "Any" do return none
        pure s!"(zu {arg} :: {HigherOrder.Bridge.hsTy t})"
    xs := (p.fvarId,t)::xs
    bindings := bindings ++ s!"let \{ slot{i} = {value} } in "
  let labels := (Own.consts body {}).toList.filter (fun n => n != `Nat.decEq && n != `Nat.sub)
  let some plan := HigherOrder.Bridge.plan labels xs body | return none
  for n in labels do
    if (primitive? n).isSome then return none
    let some callee ← monoDecl? n | return none
    let .code _ := callee.value | return none
    let #[p] := callee.params | return none
    unless p.type.isConstOf `Nat && declRetBasic callee == "ZNat" do return none
  let fast := (← get).fast
  let some expr := HigherOrder.Bridge.render (fun n => (natLiteral fast n).1)
      (labels.map fnName) xs.length plan.code | return none
  for n in labels do request n
  return some ("{- typed core -} " ++ bindings ++ expr)

/-- Print one declaration as a typed Haskell function. -/
def hsDecl (d : Decl .pure) : EmitM String := do
  let .code body := d.value | return ""
  modify fun s => { s with known := {}, knownB := {} }
  let ps ← d.params.mapM bindP
  let n := fnName d.name
  let ret ← declRetM d
  let ptys ← d.params.toList.mapM (hsTyM ·.type)
  let sig := " -> ".intercalate (ptys ++ [ret])
  if let some expr ← coreBody? d body ps ptys ret then
    let args := " ".intercalate (bangWords ptys ps).toList
    return s!"{n} :: {sig}\n{n} {args} =\n  {expr}\n"
  let text ← hsCode body 1 ret
  -- A `ZNat`/`Word` parameter is always an evaluated value (every `let` is strict). The bang tells GHC to
  -- pass it unboxed even when the function returns it as it is (a loop whose accumulator is the result).
  let bps := bangWords ptys ps
  let args := " ".intercalate bps.toList
  let fallback := s!"big_{n} :: {sig}\nbig_{n} {args} =\n  let \{ {n} = big_{n} } in\n  {text}\n"
  -- Expose the first bucket test to the caller. GHC can share the head
  -- comparison between contains and replace. Recursive calls inside the
  -- wrapper refer to the original worker, so expansion stops after one step.
  -- No assumptions about the hash function, equality or key type are needed.
  if (← get).fast && !ps.isEmpty then
    let bucket := [`Std.DHashMap.Internal.AssocList.contains,
      `Std.DHashMap.Internal.AssocList.replace, `Std.DHashMap.Internal.AssocList.getD]
    if bucket.any (fun c => c.isPrefixOf d.name) then
      let (cost, calls) := sizeCalls body (0, #[])
      if cost ≤ 48 && calls.contains d.name then
        return s!"\{-# INLINE {n} #-}\n{n} :: {sig}\n{n} {args} =\n  let \{ {n} = big_{n} } in\n  {text}\n\n{fallback}"
    if (`Std.DHashMap.Internal.Raw₀.insert).isPrefixOf d.name then
      let (cost, calls) := sizeCalls body (0, #[])
      if cost ≤ 96 && !calls.contains d.name then
        return s!"\{-# INLINE {n} #-}\n{n} :: {sig}\n{n} {args} =\n{pad 1}{text}\n"
  unless (← get).fast do
    if let some rev ← linearReverse? d body then
      return s!"{n} :: {sig}\n{n} = {rev}\n"
    if let some cons ← indexCtor? d body then
      modify fun s => {s with usesWordKernels := true}
      return indexWorker n sig cons ++ fallback
    if let some worker ← smallFold? d body ps ret then
      modify fun s => {s with usesWordKernels := true}
      -- Inline the wrapper so a caller can consume record fields directly.
      let pragma := if ret == "ZNat" && !(← get).packTables then "" else s!"\{-# INLINE {n} #-}\n"
      return s!"{pragma}{n} :: {sig}\n{n} {args} =\n  {worker}\n\n{fallback}"
  let some h ← hoistPlan d body
    | return s!"{n} :: {sig}\n{n} {" ".intercalate bps.toList} =\n{pad 1}{text}\n"
  -- A loop over an unshared array: `n` checks once that the array is a live buffer and runs the worker on
  -- the raw buffer; if it is not, the ordinary code `n_slow` runs one step, and its recursive calls come
  -- back to `n`, which checks again (a lazy handle becomes a live buffer at its first write).
  let hb := s!"HB {h.hty}"
  let args := " ".intercalate ps.toList
  let arr := hoistExtract ps[h.kidx]! h.path h.cells
  modify fun s => { s with hoist := some h }
  let ps2 ← d.params.mapM bindP
  let fast ← hsCode body 1 ret
  modify fun s => { s with hoist := none }
  return s!"{n} :: {sig}\n{n} {args} =\n{pad 1}aHoist{h.kind} {arr} (\\hb -> {n}{h.suffix} hb {args}) ({n}_slow {args})\n\n" ++
    s!"{n}_slow :: {sig}\n{n}_slow {" ".intercalate bps.toList} =\n{pad 1}{text}\n\n" ++
    s!"{n}{h.suffix} :: {hb} -> {sig}\n{n}{h.suffix} !hb {" ".intercalate (ps2.toList.map ("!" ++ ·))} =\n{pad 1}{fast}\n"

/-- Print the copy of `d` whose parameters `ks` are fixed to literals. It takes only the other
parameters; `INLINE` lets GHC splice the chain of copies of an unrolled loop into straight-line
code. A copy of a loop over an unshared array is hoisted like the loop itself (see `hsDecl`). -/
def hsVariant (d : Decl .pure) (ks : Array (Option Nat)) : EmitM String := do
  let .code body := d.value | return ""
  -- Bind the parameters; the fixed ones become literals, the others the copy's arguments.
  let prepare : EmitM (List String × Array String × String) := do
    modify fun s => { s with known := {}, knownB := {} }
    let ps ← d.params.mapM bindP
    let tys ← d.params.toList.mapM (hsTyM ·.type)
    let mut sig : List String := []
    let mut names : Array String := #[]
    let mut pre := ""
    for p in d.params, k in ks, nm in ps, t in tys do
      match k with
      | some v =>
        -- The fixed parameter is bound below as a `ZNat` whatever its declared type: a polymorphic
        -- parameter is `Any`, and its uses would otherwise skip the cast (`zo`) to `Any`.
        modify fun s => { s with known := s.known.insert p.fvarId v, tys := s.tys.insert p.fvarId "ZNat" }
        pre := pre ++ s!"let \{ !{nm} = ({v} :: ZNat) } in\n{pad 1}"
      | none =>
        sig := sig ++ [t]
        names := names.push nm
    return (sig, names, pre)
  let (sig, names, pre) ← prepare
  let ret ← declRetM d
  let n := variantName d.name ks
  let args := " ".intercalate names.toList
  let text ← hsCode body 1 ret
  let some h ← hoistPlan d body
    | return s!"{n} :: {" -> ".intercalate (sig ++ [ret])}\n{n} {args} =\n{pad 1}{pre}{text}\n\{-# INLINABLE {n} #-}\n"
  let (_, names2, pre2) ← prepare
  modify fun s => { s with hoist := some h }
  let fast ← hsCode body 1 ret
  modify fun s => { s with hoist := none }
  let hb := s!"HB {h.hty}"
  let full := " -> ".intercalate (sig ++ [ret])
  -- the array is one of the copy's arguments (a fixed parameter is a number)
  let mut arrArg : Option String := none
  let mut idx := 0
  for k in ks, i in [0:ks.size] do
    if k.isNone then
      if i == h.kidx then arrArg := names[idx]?
      idx := idx + 1
  let some arrName := arrArg | return s!"{n} :: {full}\n{n} {args} =\n{pad 1}{pre}{text}\n\{-# INLINABLE {n} #-}\n"
  let arr := hoistExtract arrName h.path h.cells
  return s!"{n} :: {full}\n{n} {args} =\n{pad 1}aHoist{h.kind} {arr} (\\hb -> {n}{h.suffix} hb {args}) ({n}_slow {args})\n\{-# INLINABLE {n} #-}\n\n" ++
    s!"{n}_slow :: {full}\n{n}_slow {args} =\n{pad 1}{pre}{text}\n\n" ++
    s!"{n}{h.suffix} :: {hb} -> {full}\n{n}{h.suffix} !hb {" ".intercalate (names2.toList.map ("!" ++ ·))} =\n{pad 1}{pre2}{fast}\n"

/-! ## Core-notation printer (for reading; GHC cannot ingest this) -/

/-- An argument in the Core dump. -/
def coreAtom : Arg .pure → EmitM String := atom

/-- A `let` right-hand side in the Core dump. -/
def coreLetValue : LetValue .pure → EmitM String
  | .lit (.nat n) => return s!"{n}"
  | .lit (.str s) => return hsStr s
  | .lit _ => return "<lit>"
  | .erased => return "@erased"
  | .fvar f args => do return " ".intercalate ((← lookup f) :: (← args.mapM atom).toList)
  | .proj t i x => do return s!"{← lookup x}.{i} @{t}"
  | .const c _ args => do
    let args := (← args.mapM atom).filter (· != "erased")
    let h := if (← getEnv).isConstructor c then ctorName c else fnName c
    return " ".intercalate (h :: args.toList)

mutual
/-- Print LCNF code in Core notation (for reading; GHC cannot ingest it). -/
partial def coreCode (c : Code .pure) (ind : Nat) : EmitM String := do
  match c with
  | .let d k =>
    let rhs ← coreLetValue d.value
    let x ← bind d.fvarId d.binderName
    return s!"case {rhs} of {x} \{ __DEFAULT ->\n{pad (ind + 1)}{← coreCode k (ind + 1)} }"
  | .fun d k =>
    let ps ← d.params.mapM fun p => bind p.fvarId p.binderName
    let f ← bind d.fvarId d.binderName
    let body ← coreCode d.value (ind + 2)
    let rest ← coreCode k ind
    let lam := " ".intercalate ps.toList
    return s!"let \{ {f} = \\ {lam} ->\n{pad (ind + 2)}{body} } in\n{pad ind}{rest}"
  | .jp d k =>
    let ps ← d.params.mapM fun p => bind p.fvarId p.binderName
    let j ← bind d.fvarId d.binderName
    let body ← coreCode d.value (ind + 2)
    let rest ← coreCode k ind
    let params := " ".intercalate ps.toList
    return s!"join \{ {j} {params} =\n{pad (ind + 2)}{body} } in\n{pad ind}{rest}"
  | .jmp j args =>
    return " ".intercalate ("jump" :: (← lookup j) :: (← args.mapM atom).toList)
  | .return x => lookup x
  | .unreach _ => return "@unreachable"
  | .cases cs =>
    let x ← lookup cs.discr
    let mut alts : Array String := #[]
    for a in cs.alts do
      match a with
      | .alt n ps k =>
        let bs ← ps.mapM fun p => bind p.fvarId p.binderName
        let body ← coreCode k (ind + 2)
        alts := alts.push s!"{" ".intercalate (ctorName n :: bs.toList)} ->\n{pad (ind + 2)}{body}"
      | .default k => alts := alts.push s!"__DEFAULT ->\n{pad (ind + 2)}{← coreCode k (ind + 2)}"
    let sep := s!";\n{pad (ind + 1)}"
    return s!"case {x} of wild \{\n{pad (ind + 1)}{sep.intercalate alts.toList} }"
end

/-- Print one declaration in Core notation. -/
def coreDecl (d : Decl .pure) : EmitM String := do
  let .code body := d.value | return ""
  let ps ← d.params.mapM fun p => bind p.fvarId p.binderName
  let lam := if ps.isEmpty then "" else s!"\\ {" ".intercalate ps.toList} ->\n{pad 2}"
  return s!"{fnName d.name} [Arity={ps.size}] =\n{pad 1}{lam}{← coreCode body 2}\n"

/-! ## Whole-module output -/

/-- Printed output of one module. -/
structure Output where
  /-- The Haskell module text. -/
  haskell : String
  /-- The Core-notation dump. -/
  core : String
  /-- The code contains Lean's own list loops (`map`, `filter`, `foldl`, ...) and none of the fusion
  combinators: `zempic.fuse` was off, and turning it on would let GHC fuse them. -/
  fusible : Bool := false

/-- The Haskell `data` declaration for Lean inductive `t`. A generic inductive becomes a
polymorphic Haskell type with strict fields (`data ZT_MProd a0 a1 = ZC_MProd_mk !a0 !a1`), so every
instantiation has the same layout and GHC unboxes the fields wherever the types are known. -/
def dataDecl (t : Name) : EmitM String := do
  match (← getEnv).find? t with
  | some (.inductInfo v) =>
    let k := (typeParamMask v).foldl (fun n b => if b then n + 1 else n) 0
    let tyvars := (List.range k).map (s!"a{·}")
    -- A parameter used by no field would otherwise be kind-generalized, and `T Any` then fails.
    let kinded := tyvars.map (s!"({·} :: Type)")
    let mut cs : Array String := #[]
    for c in v.ctors do
      if let some (.ctorInfo _) := (← getEnv).find? c then
        let fields := (← ctorFieldTys c tyvars.toArray).map (s!"!{paren ·}")
        cs := cs.push (" ".intercalate (ctorName c :: fields))
    let head := " ".intercalate (typeName t :: kinded)
    return s!"data {head} = {" | ".intercalate cs.toList}\n"
  | _ => unsupported s!"type {t}"; return ""

-- A membership scan over optional leading Nat keys. Require both recursive
-- calls to advance exactly one row, with the original key.
private def membership? (d : Decl .pure) (body : Code .pure) :
    EmitM (Option (String × String × String × String × String)) := do
  let #[i,t] := d.params | return none
  let .cases rows := body | return none
  let #[.alt nil #[] (.let no (.return v)), .alt add #[l,_,rs] (.cases keys)] := rows.alts | return none
  let .const `Bool.false _ #[] := no.value | return none
  let #[.alt _ #[] skip, .alt sym #[j,_] (.let eq (.cases cond))] := keys.alts | return none
  let .const cmp _ #[.fvar a,.fvar b] := eq.value | return none
  let #[.alt `Bool.false #[] miss,.alt `Bool.true #[] (.return yes)] := cond.alts | return none
  for branch in [skip,miss] do
    let .let call (.return result) := branch | return none
    let .const f _ #[.fvar k,.fvar tail] := call.value | return none
    unless f == d.name && k == i.fvarId && tail == rs.fvarId && result == call.fvarId do return none
  let ty := typeName rows.typeName
  let key := typeName keys.typeName
  unless rows.discr == t.fvarId && no.fvarId == v && keys.discr == l.fvarId &&
      (cmp == `Nat.beq || cmp == `Nat.decEq) && a == i.fvarId && b == j.fvarId &&
      cond.discr == eq.fvarId && yes == eq.fvarId && (← hsTyM i.type) == "ZNat" &&
      (← hsTyM t.type) == ty && (← ctorFieldTys sym) == ["ZNat",key] &&
      (← ctorFieldTys add) == [key,key,ty] do return none
  return some (ty, key, ctorName nil, ctorName add, ctorName sym)

-- Keep the mask lazy so constructing or taking the tail stays O(1).
private def membershipData (ty key nil add sym : String) : String :=
  s!"data {ty} = {nil} | Indexed_{ty} !{key} !{key} !{ty} Word
pattern {add} l r xs <- Indexed_{ty} l r xs _ where
  {add} l r xs = let t = Indexed_{ty} l r xs (mask_{ty} t) in t
\{-# COMPLETE {add}, {nil} #-}
mask_{ty} t = loop t 0##
  where
    loop {nil} acc = W# acc
    loop (Indexed_{ty} ({sym} (NS i) _) _ rest _) acc
      | finiteBitSize (0 :: Word) == 64 && isTrue# (ltWord# i 64##) = loop rest (or# acc (uncheckedShiftL# 1## (word2Int# i)))
    loop (Indexed_{ty} _ _ rest _) acc = loop rest acc
"

private def membershipFn (ty f original : String) : String :=
  s!"{f} :: ZNat -> {ty} -> Bool
\{-# INLINE {f} #-}
{f} (NS i) (Indexed_{ty} _ _ _ (W# mask))
  | finiteBitSize (0 :: Word) == 64 && isTrue# (ltWord# i 64##) =
    isTrue# (eqWord# (and# (uncheckedShiftRL# mask (word2Int# i)) 1##) 1##)
{f} i rs = fallback_{f} i rs
fallback_{f} = {f}
  where
    {original.replace "\n" "\n    "}
"

/-- Batch mode adds ordered, strict scalar maps alongside the normal exact
    entry points. The argument tuples keep all inputs to a call together. -/
private def batchDecl (d : Decl .pure) : EmitM String := do
  let ret ← declRetM d
  unless ret == "ZNat" || ret == "Bool" do return ""
  if d.params.isEmpty || d.params.size > 62 then return ""
  let tys ← d.params.toList.mapM (hsTyM ·.type)
  let xs := (List.range tys.length).map (s!"x{·}")
  let n := fnName d.name
  return s!"batch_{n} :: Int -> [({", ".intercalate tys})] -> [{ret}]\n" ++
    s!"batch_{n} grain = Batch.mapBatch grain (\\({", ".intercalate xs}) -> {n} {" ".intercalate xs})\n"

/-- Compile `roots` and everything they reach into one Haskell module plus a Core-notation dump. -/
def emitModule (modName : String) (roots : Array Name) (natMod : String := "Zempic.Nat.Exact")
    (fast : Bool := false) (batch : Bool := false) : CoreM Output := do
  let act : EmitM Output := do
    for r in roots do request r
    let mut hs : Array String := #[]
    let mut api : Array String := #[]
    let mut core : Array String := #[]
    let mut i := 0
    let mut vi := 0
    let mut masks : Array ((String × String × String × String × String) × String × Nat) := #[]
    while i < (← get).queue.size || vi < (← get).vqueue.size do
      if i < (← get).queue.size then
        let n := (← get).queue[i]!
        i := i + 1
        match ← monoDecl? n with
        | some d =>
          modify fun st => { st with cur := n }
          if (← get).packTables && d.params.size == 1 && (← declRetM d) == "Bool" then
            if let .code body := d.value then
              if pureScan n body then
                let ty ← hsTyM d.params[0]!.type
                modify fun st => {st with scans := st.scans.push (ty, fnName n, hs.size)}
          if (← get).packTables && d.params.size == 2 && (← declRetM d) == "Bool" then
            if let .code body := d.value then
              if let some m ← membership? d body then
                masks := masks.push (m,fnName n,hs.size)
          let text ← hsDecl d
          if !text.isEmpty then api := api.push (fnName n)
          hs := hs.push text
          if batch && roots.contains n then
            let wrapper ← batchDecl d
            if !wrapper.isEmpty then api := api.push ("batch_" ++ fnName n)
            hs := hs.push wrapper
          core := core.push (← coreDecl d)
        | none => unsupported s!"constant {n}"
      else
        let (n, ks) := (← get).vqueue[vi]!
        vi := vi + 1
        if let some d ← monoDecl? n then
          modify fun st => { st with cur := n }
          hs := hs.push (← hsVariant d ks)
    -- Declaring a type can mention more types, so go until none are new.
    let mut datas : Array String := #[]
    let mut j := 0
    while j < (← get).types.size do
      let name := (← get).types[j]!
      let ty := typeName name
      let ordinary ← dataDecl name
      if let some layout := (← get).packed[ty]? then
        let scan := (← get).scans.find? (fun (t,_,_) => t == ty)
        if let some (_,f,idx) := scan then
          let original := hs[idx]!
          hs := hs.set! idx (s!"{f} :: {ty} -> Bool\n{f} (Row_{ty} _ _ _ cached) = cached\n" ++
            s!"{f} t = memo_{f} t\nmemo_{f} t = local t\n  where\n    local = {f}\n    " ++
            original.replace "\n" "\n    ")
        datas := datas.push (packedData ty layout (scan.map (fun (_,f,_) => f)))
        api := api.push s!"{ty}({layout.empty}, {layout.entry})"
      else if let some ((_,key,nil,add,sym),f,idx) := masks.find? (fun (m,_,_) => m.1 == ty) then
        modify fun st => {st with usesWordKernels := true}
        hs := hs.set! idx (membershipFn ty f hs[idx]!)
        datas := datas.push (membershipData ty key nil add sym)
        api := api.push s!"{ty}({nil}, {add})"
      else if let some indexes := (← get).indexes[name]? then
        let some (.inductInfo info) := (← getEnv).find? name | unreachable!
        let ctor := info.ctors.head!
        datas := datas.push (indexedRecord ty (ctorName ctor) (← ctorFieldTys ctor) indexes)
        api := api.push s!"{ty}({ctorName ctor})"
      else
        datas := datas.push ordinary
        if !ordinary.isEmpty then api := api.push s!"{ty}(..)"
      j := j + 1
    let bad := (← get).unsupported
    unless bad.isEmpty do
      throwError "leanzempic: unsupported in this version:\n  {"\n  ".intercalate bad.toList}"
    -- In-place updates assume GHC never shares two calls that make an array, so forbid the
    -- transformations that would (common subexpression elimination, floating to top level).
    let ownFlags := if (← get).destr.isEmpty && (← get).shares.isEmpty then []
      else ["{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}"]
    -- Strict arguments are passed already evaluated and tagged, so the callee skips its tag test and
    -- enter (const_fold's Word path: 13% fewer instructions retired). But it stops GHC's SpecConstr from
    -- unboxing fixed-width integer arguments in loops (qsort: 15% more), so a module whose function
    -- signatures mention a fixed-width type does not get it.
    let fixedWidth := hs.any fun h => h.splitOn "\n" |>.any fun l =>
      l.startsWith "z_" && (l.splitOn " :: ").length > 1 && (l.splitOn "Word").length > 1
    let cbvFlag := if fixedWidth then [] else ["{-# OPTIONS_GHC -fworker-wrapper-cbv #-}"]
    let kernels := (← get).usesWordKernels
    let extensions := if kernels then ["{-# LANGUAGE MagicHash, UnboxedTuples #-}"] else []
    let imports := if kernels then ["import GHC.Exts (plusWord#, timesWord#, timesWord2#, addWordC#, minusWord#)", "import GHC.Num.Natural (Natural(NS))"] else []
    let imports := if batch then imports ++ ["import qualified Zempic.Batch as Batch"] else imports
    let packed := !(← get).packed.isEmpty || !masks.isEmpty
    let indexed := !(← get).indexes.isEmpty
    let imports := if indexed then "import qualified Data.Array as ZA" :: imports else imports
    let extensions := if packed || indexed then extensions ++ ["{-# LANGUAGE PatternSynonyms #-}"] else extensions
    let imports := if packed || (← get).usesBounded then imports ++ ["import Data.Bits (finiteBitSize)",
      "import GHC.Exts (Word(W#), isTrue#, eqWord#, ltWord#, or#, and#, uncheckedShiftL#, uncheckedShiftRL#, word2Int#, (*#), (+#))"] else imports
    let exports := if packed || indexed then " (" ++ ", ".intercalate api.toList ++ ")" else ""
    let header := "\n".intercalate (extensions ++ [
      "{-# LANGUAGE BangPatterns, ScopedTypeVariables, KindSignatures #-}",
      "{-# OPTIONS_GHC -Wno-unused-matches -Wno-unused-imports #-}",
      -- GHC 9.14.1's Float Inwards pass can produce an ill-scoped coercion variable on code full of
      -- casts (found by -dcore-lint; the compiler then panics in StgToCmm). It costs nothing measurable here.
      "{-# OPTIONS_GHC -fno-float-in #-}"] ++ cbvFlag ++ ownFlags ++ [
      "-- Generated by leanzempic. Do not edit.",
      s!"module {modName}{exports} where", ""] ++ imports ++ [
      "import Zempic.Runtime", s!"import {natMod}", "import Zempic.List", "import Zempic.UInt", "import Zempic.Prims",
      "import Data.Word (Word8, Word16, Word32, Word64)", "import Data.Kind (Type)",
      "import Zempic.Arr (HB, aHoist8, aHoist16, aHoist32, aHoist64, aHoistW, aHoistBool)", "", ""])
    let names := (← get).seen.toList.map (·.toString)
    let listy := ["List.map", "List.filter", "List.foldl", "List.foldr", "List.zip", "List.flatMap"]
    let fusible := names.any (fun n => listy.any fun l => n.startsWith l) && !names.any (·.startsWith "Zempic.Fuse")
    return { haskell := header ++ "\n".intercalate (datas ++ hs).toList
             core := "-- leanzempic Core-notation dump (for reading)\n\n" ++
               "\n".intercalate core.toList
             fusible }
  let own := zempic.own.get (← getOptions)
  let (destr, shares) ← if own then Own.analyze roots else pure ({}, {})
  act.run' { fast, destr, shares, packTables := !fast && zempic.packTables.get (← getOptions), unrollMax := zempic.unroll.get (← getOptions),
             typedArrays := zempic.typedArrays.get (← getOptions) }

/-! ## Core-plugin input (spike): LCNF as an s-expression

The plugin in `plugin/` builds GHC Core from this instead of parsing generated Haskell. Only the
`Nat`/`Bool` subset: lets of literals and calls, `cases` on `Bool`, and returns. -/

/-- A value as an s-expression: `(lit n)`, `(call f args...)` or `(var x)`. -/
def zcValue : LetValue .pure → EmitM String
  | .lit (.nat n) => return s!"(lit {n})"
  | .fvar f #[] => do return s!"(var {← lookup f})"
  | .const c _ args => do
    let args ← args.mapM atom
    match ← resolve c (.const c []) with
    | .prim hs _ _ => return s!"(call {hs} {" ".intercalate args.toList})"
    | .decl hs _ _ => return s!"(call {hs} {" ".intercalate args.toList})"
    | _ => unsupported s!"core mode: constructor {c}"; return "(var erased)"
  | _ => do unsupported "core mode: this kind of value"; return "(var erased)"

/-- Code as an s-expression: `(let x value code)`, `(case x (True code) (False code))`,
`(ret x)`. -/
partial def zcCode (c : Code .pure) : EmitM String := do
  match c with
  | .let d k =>
    let v ← zcValue d.value
    let x ← bindT d.fvarId d.binderName (← hsTyM d.type)
    return s!"(let {x} {v} {← zcCode k})"
  | .return x => return s!"(ret {← lookup x})"
  | .cases cs =>
    let x ← lookup cs.discr
    let mut alts : Array String := #[]
    for a in cs.alts do
      match a with
      | .alt n _ k =>
        let con ← if n == `Bool.true then pure "True"
          else if n == `Bool.false then pure "False"
          else do unsupported s!"core mode: case on {n}"; pure "?"
        alts := alts.push s!"({con} {← zcCode k})"
      | .default k => alts := alts.push s!"(_ {← zcCode k})"
    return s!"(case {x} {" ".intercalate alts.toList})"
  | _ => do unsupported "core mode: this kind of code"; return "(ret erased)"

/-- One declaration as `(fn name (params) code)`, and its stub signature for the Haskell side. -/
def zcDecl (d : Decl .pure) : EmitM (String × String) := do
  let .code body := d.value | return ("", "")
  let ps ← d.params.mapM bindP
  let n := fnName d.name
  let ptys ← d.params.toList.mapM (hsTyM ·.type)
  let sig := " -> ".intercalate (ptys ++ [← declRetM d])
  let code ← zcCode body
  return (s!"(fn {n} ({" ".intercalate ps.toList}) {code})\n", s!"{n} :: {sig}\n{n} = {n}\n")

/-- The stub module (declarations the plugin will fill in) and the s-expression file. -/
def emitCore (modName : String) (roots : Array Name) : CoreM (String × String) := do
  let act : EmitM (String × String) := do
    for r in roots do request r
    let mut zc : Array String := #[]
    let mut stubs : Array String := #[]
    let mut i := 0
    while i < (← get).queue.size do
      let n := (← get).queue[i]!
      i := i + 1
      if let some d ← monoDecl? n then
        let (z, st) ← zcDecl d
        zc := zc.push z
        stubs := stubs.push st
    let bad := (← get).unsupported
    unless bad.isEmpty do
      throwError "leanzempic core mode: unsupported in this spike:\n  {
        "\n  ".intercalate bad.toList}"
    let header := "\n".intercalate [
      "-- Stub generated by leanzempic. The Core plugin replaces every right-hand side.",
      s!"module {modName} where", "", "import Zempic.Nat.Word", "", ""]
    -- Bind each runtime primitive the code calls, so the plugin can read its Id off the stub.
    let calls := ("\n".intercalate zc.toList).splitOn "(call " |>.drop 1
    let names := calls.map fun t => (t.takeWhile (fun c => c != ' ' && c != ')')).toString
    let prims := names.eraseDups.filter fun n => !n.startsWith "z_"
    let primStubs := prims.map fun n => s!"p_{n} = {n}\n"
    return (header ++ "\n".intercalate stubs.toList ++ "\n" ++ "".intercalate primStubs,
      "\n".intercalate zc.toList)
  act.run' { fast := true }

/-- Haskell wrapper for auto mode: for each root whose signature is only `Nat`/`Bool`, run the
`Word` version and fall back to the exact one if it overflows. -/
def autoWrapper (modName : String) (roots : Array Name) : CoreM String := do
  let mut exports : Array String := #[]
  let mut defs : Array String := #[]
  let mut skipped : Array String := #[]
  for r in roots do
    let some d ← getDeclAt? r .mono | continue
    let ptys := d.params.toList.map (basicTy ·.type)
    let ret := declRetBasic d
    let ok := (ptys.all fun t => t == "ZNat" || t == "Bool") && (ret == "ZNat" || ret == "Bool")
    if !ok then skipped := skipped.push (fnName r); continue
    let hs := fun (t : String) => if t == "ZNat" then "Natural" else "Bool"
    let names := (List.range ptys.length).map (s!"a{·}")
    let fastArgs := (names.zip ptys).map fun (a, t) => if t == "ZNat" then s!"(toW {a})" else a
    let call := fun (q : String) (xs : List String) => " ".intercalate (s!"{q}.{fnName r}" :: xs)
    let conv := if ret == "ZNat" then "fromIntegral" else "id"
    let sig := " -> ".intercalate ((ptys.map hs) ++ [hs ret])
    exports := exports.push (fnName r)
    let lhs := " ".intercalate (fnName r :: names)
    let body := s!"tryFast {conv} ({call "F" fastArgs}) ({call "E" names})"
    defs := defs.push s!"{fnName r} :: {sig}\n{lhs} =\n  {body}\n"
  let note := if skipped.isEmpty then "" else
    let who := ", ".intercalate skipped.toList
    s!"-- Not wrapped (signature mentions non-Nat/Bool values): {who}.\n" ++
    s!"-- Use {modName}.Fast / {modName}.Exact directly.\n"
  let hdr := "-- Generated by leanzempic (auto mode). Do not edit.\n"
  let exps := ", ".intercalate exports.toList
  let imports := "import Numeric.Natural (Natural)\nimport Zempic.Auto\n" ++
    s!"import qualified {modName}.Fast as F\nimport qualified {modName}.Exact as E\n"
  return s!"{hdr}{note}module {modName} ({exps}) where\n\n{imports}\n{"\n".intercalate defs.toList}"

/-- Files (relative path, contents) and the Core dump for `mode` = `auto`, `word` or `exact`. -/
def emitFiles (modName : String) (roots : Array Name) (mode : String) :
    CoreM (Array (String × String) × String × Bool) := do
  let rel := fun (m : String) => (m.replace "." "/") ++ ".hs"
  match mode with
  | "word" =>
    let o ← emitModule modName roots "Zempic.Nat.Word" true
    return (#[(rel modName, o.haskell)], o.core, o.fusible)
  | "exact" | "batch" =>
    let o ← emitModule modName roots "Zempic.Nat.Exact" false (mode == "batch")
    return (#[(rel modName, o.haskell)], o.core, o.fusible)
  | _ =>
    let fast ← emitModule (modName ++ ".Fast") roots "Zempic.Nat.Word" true
    let exact ← emitModule (modName ++ ".Exact") roots "Zempic.Nat.Exact" false
    let wrap ← autoWrapper modName roots
    return (#[(rel modName, wrap), (rel (modName ++ ".Fast"), fast.haskell),
              (rel (modName ++ ".Exact"), exact.haskell)], exact.core, fast.fusible)

end Zempic
