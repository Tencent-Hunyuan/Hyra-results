/- Trusted IO tokenization & auxiliary file parsing; primary matrix parsing
 delegates directly to the kernel-proved pure `VerifiedCore.parseMatrixTokens`.
 The guarded V3NativeEntry API owns every certificate acceptance decision. -/
import TwoLevel.ExecCore
import native_runtime.VerifiedCore

namespace V3Runtime
open CDCert CDCert.Fast CDCert.TwoLevel.Exec V3Runtime.VerifiedCore

def tokens (s : String) : Array String :=
  (((s.map (fun c => if c.isWhitespace then ' ' else c)).splitOn " ").filter
    (fun t => !t.isEmpty)).toArray

def need (b : Bool) (why : String) : Except String Unit :=
  if b then .ok () else .error why

def natTok (ts : Array String) (i : Nat) (why : String) : Except String Nat := do
  let some t := ts[i]? | .error why
  let some n := t.toNat? | .error why
  return n

def parseNatTokens (s : String) (why : String := "token") : Except String (Array Nat) := do
  let ts := tokens s
  ts.mapM fun t =>
    match t.toNat? with
    | some n => .ok n
    | none => .error why

/-- Exact Nat logical masks also support Code instances with more than 64 rows.
 Delegates directly to the formally proved `VerifiedCore.parseMatrixTokens`. -/
def parseMatrix (s : String) : Except String Cols := do
  let ns ← parseNatTokens s "matrix/token"
  match parseMatrixTokens ns with
  | some E => .ok E
  | none => .error "matrix/format"

/-- Parse whitespace-separated column indices of an upper-bound witness. -/
def parseWitnessCols (s : String) : Except String (List Nat) := do
  let ns ← parseNatTokens s "witness-cols/token"
  return ns.toList

def parseOrder (s : String) (n : Nat) : Except String (Array Nat × Array Nat) := do
  let ts := tokens s
  let n2 ← natTok ts 0 "order/header"
  let nr ← natTok ts 1 "order/header"
  need (n2 == n && ts.size == 2 + n + nr) "order/size"
  let keys ← (List.range n).toArray.mapM (fun c => natTok ts (2 + c) "order/key")
  let roots ← (List.range nr).toArray.mapM (fun i => natTok ts (2 + n + i) "order/root")
  return (keys, roots)

def parseWitness (s : String) (n m k : Nat) : Except String (List SymW) := do
  let ts := tokens s
  let count ← natTok ts 0 "witness/count"
  let mut i := 1
  let mut out : Array SymW := #[]
  for _ in [0:count] do
    let rd := fun len i => (List.range len).toArray.mapM
      (fun j => natTok ts (i + j) "witness/entry")
    let g ← rd n i
    i := i + n
    let gi ← rd n i
    i := i + n
    let p ← rd m i
    i := i + m
    let pinv ← rd m i
    i := i + m
    let mut A : Array (List Nat) := #[]
    for _ in [0:k] do
      let len ← natTok ts i "witness/row"
      let row ← rd len (i + 1)
      A := A.push row.toList
      i := i + 1 + len
    let mut N : Array (List Nat) := #[]
    for _ in [0:k] do
      let len ← natTok ts i "witness/row"
      let row ← rd len (i + 1)
      N := N.push row.toList
      i := i + 1 + len
    out := out.push ⟨g, gi, p, pinv, A, N⟩
  need (i == ts.size) "witness/extra tokens"
  return out.toList

def parseList (s : String) : Except String (List (List Nat)) := do
  let ts := tokens s
  let mut i := 0
  let mut out : Array (List Nat) := #[]
  while i < ts.size do
    let len ← natTok ts i "list/length"
    let row ← (List.range len).mapM (fun j => natTok ts (i + 1 + j) "list/column")
    out := out.push (row.mergeSort (· ≤ ·))
    i := i + 1 + len
  return out.toList

structure Inputs where
  E : Cols
  keys : Array Nat
  roots : Array Nat
  G : List SymW
  out : List (List Nat)
  W : Nat

def loadInputs (a : Array String) : IO (Except String Inputs) := do
  let go : ExceptT String IO Inputs := do
    let E ← liftExcept (parseMatrix (← IO.FS.readFile a[1]!))
    let (keys, roots) ← liftExcept (parseOrder (← IO.FS.readFile a[2]!) E.n)
    let G ← liftExcept (parseWitness (← IO.FS.readFile a[3]!) E.n E.m E.k)
    let out ← liftExcept (parseList (← IO.FS.readFile a[4]!))
    let some W := a[5]!.toNat? | throw "W"
    return ⟨E, keys, roots, G, out, W⟩
  go.run
where
  liftExcept {α} (e : Except String α) : ExceptT String IO α := ExceptT.mk (pure e)

def readExact (h : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut acc := ByteArray.emptyWithCapacity n
  while acc.size < n do
    let chunk ← h.read (USize.ofNat (min (n - acc.size) 16777216))
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return acc

/-- Transport framing never supplies a logical acceptance result. -/
def readFrame (h : IO.FS.Stream) : IO (Except String (Option ByteArray)) := do
  let hd ← readExact h 8
  if hd.size == 0 then return .ok none
  if hd.size < 8 then return .error "truncated frame header"
  let n := (List.range 8).foldl (fun acc i => acc + (hd.get! i).toNat * 256 ^ i) 0
  if n ≥ 2 ^ 31 then return .error "frame exceeds supported size"
  let body ← readExact h n
  if body.size != n then return .error "truncated frame body"
  return .ok (some body)

end V3Runtime
