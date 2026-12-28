/-
native_runtime/VerifiedCore.lean

Mathlib-free pure executable core shared directly between:
 1. The compiled native PL-Compact verifier binary `ffdist-pl-compact` (`native_runtime/Parse.lean`,
 `native_runtime/Main.lean`), and
 2. The Lean 4 formal soundness proofs (`lean_proofs/FFDistProofs/V3FullCompose.lean`
 and `lean_proofs/FFDistProofs/WitnessAndParser.lean`), verified by standalone
 `leanchecker` with zero `sorry` and strictly standard axioms.

Contains four pure total executable components:
 - `parseMatrixTokens` (`parseDetList`, `parseColsLoop`): primary `.matrix` token parser
 - `checkWitnessCols` (`nodupB`, `detParity`, `logParity`): upper-bound logical witness verifier
 - `checkFramedSlice` (`readU64LE`, `readFrameAt`, `checkFramedLoop`): `u64`-LE framed task-slice checker
 - `intervalsCover` (`sweepIntervals`): parallel worker task-interval coverage combiner
-/
import V3NativeEntry

namespace V3Runtime.VerifiedCore

open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.V3.Native

/-! ### 1. Pure `u64`-LE outer stream framing (`checkFramedSlice`) -/

/-- Decode a little-endian `u64` at byte offset `pos`. -/
def readU64LE (b : ByteArray) (pos : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (b.get! (pos + i)).toNat * 256 ^ i) 0

/-- Read one `u64`-LE length-prefixed frame starting at `pos`, returning
 `(payload, nextPos)` on success and `none` on truncation or oversized length. -/
def readFrameAt (b : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  if pos + 8 ≤ b.size then
    let len := readU64LE b pos
    if len < 2 ^ 31 ∧ pos + 8 + len ≤ b.size then
      some (b.extract (pos + 8) (pos + 8 + len), pos + 8 + len)
    else none
  else none

/-- Recursively verify `rem` consecutive canonical cuts starting at index `idx`
 against consecutive length-prefixed frames in `stream`, requiring exact EOF. -/
def checkFramedLoop (Q : Prepared) (cuts : Array (Cut Q)) (stream : ByteArray) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | _, 0, pos, acc =>
      if pos == stream.size then some acc else none
  | idx, rem + 1, pos, acc =>
      match cuts[idx]? with
      | none => none
      | some cut =>
        match readFrameAt stream pos with
        | none => none
        | some (body, nextPos) =>
          match checkTaskCount Q cut body fuel with
          | none => none
          | some nodes => checkFramedLoop Q cuts stream fuel (idx + 1) rem nextPos (acc + nodes)

/-- Pure executable framed-slice checker for half-open task interval `[first, stop)`. -/
def checkFramedSlice (Q : Prepared) (cuts : Array (Cut Q)) (first stop : Nat)
    (stream : ByteArray) (fuel : Nat) : Option Nat :=
  if first ≤ stop ∧ stop ≤ cuts.size then
    checkFramedLoop Q cuts stream fuel first (stop - first) 0 0
  else none

/-! ### 2. Pure parallel-worker interval coverage combiner (`intervalsCover`) -/

/-- Sweep a sorted list of half-open intervals `[a, b)` tracking the highest
 contiguous prefix `[0, reached)` covered so far. -/
def sweepIntervals (reached : Nat) : List (Nat × Nat) → Nat
  | [] => reached
  | (a, b) :: rest =>
      if a ≤ reached then sweepIntervals (max reached b) rest
      else reached

/-- Pure executable coverage combiner: verifies that the union of half-open
 intervals `ivs` (in any order, possibly overlapping) covers `[0, n)`. -/
def intervalsCover (n : Nat) (ivs : List (Nat × Nat)) : Bool :=
  let sorted := ivs.mergeSort (fun x y => x.1 ≤ y.1)
  n ≤ sweepIntervals 0 sorted

/-! ### 3. Pure executable upper-bound logical witness verifier (`checkWitnessCols`) -/

/-- Executable duplicate-free check on a list of column indices. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- Parity of how many columns in `e` touch detector `d`. -/
def detParity (C : Cols) (e : List Nat) (d : Nat) : Bool :=
  (e.filter (fun c => (C.supp.getD c []).contains d)).length % 2 == 1

/-- Parity of how many columns in `e` flip logical row `j`. -/
def logParity (C : Cols) (e : List Nat) (j : Nat) : Bool :=
  (e.filter (fun c => (C.lab.getD c []).contains j)).length % 2 == 1

/-- Pure executable witness verifier on `Cols`: checks `|e| = d0`, no duplicates,
 all column indices `< C.n`, zero syndrome on all `C.m` detectors, and nonzero
 parity on at least one of the `C.k` logical rows. -/
def checkWitnessCols (C : Cols) (e : List Nat) (d0 : Nat) : Bool :=
  (e.length == d0) &&
  nodupB e &&
  e.all (fun c => decide (c < C.n)) &&
  (List.range C.m).all (fun d => !detParity C e d) &&
  (List.range C.k).any (fun j => logParity C e j)

/-! ### 4. Pure total primary `.matrix` token parser (`parseMatrixTokens`) -/

/-- Pure total parser for `rem` detector entries of one column (`d < m`, no duplicates).
 Returns the parsed detector list (in file order) and the next token index. -/
def parseDetList (ts : Array Nat) (m : Nat) : Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | rem + 1, pos, acc =>
    match ts[pos]? with
    | none => none
    | some d =>
      if d < m && !acc.contains d then
        parseDetList ts m rem (pos + 1) (d :: acc)
      else
        none

/-- Pure total parser for `rem` columns `(mask, deg, d_0, ..., d_{deg-1})`
 (`deg ≤ m`, `mask < 2^k`, `lab = (List.range k).filter mask.testBit`). -/
def parseColsLoop (ts : Array Nat) (m k : Nat) :
    Nat → Nat → Array (List Nat) → Array (List Nat) →
    Option (Array (List Nat) × Array (List Nat) × Nat)
  | 0, pos, supp, lab => some (supp, lab, pos)
  | rem + 1, pos, supp, lab =>
    match ts[pos]?, ts[pos + 1]? with
    | some mask, some deg =>
      if deg ≤ m && mask < 2 ^ k then
        match parseDetList ts m deg (pos + 2) [] with
        | none => none
        | some (ds, pos') =>
          let ls := (List.range k).filter mask.testBit
          parseColsLoop ts m k rem pos' (supp.push ds) (lab.push ls)
      else
        none
    | _, _ => none

/-- Pure total primary `.matrix` token parser (header `m k n`, `n` columns,
 no trailing tokens). -/
def parseMatrixTokens (ts : Array Nat) : Option Cols :=
  match ts[0]?, ts[1]?, ts[2]? with
  | some m, some k, some n =>
    match parseColsLoop ts m k n 3 #[] #[] with
    | some (supp, lab, pos) =>
      if pos == ts.size then some ⟨m, k, n, supp, lab⟩ else none
    | none => none
  | _, _, _ => none

end V3Runtime.VerifiedCore
