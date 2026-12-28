import CDCert.FastCore

namespace CDCert.V3.Native
open CDCert.Fast

/-- Canonical local-neighbour preprocessing. In `colBits`, the second member
 of each pair is a local bit index, not a one-hot bit value. -/
structure Pre where
  m : Nat
  touch : Array (Array Nat)
  mask : Array Nat
  colBits : Array (List (Nat × Nat))
  maxTouch : Nat
  /-- Cache exact arbitrary-width one-hots once, outside state transitions. -/
  cachedBits : Array (List (Nat × Nat))
  cachedBits_eq : cachedBits =
    colBits.map (List.map (fun bit => (bit.1, (1 : Nat) <<< bit.2)))

def maskAt (P : Pre) (e d : Nat) : Nat := P.mask.getD (e * P.m + d) 0

/-- Each incidence is enumerated once, with its canonical detector-local index. -/
def incidences (M : Mx) : List (Nat × (Nat × Nat)) :=
  M.touch.toList.zipIdx.flatMap fun row =>
    row.1.zipIdx.map fun entry => (entry.1, (row.2, entry.2))

def scatter {α : Type} : List (Nat × α) → Array (List α) → Array (List α)
  | [], table => table
  | entry :: entries, table => scatter entries (table.modify entry.1 (entry.2 :: ·))

def buildColBits (M : Mx) : Array (List (Nat × Nat)) :=
  scatter (incidences M) (Array.replicate M.n [])

def addMaskBit (m e d i : Nat) (table : Array Nat) : Array Nat :=
  table.modify (e * m + d) (fun mask => mask ||| (1 <<< i))

/-- Only detectors sharing this column are visited. -/
def addColumnMasks (m : Nat) (entries : List (Nat × Nat)) (table : Array Nat) : Array Nat :=
  entries.foldl (fun acc source =>
    entries.foldl (fun acc target => addMaskBit m source.1 target.1 source.2 acc) acc) table

def buildMasks (m : Nat) (cols : Array (List (Nat × Nat))) : Array Nat :=
  cols.foldl (fun acc entries => addColumnMasks m entries acc)
    (Array.replicate (m * m) 0)

/-- O(m² + incidences + sum(column degree²)) table construction. Nat masks
 retain every local bit, including indices 32 and 64. -/
def mkPre (M : Mx) : Pre :=
  let cols := buildColBits M
  ⟨M.m, M.touch.map List.toArray, buildMasks M.m cols, cols,
    M.touch.foldl (fun bound row => max bound row.length) 0,
    cols.map (List.map (fun bit => (bit.1, (1 : Nat) <<< bit.2))), rfl⟩

end CDCert.V3.Native
