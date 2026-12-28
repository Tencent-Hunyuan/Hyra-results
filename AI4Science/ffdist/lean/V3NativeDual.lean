/- General weighted derived-row fallback. Pure, total, Mathlib-free runtime. -/
import V3NativeState

namespace CDCert.V3.Native

structure DualRow where
  weight : Nat
  detectors : List Nat
  deriving Repr, Inhabited

def detectorParity (test : Nat → Bool) : List Nat → Bool
  | [] => false
  | d :: ds => xor (test d) (detectorParity test ds)

def dualColumnParity (M : Fast.Mx) (c : Nat) (row : DualRow) : Bool :=
  detectorParity (fun d => (M.supp.getD c []).contains d) row.detectors

def dualRowOK (M : Fast.Mx) (s : State) (row : DualRow) : Bool :=
  row.detectors.all (fun d => decide (d < M.m)) &&
    (row.weight == 0 || detectorParity (fun d => s.synd.get! d == 1) row.detectors)

def dualMass : List DualRow → Nat
  | [] => 0
  | row :: rows => row.weight + dualMass rows

def dualLoad (M : Fast.Mx) (c : Nat) : List DualRow → Nat
  | [] => 0
  | row :: rows => (if dualColumnParity M c row then row.weight else 0) + dualLoad M c rows

/-- All arithmetic is unbounded Nat. Materialized rows are never supplied by
 the certificate. This rare fallback runs only for its own opcode. -/
def dualCheck (M : Fast.Mx) (s : State) (remaining capacity : Nat)
    (rows : List DualRow) : Bool :=
  rows.all (dualRowOK M s) &&
    (List.range M.n).all (fun c =>
      s.avail.get! c != 1 || decide (dualLoad M c rows ≤ capacity)) &&
    decide (capacity * remaining < dualMass rows)

end CDCert.V3.Native
