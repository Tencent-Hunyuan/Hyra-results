/-
Group/GenFastCore.lean — a faster symmetry-witness check `symOKF` (logical map checked column-wise on k-bit masks)
and the generator certificate on top of it. Paired with
Group/GenFastSpec.lean. The `symOK` (CDCert/CoreAll.lean) definition is untouched.

The frozen logical clause checks, for every column c and logical row j,
 [j ∈ lab c] = parity (A_j ∩ lab (g c)) ⊕ parity (N_j ∩ supp (g c)) (cost n·k·(|A_j|·|lab| + |N_j|·|supp|)).
`logicOKF` checks the same identity for all j at once, as k-bit masks:
 mask (lab c) = ⊕_{j' ∈ lab (g c)} acol[j'] ⊕ ⊕_{d ∈ supp (g c)} ncol[d],
where acol[j'] = {j : j' ∈ A_j} and ncol[d] = {j : d ∈ N_j} (the columns of A and N as masks, built once per witness).
Cost: Σ_j (|A_j| + |N_j|) mask ORs + Σ_c (|lab (g c)| + |supp (g c)|) k-bit XORs.
-/
import Group.GenCore

namespace CDCert
namespace Group
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.Code.Exec

/-- Columns of a 0/1 matrix given by its rows (index lists) as masks over the row index: out[x] = {j : x ∈ rows[j]}.
Entries x ≥ width are ignored. -/
def colMasks (rows : Array (List Nat)) (width : Nat) : Array Nat :=
  (List.range rows.size).foldl
    (fun acc j => (rows.getD j []).foldl (fun a x => if x < width then a.modify x (· ||| (1 <<< j)) else a) acc)
    (Array.replicate width 0)

/-- XOR of the masks selected by an index list. -/
def xorMasks (ms : Array Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => xorMasks ms xs (acc ^^^ ms.getD x 0)

/-- The logical-witness identity for all rows at once (column-wise, k-bit masks). -/
def logicOKF (C : Cols) (w : SymW) : Bool :=
  rowsOK C.k C.k w.A && rowsOK C.k C.m w.N &&
  let ac := colMasks w.A C.k
  let nc := colMasks w.N C.m
  (List.range C.n).all (fun c =>
    let gc := w.g.getD c 0
    maskOf (C.lab.getD c []) == xorMasks nc (C.supp.getD gc []) (xorMasks ac (C.lab.getD gc []) 0))

/-- The frozen `symOK` with its logical clause replaced by `logicOKF` (the other clauses verbatim). -/
def symOKF (C : Cols) (cl : Bool) (keys : Array Nat) (w : SymW) : Bool :=
  permOK C.n w.g w.gi && permOK C.m w.p w.pinv &&
  (List.range C.n).all (fun c =>
    let gc := w.g.getD c 0
    (C.supp.getD c []).all (fun d => (C.supp.getD gc []).contains (w.p.getD d 0)) &&
    (C.supp.getD gc []).all (fun e => (C.supp.getD c []).contains (w.pinv.getD e 0)) &&
    keys.getD gc 0 == keys.getD c 0) &&
  (cl || logicOKF C w)

/-- `genOK` with `symOKF` (verbatim otherwise). -/
def genOKF (E : Cols) (keys roots : Array Nat) (gens : List SymW) (words : Array (List Nat)) : Bool :=
  let ga := gens.toArray
  let rt := rootTab E.n roots
  gens.all (symOKF E false keys) && roots.all (· < E.n) && words.size == E.n &&
  (List.range E.n).all (fun c =>
    (words.getD c []).all (· < gens.length) && rt.get! (applyWord ga (words.getD c []) c) == 1)

/-- `genQOK` with `genOKF` (verbatim otherwise). -/
def genQOKF (E : Cols) (keys roots : Array Nat) (gens : List SymW) (words : Array (List Nat)) (grp : Array Nat)
    (mem : Array (List Nat)) : Bool :=
  genOKF E keys roots gens words && memOK E.n grp mem &&
  gens.all (fun w => (List.range E.n).all (fun c =>
    let gc := grp.getD (w.g.getD c 0) 0
    (mem.getD (grp.getD c 0) []).all (fun c' => grp.getD (w.g.getD c' 0) 0 == gc) &&
    (mem.getD (grp.getD c 0) []).length == (mem.getD gc []).length))

end Group
end CDCert
