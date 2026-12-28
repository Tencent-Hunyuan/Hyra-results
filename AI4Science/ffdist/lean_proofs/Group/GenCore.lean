/-
Group/GenCore.lean — executable GENERATOR-based symmetry certificate (Mathlib-free, total).
Paired with Group/GenSpec.lean (statements only).

Instead of a closed explicit group (frozen `groupOK` / `groupQOK`: identity, all-pairs closure, |G|² compositions),
the certificate lists GENERATORS `gens` (each a `SymW` witness, checked by the frozen `symOK`, which includes the key
invariance) and, for every column c, a WORD `words[c]` (generator indices). The checker applies the word to the ONE
column c (generators in list order) and requires the result to be a listed root. Cost: |gens| · symOK + Σ |words[c]|.
Only valid with an EMPTY find list (all our code runs): the root cover then needs no closure (GROUP_CERT_DESIGN §1).
-/
import TwoLevel.ExecCore
import Code.ExecQ

namespace CDCert
namespace Group
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.Code.Exec

/-- The empty witness (used only for out-of-range indices, which `genOK` rejects first). -/
def symW0 : SymW := ⟨#[], #[], #[], #[], #[], #[]⟩

/-- Apply a word to one column: generator `w[0]` first, then `w[1]`, … -/
def applyWord (gens : Array SymW) : List Nat → Nat → Nat
  | [], c => c
  | i :: w, c => applyWord gens w ((gens.getD i symW0).g.getD c 0)

/-- Root membership table: byte c is 1 iff c is a listed root (c < n). -/
def rootTab (n : Nat) (roots : Array Nat) : ByteArray :=
  roots.foldl (fun t r => t.set! r 1) (ByteArray.mk (Array.replicate n 0))

/-- The generator certificate (two-level form): every generator passes the frozen `symOK` (permutations, H action,
key invariance, logical witnesses A / N); roots in range; one word per column, with generator indices in range,
mapping the column onto a listed root. -/
def genOK (E : Cols) (keys roots : Array Nat) (gens : List SymW) (words : Array (List Nat)) : Bool :=
  let ga := gens.toArray
  let rt := rootTab E.n roots
  gens.all (symOK E false keys) && roots.all (· < E.n) && words.size == E.n &&
  (List.range E.n).all (fun c =>
    (words.getD c []).all (· < gens.length) && rt.get! (applyWord ga (words.getD c []) c) == 1)

/-- Code form: `genOK` plus the frozen group-table check `memOK` and, per GENERATOR, the frozen `groupQOK`
group-preservation block (verbatim, with G := gens). -/
def genQOK (E : Cols) (keys roots : Array Nat) (gens : List SymW) (words : Array (List Nat)) (grp : Array Nat)
    (mem : Array (List Nat)) : Bool :=
  genOK E keys roots gens words && memOK E.n grp mem &&
  gens.all (fun w => (List.range E.n).all (fun c =>
    let gc := grp.getD (w.g.getD c 0) 0
    (mem.getD (grp.getD c 0) []).all (fun c' => grp.getD (w.g.getD c' 0) 0 == gc) &&
    (mem.getD (grp.getD c 0) []).length == (mem.getD gc []).length))

end Group
end CDCert
