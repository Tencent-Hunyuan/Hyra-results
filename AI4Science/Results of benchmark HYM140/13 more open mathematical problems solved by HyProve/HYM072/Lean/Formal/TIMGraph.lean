import Formal.TIMPromise
namespace HYM072
open Encoding
def twiceLength (N : ℕ) : ℚ := 2*N
def linearWeightToGraph (w : Bits) : Bits :=
  let v := rawExpansion (fun n => n) twiceLength 1 w
  let z := rawOccurrenceGraph twiceLength v
  let S := occurrenceTarget twiceLength
  rawCopies S (copyCount (max 1 ⌈S 1⌉₊) 40) 1 z
def generalTIMToGraph {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) : Bits :=
  linearWeightToGraph (weightedField.write (boundedTIMWire J t g a b))
end HYM072
