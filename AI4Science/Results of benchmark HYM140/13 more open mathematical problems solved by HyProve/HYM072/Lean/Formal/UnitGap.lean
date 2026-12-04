import Formal.OccurrenceCertificate
import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
import Formal.GraphLabels
import Formal.WeightedReduction
namespace HYM072
open Encoding Polynomial
def weightedToUnit {r : ℕ} (rb rg : ℕ→ℚ) (b : ℕ) (c : Fin (r+1)→ℚ) (w : Bits) : Bits :=
  let v := rawExpansion rb rg b w
  let z := rawOccurrenceGraph rg v
  rawCopies (evalCoeffs c) (copyCount (max 1 ⌈∑ i,c i⌉₊) r) 1 z
noncomputable def coefficientTable (S : ℚ[X]) : Fin (S.natDegree+1)→ℚ := fun i => S.coeff i.val
end HYM072
