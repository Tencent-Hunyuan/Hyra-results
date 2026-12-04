import Formal.OccurrenceOutputSize
import Formal.PromisePolynomial

namespace HYM072
open Polynomial Encoding

theorem occurrence_threshold_lengths (w : Bits) (z : OccWire) (read : occField.decode w=some z) :
    z.2.2.2.1.bits.length ≤ w.length ∧ z.2.2.2.2.bits.length ≤ w.length := by
  sorry


theorem labelled_graph_length (z : GraphWire) (h : legalGraph z) :
    (graphField.write z).length ≤ z.1+1+(2*(z.2.1.length+1)+1)+z.2.1.length*(4*z.1+6)+
      z.2.2.1.bits.length+z.2.2.2.bits.length := by
  sorry


theorem raw_graph_polynomial_size (P : ℚ[X]) (rpos : ∀ n : ℕ, 0 < n → 1 ≤ P.eval (n:ℚ))
    (mono : Monotone (fun n : ℕ => P.eval (n:ℚ))) (w : Bits) :
    let R := naturalMajorant P
    (rawOccurrenceGraph (fun n => P.eval (n:ℚ)) w).length ≤ (occurrenceWirePoly R).eval w.length := by
  sorry

end HYM072
