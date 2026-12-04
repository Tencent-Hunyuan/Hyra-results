import Formal.GraphMapReader
import Formal.BoundedFamily
import Formal.PortDyadicWords

namespace HYM072.PolynomialMaps
open Encoding Polynomial

theorem fraction_parts (B : Format) :
    Maps (fractionFormat.plain B) fractionFormat Prod.fst ∧ Maps (fractionFormat.plain B) B Prod.snd := by
  sorry


theorem fraction_fields :
    Maps fractionFormat bit Fraction.negative ∧ Maps fractionFormat natural Fraction.numerator ∧
      Maps fractionFormat natural Fraction.denominator := by
  sorry


theorem graph_threshold_maps : Maps graphFormat fractionFormat (fun z => z.2.2.1) ∧
    Maps graphFormat fractionFormat (fun z => z.2.2.2) := by
  sorry


theorem graph_edge_item : Maps (graphFormat.pair natural) edgelabel
    (fun z => (z.1.2.1.drop z.2).headD (0,0)) := by
  sorry


theorem graph_edges_map : Maps graphFormat (sequence edgelabel) (fun z => z.2.1) := by
  sorry

end HYM072.PolynomialMaps
