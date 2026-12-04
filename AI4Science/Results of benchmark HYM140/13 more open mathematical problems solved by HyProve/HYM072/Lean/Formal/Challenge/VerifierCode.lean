import Formal.VerifierCode

namespace HYM072
open Circuit Encoding Matrix

theorem constant_circuit_probabilities : halfCode.peak=1/2 ∧ acceptCode.peak=1 := by
  sorry


theorem wire_edge_count (z : GraphWire) : (graphOn z.1 z.2.1).edges.card≤z.2.1.length := by
  sorry

end HYM072
