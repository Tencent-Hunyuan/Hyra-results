import Formal.PortMetadata

namespace HYM072.PortEdgeRows
open BitArithmetic Encoding RegisterAction

theorem port_metadata_values (w : ShapeInput I) (v : I → ℕ) (s : PortSettings) (b : ℕ) (pos : 0<b)
    (read : w.matches v s b) :
    let L := portLists s (128*b)
    let S := portGraphScale L (1/(b:ℚ))
    0<(offsetWords w).den.eval v ∧ (offsetWords w).eval v=portScalar s (128*b) S L ∧
      (freshWord w).eval v=2+portNumber L S ∧ (countEdges (programRects w)).eval v=(numericRows s b).length := by
  sorry

end HYM072.PortEdgeRows
