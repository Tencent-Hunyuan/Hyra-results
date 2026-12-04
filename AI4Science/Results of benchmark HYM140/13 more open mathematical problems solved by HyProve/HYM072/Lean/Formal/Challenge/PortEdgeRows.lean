import Formal.PortEdgeRows

namespace HYM072.PortEdgeRows
open Encoding

theorem port_label_code (L : PortLists) (S : ℕ) (x : Fin 3 ⊕ PortPins L S) :
    localCode (portLabels L S x)=rawCode L S x := by
  sorry


theorem rect_mem (u m v n : ℕ) (e : EdgeLabel) : e∈rect u m v n ↔ ∃ (i : Fin m) (j : Fin n),e=(u+i.val,v+j.val) := by
  sorry


theorem rows_membership (L : PortLists) (S : ℕ) (e : EdgeLabel) : e∈rows L S ↔
    ∃ q∈(portWithEdges L S).edges,e=(rawCode L S q.1,rawCode L S q.2) := by
  sorry


theorem rect_length (u m v n : ℕ) : (rect u m v n).length=m*n := by
  sorry


theorem port_rows_length (L : PortLists) (S : ℕ) : (rows L S).length=(portWithEdges L S).edges.card := by
  sorry

end HYM072.PortEdgeRows
