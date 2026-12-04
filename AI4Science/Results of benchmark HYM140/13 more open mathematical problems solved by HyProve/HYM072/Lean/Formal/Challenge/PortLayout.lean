import Formal.PortLayout

namespace HYM072
open Matrix

theorem signed_quarter_copies (c : ℤ) : (5/4:ℚ)*posZCopies c-(11/2)*negZCopies c=c/4 := by
  sorry


theorem port_graph_distinct (L : PortLists) (S : ℕ) :
    (portWithEdges L S).edges.card = pinEdgeCount S L.transverse.length L.positive.length L.negative.length+
      (L.transverse.length+L.positive.length+L.negative.length)+2 := by
  sorry


theorem port_list_sizes (s : PortSettings) (e : ℕ) :
    let x := pinZCount s.xNum s.den e
    let z := pinZCount s.zNum s.den e
    let L := portLists s e
    L.transverse.length = 2*e*s.den*(s.xNum+s.zNum) ∧
      L.positive.length ≤ s.plus+13*(x.natAbs+z.natAbs) ∧
      L.negative.length ≤ s.minus+3*(x.natAbs+z.natAbs) := by
  sorry

end HYM072
