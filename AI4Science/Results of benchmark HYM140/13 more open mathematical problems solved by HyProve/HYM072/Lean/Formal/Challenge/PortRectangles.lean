import Formal.PortRectangles

namespace HYM072.PortEdgeRows
open Encoding

theorem rect_index (r : Rectangle ℕ) : r.edges=(List.range r.count).map r.entry := by
  sorry


theorem rectangular_port_rows (s : PortSettings) (e S : ℕ) :
    (rectangles (·+·) id (actualCounts s e S)).flatMap Rectangle.edges=rows (portLists s e) S := by
  sorry


theorem rectangles_indexed (rs : List (Rectangle ℕ)) :
    rs.flatMap Rectangle.edges=(List.range ((rs.map Rectangle.count).sum)).map (atIndex rs) := by
  sorry

end HYM072.PortEdgeRows
