import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion

namespace HYM072
open Encoding

theorem graph_exact_decoder : graphField.Exact := by
  sorry


theorem graph_size_fields (w : Bits) (z : GraphWire) (read : graphField.decode w = some z) :
    0 < w.length ∧ z.1 ≤ w.length ∧ z.2.1.length ≤ w.length ∧
    z.2.2.1.bits.length ≤ w.length ∧ z.2.2.2.bits.length ≤ w.length := by
  sorry


theorem label_cost (es : List EdgeLabel) (n : ℕ)
    (h : ∀ e ∈ es, e.1<n ∧ e.2<n) :
    (es.flatMap edgeField.write).length ≤ es.length*(4*n+6) := by
  sorry


theorem encoded_replication_size (w : Bits) (z : GraphWire) (k : ℕ) (hk : 0<k)
    (read : graphField.decode w = some z) (hz : legalGraph z) :
    (graphField.write (graphCopies z w.length k)).length ≤ 40*(k*w.length)^2 := by
  sorry

end HYM072
