import Formal.WireLength

namespace HYM072
namespace Encoding

theorem fraction_decode_exact : fracField.Exact := by
  sorry


theorem field_pair_exact {a : Field α} {b : Field β} (ha : a.Exact) (hb : b.Exact) :
    (a.pair b).Exact := by
  sorry


theorem field_list_exact {a : Field α} (ha : a.Exact) : a.list.Exact := by
  sorry


theorem weighted_exact : weightedField.Exact := by
  sorry


theorem decode_exact {a : Field α} (ha : a.Exact) (x : α) (w : Bits) (h : a.decode w = some x) :
    w = a.write x := by
  sorry


theorem weighted_raw_counts (w : Bits) (z : WireInstance (Fraction × ℕ) (Fraction × EdgeLabel))
    (h : weightedField.decode w = some z) : z.1 ≤ w.length ∧ z.2.1.length+z.2.2.1.length ≤ w.length := by
  sorry

end Encoding
end HYM072
