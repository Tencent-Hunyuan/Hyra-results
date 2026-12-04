import Formal.Wire

namespace HYM072
namespace Encoding

theorem field_pair_lawful {a : Field α} {b : Field β} (ha : a.Lawful) (hb : b.Lawful) :
    (a.pair b).Lawful := by
  sorry


theorem field_list_lawful {a : Field α} (ha : a.Lawful) (hp : a.NonemptyCode) :
    a.list.Lawful := by
  sorry


theorem decode_written {a : Field α} (ha : a.Lawful) (x : α) : a.decode (a.write x) = some x := by
  sorry


theorem occurrence_codec : occField.Lawful := by
  sorry


theorem weighted_codec : weightedField.Lawful := by
  sorry


theorem graph_codec : graphField.Lawful := by
  sorry

end Encoding
end HYM072
