import Formal.VisitedTable

namespace HYM072
namespace VisitedTable
open StackProgram BitArithmetic

theorem lookup_insert (i j : ℕ) (x : Bits) : readAt i (insertAt j x)=(decide (i=j) || readAt i x) := by
  sorry


theorem inserted_size (j : ℕ) (x : Bits) : (insertAt j x).length≤max x.length (j+1) := by
  sorry


theorem visited_bit_execution (index x flag : Bits) :
    let i := value index
    Within probe ⟨packBit none,CountedReader.memory index (cells x [] flag)⟩
      ((i+1)*(16*index.length+23)+4*i+5)
      ⟨packBit none,CountedReader.memory [] (cells (insertAt i x) [] (readAt i x::flag))⟩ := by
  sorry

end VisitedTable
end HYM072
