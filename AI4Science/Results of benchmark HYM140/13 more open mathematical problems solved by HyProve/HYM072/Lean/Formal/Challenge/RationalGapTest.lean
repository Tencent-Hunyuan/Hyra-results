import Formal.RationalGapTest

namespace HYM072
namespace BitArithmetic
open Encoding StackProgram

theorem word_value_unpack (w : List Bool) : value w=unpack w.reverse := by
  sorry


theorem gap_value (a b : Fraction) (p d : ℕ) :
    gapTest.eval (fun i => value (gapInput a b p d i)) =
      (decide ((d:ℚ)≤p*(b.value-a.value))).toNat := by
  sorry


theorem rational_gap_test_execution (a b : Fraction) (p d : ℕ) (out : List Bool) (L : ℕ)
    (budget : ∀ i,(gapInput a b p d i).length≤L) :
    ∃ answer : List Bool, value answer=(decide ((d:ℚ)≤p*(b.value-a.value))).toNat ∧
      answer.length≤gapTest.bounds.1.eval L ∧
      Within gapTest.program ⟨packBit none,bank (gapInput a b p d) out⟩ (gapTest.bounds.2.eval L)
        ⟨packBit none,bank (gapInput a b p d) (answer++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
