import Formal.ThresholdReader

namespace HYM072
namespace ThresholdReader
open ParserStage StackProgram LabelReader BitArithmetic Encoding Polynomial

theorem threshold_test_stage (test : Fraction → Fraction → Bits → Bool) (e : WordExpr SourcePort)
    (algo : ∀ (a b : Fraction) (size out : Bits) (L : ℕ), (∀ i,(sourceWords a b size i).length≤L) →
      Within e.program ⟨packBit none,BitArithmetic.bank (sourceWords a b size) out⟩ (e.bounds.2.eval L)
        ⟨packBit none,BitArithmetic.bank (sourceWords a b size) (test a b size::out)⟩) : Nonempty (Stage (passesTest test)) := by
  sorry


theorem threshold_pair_stage (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) : Nonempty (Stage (passes Q)) := by
  sorry


theorem fraction_syntax_stage : Nonempty (Stage (passesTest (fun _ _ _ => true))) := by
  sorry

end ThresholdReader
end HYM072
