import Formal.SourceGap

namespace HYM072
namespace BitArithmetic
open Encoding StackProgram Polynomial

theorem fixed_source_gap_program (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) :
    ∃ e : WordExpr SourcePort, ∀ (a b : Fraction) (size out : Bits) (L : ℕ),
      (∀ i,(sourceWords a b size i).length≤L) →
      Within e.program ⟨packBit none,bank (sourceWords a b size) out⟩ (e.bounds.2.eval L)
        ⟨packBit none,bank (sourceWords a b size) (decide (1≤Q.eval (value size:ℚ)*(b.value-a.value))::out)⟩ := by
  sorry

end BitArithmetic
end HYM072
