import Formal.FamilySyntax

namespace HYM072
namespace FamilyTag
open Encoding ParserStage Polynomial BitArithmetic Turing

theorem family_wire_lawful (A : Alphabet) : (wire A).Lawful := by
  sorry


theorem family_checked_iff (A : Alphabet) (Q : Polynomial ℚ) (c : nonnegativeCoeffs Q) (w : Bits) (z : Instance A) :
    checked A Q w=some z ↔ (wire A).decode w=some z ∧ legal A z ∧
      1≤(z.2.2.2.2.value-z.2.2.2.1.value)*Q.eval (w.length:ℚ) := by
  sorry


theorem family_source_length (A : Alphabet) (w : Bits) (z : Instance A) (read : (wire A).decode w=some z) : 0<w.length := by
  sorry


theorem family_threshold_suffix (A : Alphabet) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ z : Instance A,legal A z → ∀ rest,
      g ((wire A).write z++rest)=z.2.2.2.1.bits++z.2.2.2.2.bits++rest := by
  sorry

end FamilyTag
end HYM072
