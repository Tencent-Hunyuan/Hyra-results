import Formal.FamilySyntax

namespace HYM072
namespace FamilyTag
open Encoding ParserStage LabelReader BitArithmetic Polynomial CountedReader

theorem family_wire_exact (A : Alphabet) : (wire A).Exact := by
  sorry


theorem tagged_single_tail (A : Alphabet) (n : ℕ) (w : Bits) :
    listResidual false A.singles A.singleOK n w=(narrowList (singleField A) (singleValid A n) w).map Prod.snd := by
  sorry


theorem tagged_pair_tail (A : Alphabet) (n : ℕ) (w : Bits) :
    listResidual true A.pairs A.pairOK n w=(narrowList (pairField A) (pairValid A n) w).map Prod.snd := by
  sorry


theorem tagged_prefix_stage (A : Alphabet) : Nonempty (Stage (prefixStages A)) := by
  sorry


theorem tagged_precheck (A : Alphabet) (Q : Polynomial ℚ) (w : Bits) :
    (stages A Q (initial w)).isSome=(checked A Q w).isSome := by
  sorry

end FamilyTag
end HYM072
