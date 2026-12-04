import Formal.PolynomialMaps

namespace HYM072.PolynomialMaps
open Turing

theorem extend_maps {A B : Format} {f : A.Val→B.Val} (F : Maps A B f) :
    ∃ g : Bits→Bits,Maps raw raw g ∧ ∀ x,g (A.bits x)=B.bits (f x) := by
  sorry

end HYM072.PolynomialMaps
