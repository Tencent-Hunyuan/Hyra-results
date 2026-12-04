import Formal.ListAccess

namespace HYM072.PolynomialMaps
open FramedMachine (frame)
open Polynomial

theorem shorter_drop (A : Format) (xs : List A.Val) (n : ℕ) :
    (packList A (xs.drop n)).length≤(packList A xs).length := by
  sorry


theorem list_drop (A : Format) : Maps (indexed A) (sequence A) (fun p => p.1.drop p.2) := by
  sorry


theorem list_item (A : Format) (default : A.Val) :
    Maps (indexed A) A (fun p => (p.1.drop p.2).headD default) := by
  sorry


theorem list_flat_writer (A B : Format) (row : (A.pair B).Val→Bits) (default : B.Val)
    (F : Maps (A.pair B) raw row) :
    Maps (A.pair (sequence B)) raw (fun p => p.2.flatMap (fun z => row (p.1,z))) := by
  sorry

end HYM072.PolynomialMaps
