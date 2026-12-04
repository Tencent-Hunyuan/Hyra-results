import Formal.DenseLists

namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem dense_list_program (k : Section) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n B : ℕ)
    (xs : List Fraction) (t cnt : Bits),value (b .times)=n → b .tmp=[] →
    (∀ i,(b i).length≤B) → (xs.flatMap Fraction.bits++t).length≤B →
    value cnt=xs.length → cnt.length≤B → xs.length≤B →
    Runs a (clean (progress b k n []) (xs.flatMap Fraction.bits++t) cnt) (clean (progress b k n xs) t []) (P.eval B) := by
  sorry


theorem read_section (b : Base) (n : ℕ) (t : Bits) : straightEval sectionStart (clean b (uint n++t) [])=
    some (clean (begin b) t (wordNat n)) := by
  sorry


theorem fraction_section {Z : Type} (size : Z→ℕ) (b : Z→Base) (n : Z→ℕ) (k : Section) (xs : Z→List Fraction) (rest : Z→Bits)
    (hn : ∀ z,value (b z .times)=n z) (tmp : ∀ z,b z .tmp=[]) (cnt : ∀ z,(xs z).length≤size z) :
    PolyStage size (fun z => clean (b z) (uint (xs z).length++((xs z).flatMap Fraction.bits++rest z)) [])
      (fun z => clean (progress (begin (b z)) k (n z) (xs z)) (rest z) []) := by
  sorry

end HYM072.DenseRows
