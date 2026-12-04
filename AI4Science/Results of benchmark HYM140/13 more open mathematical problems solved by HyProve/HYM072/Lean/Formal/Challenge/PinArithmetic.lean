import Formal.PinArithmetic

namespace HYM072.PinArithmetic
open Encoding BitArithmetic

theorem pin_ceiling_word (inputs : Fin 8 → RatioExpr I) (v : I → ℕ)
    (den : ∀ i,0<(inputs i).den.eval v) (m : ℕ) (h a b : ℚ)
    (hm : (inputs 0).eval v=m) (hh : (inputs 1).eval v=h) (ha : (inputs 2).eval v=a)
    (hb : (inputs 3).eval v=b) :
    (formulaWords inputs pinFormula).ceilWord.eval v=commonPinWeight m (5/4*h) ((b-a)/8) := by
  sorry


theorem pin_threshold_word (upper : Bool) (inputs : Fin 8 → RatioExpr I) (s : I → Bits)
    (den : ∀ i,0<(inputs i).den.eval (fun j => value (s j))) (m W : ℕ) (a b : ℚ)
    (hm : (inputs 0).eval (fun j => value (s j))=m) (ha : (inputs 2).eval (fun j => value (s j))=a)
    (hb : (inputs 3).eval (fun j => value (s j))=b) (hw : (inputs 4).eval (fun j => value (s j))=W) :
    let r := formulaWords inputs (thresholdFormula upper)
    r.layout.write s=(outputFraction r s).bits ∧
    (outputFraction r s).value=(if upper then b-(b-a)/8 else a+(b-a)/8)-5/4*W*m := by
  sorry


theorem scaled_fraction_value (q : Fraction) : (scaledFraction q).value=5/4*q.value := by
  sorry

end HYM072.PinArithmetic
