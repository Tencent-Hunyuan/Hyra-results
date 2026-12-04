import Formal.PinArithmetic
import Formal.Proof.PortArithmeticWords
import Formal.Proof.AffineFields
import Mathlib.Tactic
namespace HYM072.PinArithmetic
open Encoding BitArithmetic

theorem pin_ceiling_word (inputs : Fin 8 → RatioExpr I) (v : I → ℕ)
    (den : ∀ i,0<(inputs i).den.eval v) (m : ℕ) (h a b : ℚ)
    (hm : (inputs 0).eval v=m) (hh : (inputs 1).eval v=h) (ha : (inputs 2).eval v=a)
    (hb : (inputs 3).eval v=b) :
    (formulaWords inputs pinFormula).ceilWord.eval v=commonPinWeight m (5/4*h) ((b-a)/8) := by
  obtain ⟨d,e⟩ := compiled_rational_formula inputs v den pinFormula
  rw [ceiling_words _ _ d,e,commonPinWeight]
  congr 1
  simp only [pinFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sq,OffsetFormula.sub,hm,hh,ha,hb]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, ←sub_eq_add_neg]
  ring

theorem pin_threshold_word (upper : Bool) (inputs : Fin 8 → RatioExpr I) (s : I → Bits)
    (den : ∀ i,0<(inputs i).den.eval (fun j => value (s j))) (m W : ℕ) (a b : ℚ)
    (hm : (inputs 0).eval (fun j => value (s j))=m) (ha : (inputs 2).eval (fun j => value (s j))=a)
    (hb : (inputs 3).eval (fun j => value (s j))=b) (hw : (inputs 4).eval (fun j => value (s j))=W) :
    let r := formulaWords inputs (thresholdFormula upper)
    r.layout.write s=(outputFraction r s).bits ∧
    (outputFraction r s).value=(if upper then b-(b-a)/8 else a+(b-a)/8)-5/4*W*m := by
  let v := fun j => value (s j)
  obtain ⟨d,e⟩ := compiled_rational_formula inputs v den (thresholdFormula upper)
  dsimp only
  unfold outputFraction
  rw [dif_pos d]
  obtain ⟨bits,eq⟩ := fraction_expression_encoding (formulaWords inputs (thresholdFormula upper)) s d
  refine ⟨bits,eq.trans (e.trans ?_)⟩
  change (inputs 0).eval v=m at hm
  change (inputs 2).eval v=a at ha
  change (inputs 3).eval v=b at hb
  change (inputs 4).eval v=W at hw
  cases upper <;> simp [thresholdFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,hm,ha,hb,hw] <;> ring

theorem scaled_fraction_value (q : Fraction) : (scaledFraction q).value=5/4*q.value := by
  rcases q with ⟨s,n,d,pos⟩
  cases s <;> simp [scaledFraction,Fraction.value,div_eq_mul_inv] <;> ring

end HYM072.PinArithmetic
