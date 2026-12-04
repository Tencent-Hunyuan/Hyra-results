import Formal.ThresholdEncoding

namespace HYM072
open Encoding Polynomial

theorem exponent_polynomial (q : OffsetFormula) (p : Polynomial ℕ) (t : ℕ) :
    (q.exponentPoly p).eval t=q.exponent (p.eval t) := by
  sorry


theorem expression_bit_bound (q : OffsetFormula) (x : Fin 8→ℚ) (b : ℕ) (h : ∀ i, ratHeight (x i)≤2^b) :
    ratHeight (q.value x)≤2^(q.exponent b) := by
  sorry


theorem binary_fraction_height (f : Fraction) : ratHeight f.value≤2^(2*f.bits.length) := by
  sorry


theorem canonical_fraction_bits (q : ℚ) (b : ℕ) (h : ratHeight q≤2^b) :
    (fractionOf q).bits.length≤4*(b+1)+3 := by
  sorry


theorem occurrence_threshold_size (K : ℕ) (β : ℚ) (a b : Fraction) (B : ℕ)
    (hk : K+1≤B) (hb : (fractionOf β).bits.length+1≤B) (ha : 2*a.bits.length≤B) (hd : 2*b.bits.length≤B) (upper : Bool) :
    let α := chainAlpha (chainScale K)
    let η := α*(b.value-a.value)/16
    let t := if upper then β+α*b.value-η else β+α*a.value+η
    (fractionOf t).bits.length≤4*((thresholdExpression upper).exponent B+1)+3 := by
  sorry

end HYM072
