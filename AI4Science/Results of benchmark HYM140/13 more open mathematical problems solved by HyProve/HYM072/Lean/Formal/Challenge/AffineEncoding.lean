import Formal.AffineEncoding

namespace HYM072
open Polynomial Encoding

theorem composite_parameter_bits (fs : List RationalAffine) (B : ℕ)
    (hb : ∀ f∈fs,∀ a∈f.parameters,(fractionOf a).bits.length≤B) :
    (RationalAffine.compose fs).real=(fs.map RationalAffine.real).foldl AffineEstimate.thenStep AffineEstimate.identity ∧
    ∀ a∈(RationalAffine.compose fs).parameters, (fractionOf a).bits.length≤4*(2*(B+1)*fs.length+2)+3 := by
  sorry


theorem real_polynomial_hardwire (P : ℝ[X]) (n N : ℕ) (hn : n≤N) :
    let q := realMajorant P
    1≤q.eval N ∧ P.eval (n:ℝ)≤(↑(q.eval N):ℝ) := by
  sorry

end HYM072
