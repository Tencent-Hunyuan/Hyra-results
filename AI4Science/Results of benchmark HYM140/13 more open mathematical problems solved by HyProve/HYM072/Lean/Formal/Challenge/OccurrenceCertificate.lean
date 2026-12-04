import Formal.OccurrenceCertificate

namespace HYM072
open Polynomial Encoding

theorem nonnegative_eval_mono (R : ℚ[X]) (h : nonnegativeCoeffs R) :
    Monotone (fun n : ℕ => R.eval (n:ℚ)) := by
  sorry


theorem occurrence_polynomial_coefficients (R : ℚ[X]) (hr : nonnegativeCoeffs R) :
    nonnegativeCoeffs (scalePolynomial R) ∧ nonnegativeCoeffs (targetPolynomial R) := by
  sorry


theorem target_polynomial_value (R : ℚ[X]) (n : ℕ) :
    (targetPolynomial R).eval (n:ℚ)=occurrenceTarget (fun j => R.eval (j:ℚ)) n := by
  sorry


theorem occurrence_wire_certificate (R : ℚ[X]) (coeff : nonnegativeCoeffs R)
    (positive : ∀ n : ℕ, 0<n → 1≤R.eval (n:ℚ)) (w : Bits) :
    let f := fun j : ℕ => R.eval (j:ℚ)
    let out := rawOccurrenceGraph f w
    let Q := targetPolynomial R
    out.length≤(occurrenceWirePoly (naturalMajorant R)).eval w.length ∧
    ∃ y, graphField.decode out=some y ∧ legalGraph y ∧ 1/Q.eval (out.length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, occField.decode w=some z → legalOcc z → 1/f w.length≤z.2.2.2.2.value-z.2.2.2.1.value →
        y=simulateWire w.length z ∧ (occurrenceEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤occurrenceEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  sorry

end HYM072
