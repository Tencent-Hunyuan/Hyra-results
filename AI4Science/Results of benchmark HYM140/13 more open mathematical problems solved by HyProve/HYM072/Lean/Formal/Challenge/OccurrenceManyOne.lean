import Formal.OccurrenceManyOne

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows PromiseKarp Polynomial Turing
attribute [local irreducible] tilePort tileRows tileSetting numericSimulation

theorem promised_occurrence_precheck (realGap : ℕ → ℝ) (P : Polynomial ℚ)
    (positive : ∀ n,0<n → 0<realGap n) (dominates : ∀ n : ℕ,0<n → realGap n≤(↑(P.eval (n:ℚ)):ℝ))
    (w : Bits) (z : OccWire) (read : occField.decode w=some z) (legal : legalOcc z)
    (gap : 1/realGap w.length≤(sourceGap z:ℝ)) : sourceData P w=some z := by
  sorry


theorem occurrence_graph_many_one (P : Polynomial ℚ) (coeff : nonnegativeCoeffs P) (one : ∀ n : ℕ,0<n → 1≤P.eval (n:ℚ)) :
    ∃ f : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id f) ∧ ∃ S : Polynomial ℕ,∀ w,
    (f w).length≤S.eval w.length ∧ ∃ y,graphField.decode (f w)=some y ∧ legalGraph y ∧
    1/(targetPolynomial P).eval ((f w).length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
    (sourceData P w=none → f w=emptyTarget) ∧ ∀ z,sourceData P w=some z →
      1/(scalePolynomial P).eval (w.length:ℚ)≤(numericSimulation z).scale.value ∧ outputComparison (numericSimulation z) z y := by
  sorry

end HYM072.AssemblyInput
