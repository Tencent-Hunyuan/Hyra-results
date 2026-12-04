import Formal.OccurrenceOutputSize
import Formal.PromisePolynomial
namespace HYM072
open Polynomial

def nonnegativeCoeffs (P : ℚ[X]) : Prop := ∀ i, 0≤P.coeff i
noncomputable def scalePolynomial (R : ℚ[X]) : ℚ[X] :=
  C (16*(11*((reductionScaleConstant:ℚ)+1)/2)^3)*X^30*(1+R)^9
noncomputable def targetPolynomial (R : ℚ[X]) : ℚ[X] := C (8/7)*scalePolynomial R*R
end HYM072
