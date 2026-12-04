import Formal.StoqMA
namespace HYM072
open Polynomial
noncomputable def separationPolynomial (Q : ℚ[X]) (K : ℕ) : ℕ[X] :=
  1+2048*C K*(X+1)*((naturalMajorant Q).comp (X+1))
end HYM072
