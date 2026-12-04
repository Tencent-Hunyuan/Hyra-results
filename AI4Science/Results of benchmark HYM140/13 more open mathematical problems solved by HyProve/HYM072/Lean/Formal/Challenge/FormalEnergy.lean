import Formal.WorkFields

namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {n m M : ℕ}

theorem formal_assembly_energy (L : ℝ) (hL : 100≤L) (hm : (m:ℝ)≤L)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    |matrixGround (assemblyHamiltonian L w u v)-
      ((M:ℝ)*chi L+alpha L*matrixGround (workTerms w+pairTerms u v))| ≤
      80000*M/L^4+1152*alpha L*m*M/L^2+4608*(alpha L)^2*m^2*M^2/L^3 := by
  sorry

end HYM072
