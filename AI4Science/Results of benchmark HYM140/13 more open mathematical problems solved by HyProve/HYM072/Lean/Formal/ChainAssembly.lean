import Formal.MatrixBlocks
import Formal.Leakage
import Formal.WorkFibres
import Formal.Scale
namespace HYM072
open Matrix WithLp
open scoped Kronecker
variable {n m M : ℕ}
noncomputable def workTerms (w : Fin m → Fin n) : QMatrix n := ∑ j, localA (w j)
noncomputable def pairTerms (u v : Fin M → Fin n) : QMatrix n := ∑ j, localZZ (u j) (v j)
noncomputable def physicalFamily (L : ℝ) (u v : Fin M → Fin n) (x : Config n) (j : Fin M) :=
  fibreMatrix L (!(x (u j))) (!(x (v j)))
noncomputable def fibreEnergies (L : ℝ) (u v : Fin M → Fin n) (x : Config n) : ℝ :=
  ∑ j, matrixGround (physicalFamily L u v x j)
noncomputable def chainHamiltonian (L : ℝ) (u v : Fin M → Fin n) :=
  workFibres (fun x => fibreSum (physicalFamily L u v x))
noncomputable def assemblyHamiltonian (L : ℝ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :=
  chainHamiltonian L u v+(alpha L • workTerms w) ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ)
noncomputable def assemblyVectors (ψ : Bool → Bool → Mediator) (u v : Fin M → Fin n) (x : Config n) (j : Fin M) :=
  ψ (!(x (u j))) (!(x (v j)))
noncomputable def assemblyIsometry (ψ : Bool → Bool → Mediator) (u v : Fin M → Fin n) :=
  fibreIsometry (fun x => ofLp (mediatorProduct (assemblyVectors ψ u v x)))
end HYM072
