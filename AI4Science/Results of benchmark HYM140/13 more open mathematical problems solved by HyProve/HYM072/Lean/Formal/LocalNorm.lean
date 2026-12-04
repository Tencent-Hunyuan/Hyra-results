import Formal.MatrixBlocks
import Formal.Pin
namespace HYM072
open Matrix
open scoped Kronecker

def portEdgeCoords (reverse : Bool) (E : Type*) : Bool × (Bool × E) ≃ (Bool × Bool) × E :=
  if reverse then (Equiv.prodAssoc Bool Bool E).symm
  else (Equiv.prodAssoc Bool Bool E).symm.trans ((Equiv.prodComm Bool Bool).prodCongr (Equiv.refl E))

noncomputable def orientedPortEdge (reverse : Bool) (E : Type*) [DecidableEq E] :=
  (fixedInteraction ⊗ₖ (1 : Matrix E E ℂ)).submatrix (portEdgeCoords reverse E) (portEdgeCoords reverse E)
end HYM072
