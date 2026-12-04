import Formal.PortAssembly
namespace HYM072
open Matrix
open scoped Kronecker
noncomputable def portIncident : QMatrix 3 :=
  edgeOp fixedInteraction ((0,1) : Fin 3 × Fin 3) + edgeOp fixedInteraction ((2,0) : Fin 3 × Fin 3)

noncomputable def portNominalSystem {E : Type*} [DecidableEq E] (L : PortLists)
    (Y : Matrix (Bool × E) (Bool × E) ℂ) :=
  (nominalFields L.transverse.get L.positive.get L.negative.get (3/4) (9/2) (-11/2) +
    portIncident) ⊗ₖ (1 : Matrix E E ℂ) + portCentre Y
end HYM072
