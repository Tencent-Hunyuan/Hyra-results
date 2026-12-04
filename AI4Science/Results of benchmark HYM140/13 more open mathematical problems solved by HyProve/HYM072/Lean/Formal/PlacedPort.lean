import Formal.PortCoordinates
namespace HYM072
open Matrix
open scoped Kronecker
noncomputable def portEnvironment {E : Type*} [DecidableEq E] (Y : Matrix (Bool × E) (Bool × E) ℂ) :=
  portIncident ⊗ₖ (1 : Matrix E E ℂ)+portCentre Y
end HYM072
