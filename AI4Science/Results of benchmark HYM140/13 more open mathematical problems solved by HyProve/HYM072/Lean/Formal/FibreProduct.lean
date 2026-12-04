import Formal.Vectors
namespace HYM072
/-- Coordinates of the tensor product in the mediator computational basis. -/
noncomputable def mediatorProduct {M : ℕ} (v : Fin M → Mediator) :
    EuclideanSpace ℝ (Fin M → Fin 4) :=
  WithLp.toLp 2 fun x => ∏ i, v i (x i)
end HYM072
