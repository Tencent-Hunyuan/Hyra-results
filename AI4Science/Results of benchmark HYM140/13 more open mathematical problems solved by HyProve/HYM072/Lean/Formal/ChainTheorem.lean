import Formal.ComplexFibre
namespace HYM072
open Matrix
def IsFibreGround (L : ℝ) (p r : Bool) (w : CMediator) : Prop :=
  ‖w‖ = 1 ∧ positiveFirst w ∧
  fibreMatrix L p r *ᵥ WithLp.ofLp w = (matrixGround (fibreMatrix L p r):ℂ) • WithLp.ofLp w
end HYM072
