import Formal.Fibre
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace HYM072

abbrev Mediator := EuclideanSpace ℝ (Fin 4)
noncomputable def basis00 : Mediator := PiLp.single 2 0 1

end HYM072
