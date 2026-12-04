import Formal.PhysicalChains
namespace HYM072
open Matrix
noncomputable def physicalEdgeFibre (s t : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (chainEdges (!s) (!t) i j : ℂ)
end HYM072
