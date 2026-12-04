import Formal.Spectral
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
namespace HYM072
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable def quad (T : E →L[ℂ] E) (x : E) := (inner ℂ (T x) x).re
end HYM072
