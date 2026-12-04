import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace HYM072

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Ground energy, minimized over the entire Hilbert space via its Rayleigh quotient. -/
noncomputable def ground (T : E →L[ℂ] E) : ℝ :=
  ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x

end HYM072
