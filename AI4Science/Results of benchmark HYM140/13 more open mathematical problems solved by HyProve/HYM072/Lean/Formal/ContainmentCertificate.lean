import Formal.VerifierResources
import Formal.QuantumMeasurement
namespace HYM072
def matrixBound (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) : ℕ :=
  4+∑ b, ∑ a, ⌈|approx 3 a b|⌉₊
noncomputable def VerifierCode.acceptance (v : VerifierCode)
    (x : EuclideanSpace ℂ (Spin (Fin v.witnesses))) :=
  (Matrix.toEuclideanCLM (𝕜:=ℂ) (programAcceptance v.action)).rayleighQuotient x
end HYM072
