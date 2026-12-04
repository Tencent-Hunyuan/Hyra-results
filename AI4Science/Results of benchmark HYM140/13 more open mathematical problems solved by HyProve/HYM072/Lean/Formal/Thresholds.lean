import Formal.Verifier
import Formal.Promises
namespace HYM072
/-- Length-only completeness threshold; soundness is the constant 3/4. -/
def completeness (q Γ : ℚ) := 3/4 + 1/(16*q*Γ)
noncomputable def selectorPeak (σ Γ t E : ℝ) := 3/4 + σ/(2*Γ)*(t-E)
end HYM072
