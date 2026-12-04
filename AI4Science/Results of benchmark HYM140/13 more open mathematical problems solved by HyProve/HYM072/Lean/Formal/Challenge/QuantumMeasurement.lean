import Formal.QuantumMeasurement

namespace HYM072
open Matrix
variable {W C : Type} [Fintype W] [Nonempty W] [DecidableEq W] [Fintype C] [Nonempty C] [DecidableEq C]

theorem measured_acceptance_operator (p : Bool × (W×C)→Bool × (W×C)) :
    (plusAmplitudes p)ᴴ * plusAmplitudes p=programAcceptance p := by
  sorry


theorem verifier_peak_attained (p : Bool × (W×C)→Bool × (W×C)) :
    let A := programAcceptance p
    (∀ x : EuclideanSpace ℂ W, x≠0 → (toEuclideanCLM (𝕜:=ℂ) A).rayleighQuotient x≤matrixPeak A) ∧
    ∃ x : EuclideanSpace ℂ W, ‖x‖=1 ∧ (toEuclideanCLM (𝕜:=ℂ) A).rayleighQuotient x=matrixPeak A := by
  sorry

end HYM072
