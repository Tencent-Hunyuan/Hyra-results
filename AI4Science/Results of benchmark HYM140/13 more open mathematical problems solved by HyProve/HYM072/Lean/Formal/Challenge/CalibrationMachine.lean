import Formal.CalibrationStages

namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding Polynomial WeightedRecords
variable {A : Type} [DecidableEq A]

theorem calibration_register_program : ∃ a : Action (R A),∃ P : Polynomial ℕ,
    ∀ (b : Slot A → Bits) (θ ρ : ℚ) (k B : ℕ) (c : PortSettings),params b θ ρ (2^k) →
    calibratePort θ ρ k=some c → 2^k≤B → (∀ i,(state b [] 0 0 i).length≤B) →
    Runs a (state b [] 0 0) (state (settingsBase b c) [] 0 0) (P.eval B) := by
  sorry

end HYM072.PortCalibration
