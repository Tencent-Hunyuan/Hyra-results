import Formal.CalibrationWords

namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding
variable {A : Type}

theorem shifted_field_words (v : R A → ℕ) (pos : 0<v (.slot .rhoD)) :
    let f := formulaWords fieldInputs shiftedField
    0<f.den.eval v ∧ f.eval v=offsetR ((rho A).eval v) (v (.slot .x)) (v (.slot .den)) := by
  sorry


theorem count_field_words (upper : Bool) (v : R A → ℕ) (pos : 0<v (.slot .rhoD)) :
    let r := offsetR ((rho A).eval v) (v (.slot .x)) (v (.slot .den))
    (countWord upper).eval v=if upper then portNegative r else portPositive r := by
  sorry


theorem residue_words (v : R A → ℕ) (pos : 0<v (.slot .rhoD)) :
    0<(residue A).den.eval v ∧ (residue A).eval v=portRemainder (offsetR ((rho A).eval v) (v (.slot .x)) (v (.slot .den))) := by
  sorry

end HYM072.PortCalibration
