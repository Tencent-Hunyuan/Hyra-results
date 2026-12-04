import Formal.CalibrationStages

namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding Polynomial
variable {A : Type} [DecidableEq A]

theorem calibration_fields (θ ρ : ℚ) (k : ℕ) (c : PortSettings) (ok : calibratePort θ ρ k=some c) :
    let d := 2^k
    let r := offsetR ρ c.xNum d
    gridSearch transverseR θ (2/(d:ℚ)) d (d^2+1)=some c.xNum ∧
    gridSearch axialR (portRemainder r) (270/(d:ℚ)) d (11*d)=some c.zNum ∧
    c.den=d ∧ c.plus=portPositive r ∧ c.minus=portNegative r := by
  sorry


theorem calibration_clock_values (z : Bool) (b : Slot A → Bits) :
    let d := value (b .den)
    value (clockBytes z b)=if z then 11*d+1 else d^2+2 := by
  sorry


theorem start_grid_eval (b : Slot A → Bits) : straightEval (startGrid false) (state b [] 0 0)=some (state b (clockBytes false b) 0 0) := by
  sorry


theorem next_grid_eval (b : Slot A → Bits) (j x : ℕ) : straightEval nextGrid (state b [] j x)=some
    (state (savedX b x) (clockBytes true (savedX b x)) 0 0) := by
  sorry


theorem last_grid_eval (b : Slot A → Bits) (θ ρ : ℚ) (k j : ℕ) (c : PortSettings) (spec : params b θ ρ (2^k))
    (ok : calibratePort θ ρ k=some c) :
    straightEval lastGrid (state (savedX b c.xNum) [] j c.zNum)=some (state (settingsBase b c) [] 0 0) := by
  sorry

end HYM072.PortCalibration
