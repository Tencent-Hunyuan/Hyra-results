import Formal.PortCalibration

namespace HYM072
open Matrix
open scoped Matrix.Norms.L2Operator

theorem calibrated_port_parameters (θ ρ : ℚ) (k : ℕ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) :
    ∃ s, calibratePort θ ρ k = some s ∧ s.den=2^k ∧ 0<s.xNum ∧ s.xNum≤(2^k)^2+1 ∧
      0<s.zNum ∧ s.zNum≤11*2^k ∧ s.plus≤84 ∧ s.minus≤18 ∧
      |transverseR ((s.xNum:ℚ)/s.den)-θ|≤2/(2:ℚ)^k ∧
      |axialR ((s.zNum:ℚ)/s.den)-(ρ+11/2*(1-transverseR ((s.xNum:ℚ)/s.den))
        -5/4*s.plus+11/2*s.minus)|≤270/(2:ℚ)^k := by
  sorry


theorem port_basis_norms : ‖ancillaA‖ = 5/4 ∧ ‖ancillaZ‖ = 1 := by
  sorry


theorem calibrated_port_operator (θ ρ : ℚ) (k : ℕ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) :
    ∃ s, calibratePort θ ρ k = some s ∧ ‖s.effective-portTarget θ ρ‖ ≤ 273/(2:ℝ)^k := by
  sorry

end HYM072
