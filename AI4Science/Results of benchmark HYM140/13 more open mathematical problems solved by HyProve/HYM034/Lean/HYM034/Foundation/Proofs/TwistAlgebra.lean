module

public import HYM034.Foundation.Proofs.Linearization
public import HYM034.Foundation.Proofs.Multiplier

@[expose] public section

noncomputable section

namespace HYM034.Foundation.Construction

def gamma : ℝ := Real.sqrt (Real.sqrt 7)

theorem gamma_pos : 0 < gamma := by
  unfold gamma
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem gamma_sq : gamma ^ 2 = Real.sqrt 7 := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem sqrt_seven_sq : Real.sqrt 7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)

theorem gamma_fourth : gamma ^ 4 = 7 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, gamma_sq, sqrt_seven_sq]

def theta (x : Plane) : Plane :=
  (2 * (x.1 + x.2 / 4) / gamma, gamma * x.2 / 2)

def thetaInv (x : Plane) : Plane :=
  (gamma * x.1 / 2 - x.2 / (2 * gamma), 2 * x.2 / gamma)

theorem thetaInv_theta (x : Plane) : thetaInv (theta x) = x := by
  have hg := ne_of_gt gamma_pos
  ext <;> simp [theta, thetaInv] <;> field_simp
  all_goals ring

theorem theta_thetaInv (x : Plane) : theta (thetaInv x) = x := by
  have hg := ne_of_gt gamma_pos
  ext <;> simp [theta, thetaInv] <;> field_simp
  all_goals ring

/-- Coefficients written in equation (2.6). `ComplexJets.lean` proves their
connection to the actual rational map; it is not imposed as a definition. -/
def f20 : ℂ := (gamma : ℂ) * (7 - 5 * Complex.I * (Real.sqrt 7 : ℂ)) / 28
def f11 : ℂ := -(gamma : ℂ) * (7 - Complex.I * (Real.sqrt 7 : ℂ)) / 7
def f02 : ℂ := (gamma : ℂ) * (63 + 11 * Complex.I * (Real.sqrt 7 : ℂ)) / 112
def f21 : ℂ := -11 * (5 * (Real.sqrt 7 : ℂ) + 17 * Complex.I) / 56

def h20 : ℂ := 2 * Complex.I * (gamma : ℂ) * (Real.sqrt 7 : ℂ) / 7
def h11 : ℂ := 4 * Complex.I * (gamma : ℂ) * (Real.sqrt 7 : ℂ) / 7
def h02 : ℂ := (gamma : ℂ) * (7 - 37 * Complex.I * (Real.sqrt 7 : ℂ)) / 280

def betaComputed : ℂ :=
  f21 + 2 * f20 * h11 + f11 * h20 + f11 * star h11 + 2 * f02 * star h02

def beta : ℂ := 81 * ((Real.sqrt 7 : ℂ) + 3 * Complex.I) / 140

theorem betaComputed_eq_beta : betaComputed = beta := by
  apply Complex.ext
  all_goals norm_num [betaComputed, f21, f20, f11, f02, h20, h11, h02, beta,
      Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals simp only [gamma_sq, sqrt_seven_sq]
  all_goals ring_nf
  all_goals norm_num [sqrt_seven_sq]

theorem multiplier_ne_zero : multiplier ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [multiplier] at he

theorem beta_eq_mul_twist : beta = multiplier * (81 * Complex.I / 35) := by
  apply Complex.ext <;> norm_num [beta, multiplier, Complex.mul_re, Complex.mul_im]
  all_goals ring

theorem computed_twist : betaComputed / multiplier = 81 * Complex.I / 35 := by
  rw [betaComputed_eq_beta, beta_eq_mul_twist]
  exact mul_div_cancel_left₀ _ multiplier_ne_zero

theorem computed_twist_im : (betaComputed / multiplier).im = 81 / 35 := by
  rw [computed_twist]
  norm_num

theorem computed_twist_im_ne_zero : (betaComputed / multiplier).im ≠ 0 := by
  rw [computed_twist_im]
  norm_num

end HYM034.Foundation.Construction
