module

public import HYM034.Foundation.Proofs.ComplexJets

@[expose] public section

noncomputable section

namespace HYM034.Foundation.Construction

private theorem sqrt_seven_cube : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by
  calc
    Real.sqrt 7 ^ 3 = Real.sqrt 7 ^ 2 * Real.sqrt 7 := by ring
    _ = 7 * Real.sqrt 7 := by rw [sqrt_seven_sq]

def quadraticPart (z : ℂ) : ℂ := f20 * z ^ 2 + f11 * z * star z + f02 * (star z) ^ 2
def quadraticNormalizer (z : ℂ) : ℂ :=
  h20 * z ^ 2 + h11 * z * star z + h02 * (star z) ^ 2

theorem h20_solves : (multiplier ^ 2 - multiplier) * h20 = f20 := by
  apply Complex.ext
  all_goals norm_num [multiplier, h20, f20, pow_two, Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals norm_num [sqrt_seven_sq, sqrt_seven_cube]
  all_goals ring

theorem h11_solves : (multiplier * star multiplier - multiplier) * h11 = f11 := by
  apply Complex.ext
  all_goals norm_num [multiplier, h11, f11, Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals norm_num [sqrt_seven_sq, sqrt_seven_cube]
  all_goals ring

theorem h02_solves : ((star multiplier) ^ 2 - multiplier) * h02 = f02 := by
  apply Complex.ext
  all_goals norm_num [multiplier, h02, f02, pow_two, Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals norm_num [sqrt_seven_sq, sqrt_seven_cube]
  all_goals ring

theorem quadratic_homological_equation (z : ℂ) :
    quadraticNormalizer (multiplier * z) - multiplier * quadraticNormalizer z =
      quadraticPart z := by
  calc
    _ = ((multiplier ^ 2 - multiplier) * h20) * z ^ 2 +
        ((multiplier * star multiplier - multiplier) * h11) * z * star z +
        (((star multiplier) ^ 2 - multiplier) * h02) * (star z) ^ 2 := by
      simp only [quadraticNormalizer, star_mul]
      ring
    _ = _ := by rw [h20_solves, h11_solves, h02_solves]; rfl

/-- The real divergence of the quadratic normalizer is zero. -/
theorem normalizer_divergence_coefficients :
    2 * h20 + star h11 = 0 ∧ h11 + 2 * star h20 = 0 := by
  constructor
  all_goals apply Complex.ext
  all_goals norm_num [h20, h11, Complex.mul_re, Complex.mul_im]
  all_goals ring

theorem multiplier_mul_star : multiplier * star multiplier = 1 := by
  apply Complex.ext
  all_goals norm_num [multiplier, Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals norm_num [sqrt_seven_sq]

/-- The cubic term of a coordinate change itself need not vanish. Its
homological contribution at the resonant monomial always does vanish. -/
theorem cubic_resonant_homological_contribution (c : ℂ) :
    (multiplier - multiplier ^ 2 * star multiplier) * c = 0 := by
  calc
    _ = (multiplier * (1 - multiplier * star multiplier)) * c := by ring
    _ = 0 := by rw [multiplier_mul_star]; ring

end HYM034.Foundation.Construction
