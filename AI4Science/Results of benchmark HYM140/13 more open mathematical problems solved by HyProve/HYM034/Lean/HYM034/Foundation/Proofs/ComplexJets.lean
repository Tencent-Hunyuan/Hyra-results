module

public import HYM034.Foundation.Proofs.RealJets
public import HYM034.Foundation.Proofs.TwistAlgebra

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def thetaEquiv : Plane ≃L[ℝ] Plane where
  toFun := theta
  invFun := thetaInv
  map_add' := by
    intro x y
    ext <;> simp [theta] <;> ring
  map_smul' := by
    intro c x
    ext <;> simp [theta] <;> ring
  left_inv := thetaInv_theta
  right_inv := theta_thetaInv
  continuous_toFun := by
    unfold theta
    fun_prop
  continuous_invFun := by
    unfold thetaInv
    fun_prop

def complexCoords : Plane ≃L[ℝ] ℂ := thetaEquiv.trans Complex.equivRealProdCLM.symm

theorem complexCoords_apply (x : Plane) :
    complexCoords x = (theta x).1 + (theta x).2 * Complex.I :=
  Complex.equivRealProdCLM_symm_apply (theta x)

theorem complexCoords_symm_apply (z : ℂ) :
    complexCoords.symm z = thetaInv (z.re, z.im) := rfl

def complexF (z : ℂ) : ℂ := complexCoords (localT (complexCoords.symm z))
def complexJet3 (z : ℂ) : ℂ := complexCoords (realJet3 (complexCoords.symm z))

def f30 : ℂ := (31 * (Real.sqrt 7 : ℂ) - 3 * Complex.I) / 56
def f12 : ℂ := -(25 * (Real.sqrt 7 : ℂ) - 229 * Complex.I) / 56
def f03 : ℂ := (119 * (Real.sqrt 7 : ℂ) - 107 * Complex.I) / 224

def normalizedPolynomial (z : ℂ) : ℂ := multiplier * z +
  f20 * z ^ 2 + f11 * z * star z + f02 * (star z) ^ 2 +
  f30 * z ^ 3 + f21 * z ^ 2 * star z + f12 * z * (star z) ^ 2 + f03 * (star z) ^ 3

theorem gamma_eight : gamma ^ 8 = 49 := by
  calc
    gamma ^ 8 = (gamma ^ 4) ^ 2 := by ring
    _ = 49 := by rw [gamma_fourth]; norm_num

private theorem gamma_inv : gamma⁻¹ = gamma ^ 3 / 7 := by
  have hg : gamma ≠ 0 := ne_of_gt gamma_pos
  apply (mul_left_cancel₀ hg)
  rw [mul_inv_cancel₀ hg]
  calc
    1 = gamma ^ 4 / 7 := by rw [gamma_fourth]; norm_num
    _ = gamma * (gamma ^ 3 / 7) := by ring

private theorem gamma5 : gamma ^ 5 = 7 * gamma := by
  calc
    gamma ^ 5 = gamma ^ 4 * gamma := by ring
    _ = 7 * gamma := by rw [gamma_fourth]

private theorem gamma6 : gamma ^ 6 = 7 * gamma ^ 2 := by
  calc
    gamma ^ 6 = gamma ^ 4 * gamma ^ 2 := by ring
    _ = 7 * gamma ^ 2 := by rw [gamma_fourth]

private theorem gamma7 : gamma ^ 7 = 7 * gamma ^ 3 := by
  calc
    gamma ^ 7 = gamma ^ 4 * gamma ^ 3 := by ring
    _ = 7 * gamma ^ 3 := by rw [gamma_fourth]

private theorem gamma9 : gamma ^ 9 = 49 * gamma := by
  calc
    gamma ^ 9 = gamma ^ 8 * gamma := by ring
    _ = 49 * gamma := by rw [gamma_eight]

private theorem gamma10 : gamma ^ 10 = 49 * gamma ^ 2 := by
  calc
    gamma ^ 10 = gamma ^ 8 * gamma ^ 2 := by ring
    _ = 49 * gamma ^ 2 := by rw [gamma_eight]

private theorem gamma12 : gamma ^ 12 = 343 := by
  calc
    gamma ^ 12 = gamma ^ 8 * gamma ^ 4 := by ring
    _ = 343 := by rw [gamma_eight, gamma_fourth]; norm_num

/-- All coefficients in (2.6) come from the polynomial jet of the rational map. -/
theorem complexJet3_formula (z : ℂ) : complexJet3 z = normalizedPolynomial z := by
  have hg : gamma ≠ 0 := ne_of_gt gamma_pos
  apply Complex.ext
  all_goals simp only [complexJet3, complexCoords_apply, complexCoords_symm_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  all_goals
    norm_num [theta, thetaInv, realJet3, jetU, jetQ, w, ell, normalizedPolynomial,
      multiplier, f20, f11, f02, f30, f21, f12, f03,
      Complex.mul_re, Complex.mul_im, pow_succ]
  all_goals simp only [div_eq_mul_inv, gamma_inv, ← gamma_sq]
  all_goals ring_nf
  all_goals simp only [gamma_inv]
  all_goals ring_nf
  all_goals simp only [gamma12, gamma10, gamma9, gamma_eight,
    gamma7, gamma6, gamma5, gamma_fourth]
  all_goals ring

theorem complexF_normalizedPolynomial_error :
    (fun z => complexF z - normalizedPolynomial z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hcont : Tendsto complexCoords.symm (𝓝 (0 : ℂ)) (𝓝 (0 : Plane)) := by
    simpa using complexCoords.symm.continuous.tendsto (0 : ℂ)
  have h₁ := localT_realJet3_error.comp_tendsto hcont
  have h₂ : (fun z : ℂ => complexCoords.symm z) =O[𝓝 (0 : ℂ)] (fun z => z) :=
    complexCoords.symm.isBigO_comp (fun z : ℂ => z) (𝓝 0)
  have h₃ := h₁.trans (h₂.norm_left.norm_right.pow 4)
  have h₄ := (complexCoords.isBigO_comp
    (fun z : ℂ => localT (complexCoords.symm z) - realJet3 (complexCoords.symm z))
    (𝓝 0)).trans h₃
  convert h₄ using 1
  funext z
  rw [map_sub]
  simp only [complexF, ← complexJet3_formula, complexJet3]

end HYM034.Foundation.Construction
