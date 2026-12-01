module

public import HYM034.Foundation.Proofs.HamiltonianSymmetries

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def planeRotationL (w : ℂ) : Plane →L[ℝ] Plane :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ w).comp Complex.equivRealProdCLM.symm.toContinuousLinearMap)

theorem planeRotationL_complex (w : ℂ) (z : Plane) :
    Complex.equivRealProdCLM.symm (planeRotationL w z) =
      w * Complex.equivRealProdCLM.symm z := by
  simp only [planeRotationL, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.symm_apply_apply]

theorem planeRotationL_mul (w v : ℂ) (z : Plane) :
    planeRotationL w (planeRotationL v z) = planeRotationL (w * v) z := by
  apply Complex.equivRealProdCLM.symm.injective
  simp only [planeRotationL_complex, mul_assoc]

@[simp] theorem planeRotationL_one (z : Plane) : planeRotationL 1 z = z := by
  apply Complex.equivRealProdCLM.symm.injective
  simp only [planeRotationL_complex, one_mul]

def planeRotationEquiv (w : ℂ) (hw : w * star w = 1) : Plane ≃L[ℝ] Plane where
  toFun := planeRotationL w
  invFun := planeRotationL (star w)
  map_add' := (planeRotationL w).map_add
  map_smul' := (planeRotationL w).map_smul
  left_inv := by
    intro z
    rw [planeRotationL_mul, mul_comm (star w) w, hw, planeRotationL_one]
  right_inv := by
    intro z
    rw [planeRotationL_mul, hw, planeRotationL_one]
  continuous_toFun := (planeRotationL w).continuous
  continuous_invFun := (planeRotationL (star w)).continuous

theorem planeRotationL_preserves_area {w : ℂ} (hw : w * star w = 1) :
    PreservesAreaForm (planeRotationL w) := by
  intro u v
  have hnorm := congrArg Complex.re hw
  have hnorm' : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add, Complex.one_re, pow_two] using hnorm
  have hcoords (x : Plane) : planeRotationL w x =
      (w.re * x.1 - w.im * x.2, w.re * x.2 + w.im * x.1) := by
    apply Complex.equivRealProdCLM.symm.injective
    rw [planeRotationL_complex]
    simp only [Complex.equivRealProdCLM_symm_apply]
    apply Complex.ext <;> simp
  rw [hcoords u, hcoords v]
  dsimp [areaForm]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hnorm'

theorem planeRotationEquiv_preserves_area (w : ℂ) (hw : w * star w = 1) :
    PreservesAreaForm (planeRotationEquiv w hw).toContinuousLinearMap :=
  planeRotationL_preserves_area hw

end HYM034.Foundation.Construction
