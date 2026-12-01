module

public import HYM034.Foundation.Proofs.ComplexJets
public import HYM034.Foundation.Proofs.Symplectic

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem theta_preservesAreaForm (v w : Plane) :
    areaForm (theta v) (theta w) = areaForm v w := by
  have hg := ne_of_gt gamma_pos
  unfold theta areaForm
  dsimp
  field_simp
  ring

theorem thetaInv_preservesAreaForm (v w : Plane) :
    areaForm (thetaInv v) (thetaInv w) = areaForm v w := by
  have h := theta_preservesAreaForm (thetaInv v) (thetaInv w)
  simpa only [theta_thetaInv] using h.symm

theorem complexCoords_linearT (x : Plane) :
    complexCoords (linearT x) = multiplier * complexCoords x := by
  rw [complexCoords_apply, complexCoords_apply, linearT_apply]
  apply Complex.ext
  all_goals norm_num [theta, multiplier, Complex.mul_re, Complex.mul_im]
  all_goals have hg := ne_of_gt gamma_pos
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [gamma_sq]
  all_goals ring_nf
  all_goals norm_num [sqrt_seven_sq]
  all_goals ring

/-- The multiplier belongs to the derivative of the actual conjugated map. -/
theorem hasFDerivAt_complexF :
    HasFDerivAt complexF
      (multiplier • ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
  have h₁ : HasFDerivAt (fun z : ℂ => localT (complexCoords.symm z))
      (linearT.comp (complexCoords.symm : ℂ →L[ℝ] Plane)) 0 := by
    have ht : HasFDerivAt localT linearT (complexCoords.symm (0 : ℂ)) := by
      simpa only [map_zero] using hasFDerivAt_localT
    exact ht.comp (0 : ℂ) complexCoords.symm.hasFDerivAt
  have h₂ := complexCoords.hasFDerivAt.comp
    (f := fun z : ℂ => localT (complexCoords.symm z)) 0 h₁
  have hd : (complexCoords : Plane →L[ℝ] ℂ).comp
      (linearT.comp (complexCoords.symm : ℂ →L[ℝ] Plane)) =
      multiplier • ContinuousLinearMap.id ℝ ℂ := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [complexCoords_linearT, complexCoords.apply_symm_apply]
  exact h₂.congr_fderiv hd

end HYM034.Foundation.Construction
