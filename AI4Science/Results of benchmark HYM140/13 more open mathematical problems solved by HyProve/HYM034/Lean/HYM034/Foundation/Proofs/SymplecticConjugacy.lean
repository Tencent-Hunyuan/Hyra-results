module

public import HYM034.Foundation.Proofs.SymplecticGerms

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem PreservesFormAt.linear_conjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ωE : E → E → ℝ} {ωF : F → F → ℝ} (L : E ≃L[ℝ] F)
    (hL : ∀ v w, ωF (L v) (L w) = ωE v w) {f : E → E} {x : F}
    (hf : PreservesFormAt ωE f (L.symm x)) :
    PreservesFormAt ωF (fun y => L (f (L.symm y))) x := by
  have hd := L.hasFDerivAt.comp (f := fun y : F => f (L.symm y)) x
    (hf.1.hasFDerivAt.comp x L.symm.hasFDerivAt)
  simp only [Function.comp_def] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  intro v w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hL, hf.2]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hL (L.symm v) (L.symm w)).symm

def complexArea (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

theorem complexCoords_preserves_form (v w : Plane) :
    complexArea (complexCoords v) (complexCoords w) = areaForm v w := by
  change areaForm (theta v) (theta w) = _
  exact theta_preservesAreaForm v w

theorem analyticAt_complexF : AnalyticAt ℝ complexF 0 := by
  have ht : AnalyticAt ℝ localT (complexCoords.symm (0 : ℂ)) := by
    simpa only [map_zero] using analyticAt_localT
  exact (complexCoords.analyticAt _).comp
    (f := fun z : ℂ => localT (complexCoords.symm z)) (x := 0)
    (ht.comp (complexCoords.symm.analyticAt _))

theorem complexF_preserves_area_germ :
    ∀ᶠ z in 𝓝 (0 : ℂ), PreservesFormAt complexArea complexF z := by
  have ht : Tendsto complexCoords.symm (𝓝 (0 : ℂ)) (𝓝 (0 : Plane)) := by
    simpa only [map_zero] using complexCoords.symm.continuous.tendsto (0 : ℂ)
  filter_upwards [ht.eventually localT_preserves_area_germ] with z hz
  exact hz.linear_conjugate complexCoords complexCoords_preserves_form

theorem normalizerComplex_preserves_area_germ :
    ∀ᶠ z in 𝓝 (0 : ℂ), PreservesFormAt complexArea normalizerComplex z := by
  have ht : Tendsto Complex.equivRealProdCLM (𝓝 (0 : ℂ)) (𝓝 (0 : Plane)) := by
    simpa only [map_zero] using Complex.equivRealProdCLM.continuous.tendsto (0 : ℂ)
  filter_upwards [ht.eventually normalizerPlane_preserves_form_germ] with z hz
  exact hz.linear_conjugate Complex.equivRealProdCLM.symm (by intros; rfl)

@[simp] theorem normalizerComplexInv_zero : normalizerComplexInv 0 = 0 := by
  change Complex.equivRealProdCLM.symm (normalizerPlaneInv 0) = 0
  rw [normalizerPlaneInv_zero, map_zero]

theorem normalizerComplexInv_preserves_area_germ :
    ∀ᶠ z in 𝓝 (0 : ℂ), PreservesFormAt complexArea normalizerComplexInv z :=
  preservesFormAt_inverse_germ analyticAt_normalizerComplexInv normalizerComplexInv_zero
    normalizerComplex_preserves_area_germ normalizerComplex_local_inverse.2

@[simp] theorem quadraticallyNormalizedF_zero : quadraticallyNormalizedF 0 = 0 := by
  simp only [quadraticallyNormalizedF, normalizerComplex_zero, complexF_zero,
    normalizerComplexInv_zero]

theorem analyticAt_quadraticallyNormalizedF : AnalyticAt ℝ quadraticallyNormalizedF 0 := by
  have ht : AnalyticAt ℝ complexF (normalizerComplex (0 : ℂ)) := by
    simpa only [normalizerComplex_zero] using analyticAt_complexF
  have hi : AnalyticAt ℝ normalizerComplexInv (complexF (normalizerComplex (0 : ℂ))) := by
    simpa only [normalizerComplex_zero, complexF_zero] using analyticAt_normalizerComplexInv
  exact hi.comp (f := fun z => complexF (normalizerComplex z)) (x := 0)
    (ht.comp analyticAt_normalizerComplex)

/-- Area preservation is established for the genuine conjugated analytic map
on a neighborhood of the fixed point, not only for its linearization. -/
theorem quadraticallyNormalizedF_preserves_area_germ :
    ∀ᶠ z in 𝓝 (0 : ℂ), PreservesFormAt complexArea quadraticallyNormalizedF z := by
  have hφ : Tendsto normalizerComplex (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [ContinuousAt, normalizerComplex_zero] using analyticAt_normalizerComplex.continuousAt
  have hF : Tendsto complexF (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [ContinuousAt, complexF_zero] using analyticAt_complexF.continuousAt
  filter_upwards [normalizerComplex_preserves_area_germ,
    hφ.eventually complexF_preserves_area_germ,
    (hF.comp hφ).eventually normalizerComplexInv_preserves_area_germ] with z hφz hFz hiz
  exact hiz.comp (hFz.comp hφz)

theorem hasFDerivAt_quadraticallyNormalizedF :
    HasFDerivAt quadraticallyNormalizedF
      (multiplier • ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  have hh := quadraticallyNormalizedF_error.trans_isLittleO
    (isLittleO_norm_pow_id (by omega : 1 < 3))
  simpa only [zero_add, quadraticallyNormalizedF_zero, sub_zero,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hh

end HYM034.Foundation.Construction
