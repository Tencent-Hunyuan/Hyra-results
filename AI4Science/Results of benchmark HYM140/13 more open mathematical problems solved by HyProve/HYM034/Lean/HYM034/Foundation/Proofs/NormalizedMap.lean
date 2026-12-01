module

public import HYM034.Foundation.Proofs.QuadraticConjugacy
public import HYM034.Foundation.Proofs.EigenCoordinates

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def normalizerComplexInv (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (normalizerPlaneInv (Complex.equivRealProdCLM z))

theorem analyticAt_normalizerComplex : AnalyticAt ℝ normalizerComplex 0 := by
  have hp : AnalyticAt ℝ normalizerPlane (Complex.equivRealProdCLM (0 : ℂ)) := by
    simpa only [map_zero] using analyticAt_normalizerPlane
  have h := hp.comp (Complex.equivRealProdCLM.analyticAt (0 : ℂ))
  exact (Complex.equivRealProdCLM.symm.analyticAt _).comp
    (f := fun z => normalizerPlane (Complex.equivRealProdCLM z)) (x := (0 : ℂ)) h

theorem analyticAt_normalizerComplexInv : AnalyticAt ℝ normalizerComplexInv 0 := by
  have hp : AnalyticAt ℝ normalizerPlaneInv (Complex.equivRealProdCLM (0 : ℂ)) := by
    simpa only [map_zero] using analyticAt_normalizerPlaneInv
  have h := hp.comp (Complex.equivRealProdCLM.analyticAt (0 : ℂ))
  exact (Complex.equivRealProdCLM.symm.analyticAt _).comp
    (f := fun z => normalizerPlaneInv (Complex.equivRealProdCLM z)) (x := (0 : ℂ)) h

@[simp] theorem normalizerComplex_zero : normalizerComplex 0 = 0 := by
  change Complex.equivRealProdCLM.symm (normalizerPlane 0) = 0
  rw [normalizerPlane_zero, map_zero]

theorem normalizerComplex_local_inverse :
    (∀ᶠ z in 𝓝 (0 : ℂ), normalizerComplexInv (normalizerComplex z) = z) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), normalizerComplex (normalizerComplexInv z) = z) := by
  have hR : Tendsto Complex.equivRealProdCLM (𝓝 (0 : ℂ)) (𝓝 (0 : Plane)) := by
    simpa only [map_zero] using Complex.equivRealProdCLM.continuous.tendsto (0 : ℂ)
  constructor
  · filter_upwards [hR.eventually normalizerPlane_local_inverse.1] with z hz
    simpa only [normalizerComplex, normalizerComplexInv,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] using
      congrArg Complex.equivRealProdCLM.symm hz
  · filter_upwards [hR.eventually normalizerPlane_local_inverse.2] with z hz
    simpa only [normalizerComplex, normalizerComplexInv,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] using
      congrArg Complex.equivRealProdCLM.symm hz

def quadraticallyNormalizedF (z : ℂ) : ℂ :=
  normalizerComplexInv (complexF (normalizerComplex z))

@[simp] theorem complexF_zero : complexF 0 = 0 := by
  simp [complexF, localT_formula, Q]

/-- The genuine conjugated map has no quadratic terms. All inverse maps here
are the explicit local inverses already proved, not postulated formal series. -/
theorem quadraticallyNormalizedF_error :
    (fun z => quadraticallyNormalizedF z - multiplier * z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  have hφ : Tendsto normalizerComplex (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [ContinuousAt, normalizerComplex_zero] using
      analyticAt_normalizerComplex.continuousAt
  have hF : Tendsto complexF (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [ContinuousAt, complexF_zero] using hasFDerivAt_complexF.continuousAt
  have hM : Tendsto (fun z : ℂ => multiplier * z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => multiplier * z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc.tendsto (0 : ℂ)
  have hp := (hF.comp hφ).prodMk_nhds (hφ.comp hM)
  have hi := analyticAt_normalizerComplexInv.hasStrictFDerivAt.isBigO_sub.comp_tendsto hp
  have hb := hi.trans normalizer_semiconjugacy_error
  refine hb.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hM.eventually normalizerComplex_local_inverse.1] with z hz
  simp only [Function.comp_apply, hz, quadraticallyNormalizedF]

end HYM034.Foundation.Construction
