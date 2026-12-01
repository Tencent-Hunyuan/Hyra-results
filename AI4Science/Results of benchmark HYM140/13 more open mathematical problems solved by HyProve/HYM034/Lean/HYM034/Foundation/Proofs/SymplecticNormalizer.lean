module

public import HYM034.Foundation.Proofs.CanonicalJets
public import HYM034.Foundation.Proofs.HamiltonianNormalizer

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def normalizerA : ℝ := -29 * gamma * Real.sqrt 7 / 120
def normalizerB : ℝ := gamma / 40
def normalizerC : ℝ := -117 * gamma * Real.sqrt 7 / 280
def normalizerD : ℝ := -gamma / 120

def normalizerPlane : Plane → Plane :=
  cubicCanonical normalizerA normalizerB normalizerC normalizerD

def normalizerPlaneInv : Plane → Plane :=
  cubicCanonicalInv normalizerA normalizerB normalizerC normalizerD

def normalizerComplex (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (normalizerPlane (Complex.equivRealProdCLM z))

/-- Identification of the actual quadratic jet with equation (2.7). -/
theorem normalizerField_matches (z : ℂ) :
    Complex.equivRealProdCLM.symm
      (cubicHamiltonianField normalizerA normalizerB normalizerC normalizerD
        (Complex.equivRealProdCLM z)) = quadraticNormalizer z := by
  apply Complex.ext
  all_goals norm_num [Complex.equivRealProdCLM_symm_apply, cubicHamiltonianField,
    quadraticForm2, normalizerA, normalizerB, normalizerC, normalizerD,
    quadraticNormalizer, h20, h11, h02, Complex.mul_re, Complex.mul_im, pow_two]
  all_goals ring

theorem analyticAt_normalizerPlane : AnalyticAt ℝ normalizerPlane 0 :=
  analyticAt_cubicCanonical_zero _ _ _ _

theorem analyticAt_normalizerPlaneInv : AnalyticAt ℝ normalizerPlaneInv 0 :=
  analyticAt_cubicCanonicalInv_zero _ _ _ _

@[simp] theorem normalizerPlane_zero : normalizerPlane 0 = 0 :=
  cubicCanonical_zero _ _ _ _

theorem hasFDerivAt_normalizerPlane :
    HasFDerivAt normalizerPlane (ContinuousLinearMap.id ℝ Plane) 0 :=
  hasFDerivAt_cubicCanonical_zero _ _ _ _

theorem normalizerPlane_local_inverse :
    (∀ᶠ z in 𝓝 (0 : Plane), normalizerPlaneInv (normalizerPlane z) = z) ∧
    (∀ᶠ z in 𝓝 (0 : Plane), normalizerPlane (normalizerPlaneInv z) = z) :=
  cubicCanonical_local_inverse _ _ _ _

theorem normalizerPlane_preserves_area :
    ∀ᶠ z in 𝓝 (0 : Plane), PreservesAreaForm (fderiv ℝ normalizerPlane z) := by
  have hA := (analyticAt_cubicXFlow normalizerA (0 : Plane)).continuousAt
  have hBA : ContinuousAt
      (fun z => cubicXXYFlow normalizerB (cubicXFlow normalizerA z)) 0 :=
    ((analyticAt_cubicXXYFlow normalizerB _ (by simp)).comp
      (analyticAt_cubicXFlow normalizerA 0)).continuousAt
  have hcB : ContinuousAt (fun z => 1 - normalizerB * (cubicXFlow normalizerA z).1) 0 := by
    fun_prop
  have hcC : ContinuousAt
      (fun z => 1 + normalizerC * (cubicXXYFlow normalizerB (cubicXFlow normalizerA z)).2) 0 := by
    fun_prop
  filter_upwards [hcB.eventually_ne (y := (0 : ℝ)) (by simp),
    hcC.eventually_ne (y := (0 : ℝ)) (by simp)] with z hB hC
  exact fderiv_cubicCanonical_preservesAreaForm _ _ _ _ z hB hC

/-- A genuine analytic symplectic change of variables has the claimed jet.
This does not assert the higher-order normal form or an invariant-curve theorem. -/
theorem normalizerComplex_second_order :
    (fun z => normalizerComplex z - z - quadraticNormalizer z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  let R := Complex.equivRealProdCLM
  have hcont : Tendsto R (𝓝 (0 : ℂ)) (𝓝 (0 : Plane)) := by
    simpa using R.continuous.tendsto (0 : ℂ)
  have h₁ := (cubicCanonical_jet normalizerA normalizerB normalizerC normalizerD).comp_tendsto hcont
  have h₂ : (fun z : ℂ => R z) =O[𝓝 (0 : ℂ)] (fun z => z) :=
    R.isBigO_comp (fun z : ℂ => z) (𝓝 0)
  have h₃ := h₁.trans (h₂.norm_left.norm_right.pow 3)
  have h₄ := (R.symm.isBigO_comp
    (fun z : ℂ => normalizerPlane (R z) - R z -
      cubicHamiltonianField normalizerA normalizerB normalizerC normalizerD (R z)) (𝓝 0)).trans h₃
  convert h₄ using 1
  funext z
  simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun q => normalizerComplex z - z - q) (normalizerField_matches z).symm

end HYM034.Foundation.Construction
