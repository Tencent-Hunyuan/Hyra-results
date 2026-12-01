module

public import HYM092.Statement
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.NormNum

/-! # Identification of a weak spatial derivative on an open patch

No regularity across the boundary of the patch is needed. Smooth tests
supported in it determine the classical derivative almost everywhere. -/

public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
namespace HYM092

private theorem integrable_local_mul_test {U : Set Plane} {a φ : Plane → ℝ}
    (ha : LocallyIntegrableOn a U (volume : Measure Plane)) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => a x * φ x) := by
  have hK := ha.integrableOn_compact_subset hs hc
  have hb : IntegrableOn (fun x => a x * φ x) (tsupport φ) :=
    hK.mul_continuousOn hφ.continuousOn hc
  exact hb.integrable_of_forall_notMem_eq_zero
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])

theorem identify_weak_direction {U D : Set Plane} (hU : IsOpen U)
    (_hD : MeasurableSet D) (hUD : U ⊆ D) {f g : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hg : LocallyIntegrableOn g U (volume : Measure Plane))
    (e : Plane) (tests : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ x in D, f x * fderiv ℝ φ x e) = -(∫ x in D, g x * φ x)) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∈ U → fderiv ℝ f x e = g x := by
  let F : Plane → ℝ := fun x => fderiv ℝ f x e
  have hFc : ContinuousOn F U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have hFi : LocallyIntegrableOn F U volume := hFc.locallyIntegrableOn hU.measurableSet
  have hfi : LocallyIntegrableOn f U volume := hf.continuousOn.locallyIntegrableOn hU.measurableSet
  have hz : ∀ᵐ x ∂(volume : Measure Plane), x ∈ U → (F x - g x) = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hFi.sub hg)
    intro φ hφ hc hs
    let dφ : Plane → ℝ := fun x => fderiv ℝ φ x e
    have hdc : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hds : tsupport dφ ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ e
    have hdgc : HasCompactSupport dφ := hc.fderiv_apply ℝ e
    have hFφ := integrable_local_mul_test hFi hφ.continuous hc hs
    have hgφ := integrable_local_mul_test hg hφ.continuous hc hs
    have hfd := integrable_local_mul_test hfi hdc hdgc (hds.trans hs)
    have hfφ := integrable_local_mul_test hfi hφ.continuous hc hs
    let _ : (volume : Measure Plane).IsAddHaarMeasure :=
      inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    have hparts : (∫ x, f x * dφ x) = -(∫ x, F x * φ x) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hFφ hfd hfφ
        (fun x hx => (hf.differentiableOn (by norm_num) x (hs hx)).differentiableAt
          (hU.mem_nhds (hs hx)))
        (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
    have hleft : (∫ x in D, f x * dφ x) = ∫ x, f x * dφ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := dφ) (fun hz => hx (hUD (hs (hds hz)))),
          mul_zero]
    have hright : (∫ x in D, g x * φ x) = ∫ x, g x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hz => hx (hUD (hs hz))), mul_zero]
    have he := tests φ hφ hc hs
    change (∫ x in D, f x * dφ x) = -(∫ x in D, g x * φ x) at he
    rw [hleft, hright, hparts, neg_inj] at he
    change (∫ x, φ x * (F x - g x)) = 0
    calc
      _ = ∫ x, F x * φ x - g x * φ x := integral_congr_ae (Filter.Eventually.of_forall
        (fun x => by rw [mul_sub, mul_comm (φ x), mul_comm (φ x)]))
      _ = _ := by rw [integral_sub hFφ hgφ, he, sub_self]
  exact hz.mono fun _ hx hxu => sub_eq_zero.mp (hx hxu)

end HYM092
