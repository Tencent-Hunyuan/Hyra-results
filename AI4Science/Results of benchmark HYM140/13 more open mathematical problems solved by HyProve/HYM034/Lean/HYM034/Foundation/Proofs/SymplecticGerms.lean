module

public import HYM034.Foundation.Proofs.NormalizedMap

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Differentiability and preservation of a specified bilinear form by the
actual derivative. The definition does not assume the conclusion through a
choice of derivative. -/
def PreservesFormAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E → E → ℝ) (f : E → E) (x : E) : Prop :=
  DifferentiableAt ℝ f x ∧ ∀ v w, ω (fderiv ℝ f x v) (fderiv ℝ f x w) = ω v w

theorem PreservesFormAt.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : E → E → ℝ} {f g : E → E} {x : E}
    (hf : PreservesFormAt ω f (g x)) (hg : PreservesFormAt ω g x) :
    PreservesFormAt ω (f ∘ g) x := by
  refine ⟨hf.1.comp x hg.1, ?_⟩
  intro v w
  rw [fderiv_comp x hf.1 hg.1]
  exact (hf.2 _ _).trans (hg.2 v w)

/-- An analytic local inverse preserves the form whenever the original map
does. The inverse identity and derivative identities hold on a neighborhood,
not merely at the base point. -/
theorem preservesFormAt_inverse_germ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ω : E → E → ℝ} {f g : E → E}
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (hfω : ∀ᶠ x in 𝓝 (0 : E), PreservesFormAt ω f x)
    (hfg : (f ∘ g) =ᶠ[𝓝 (0 : E)] id) :
    ∀ᶠ x in 𝓝 (0 : E), PreservesFormAt ω g x := by
  have hgt : Tendsto g (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    simpa only [ContinuousAt, hg0] using hg.continuousAt
  have hder := hfg.fderiv (𝕜 := ℝ)
  filter_upwards [hgt.eventually hfω, hg.eventually_analyticAt, hder] with x hfx hgx hdx
  refine ⟨hgx.differentiableAt, ?_⟩
  have hi : (fderiv ℝ f (g x)).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hfx.1 hgx.differentiableAt, hdx, fderiv_id]
  intro v w
  calc
    ω (fderiv ℝ g x v) (fderiv ℝ g x w) =
        ω (fderiv ℝ f (g x) (fderiv ℝ g x v))
          (fderiv ℝ f (g x) (fderiv ℝ g x w)) := (hfx.2 _ _).symm
    _ = ω v w := by
      change ω (((fderiv ℝ f (g x)).comp (fderiv ℝ g x)) v)
        (((fderiv ℝ f (g x)).comp (fderiv ℝ g x)) w) = _
      rw [hi]
      rfl

theorem localT_preserves_area_germ :
    ∀ᶠ x in 𝓝 (0 : Plane), PreservesFormAt areaForm localT x := by
  have hcV : ContinuousAt (fun x : Plane => (V (O + x)).2) 0 := by
    unfold V
    fun_prop
  have hcW : ContinuousAt (fun x : Plane => (WInv (sourceChart (V (O + x)))).2) 0 := by
    unfold WInv sourceChart V
    fun_prop (disch := norm_num [O])
  filter_upwards [hcV.eventually_ne (y := (0 : ℝ)) (by norm_num [V, O]),
    hcW.eventually_ne (y := (0 : ℝ)) (by norm_num [WInv, sourceChart, V, O])]
      with x hV hW
  have ha : HasFDerivAt (fun y : Plane => O + y) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).const_add O
  have h := ((hasFDerivAt_T (O + x) hV hW).comp x ha).sub_const O
  have hd : HasFDerivAt localT (dT (O + x)) x := by
    simpa only [localT, Function.comp_apply, ContinuousLinearMap.comp_id] using! h
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  exact preservesAreaForm_dT (O + x)

theorem normalizerPlane_preserves_form_germ :
    ∀ᶠ x in 𝓝 (0 : Plane), PreservesFormAt areaForm normalizerPlane x := by
  filter_upwards [analyticAt_normalizerPlane.eventually_analyticAt,
    normalizerPlane_preserves_area] with x ha hω
  exact ⟨ha.differentiableAt, hω⟩

@[simp] theorem normalizerPlaneInv_zero : normalizerPlaneInv 0 = 0 :=
  cubicCanonicalInv_zero _ _ _ _

theorem normalizerPlaneInv_preserves_form_germ :
    ∀ᶠ x in 𝓝 (0 : Plane), PreservesFormAt areaForm normalizerPlaneInv x :=
  preservesFormAt_inverse_germ analyticAt_normalizerPlaneInv normalizerPlaneInv_zero
    normalizerPlane_preserves_form_germ normalizerPlane_local_inverse.2

end HYM034.Foundation.Construction
