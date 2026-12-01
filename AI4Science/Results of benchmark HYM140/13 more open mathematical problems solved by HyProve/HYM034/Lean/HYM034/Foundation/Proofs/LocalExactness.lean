module

public import HYM034.Foundation.Proofs.ExactSymplectic
public import HYM034.Foundation.Proofs.SymplecticGerms
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The actual pullback defect of the Liouville form. -/
def liouvilleDefect (F : Plane → Plane) (x : Plane) : Plane →L[ℝ] ℝ :=
  (liouville (F x)).comp (fderiv ℝ F x) - liouville x

theorem hasFDerivAt_liouville (x : Plane) :
    HasFDerivAt liouville (sndL.smulRight fstL) x := by
  exact (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).smul_const fstL

theorem liouvilleDefect_derivative {F : Plane → Plane} {x : Plane}
    (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (liouvilleDefect F) x ∧
      ∀ v w : Plane, fderiv ℝ (liouvilleDefect F) x v w =
        (fderiv ℝ F x v).2 * (fderiv ℝ F x w).1 +
        (F x).2 * (fderiv ℝ (fderiv ℝ F) x v w).1 - v.2 * w.1 := by
  have hf := (hF.differentiableAt (by decide)).hasFDerivAt
  have hd := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by decide)).hasFDerivAt
  have h := (((hasFDerivAt_liouville (F x)).comp x hf).clm_comp hd).sub
    (hasFDerivAt_liouville x)
  refine ⟨h.differentiableAt, ?_⟩
  intro v w
  have he := h.fderiv
  change fderiv ℝ (liouvilleDefect F) x = _ at he
  rw [he]
  simp [liouville, fstL, sndL]
  ring

/-- In two dimensions area preservation is precisely the cancellation needed
for this one-form to be closed; symmetry of the Hessian handles the rest. -/
theorem liouvilleDefect_closed {F : Plane → Plane} {x : Plane}
    (hF : ContDiffAt ℝ 2 F x) (hω : PreservesFormAt areaForm F x) :
    ∀ v w, fderiv ℝ (liouvilleDefect F) x v w =
      fderiv ℝ (liouvilleDefect F) x w v := by
  intro v w
  rw [(liouvilleDefect_derivative hF).2 v w,
    (liouvilleDefect_derivative hF).2 w v,
    (hF.isSymmSndFDerivAt (by norm_num)).eq v w]
  have he := hω.2 v w
  dsimp [areaForm] at he
  nlinarith

/-- The primitive is obtained from the proved Poincaré lemma, not added as
an independent exactness hypothesis. -/
theorem local_exactness_of_analytic_area {F : Plane → Plane}
    (ha : AnalyticAt ℝ F 0)
    (hω : ∀ᶠ x in 𝓝 (0 : Plane), PreservesFormAt areaForm F x) :
    ∃ (δ : ℝ) (P : Plane → ℝ), 0 < δ ∧
      ∀ x ∈ Metric.ball (0 : Plane) δ,
        HasLiouvillePrimitiveAt F (fderiv ℝ F x) P x := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and hω)
  have hc : ∀ x ∈ Metric.ball (0 : Plane) δ, ContDiffAt ℝ 2 F x := by
    intro x hx
    exact (hb hx).1.contDiffAt
  obtain ⟨P, hP⟩ := (convex_ball (0 : Plane) δ).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball
    (fun x hx => (liouvilleDefect_derivative (hc x hx)).1.differentiableWithinAt)
    (fun x hx => liouvilleDefect_closed (hc x hx) (hb hx).2)
  exact ⟨δ, P, hδ, hP⟩

end HYM034.Foundation.Construction
