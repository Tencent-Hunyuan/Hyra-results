module

public import HYM092.DiscWeakForm
public import HYM092.DiscL2
public import HYM092.PlaneProducts

/-! The stationary equation and stream-function weak derivatives on the
entire Euclidean disk. In particular the stationary distribution acquires
no delta mass at its singular point. -/

public section
noncomputable section
open Set MeasureTheory Real Filter HYM092.Cylinder HYM092.Polar
open scoped Interval ContDiff Topology ENNReal
namespace HYM092.DiscEquation

theorem stationary (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), Disc.U P x * lap φ x + Disc.U P x * (Disc.B x).1 * dx φ x +
      Disc.U P x * (Disc.B x).2 * dy φ x) = 0 := by
  exact stationaryOfIntegrability P hA (local_L2 hA.le (Disc.umemLp P))
    ⟨local_L2 hA.le (Disc.bmemLp P).1, local_L2 hA.le (Disc.bmemLp P).2⟩ hφ hSupp

theorem stream_dx (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), Disc.psi x * dx φ x) =
      ∫ x in disk (exp (-A)), (Disc.B x).2 * φ x := by
  exact stream_dxOfIntegrability P hA (local_L2 hA.le (Disc.psimemLp P))
    ⟨local_L2 hA.le (Disc.bmemLp P).1, local_L2 hA.le (Disc.bmemLp P).2⟩ hφ hSupp

theorem stream_dy (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), Disc.psi x * dy φ x) =
      -(∫ x in disk (exp (-A)), (Disc.B x).1 * φ x) := by
  exact stream_dyOfIntegrability P hA (local_L2 hA.le (Disc.psimemLp P))
    ⟨local_L2 hA.le (Disc.bmemLp P).1, local_L2 hA.le (Disc.bmemLp P).2⟩ hφ hSupp

theorem divergenceFree (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), (Disc.B x).1 * dx φ x) +
      (∫ x in disk (exp (-A)), (Disc.B x).2 * dy φ x) = 0 := by
  have hx : tsupport (dx φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (1,0)
  have hy : tsupport (dy φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (0,1)
  have h₁ := stream_dy P hA (smooth_dx hφ) (hx.trans hSupp)
  have h₂ := stream_dx P hA (smooth_dy hφ) (hy.trans hSupp)
  simp_rw [plane_dx_dy_eq_dy_dx hφ] at h₂
  linarith

end HYM092.DiscEquation
