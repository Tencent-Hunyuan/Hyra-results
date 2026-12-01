module

public import HYM092.LocalData
public import HYM092.PlaneProducts

/-! Cutting off the stream function preserves divergence freeness. The two
distributional derivatives of the localized stream are proved separately,
and the mixed derivatives of a smooth test function then commute. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace HYM092.Localization
open Polar

theorem int_disk_l2 {R : ℝ} (hR : R ≤ 1/2) {u : Plane → ℝ} (hu : MemLp u 2 (discVol R)) :
    Integrable u (discVol R) := by
  let _ := finite_discVol hR
  exact hu.integrable (by norm_num)

theorem int_disk_mul {R : ℝ} (hR : R ≤ 1/2) {u f : Plane → ℝ}
    (hu : Integrable u (discVol R)) (hf : Continuous f) :
    Integrable (fun x => u x * f x) (discVol R) :=
  hu.mul_of_top_left (memLp_smooth_disk hR hf)

theorem int_disk_l2_mul {R : ℝ} (hR : R ≤ 1/2) {u f : Plane → ℝ}
    (hu : MemLp u 2 (discVol R)) (hf : Continuous f) :
    Integrable (fun x => u x * f x) (discVol R) :=
  int_disk_mul hR (int_disk_l2 hR hu) hf

theorem int_disk_l2_mul₂ {R : ℝ} (hR : R ≤ 1/2) {u f g : Plane → ℝ}
    (hu : MemLp u 2 (discVol R)) (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => u x * f x * g x) (discVol R) :=
  int_disk_mul hR (int_disk_l2_mul hR hu hf) hg

theorem localized_stream_y {R : ℝ} (D : DiskData R) (hR : R ≤ 1/2) {η φ : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ disk R)
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, (cutDrift D η x).1 * φ x ∂discVol R) =
      -(∫ x, D.ψ x * η x * dy φ x ∂discVol R) := by
  have hp (x : Plane) : dy (fun z => η z * φ z) x = dy η x * φ x + η x * dy φ x :=
    plane_dy_mul (hη.differentiable (by simp) x) (hφ.differentiable (by simp) x)
  have hy := D.stream_y (fun x => η x * φ x) (hη.mul hφ) (compact_mul_left hηc)
    ((tsupport_mul_left η φ).trans hs)
  simp only [hp, mul_add, ← mul_assoc] at hy
  rw [integral_add (int_disk_l2_mul₂ hR D.ψ2 (smooth_dy hη).continuous hφ.continuous)
    (int_disk_l2_mul₂ hR D.ψ2 hη.continuous (smooth_dy hφ).continuous)] at hy
  simp only [cutDrift, add_mul]
  rw [integral_add (int_disk_l2_mul₂ hR D.b12 hη.continuous hφ.continuous)
    (int_disk_l2_mul₂ hR D.ψ2 (smooth_dy hη).continuous hφ.continuous)]
  linarith

theorem localized_stream_x {R : ℝ} (D : DiskData R) (hR : R ≤ 1/2) {η φ : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ disk R)
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, (cutDrift D η x).2 * φ x ∂discVol R) =
      ∫ x, D.ψ x * η x * dx φ x ∂discVol R := by
  have hp (x : Plane) : dx (fun z => η z * φ z) x = dx η x * φ x + η x * dx φ x :=
    plane_dx_mul (hη.differentiable (by simp) x) (hφ.differentiable (by simp) x)
  have hx := D.stream_x (fun x => η x * φ x) (hη.mul hφ) (compact_mul_left hηc)
    ((tsupport_mul_left η φ).trans hs)
  simp only [hp,mul_add,← mul_assoc] at hx
  rw [integral_add (int_disk_l2_mul₂ hR D.ψ2 (smooth_dx hη).continuous hφ.continuous)
    (int_disk_l2_mul₂ hR D.ψ2 hη.continuous (smooth_dx hφ).continuous)] at hx
  simp only [cutDrift, sub_mul]
  rw [integral_sub (int_disk_l2_mul₂ hR D.b22 hη.continuous hφ.continuous)
    (int_disk_l2_mul₂ hR D.ψ2 (smooth_dx hη).continuous hφ.continuous)]
  linarith

theorem cutDrift_divergenceFree {R : ℝ} (D : DiskData R) (hR : R ≤ 1/2) {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ disk R) :
    DivergenceFree (extendCell (cutDrift D η)) := by
  rw [divergenceFree_extendCell_iff]
  intro φ
  rw [disc_to_cell_integral hR ((tsupport_mul_left _ _).trans ((tsupport_cutDrift_fst D η).trans hs)),
      disc_to_cell_integral hR ((tsupport_mul_left _ _).trans ((tsupport_cutDrift_snd D η).trans hs)),
      localized_stream_y D hR hη hηc hs (smooth_dx φ.smooth),
      localized_stream_x D hR hη hηc hs (smooth_dy φ.smooth)]
  simp only [plane_dx_dy_eq_dy_dx φ.smooth, neg_add_cancel]

end HYM092.Localization
