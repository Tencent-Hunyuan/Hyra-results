module

public import HYM092.DiscGreen
public import HYM092.DiscStreamGreen
public import HYM092.DiscTransfer
public import HYM092.DiscFields
public import HYM092.PolarCalculus
public import HYM092.Weak
public import HYM092.PlaneProducts

/-! The stationary equation and stream-function weak derivatives on the
entire Euclidean disk. In particular the stationary distribution acquires
no delta mass at its singular point. -/

public section
noncomputable section
open Set MeasureTheory Real Filter HYM092.Cylinder HYM092.Polar
open scoped Interval ContDiff Topology ENNReal
namespace HYM092.DiscEquation

private theorem plane_source_in_polar (P : LocalProfile) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (t a : ℝ) (ha : a ∈ Ioo (-π) π) :
    exp (-t)^2 * (Disc.U P (cylPoint t a) * lap φ (cylPoint t a) +
      Disc.U P (cylPoint t a) * (Disc.B (cylPoint t a)).1 * dx φ (cylPoint t a) +
      Disc.U P (cylPoint t a) * (Disc.B (cylPoint t a)).2 * dy φ (cylPoint t a)) =
      cylinderTestIntegrand P (pulled φ) t a := by
  have hl : radD (radD (pulled φ)) (t,a) + angD (angD (pulled φ)) (t,a) =
      exp (-t)^2 * lap φ (cylPoint t a) := pullback_lap hφ t a
  have ht : radD (pulled φ) (t,a) =
      -exp (-t) * (cos a * dx φ (cylPoint t a) + sin a * dy φ (cylPoint t a)) :=
    pullback_dt hφ t a
  have hθ : angD (pulled φ) (t,a) =
      exp (-t) * (-sin a * dx φ (cylPoint t a) + cos a * dy φ (cylPoint t a)) :=
    pullback_da hφ t a
  rw [Disc.U_cylPoint P t a ha, Disc.B_cylPoint t a ha]
  simp only [Disc.driftOnCylinder, cylinderTestIntegrand, hl,ht,hθ]
  field_simp
  ring

theorem stationaryOfIntegrability (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    (hUC : MemLp (Disc.U P) 2 (volume.restrict (disk (exp (-A)))))
    (hb : MemLp (fun x => (Disc.B x).1) 2 (volume.restrict (disk (exp (-A)))) ∧
      MemLp (fun x => (Disc.B x).2) 2 (volume.restrict (disk (exp (-A)))))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), Disc.U P x * lap φ x + Disc.U P x * (Disc.B x).1 * dx φ x +
      Disc.U P x * (Disc.B x).2 * dy φ x) = 0 := by
  let : IsFiniteMeasure (volume.restrict (disk (exp (-A)))) := finite_disk _
  have hu₁ : IntegrableOn (fun x => Disc.U P x * (Disc.B x).1) (disk (exp (-A))) :=
    hUC.integrable_mul hb.1
  have hu₂ : IntegrableOn (fun x => Disc.U P x * (Disc.B x).2) (disk (exp (-A))) :=
    hUC.integrable_mul hb.2
  have hI : IntegrableOn (fun x => Disc.U P x * lap φ x + Disc.U P x * (Disc.B x).1 * dx φ x +
      Disc.U P x * (Disc.B x).2 * dy φ x) (disk (exp (-A))) :=
    ((integrable_test_disk (hUC.integrable (by norm_num)) (smooth_lap hφ).continuous).add
    (integrable_test_disk hu₁ (smooth_dx hφ).continuous)).add
      (integrable_test_disk hu₂ (smooth_dy hφ).continuous)
  obtain ⟨hi,he⟩ := disk_pairing hI (fun t _ a ha => plane_source_in_polar P hφ t a ha)
  rw [he]
  let g (t a : ℝ) := pulled φ (t,a)
  let gt (t a : ℝ) := radD (pulled φ) (t,a)
  obtain ⟨D,_,hD⟩ := test_boundary_estimates hφ
  apply halfline_green (boundary := radialBoundary P g gt (φ 0)) hi
    (radialBoundary_tendsto_zero P g gt (φ 0) D hD)
  · exact radialBoundary_zero_outer P hA _ (fun a => (test_boundary_vanish hSupp a).1)
      (fun a => (test_boundary_vanish hSupp a).2)
  · exact fun B hB => annulus_green P (smooth_pulled hφ) (pulled_turn φ) _ hA hB

private theorem stream_in_polar {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (α β t a : ℝ)
    (ha : a ∈ Ioo (-π) π) :
    exp (-t)^2 * (Disc.psi (cylPoint t a) *
        (α * dx φ (cylPoint t a)+β * dy φ (cylPoint t a)) +
      (-α*(Disc.B (cylPoint t a)).2+β*(Disc.B (cylPoint t a)).1)*φ (cylPoint t a)) =
    streamSource α β (pulled φ) t a := by
  have ht : radD (pulled φ) (t,a) =
      -exp (-t) * (cos a * dx φ (cylPoint t a) + sin a * dy φ (cylPoint t a)) :=
    pullback_dt hφ t a
  have hθ : angD (pulled φ) (t,a) =
      exp (-t) * (-sin a * dx φ (cylPoint t a) + cos a * dy φ (cylPoint t a)) :=
    pullback_da hφ t a
  have rot : α*dx φ (cylPoint t a)+β*dy φ (cylPoint t a) =
      compR α β a*(cos a * dx φ (cylPoint t a) + sin a * dy φ (cylPoint t a)) +
      compA α β a*(-sin a * dx φ (cylPoint t a) + cos a * dy φ (cylPoint t a)) := by
    unfold compR compA
    linear_combination -(α*dx φ (cylPoint t a)+β*dy φ (cylPoint t a)) * Real.cos_sq_add_sin_sq a
  rw [rot]
  rw [Disc.psi_cylPoint t a ha, Disc.B_cylPoint t a ha]
  simp only [Disc.driftOnCylinder,streamSource,ht,hθ,pulled,compR,compA]
  field_simp
  ring

private theorem stream_weak (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    (hPC : MemLp Disc.psi 2 (volume.restrict (disk (exp (-A)))))
    (hb : MemLp (fun x => (Disc.B x).1) 2 (volume.restrict (disk (exp (-A)))) ∧
      MemLp (fun x => (Disc.B x).2) 2 (volume.restrict (disk (exp (-A)))))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A)))
    (α β : ℝ) :
    (∫ x in disk (exp (-A)), Disc.psi x * (α * dx φ x + β * dy φ x) +
      (-α * (Disc.B x).2 + β * (Disc.B x).1)*φ x) = 0 := by
  let : IsFiniteMeasure (volume.restrict (disk (exp (-A)))) := finite_disk _
  have h₁ := hb.1.integrable (by norm_num)
  have h₂ := hb.2.integrable (by norm_num)
  have hψ := hPC.integrable (by norm_num)
  have hdir : Continuous (fun x => α * dx φ x + β * dy φ x) :=
    ((continuous_const.mul (smooth_dx hφ).continuous).add
      (continuous_const.mul (smooth_dy hφ).continuous))
  have hI : IntegrableOn (fun x => Disc.psi x * (α*dx φ x + β*dy φ x) +
        (-α*(Disc.B x).2+β*(Disc.B x).1)*φ x) (disk (exp (-A))) :=
    (integrable_test_disk hψ hdir).add
    (integrable_test_disk ((h₂.const_mul (-α)).add (h₁.const_mul β)) hφ.continuous)
  obtain ⟨hi,he⟩ := disk_pairing hI (fun t _ a ha => stream_in_polar hφ α β t a ha)
  rw [he]
  apply halfline_green (boundary:=streamBoundary α β (pulled φ)) hi
    (stream_boundary_decay hφ α β)
  · simp only [streamBoundary,pulled,fun a => (test_boundary_vanish hSupp a).1,mul_zero,
      intervalIntegral.integral_zero]
  · exact fun B hB => stream_annulus (smooth_pulled hφ) (pulled_turn φ) α β
      (by linarith [P.one_lt]) hB

theorem stream_dxOfIntegrability (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    (hPC : MemLp Disc.psi 2 (volume.restrict (disk (exp (-A)))))
    (hb : MemLp (fun x => (Disc.B x).1) 2 (volume.restrict (disk (exp (-A)))) ∧
      MemLp (fun x => (Disc.B x).2) 2 (volume.restrict (disk (exp (-A)))))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), Disc.psi x * dx φ x) =
      ∫ x in disk (exp (-A)), (Disc.B x).2 * φ x := by
  let : IsFiniteMeasure (volume.restrict (disk (exp (-A)))) := finite_disk _
  have hψ := hPC.integrable (by norm_num)
  have hbI := hb.2.integrable (by norm_num)
  have h := stream_weak P hA hPC hb hφ hSupp 1 0
  simp only [one_mul, zero_mul, add_zero,neg_mul,← sub_eq_add_neg] at h
  rw [integral_sub (integrable_test_disk hψ (smooth_dx hφ).continuous)
    (integrable_test_disk hbI hφ.continuous)] at h
  exact sub_eq_zero.mp h

theorem stream_dyOfIntegrability (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    (hPC : MemLp Disc.psi 2 (volume.restrict (disk (exp (-A)))))
    (hb : MemLp (fun x => (Disc.B x).1) 2 (volume.restrict (disk (exp (-A)))) ∧
      MemLp (fun x => (Disc.B x).2) 2 (volume.restrict (disk (exp (-A)))))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ disk (exp (-A))) :
    (∫ x in disk (exp (-A)), Disc.psi x * dy φ x) =
      -(∫ x in disk (exp (-A)), (Disc.B x).1 * φ x) := by
  let : IsFiniteMeasure (volume.restrict (disk (exp (-A)))) := finite_disk _
  have hψ := hPC.integrable (by norm_num)
  have hbI := hb.1.integrable (by norm_num)
  have h := stream_weak P hA hPC hb hφ hSupp 0 1
  simp only [one_mul,zero_mul,zero_add,neg_zero] at h
  rw [integral_add (integrable_test_disk hψ (smooth_dy hφ).continuous)
    (integrable_test_disk hbI hφ.continuous)] at h
  linarith

end HYM092.DiscEquation
