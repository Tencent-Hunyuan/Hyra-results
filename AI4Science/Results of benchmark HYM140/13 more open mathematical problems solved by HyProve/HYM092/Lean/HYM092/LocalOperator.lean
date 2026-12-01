module

public import HYM092.LocalForce

/-! The localized scalar lies in the actual maximal distributional domain
on the torus. Its forcing is supported on a regular annulus. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace HYM092.Localization
open Polar

private theorem continuous_disk_int {R : ℝ} (hR : R ≤ 1/2) {f : Plane → ℝ} (hf : Continuous f) :
    Integrable f (discVol R) := by
  let _ := finite_discVol hR
  exact (memLp_smooth_disk hR hf).integrable (by simp)

private theorem disk_ippX {R : ℝ} {a φ : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ disk R) (hφ : ContDiff ℝ ∞ φ) :
    (∫ p, a p * dx φ p ∂discVol R) = -(∫ p, dx a p * φ p ∂discVol R) := by
  rw [show (∫ p, a p * dx φ p ∂discVol R) = ∫ p, a p * dx φ p from
    integral_on_support (measurableSet_disk R) ((tsupport_mul_left _ _).trans hs),
    show (∫ p, dx a p * φ p ∂discVol R) = ∫ p, dx a p * φ p from
    integral_on_support (measurableSet_disk R) ((tsupport_mul_left _ _).trans
      ((tsupport_fderiv_apply_subset ℝ (1,0)).trans hs))]
  exact plane_integral_mul_dx ha hk hφ

private theorem disk_ippY {R : ℝ} {a φ : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ disk R) (hφ : ContDiff ℝ ∞ φ) :
    (∫ p, a p * dy φ p ∂discVol R) = -(∫ p, dy a p * φ p ∂discVol R) := by
  rw [show (∫ p, a p * dy φ p ∂discVol R) = ∫ p, a p * dy φ p from
    integral_on_support (measurableSet_disk R) ((tsupport_mul_left _ _).trans hs),
    show (∫ p, dy a p * φ p ∂discVol R) = ∫ p, dy a p * φ p from
    integral_on_support (measurableSet_disk R) ((tsupport_mul_left _ _).trans
      ((tsupport_fderiv_apply_subset ℝ (0,1)).trans hs))]
  exact plane_integral_mul_dy ha hk hφ

theorem cutGraph {R : ℝ} (D : DiskData R) (hR : R ≤ 1/2) {χ η : Plane → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ disk R)
    (hx : tsupport (dx χ) ⊆ disk R \ {0}) (hy : tsupport (dy χ) ⊆ disk R \ {0})
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) :
    OperatorGraph (extendCell (cutDrift D η)) (extendCell (cutScalar D χ)) (extendCell (cutForce D χ)) := by
  have hxC := regular_fluxX D hχ hx
  have hyC := regular_fluxY D hχ hy
  have hzer := continuous_zeroForce D hχ hx hy
  have hfor := continuous_cutForce D hχ hx hy
  refine ⟨cutScalar_l2 D hR hχ.continuous hs, ?_, ?_⟩
  · rw [L2Scalar_extendCell_iff]
    exact (test_memLp_top hfor).mono_exponent (by simp)
  intro φ
  let U₀ p := cutScalar D χ p * lap φ.val p
  let U₁ p := cutScalar D χ p * (D.b p).1 * dx φ.val p
  let U₂ p := cutScalar D χ p * (D.b p).2 * dy φ.val p
  let S₀ p := U₀ p + U₁ p + U₂ p
  let Z p := zeroForce D χ p * φ.val p
  let X p := fluxX D χ p * dx φ.val p
  let Y p := fluxY D χ p * dy φ.val p
  let DX p := dx (fluxX D χ) p * φ.val p
  let DY p := dy (fluxY D χ) p * φ.val p
  have hi₀ : Integrable U₀ (discVol R) :=
    int_disk_l2_mul₂ hR D.u2 hχ.continuous (smooth_lap φ.smooth).continuous
  have hi₁ : Integrable U₁ (discVol R) := by
    have h := int_disk_mul hR (D.u2.integrable_mul D.b12)
      (hχ.continuous.mul (smooth_dx φ.smooth).continuous)
    convert h using 1
    funext p
    dsimp [U₁,cutScalar]
    ring
  have hi₂ : Integrable U₂ (discVol R) := by
    have h := int_disk_mul hR (D.u2.integrable_mul D.b22)
      (hχ.continuous.mul (smooth_dy φ.smooth).continuous)
    convert h using 1
    funext p
    dsimp [U₂,cutScalar]
    ring
  have hiS : Integrable S₀ (discVol R) := (hi₀.add hi₁).add hi₂
  have hiX : Integrable X (discVol R) :=
    int_disk_l2_mul₂ hR D.u2 (smooth_dx hχ).continuous (smooth_dx φ.smooth).continuous
  have hiY : Integrable Y (discVol R) :=
    int_disk_l2_mul₂ hR D.u2 (smooth_dy hχ).continuous (smooth_dy φ.smooth).continuous
  have hiZ : Integrable Z (discVol R) := continuous_disk_int hR (hzer.mul φ.smooth.continuous)
  have hiDX : Integrable DX (discVol R) := continuous_disk_int hR
    (((hxC.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul φ.smooth.continuous)
  have hiDY : Integrable DY (discVol R) := continuous_disk_int hR
    (((hyC.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul φ.smooth.continuous)
  have hiSZ : Integrable (fun p => S₀ p+Z p) (discVol R) := hiS.add hiZ
  have hiXY : Integrable (fun p => X p+Y p) (discVol R) := hiX.add hiY
  have hiDXDY : Integrable (fun p => DX p+DY p) (discVol R) := hiDX.add hiDY
  have hiU₀₁ : Integrable (fun p => U₀ p+U₁ p) (discVol R) := hi₀.add hi₁
  have hstat : (∫ p, S₀ p ∂discVol R) + (∫ p, Z p ∂discVol R) +
      2 * ((∫ p, X p ∂discVol R) + ∫ p, Y p ∂discVol R) = 0 := by
    calc
      _ = ∫ p, (S₀ p + Z p) + 2 * (X p + Y p) ∂discVol R := by
        rw [integral_add hiSZ (hiXY.const_mul 2),
          integral_add hiS hiZ,integral_const_mul,integral_add hiX hiY]
      _ = ∫ p, D.u p * lap (fun y => χ y * φ.val y) p +
            D.u p * (D.b p).1 * dx (fun y => χ y * φ.val y) p +
            D.u p * (D.b p).2 * dy (fun y => χ y * φ.val y) p ∂discVol R := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        dsimp only
        rw [plane_lap_mul hχ φ.smooth p,
          plane_dx_mul (hχ.differentiable (by simp) p) (φ.smooth.differentiable (by simp) p),
          plane_dy_mul (hχ.differentiable (by simp) p) (φ.smooth.differentiable (by simp) p)]
        dsimp [S₀,U₀,U₁,U₂,Z,X,Y,cutScalar,zeroForce,fluxX,fluxY]
        ring
      _ = _ := D.stationary _ (hχ.mul φ.smooth) (compact_mul_left hc) ((tsupport_mul_left _ _).trans hs)
  have hx₀ : tsupport (fluxX D χ) ⊆ disk R :=
    (tsupport_mul_right _ _).trans (hx.trans sdiff_subset)
  have hy₀ : tsupport (fluxY D χ) ⊆ disk R :=
    (tsupport_mul_right _ _).trans (hy.trans sdiff_subset)
  have hXX : (∫ p, X p ∂discVol R) = -(∫ p, DX p ∂discVol R) :=
    disk_ippX hxC ((hc.fderiv_apply ℝ (1,0)).mul_left) hx₀ φ.smooth
  have hYY : (∫ p, Y p ∂discVol R) = -(∫ p, DY p ∂discVol R) :=
    disk_ippY hyC ((hc.fderiv_apply ℝ (0,1)).mul_left) hy₀ φ.smooth
  have hF : (∫ p, cutForce D χ p * φ.val p ∂discVol R) =
      2*((∫ p,DX p ∂discVol R) + ∫ p,DY p ∂discVol R) - ∫ p,Z p ∂discVol R := by
    calc
      _ = ∫ p, 2*(DX p+DY p) - Z p ∂discVol R := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => by dsimp [cutForce,DX,DY,Z]; ring)
      _ = _ := by
        rw [integral_sub (hiDXDY.const_mul 2) hiZ, integral_const_mul, integral_add hiDX hiDY]
  have hV : tsupport (cutScalar D χ) ⊆ disk R := (tsupport_mul_right _ _).trans hs
  have hFsup := (tsupport_cutForce D χ).trans (union_subset (hx.trans sdiff_subset) (hy.trans sdiff_subset))
  rw [weakOperator_extendCell,pairing_extendCell]
  simp_rw [(fun p => (equals_drift_where_scalar D hη p).1),
    (fun p => (equals_drift_where_scalar D hη p).2)]
  rw [disc_to_cell_integral hR ((tsupport_mul_left _ _).trans hV),
    disc_to_cell_integral hR ((tsupport_mul_left _ _).trans ((tsupport_mul_left _ _).trans hV)),
    disc_to_cell_integral hR ((tsupport_mul_left _ _).trans ((tsupport_mul_left _ _).trans hV)),
    disc_to_cell_integral hR ((tsupport_mul_left _ _).trans hFsup), hF]
  dsimp only [S₀] at hstat
  rw [integral_add hiU₀₁ hi₂, integral_add hi₀ hi₁,hXX,hYY] at hstat
  change (∫ p,U₀ p ∂discVol R)+(∫ p,U₁ p ∂discVol R)+(∫ p,U₂ p ∂discVol R) = _
  linarith

end HYM092.Localization
