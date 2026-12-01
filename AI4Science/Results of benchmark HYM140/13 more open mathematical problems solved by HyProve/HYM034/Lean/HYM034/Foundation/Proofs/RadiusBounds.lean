module

public import HYM034.Foundation.Proofs.RationalInvariantCurve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- A deliberately coarse full-shear bound. The actual mean twist stays
bounded away from zero even though this full Fourier bound grows. -/
def radiusShear (N g r : ℝ) : ℝ :=
  80 * (N * (1 + (g*r^2)⁻¹)) * N * (g*r^2)⁻¹ + 1

def scaledFrame (N g r : ℝ) : ℝ := N * (r^2 + g⁻¹)
def scaledShear (N g r : ℝ) : ℝ := 80*N^2*(r^2+g⁻¹)*g⁻¹+r^4
def scaledSolver (D δ N g τ r : ℝ) : ℝ :=
  let M := (4*D*δ)⁻¹
  let L := scaledShear N g r
  (M*r^4+(M*L+r^6)/τ)*(r^6+L*M)+M*r^10

def scaledCorrection (D δ N g τ r : ℝ) : ℝ :=
  4*(scaledFrame N g r)^2*scaledSolver D δ N g τ r

def scaledError (D δ N g τ r : ℝ) : ℝ :=
  let G := scaledFrame N g r
  let L := scaledShear N g r
  let O := scaledSolver D δ N g τ r
  let B := fourierDerivativeBound 1 (2*δ)
  G*((3*r^4+2*L)*8*G^2*B*O)*r^10+G*B*r^30+
    500*(scaledCorrection D δ N g τ r)^2

theorem radius_frame_identity (N g : ℝ) {r : ℝ} (hr : r ≠ 0) :
    N*(1+(g*r^2)⁻¹) = scaledFrame N g r / r^2 := by
  simp only [mul_inv_rev, scaledFrame]
  field_simp

theorem radius_shear_identity (N g : ℝ) {r : ℝ} (hr : r ≠ 0) :
    radiusShear N g r = scaledShear N g r / r^4 := by
  simp only [radiusShear, scaledShear, mul_inv_rev]
  field_simp

theorem radius_solver_identity (D δ N g τ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    solverOperatorBound (D*r^2) δ 2 (radiusShear N g r) τ =
      scaledSolver D δ N g τ r / r^12 := by
  rw [radius_shear_identity N g hr]
  simp only [solverOperatorBound, cohomologyBound, scaledSolver]
  norm_num
  field_simp

theorem radius_correction_identity (D δ N g τ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    kamCorrectionBound (D*r^2) δ 2 (N*(1+(g*r^2)⁻¹)) (radiusShear N g r) τ =
      scaledCorrection D δ N g τ r / r^16 := by
  rw [kamCorrectionBound, radius_frame_identity N g hr, radius_solver_identity D δ N g τ hr]
  unfold scaledCorrection
  field_simp

theorem radius_error_identity (D δ N g τ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    kamErrorBound (D*r^2) δ 2 (N*(1+(g*r^2)⁻¹)) (radiusShear N g r) τ =
      scaledError D δ N g τ r / r^32 := by
  rw [kamErrorBound, radius_correction_identity D δ N g τ hr,
    radius_frame_identity N g hr, radius_solver_identity D δ N g τ hr,
    radius_shear_identity N g hr]
  unfold scaledError
  field_simp

theorem scaled_correction_continuous (D δ N g τ : ℝ) :
    Continuous (scaledCorrection D δ N g τ) := by
  unfold scaledCorrection scaledFrame scaledSolver scaledShear
  fun_prop

theorem scaled_error_continuous (D δ N g τ : ℝ) :
    Continuous (scaledError D δ N g τ) := by
  unfold scaledError scaledCorrection scaledFrame scaledSolver scaledShear
  fun_prop

/-- The perturbation of the mean twist tends to zero with this neighborhood.
All apparently singular factors have been cancelled explicitly. -/
theorem radius_perturbation_identity (N g : ℝ) {r : ℝ} (hr : r ≠ 0) :
    shearPerturbationBound N (g*r^2) (r^10) (r^10) =
      2000*N^2*(g⁻¹)^2*r^6+160*N*(g⁻¹)^2*r^6+640*N^3*(g⁻¹)^3*r^4 := by
  unfold shearPerturbationBound
  simp only [mul_inv_rev, inv_pow]
  field_simp
  all_goals ring

end HYM034.Foundation.Construction
