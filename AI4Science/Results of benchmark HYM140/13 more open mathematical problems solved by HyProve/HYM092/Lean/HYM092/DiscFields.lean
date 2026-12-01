module

public import HYM092.Profile
public import HYM092.PolarBase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Real Cartesian fields in the polar disk of Lemma 3.1. Angles are
principal arguments; every angular expression for the solution is periodic
on its disk of validity. All quotients in the definitions have their usual
Lean value at zero. No singular point value affects a weak pairing. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace HYM092.Disc

abbrev radius := Polar.radius
abbrev disk := Polar.disk
def angle (p : Plane) : ℝ := (polarCoord p).2
def tau (p : Plane) : ℝ := -Real.log (radius p)

def U (P : Cylinder.LocalProfile) (p : Plane) : ℝ :=
  Cylinder.physical P (tau p) (angle p)

def psi (p : Plane) : ℝ := Cylinder.stream (tau p) (angle p)

def driftOnCylinder (t θ : ℝ) : Plane :=
  ((Cylinder.streamA t θ * cos θ - Cylinder.streamT t θ * sin θ) / exp (-t),
   (Cylinder.streamA t θ * sin θ + Cylinder.streamT t θ * cos θ) / exp (-t))

def B (p : Plane) : Plane :=
  ((Cylinder.streamA (tau p) (angle p) * cos (angle p) -
      Cylinder.streamT (tau p) (angle p) * sin (angle p)) / radius p,
   (Cylinder.streamA (tau p) (angle p) * sin (angle p) +
      Cylinder.streamT (tau p) (angle p) * cos (angle p)) / radius p)

theorem tau_cylPoint (t θ : ℝ) : tau (Polar.cylPoint t θ) = t := by
  simp [tau, Polar.radius_cylPoint]

theorem U_cylPoint (P : Cylinder.LocalProfile) (t θ : ℝ) (hθ : θ ∈ Ioo (-π) π) :
    U P (Polar.cylPoint t θ) = Cylinder.physical P t θ := by
  rw [U, tau_cylPoint, angle, Polar.angle_cylPoint t θ hθ]

theorem psi_cylPoint (t θ : ℝ) (hθ : θ ∈ Ioo (-π) π) :
    psi (Polar.cylPoint t θ) = Cylinder.stream t θ := by
  rw [psi, tau_cylPoint, angle, Polar.angle_cylPoint t θ hθ]

theorem B_cylPoint (t θ : ℝ) (hθ : θ ∈ Ioo (-π) π) :
    B (Polar.cylPoint t θ) = driftOnCylinder t θ := by
  simp only [B, tau_cylPoint, angle, Polar.angle_cylPoint t θ hθ,
    Polar.radius_cylPoint, driftOnCylinder]

theorem radius_eq_norm_complex (p : Plane) :
    radius p = ‖Complex.equivRealProd.symm p‖ := by
  change Polar.radius p = _
  rw [Polar.radius_eq, Complex.norm_def, Complex.normSq_apply]
  simp [Complex.equivRealProd_symm_apply, pow_two]

theorem radius_cos (p : Plane) : radius p * cos (angle p) = p.1 := by
  rw [radius_eq_norm_complex]; change ‖Complex.equivRealProd.symm p‖ *
    cos (Complex.arg (Complex.equivRealProd.symm p)) = p.1
  rw [Complex.norm_mul_cos_arg]; simp [Complex.equivRealProd_symm_apply]

theorem radius_sin (p : Plane) : radius p * sin (angle p) = p.2 := by
  rw [radius_eq_norm_complex]; change ‖Complex.equivRealProd.symm p‖ *
    sin (Complex.arg (Complex.equivRealProd.symm p)) = p.2
  rw [Complex.norm_mul_sin_arg]; simp [Complex.equivRealProd_symm_apply]

theorem radius_pos {p : Plane} (hp : p ≠ 0) : 0 < radius p := by
  apply lt_of_le_of_ne (Polar.radius_nonneg _)
  intro hz
  change 0 = radius p at hz
  apply hp
  ext
  · have h := radius_cos p; rw [← hz, zero_mul] at h; exact h.symm
  · have h := radius_sin p; rw [← hz, zero_mul] at h; exact h.symm

theorem lt_tau_of_mem_disk {T : ℝ} {p : Plane} (hp : p ≠ 0)
    (hr : p ∈ disk (exp (-T))) : T < tau p := by
  change radius p < exp (-T) at hr
  rw [← Real.exp_log (radius_pos hp)] at hr
  rw [Real.exp_lt_exp] at hr
  dsimp [tau]; linarith

theorem psi_cartesian (p : Plane) :
    psi p = (8*p.1*p.2) / (radius p ^ 2 * tau p) := by
  by_cases hp : p = 0
  · subst p; simp [psi, Cylinder.stream, tau, Polar.radius_eq]
  · have hr := (radius_pos hp).ne'
    rw [psi, Cylinder.stream, Real.sin_two_mul, ← radius_cos p, ← radius_sin p]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hr]
    ring

theorem drift_sq (t θ : ℝ) :
    (driftOnCylinder t θ).1 ^ 2 + (driftOnCylinder t θ).2 ^ 2 =
     (Cylinder.streamA t θ ^ 2 + Cylinder.streamT t θ ^ 2) / exp (-t) ^ 2 := by
  simp only [driftOnCylinder, div_pow, ← add_div]
  congr 1
  linear_combination (Cylinder.streamA t θ ^ 2 + Cylinder.streamT t θ ^ 2) *
    (Real.cos_sq_add_sin_sq θ)

theorem psi_bound {P : Cylinder.LocalProfile} {p : Plane}
    (h : p ∈ disk (exp (-P.threshold))) : |psi p| ≤ 4 := by
  by_cases hp : p = 0
  · subst p; simp [psi, tau, Cylinder.stream, Polar.radius_eq]
  · have ht : 1 < tau p := lt_trans P.one_lt (lt_tau_of_mem_disk hp h)
    rw [psi, Cylinder.stream, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_pos (by linarith : 0<tau p), div_le_iff₀ (by linarith : 0<tau p)]
    nlinarith [Real.abs_sin_le_one (2*angle p)]

end HYM092.Disc
