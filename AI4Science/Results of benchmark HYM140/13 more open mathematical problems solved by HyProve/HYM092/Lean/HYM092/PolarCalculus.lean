module

public import HYM092.PolarBase
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! First derivatives and conformal transformation of the planar
Laplacian on the logarithmic cylinder. The mixed Hessian entries cancel
algebraically, without needing equality of mixed partial derivatives. -/

@[expose] public section
noncomputable section
open Real
open scoped ContDiff
namespace HYM092.Polar

private def radialVel (t a : ℝ) : Plane :=
  (-exp (-t) * cos a, -exp (-t) * sin a)
private def angularVel (t a : ℝ) : Plane :=
  (-exp (-t) * sin a, exp (-t) * cos a)

private theorem exp_neg_hasDeriv (t : ℝ) :
    HasDerivAt (fun x => exp (-x)) (-exp (-t)) t := by
  simpa [Function.comp_def] using! (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg

private theorem radial_hasDeriv (t a : ℝ) :
    HasDerivAt (fun x => cylPoint x a) (radialVel t a) t :=
  ((exp_neg_hasDeriv t).mul_const _).prodMk ((exp_neg_hasDeriv t).mul_const _)

private theorem radialVel_hasDeriv (t a : ℝ) :
    HasDerivAt (fun x => radialVel x a) (cylPoint t a) t := by
  simpa only [radialVel, cylPoint, neg_neg, Pi.neg_apply] using!
    (((exp_neg_hasDeriv t).neg.mul_const (cos a)).prodMk
      ((exp_neg_hasDeriv t).neg.mul_const (sin a)))

private theorem angular_hasDeriv (t a : ℝ) :
    HasDerivAt (cylPoint t) (angularVel t a) a := by
  change HasDerivAt (fun x => (exp (-t)*cos x,exp (-t)*sin x)) _ a
  simpa only [angularVel, mul_neg, neg_mul] using!
    (((Real.hasDerivAt_cos a).const_mul (exp (-t))).prodMk ((Real.hasDerivAt_sin a).const_mul (exp (-t))))

private theorem angularVel_hasDeriv (t a : ℝ) :
    HasDerivAt (angularVel t) (radialVel t a) a := by
  change HasDerivAt (fun x => (-exp (-t)*sin x,exp (-t)*cos x)) _ a
  simpa only [radialVel, mul_neg, neg_mul] using!
    (((Real.hasDerivAt_sin a).const_mul (-exp (-t))).prodMk ((Real.hasDerivAt_cos a).const_mul (exp (-t))))

private theorem clm_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane →L[ℝ] E) (x y : ℝ) :
    L (x,y) = x • L (1,0) + y • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

private theorem hess_parts (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (x y : ℝ) :
    B (x,y) (x,y) = x^2 * B (1,0) (1,0) +
      x*y * (B (1,0) (0,1) + B (0,1) (1,0)) + y^2 * B (0,1) (0,1) := by
  rw [clm_parts B x y, add_apply, smul_apply,
    smul_apply, clm_parts (B (1,0)) x y, clm_parts (B (0,1)) x y]
  simp only [smul_eq_mul]
  ring

private theorem lap_hessian {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : Plane) :
    lap φ p = (fderiv ℝ (fderiv ℝ φ) p) (1,0) (1,0) + (fderiv ℝ (fderiv ℝ φ) p) (0,1) (0,1) := by
  have h := ((contDiff_infty_iff_fderiv.mp hφ).2.differentiable (by simp) p).hasFDerivAt
  have he (e : Plane) : fderiv ℝ (fun z => fderiv ℝ φ z e) p e =
      (fderiv ℝ (fderiv ℝ φ) p e) e := by
    have hh := (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p h).fderiv)
    have hv := congrArg (fun L : Plane →L[ℝ] ℝ => L e) hh
    exact hv
  exact congrArg₂ (·+·) (he (1,0)) (he (0,1))

private theorem second_comp {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {γ ν : ℝ → Plane} (hγ : ∀ t, HasDerivAt γ (ν t) t) {a : ℝ} {η : Plane}
    (hν : HasDerivAt ν η a) :
    deriv (deriv (fun s => φ (γ s))) a =
      (fderiv ℝ (fderiv ℝ φ) (γ a) (ν a)) (ν a) + fderiv ℝ φ (γ a) η := by
  have dφ := hφ.differentiable (by simp)
  have hdφ := (contDiff_infty_iff_fderiv.mp hφ).2.differentiable (by simp)
  have hd (t : ℝ) : deriv (fun s => φ (γ s)) t = fderiv ℝ φ (γ t) (ν t) :=
    ((dφ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  rw [funext hd]
  exact ((((hdφ (γ a)).hasFDerivAt.comp_hasDerivAt a (hγ a))).clm_apply hν).deriv

theorem pullback_dt_of_differentiableAt {φ : Plane → ℝ} {t a : ℝ}
    (hφ : DifferentiableAt ℝ φ (cylPoint t a)) :
    deriv (fun s => φ (cylPoint s a)) t =
      -exp (-t) * (cos a * dx φ (cylPoint t a) + sin a * dy φ (cylPoint t a)) := by
  change deriv (φ ∘ fun s => cylPoint s a) t = _
  rw [(hφ.hasFDerivAt.comp_hasDerivAt t (radial_hasDeriv t a)).deriv]
  rw [radialVel, clm_parts]
  simp only [smul_eq_mul, dx, dy]
  ring

theorem pullback_da_of_differentiableAt {φ : Plane → ℝ} {t a : ℝ}
    (hφ : DifferentiableAt ℝ φ (cylPoint t a)) :
    deriv (fun θ => φ (cylPoint t θ)) a =
      exp (-t) * (-sin a * dx φ (cylPoint t a) + cos a * dy φ (cylPoint t a)) := by
  change deriv (φ ∘ cylPoint t) a = _
  rw [(hφ.hasFDerivAt.comp_hasDerivAt a (angular_hasDeriv t a)).deriv]
  rw [angularVel, clm_parts]
  simp only [smul_eq_mul, dx, dy]
  ring

theorem pullback_dt {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (t a : ℝ) :
    deriv (fun s => φ (cylPoint s a)) t =
      -exp (-t) * (cos a * dx φ (cylPoint t a) + sin a * dy φ (cylPoint t a)) :=
  pullback_dt_of_differentiableAt (hφ.differentiable (by simp) _)

theorem pullback_da {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (t a : ℝ) :
    deriv (fun θ => φ (cylPoint t θ)) a =
      exp (-t) * (-sin a * dx φ (cylPoint t a) + cos a * dy φ (cylPoint t a)) :=
  pullback_da_of_differentiableAt (hφ.differentiable (by simp) _)

theorem angular_energy_le {φ : Plane → ℝ} {t a : ℝ} (hφ : DifferentiableAt ℝ φ (cylPoint t a)) :
    (deriv (fun θ => φ (cylPoint t θ)) a)^2 ≤ exp (-t)^2 *
      ((dx φ (cylPoint t a))^2 + (dy φ (cylPoint t a))^2) := by
  rw [pullback_da_of_differentiableAt hφ, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let x := dx φ (cylPoint t a)
  let y := dy φ (cylPoint t a)
  change (-sin a*x + cos a*y)^2 ≤ x^2+y^2
  calc
    _ ≤ (-sin a*x + cos a*y)^2 + (cos a*x + sin a*y)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = (cos a^2+sin a^2)*(x^2+y^2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq, one_mul]

theorem pullback_lap {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (t a : ℝ) :
    deriv (deriv (fun s => φ (cylPoint s a))) t + deriv (deriv (fun θ => φ (cylPoint t θ))) a =
      exp (-t)^2 * lap φ (cylPoint t a) := by
  rw [second_comp hφ (fun s => radial_hasDeriv s a) (radialVel_hasDeriv t a),
    second_comp hφ (angular_hasDeriv t) (angularVel_hasDeriv t a), lap_hessian hφ]
  let p := cylPoint t a
  let H := fderiv ℝ (fderiv ℝ φ) p
  let L := fderiv ℝ φ p
  have hsum (x y : ℝ) :
      (H (-x,-y) (-x,-y) + L (x,y)) + (H (-y,x) (-y,x) + L (-x,-y)) =
        (x^2+y^2)*(H (1,0) (1,0)+H (0,1) (0,1)) := by
    rw [hess_parts H (-x) (-y), hess_parts H (-y) x, clm_parts L x y, clm_parts L (-x) (-y)]
    simp only [smul_eq_mul]
    ring
  have hh := hsum p.1 p.2
  rw [← radius_sq, radius_cylPoint] at hh
  simpa only [p, H, L, radialVel, angularVel, cylPoint, neg_mul] using hh

end HYM092.Polar
