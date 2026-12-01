module

public import HYM092.Weak
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Product rules and full-plane integration by parts used when localizing
the singular fields. -/

public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace HYM092

private theorem dir_mul {f g : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : Plane) :
    fderiv ℝ (fun x => f x * g x) p v =
    (fderiv ℝ f p v)*g p + f p*(fderiv ℝ g p v) := by
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

theorem plane_dx_mul {f g : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    dx (fun x => f x*g x) p = dx f p*g p + f p*dx g p :=
  dir_mul hf hg _

theorem plane_dy_mul {f g : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    dy (fun x => f x*g x) p = dy f p*g p + f p*dy g p :=
  dir_mul hf hg _

private theorem dir_twice_mul {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p v : Plane) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => f z*g z) x v) p v =
    fderiv ℝ (fun x => fderiv ℝ f x v) p v *g p +
    f p* fderiv ℝ (fun x => fderiv ℝ g x v) p v +
    2*(fderiv ℝ f p v)*(fderiv ℝ g p v) := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have fd : Differentiable ℝ (fun x => fderiv ℝ f x v) :=
    ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const).differentiable (by simp)
  have gd : Differentiable ℝ (fun x => fderiv ℝ g x v) :=
    ((contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const).differentiable (by simp)
  have eqn : (fun x => fderiv ℝ (fun z => f z*g z) x v) =
      fun x => fderiv ℝ f x v*g x + f x*fderiv ℝ g x v :=
    funext fun x => dir_mul (df x) (dg x) v
  rw [eqn, fderiv_fun_add (f := fun x => fderiv ℝ f x v * g x)
    (g := fun x => f x * fderiv ℝ g x v) ((fd p).mul (dg p)) ((df p).mul (gd p)), add_apply]
  rw [dir_mul (fd p) (dg p) v, dir_mul (df p) (gd p) v]
  ring

theorem plane_lap_mul {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p : Plane) :
    lap (fun x => f x*g x) p =
      lap f p*g p + f p*lap g p + 2*(dx f p*dx g p+dy f p*dy g p) := by
  unfold lap dx dy
  rw [dir_twice_mul hf hg p (1,0), dir_twice_mul hf hg p (0,1)]
  ring

theorem plane_dx_dy_eq_dy_dx {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (p : Plane) :
    dx (dy f) p = dy (dx f) p := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) p
  have ev (v w : Plane) :
      fderiv ℝ (fun x => fderiv ℝ f x w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
    change fderiv ℝ (fun x => fderiv ℝ f x ((fun _ : Plane => w) x)) p v = _
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  unfold dx dy
  rw [ev, ev]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem plane_integral_mul_dir {a φ : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hk : HasCompactSupport a) (hf : ContDiff ℝ ∞ φ) (v : Plane) :
    (∫ x, a x * fderiv ℝ φ x v) = -(∫ x, fderiv ℝ a x v * φ x) := by
  have ca : Continuous fun x => fderiv ℝ a x v :=
    (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cf : Continuous fun x => fderiv ℝ φ x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hka : HasCompactSupport (fun x => fderiv ℝ a x v) := hk.fderiv_apply ℝ v
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume))
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (ca.mul hf.continuous).integrable_of_hasCompactSupport hka.mul_right
  · exact (ha.continuous.mul cf).integrable_of_hasCompactSupport hk.mul_right
  · exact (ha.continuous.mul hf.continuous).integrable_of_hasCompactSupport hk.mul_right
  · exact fun x _ => ha.differentiable (by norm_num) x
  · exact fun x _ => hf.differentiable (by simp) x

theorem plane_integral_mul_dx {a φ : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hk : HasCompactSupport a) (hf : ContDiff ℝ ∞ φ) :
    (∫ x, a x * dx φ x) = -(∫ x, dx a x * φ x) :=
  plane_integral_mul_dir ha hk hf (1,0)

theorem plane_integral_mul_dy {a φ : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hk : HasCompactSupport a) (hf : ContDiff ℝ ∞ φ) :
    (∫ x, a x * dy φ x) = -(∫ x, dy a x * φ x) :=
  plane_integral_mul_dir ha hk hf (0,1)

end HYM092
