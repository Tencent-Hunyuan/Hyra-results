module

public import HYM092.PolarBase
public import HYM092.Profile
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic

/-! Smooth test jets on the logarithmic cylinder. The angular flux has
matching values on the two sides of the polar-coordinate cut. -/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace HYM092.DiscEquation

def radD (f : Plane → ℝ) (p : Plane) := deriv (fun t => f (t,p.2)) p.1
def angD (f : Plane → ℝ) (p : Plane) := deriv (fun a => f (p.1,a)) p.2

theorem radD_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radD f) := by
  have hc := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply (contDiff_const (c := ((1,0):Plane)))
  have he : radD f = fun p => fderiv ℝ f p (1,0) := by
    funext p
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  rw [he]
  exact hc

theorem angD_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (angD f) := by
  have hc := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply (contDiff_const (c := ((0,1):Plane)))
  have he : angD f = fun p => fderiv ℝ f p (0,1) := by
    funext p
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [he]
  exact hc

theorem hasRadD {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (t a : ℝ) :
    HasDerivAt (fun s => f (s,a)) (radD f (t,a)) t := by
  have hs : ContDiff ℝ ∞ (fun s => f (s,a)) := hf.comp (contDiff_id.prodMk contDiff_const)
  exact (hs.differentiable (by simp) t).hasDerivAt

theorem hasAngD {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (t a : ℝ) :
    HasDerivAt (fun s => f (t,s)) (angD f (t,a)) a := by
  have hs : ContDiff ℝ ∞ (fun s => f (t,s)) := hf.comp (contDiff_const.prodMk contDiff_id)
  exact (hs.differentiable (by simp) a).hasDerivAt

def pulled (φ : Plane → ℝ) (z : Plane) : ℝ := φ (Polar.cylPoint z.1 z.2)

theorem smooth_pulled {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (pulled φ) := by
  apply hφ.comp
  unfold Polar.cylPoint
  fun_prop

theorem cylPoint_turn (t a : ℝ) : Polar.cylPoint t (a + 2*π) = Polar.cylPoint t a := by
  simp only [Polar.cylPoint, cos_add_two_pi, sin_add_two_pi]

theorem pulled_turn (φ : Plane → ℝ) (t a : ℝ) : pulled φ (t,a+2*π) = pulled φ (t,a) := by
  simp only [pulled,cylPoint_turn]

theorem angular_turn {f : Plane → ℝ}
    (h : ∀ t a, f (t,a + 2*π) = f (t,a)) (t a : ℝ) :
    angD f (t,a+2*π) = angD f (t,a) := by
  change deriv (fun θ => f (t,θ)) (a+2*π) = deriv (fun θ => f (t,θ)) a
  rw [←deriv_comp_add_const (fun θ => f (t,θ)) (2*π)]
  exact congrArg (fun g : ℝ → ℝ => deriv g a) (funext (h t))

theorem at_cut {f : ℝ → ℝ} (h : ∀ θ, f (θ+2*π)=f θ) : f π = f (-π) := by
  simpa only [show -π+2*π=π by ring] using h (-π)

end HYM092.DiscEquation
