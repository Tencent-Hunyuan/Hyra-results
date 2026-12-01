module

public import HYM092.Statement
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! The Euclidean radius and the cut-open logarithmic polar chart. The
Euclidean disk is deliberately distinguished from the product max-norm
ball on the coordinate plane. -/

@[expose] public section
noncomputable section
open Real Set
namespace HYM092.Polar

def radius (p : Plane) : ℝ := (polarCoord p).1
def disk (R : ℝ) : Set Plane := {p | radius p < R}
def cylPoint (τ θ : ℝ) : Plane := (exp (-τ) * cos θ, exp (-τ) * sin θ)
def strip (T : ℝ) : Set Plane := Ioi T ×ˢ Ioo (-π) π

theorem radius_eq (p : Plane) : radius p = √(p.1 ^ 2 + p.2 ^ 2) := rfl

@[fun_prop] theorem continuous_radius : Continuous radius := by
  change Continuous fun p : Plane => √(p.1 ^ 2 + p.2 ^ 2)
  fun_prop

theorem radius_nonneg (p : Plane) : 0 ≤ radius p := Real.sqrt_nonneg _

theorem radius_sq (p : Plane) : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [radius_eq, Real.sq_sqrt (by positivity)]

theorem measurableSet_disk (R : ℝ) : MeasurableSet (disk R) :=
  (isOpen_lt continuous_radius continuous_const).measurableSet

theorem radius_cylPoint (τ θ : ℝ) : radius (cylPoint τ θ) = exp (-τ) := by
  rw [radius_eq]; dsimp [cylPoint]
  calc
    _ = √(exp (-τ) ^ 2) := by
      congr 1
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    _ = _ := Real.sqrt_sq (Real.exp_pos _).le

theorem angle_cylPoint (τ θ : ℝ) (hθ : θ ∈ Ioo (-π) π) :
    (polarCoord (cylPoint τ θ)).2 = θ := by
  exact congrArg Prod.snd (polarCoord.right_inv
    (show (exp (-τ), θ) ∈ polarCoord.target from ⟨Real.exp_pos _, hθ⟩))

theorem cylPoint_mem_strip_disk {T : ℝ} {z : Plane} (hz : z ∈ strip T) :
    cylPoint z.1 z.2 ∈ disk (exp (-T)) := by
  change radius (cylPoint z.1 z.2) < exp (-T)
  rw [radius_cylPoint]
  exact exp_lt_exp.mpr (neg_lt_neg hz.1)

end HYM092.Polar
