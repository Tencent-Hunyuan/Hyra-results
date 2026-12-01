import HYM080.Coordinates
import HYM080.ChainTime

noncomputable section

open Filter Set
open scoped Topology
namespace HYM080

def spatialValue {n : ℕ} (u : Field n) (t : ℝ) : PhysicalSpace n → ℝ :=
  Function.uncurry (u t)

def rhs {n : ℕ} (f : ℝ → ℝ) (u : Field n) (t : ℝ) (x : PhysicalSpace n) : ℝ :=
  coordinateLaplacian (spatialValue u t) x + f (spatialValue u t x)

/-- Classical evolution on strictly positive time. The vertical coordinate is
one of the N spatial Laplacian coordinates. -/
structure ClassicalEvolution {n : ℕ} (f : ℝ → ℝ) (u : Field n) : Prop where
  spatial : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (spatialValue u t)
  jointDerivative : ∀ t : ℝ, 0 < t → ∀ x : PhysicalSpace n,
    HasFDerivAt (Function.uncurry (spatialValue u))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (rhs f u t x)).coprod (fderiv ℝ (spatialValue u t) x)) (t,x)

theorem ClassicalEvolution.vertical_deriv {n : ℕ} {f : ℝ → ℝ} {u : Field n}
    (h : ClassicalEvolution f u) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    HasDerivAt (u t p) (fderiv ℝ (spatialValue u t) (p,z) (0,1)) z := by
  have hv := ((h.spatial t ht).differentiable (by decide)).differentiableAt (x := (p,z)) |>.hasFDerivAt
  exact hv.comp_hasDerivAt z ((hasDerivAt_const z p).prodMk (hasDerivAt_id z))

theorem ClassicalEvolution.positive_continuousOn {n : ℕ} {f : ℝ → ℝ} {u : Field n}
    (h : ClassicalEvolution f u) :
    ContinuousOn (Function.uncurry (spatialValue u)) (Ioi (0 : ℝ) ×ˢ (univ : Set (PhysicalSpace n))) :=
  fun _ hx => (h.jointDerivative _ hx.1 _).continuousAt.continuousWithinAt

end HYM080
