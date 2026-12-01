module

public import HYM034.Foundation.Proofs.NewtonFrames

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def reducedDerivative (L : Plane →L[ℝ] Plane) (v w : Plane) : Plane →L[ℝ] Plane :=
  (frameCoordinates w).comp (L.comp (tangentFrame v))

def reducedError (L : Plane →L[ℝ] Plane) (v w : Plane) : Plane :=
  frameCoordinates w (L v - w)

def reducedShear (L : Plane →L[ℝ] Plane) (v w : Plane) : ℝ :=
  (reducedDerivative L v w (0,1)).1

theorem planeLinearMap_apply (L : Plane →L[ℝ] Plane) (z : Plane) :
    L z = z.1 • L (1,0) + z.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem tangentFrame_basis_one (v : Plane) : tangentFrame v (1,0) = v := by
  simp [tangentFrame, fstL, sndL]

theorem frameCoordinates_self {v : Plane} (hv : v ≠ 0) : frameCoordinates v v = (1,0) := by
  simpa only [tangentFrame_basis_one] using frameCoordinates_tangentFrame hv (1,0)

theorem reducedDerivative_preservesArea {L : Plane →L[ℝ] Plane}
    (hL : PreservesAreaForm L) {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) :
    PreservesAreaForm (reducedDerivative L v w) :=
  (frameCoordinates_preservesArea hw).comp (hL.comp (tangentFrame_preservesArea hv))

theorem reducedDerivative_first_column (L : Plane →L[ℝ] Plane)
    {v w : Plane} (hw : w ≠ 0) :
    reducedDerivative L v w (1,0) = (1,0) + reducedError L v w := by
  simp only [reducedDerivative, ContinuousLinearMap.comp_apply, tangentFrame_basis_one,
    reducedError, map_sub, frameCoordinates_self hw]
  abel

/-- The exact triangularization formula. The deviation from the triangular
matrix is determined by the derivative of the invariance error. -/
theorem automatic_reducibility {L : Plane →L[ℝ] Plane} (hL : PreservesAreaForm L)
    {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : 1 + (reducedError L v w).1 ≠ 0) (z : Plane) :
    reducedDerivative L v w z =
      ((1 + (reducedError L v w).1) * z.1 + reducedShear L v w * z.2,
       (reducedError L v w).2 * z.1 +
         ((1 + reducedShear L v w * (reducedError L v w).2) /
           (1 + (reducedError L v w).1)) * z.2) := by
  let A := reducedDerivative L v w
  let e := reducedError L v w
  let S := reducedShear L v w
  have hc : A (1,0) = (1 + e.1, e.2) := by
    have hcol := reducedDerivative_first_column (v := v) L hw
    change A (1,0) = (1,0) + e at hcol
    rw [hcol]
    ext <;> simp
  have hdet : (1 + e.1) * (A (0,1)).2 - e.2 * S = 1 := by
    have hh := reducedDerivative_preservesArea hL hv hw (1,0) (0,1)
    change areaForm (A (1,0)) (A (0,1)) = areaForm (1,0) (0,1) at hh
    rw [hc] at hh
    simpa [areaForm, S, reducedShear, A] using hh
  have hd : (A (0,1)).2 = (1 + S * e.2) / (1 + e.1) := by
    apply (eq_div_iff he).mpr
    nlinarith [hdet]
  change A z = _
  rw [planeLinearMap_apply A z, hc]
  apply Prod.ext
  · change z.1 * (1 + e.1) + z.2 * S = (1 + e.1) * z.1 + S * z.2
    ring
  · change z.1 * e.2 + z.2 * (A (0,1)).2 =
      e.2 * z.1 + ((1 + S * e.2) / (1 + e.1)) * z.2
    rw [hd]
    ring

theorem automatic_reducibility_at_invariant_tangent {L : Plane →L[ℝ] Plane}
    (hL : PreservesAreaForm L) {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : L v = w) (z : Plane) :
    reducedDerivative L v w z = (z.1 + reducedShear L v w * z.2, z.2) := by
  have he : reducedError L v w = 0 := by simp [reducedError, hvw]
  simpa only [he, Prod.fst_zero, Prod.snd_zero, add_zero, mul_zero, zero_mul,
    one_mul, div_one, zero_add] using
    automatic_reducibility hL hv hw (by simp [he]) z

end HYM034.Foundation.Construction
