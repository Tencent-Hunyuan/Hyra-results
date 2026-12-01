module

public import HYM092.Weak
public import Mathlib.MeasureTheory.Function.L2Space

/-! The transport term in the adjoint weak form is in L² when the test
function is smooth. The coefficient field itself only belongs to L². -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HYM092

def driftTestFn (b : Velocity) (φ : SpaceTest) (x : Plane) : ℝ :=
  (b (project x)).1 * dx φ.val x + (b (project x)).2 * dy φ.val x

theorem driftTestFn_L2 {b : Velocity} (hb : L2Velocity b) (φ : SpaceTest) :
    MemLp (driftTestFn b φ) 2 cellVol :=
  (hb.1.mul (test_memLp_top (smooth_dx φ.smooth).continuous)).add
      (hb.2.mul (test_memLp_top (smooth_dy φ.smooth).continuous))

def driftTestLp {b : Velocity} (hb : L2Velocity b) (φ : SpaceTest) :
    Lp ℝ 2 cellVol :=
  (driftTestFn_L2 hb φ).toLp (driftTestFn b φ)

theorem driftTestLp_ae {b : Velocity} (hb : L2Velocity b) (φ : SpaceTest) :
    ⇑(driftTestLp hb φ) =ᵐ[cellVol] driftTestFn b φ :=
  (driftTestFn_L2 hb φ).coeFn_toLp

theorem cellLp_inner_of_ae {u v : Lp ℝ 2 cellVol} {U V : Plane → ℝ}
    (hu : ⇑u =ᵐ[cellVol] U) (hv : ⇑v =ᵐ[cellVol] V) :
    inner ℝ u v = ∫ x, U x * V x ∂cellVol := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx, hy, Real.inner_apply]

theorem inner_driftTestLp {b : Velocity} (hb : L2Velocity b)
    {w : Scalar} (hw : L2Scalar w) (φ : SpaceTest) {a : Lp ℝ 2 cellVol}
    (ha : ⇑a =ᵐ[cellVol] lift w) :
    inner ℝ a (driftTestLp hb φ) =
      pairing (fun x => w x * (b x).1) (dx φ.val) +
      pairing (fun x => w x * (b x).2) (dy φ.val) := by
  rw [cellLp_inner_of_ae ha (driftTestLp_ae hb φ)]
  simp only [lift, Function.comp_apply, driftTestFn, pairing, mul_add, ← mul_assoc]
  apply integral_add
  · exact integrable_test (l2_mul_integrable (b := fun x => (b x).1) hw hb.1)
      (smooth_dx φ.smooth).continuous
  · exact integrable_test (l2_mul_integrable (b := fun x => (b x).2) hw hb.2)
      (smooth_dy φ.smooth).continuous

theorem pairing_lap {w : Scalar} (hw : L2Scalar w) (φ : SpaceTest) :
    pairing w (lap φ.val) = pairing w (dx (dx φ.val)) + pairing w (dy (dy φ.val)) := by
  simp only [pairing, lap, mul_add]
  exact integral_add (integrable_test (l2_integrable hw) (smooth_dx (smooth_dx φ.smooth)).continuous)
    (integrable_test (l2_integrable hw) (smooth_dy (smooth_dy φ.smooth)).continuous)

end HYM092
