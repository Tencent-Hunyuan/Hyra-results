module

public import HYM034.Foundation.Proofs.RadialGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- An exact radial twist, with angle prescribed as a function of squared
Euclidean radius. It will serve as the nonlinear normal-form reference. -/
def radialTwist (θ : ℝ → ℝ) (z : Plane) : Plane :=
  (Real.cos (θ (radiusSq z)) * z.1 - Real.sin (θ (radiusSq z)) * z.2,
   Real.sin (θ (radiusSq z)) * z.1 + Real.cos (θ (radiusSq z)) * z.2)

@[simp] theorem radialTwist_zero (θ : ℝ → ℝ) : radialTwist θ 0 = 0 := by
  simp [radialTwist]

theorem radiusSq_radialTwist (θ : ℝ → ℝ) (z : Plane) :
    radiusSq (radialTwist θ z) = radiusSq z := by
  have h := Real.sin_sq_add_cos_sq (θ (radiusSq z))
  dsimp [radiusSq, radialTwist] at *
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * h

theorem radialTwist_add (θ η : ℝ → ℝ) (z : Plane) :
    radialTwist θ (radialTwist η z) = radialTwist (fun r => θ r + η r) z := by
  rw [radialTwist, radiusSq_radialTwist]
  dsimp only [radialTwist]
  apply Prod.ext <;> dsimp <;> rw [Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem radialTwist_zero_angle (z : Plane) : radialTwist (fun _ => 0) z = z := by
  simp [radialTwist]

theorem radialTwist_inverse (θ : ℝ → ℝ) :
    Function.LeftInverse (radialTwist (fun r => -θ r)) (radialTwist θ) ∧
    Function.RightInverse (radialTwist (fun r => -θ r)) (radialTwist θ) := by
  constructor <;> intro z <;> rw [radialTwist_add] <;> simp

theorem radialTwist_commutes_rotation (θ : ℝ → ℝ) (w : ℂ)
    (hw : w * star w = 1) (z : Plane) :
    radialTwist θ (planeRotationL w z) = planeRotationL w (radialTwist θ z) := by
  unfold radialTwist
  rw [radiusSq_rotation w hw]
  simp only [planeRotationL_apply]
  apply Prod.ext <;> dsimp <;> ring

def dRadiusSq (z : Plane) : Plane →L[ℝ] ℝ :=
  (2 * z.1) • fstL + (2 * z.2) • sndL

theorem hasFDerivAt_radiusSq (z : Plane) : HasFDerivAt radiusSq (dRadiusSq z) z := by
  have hx : HasFDerivAt (fun z : Plane => z.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : Plane => z.2) sndL z := hasFDerivAt_snd
  simpa only [radiusSq, dRadiusSq, Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul, Pi.add_apply] using!
    (hx.pow 2).add (hy.pow 2)

theorem analyticAt_radiusSq (z : Plane) : AnalyticAt ℝ radiusSq z :=
  ((analyticAt_fst z).pow 2).add ((analyticAt_snd z).pow 2)

theorem analyticAt_radialTwist {θ : ℝ → ℝ} {z : Plane}
    (hθ : AnalyticAt ℝ θ (radiusSq z)) : AnalyticAt ℝ (radialTwist θ) z := by
  have ha := hθ.comp (analyticAt_radiusSq z)
  have hc := Real.analyticAt_cos.comp ha
  have hs := Real.analyticAt_sin.comp ha
  exact ((hc.mul (analyticAt_fst z)).sub (hs.mul (analyticAt_snd z))).prod
    ((hs.mul (analyticAt_fst z)).add (hc.mul (analyticAt_snd z)))

def dRadialTwist (θ : ℝ → ℝ) (d : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  let c := Real.cos (θ (radiusSq z))
  let s := Real.sin (θ (radiusSq z))
  ((c • fstL - s • sndL) - (s * z.1 + c * z.2) • (d • dRadiusSq z)).prod
    ((s • fstL + c • sndL) + (c * z.1 - s * z.2) • (d • dRadiusSq z))

theorem hasFDerivAt_radialTwist {θ : ℝ → ℝ} {d : ℝ} {z : Plane}
    (hθ : HasDerivAt θ d (radiusSq z)) :
    HasFDerivAt (radialTwist θ) (dRadialTwist θ d z) z := by
  have hx : HasFDerivAt (fun z : Plane => z.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : Plane => z.2) sndL z := hasFDerivAt_snd
  have ha := hθ.comp_hasFDerivAt z (hasFDerivAt_radiusSq z)
  convert! ((ha.cos.mul hx).sub (ha.sin.mul hy)).prodMk
    ((ha.sin.mul hx).add (ha.cos.mul hy)) using 1
  ext <;> simp [dRadialTwist, dRadiusSq, fstL, sndL] <;> ring

theorem radialTwist_preserves_area {θ : ℝ → ℝ} {z : Plane}
    (hθ : DifferentiableAt ℝ θ (radiusSq z)) :
    PreservesFormAt areaForm (radialTwist θ) z := by
  have hd := hasFDerivAt_radialTwist hθ.hasDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  intro v w
  have h := Real.sin_sq_add_cos_sq (θ (radiusSq z))
  simp [dRadialTwist, dRadiusSq, fstL, sndL, areaForm]
  linear_combination (v.1 * w.2 - v.2 * w.1) * h

end HYM034.Foundation.Construction
