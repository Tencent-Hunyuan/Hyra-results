module

public import HYM034.Foundation.Proofs.RadialTwists
public import HYM034.Foundation.Proofs.AutomaticReducibility

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def angularTangent (q : ℝ) (z : Plane) : Plane := (-q*z.2, q*z.1)

theorem tangentSquare_angularTangent (q : ℝ) (z : Plane) :
    tangentSquare (angularTangent q z) = q^2 * radiusSq z := by
  simp [tangentSquare, angularTangent, radiusSq]
  ring

theorem angularTangent_ne_zero {q : ℝ} {z : Plane} (hq : q ≠ 0) (hz : z ≠ 0) :
    angularTangent q z ≠ 0 := by
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [angularTangent, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  apply hz
  apply Prod.ext
  · exact (mul_eq_zero.mp h₂).resolve_left hq
  · exact (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr hq)

theorem radiusSq_ne_zero {z : Plane} (hz : z ≠ 0) : radiusSq z ≠ 0 :=
  ne_of_gt (tangentSquare_pos hz)

theorem normalCompanion_angularTangent {q : ℝ} {z : Plane} (hq : q ≠ 0) (hz : z ≠ 0) :
    normalCompanion (angularTangent q z) =
      (-z.1/(q*radiusSq z), -z.2/(q*radiusSq z)) := by
  rw [normalCompanion, tangentSquare_angularTangent]
  simp only [angularTangent]
  ext <;> field_simp [hq, radiusSq_ne_zero hz]

theorem dRadialTwist_angularTangent (θ : ℝ → ℝ) (d q : ℝ) (z : Plane) :
    dRadialTwist θ d z (angularTangent q z) = angularTangent q (radialTwist θ z) := by
  ext <;> simp [dRadialTwist, angularTangent, dRadiusSq, radialTwist, fstL, sndL] <;> ring

theorem radialTwist_ne_zero (θ : ℝ → ℝ) {z : Plane} (hz : z ≠ 0) :
    radialTwist θ z ≠ 0 := by
  intro he
  have h := radiusSq_radialTwist θ z
  rw [he] at h
  apply radiusSq_ne_zero hz
  simpa [radiusSq] using h.symm

/-- The normal column of the radial twist. This is an exact identity for
the nonlinear reference map, at every nonzero point. -/
theorem dRadialTwist_normalCompanion (θ : ℝ → ℝ) (d : ℝ) {q : ℝ} {z : Plane}
    (hq : q ≠ 0) (hz : z ≠ 0) :
    dRadialTwist θ d z (normalCompanion (angularTangent q z)) =
      (-2*d/q^2) • angularTangent q (radialTwist θ z) +
        normalCompanion (angularTangent q (radialTwist θ z)) := by
  rw [normalCompanion_angularTangent hq hz,
    normalCompanion_angularTangent hq (radialTwist_ne_zero θ hz),
    radiusSq_radialTwist]
  ext <;> simp [dRadialTwist, dRadiusSq, angularTangent, radialTwist, fstL, sndL]
  all_goals field_simp [hq, radiusSq_ne_zero hz]
  all_goals simp only [radiusSq]
  all_goals ring

theorem reducedShear_of_normal_image {M : Plane →L[ℝ] Plane} {v w : Plane} {s : ℝ}
    (hw : w ≠ 0) (he : M (normalCompanion v) = s • w + normalCompanion w) :
    reducedShear M v w = s := by
  have hn : frameCoordinates w (normalCompanion w) = (0,1) := by
    simpa [tangentFrame, fstL, sndL] using frameCoordinates_tangentFrame hw (0,1)
  have hv : tangentFrame v (0,1) = normalCompanion v := by
    simp [tangentFrame, fstL, sndL]
  change (frameCoordinates w (M (tangentFrame v (0,1)))).1 = _
  rw [hv, he, map_add, map_smul, frameCoordinates_self hw, hn]
  change s*1+0 = s
  ring

theorem radialTwist_reducedShear (θ : ℝ → ℝ) (d : ℝ) {q : ℝ} {z : Plane}
    (hq : q ≠ 0) (hz : z ≠ 0) :
    reducedShear (dRadialTwist θ d z) (angularTangent q z)
      (angularTangent q (radialTwist θ z)) = -2*d/q^2 :=
  reducedShear_of_normal_image (angularTangent_ne_zero hq (radialTwist_ne_zero θ hz))
    (dRadialTwist_normalCompanion θ d hq hz)

end HYM034.Foundation.Construction
