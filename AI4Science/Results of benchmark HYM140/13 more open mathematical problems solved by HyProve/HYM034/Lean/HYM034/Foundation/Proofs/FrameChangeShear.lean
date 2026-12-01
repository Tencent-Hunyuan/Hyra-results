module

public import HYM034.Foundation.Proofs.AutomaticReducibility

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def frameChangeCoefficient (A : Plane →L[ℝ] Plane) (v : Plane) : ℝ :=
  (frameCoordinates (A v) (A (normalCompanion v))).1

theorem area_preserving_nonzero {A : Plane →L[ℝ] Plane}
    (hA : PreservesAreaForm A) {v : Plane} (hv : v ≠ 0) : A v ≠ 0 := by
  intro h
  have he := hA v (normalCompanion v)
  rw [h, areaForm_normalCompanion hv] at he
  norm_num [areaForm] at he

theorem frameCoordinates_snd (v z : Plane) : (frameCoordinates v z).2 = areaForm v z := by
  simp [frameCoordinates, areaForm, fstL, sndL]
  ring

theorem normalCompanion_image {A : Plane →L[ℝ] Plane}
    (hA : PreservesAreaForm A) {v : Plane} (hv : v ≠ 0) :
    A (normalCompanion v) =
      frameChangeCoefficient A v • (A v) + normalCompanion (A v) := by
  have hav := area_preserving_nonzero hA hv
  have he : frameCoordinates (A v) (A (normalCompanion v)) =
      (frameChangeCoefficient A v, 1) := by
    apply Prod.ext
    · rfl
    · rw [frameCoordinates_snd, hA, areaForm_normalCompanion hv]
  have h := congrArg (tangentFrame (A v)) he
  rw [tangentFrame_frameCoordinates hav] at h
  simpa [tangentFrame, fstL, sndL] using h

theorem invariant_normal_image {A : Plane →L[ℝ] Plane}
    (hA : PreservesAreaForm A) {v w : Plane} (hv : v ≠ 0) (_hw : w ≠ 0)
    (he : A v = w) :
    A (normalCompanion v) = reducedShear A v w • w + normalCompanion w := by
  have h := normalCompanion_image hA hv
  rw [he] at h
  convert h using 1
  congr 1
  simp [frameChangeCoefficient, reducedShear, reducedDerivative, tangentFrame, he, fstL, sndL]

/-- Change of symplectic coordinates changes the reduced shear by a
coboundary and an explicit linearization-error term. -/
theorem reducedShear_change_coordinates
    {A B N M E : Plane →L[ℝ] Plane} {v w : Plane}
    (hA : PreservesAreaForm A) (hB : PreservesAreaForm B) (hN : PreservesAreaForm N)
    (hv : v ≠ 0) (hw : w ≠ 0) (hNvw : N v = w)
    (herror : ∀ z, M (A z) = B (N z) + E z) :
    reducedShear M (A v) (B w) =
      reducedShear N v w + frameChangeCoefficient B w - frameChangeCoefficient A v +
        (frameCoordinates (B w) (E (normalCompanion v -
          frameChangeCoefficient A v • v))).1 := by
  have hav := area_preserving_nonzero hA hv
  have hbw := area_preserving_nonzero hB hw
  have hnormal : normalCompanion (A v) =
      A (normalCompanion v - frameChangeCoefficient A v • v) := by
    rw [map_sub, map_smul, normalCompanion_image hA hv]
    abel
  have hNn := invariant_normal_image hN hv hw hNvw
  have he :
      M (normalCompanion (A v)) =
        (reducedShear N v w + frameChangeCoefficient B w -
          frameChangeCoefficient A v) • (B w) + normalCompanion (B w) +
            E (normalCompanion v - frameChangeCoefficient A v • v) := by
    rw [hnormal, herror, map_sub, map_smul, hNvw, hNn, map_sub, map_smul,
      map_add, map_smul, normalCompanion_image hB hw]
    module
  have hcoord : frameCoordinates (B w) (normalCompanion (B w)) = (0,1) := by
    have h := frameCoordinates_tangentFrame hbw (0,1)
    simpa [tangentFrame, fstL, sndL] using h
  change (frameCoordinates (B w) (M (tangentFrame (A v) (0,1)))).1 = _
  have htb : tangentFrame (A v) (0,1) = normalCompanion (A v) := by
    simp [tangentFrame, fstL, sndL]
  rw [htb]
  rw [he, map_add, map_add, map_smul, frameCoordinates_self hbw, hcoord]
  change ((reducedShear N v w + frameChangeCoefficient B w - frameChangeCoefficient A v) * 1 + 0) +
    (frameCoordinates (B w) (E (normalCompanion v - frameChangeCoefficient A v • v))).1 = _
  ring

end HYM034.Foundation.Construction
