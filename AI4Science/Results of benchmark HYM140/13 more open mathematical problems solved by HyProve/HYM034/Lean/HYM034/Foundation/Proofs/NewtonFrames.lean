module

public import HYM034.Foundation.Proofs.Symplectic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def tangentSquare (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

def normalCompanion (v : Plane) : Plane :=
  (-v.2 / tangentSquare v, v.1 / tangentSquare v)

def tangentFrame (v : Plane) : Plane →L[ℝ] Plane :=
  fstL.smulRight v + sndL.smulRight (normalCompanion v)

def frameCoordinates (v : Plane) : Plane →L[ℝ] Plane :=
  ((normalCompanion v).2 • fstL - (normalCompanion v).1 • sndL).prod
    (-v.2 • fstL + v.1 • sndL)

theorem tangentSquare_pos {v : Plane} (hv : v ≠ 0) : 0 < tangentSquare v := by
  rcases v with ⟨x,y⟩
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    exact Prod.ext h.1 h.2
  rcases hn with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

theorem areaForm_normalCompanion {v : Plane} (hv : v ≠ 0) :
    areaForm v (normalCompanion v) = 1 := by
  have hd := ne_of_gt (tangentSquare_pos hv)
  unfold areaForm normalCompanion
  dsimp
  field_simp
  simp only [tangentSquare]
  ring

theorem frameCoordinates_tangentFrame {v : Plane} (hv : v ≠ 0) (w : Plane) :
    frameCoordinates v (tangentFrame v w) = w := by
  have hd := ne_of_gt (tangentSquare_pos hv)
  ext <;> simp [frameCoordinates, tangentFrame, normalCompanion, fstL, sndL]
  all_goals field_simp
  all_goals simp only [tangentSquare]; ring

theorem tangentFrame_frameCoordinates {v : Plane} (hv : v ≠ 0) (w : Plane) :
    tangentFrame v (frameCoordinates v w) = w := by
  have hd := ne_of_gt (tangentSquare_pos hv)
  ext <;> simp [frameCoordinates, tangentFrame, normalCompanion, fstL, sndL]
  all_goals field_simp
  all_goals simp only [tangentSquare]; ring

theorem tangentFrame_preservesArea {v : Plane} (hv : v ≠ 0) :
    PreservesAreaForm (tangentFrame v) := by
  have hd := ne_of_gt (tangentSquare_pos hv)
  intro w z
  simp [areaForm, tangentFrame, normalCompanion, fstL, sndL]
  field_simp
  simp only [tangentSquare]
  ring

theorem frameCoordinates_preservesArea {v : Plane} (hv : v ≠ 0) :
    PreservesAreaForm (frameCoordinates v) := by
  intro w z
  simpa only [tangentFrame_frameCoordinates hv] using
    (tangentFrame_preservesArea hv (frameCoordinates v w) (frameCoordinates v z)).symm

end HYM034.Foundation.Construction
