module

public import HYM034.Foundation.Proofs.FrameChangeShear
public import HYM034.Foundation.Proofs.FrameBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem frameCoordinates_first_bound (v z : Plane) :
    |(frameCoordinates v z).1| ≤ 2 * ‖normalCompanion v‖ * ‖z‖ := by
  rw [frameCoordinates_apply]
  calc
    _ ≤ |(normalCompanion v).2 * z.1| + |(normalCompanion v).1 * z.2| := abs_sub _ _
    _ ≤ ‖normalCompanion v‖ * ‖z‖ + ‖normalCompanion v‖ * ‖z‖ := by
      simp only [abs_mul]
      gcongr
      · exact norm_snd_le (normalCompanion v)
      · exact norm_fst_le z
      · exact norm_fst_le (normalCompanion v)
      · exact norm_snd_le z
    _ = _ := by ring

theorem frameChangeCoefficient_bound (A : Plane →L[ℝ] Plane) (v : Plane) :
    |frameChangeCoefficient A v| ≤ 2 * ‖normalCompanion (A v)‖ * ‖A‖ * ‖normalCompanion v‖ := by
  have hb := mul_le_mul_of_nonneg_left (A.le_opNorm (normalCompanion v))
    (show 0 ≤ 2 * ‖normalCompanion (A v)‖ by positivity)
  exact (frameCoordinates_first_bound (A v) (A (normalCompanion v))).trans
    (by simpa only [mul_assoc] using hb)

theorem areaForm_norm_bound (v z : Plane) : |areaForm v z| ≤ 2 * ‖v‖ * ‖z‖ := by
  unfold areaForm
  calc
    _ ≤ |v.1 * z.2| + |v.2 * z.1| := abs_sub _ _
    _ ≤ ‖v‖ * ‖z‖ + ‖v‖ * ‖z‖ := by
      simp only [abs_mul]
      gcongr
      · exact norm_fst_le v
      · exact norm_snd_le z
      · exact norm_snd_le v
      · exact norm_fst_le z
    _ = _ := by ring

theorem normalCompanion_norm_formula {v : Plane} (hv : v ≠ 0) :
    ‖normalCompanion v‖ = ‖v‖ / tangentSquare v := by
  have h := tangentSquare_pos hv
  simp only [normalCompanion, Prod.norm_mk, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos h]
  rw [max_div_div_right h.le, max_comm]
  rfl

theorem normalCompanion_norm_of_area_one {v z : Plane} (h : areaForm v z = 1) :
    ‖normalCompanion v‖ ≤ 2 * ‖z‖ := by
  have hv : v ≠ 0 := by intro hh; simp [hh, areaForm] at h
  have hp := tangentSquare_pos hv
  have hn := norm_pos_iff.mpr hv
  have hb := areaForm_norm_bound v z
  rw [h, abs_one] at hb
  have hs := norm_sq_le_tangentSquare v
  rw [normalCompanion_norm_formula hv, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg v),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 2 * ‖z‖ by positivity)]

theorem normalCompanion_image_norm_bound {A : Plane →L[ℝ] Plane}
    (hA : PreservesAreaForm A) {v : Plane} (hv : v ≠ 0) :
    ‖normalCompanion (A v)‖ ≤ 2 * ‖A‖ * ‖normalCompanion v‖ := by
  have h : areaForm (A v) (A (normalCompanion v)) = 1 :=
    (hA _ _).trans (areaForm_normalCompanion hv)
  have hb := mul_le_mul_of_nonneg_left (A.le_opNorm (normalCompanion v))
    (show (0 : ℝ) ≤ 2 by norm_num)
  exact (normalCompanion_norm_of_area_one h).trans (by simpa only [mul_assoc] using hb)

/-- The coordinate error is bounded before taking its mean. Every factor
is an actual norm of the indicated derivative or moving-frame vector. -/
theorem frame_change_error_bound (A E : Plane →L[ℝ] Plane) (v w : Plane) :
    |(frameCoordinates w (E (normalCompanion v - frameChangeCoefficient A v • v))).1| ≤
      2 * ‖normalCompanion w‖ * ‖E‖ *
        (‖normalCompanion v‖ +
          2 * ‖normalCompanion (A v)‖ * ‖A‖ * ‖normalCompanion v‖ * ‖v‖) := by
  apply (frameCoordinates_first_bound _ _).trans
  have he := E.le_opNorm (normalCompanion v - frameChangeCoefficient A v • v)
  have hn : ‖normalCompanion v - frameChangeCoefficient A v • v‖ ≤
      ‖normalCompanion v‖ +
        2 * ‖normalCompanion (A v)‖ * ‖A‖ * ‖normalCompanion v‖ * ‖v‖ := by
    calc
      _ ≤ ‖normalCompanion v‖ + ‖frameChangeCoefficient A v • v‖ := norm_sub_le _ _
      _ = ‖normalCompanion v‖ + |frameChangeCoefficient A v| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by gcongr; exact frameChangeCoefficient_bound A v
  calc
    _ ≤ 2 * ‖normalCompanion w‖ * (‖E‖ *
        (‖normalCompanion v‖ +
          2 * ‖normalCompanion (A v)‖ * ‖A‖ * ‖normalCompanion v‖ * ‖v‖)) := by
      gcongr
      exact he.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg E))
    _ = _ := by ring

end HYM034.Foundation.Construction
