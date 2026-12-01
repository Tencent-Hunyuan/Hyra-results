module

public import HYM034.Foundation.Proofs.NewtonFrames

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem norm_sq_le_tangentSquare (v : Plane) : ‖v‖ ^ 2 ≤ tangentSquare v := by
  rw [Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [max_eq_right h]
    simp only [tangentSquare, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg v.1]
  · rw [max_eq_left h]
    simp only [tangentSquare, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg v.2]

theorem normalCompanion_norm_bound {v : Plane} {m M : ℝ}
    (hm : 0 < m) (hlo : m ≤ ‖v‖) (hhi : ‖v‖ ≤ M) :
    ‖normalCompanion v‖ ≤ M / m ^ 2 := by
  have hv : v ≠ 0 := by intro h; simpa [h] using (lt_of_lt_of_le hm hlo)
  have hsq : m ^ 2 ≤ tangentSquare v :=
    (pow_le_pow_left₀ hm.le hlo 2).trans (norm_sq_le_tangentSquare v)
  have hpos := tangentSquare_pos hv
  have hM : 0 ≤ M := (norm_nonneg v).trans hhi
  have hd : M / tangentSquare v ≤ M / m ^ 2 :=
    div_le_div_of_nonneg_left hM (by positivity) hsq
  have h₁ : |v.1| ≤ M := (norm_fst_le v).trans hhi
  have h₂ : |v.2| ≤ M := (norm_snd_le v).trans hhi
  change max ‖-v.2 / tangentSquare v‖ ‖v.1 / tangentSquare v‖ ≤ M / m ^ 2
  simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
  exact max_le ((div_le_div_of_nonneg_right h₂ hpos.le).trans hd)
    ((div_le_div_of_nonneg_right h₁ hpos.le).trans hd)

theorem tangentFrame_apply (v z : Plane) :
    tangentFrame v z = z.1 • v + z.2 • normalCompanion v := by
  simp [tangentFrame, fstL, sndL]

theorem tangentFrame_norm_le (v : Plane) :
    ‖tangentFrame v‖ ≤ ‖v‖ + ‖normalCompanion v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [tangentFrame_apply]
  calc
    _ ≤ ‖z.1 • v‖ + ‖z.2 • normalCompanion v‖ := norm_add_le _ _
    _ = ‖z.1‖ * ‖v‖ + ‖z.2‖ * ‖normalCompanion v‖ := by simp only [norm_smul]
    _ ≤ ‖z‖ * ‖v‖ + ‖z‖ * ‖normalCompanion v‖ := by
      gcongr
      · exact norm_fst_le z
      · exact norm_snd_le z
    _ = _ := by ring

theorem frameCoordinates_apply (v z : Plane) :
    frameCoordinates v z =
      ((normalCompanion v).2 * z.1 - (normalCompanion v).1 * z.2,
        -v.2 * z.1 + v.1 * z.2) := by
  simp [frameCoordinates, fstL, sndL]

theorem frameCoordinates_norm_le (v : Plane) :
    ‖frameCoordinates v‖ ≤ 2 * (‖v‖ + ‖normalCompanion v‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [frameCoordinates_apply, Prod.norm_mk]
  have hn₁ := norm_fst_le (normalCompanion v)
  have hn₂ := norm_snd_le (normalCompanion v)
  have hv₁ := norm_fst_le v
  have hv₂ := norm_snd_le v
  have hz₁ := norm_fst_le z
  have hz₂ := norm_snd_le z
  apply max_le
  · calc
      _ ≤ ‖(normalCompanion v).2 * z.1‖ + ‖(normalCompanion v).1 * z.2‖ := norm_sub_le _ _
      _ ≤ ‖normalCompanion v‖ * ‖z‖ + ‖normalCompanion v‖ * ‖z‖ := by
        simp only [norm_mul]
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg z)]
  · calc
      _ ≤ ‖-v.2 * z.1‖ + ‖v.1 * z.2‖ := norm_add_le _ _
      _ ≤ ‖v‖ * ‖z‖ + ‖v‖ * ‖z‖ := by
        simp only [norm_mul, norm_neg]
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (normalCompanion v)) (norm_nonneg z)]

/-- Uniform frame bounds follow from genuine upper and lower tangent bounds. -/
theorem moving_frame_bounds {v : Plane} {m M : ℝ}
    (hm : 0 < m) (hlo : m ≤ ‖v‖) (hhi : ‖v‖ ≤ M) :
    ‖tangentFrame v‖ ≤ M + M / m ^ 2 ∧
      ‖frameCoordinates v‖ ≤ 2 * (M + M / m ^ 2) := by
  have hn := normalCompanion_norm_bound hm hlo hhi
  exact ⟨(tangentFrame_norm_le v).trans (add_le_add hhi hn),
    (frameCoordinates_norm_le v).trans (by gcongr)⟩

end HYM034.Foundation.Construction
