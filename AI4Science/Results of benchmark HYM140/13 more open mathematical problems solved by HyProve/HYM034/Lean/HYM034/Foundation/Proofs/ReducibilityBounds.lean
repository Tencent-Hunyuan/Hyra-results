module

public import HYM034.Foundation.Proofs.AutomaticReducibility

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def shearLinear (S : ℝ) : Plane →L[ℝ] Plane := (fstL + S • sndL).prod sndL

theorem reduced_diagonal_error_bound (S : ℝ) {e : Plane} (he : ‖e‖ ≤ 1 / 2) :
    |(1 + S * e.2) / (1 + e.1) - 1| ≤ 2 * (|S| + 1) * ‖e‖ := by
  have h₁ : |e.1| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le e
  have h₂ : |e.2| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le e
  have hden : 1 / 2 ≤ 1 + e.1 := by linarith [neg_abs_le e.1]
  have hpos : 0 < 1 + e.1 := by linarith
  have hn : |S * e.2 - e.1| ≤ (|S| + 1) * ‖e‖ := by
    calc
      _ ≤ |S * e.2| + |e.1| := abs_sub _ _
      _ ≤ |S| * ‖e‖ + ‖e‖ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg S)) h₁
      _ = _ := by ring
  rw [show (1 + S * e.2) / (1 + e.1) - 1 = (S * e.2 - e.1) / (1 + e.1) by
    field_simp
    ring, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ 2 * (|S| + 1) * ‖e‖ by positivity)
  nlinarith

theorem automatic_reducibility_operator_bound {L : Plane →L[ℝ] Plane}
    (hL : PreservesAreaForm L) {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : ‖reducedError L v w‖ ≤ 1 / 2) :
    ‖reducedDerivative L v w - shearLinear (reducedShear L v w)‖ ≤
      (3 + 2 * |reducedShear L v w|) * ‖reducedError L v w‖ := by
  let e := reducedError L v w
  let S := reducedShear L v w
  have h₁ : |e.1| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le e
  have h₂ : |e.2| ≤ ‖e‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le e
  have hpos : 0 < 1 + e.1 := by
    change ‖e‖ ≤ 1 / 2 at he
    linarith [neg_abs_le e.1]
  have hd := reduced_diagonal_error_bound S he
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro z
    have hz₁ : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
    have hz₂ : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
    have hform : (reducedDerivative L v w - shearLinear S) z =
        (e.1 * z.1, e.2 * z.1 + ((1 + S * e.2) / (1 + e.1) - 1) * z.2) := by
      rw [sub_apply, automatic_reducibility hL hv hw (ne_of_gt hpos)]
      ext <;> simp [shearLinear, fstL, sndL, e, S] <;> ring
    change ‖(reducedDerivative L v w - shearLinear S) z‖ ≤ (3 + 2 * |S|) * ‖e‖ * ‖z‖
    rw [hform, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    apply max_le
    · calc
        _ = |e.1| * |z.1| := abs_mul _ _
        _ ≤ ‖e‖ * ‖z‖ := mul_le_mul h₁ hz₁ (abs_nonneg _) (norm_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg e) (norm_nonneg z), abs_nonneg S]
    · calc
        _ ≤ |e.2 * z.1| + |((1 + S * e.2) / (1 + e.1) - 1) * z.2| := abs_add_le _ _
        _ ≤ ‖e‖ * ‖z‖ + (2 * (|S| + 1) * ‖e‖) * ‖z‖ := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul h₂ hz₁ (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hd hz₂ (abs_nonneg _) (by positivity))
        _ = _ := by ring

end HYM034.Foundation.Construction
