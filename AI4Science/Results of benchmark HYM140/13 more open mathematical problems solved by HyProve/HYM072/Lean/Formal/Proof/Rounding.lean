import Formal.Rounding
import Formal.Proof.Spectral
import Mathlib.Tactic
namespace HYM072

/-- Any positive-length estimate in the paper extends to *all* lengths with
    the corrected factor. The new constant explicitly includes the empty output. -/
theorem corrected_raw_bound (f : List Bool → List Bool) (D : ℕ → ℝ)
    (hD : ∀ n, 0 ≤ D n) (K : ℕ)
    (h : ∀ w : List Bool, 0 < w.length →
      ((f w).length : ℝ) ≤ K * ((w.length : ℝ)+1)^3 * (D w.length)^2) :
    ∃ K' : ℕ, ∀ w : List Bool,
      ((f w).length : ℝ) ≤ K' * ((w.length : ℝ)+1)^3 * (1+D w.length)^2 := by
  use max K (f []).length
  intro w
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_add, one_pow, mul_one]
    have hmax : ((f []).length : ℝ) ≤ (max K (f []).length : ℕ) := by exact_mod_cast Nat.le_max_right K (f []).length
    apply hmax.trans
    apply le_mul_of_one_le_right (by positivity)
    nlinarith [hD 0, sq_nonneg (D 0)]
  | cons b w =>
    apply (h _ (by simp)).trans
    gcongr
    · exact_mod_cast Nat.le_max_left K (f []).length
    · apply hD
    · linarith

theorem scale_error_budget (m : ℕ) (g : ℚ) (hg : 0 < g) :
    1 ≤ occurrenceScale m g ∧ (8*m : ℚ) ≤ occurrenceScale m g * g := by
  refine ⟨Nat.le_max_left .., (div_le_iff₀ hg).mp ?_⟩
  apply (Nat.le_ceil _).trans
  exact Nat.cast_le.mpr (Nat.le_max_right ..)

theorem repetition_error (s : ℕ) (w : ℚ) (hw : 0 ≤ w) :
    |(repeats s w : ℚ) - s*w| ≤ 1/2 := by
  unfold repeats
  have a := Nat.floor_le (show 0 ≤ (s : ℚ)*w+1/2 by positivity)
  have b := Nat.lt_floor_add_one ((s : ℚ)*w+1/2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem output_thresholds (m : ℕ) (a b : ℚ) (hg : a < b) :
    let s : ℚ := occurrenceScale m (b-a)
    3/4 * (b-a) ≤ (s*b-m) - (s*a+m) := by
  dsimp only
  obtain ⟨hs, he⟩ := scale_error_budget m (b-a) (sub_pos.mpr hg)
  have h1 : (1 : ℚ) ≤ occurrenceScale m (b-a) := by exact_mod_cast hs
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hg.le)]

end HYM072
