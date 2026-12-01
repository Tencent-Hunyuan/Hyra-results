module

public import HYM092.ModeData
public import Mathlib.Tactic

/-! Pointwise bounds for the three Fourier bands of the perturbation in
Lemma 3.1. The resonant mode loses the first-order diagonal term exactly.
The first-to-third-mode term has a uniform bound, but no small factor 1/T. -/

@[expose] public section
noncomputable section

namespace HYM092.Cylinder

def diagonalDefect (t q q₁ : ℝ) : ℝ := -4*(q₁+q)/t + 6*q/t^2
def lowDefect (t q : ℝ) : ℝ := -4*q/t^2

theorem diagTerm_eq_defect (t n q q₁ q₂ : ℝ) :
    diagTerm t n q q₁ q₂ = q₂ + 2*q₁ + (1-n^2)*q + diagonalDefect t q q₁ := by
  unfold diagTerm diagonalDefect
  ring

theorem low_perturbation_eq (t q q₁ : ℝ) :
    diagonalDefect t q q₁ + downTerm t 1 q q₁ = lowDefect t q := by
  unfold diagonalDefect downTerm lowDefect
  ring

private theorem cubic_monotone (t : ℝ) (ht : 1 ≤ t) : t^2 ≤ t^3 := by
  calc t^2 = t^2 * 1 := by ring
    _ ≤ t^2*t := mul_le_mul_of_nonneg_left ht (sq_nonneg t)
    _ = t^3 := by ring

/-- A high mode may contribute to its own index, or to either neighbouring
odd index. All three output indices m have 0 ≤ m ≤ 2n. -/
theorem high_band_fourth {n m t q q₁ A c d : ℝ}
    (ht : 1 ≤ t) (hn : 3 ≤ n) (hm₀ : 0 ≤ m) (hm : m ≤ 2*n) (hA : 0 ≤ A)
    (hc : |c| ≤ 4) (hd : |d| ≤ 5*n)
    (hq : t^3*n^2*|q| ≤ 256*A) (hq₁ : t^3*n^2*|q₁| ≤ 256*A) :
    t^4 * |m*(c*(q₁+q)/t + d*q/t^2)| ≤ 8192*A := by
  have ht₀ : 0 < t := by linarith
  have hn₀ : 0 ≤ n := by linarith
  have mc : m*|c| ≤ 8*n^2 := by
    calc m*|c| ≤ (2*n)*4 := mul_le_mul hm hc (abs_nonneg _) (by positivity)
      _ ≤ 8*n^2 := by nlinarith [mul_nonneg hn₀ (show 0 ≤ n-1 by linarith)]
  have md : m*|d| ≤ 10*n^2 := by
    calc m*|d| ≤ (2*n)*(5*n) := mul_le_mul hm hd (abs_nonneg _) (by positivity)
      _ = 10*n^2 := by ring
  have hcTerm (r : ℝ) : |m*c*(t^3*r)| ≤ 8*(t^3*n^2*|r|) := by
    calc |m*c*(t^3*r)| = (m*|c|)*(t^3*|r|) := by
            simp only [abs_mul, abs_pow, abs_of_nonneg hm₀, abs_of_pos ht₀]
      _ ≤ (8*n^2)*(t^3*|r|) := mul_le_mul_of_nonneg_right mc (by positivity)
      _ = 8*(t^3*n^2*|r|) := by ring
  have hdTerm : |m*d*(t^2*q)| ≤ 10*(t^3*n^2*|q|) := by
    calc |m*d*(t^2*q)| = (m*|d|)*(t^2*|q|) := by
            simp only [abs_mul, abs_pow, abs_of_nonneg hm₀, abs_of_pos ht₀]
      _ ≤ (10*n^2)*(t^3*|q|) :=
        mul_le_mul md (mul_le_mul_of_nonneg_right (cubic_monotone t ht) (abs_nonneg _))
          (by positivity) (by positivity)
      _ = 10*(t^3*n^2*|q|) := by ring
  have he : t^4*(m*(c*(q₁+q)/t+d*q/t^2)) =
      m*c*(t^3*q₁) + m*c*(t^3*q) + m*d*(t^2*q) := by
    field_simp [ht₀.ne']
  calc t^4 * |m*(c*(q₁+q)/t+d*q/t^2)| = |t^4*(m*(c*(q₁+q)/t+d*q/t^2))| := by
         rw [abs_mul (t^4) _, abs_of_nonneg (show 0 ≤ t^4 by positivity)]
    _ ≤ |m*c*(t^3*q₁)| + |m*c*(t^3*q)| + |m*d*(t^2*q)| := by
      rw [he]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 8192*A := by linarith [hcTerm q, hcTerm q₁, hdTerm]

theorem fourth_to_cubic {T t A v : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (h : t^4 * |v| ≤ A) : t^3*|v| ≤ A/T := by
  apply (le_div_iff₀ hT).2
  calc t^3*|v| * T ≤ t^3*|v| * t := mul_le_mul_of_nonneg_left ht (by
         have : 0 ≤ t := hT.le.trans ht
         positivity)
    _ = t^4*|v| := by ring
    _ ≤ A := h

theorem low_to_low_fourth {t q A : ℝ} (ht : 0 < t) (hq : t^2*|q| ≤ 256*A) :
    t^4*|lowDefect t q| ≤ 1024*A := by
  have he : t^4*|lowDefect t q| = 4*(t^2*|q|) := by
    simp only [lowDefect, abs_div, abs_mul, abs_pow, abs_of_pos ht]
    norm_num
    field_simp [ht.ne']
  rw [he]
  linarith

theorem low_to_high_cubic {t q q₁ A : ℝ} (ht : 1 ≤ t) (hA : 0 ≤ A)
    (hq : t^2*|q| ≤ 256*A) (hq₁ : t^3*|q₁| ≤ 256*A) :
    t^3*|3 * upTerm t 1 q q₁| ≤ 16384*A := by
  have ht₀ : 0 < t := by linarith
  have he : t^3*(3 * upTerm t 1 q q₁) =
      12*(t^2*q₁) + 12*(t^2*q) + (-18)*(t*q) := by
    unfold upTerm
    field_simp [ht₀.ne']
    ring
  have h₁ : t^2*|q₁| ≤ 256*A :=
    (mul_le_mul_of_nonneg_right (cubic_monotone t ht) (abs_nonneg _)).trans hq₁
  have h₀ : t*|q| ≤ 256*A := by
    apply le_trans _ hq
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [mul_nonneg ht₀.le (show 0 ≤ t-1 by linarith)]
  calc t^3*|3 * upTerm t 1 q q₁| = |t^3*(3 * upTerm t 1 q q₁)| := by
         rw [abs_mul (t^3) _, abs_of_nonneg (show 0 ≤ t^3 by positivity)]
    _ ≤ |12*(t^2*q₁)| + |12*(t^2*q)| + |(-18)*(t*q)| := by
      rw [he]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 16384*A := by
      simp only [abs_mul, abs_pow, abs_of_pos ht₀]
      norm_num
      linarith

end HYM092.Cylinder
