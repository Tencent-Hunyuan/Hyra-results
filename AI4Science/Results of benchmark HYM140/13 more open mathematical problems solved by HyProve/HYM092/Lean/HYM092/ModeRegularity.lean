module

public import HYM092.GreenModes
public import HYM092.SourceSpace

/-! Recover the actual cosine coefficient corrections from the weighted
source array, with uniform summable bounds on their derivatives. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder

def correctionQ {T : ℝ} (s : LowSource T) (H : HighSource T) : ℕ → ℝ → ℝ
  | 0 => greenP T (rawLow s)
  | k+1 => greenQ T (freq (k+1)) (rawHigh H k)

def correctionQ₁ {T : ℝ} (s : LowSource T) (H : HighSource T) : ℕ → ℝ → ℝ
  | 0 => forward T 2 (rawLow s)
  | k+1 => greenQ₁ T (freq (k+1)) (rawHigh H k)

def correctionQ₂ {T : ℝ} (s : LowSource T) (H : HighSource T) : ℕ → ℝ → ℝ
  | 0 => fun t => rawLow s t - 2*forward T 2 (rawLow s) t
  | k+1 => greenQ₂ T (freq (k+1)) (rawHigh H k)

private theorem three_le_freq (k : ℕ) : 3 ≤ freq (k+1) := by
  simp only [freq, Nat.cast_add, Nat.cast_one]
  have hk : 0 ≤ (k:ℝ) := by positivity
  linarith

private theorem correction_regular {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T)
    (k : ℕ) :
    ContinuousOn (correctionQ s H k) (Ici T) ∧ ContinuousOn (correctionQ₁ s H k) (Ici T) ∧
    ContinuousOn (correctionQ₂ s H k) (Ici T) ∧ ∀ t ∈ Ioi T,
      HasDerivAt (correctionQ s H k) (correctionQ₁ s H k t) t ∧
      HasDerivAt (correctionQ₁ s H k) (correctionQ₂ s H k t) t := by
  cases k with
  | zero => exact greenP_regular hT (norm_nonneg s) (rawLow_continuousOn hT s) (rawLow_bound hT s)
  | succ k =>
    exact greenQ_regular hT (three_le_freq k)
      (div_nonneg (norm_nonneg _) (high_freq_pos k).le) (rawHigh_continuousOn hT H k)
      (rawHigh_bound hT H k)

theorem correctionQ_cont {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ) :
    ContinuousOn (correctionQ s H k) (Ici T) := (correction_regular hT s H k).1
theorem correctionQ₁_cont {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ) :
    ContinuousOn (correctionQ₁ s H k) (Ici T) := (correction_regular hT s H k).2.1
theorem correctionQ₂_cont {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ) :
    ContinuousOn (correctionQ₂ s H k) (Ici T) := (correction_regular hT s H k).2.2.1
theorem correctionQ_deriv {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ)
    {t : ℝ} (ht : T < t) : HasDerivAt (correctionQ s H k) (correctionQ₁ s H k t) t :=
  ((correction_regular hT s H k).2.2.2 t ht).1
theorem correctionQ₁_deriv {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ)
    {t : ℝ} (ht : T < t) : HasDerivAt (correctionQ₁ s H k) (correctionQ₂ s H k t) t :=
  ((correction_regular hT s H k).2.2.2 t ht).2

private theorem power_weights {t : ℝ} (h : 1 ≤ t) : t ≤ t^2 ∧ t ≤ t^3 := by
  have ht : 0 ≤ t := by linarith
  have h2 : t ≤ t^2 := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]
  refine ⟨h2,h2.trans ?_⟩
  nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]

theorem correction_lowBound {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T)
    {t : ℝ} (ht : T ≤ t) :
    t * (|correctionQ s H 0 t| + |correctionQ₁ s H 0 t|) ≤ 512*‖s‖ := by
  obtain ⟨hp,hf,_⟩ := greenP_bounds hT (norm_nonneg s) (rawLow_continuousOn hT s)
    (rawLow_bound hT s) ht
  obtain ⟨h2,h3⟩ := power_weights (hT.trans ht)
  have hp' := (mul_le_mul_of_nonneg_right h2 (abs_nonneg (greenP T (rawLow s) t))).trans hp
  have hf' := (mul_le_mul_of_nonneg_right h3 (abs_nonneg (forward T 2 (rawLow s) t))).trans hf
  simp only [correctionQ, correctionQ₁, mul_add]
  linarith

theorem correction_highBound {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T)
    (k : ℕ) {t : ℝ} (ht : T ≤ t) :
    t * (freq (k+1)^2 * |correctionQ s H (k+1) t| + freq (k+1)*|correctionQ₁ s H (k+1) t|
      + |correctionQ₂ s H (k+1) t|) ≤ 768*‖H k‖ := by
  let n := freq (k+1)
  have hn : 0 < n := high_freq_pos k
  have hn1 : 1 ≤ n := (by norm_num : (1:ℝ)≤3).trans (three_le_freq k)
  have h3 := (power_weights (hT.trans ht)).2
  have tn : 0 ≤ t := by linarith
  obtain ⟨h0,h1,h2⟩ := greenQ_bounds hT (three_le_freq k)
    (div_nonneg (norm_nonneg _) hn.le) (rawHigh_continuousOn hT H k) (rawHigh_bound hT H k) ht
  have heq : 256 * freq (k+1) * (‖H k‖ / freq (k+1)) = 256*‖H k‖ := by
    field_simp [(high_freq_pos k).ne']
  rw [heq] at h0 h1 h2
  have n2 := (power_weights hn1).1
  have b0 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 (sq_nonneg n))
    (abs_nonneg (greenQ T n (rawHigh H k) t))).trans h0
  have b1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul h3 n2 hn.le (by positivity : 0 ≤ t^3))
    (abs_nonneg (greenQ₁ T n (rawHigh H k) t))).trans h1
  have b2 := (mul_le_mul_of_nonneg_right h3 (abs_nonneg (greenQ₂ T n (rawHigh H k) t))).trans h2
  change t * (n^2 * |greenQ T n (rawHigh H k) t| + n * |greenQ₁ T n (rawHigh H k) t| +
    |greenQ₂ T n (rawHigh H k) t|) ≤ 768*‖H k‖
  simp only [mul_add, ← mul_assoc]
  linarith

end HYM092.Cylinder
