module

public import HYM092.PerturbationBounds
public import HYM092.PerturbationMajorant
public import HYM092.SourceSpace
public import HYM092.GreenModes

/-! Explicit coordinate formula for the perturbation of the Green solution.
High input k has frequency 2k+3. The low coefficient and first high coefficient
therefore communicate at the frequencies one and three. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder

abbrev lowValue {T : ℝ} (s : LowSource T) := greenP T (rawLow s)
abbrev lowFirst {T : ℝ} (s : LowSource T) := forward T 2 (rawLow s)
abbrev highValue {T : ℝ} (H : HighSource T) (k : ℕ) :=
  greenQ T (freq (k+1)) (rawHigh H k)
abbrev highFirst {T : ℝ} (H : HighSource T) (k : ℕ) :=
  greenQ₁ T (freq (k+1)) (rawHigh H k)

def perturbLowRaw {T : ℝ} (s : LowSource T) (H : HighSource T) (t : ℝ) :=
  lowDefect t (lowValue s t) + downTerm t 3 (highValue H 0 t) (highFirst H 0 t)

def upNeighbour {T : ℝ} (s : LowSource T) (H : HighSource T) : ℕ → ℝ → ℝ
  | 0, t => upTerm t 1 (lowValue s t) (lowFirst s t)
  | k+1, t => upTerm t (freq (k+1)) (highValue H k t) (highFirst H k t)

def perturbHighRaw {T : ℝ} (s : LowSource T) (H : HighSource T) (k : ℕ) (t : ℝ) :=
  diagonalDefect t (highValue H k t) (highFirst H k t) + upNeighbour s H k t +
    downTerm t (freq (k+2)) (highValue H (k+1) t) (highFirst H (k+1) t)

theorem three_le_high_freq (k : ℕ) : 3 ≤ freq (k+1) := by
  simp only [freq, Nat.cast_add, Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem high_component_le {T : ℝ} (H : HighSource T) (k : ℕ) : ‖H k‖ ≤ ‖H‖ :=
  lp.norm_apply_le_norm (by norm_num) H k

private theorem highJet_bounds {T t : ℝ} (hT : 1 ≤ T) (H : HighSource T) (k : ℕ)
    (ht : T ≤ t) :
    t^3*freq (k+1)^2*|highValue H k t| ≤ 256*‖H k‖ ∧
    t^3*freq (k+1)^2*|highFirst H k t| ≤ 256*‖H k‖ := by
  have hn := high_freq_pos k
  have h := greenQ_bounds hT (three_le_high_freq k) (div_nonneg (norm_nonneg _) hn.le)
      (rawHigh_continuousOn hT H k) (rawHigh_bound hT H k) ht
  have he : 256*freq (k+1)*(‖H k‖/freq (k+1)) = 256*‖H k‖ := by
    field_simp [hn.ne']
  rw [he] at h
  exact ⟨h.1,h.2.1⟩

private theorem high_band_bound {T t m c d : ℝ} (hT : 1 ≤ T)
    (H : HighSource T) (k : ℕ) (ht : T ≤ t) (hm₀ : 0 ≤ m) (hm : m ≤ 2*freq (k+1))
    (hc : |c| ≤ 4) (hd : |d| ≤ 5*freq (k+1)) :
    t^3 * |m*(c*(highFirst H k t+highValue H k t)/t + d*highValue H k t/t^2)|
      ≤ (8192/T)*‖H k‖ := by
  have hj := highJet_bounds hT H k ht
  have h := high_band_fourth (hT.trans ht) (three_le_high_freq k) hm₀ hm (norm_nonneg _) hc hd hj.1 hj.2
  calc _ ≤ (8192*‖H k‖)/T := fourth_to_cubic (by linarith : 0<T) ht h
    _ = _ := by ring

private theorem down_bound {T t m : ℝ} (hT : 1 ≤ T) (H : HighSource T) (k : ℕ)
    (ht : T ≤ t) (hm₀ : 0 ≤ m) (hm : m ≤ 2*freq (k+1)) :
    t^3*|m*downTerm t (freq (k+1)) (highValue H k t) (highFirst H k t)| ≤ (8192/T)*‖H k‖ := by
  have hn := three_le_high_freq k
  have h := high_band_bound (c := 4) (d := -(8+2*freq (k+1))) hT H k ht hm₀ hm (by norm_num)
     (abs_le.mpr ⟨by linarith,by linarith⟩)
  simpa only [downTerm, neg_mul, neg_div, sub_eq_add_neg] using h

private theorem diagonal_bound {T t : ℝ} (hT : 1 ≤ T) (H : HighSource T) (k : ℕ) (ht : T ≤ t) :
    t^3*|freq (k+1)*diagonalDefect t (highValue H k t) (highFirst H k t)| ≤ (8192/T)*‖H k‖ := by
  have hn := three_le_high_freq k
  exact high_band_bound (c := -4) (d := 6) hT H k ht
    (high_freq_pos k).le (by linarith) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩)

private theorem up_neighbour_bound {T t : ℝ} (hT : 1 ≤ T) (s : LowSource T)
    (H : HighSource T) (k : ℕ) (ht : T ≤ t) :
    t^3*|freq (k+1)*upNeighbour s H k t| ≤ previousBandMajor (8192/T) ‖s‖ (fun i => ‖H i‖) k := by
  cases k with
  | zero =>
    have h := greenP_bounds hT (norm_nonneg _) (rawLow_continuousOn hT s) (rawLow_bound hT s) ht
    change t^3*|freq 1 * upTerm t 1 (lowValue s t) (lowFirst s t)| ≤ 16384*‖s‖
    rw [show freq 1 = 3 by norm_num [freq]]
    exact low_to_high_cubic (hT.trans ht) (norm_nonneg _) h.1 h.2.1
  | succ i =>
    have hn := three_le_high_freq i
    have hrel : freq (i+1+1) ≤ 2*freq (i+1) := by
      simp only [freq,Nat.cast_add,Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    exact high_band_bound (c := 4) (d := 2*freq (i+1)-8) hT H i ht
      (high_freq_pos (i+1)).le hrel (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem perturbLowRaw_bound {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) :
    SourceBound T ((8192/T)*(‖s‖+‖H‖)) (perturbLowRaw s H) := by
  intro t ht
  have Tpos : 0 < T := by linarith
  have tpos := Tpos.trans_le ht
  have hq := greenP_bounds hT (norm_nonneg _) (rawLow_continuousOn hT s) (rawLow_bound hT s) ht
  have hlo := fourth_to_cubic Tpos ht (low_to_low_fourth tpos hq.1)
  have hhi := down_bound (m:=1) hT H 0 ht (by norm_num) (by norm_num [freq])
  rw [show freq (0+1) = 3 by norm_num [freq], one_mul] at hhi
  calc
    t^3 * |perturbLowRaw s H t| ≤ t^3*|lowDefect t (lowValue s t)| +
          t^3*|downTerm t 3 (highValue H 0 t) (highFirst H 0 t)| := by
      unfold perturbLowRaw
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)
    _ ≤ 1024*‖s‖/T + (8192/T)*‖H 0‖ := add_le_add hlo hhi
    _ ≤ (8192/T)*(‖s‖+‖H‖) := by
      rw [mul_add]
      apply add_le_add
      · calc 1024*‖s‖/T = (1024/T)*‖s‖ := by ring
          _ ≤ (8192/T)*‖s‖ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) Tpos.le) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (high_component_le H 0) (by positivity)

theorem perturbHighRaw_bound {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ) :
    SourceBound T (highMajor T ‖s‖ (fun i => ‖H i‖) k) (fun t => freq (k+1)*perturbHighRaw s H k t) := by
  intro t ht
  have tpos : 0<t := lt_of_lt_of_le (by linarith : 0<T) ht
  have hdiag := diagonal_bound hT H k ht
  have hup := up_neighbour_bound hT s H k ht
  have hrel : freq (k+1) ≤ 2*freq ((k+1)+1) := by
    simp only [freq,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdown := down_bound (m:=freq (k+1)) hT H (k+1) ht (high_freq_pos k).le hrel
  change t^3 * |freq (k+1)*(diagonalDefect t (highValue H k t) (highFirst H k t) + upNeighbour s H k t +
    downTerm t (freq (k+2)) (highValue H (k+1) t) (highFirst H (k+1) t))| ≤ _
  simp only [mul_add, highMajor]
  have hh := (abs_add_le
    (freq (k+1)*diagonalDefect t (highValue H k t) (highFirst H k t) + freq (k+1)*upNeighbour s H k t)
    (freq (k+1)*downTerm t (freq (k+2)) (highValue H (k+1) t) (highFirst H (k+1) t))).trans
    (add_le_add (abs_add_le ..) le_rfl)
  have hsum := mul_le_mul_of_nonneg_left hh (show 0≤t^3 by positivity)
  simp only [mul_add] at hsum
  linarith only [hsum,hdiag,hup,hdown]

end HYM092.Cylinder
