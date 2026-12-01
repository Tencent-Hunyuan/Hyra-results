module

public import HYM092.PerturbationRaw

/-! The actual perturbation as a pair of maps on weighted source spaces.
Pointwise evaluations retain the exact off-diagonal coefficients; the two
norm bounds are uniform in T and are suitable for the fixed-point argument. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder

private theorem contLowInputs {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) :
    ContinuousOn (lowValue s) (Ici T) ∧ ContinuousOn (lowFirst s) (Ici T) := by
  have h := greenP_regular hT (norm_nonneg _) (rawLow_continuousOn hT s) (rawLow_bound hT s)
  exact ⟨h.1,h.2.1⟩

private theorem contHighInputs {T : ℝ} (hT : 1 ≤ T) (H : HighSource T) (k : ℕ) :
    ContinuousOn (highValue H k) (Ici T) ∧ ContinuousOn (highFirst H k) (Ici T) := by
  have h := greenQ_regular hT (three_le_high_freq k)
    (div_nonneg (norm_nonneg _) (high_freq_pos k).le) (rawHigh_continuousOn hT H k)
    (rawHigh_bound hT H k)
  exact ⟨h.1,h.2.1⟩

private theorem cont_band {T : ℝ} (hT : 1 ≤ T) {q v : ℝ → ℝ}
    (hq : ContinuousOn q (Ici T)) (hv : ContinuousOn v (Ici T)) (c d : ℝ) :
    ContinuousOn (fun t => c*(v t+q t)/t + d*q t/t^2) (Ici T) := by
  have hn (t : ℝ) (ht : t ∈ Ici T) : t ≠ 0 := (lt_of_lt_of_le (by linarith : 0<T) ht).ne'
  exact (((hv.add hq).const_mul c).div continuousOn_id hn).add
    ((hq.const_mul d).div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hn t ht)))

private theorem cont_down {T : ℝ} (hT : 1 ≤ T) {q v : ℝ → ℝ}
    (hq : ContinuousOn q (Ici T)) (hv : ContinuousOn v (Ici T)) (n : ℝ) :
    ContinuousOn (fun t => downTerm t n (q t) (v t)) (Ici T) := by
  simpa only [downTerm, neg_mul, neg_div, sub_eq_add_neg] using
    cont_band hT hq hv 4 (-(8+2*n))

theorem perturbLowRaw_cont {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) :
    ContinuousOn (perturbLowRaw s H) (Ici T) := by
  have hq := contLowInputs hT s
  have hh := contHighInputs hT H 0
  have ht : ∀ t ∈ Ici T, t^2 ≠ 0 := fun t h =>
    pow_ne_zero _ (lt_of_lt_of_le (by linarith : 0<T) h).ne'
  exact ((hq.1.const_mul (-4)).div (continuousOn_id.pow 2) ht).add (cont_down hT hh.1 hh.2 3)

theorem perturbHighRaw_cont {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (k : ℕ) :
    ContinuousOn (perturbHighRaw s H k) (Ici T) := by
  have hq := contHighInputs hT H k
  have hnext := contHighInputs hT H (k+1)
  have hu : ContinuousOn (upNeighbour s H k) (Ici T) := by
    cases k with
    | zero =>
      have hl := contLowInputs hT s
      exact cont_band hT hl.1 hl.2 4 (2*1-8)
    | succ j =>
      have hh := contHighInputs hT H j
      exact cont_band hT hh.1 hh.2 4 (2*freq (j+1)-8)
  exact ((cont_band hT hq.1 hq.2 (-4) 6).add hu).add (cont_down hT hnext.1 hnext.2 _)

def perturbLow (T : ℝ) (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) : LowSource T :=
  packLow hT (perturbLowRaw s H) (perturbLowRaw_cont hT s H) ((8192/T)*(‖s‖+‖H‖))
    (mul_nonneg (div_nonneg (by norm_num) (zero_le_one.trans hT))
      (add_nonneg (norm_nonneg s) (norm_nonneg H))) (perturbLowRaw_bound hT s H)

def perturbHigh (T : ℝ) (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) : HighSource T :=
  packHigh hT (perturbHighRaw s H) (perturbHighRaw_cont hT s H) (highMajor T ‖s‖ (fun i => ‖H i‖))
    (highMajor_nonneg (by linarith) (norm_nonneg _) (fun i => norm_nonneg _))
    (summable_highMajor _ _ (highSource_summable H)) (perturbHighRaw_bound hT s H)

theorem rawLow_perturbLow {T t : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) (ht : T ≤ t) :
    rawLow (perturbLow T hT s H) t = perturbLowRaw s H t :=
  rawLow_packLow _ _ _ _ _ _ ht

theorem rawHigh_perturbHigh {T t : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T)
    (k : ℕ) (ht : T ≤ t) :
    rawHigh (perturbHigh T hT s H) k t = perturbHighRaw s H k t :=
  rawHigh_packHigh _ _ _ _ _ _ _ _ ht

theorem perturbLow_norm {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) :
    ‖perturbLow T hT s H‖ ≤ (8192/T)*(‖s‖+‖H‖) :=
  packLow_norm_le ..

theorem perturbHigh_norm {T : ℝ} (hT : 1 ≤ T) (s : LowSource T) (H : HighSource T) :
    ‖perturbHigh T hT s H‖ ≤ 16384*‖s‖ + (24576/T)*‖H‖ := by
  apply le_trans (packHigh_norm_le ..)
  rw [highSource_norm_eq H]
  exact highMajor_sum_le (by linarith) (fun i => norm_nonneg (H i)) (highSource_summable H)

private theorem subLowInputs {T t : ℝ} (hT : 1 ≤ T) (s s' : LowSource T) (ht : T ≤ t) :
    lowValue (s-s') t = lowValue s t - lowValue s' t ∧
    lowFirst (s-s') t = lowFirst s t - lowFirst s' t := by
  have he : rawLow (s-s') = rawLow s - rawLow s' := funext (rawLow_sub s s')
  have h := greenP_sub_apply hT (norm_nonneg _) (norm_nonneg _)
    (rawLow_continuousOn hT s) (rawLow_bound hT s) (rawLow_continuousOn hT s') (rawLow_bound hT s') ht
  simp only [lowValue,lowFirst,he]
  exact ⟨h.1,h.2.1⟩

private theorem subHighInputs {T t : ℝ} (hT : 1 ≤ T) (H H' : HighSource T) (k : ℕ) (ht : T ≤ t) :
    highValue (H-H') k t = highValue H k t - highValue H' k t ∧
    highFirst (H-H') k t = highFirst H k t - highFirst H' k t := by
  have he : rawHigh (H-H') k = rawHigh H k - rawHigh H' k := funext (rawHigh_sub H H' k)
  have hn := high_freq_pos k
  have h := greenQ_sub_apply hT (three_le_high_freq k)
    (div_nonneg (norm_nonneg _) hn.le) (div_nonneg (norm_nonneg _) hn.le)
    (rawHigh_continuousOn hT H k) (rawHigh_bound hT H k)
    (rawHigh_continuousOn hT H' k) (rawHigh_bound hT H' k) ht
  simp only [highValue, highFirst, he]
  exact ⟨h.1,h.2.1⟩

theorem perturbLow_sub {T : ℝ} (hT : 1 ≤ T) (s s' : LowSource T) (H H' : HighSource T) :
    perturbLow T hT (s-s') (H-H') = perturbLow T hT s H - perturbLow T hT s' H' := by
  apply lowSource_ext_raw hT
  intro t ht
  rw [rawLow_sub, rawLow_perturbLow hT (s-s') (H-H') ht,
    rawLow_perturbLow hT s H ht, rawLow_perturbLow hT s' H' ht]
  simp only [perturbLowRaw, lowDefect, downTerm,
    (subLowInputs hT s s' ht).1, (subHighInputs hT H H' 0 ht).1,
    (subHighInputs hT H H' 0 ht).2]
  ring

theorem perturbHigh_sub {T : ℝ} (hT : 1 ≤ T) (s s' : LowSource T) (H H' : HighSource T) :
    perturbHigh T hT (s-s') (H-H') = perturbHigh T hT s H - perturbHigh T hT s' H' := by
  apply highSource_ext_raw hT
  intro k t ht
  have hu : upNeighbour (s-s') (H-H') k t = upNeighbour s H k t - upNeighbour s' H' k t := by
    cases k with
    | zero =>
      simp only [upNeighbour, upTerm, (subLowInputs hT s s' ht).1, (subLowInputs hT s s' ht).2]
      ring
    | succ i =>
      simp only [upNeighbour, upTerm, (subHighInputs hT H H' i ht).1, (subHighInputs hT H H' i ht).2]
      ring
  rw [rawHigh_sub, rawHigh_perturbHigh hT (s-s') (H-H') k ht,
    rawHigh_perturbHigh hT s H k ht, rawHigh_perturbHigh hT s' H' k ht]
  simp only [perturbHighRaw, diagonalDefect, downTerm,
    hu, (subHighInputs hT H H' k ht).1, (subHighInputs hT H H' k ht).2,
    (subHighInputs hT H H' (k+1) ht).1, (subHighInputs hT H H' (k+1) ht).2]
  ring

theorem perturbLow_diff {T : ℝ} (hT : 1 ≤ T) (s s' : LowSource T) (H H' : HighSource T) :
    ‖perturbLow T hT s H - perturbLow T hT s' H'‖ ≤ (100000/T)*(‖s-s'‖+‖H-H'‖) := by
  rw [←perturbLow_sub]
  apply le_trans (perturbLow_norm hT _ _)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by linarith)) (by positivity)

theorem perturbHigh_diff {T : ℝ} (hT : 1 ≤ T) (s s' : LowSource T) (H H' : HighSource T) :
    ‖perturbHigh T hT s H - perturbHigh T hT s' H'‖ ≤
      100000*‖s-s'‖ + (100000/T)*‖H-H'‖ := by
  rw [←perturbHigh_sub]
  apply le_trans (perturbHigh_norm hT _ _)
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by linarith)) (norm_nonneg _))

end HYM092.Cylinder
