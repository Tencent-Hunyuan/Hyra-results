module

public import HYM092.WeightedContraction
public import HYM092.ModeAddition
public import HYM092.ModeRegularity
public import HYM092.SeedResidualSource
public import HYM092.Perturbation

/-! Existence of the half-cylinder Fourier coefficients. The affine map is
iterated on the normalized *source* rather than on differentiable profiles;
the latter are recovered by the genuine Green operators after taking the
fixed point. -/

public section
noncomputable section
open Set
namespace HYM092.Cylinder

private theorem corrected_low_row {T : ℝ} (s : LowSource T) (H : HighSource T) (t : ℝ) :
    diagTerm t 1 (correctionQ s H 0 t) (correctionQ₁ s H 0 t) (correctionQ₂ s H 0 t) +
    downTerm t 1 (correctionQ s H 0 t) (correctionQ₁ s H 0 t) +
    downTerm t 3 (correctionQ s H 1 t) (correctionQ₁ s H 1 t) =
      rawLow s t + perturbLowRaw s H t := by
  change diagTerm t 1 (lowValue s t) (lowFirst s t) (rawLow s t - 2*lowFirst s t) +
    downTerm t 1 (lowValue s t) (lowFirst s t) +
    downTerm t 3 (highValue H 0 t) (highFirst H 0 t) =
      rawLow s t + (lowDefect t (lowValue s t) + downTerm t 3 (highValue H 0 t) (highFirst H 0 t))
  unfold diagTerm downTerm lowDefect
  ring

private theorem corrected_high_row {T : ℝ} (s : LowSource T) (H : HighSource T)
    (k : ℕ) (t : ℝ) :
    diagTerm t (freq (k+1)) (correctionQ s H (k+1) t) (correctionQ₁ s H (k+1) t)
        (correctionQ₂ s H (k+1) t) +
    upTerm t (freq k) (correctionQ s H k t) (correctionQ₁ s H k t) +
    downTerm t (freq (k+2)) (correctionQ s H (k+2) t) (correctionQ₁ s H (k+2) t) =
      rawHigh H k t + perturbHighRaw s H k t := by
  have hleft : upTerm t (freq k) (correctionQ s H k t) (correctionQ₁ s H k t) =
      upNeighbour s H k t := by
    cases k with
    | zero =>
      change upTerm t (freq 0) (lowValue s t) (lowFirst s t) =
        upTerm t 1 (lowValue s t) (lowFirst s t)
      rw [show freq 0 = 1 by norm_num [freq]]
    | succ k => rfl
  rw [hleft, diagTerm_eq_defect]
  have hode : greenQ₂ T (freq (k+1)) (rawHigh H k) t + 2*highFirst H k t +
      (1-(freq (k+1))^2)*highValue H k t = rawHigh H k t := by
    unfold greenQ₂ highFirst highValue
    ring
  change (greenQ₂ T (freq (k+1)) (rawHigh H k) t + 2*highFirst H k t +
    (1-(freq (k+1))^2)*highValue H k t + diagonalDefect t (highValue H k t) (highFirst H k t)) +
    upNeighbour s H k t + downTerm t (freq (k+2)) (highValue H (k+1) t) (highFirst H (k+1) t) =
    rawHigh H k t + (diagonalDefect t (highValue H k t) (highFirst H k t) + upNeighbour s H k t +
      downTerm t (freq (k+2)) (highValue H (k+1) t) (highFirst H (k+1) t))
  rw [hode]
  ring

private theorem modeFamilyOfSources {T : ℝ} (hT : 1 < T) (s : LowSource T) (H : HighSource T)
    (hs : s = -seedResidualLow T hT.le - perturbLow T hT.le s H)
    (hH : H = -seedResidualHigh T hT.le - perturbHigh T hT.le s H) :
    Nonempty ModeFamily := by
  have lowEq {t : ℝ} (ht : T ≤ t) :
      rawLow s t + residualCoeff 0 t + perturbLowRaw s H t = 0 := by
    have he := congrArg (fun l : LowSource T => rawLow l t) hs
    simp only [rawLow_sub, rawLow_neg, rawLow_seedResidualLow hT.le ht,
      rawLow_perturbLow hT.le s H ht] at he
    linarith only [he]
  have highEq (k : ℕ) {t : ℝ} (ht : T ≤ t) :
      rawHigh H k t + residualCoeff (k+1) t + perturbHighRaw s H k t = 0 := by
    have he := congrArg (fun l : HighSource T => rawHigh l k t) hH
    simp only [rawHigh_sub, rawHigh_neg, rawHigh_seedResidualHigh hT.le k ht,
      rawHigh_perturbHigh hT.le s H k ht] at he
    linarith only [he]
  refine ⟨{
    threshold := T
    one_lt := hT
    q := fun k t => seedQ k t + correctionQ s H k t
    q₁ := fun k t => seedQ₁ k t + correctionQ₁ s H k t
    q₂ := fun k t => seedQ₂ k t + correctionQ₂ s H k t
    cont₀ := fun k => (seedQ_cont hT.le k).add ((correctionQ_cont hT.le s H k).mono Ioi_subset_Ici_self)
    cont₁ := fun k => (seedQ₁_cont hT.le k).add ((correctionQ₁_cont hT.le s H k).mono Ioi_subset_Ici_self)
    cont₂ := fun k => (seedQ₂_cont hT.le k).add ((correctionQ₂_cont hT.le s H k).mono Ioi_subset_Ici_self)
    deriv₀ := fun k t ht => (seedQ_deriv k (by linarith)).add (correctionQ_deriv hT.le s H k ht)
    deriv₁ := fun k t ht => (seedQ₁_deriv k (by linarith)).add (correctionQ₁_deriv hT.le s H k ht)
    eqn₀ := ?_
    eqnSucc := ?_
    lowBound := ?_
    majorant := fun k => seedHighMajorant k + 768*‖H k‖
    majorant_nonneg := fun k => add_nonneg (seedHighMajorant_nonneg k) (by positivity)
    summable := seedHighMajorant_summable.add ((highSource_summable H).mul_left 768)
    highBound := ?_
  }⟩
  · intro t ht
    simp only [diagTerm_add, downTerm_add]
    linarith only [seed_eqn₀ t, corrected_low_row s H t, lowEq ht.le]
  · intro k t ht
    simp only [diagTerm_add, upTerm_add, downTerm_add]
    linarith only [seed_eqnSucc k t, corrected_high_row s H k t, highEq k ht.le]
  · refine ⟨2 + 512*‖s‖, by positivity, fun t ht => ?_⟩
    exact combine_low_bounds (by linarith) (seed_lowBound (hT.le.trans ht.le))
      (correction_lowBound hT.le s H ht.le)
  · intro k t ht
    exact combine_high_bounds (by linarith) (high_freq_pos k).le
      (seed_highBound (hT.le.trans ht.le) k) (correction_highBound hT.le s H k ht.le)

/-- One fixed threshold gives an actual Fourier mode family with summable
angular regularity. It depends only on the analytic estimates, not on the
duration of the final parabolic example. -/
theorem modeFamily_nonempty : Nonempty ModeFamily := by
  let T : ℝ := 100000000000
  let L : ℝ := 400000
  have hT : 1 < T := by norm_num [T]
  obtain ⟨s,H,hs,hH⟩ := weightedAffineFixedPoint
    (perturbLow T hT.le) (perturbHigh T hT.le)
    (-seedResidualLow T hT.le) (-seedResidualHigh T hT.le)
    (L := L) (δ := 100000/T) (K := 100000)
    (by norm_num [L]) (by norm_num [T]) (by norm_num) (by norm_num [T,L]) (by norm_num [T,L])
    (perturbLow_diff hT.le) (perturbHigh_diff hT.le)
  exact modeFamilyOfSources hT s H hs hH

end HYM092.Cylinder
