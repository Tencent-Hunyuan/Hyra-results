module

public import HYM034.Foundation.Proofs.NewtonScaleBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def newtonStrip (ρ δ : ℝ) (n : ℕ) : ℝ := ρ + 6 * δ / (2 : ℝ) ^ n

def newtonLoss (δ : ℝ) (n : ℕ) : ℝ := δ / (2 : ℝ) ^ n

theorem newtonLoss_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < newtonLoss δ n := by
  unfold newtonLoss
  positivity

theorem newtonStrip_gt {ρ δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ρ < newtonStrip ρ δ n := by
  unfold newtonStrip
  have h : 0 < 6 * δ / (2 : ℝ) ^ n := by positivity
  linarith

theorem newtonStrip_step (ρ δ : ℝ) (n : ℕ) :
    newtonStrip ρ δ n = newtonStrip ρ δ (n + 1) + 3 * newtonLoss δ n := by
  unfold newtonStrip newtonLoss
  rw [pow_succ]
  field_simp
  ring

theorem newton_correction_geometric {C δ G L τ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hL : 0 ≤ L) (hτ : 0 < τ) (n : ℕ) :
    kamCorrectionBound C (newtonLoss δ n) 2 G L τ ≤
      (16 : ℝ) ^ n * kamCorrectionBound C δ 2 G L τ := by
  have hq : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ kamCorrectionBound C δ 2 G L τ := by
    have h := solverOperatorBound_nonneg (k := 2) hC hδ hL hτ
    dsimp [kamCorrectionBound]
    positivity
  have h := kamCorrectionBound_scale_two (G := G) hC hδ hq hL hτ
  have hpow : ((2 : ℝ) ^ n) ^ 2 ≤ (16 : ℝ) ^ n := by
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  exact h.trans (mul_le_mul_of_nonneg_right hpow hc)

theorem newton_error_geometric {C δ G L τ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hG : 0 ≤ G) (hL : 0 ≤ L) (hτ : 0 < τ) (n : ℕ) :
    kamErrorBound C (newtonLoss δ n) 2 G L τ ≤
      (16 : ℝ) ^ n * kamErrorBound C δ 2 G L τ := by
  have hq : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h := kamErrorBound_scale_two hC hδ hq hG hL hτ
  have he : ((2 : ℝ) ^ n) ^ 4 = (16 : ℝ) ^ n := by rw [pow_right_comm]; norm_num
  simpa only [newtonLoss, he] using h

theorem newton_tangent_geometric {C δ G L τ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hL : 0 ≤ L) (hτ : 0 < τ) (n : ℕ) :
    fourierDerivativeBound 1 (newtonLoss δ n) * kamCorrectionBound C (newtonLoss δ n) 2 G L τ ≤
      (16 : ℝ) ^ n * (fourierDerivativeBound 1 δ * kamCorrectionBound C δ 2 G L τ) := by
  have hq : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hq0 : 0 < (2 : ℝ) ^ n := by positivity
  have hD := fourierDerivativeBound_one_scale hδ hq0
  have hC' := kamCorrectionBound_scale_two (G := G) hC hδ hq hL hτ
  have hD0 : 0 ≤ fourierDerivativeBound 1 δ := by dsimp [fourierDerivativeBound]; positivity
  have hC0 : 0 ≤ kamCorrectionBound C δ 2 G L τ := by
    have h := solverOperatorBound_nonneg (k := 2) hC hδ hL hτ
    dsimp [kamCorrectionBound]
    positivity
  have hpow : ((2 : ℝ) ^ n) ^ 3 ≤ (16 : ℝ) ^ n := by
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  change fourierDerivativeBound 1 (δ / 2 ^ n) * _ ≤ _
  rw [hD]
  calc
    _ ≤ ((2 : ℝ) ^ n * fourierDerivativeBound 1 δ) *
        (((2 : ℝ) ^ n) ^ 2 * kamCorrectionBound C δ 2 G L τ) := by
      gcongr
      exact hC'
    _ = ((2 : ℝ) ^ n) ^ 3 * (fourierDerivativeBound 1 δ * kamCorrectionBound C δ 2 G L τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg hD0 hC0)

theorem newton_smallness_geometric {δ G : ℝ} (hδ : 0 < δ) (hG : 0 ≤ G) (n : ℕ) :
    2 * G * fourierDerivativeBound 1 (2 * newtonLoss δ n) ≤
      (16 : ℝ) ^ n * (2 * G * fourierDerivativeBound 1 (2 * δ)) := by
  have hq0 : 0 < (2 : ℝ) ^ n := by positivity
  have hD : fourierDerivativeBound 1 (2 * newtonLoss δ n) =
      (2 : ℝ) ^ n * fourierDerivativeBound 1 (2 * δ) := by
    unfold newtonLoss
    rw [show 2 * (δ / 2 ^ n) = (2 * δ) / 2 ^ n by ring]
    exact fourierDerivativeBound_one_scale (by positivity) hq0
  have hD0 : 0 ≤ fourierDerivativeBound 1 (2 * δ) := by dsimp [fourierDerivativeBound]; positivity
  rw [hD]
  calc
    _ = (2 : ℝ) ^ n * (2 * G * fourierDerivativeBound 1 (2 * δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)

end HYM034.Foundation.Construction
