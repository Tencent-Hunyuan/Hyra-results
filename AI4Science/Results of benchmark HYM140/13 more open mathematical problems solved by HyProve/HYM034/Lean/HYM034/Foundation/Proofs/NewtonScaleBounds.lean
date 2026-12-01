module

public import HYM034.Foundation.Proofs.RationalProjectedStep

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem cohomologyBound_scale_two {C δ q : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hq : 0 < q) :
    cohomologyBound C (δ / q) 2 = q * cohomologyBound C δ 2 := by
  norm_num [cohomologyBound]
  field_simp

theorem solverOperatorBound_nonneg {C δ L τ : ℝ} {k : ℕ}
    (hC : 0 < C) (hδ : 0 < δ) (hL : 0 ≤ L) (hτ : 0 < τ) :
    0 ≤ solverOperatorBound C δ k L τ := by
  dsimp [solverOperatorBound, cohomologyBound]
  positivity

theorem solverOperatorBound_scale_two {C δ q L τ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hq : 1 ≤ q) (hL : 0 ≤ L) (hτ : 0 < τ) :
    solverOperatorBound C (δ / q) 2 L τ ≤ q ^ 2 * solverOperatorBound C δ 2 L τ := by
  have hq0 : 0 < q := by linarith
  let M := cohomologyBound C δ 2
  have hM : 0 ≤ M := by dsimp [M, cohomologyBound]; positivity
  have hm := cohomologyBound_scale_two hC hδ hq0
  have hq2 : q ≤ q ^ 2 := by nlinarith
  have hlast : q * M ≤ q ^ 2 * M := mul_le_mul_of_nonneg_right hq2 hM
  simp only [solverOperatorBound, hm]
  change (q * M + (q * M * L + 1) / τ) * (1 + L * (q * M)) + q * M ≤
    q ^ 2 * ((M + (M * L + 1) / τ) * (1 + L * M) + M)
  calc
    _ ≤ (q * M + (q * M * L + q) / τ) * (q + L * (q * M)) + q ^ 2 * M := by gcongr
    _ = _ := by ring

theorem fourierDerivativeBound_one_scale {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) :
    fourierDerivativeBound 1 (δ / q) = q * fourierDerivativeBound 1 δ := by
  norm_num [fourierDerivativeBound]
  field_simp

theorem kamCorrectionBound_scale_two {C δ q G L τ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hq : 1 ≤ q) (hL : 0 ≤ L) (hτ : 0 < τ) :
    kamCorrectionBound C (δ / q) 2 G L τ ≤ q ^ 2 * kamCorrectionBound C δ 2 G L τ := by
  have h := mul_le_mul_of_nonneg_left (solverOperatorBound_scale_two hC hδ hq hL hτ)
    (show 0 ≤ 4 * G ^ 2 by positivity)
  simpa only [kamCorrectionBound, mul_left_comm, mul_assoc] using h

/-- The full Newton error coefficient grows at most as the fourth power of
the inverse strip scale for the quadratic irrational frequencies used here. -/
theorem kamErrorBound_scale_two {C δ q G L τ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hq : 1 ≤ q) (hG : 0 ≤ G) (hL : 0 ≤ L) (hτ : 0 < τ) :
    kamErrorBound C (δ / q) 2 G L τ ≤ q ^ 4 * kamErrorBound C δ 2 G L τ := by
  have hq0 : 0 < q := by linarith
  have hdnew : 0 < δ / q := div_pos hδ hq0
  have hO := solverOperatorBound_scale_two hC hδ hq hL hτ
  have hCor := kamCorrectionBound_scale_two (G := G) hC hδ hq hL hτ
  have hOn : 0 ≤ solverOperatorBound C (δ / q) 2 L τ := solverOperatorBound_nonneg hC hdnew hL hτ
  have hOb : 0 ≤ solverOperatorBound C δ 2 L τ := solverOperatorBound_nonneg hC hδ hL hτ
  have hCn : 0 ≤ kamCorrectionBound C (δ / q) 2 G L τ := by
    dsimp [kamCorrectionBound]; positivity
  have hCb : 0 ≤ kamCorrectionBound C δ 2 G L τ := by
    dsimp [kamCorrectionBound]; positivity
  have hD : fourierDerivativeBound 1 (2 * (δ / q)) = q * fourierDerivativeBound 1 (2 * δ) := by
    rw [show 2 * (δ / q) = (2 * δ) / q by ring]
    exact fourierDerivativeBound_one_scale (by positivity) hq0
  have hDb : 0 ≤ fourierDerivativeBound 1 (2 * δ) := by dsimp [fourierDerivativeBound]; positivity
  have hq2 : q ≤ q ^ 2 := by nlinarith
  have hq4 : q ≤ q ^ 4 := le_trans hq2 (by nlinarith [sq_nonneg (q ^ 2 - 1)])
  have hD2 : fourierDerivativeBound 1 (2 * (δ / q)) ≤ q ^ 2 * fourierDerivativeBound 1 (2 * δ) := by
    rw [hD]; exact mul_le_mul_of_nonneg_right hq2 hDb
  have hD4 : fourierDerivativeBound 1 (2 * (δ / q)) ≤ q ^ 4 * fourierDerivativeBound 1 (2 * δ) := by
    rw [hD]; exact mul_le_mul_of_nonneg_right hq4 hDb
  have hDn : 0 ≤ fourierDerivativeBound 1 (2 * (δ / q)) := by rw [hD]; positivity
  unfold kamErrorBound
  calc
    _ ≤ G * ((3 + 2 * L) * 8 * G ^ 2 * (q ^ 2 * fourierDerivativeBound 1 (2 * δ)) *
        (q ^ 2 * solverOperatorBound C δ 2 L τ) + q ^ 4 * fourierDerivativeBound 1 (2 * δ)) +
        500 * (q ^ 2 * kamCorrectionBound C δ 2 G L τ) ^ 2 := by gcongr
    _ = _ := by ring

end HYM034.Foundation.Construction
