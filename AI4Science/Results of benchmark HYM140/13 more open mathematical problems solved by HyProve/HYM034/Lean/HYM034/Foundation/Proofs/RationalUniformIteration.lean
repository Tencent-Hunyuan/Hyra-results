module

public import HYM034.Foundation.Proofs.RationalIteration
public import HYM034.Foundation.Proofs.NewtonGeometricScale
public import HYM034.Foundation.Proofs.NewtonBudgets

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

open RationalCurveData

/-- Concrete geometric strips and quadratic error budgets make the analytic
Newton construction repeat indefinitely. All smallness conditions are at
the initial curve; no later-step smallness is an extra hypothesis. -/
theorem rational_uniform_iteration {ξ C ρ δ c γ N E H L τ ε A : ℝ}
    {d₀ : RationalCurveData}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C 2)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hc : 0 < c) (hγ : 0 < γ)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hH : 0 ≤ H) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hA : 0 < A)
    (hAerr : kamErrorBound C δ 2 (N * (1 + γ⁻¹)) L τ ≤ A)
    (hquad : A * 16 * ε ≤ 1 / 2)
    (hsize : kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ε ≤ 1 / 28)
    (hsmall : 2 * (N * (1 + γ⁻¹)) * fourierDerivativeBound 1 (2 * δ) * ε ≤ 1 / 2)
    (hEb : 2 * kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ε ≤ E)
    (hHb : 2 * (fourierDerivativeBound 1 δ * kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ) * ε ≤ H)
    (hd₀ : d₀.Valid (newtonStrip ρ δ 0) ξ)
    (hm : d₀.Margins (newtonStrip ρ δ 0) ξ c γ N E H L τ)
    (herr₀ : d₀.errorSize (newtonStrip ρ δ 0) ≤ ε) :
    ∃ d : ℕ → RationalCurveData, d 0 = d₀ ∧ ∀ n,
      (d n).Valid (newtonStrip ρ δ n) ξ ∧
      curveDistance (newtonStrip ρ δ n) (d n) d₀ ≤ E ∧
      tangentDistance (newtonStrip ρ δ n) (d n) d₀ ≤ H ∧
      (d n).errorSize (newtonStrip ρ δ n) ≤ newtonError A ε n ∧
      ∃ p q : ℤ → ℂ,
        WeightedFourierSummable (newtonStrip ρ δ (n + 1) + newtonLoss δ n) p ∧
        WeightedFourierSummable (newtonStrip ρ δ (n + 1) + newtonLoss δ n) q ∧
        RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
        (∀ x, (d (n + 1)).curve x = (d n).curve x + planeFourierSeries p q x) ∧
        max (fourierNorm (newtonStrip ρ δ (n + 1) + newtonLoss δ n) p)
          (fourierNorm (newtonStrip ρ δ (n + 1) + newtonLoss δ n) q) ≤
          kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ((16 : ℝ) ^ n * newtonError A ε n) := by
  let G := N * (1 + γ⁻¹)
  let B := kamCorrectionBound C δ 2 G L τ
  let D := fourierDerivativeBound 1 δ
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB0 : 0 ≤ B := by
    have ho := solverOperatorBound_nonneg (k := 2) hC hδ hL hτ
    dsimp [B, kamCorrectionBound]
    positivity
  have hD0 : 0 ≤ D := by dsimp [D, fourierDerivativeBound]; positivity
  have hDB : 0 ≤ D * B := mul_nonneg hD0 hB0
  have hεn := newtonError_nonneg hA.le hε
  have hEn (n : ℕ) := newtonError_weighted_le hA hε hquad n
  have hU (n : ℕ) : newtonBudget B A ε n ≤ E :=
    (newtonBudget_le hB0 hA hε hquad n).trans hEb
  have hV (n : ℕ) : newtonBudget (D * B) A ε n ≤ H :=
    (newtonBudget_le hDB hA hε hquad n).trans hHb
  have hUs (n : ℕ) : newtonBudget B A ε n + kamCorrectionBound C (newtonLoss δ n) 2 G L τ * newtonError A ε n ≤
      newtonBudget B A ε (n + 1) := by
    rw [newtonBudget_step]
    apply add_le_add le_rfl
    have h := mul_le_mul_of_nonneg_right (newton_correction_geometric (G := G) hC hδ hL hτ n) (hεn n)
    simpa [B, mul_comm, mul_left_comm, mul_assoc] using h
  have hVs (n : ℕ) : newtonBudget (D * B) A ε n + fourierDerivativeBound 1 (newtonLoss δ n) *
      (kamCorrectionBound C (newtonLoss δ n) 2 G L τ * newtonError A ε n) ≤
      newtonBudget (D * B) A ε (n + 1) := by
    rw [newtonBudget_step]
    apply add_le_add le_rfl
    have h := mul_le_mul_of_nonneg_right (newton_tangent_geometric (G := G) hC hδ hL hτ n) (hεn n)
    simpa [B, D, mul_comm, mul_left_comm, mul_assoc] using h
  have hErr (n : ℕ) : kamErrorBound C (newtonLoss δ n) 2 G L τ * (newtonError A ε n) ^ 2 ≤
      newtonError A ε (n + 1) := by
    rw [newtonError_step]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ (16 : ℝ) ^ n * kamErrorBound C δ 2 G L τ := newton_error_geometric hC hδ hG hL hτ n
      _ ≤ (16 : ℝ) ^ n * A := mul_le_mul_of_nonneg_left hAerr (by positivity)
      _ = _ := by ring
  have hSizes (n : ℕ) : kamCorrectionBound C (newtonLoss δ n) 2 G L τ * newtonError A ε n ≤ 1 / 28 := by
    calc
      _ ≤ ((16 : ℝ) ^ n * B) * newtonError A ε n :=
        mul_le_mul_of_nonneg_right (newton_correction_geometric (G := G) hC hδ hL hτ n) (hεn n)
      _ = B * ((16 : ℝ) ^ n * newtonError A ε n) := by ring
      _ ≤ B * ε := mul_le_mul_of_nonneg_left (hEn n) hB0
      _ ≤ _ := hsize
  have hSmalls (n : ℕ) : 2 * G * fourierDerivativeBound 1 (2 * newtonLoss δ n) * newtonError A ε n ≤ 1 / 2 := by
    have hS0 : 0 ≤ 2 * G * fourierDerivativeBound 1 (2 * δ) := by
      dsimp [fourierDerivativeBound]; positivity
    calc
      _ ≤ ((16 : ℝ) ^ n * (2 * G * fourierDerivativeBound 1 (2 * δ))) * newtonError A ε n :=
        mul_le_mul_of_nonneg_right (newton_smallness_geometric hδ hG n) (hεn n)
      _ = (2 * G * fourierDerivativeBound 1 (2 * δ)) * ((16 : ℝ) ^ n * newtonError A ε n) := by ring
      _ ≤ (2 * G * fourierDerivativeBound 1 (2 * δ)) * ε := mul_le_mul_of_nonneg_left (hEn n) hS0
      _ ≤ _ := hsmall
  obtain ⟨d, hd0, hd⟩ := rational_iteration_exists hC hB (by norm_num) hc hγ hN hE hH hτ
    (fun n => hρ.trans (newtonStrip_gt hδ n)) (newtonLoss_pos hδ) (newtonStrip_step ρ δ)
    hεn (by rw [newtonBudget_zero]) (by rw [newtonBudget_zero])
    hU hV hUs hVs hErr hSmalls hSizes hd₀ hm herr₀
  refine ⟨d, hd0, fun n => ?_⟩
  obtain ⟨hvalid, hdu, hdv, hde, p, q, hp, hq, hpr, hqr, hcurve, hpq⟩ := hd n
  refine ⟨hvalid, hdu.trans (hU n), hdv.trans (hV n), hde, p, q, hp, hq, hpr, hqr, hcurve, ?_⟩
  calc
    _ ≤ _ := hpq
    _ ≤ ((16 : ℝ) ^ n * B) * newtonError A ε n :=
      mul_le_mul_of_nonneg_right (newton_correction_geometric (G := G) hC hδ hL hτ n) (hεn n)
    _ = _ := by ring

end HYM034.Foundation.Construction
