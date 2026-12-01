module

public import HYM034.Foundation.Proofs.AnalyticReducibility
public import HYM034.Foundation.Proofs.RealFourierOperations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def reducibilityFirstCoeff (a u : ℤ → ℂ) : ℤ → ℂ := fourierConvolution a u

def reducibilitySecondCoeff (S a b u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierConvolution b u k + fourierConvolution (diagonalErrorCoeff S a b) v k

/-- The full reducibility error is bilinear in the derivative defect and
Newton correction, in the analytic norm used by the next iteration. -/
theorem reducibilityErrorCoeff_properties {s : ℝ} {S a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hS : WeightedFourierSummable s S)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) (hur : RealFourierCoefficients u)
    (hvr : RealFourierCoefficients v) (hsmall : fourierNorm s a ≤ 1 / 2) :
    WeightedFourierSummable s (reducibilityFirstCoeff a u) ∧
      WeightedFourierSummable s (reducibilitySecondCoeff S a b u v) ∧
      RealFourierCoefficients (reducibilityFirstCoeff a u) ∧
      RealFourierCoefficients (reducibilitySecondCoeff S a b u v) ∧
      max (fourierNorm s (reducibilityFirstCoeff a u))
        (fourierNorm s (reducibilitySecondCoeff S a b u v)) ≤
          (3 + 2 * fourierNorm s S) * max (fourierNorm s a) (fourierNorm s b) *
            max (fourierNorm s u) (fourierNorm s v) := by
  obtain ⟨hd, hdr, hdn, _⟩ := diagonalErrorCoeff_properties hs hS ha hb hSr har hbr hsmall
  have hbu := weightedFourierSummable_convolution hs hb hu
  have hdv := weightedFourierSummable_convolution hs hd hv
  refine ⟨weightedFourierSummable_convolution hs ha hu, weightedFourierSummable_add hbu hdv,
    realFourierCoefficients_convolution hs ha hu har hur,
    realFourierCoefficients_add (realFourierCoefficients_convolution hs hb hu hbr hur)
      (realFourierCoefficients_convolution hs hd hv hdr hvr), ?_⟩
  let E := max (fourierNorm s a) (fourierNorm s b)
  let U := max (fourierNorm s u) (fourierNorm s v)
  have ha0 := fourierNorm_nonneg s a
  have hb0 := fourierNorm_nonneg s b
  have hu0 := fourierNorm_nonneg s u
  have hv0 := fourierNorm_nonneg s v
  have hS0 := fourierNorm_nonneg s S
  have hE : 0 ≤ E := ha0.trans (le_max_left _ _)
  have hU : 0 ≤ U := hu0.trans (le_max_left _ _)
  have hbase : E * U ≤ (3 + 2 * fourierNorm s S) * E * U := by
    nlinarith [mul_nonneg hE hU, mul_nonneg hS0 (mul_nonneg hE hU)]
  apply max_le
  · exact (fourierNorm_convolution hs ha hu).trans ((mul_le_mul (le_max_left _ _)
      (le_max_left _ _) hu0 hE).trans hbase)
  · calc
      _ ≤ fourierNorm s b * fourierNorm s u +
          fourierNorm s (diagonalErrorCoeff S a b) * fourierNorm s v :=
        (fourierNorm_add hbu hdv).trans (add_le_add
          (fourierNorm_convolution hs hb hu) (fourierNorm_convolution hs hd hv))
      _ ≤ E * U + (2 * (fourierNorm s S + 1) * E) * U := by
        apply add_le_add
        · exact mul_le_mul (le_max_right _ _) (le_max_left _ _) hu0 hE
        · exact mul_le_mul hdn (le_max_right _ _) hv0 (by positivity)
      _ = _ := by dsimp [E, U]; ring

/-- Coefficients above represent the genuine moving-frame derivative error,
not a formal replacement for it. -/
theorem reducibilityErrorCoeff_represents {s : ℝ} {S a b u v : ℤ → ℂ}
    {L : ℝ → Plane →L[ℝ] Plane} {V W : ℝ → Plane}
    (hs : 0 ≤ s) (hS : WeightedFourierSummable s S)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) (hur : RealFourierCoefficients u)
    (hvr : RealFourierCoefficients v) (hsmall : fourierNorm s a ≤ 1 / 2)
    (harea : ∀ x, PreservesAreaForm (L x)) (hV : ∀ x, V x ≠ 0) (hW : ∀ x, W x ≠ 0)
    (he : ∀ x, reducedError (L x) (V x) (W x) = planeFourierSeries a b x)
    (hσ : ∀ x, reducedShear (L x) (V x) (W x) = realFourierSeries S x) (x : ℝ) :
    planeFourierSeries (reducibilityFirstCoeff a u) (reducibilitySecondCoeff S a b u v) x =
      (reducedDerivative (L x) (V x) (W x) - shearLinear (realFourierSeries S x))
        (planeFourierSeries u v x) := by
  obtain ⟨hd, hdr, _, hdval⟩ := diagonalErrorCoeff_properties hs hS ha hb hSr har hbr hsmall
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  have hsmall' : fourierNorm s a < ‖(1 : ℂ)‖ := by norm_num; linarith
  have hne := constant_add_series_ne_zero ha hsmall' hx
  rw [complexFourierSeries_real_value har] at hne
  have hneR : 1 + realFourierSeries a x ≠ 0 := by exact_mod_cast hne
  have hne' : 1 + (reducedError (L x) (V x) (W x)).1 ≠ 0 := by
    simpa only [he, planeFourierSeries] using hneR
  rw [sub_apply, automatic_reducibility (harea x) (hV x) (hW x) hne', he, hσ]
  apply Prod.ext
  · change realFourierSeries (fourierConvolution a u) x = _
    rw [realFourierSeries_convolution hs ha hu har hur]
    simp [planeFourierSeries, shearLinear, fstL, sndL]
    ring
  · change realFourierSeries (fun k => fourierConvolution b u k +
        fourierConvolution (diagonalErrorCoeff S a b) v k) x = _
    rw [realFourierSeries_add hs (weightedFourierSummable_convolution hs hb hu)
      (weightedFourierSummable_convolution hs hd hv),
      realFourierSeries_convolution hs hb hu hbr hur,
      realFourierSeries_convolution hs hd hv hdr hvr, hdval]
    simp [planeFourierSeries, shearLinear, fstL, sndL]
    ring

end HYM034.Foundation.Construction
