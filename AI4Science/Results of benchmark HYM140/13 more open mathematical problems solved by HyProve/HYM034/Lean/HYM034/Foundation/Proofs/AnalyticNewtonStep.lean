module

public import HYM034.Foundation.Proofs.AnalyticReducibilityError
public import HYM034.Foundation.Proofs.AnalyticFrameControl
public import HYM034.Foundation.Proofs.NewtonStep

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- An actual Newton step in the weighted Fourier space. Its derivative
reducibility error, mean obstruction, and nonlinear remainder are all kept.
This theorem does not assume that the next error is small: it derives its
analytic norm bound from these three separately checkable quantities. -/
theorem analytic_newton_step {F : Plane → Plane} {K V : ℝ → Plane}
    {L : ℝ → Plane →L[ℝ] Plane} {ξ s c m : ℝ}
    {S a b u v wa wb r₁ r₂ : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (hS : WeightedFourierSummable s S) (ha : WeightedFourierSummable s a)
    (hb : WeightedFourierSummable s b) (hu : WeightedFourierSummable s u)
    (hv : WeightedFourierSummable s v) (hwa : WeightedFourierSummable s wa)
    (hwb : WeightedFourierSummable s wb) (hr₁ : WeightedFourierSummable s r₁)
    (hr₂ : WeightedFourierSummable s r₂)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) (hur : RealFourierCoefficients u)
    (hvr : RealFourierCoefficients v) (hwar : RealFourierCoefficients wa)
    (hwbr : RealFourierCoefficients wb) (hr₁r : RealFourierCoefficients r₁)
    (hr₂r : RealFourierCoefficients r₂)
    (hsmall : fourierNorm s a ≤ 1 / 2)
    (hden : fourierNorm s (tangentSquareRemainder c wa wb) < c)
    (harea : ∀ x, PreservesAreaForm (L x)) (himm : ∀ x, V x ≠ 0)
    (hshift : ∀ x, V (x + ξ) = planeFourierSeries wa wb x)
    (hderror : ∀ x, reducedError (L x) (V x) (V (x + ξ)) = planeFourierSeries a b x)
    (hshear : ∀ x, reducedShear (L x) (V x) (V (x + ξ)) = realFourierSeries S x)
    (hres : ∀ x, triangularResidual (curveDefect F K ξ x) (V (x + ξ)) (realFourierSeries S x)
      (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ)) = (0, m))
    (hrem : ∀ x, mapTaylorRemainder F (L x) (K x)
      (tangentFrame (V x) (planeFourierSeries u v x)) = planeFourierSeries r₁ r₂ x) :
    ∃ p q : ℤ → ℂ, WeightedFourierSummable s p ∧ WeightedFourierSummable s q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      (∀ x, planeFourierSeries p q x =
        curveDefect F (fun t => K t + tangentFrame (V t) (planeFourierSeries u v t)) ξ x) ∧
      max (fourierNorm s p) (fourierNorm s q) ≤
        analyticFrameBound s c wa wb *
          ((3 + 2 * fourierNorm s S) * max (fourierNorm s a) (fourierNorm s b) *
            max (fourierNorm s u) (fourierNorm s v) + |m|) +
          max (fourierNorm s r₁) (fourierNorm s r₂) := by
  obtain ⟨he₁, he₂, he₁r, he₂r, hen⟩ :=
    reducibilityErrorCoeff_properties hs hS ha hb hu hv hSr har hbr hur hvr hsmall
  let e₁ := reducibilityFirstCoeff a u
  let e₂ := fun k => reducibilitySecondCoeff S a b u v k + constantFourierCoeff m k
  have hm := weightedFourierSummable_constant s (m : ℂ)
  have hmr := realFourierCoefficients_constant m
  have he₂' : WeightedFourierSummable s e₂ := weightedFourierSummable_add he₂ hm
  have he₂r' : RealFourierCoefficients e₂ := realFourierCoefficients_add he₂r hmr
  obtain ⟨hp, hq, hpr, hqr, _, _, hframe⟩ :=
    frameCoeff_properties hs hc hwa hwb he₁ he₂' hwar hwbr he₁r he₂r' hden
  have hnframe := frameCoeff_norm_max hs hc hwa hwb he₁ he₂' hwar hwbr he₁r he₂r' hden
  let B := (3 + 2 * fourierNorm s S) * max (fourierNorm s a) (fourierNorm s b) *
    max (fourierNorm s u) (fourierNorm s v)
  have hen₁ : fourierNorm s e₁ ≤ B := (le_max_left _ _).trans hen
  have hen₂ : fourierNorm s (reducibilitySecondCoeff S a b u v) ≤ B :=
    (le_max_right _ _).trans hen
  have hen' : max (fourierNorm s e₁) (fourierNorm s e₂) ≤ B + |m| := by
    apply max_le
    · exact hen₁.trans (le_add_of_nonneg_right (abs_nonneg m))
    · have h := fourierNorm_add he₂ hm
      rw [fourierNorm_constant] at h
      apply h.trans
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (add_le_add hen₂ (le_refl ‖(m : ℂ)‖))
  have hG : 0 ≤ analyticFrameBound s c wa wb := by
    have hn : 0 ≤ max (fourierNorm s wa) (fourierNorm s wb) :=
      (fourierNorm_nonneg _ _).trans (le_max_left _ _)
    have hd : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c wa wb))⁻¹ :=
      inv_nonneg.mpr (sub_pos.mpr hden).le
    unfold analyticFrameBound
    positivity
  have hnorm := hnframe.trans (mul_le_mul_of_nonneg_left hen' hG)
  let p := fun k => frameFirstCoeff c wa wb e₁ e₂ k + r₁ k
  let q := fun k => frameSecondCoeff c wa wb e₁ e₂ k + r₂ k
  refine ⟨p, q, weightedFourierSummable_add hp hr₁, weightedFourierSummable_add hq hr₂,
    realFourierCoefficients_add hpr hr₁r, realFourierCoefficients_add hqr hr₂r, ?_, ?_⟩
  · intro x
    have heval := reducibilityErrorCoeff_represents hs hS ha hb hu hv hSr har hbr hur hvr hsmall
      harea himm (fun t => himm (t + ξ)) hderror hshear x
    have hsum : planeFourierSeries e₁ e₂ x =
        planeFourierSeries (reducibilityFirstCoeff a u) (reducibilitySecondCoeff S a b u v) x + (0, m) := by
      apply Prod.ext
      · simp [planeFourierSeries, e₁]
      · change realFourierSeries e₂ x = realFourierSeries (reducibilitySecondCoeff S a b u v) x + m
        rw [show e₂ = (fun k => reducibilitySecondCoeff S a b u v k + constantFourierCoeff m k) from rfl,
          realFourierSeries_add hs he₂ hm, realFourierSeries_constant]
        rfl
    change planeFourierSeries (fun k => frameFirstCoeff c wa wb e₁ e₂ k + r₁ k)
      (fun k => frameSecondCoeff c wa wb e₁ e₂ k + r₂ k) x = _
    rw [planeFourierSeries_add hs hp hq hr₁ hr₂, hframe x, hsum, heval]
    symm
    change F (K x + tangentFrame (V x) (planeFourierSeries u v x)) -
      (K (x + ξ) + tangentFrame (V (x + ξ)) (planeFourierSeries u v (x + ξ))) = _
    rw [newton_correction_identity F (L x) (K x) (K (x + ξ)) (V x) (V (x + ξ))
      (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ)) (realFourierSeries S x) (himm (x + ξ))]
    change tangentFrame (V (x + ξ))
      ((reducedDerivative (L x) (V x) (V (x + ξ)) - shearLinear (realFourierSeries S x))
        (planeFourierSeries u v x) +
        triangularResidual (curveDefect F K ξ x) (V (x + ξ)) (realFourierSeries S x)
          (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ))) + _ = _
    rw [hres, hrem, hshift x]
  · apply max_le
    · exact (fourierNorm_add hp hr₁).trans (add_le_add ((le_max_left _ _).trans hnorm)
        (le_max_left _ _))
    · exact (fourierNorm_add hq hr₂).trans (add_le_add ((le_max_right _ _).trans hnorm)
        (le_max_right _ _))

end HYM034.Foundation.Construction
