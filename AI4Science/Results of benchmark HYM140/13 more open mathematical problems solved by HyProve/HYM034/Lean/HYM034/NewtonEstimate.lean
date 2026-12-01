module

public import HYM034.FrameEstimates

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
namespace HYM034.KAM

/-- Quadratic Newton error for the actual analytic map on its neighborhood. -/
theorem newton_estimate {F : Plane → Plane} {R M ξ s c m : ℝ} (model : MapBounds F R M)
    {S a b u v ka kb va vb wa wb : ℤ → ℂ}
    (hs : 0 < s) (hc : 0 < c)
    (hS : WeightedFourierSummable s S) (ha : WeightedFourierSummable s a)
    (hb : WeightedFourierSummable s b) (hu : WeightedFourierSummable s u)
    (hv : WeightedFourierSummable s v) (hka : WeightedFourierSummable s ka)
    (hkb : WeightedFourierSummable s kb) (hva : WeightedFourierSummable s va)
    (hvb : WeightedFourierSummable s vb) (hwa : WeightedFourierSummable s wa)
    (hwb : WeightedFourierSummable s wb)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) (hur : RealFourierCoefficients u)
    (hvr : RealFourierCoefficients v) (hkar : RealFourierCoefficients ka)
    (hkbr : RealFourierCoefficients kb) (hvar : RealFourierCoefficients va)
    (hvbr : RealFourierCoefficients vb) (hwar : RealFourierCoefficients wa)
    (hwbr : RealFourierCoefficients wb)
    (hsmall : fourierNorm s a ≤ 1 / 2)
    (hdenV : fourierNorm s (tangentSquareRemainder c va vb) < c)
    (hdenW : fourierNorm s (tangentSquareRemainder c wa wb) < c)
    (hK : max (fourierNorm s ka) (fourierNorm s kb) ≤ R)
    (hY : CurveBound s (fun t => planeFourierSeries ka kb t +
      tangentFrame (planeFourierSeries va vb t) (planeFourierSeries u v t)) R)
    (hshift : ∀ x, planeFourierSeries va vb (x + ξ) = planeFourierSeries wa wb x)
    (hderror : ∀ x, reducedError (fderiv ℝ F (planeFourierSeries ka kb x))
      (planeFourierSeries va vb x) (planeFourierSeries va vb (x + ξ)) = planeFourierSeries a b x)
    (hshear : ∀ x, reducedShear (fderiv ℝ F (planeFourierSeries ka kb x))
      (planeFourierSeries va vb x) (planeFourierSeries va vb (x + ξ)) = realFourierSeries S x)
    (hres : ∀ x, triangularResidual (curveDefect F (planeFourierSeries ka kb) ξ x)
      (planeFourierSeries va vb (x + ξ)) (realFourierSeries S x)
      (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ)) = (0, m)) :
    ∃ e₁ e₂ : ℤ → ℂ, WeightedFourierSummable s e₁ ∧ WeightedFourierSummable s e₂ ∧
      RealFourierCoefficients e₁ ∧ RealFourierCoefficients e₂ ∧
      (∀ x, planeFourierSeries e₁ e₂ x = curveDefect F
        (fun t => planeFourierSeries ka kb t +
          tangentFrame (planeFourierSeries va vb t) (planeFourierSeries u v t)) ξ x) ∧
      max (fourierNorm s e₁) (fourierNorm s e₂) ≤
        analyticFrameBound s c wa wb *
          ((3 + 2 * fourierNorm s S) * max (fourierNorm s a) (fourierNorm s b) *
            max (fourierNorm s u) (fourierNorm s v) + |m|) +
          4*M * (analyticFrameBound s c va vb * max (fourierNorm s u) (fourierNorm s v)) ^ 2 := by
  let p := frameFirstCoeff c va vb u v
  let q := frameSecondCoeff c va vb u v
  obtain ⟨hp, hq, hpr, hqr, _, _, hphys⟩ :=
    frameCoeff_properties hs.le hc hva hvb hu hv hvar hvbr hur hvr hdenV
  let X := planeFourierSeries ka kb
  let V := fun t => tangentFrame (planeFourierSeries va vb t) (planeFourierSeries u v t)
  let Y := fun t => X t + V t
  let D := analyticFrameBound s c va vb * max (fourierNorm s u) (fourierNorm s v)
  have hpq := frameCoeff_norm_max hs.le hc hva hvb hu hv hvar hvbr hur hvr hdenV
  have hD : 0 ≤ D := (fourierNorm_nonneg _ _).trans ((le_max_left _ _).trans hpq)
  have hX : CurveBound s X R := curve_bound_of_coeffs hka hkb hkar hkbr hK
  have hdiff : CurveBound s (fun t => Y t-X t) D := by
    have hh := curve_bound_of_coeffs hp hq hpr hqr hpq
    rw [funext hphys] at hh
    simpa only [Y,add_sub_cancel_left] using hh
  obtain ⟨r₁,r₂,hr₁,hr₂,hr₁r,hr₂r,hrep,hR⟩ :=
    curve_coeffs_of_bound (model.remainder hs hD hX hY hdiff)
  have himm := (tangentSquareInverse_properties hs.le hc hva hvb hvar hvbr hdenV).2.2.2.2
  have hrem (t : ℝ) : mapTaylorRemainder F (fderiv ℝ F (X t)) (X t) (V t) =
      planeFourierSeries r₁ r₂ t := by
    simpa only [Y,X,V,add_sub_cancel_left,mapTaylorRemainder] using (hrep t).symm
  obtain ⟨e₁, e₂, he₁, he₂, he₁r, he₂r, hev, heb⟩ := analytic_newton_step hs.le hc
    hS ha hb hu hv hwa hwb hr₁ hr₂ hSr har hbr hur hvr hwar hwbr hr₁r hr₂r hsmall hdenW
    (fun x => (model.area _ (hX.norm_le hs.le x)).2) himm hshift hderror hshear hres hrem
  exact ⟨e₁, e₂, he₁, he₂, he₁r, he₂r, hev, heb.trans (add_le_add le_rfl hR)⟩

end HYM034.KAM
