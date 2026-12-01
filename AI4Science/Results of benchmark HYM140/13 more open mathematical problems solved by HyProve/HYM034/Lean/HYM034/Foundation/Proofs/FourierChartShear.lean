module

public import HYM034.Foundation.Proofs.ChartCircleShear
public import HYM034.Foundation.Proofs.RationalIterationData

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem RationalCurveData.Valid.tangent_chart {d : RationalCurveData} {s ξ r : ℝ}
    {χ : Plane → Plane} (hd : d.Valid s ξ)
    (he : ∀ x, d.curve x = χ (circlePoint r x))
    (hχ : ∀ x, DifferentiableAt ℝ χ (circlePoint r x)) (x : ℝ) :
    planeFourierSeries d.va d.vb x = chartCircleTangent χ r x := by
  have hh := hd.derivative x
  have heq : d.curve = fun x => χ (circlePoint r x) := funext he
  rw [heq] at hh
  exact hh.unique (chartCircleTangent_hasDerivAt (hχ x))

theorem fourier_shear_eq_chart {d : RationalCurveData} {s ξ r c : ℝ} {χ : Plane → Plane}
    (hs : 0 < s) (hc : 0 < c) (hd : d.Valid s ξ)
    (he : ∀ x, d.curve x = χ (circlePoint r x))
    (hχ : ∀ x, DifferentiableAt ℝ χ (circlePoint r x))
    (hw : fourierNorm s (localWFourier d.a d.b) ≤ 1/2)
    (hq : fourierNorm s (localQFourier d.a d.b) ≤ 1/2)
    (hden : fourierNorm s (tangentSquareRemainder c d.va d.vb) < c) :
    ∀ x, realFourierSeries (rationalCurveShearCoeff ξ c d.a d.b d.va d.vb) x =
      chartCircleShear χ r ξ x := by
  obtain ⟨_,_,hv⟩ := rationalCurveShearCoeff_properties hs.le hc hd.ha hd.hb hd.hva hd.hvb
    hd.har hd.hbr hd.hvar hd.hvbr hw hq hden
  intro x
  rw [hv x, hd.tangent_chart he hχ x, hd.tangent_chart he hχ (x+ξ)]
  have ht := (rational_derivative_on_curve hs.le hd.ha hd.hb hd.har hd.hbr
    (lt_of_le_of_lt hw (by norm_num)) (lt_of_le_of_lt hq (by norm_num)) x).fderiv
  rw [← ht]
  change reducedShear (fderiv ℝ localT (d.curve x)) _ _ = _
  rw [he x]
  rfl

end HYM034.Foundation.Construction
