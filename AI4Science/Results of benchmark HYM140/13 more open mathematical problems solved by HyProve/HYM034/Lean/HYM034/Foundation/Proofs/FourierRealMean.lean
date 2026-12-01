module

public import HYM034.Foundation.Proofs.FourierMean
public import HYM034.Foundation.Proofs.RealTriangularCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem continuous_fourierSeries {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) :
    Continuous (fourierSeries a) := by
  have hc : Continuous (fun x : ℝ => complexFourierSeries a (x : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((differentiableOn_complexFourierSeries ha).continuousOn.continuousAt
      ((isOpen_fourierStrip s).mem_nhds (real_mem_fourierStrip hs x))).comp
      Complex.continuous_ofReal.continuousAt
  simpa only [complexFourierSeries_real] using hc

/-- The real zeroth coefficient is the actual real mean, not a separately
postulated value of the normal obstruction. -/
theorem integral_realFourierSeries {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) :
    (∫ x in (0 : ℝ)..1, realFourierSeries a x) = (a 0).re := by
  have hi := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume)
    ((continuous_fourierSeries hs ha).intervalIntegrable 0 1)
  simpa only [realFourierSeries, integral_fourierSeries hs.le ha] using! hi

end HYM034.Foundation.Construction
