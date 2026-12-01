module

public import HYM034.Foundation.Proofs.RationalMapFourier
public import HYM034.Foundation.Proofs.RationalDerivative

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem rationalTDerivative_preservesArea (x : Plane) :
    PreservesAreaForm (rationalTDerivative x) := by
  intro v w
  simp [areaForm, rationalTDerivative, rationalQDerivative, fstL, sndL, wL]
  ring

/-- The Fourier domain bounds imply that the displayed rational derivative
is the actual derivative at every real point of the curve. -/
theorem rational_derivative_on_curve {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1) (x : ℝ) :
    HasFDerivAt localT (rationalTDerivative (planeFourierSeries a b x)) (planeFourierSeries a b x) := by
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have hWr : RealFourierCoefficients (localWFourier a b) := realFourierCoefficients_sub hbr har
  have hIW := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hW hWr hw
  obtain ⟨_, _, hQ, hQr, _, hQval⟩ := localQFourier_properties hs ha hb har hbr hw
  have hIQ := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hQ hQr hq
  apply hasFDerivAt_rationalT
  · have hh := hIW.2.2.2.2 x
    change 1 + realFourierSeries (fun k => b k - a k) x ≠ 0 at hh
    rw [realFourierSeries_sub hs hb ha] at hh
    exact hh
  · simpa only [hQval x] using hIQ.2.2.2.2 x

end HYM034.Foundation.Construction
