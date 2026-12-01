module

public import HYM034.Foundation.Proofs.RationalDifference
public import HYM034.Foundation.Proofs.RationalDerivative
public import HYM034.Foundation.Proofs.CurveLinearization

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def localInvWTaylorFourier (a b c d : ℤ → ℂ) : ℤ → ℂ :=
  reciprocalTaylorRemainder 1 (localWFourier a b) (localWFourier c d)

def localQTaylorFourier (a b c d : ℤ → ℂ) (k : ℤ) : ℂ :=
  (1 / 2 : ℂ) * localInvWTaylorFourier a b c d k

def localInvQTaylorFourier (a b c d : ℤ → ℂ) : ℤ → ℂ :=
  reciprocalTaylorRemainder 1 (localQFourier a b) (localQFourier c d)

def localTTaylorFourier (a b c d : ℤ → ℂ) (k : ℤ) : ℂ :=
  -1 * localInvWTaylorFourier a b c d k + localInvQTaylorFourier a b c d k -
    fourierConvolution
      (fourierConvolution (localInvQFourier a b) (localInvQFourier a b))
      (localQTaylorFourier a b c d) k

/-- Both components of the nonlinear error represent the actual Taylor
remainder, with the derivative evaluated at the old curve. -/
theorem rational_taylor_represents {s : ℝ} {a b c d : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hcr : RealFourierCoefficients c) (hdr : RealFourierCoefficients d)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hz : fourierNorm s (localWFourier c d) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1)
    (hr : fourierNorm s (localQFourier c d) < 1) :
    WeightedFourierSummable s (localTTaylorFourier a b c d) ∧
      WeightedFourierSummable s (localQTaylorFourier a b c d) ∧
      RealFourierCoefficients (localTTaylorFourier a b c d) ∧
      RealFourierCoefficients (localQTaylorFourier a b c d) ∧
      (∀ t, planeFourierSeries (localTTaylorFourier a b c d) (localQTaylorFourier a b c d) t =
        mapTaylorRemainder localT (rationalTDerivative (planeFourierSeries a b t))
          (planeFourierSeries a b t) (planeFourierSeries c d t - planeFourierSeries a b t)) := by
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have hZ : WeightedFourierSummable s (localWFourier c d) := weightedFourierSummable_sub hd hc
  have hWr : RealFourierCoefficients (localWFourier a b) := realFourierCoefficients_sub hbr har
  have hZr : RealFourierCoefficients (localWFourier c d) := realFourierCoefficients_sub hdr hcr
  obtain ⟨_, _, hQ, hQr, _, hQval⟩ := localQFourier_properties hs ha hb har hbr hw
  obtain ⟨_, _, hR, hRr, _, hRval⟩ := localQFourier_properties hs hc hd hcr hdr hz
  have hA : WeightedFourierSummable s (localInvWTaylorFourier a b c d) :=
    (reciprocalTaylorRemainder_bound hs (by norm_num : (1 : ℂ) ≠ 0) hW hZ
      (by simpa using hw) (by simpa using hz)).1
  obtain ⟨hAr, hAval⟩ := real_unitInverse_taylor hs hW hZ hWr hZr hw hz
  change RealFourierCoefficients (localInvWTaylorFourier a b c d) at hAr
  change ∀ t, realFourierSeries (localInvWTaylorFourier a b c d) t = _ at hAval
  have hB : WeightedFourierSummable s (localInvQTaylorFourier a b c d) :=
    (reciprocalTaylorRemainder_bound hs (by norm_num : (1 : ℂ) ≠ 0) hQ hR
      (by simpa using hq) (by simpa using hr)).1
  obtain ⟨hBr, hBval⟩ := real_unitInverse_taylor hs hQ hR hQr hRr hq hr
  change RealFourierCoefficients (localInvQTaylorFourier a b c d) at hBr
  change ∀ t, realFourierSeries (localInvQTaylorFourier a b c d) t = _ at hBval
  have hI := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hQ hQr hq
  simp only [Complex.ofReal_one] at hI
  obtain ⟨hI, hIr, _, hIval, _⟩ := hI
  change WeightedFourierSummable s (localInvQFourier a b) at hI
  change RealFourierCoefficients (localInvQFourier a b) at hIr
  change ∀ t, realFourierSeries (localInvQFourier a b) t = _ at hIval
  have hH : WeightedFourierSummable s (localQTaylorFourier a b c d) :=
    weightedFourierSummable_const_mul hA (1 / 2)
  have hHr : RealFourierCoefficients (localQTaylorFourier a b c d) := by
    unfold localQTaylorFourier
    simpa using! realFourierCoefficients_const_mul hAr (1 / 2)
  have hII := weightedFourierSummable_convolution hs hI hI
  have hIIr := realFourierCoefficients_convolution hs hI hI hIr hIr
  have hIIH := weightedFourierSummable_convolution hs hII hH
  have hIIHr := realFourierCoefficients_convolution hs hII hH hIIr hHr
  have hnegAr : RealFourierCoefficients (fun k => -1 * localInvWTaylorFourier a b c d k) := by
    simpa using! realFourierCoefficients_const_mul hAr (-1)
  refine ⟨weightedFourierSummable_sub
    (weightedFourierSummable_add (weightedFourierSummable_const_mul hA (-1)) hB) hIIH,
    hH, realFourierCoefficients_sub (realFourierCoefficients_add hnegAr hBr) hIIHr, hHr, ?_⟩
  intro t
  have hWval : realFourierSeries (localWFourier a b) t =
      (planeFourierSeries a b t).2 - (planeFourierSeries a b t).1 :=
    realFourierSeries_sub hs hb ha t
  have hZval : realFourierSeries (localWFourier c d) t =
      (planeFourierSeries c d t).2 - (planeFourierSeries c d t).1 :=
    realFourierSeries_sub hs hd hc t
  have hHval : realFourierSeries (localQTaylorFourier a b c d) t =
      Q (planeFourierSeries c d t) - Q (planeFourierSeries a b t) -
        rationalQDerivative (planeFourierSeries a b t)
          (planeFourierSeries c d t - planeFourierSeries a b t) := by
    unfold localQTaylorFourier
    have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hh, realFourierSeries_real_mul, hAval t, hWval, hZval]
    simp [Q, rationalQDerivative, fstL, sndL, wL, inv_pow]
    ring
  apply Prod.ext
  · change realFourierSeries (localTTaylorFourier a b c d) t = _
    unfold localTTaylorFourier
    rw [realFourierSeries_sub hs
      (weightedFourierSummable_add (weightedFourierSummable_const_mul hA (-1)) hB) hIIH,
      realFourierSeries_add hs (weightedFourierSummable_const_mul hA (-1)) hB]
    have hn : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
    rw [hn, realFourierSeries_real_mul,
      realFourierSeries_convolution hs hII hH hIIr hHr,
      realFourierSeries_convolution hs hI hI hIr hIr,
      hIval t, hQval t, hAval t, hWval, hZval,
      hBval t, hQval t, hRval t, hHval]
    simp [mapTaylorRemainder, localT_formula, rationalTDerivative, fstL, sndL, wL, ← inv_pow]
    ring
  · change realFourierSeries (localQTaylorFourier a b c d) t = _
    rw [hHval]
    simp [mapTaylorRemainder, localT_formula, rationalTDerivative]

end HYM034.Foundation.Construction
