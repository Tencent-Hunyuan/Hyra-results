module

public import HYM034.Foundation.Proofs.ApproximateCurveCloseness
public import HYM034.Foundation.Proofs.EllipseStripGap
public import HYM034.Foundation.Proofs.FourierTangentDifference

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

/-- A Fourier-norm lower bound for the actual tangent denominator, with
every perturbation term explicit. It does not replace an analytic inverse
condition by pointwise nonvanishing. -/
theorem initial_curve_tangent_gap {s r ξ C N g : ℝ} {d : RationalCurveData}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hd : d.Valid (s + 1) ξ)
    (hsize : max (fourierNorm (s + 1) d.a) (fourierNorm (s + 1) d.b) ≤ C * r)
    (hclose : max
      (fourierNorm s (fun k => d.va k - fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r) k))
      (fourierNorm s (fun k => d.vb k - fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r) k)) ≤ C * r^2)
    (hNd : fourierDerivativeBound 1 1 * C ≤ N)
    (hNl : fourierDerivativeBound 1 1 * (2 * ‖thetaEquiv.symm.toContinuousLinearMap‖ * Real.exp (s+1)) ≤ N)
    (hgap : g*r^2 ≤ ellipseTangentMean r -
      fourierNorm s (tangentSquareRemainder (ellipseTangentMean r)
        (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
        (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r))))
    (hsmall : 8*N*C*r ≤ g) :
    max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N*r ∧
      (g/2)*r^2 ≤ ellipseTangentMean r -
        fourierNorm s (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb) := by
  have hD : 0 ≤ fourierDerivativeBound 1 1 := by dsimp [fourierDerivativeBound]; positivity
  obtain ⟨hda, hdb⟩ := hd.derivative_coeff hs
  have hdata : max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N*r := by
    rw [hda, hdb]
    exact (fourier_derivative_norm_max (by norm_num : (0 : ℝ) < 1) hd.ha hd.hb 1).trans
      ((mul_le_mul_of_nonneg_left hsize hD).trans (by nlinarith [mul_le_mul_of_nonneg_right hNd hr]))
  obtain ⟨hla, hlb⟩ := weightedFourierSummable_linearCircle thetaEquiv.symm (s+1) r
  have hla' := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hla
  have hlb' := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hlb
  have hlin : max
      (fourierNorm s (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r)))
      (fourierNorm s (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r))) ≤ N*r := by
    have hh := fourierNorm_linearCircle_le thetaEquiv.symm.toContinuousLinearMap (s+1) r
    rw [abs_of_nonneg hr] at hh
    exact (fourier_derivative_norm_max (by norm_num : (0 : ℝ) < 1) hla hlb 1).trans
      ((mul_le_mul_of_nonneg_left hh hD).trans (by nlinarith [mul_le_mul_of_nonneg_right hNl hr]))
  have hds := hd.mono (show s ≤ s+1 by linarith)
  have hdiff := tangentSquare_difference_bound (c := ellipseTangentMean r) hs
    (mul_nonneg hN hr) (mul_nonneg hC (sq_nonneg r)) hla' hlb' hds.hva hds.hvb
    ((le_max_left _ _).trans hlin) ((le_max_right _ _).trans hlin)
    ((le_max_left _ _).trans hdata) ((le_max_right _ _).trans hdata)
    ((le_max_left _ _).trans hclose) ((le_max_right _ _).trans hclose)
  have hf := weightedFourierSummable_tangentSquareRemainder hs hla' hlb' (ellipseTangentMean r)
  have hg := weightedFourierSummable_tangentSquareRemainder hs hds.hva hds.hvb (ellipseTangentMean r)
  have ht := fourierNorm_add hf (weightedFourierSummable_sub hg hf)
  have heq : (fun k =>
      tangentSquareRemainder (ellipseTangentMean r)
        (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
        (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r)) k +
      (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb k -
       tangentSquareRemainder (ellipseTangentMean r)
        (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
        (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r)) k)) =
      tangentSquareRemainder (ellipseTangentMean r) d.va d.vb := by
    funext k
    ring
  rw [heq] at ht
  exact ⟨hdata, by nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]⟩

end HYM034.Foundation.Construction
