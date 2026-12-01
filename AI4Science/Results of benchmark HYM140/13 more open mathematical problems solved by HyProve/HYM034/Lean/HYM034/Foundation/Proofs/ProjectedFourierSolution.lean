module

public import HYM034.Foundation.Proofs.ProjectedDerivatives
public import HYM034.Foundation.Proofs.TriangularReality
public import HYM034.Foundation.Proofs.SolverLinearBound

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem projected_fourier_solution {ξ C s δ L τ : ℝ} {k : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hτ : 0 < τ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b)
    (hSL : fourierNorm (s + 2 * δ) S ≤ L) (hmean : τ ≤ ‖S 0‖) :
    let u := triangularU ξ S a (zeroMeanCoeff b)
    let v := triangularV ξ S a (zeroMeanCoeff b)
    WeightedFourierSummable s u ∧ WeightedFourierSummable s v ∧
      RealFourierCoefficients u ∧ RealFourierCoefficients v ∧
      max (fourierNorm s u) (fourierNorm s v) ≤ solverOperatorBound C δ k L τ *
        (fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) b) ∧
      (∀ x, planeFourierSeries a b x + shearLinear (realFourierSeries S x) (planeFourierSeries u v x) -
        planeFourierSeries u v (x + ξ) = (0, (b 0).re)) := by
  obtain ⟨hu, hv, _, huN, hvN⟩ := triangular_coefficient_bounds hC hB hk hs.le hδ hS ha
    (weightedFourierSummable_zeroMean hb)
  have hvs := weightedFourierSummable_mono (show s ≤ s + δ by linarith) hv
  obtain ⟨hur, hvr⟩ := triangular_coefficients_real hC hB hk hs.le hδ
    (weightedFourierSummable_mono (show s + δ ≤ s + 2 * δ by linarith) hS)
    (weightedFourierSummable_mono (show s + δ ≤ s + 2 * δ by linarith)
      (weightedFourierSummable_zeroMean hb)) hSr har (realFourierCoefficients_zeroMean hbr)
  have hN : max (fourierNorm s (triangularU ξ S a (zeroMeanCoeff b)))
      (fourierNorm s (triangularV ξ S a (zeroMeanCoeff b))) ≤ projectedSolverBound C s δ k S a b :=
    max_le_max huN ((fourierNorm_mono (show s ≤ s + δ by linarith) hv).trans hvN)
  have hS0 : S 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hτ hmean)
  refine ⟨hu, hvs, hur, hvr, hN.trans (projectedSolverBound_linear hC hδ hτ hSL hmean hb), ?_⟩
  exact (projectedCorrection_properties hC hB hk hs hδ hS ha hb hSr hS0).2.2.1

end HYM034.Foundation.Construction
