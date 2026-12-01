module

public import HYM034.Foundation.Proofs.TriangularData
public import HYM034.Foundation.Proofs.FourierNorm

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Explicit two-loss analytic estimates for the triangular solver. All norms
are absolute Fourier norms; no boundedness of a formal series is assumed. -/
theorem triangular_coefficient_bounds {ξ C s δ : ℝ} {K : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b) :
    let M := cohomologyBound C δ K
    let SN := fourierNorm (s + 2 * δ) S
    let A := fourierNorm (s + 2 * δ) a + SN * (M * fourierNorm (s + 2 * δ) b)
    WeightedFourierSummable s (triangularU ξ S a b) ∧
    WeightedFourierSummable (s + δ) (triangularV ξ S a b) ∧
    ‖triangularMean ξ S a b‖ ≤ A / ‖S 0‖ ∧
    fourierNorm s (triangularU ξ S a b) ≤ M * (A + (A / ‖S 0‖) * SN) ∧
    fourierNorm (s + δ) (triangularV ξ S a b) ≤
      M * fourierNorm (s + 2 * δ) b + A / ‖S 0‖ := by
  dsimp only
  have hsplit : (s + δ) + δ = s + 2 * δ := by ring
  have hb' : WeightedFourierSummable ((s + δ) + δ) b := by rwa [hsplit]
  have hm : 0 ≤ cohomologyBound C δ K := by unfold cohomologyBound; positivity
  have hv₀ := weightedFourierSummable_cohomology hC hB hK hδ hb'
  have hS' := weightedFourierSummable_mono (show s + δ ≤ s + 2 * δ by linarith) hS
  have ha' := weightedFourierSummable_mono (show s + δ ≤ s + 2 * δ by linarith) ha
  have hc := weightedFourierSummable_convolution (by linarith : 0 ≤ s + δ) hS' hv₀
  have hd₀ : WeightedFourierSummable (s + δ) (triangularPreliminary ξ S a b) :=
    weightedFourierSummable_add ha' hc
  have hβ := weightedFourierSummable_const_mul hS' (triangularMean ξ S a b)
  have hd : WeightedFourierSummable (s + δ) (triangularForcing ξ S a b) :=
    weightedFourierSummable_add hd₀ hβ
  have hu : WeightedFourierSummable s (triangularU ξ S a b) :=
    weightedFourierSummable_cohomology hC hB hK hδ hd
  have hv : WeightedFourierSummable (s + δ) (triangularV ξ S a b) :=
    weightedFourierSummable_add hv₀ (weightedFourierSummable_constant _ _)
  have hSbound := fourierNorm_mono (show s + δ ≤ s + 2 * δ by linarith) hS
  have habound := fourierNorm_mono (show s + δ ≤ s + 2 * δ by linarith) ha
  have hvbound : fourierNorm (s + δ) (rotationCohomologyCoeff ξ b) ≤
      cohomologyBound C δ K * fourierNorm (s + 2 * δ) b := by
    simpa only [hsplit] using fourierNorm_cohomology hC hB hK hδ hb'
  have hcbound := (fourierNorm_convolution (by linarith : 0 ≤ s + δ) hS' hv₀).trans
    (mul_le_mul hSbound hvbound (fourierNorm_nonneg _ _) (fourierNorm_nonneg _ _))
  have hdbound := (fourierNorm_add ha' hc).trans (add_le_add habound hcbound)
  have hmean : ‖triangularMean ξ S a b‖ ≤
      (fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) S *
        (cohomologyBound C δ K * fourierNorm (s + 2 * δ) b)) / ‖S 0‖ := by
    unfold triangularMean
    rw [norm_div, norm_neg]
    exact div_le_div_of_nonneg_right ((fourierNorm_coeff_zero hd₀).trans hdbound) (norm_nonneg _)
  have hforcing := fourierNorm_add hd₀ hβ
  rw [fourierNorm_const_mul] at hforcing
  have hforcing' := hforcing.trans (add_le_add hdbound
    (mul_le_mul hmean hSbound (fourierNorm_nonneg _ _) (by
      exact div_nonneg (add_nonneg (fourierNorm_nonneg _ _)
        (mul_nonneg (fourierNorm_nonneg _ _) (mul_nonneg hm (fourierNorm_nonneg _ _))))
        (norm_nonneg _))))
  refine ⟨hu, hv, hmean, ?_, ?_⟩
  · exact (fourierNorm_cohomology hC hB hK hδ hd).trans
      (mul_le_mul_of_nonneg_left hforcing' hm)
  · have hvsum := fourierNorm_add hv₀ (weightedFourierSummable_constant (s + δ) (triangularMean ξ S a b))
    rw [fourierNorm_constant] at hvsum
    exact hvsum.trans (add_le_add hvbound hmean)

end HYM034.Foundation.Construction
