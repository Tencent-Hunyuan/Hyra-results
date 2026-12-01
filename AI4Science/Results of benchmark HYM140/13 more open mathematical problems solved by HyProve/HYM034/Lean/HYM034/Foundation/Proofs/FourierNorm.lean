module

public import HYM034.Foundation.Proofs.FourierOperations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Absolute Fourier norm with exponential strip weight. Its estimates are
used only with explicit summability hypotheses. -/
def fourierNorm (s : ℝ) (a : ℤ → ℂ) : ℝ := ∑' k, fourierWeight s a k

theorem fourierNorm_nonneg (s : ℝ) (a : ℤ → ℂ) : 0 ≤ fourierNorm s a :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem fourierNorm_mono {s t : ℝ} {a : ℤ → ℂ} (hst : s ≤ t)
    (ha : WeightedFourierSummable t a) : fourierNorm s a ≤ fourierNorm t a := by
  apply (weightedFourierSummable_mono hst ha).tsum_le_tsum _ ha
  intro k
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))) (norm_nonneg _)

theorem fourierNorm_add {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierNorm s (fun k => a k + b k) ≤ fourierNorm s a + fourierNorm s b := by
  calc
    _ ≤ ∑' k, (fourierWeight s a k + fourierWeight s b k) := by
      apply (weightedFourierSummable_add ha hb).tsum_le_tsum _ (ha.add hb)
      intro k
      simpa only [fourierWeight, add_mul] using mul_le_mul_of_nonneg_right
        (norm_add_le (a k) (b k)) (Real.exp_pos (s * k.natAbs)).le
    _ = _ := ha.tsum_add hb

theorem fourierNorm_const_mul (s : ℝ) (a : ℤ → ℂ) (c : ℂ) :
    fourierNorm s (fun k => c * a k) = ‖c‖ * fourierNorm s a := by
  simp only [fourierNorm, fourierWeight, norm_mul, mul_assoc, tsum_mul_left]

theorem fourierNorm_constant (s : ℝ) (c : ℂ) :
    fourierNorm s (constantFourierCoeff c) = ‖c‖ := by
  unfold fourierNorm
  rw [tsum_eq_single (0 : ℤ) (fun k hk => by simp [fourierWeight, constantFourierCoeff, hk])]
  simp [fourierWeight, constantFourierCoeff]

theorem fourierNorm_coeff_zero {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) : ‖a 0‖ ≤ fourierNorm s a := by
  have h := ha.le_tsum (0 : ℤ) (fun k _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  simpa [fourierWeight, fourierNorm] using h

theorem fourierNorm_convolution {s : ℝ} {a b : ℤ → ℂ} (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierNorm s (fourierConvolution a b) ≤ fourierNorm s a * fourierNorm s b :=
  fourierConvolution_weight_bound hs ha hb

theorem fourierNorm_cohomology {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    fourierNorm s (rotationCohomologyCoeff ξ a) ≤ cohomologyBound C δ K *
      fourierNorm (s + δ) a := weightedFourierSum_cohomology_bound hC hB hK hδ ha

end HYM034.Foundation.Construction
