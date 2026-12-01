module

public import HYM034.Foundation.Proofs.FourierAlgebra

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem fourierCharacter_add_index (k l : ℤ) (z : ℂ) :
    fourierCharacter (k + l) z = fourierCharacter k z * fourierCharacter l z := by
  unfold fourierCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiplication of the analytic functions agrees with convolution of their
coefficients. Absolute convergence justifies both rearrangements. -/
theorem complexFourierSeries_convolution {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    complexFourierSeries (fourierConvolution a b) z =
      complexFourierSeries a z * complexFourierSeries b z := by
  have ha' := weightedFourierSummable_complex_summable ha hz
  have hb' := weightedFourierSummable_complex_summable hb hz
  have hp : Summable (fun p : ℤ × ℤ =>
      (a p.1 * fourierCharacter p.1 z) * (b p.2 * fourierCharacter p.2 z)) :=
    summable_mul_of_summable_norm ha'.norm hb'.norm
  have hp' : Summable (fun p : ℤ × ℤ =>
      (a p.2 * fourierCharacter p.2 z) * (b (p.1 - p.2) * fourierCharacter (p.1 - p.2) z)) := by
    simpa only [convolutionIndex, Function.comp_def] using!
      hp.comp_injective convolutionIndex.injective
  symm
  calc
    _ = ∑' p : ℤ × ℤ,
        (a p.1 * fourierCharacter p.1 z) * (b p.2 * fourierCharacter p.2 z) :=
      tsum_mul_tsum_of_summable_norm ha'.norm hb'.norm
    _ = ∑' p : ℤ × ℤ,
        (a p.2 * fourierCharacter p.2 z) * (b (p.1 - p.2) * fourierCharacter (p.1 - p.2) z) := by
      symm
      simpa only [convolutionIndex] using! convolutionIndex.tsum_eq
        (fun p : ℤ × ℤ => (a p.1 * fourierCharacter p.1 z) * (b p.2 * fourierCharacter p.2 z))
    _ = ∑' n : ℤ, ∑' k : ℤ,
        (a k * fourierCharacter k z) * (b (n - k) * fourierCharacter (n - k) z) := hp'.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro n
      change _ = (∑' k : ℤ, a k * b (n - k)) * fourierCharacter n z
      rw [← tsum_mul_right]
      apply tsum_congr
      intro k
      have he : fourierCharacter k z * fourierCharacter (n - k) z = fourierCharacter n z := by
        rw [← fourierCharacter_add_index]
        congr 1
        omega
      calc
        _ = (a k * b (n - k)) * (fourierCharacter k z * fourierCharacter (n - k) z) := by ring
        _ = _ := by rw [he]

end HYM034.Foundation.Construction
