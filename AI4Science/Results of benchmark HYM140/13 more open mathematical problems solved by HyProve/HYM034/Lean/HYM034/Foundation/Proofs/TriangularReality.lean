module

public import HYM034.Foundation.Proofs.FourierReality
public import HYM034.Foundation.Proofs.TriangularData
public import HYM034.Foundation.Proofs.FourierZeroMean

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem realFourierCoefficients_complex_mul {a : ℤ → ℂ} {c : ℂ}
    (ha : RealFourierCoefficients a) (hc : star c = c) :
    RealFourierCoefficients (fun k => c * a k) := by
  intro k
  change c * a (-k) = star (c * a k)
  rw [ha k, star_mul, hc]
  exact mul_comm _ _

theorem realFourierCoefficients_complex_constant {c : ℂ} (hc : star c = c) :
    RealFourierCoefficients (constantFourierCoeff c) := by
  intro k
  by_cases hk : k = 0
  · simp [constantFourierCoeff, hk, hc]
  · simp [constantFourierCoeff, hk]

/-- Reality of all coefficients in the explicit triangular solver. This
justifies using its coefficients, rather than only taking a real trace. -/
theorem triangular_coefficients_real {ξ C s δ : ℝ} {k : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + δ) S)
    (hb : WeightedFourierSummable (s + δ) b)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) :
    RealFourierCoefficients (triangularU ξ S a b) ∧
      RealFourierCoefficients (triangularV ξ S a b) := by
  have hbs : WeightedFourierSummable s (rotationCohomologyCoeff ξ b) :=
    weightedFourierSummable_cohomology hC hB hk hδ hb
  have hSs := weightedFourierSummable_mono (by linarith : s ≤ s + δ) hS
  have hbc := realFourierCoefficients_cohomology hbr ξ
  have hpre : RealFourierCoefficients (triangularPreliminary ξ S a b) :=
    realFourierCoefficients_add har (realFourierCoefficients_convolution hs hSs hbs hSr hbc)
  have hp0 : star (triangularPreliminary ξ S a b 0) = triangularPreliminary ξ S a b 0 := by
    simpa using (hpre 0).symm
  have hS0 : star (S 0) = S 0 := by simpa using (hSr 0).symm
  have hm : star (triangularMean ξ S a b) = triangularMean ξ S a b := by
    simp only [triangularMean, star_div₀, star_neg, hp0, hS0]
  have hf : RealFourierCoefficients (triangularForcing ξ S a b) :=
    realFourierCoefficients_add hpre (realFourierCoefficients_complex_mul hSr hm)
  exact ⟨realFourierCoefficients_cohomology hf ξ,
    realFourierCoefficients_add hbc (realFourierCoefficients_complex_constant hm)⟩

end HYM034.Foundation.Construction
