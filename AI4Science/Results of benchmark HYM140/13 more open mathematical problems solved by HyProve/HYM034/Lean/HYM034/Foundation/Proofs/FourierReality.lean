module

public import HYM034.Foundation.Proofs.FourierUniqueness
public import HYM034.Foundation.Proofs.RealRotationCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def fourierConjugate (a : ℤ → ℂ) (k : ℤ) : ℂ := star (a (-k))

theorem weightedFourierSummable_conjugate {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) :
    WeightedFourierSummable s (fourierConjugate a) := by
  have h := ha.comp_injective (Equiv.neg ℤ).injective
  change Summable (fun k : ℤ => ‖star (a (-k))‖ * Real.exp (s * (k.natAbs : ℝ)))
  simpa [fourierWeight, Function.comp_def] using! h

theorem fourierSeries_conjugate (a : ℤ → ℂ) (x : ℝ) :
    fourierSeries (fourierConjugate a) x = star (fourierSeries a x) := by
  unfold fourierSeries fourierConjugate
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => star (a (-k)) * unitRotation (k * x))]
  rw [tsum_star]
  apply tsum_congr
  intro k
  simp [star_mul, star_unitRotation, mul_comm]

/-- Reality can be checked on the actual periodic function, and then
transferred back to its unique absolutely summable coefficients. -/
theorem realFourierCoefficients_iff {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) :
    RealFourierCoefficients a ↔ ∀ x : ℝ, star (fourierSeries a x) = fourierSeries a x := by
  refine ⟨fun hr => fourierSeries_real hr, ?_⟩
  intro hr
  have he : fourierConjugate a = a := fourierSeries_injective hs
    (weightedFourierSummable_conjugate ha) ha (fun x => (fourierSeries_conjugate a x).trans (hr x))
  intro k
  have hk := congrFun he (-k)
  simpa [fourierConjugate] using hk.symm

theorem realFourierCoefficients_add {a b : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (hb : RealFourierCoefficients b) :
    RealFourierCoefficients (fun k => a k + b k) := by
  intro k
  simp only [ha k, hb k, star_add]

theorem realFourierCoefficients_constant (c : ℝ) :
    RealFourierCoefficients (constantFourierCoeff c) := by
  intro k
  by_cases hk : k = 0
  · simp [constantFourierCoeff, hk]
  · simp [constantFourierCoeff, hk]

theorem realFourierCoefficients_const_mul {a : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (c : ℝ) :
    RealFourierCoefficients (fun k => (c : ℂ) * a k) := by
  intro k
  simp [ha k]

theorem realFourierCoefficients_convolution {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b) :
    RealFourierCoefficients (fourierConvolution a b) := by
  apply (realFourierCoefficients_iff hs (weightedFourierSummable_convolution hs ha hb)).mpr
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  have he := complexFourierSeries_convolution ha hb hx
  simp only [complexFourierSeries_real] at he
  rw [he, star_mul, fourierSeries_real har, fourierSeries_real hbr]
  exact mul_comm _ _

end HYM034.Foundation.Construction
