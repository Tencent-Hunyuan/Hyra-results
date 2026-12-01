module

public import HYM034.Foundation.Proofs.FourierMean

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HYM034.Foundation.Construction

theorem fourierSeries_shift_index (a : ℤ → ℂ) (m : ℤ) (x : ℝ) :
    fourierSeries (fun k => a (k + m)) x =
      fourierSeries a x * unitRotation (-(m : ℝ) * x) := by
  unfold fourierSeries
  rw [← tsum_mul_right]
  rw [← (Equiv.addRight m).tsum_eq (fun k => a k * unitRotation (k * x) *
    unitRotation (-(m : ℝ) * x))]
  apply tsum_congr
  intro k
  change a (k + m) * unitRotation (k * x) =
    a (k + m) * unitRotation (((k + m : ℤ) : ℝ) * x) * unitRotation (-(m : ℝ) * x)
  rw [mul_assoc, ← unitRotation_add]
  congr 2
  push_cast
  ring

/-- Each coefficient is recovered from the actual periodic function. This
prevents identities of analytic functions from losing their coefficient-level meaning. -/
theorem integral_fourierSeries_coefficient {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, fourierSeries a x * unitRotation (-(m : ℝ) * x)) = a m := by
  have hshift : WeightedFourierSummable 0 (fun k => a (k + m)) := by
    have h := (ha.norm hs).comp_injective (add_right_injective m)
    change Summable (fun k : ℤ => ‖a (k + m)‖ * Real.exp (0 * (k.natAbs : ℝ)))
    simpa [Function.comp_def, add_comm] using! h
  simp_rw [← fourierSeries_shift_index]
  simpa using integral_fourierSeries (le_refl (0 : ℝ)) hshift

theorem fourierSeries_injective {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (he : ∀ x : ℝ, fourierSeries a x = fourierSeries b x) : a = b := by
  funext m
  rw [← integral_fourierSeries_coefficient hs ha m, ← integral_fourierSeries_coefficient hs hb m]
  congr 1
  funext x
  rw [he x]

theorem complexFourierSeries_injective {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (he : ∀ x : ℝ, complexFourierSeries a x = complexFourierSeries b x) : a = b := by
  exact fourierSeries_injective hs ha hb (fun x => by simpa only [complexFourierSeries_real] using he x)

theorem fourierConvolution_comm {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierConvolution a b = fourierConvolution b a := by
  apply complexFourierSeries_injective hs (weightedFourierSummable_convolution hs ha hb)
    (weightedFourierSummable_convolution hs hb ha)
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  rw [complexFourierSeries_convolution ha hb hx, complexFourierSeries_convolution hb ha hx, mul_comm]

theorem fourierConvolution_assoc {s : ℝ} {a b c : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) :
    fourierConvolution (fourierConvolution a b) c =
      fourierConvolution a (fourierConvolution b c) := by
  have hab := weightedFourierSummable_convolution hs ha hb
  have hbc := weightedFourierSummable_convolution hs hb hc
  apply complexFourierSeries_injective hs (weightedFourierSummable_convolution hs hab hc)
    (weightedFourierSummable_convolution hs ha hbc)
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  rw [complexFourierSeries_convolution hab hc hx, complexFourierSeries_convolution ha hbc hx,
    complexFourierSeries_convolution ha hb hx, complexFourierSeries_convolution hb hc hx, mul_assoc]

theorem fourierConvolution_one {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) :
    fourierConvolution (constantFourierCoeff 1) a = a := by
  have hc := weightedFourierSummable_constant s (1 : ℂ)
  apply complexFourierSeries_injective hs (weightedFourierSummable_convolution hs hc ha) ha
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  rw [complexFourierSeries_convolution hc ha hx, complexFourierSeries_constant, one_mul]

end HYM034.Foundation.Construction
