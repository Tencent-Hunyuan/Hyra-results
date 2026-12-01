module

public import HYM034.Foundation.Proofs.RationalLinearBound
public import HYM034.Foundation.Proofs.RealFourierUniqueness

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

/-- The Fourier formulas for the derivative are genuinely linear in the
input field; this follows from their identification with the actual derivative. -/
theorem rational_linear_sub {s : ℝ} {a b h j u v : ℤ → ℂ}
    (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hhr : RealFourierCoefficients h) (hjr : RealFourierCoefficients j)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1) :
    (fun k => localTLinearFourier a b h j k - localTLinearFourier a b u v k) =
      localTLinearFourier a b (fun k => h k - u k) (fun k => j k - v k) ∧
    (fun k => localQLinearFourier a b h j k - localQLinearFourier a b u v k) =
      localQLinearFourier a b (fun k => h k - u k) (fun k => j k - v k) := by
  obtain ⟨ht₁, hq₁, ht₁r, hq₁r, he₁⟩ :=
    localTLinearFourier_properties hs ha hb hh hj har hbr hhr hjr hw hq
  obtain ⟨ht₂, hq₂, ht₂r, hq₂r, he₂⟩ :=
    localTLinearFourier_properties hs ha hb hu hv har hbr hur hvr hw hq
  obtain ⟨ht₃, hq₃, ht₃r, hq₃r, he₃⟩ := localTLinearFourier_properties hs ha hb
    (weightedFourierSummable_sub hh hu) (weightedFourierSummable_sub hj hv) har hbr
    (realFourierCoefficients_sub hhr hur) (realFourierCoefficients_sub hjr hvr) hw hq
  apply planeFourierSeries_injective hs (weightedFourierSummable_sub ht₁ ht₂)
    (weightedFourierSummable_sub hq₁ hq₂) ht₃ hq₃
    (realFourierCoefficients_sub ht₁r ht₂r) (realFourierCoefficients_sub hq₁r hq₂r) ht₃r hq₃r
  intro x
  rw [planeFourierSeries_sub hs ht₁ hq₁ ht₂ hq₂, he₁, he₂, he₃,
    planeFourierSeries_sub hs hh hj hu hv, map_sub]

theorem rational_linear_input_difference_bound {s : ℝ} {a b h j u v : ℤ → ℂ}
    (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hhr : RealFourierCoefficients h) (hjr : RealFourierCoefficients j)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier a b) ≤ 1 / 2) :
    max (fourierNorm s (fun k => localTLinearFourier a b h j k - localTLinearFourier a b u v k))
      (fourierNorm s (fun k => localQLinearFourier a b h j k - localQLinearFourier a b u v k)) ≤
        40 * max (fourierNorm s (fun k => h k - u k))
          (fourierNorm s (fun k => j k - v k)) := by
  obtain ⟨ht, hq'⟩ := rational_linear_sub hs ha hb hh hj hu hv har hbr hhr hjr hur hvr
    (by linarith) (by linarith)
  rw [ht, hq']
  exact rational_linear_bound hs ha hb (weightedFourierSummable_sub hh hu)
    (weightedFourierSummable_sub hj hv) har hbr hw hq

end HYM034.Foundation.Construction
