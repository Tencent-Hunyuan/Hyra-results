module

public import HYM034.Foundation.Proofs.RationalLinearInput
public import HYM034.Foundation.Proofs.RationalLinearDifference
public import HYM034.Foundation.Proofs.FourierTriangle

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem rational_linear_joint_difference_bound {s : ℝ} {a b c d h j u v : ℤ → ℂ}
    (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hcr : RealFourierCoefficients c) (hdr : RealFourierCoefficients d)
    (hhr : RealFourierCoefficients h) (hjr : RealFourierCoefficients j)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hz : fourierNorm s (localWFourier c d) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier a b) ≤ 1 / 2)
    (hr : fourierNorm s (localQFourier c d) ≤ 1 / 2) :
    max (fourierNorm s (fun k => localTLinearFourier c d h j k - localTLinearFourier a b u v k))
      (fourierNorm s (fun k => localQLinearFourier c d h j k - localQLinearFourier a b u v k)) ≤
        40 * max (fourierNorm s (fun k => h k - u k)) (fourierNorm s (fun k => j k - v k)) +
        1000 * max (fourierNorm s (fun k => c k - a k)) (fourierNorm s (fun k => d k - b k)) *
          max (fourierNorm s u) (fourierNorm s v) := by
  obtain ⟨h₁, h₂, _⟩ := localTLinearFourier_properties hs hc hd hh hj hcr hdr hhr hjr
    (by linarith) (by linarith)
  obtain ⟨h₃, h₄, _⟩ := localTLinearFourier_properties hs hc hd hu hv hcr hdr hur hvr
    (by linarith) (by linarith)
  obtain ⟨h₅, h₆, _⟩ := localTLinearFourier_properties hs ha hb hu hv har hbr hur hvr
    (by linarith) (by linarith)
  exact (fourier_maxNorm_sub_triangle h₁ h₂ h₃ h₄ h₅ h₆).trans
    (add_le_add (rational_linear_input_difference_bound hs hc hd hh hj hu hv
      hcr hdr hhr hjr hur hvr hz hr)
      (rational_linear_difference_bound hs ha hb hc hd hu hv har hbr hcr hdr hur hvr hw hz hq hr))

end HYM034.Foundation.Construction
