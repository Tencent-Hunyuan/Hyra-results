module

public import HYM034.Foundation.Proofs.FourierFrame
public import HYM034.Foundation.Proofs.RealFourierOperations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def analyticFrameBound (s c : ℝ) (a b : ℤ → ℂ) : ℝ :=
  max (fourierNorm s a) (fourierNorm s b) *
    (1 + (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹)

/-- A single operator bound controls the entire analytic moving frame. -/
theorem frameCoeff_norm_max {s c : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hsmall : fourierNorm s (tangentSquareRemainder c a b) < c) :
    max (fourierNorm s (frameFirstCoeff c a b u v))
      (fourierNorm s (frameSecondCoeff c a b u v)) ≤
        analyticFrameBound s c a b * max (fourierNorm s u) (fourierNorm s v) := by
  obtain ⟨_, _, _, _, h₁, h₂, _⟩ := frameCoeff_properties hs hc ha hb hu hv har hbr hur hvr hsmall
  have ha0 := fourierNorm_nonneg s a
  have hb0 := fourierNorm_nonneg s b
  have hu0 := fourierNorm_nonneg s u
  have hv0 := fourierNorm_nonneg s v
  have hD : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hsmall).le
  apply max_le
  · calc
      _ ≤ _ := h₁
      _ ≤ max (fourierNorm s u) (fourierNorm s v) * max (fourierNorm s a) (fourierNorm s b) +
          max (fourierNorm s u) (fourierNorm s v) *
            (max (fourierNorm s a) (fourierNorm s b) *
              (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹) := by
        gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
      _ = _ := by unfold analyticFrameBound; ring
  · calc
      _ ≤ _ := h₂
      _ ≤ max (fourierNorm s u) (fourierNorm s v) * max (fourierNorm s a) (fourierNorm s b) +
          max (fourierNorm s u) (fourierNorm s v) *
            (max (fourierNorm s a) (fourierNorm s b) *
              (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹) := by
        gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
      _ = _ := by unfold analyticFrameBound; ring

end HYM034.Foundation.Construction
