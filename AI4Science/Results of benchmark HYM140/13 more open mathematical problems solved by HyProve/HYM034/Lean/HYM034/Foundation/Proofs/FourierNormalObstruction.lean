module

public import HYM034.Foundation.Proofs.FourierRealMean
public import HYM034.Foundation.Proofs.ObstructionBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The constant discarded by the projected cohomology solver is quadratic:
it is identified with the actual action obstruction of the original curve. -/
theorem normal_fourier_mean_bound {F : Plane → Plane} {P : Plane → ℝ}
    {K V : ℝ → Plane} {L : ℝ → Plane →L[ℝ] Plane} {ξ s ε η : ℝ}
    {b : ℤ → ℂ} (hs : 0 < s) (hb : WeightedFourierSummable s b)
    (hK : Function.Periodic K 1) (hderiv : ∀ t, HasDerivAt K (V t) t)
    (hV : Continuous V) (hLV : Continuous (fun t => L t (V t)))
    (hF : ∀ t, HasFDerivAt F (L t) (K t))
    (hP : ∀ t, HasLiouvillePrimitiveAt F (L t) P (K t))
    (hcoeff : ∀ t, realFourierSeries b t =
      (frameCoordinates (V (t + ξ)) (curveDefect F K ξ t)).2)
    (hE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖curveDefect F K ξ t‖ ≤ ε)
    (hDE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖L t (V t) - V (t + ξ)‖ ≤ η) :
    |(b 0).re| ≤ ε * η := by
  rw [← integral_realFourierSeries hs hb]
  simp_rw [hcoeff]
  exact normal_obstruction_bound ξ hK hderiv hV hLV hF hP hE hDE

end HYM034.Foundation.Construction
