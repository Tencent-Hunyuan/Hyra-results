module

public import HYM034.Foundation.Proofs.ActualInvariantCurves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

/-- The invariant curves have the actual derivatives needed for geometric
convexity. The estimate holds at every point and every derivative order. -/
theorem actual_smooth_invariant_curves :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ η : ℝ, 0 < η →
      ∃ (r ξ : ℝ) (f : ℝ → Plane),
        0 < r ∧ r < η ∧ ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
        (∀ x, localT (f x) = f (x+ξ)) ∧
        (∀ j x, ‖iteratedDeriv j (fun t => f t-thetaEquiv.symm (circlePoint r t)) x‖ ≤
          fourierDerivativeBound j (s/2)*C*r^2) := by
  obtain ⟨s,C,hs,hC,hfam⟩ := actual_invariant_curves
  refine ⟨s,C,hs,hC,?_⟩
  intro η hη
  obtain ⟨r,ξ,a,b,hr,hrη,ha,hb,har,hbr,hinv,hclose⟩ := hfam η hη
  let u := linearCircleFirstCoeff thetaEquiv.symm r
  let v := linearCircleSecondCoeff thetaEquiv.symm r
  have huv := weightedFourierSummable_linearCircle thetaEquiv.symm s r
  have had := weightedFourierSummable_sub ha huv.1
  have hbd := weightedFourierSummable_sub hb huv.2
  have he : (fun t => planeFourierSeries a b t-thetaEquiv.symm (circlePoint r t)) =
      planeFourierSeries (fun k => a k-u k) (fun k => b k-v k) := by
    funext t
    rw [planeFourierSeries_sub hs.le ha hb huv.1 huv.2, planeFourierSeries_linearCircle]
    rfl
  refine ⟨r,ξ,planeFourierSeries a b,hr,hrη,planeFourierSeries_contDiff hs ha hb,
    planeFourierSeries_periodic a b,hinv,?_⟩
  intro j x
  rw [he]
  have had' : WeightedFourierSummable (s/2+s/2) (fun k => a k-u k) := by simpa using had
  have hbd' : WeightedFourierSummable (s/2+s/2) (fun k => b k-v k) := by simpa using hbd
  have hh := planeFourierSeries_iteratedDeriv_bound (half_pos hs) (half_pos hs) had' hbd' j x
  simp only [add_halves] at hh
  exact hh.trans (by
    have hD : 0 ≤ fourierDerivativeBound j (s/2) := by unfold fourierDerivativeBound; positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hclose hD)

end HYM034.Foundation.Construction
