module

public import HYM034.Foundation.Proofs.RealFourierOperations
public import HYM034.Foundation.Proofs.FourierUniqueness

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem realFourierSeries_injective {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (he : ∀ x : ℝ, realFourierSeries a x = realFourierSeries b x) : a = b := by
  apply complexFourierSeries_injective hs ha hb
  intro x
  rw [complexFourierSeries_real_value har, complexFourierSeries_real_value hbr, he x]

theorem planeFourierSeries_sub {s : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v) (x : ℝ) :
    planeFourierSeries (fun k => a k - u k) (fun k => b k - v k) x =
      planeFourierSeries a b x - planeFourierSeries u v x := by
  apply Prod.ext
  · exact realFourierSeries_sub hs ha hu x
  · exact realFourierSeries_sub hs hb hv x

theorem planeFourierSeries_injective {s : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (he : ∀ x : ℝ, planeFourierSeries a b x = planeFourierSeries u v x) :
    a = u ∧ b = v := by
  exact ⟨realFourierSeries_injective hs ha hu har hur (fun x => congrArg Prod.fst (he x)),
    realFourierSeries_injective hs hb hv hbr hvr (fun x => congrArg Prod.snd (he x))⟩

end HYM034.Foundation.Construction
