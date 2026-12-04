import Formal.ExpansionSections

namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

theorem accepted_repeat_bounds (RB RG : Polynomial ℚ) (z : WeightedWire)
    (ok : admissibleWeights z (inputSize z) (RB.eval (inputSize z:ℚ)) (RG.eval (inputSize z:ℚ))=true) :
    0<gap z ∧ ∀ e∈liftedSingles z.2.1++z.2.2.1,0≤e.1.value ∧ repeats (outputScale z) e.1.value≤(repeatCap RB RG).eval (inputSize z) := by
  sorry


theorem counted_expansion_section (p : Bool) : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (xs : List Entry) (base : Base) (t : Bits) (s B : ℕ),
    base .total=(payload 0).reverse → base (dest p)=[] → value (base .scale)=s →
    base .times=[] → base .label=[] → base .tmp=[] → xs.length≤B →
    (∀ e∈xs,0≤e.1.value ∧ repeats s e.1.value≤B) →
    (∀ i,(clean base (uint xs.length++(xs.flatMap (code p)++t)) [] i).length≤B) →
    Runs a (clean base (uint xs.length++(xs.flatMap (code p)++t)) [])
      (clean (tally base p (expandedCount s xs) (expandedBytes p s xs).reverse) t []) (P.eval B) := by
  sorry

end HYM072.WeightSummary
