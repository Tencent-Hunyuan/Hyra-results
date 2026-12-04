import Model

namespace HYM072

theorem admissibleChoices : (PB 0 = 0 ∧ PG 1 ≠ 0) ∧
    (∀ n : Nat, 0 < n → PB n ≤ RB n ∧ 1 ≤ RG n ∧ (4/3 : Rat) * PG n ≤ RG n) ∧
    1 / ((4/3 : Rat) * PG 1) ≤ 1 := by
  sorry

theorem validOutputHasPositiveLength (w : Bits) (h : HasSizeField w) : 0 < w.length := by
  sorry

theorem theorem12_rawLength_impossible (f : Bits → Bits) (K : Int) : ¬ RawRequirements f K := by
  sorry

theorem emptyGraph_lengths (k : Nat) :
    (source k).length = 20 + 2*k ∧
    (sequentialOutput k).length = (source k).length + 2^k := by
  sorry

theorem dyadicGap_reciprocal (k : Nat) : gap k * (2 : Rat)^k = 1 := by
  sorry

theorem lemma23_noRawPolynomialOutput : ¬ HasPolynomialOutput := by
  sorry

end HYM072
