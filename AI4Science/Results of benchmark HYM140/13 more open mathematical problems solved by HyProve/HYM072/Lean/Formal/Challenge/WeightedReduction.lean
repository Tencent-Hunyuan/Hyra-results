import Formal.WeightedReduction

namespace HYM072
open Encoding

theorem promised_expansion_branch (rb rg : ℕ → ℚ) (pB pG : ℕ → ℝ) (w : Bits) (z : WeightedWire)
    (read : weightedField.decode w = some z) (prom : WeightedPromise pB pG w.length z)
    (hb : pB w.length ≤ rb w.length) (hr : pG w.length ≤ rg w.length)
    (rb0 : 0 ≤ rb w.length) : admissibleWeights z w.length (rb w.length) (rg w.length) = true := by
  sorry


theorem promised_raw_output (rb rg : ℕ → ℚ) (B : ℕ) (w : Bits) (z : WeightedWire)
    (h : weightedField.decode w = some z)
    (branch : admissibleWeights z w.length (rb w.length) (rg w.length) = true) :
    occField.decode (rawExpansion rb rg B w) = some (expandedWire z w.length) ∧
      w.length ≤ (rawExpansion rb rg B w).length := by
  sorry


theorem expanded_affine_transfer (z : WeightedWire) (N : ℕ) (rb rg : ℚ)
    (h : admissibleWeights z N rb rg = true) :
    let m := z.2.1.length+z.2.2.1.length
    let s := occurrenceScale m (z.2.2.2.2.value-z.2.2.2.1.value)
    (AffineEstimate.mk s 0 m).Fits (sourceWindow z) (resultWindow (expandedWire z N)) := by
  sorry


theorem both_gap_promises (pG : ℕ → ℝ) (rg : ℕ → ℚ) (m N L : ℕ) (a b : ℚ)
    (hp : 0 < pG N) (hin : 1/pG N ≤ (b-a : ℚ)) (mono : pG N ≤ pG L)
    (hdom : (4/3)*pG L ≤ (rg L : ℝ)) :
    let s := occurrenceScale m (b-a)
    let out := (((s*b-m)-(s*a+m) : ℚ):ℝ)
    1/(rg L:ℝ) ≤ out ∧ 1/((4/3)*pG L) ≤ out := by
  sorry

end HYM072
