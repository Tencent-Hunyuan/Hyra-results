import Formal.WeightedReduction
import Formal.Expansion
import Formal.WireLength

namespace HYM072
open Encoding

theorem weighted_reduction_correct (pB pG : ℕ → ℝ) (rb rg : ℕ → ℚ) (B : ℕ)
    (hB : 0<B) (hp : Monotone pG) (hb : ∀ n, 0<n → pB n ≤ rb n) (hb0 : ∀ n, 0 ≤ rb n)
    (hg0 : ∀ n, 0 ≤ rg n) (hg : ∀ n, 0<n → max 1 ((4/3)*pG n) ≤ (rg n:ℝ)) :
    (∃ K : ℕ, ∀ w, ((rawExpansion rb rg B w).length : ℚ) ≤
      K*((w.length:ℚ)+1)^3*(1+rb w.length+rg w.length)^2) ∧
    (∀ w, ∃ y, occField.decode (rawExpansion rb rg B w) = some y ∧ legalOcc y) ∧
    ∀ w z, weightedField.decode w = some z → WeightedPromise pB pG w.length z →
      let m := z.2.1.length+z.2.2.1.length
      let s := occurrenceScale m (z.2.2.2.2.value-z.2.2.2.1.value)
      let out := rawExpansion rb rg B w
      let y := expandedWire z w.length
      occField.decode out = some y ∧ w.length ≤ out.length ∧
      (AffineEstimate.mk s 0 m).Fits (sourceWindow z) (resultWindow y) ∧
      (m:ℝ) ≤ s*((sourceWindow z).upper-(sourceWindow z).lower)/8 ∧
      1/(rg out.length:ℝ) ≤ (resultWindow y).upper-(resultWindow y).lower ∧
      1/((4/3)*pG out.length) ≤ (resultWindow y).upper-(resultWindow y).lower := by
  sorry

end HYM072
