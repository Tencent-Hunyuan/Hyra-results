import Formal.ExpansionPacket
import Formal.WeightGuard
import Formal.WeightedReduction
import Formal.Expansion
import Formal.WireLength

namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial Turing

theorem raw_expansion_algorithm (RB RG : Polynomial ℚ) (bc : nonnegativeCoeffs RB) (gc : nonnegativeCoeffs RG) (B₀ : ℕ) :
    Nonempty (TM2ComputableInPolyTime id id (rawExpansion (fun n => RB.eval (n:ℚ)) (fun n => RG.eval (n:ℚ)) B₀)) := by
  sorry

end HYM072.WeightSummary
namespace HYM072
open WeightSummary Encoding Polynomial Turing

theorem weighted_occurrence_many_one (RB RG : ℚ[X]) (bc : nonnegativeCoeffs RB) (gc : nonnegativeCoeffs RG)
    (pB pG : ℕ → ℝ) (hp : Monotone pG) (B₀ : ℕ) (hB : 0<B₀)
    (hb : ∀ n : ℕ,0<n → pB n≤(↑(RB.eval (n:ℚ)):ℝ))
    (hg : ∀ n : ℕ,0<n → max 1 ((4/3)*pG n)≤(↑(RG.eval (n:ℚ)):ℝ)) :
    let rb := fun n : ℕ => RB.eval (n:ℚ)
    let rg := fun n : ℕ => RG.eval (n:ℚ)
    let f := rawExpansion rb rg B₀
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    (∃ K : ℕ,∀ w,((f w).length:ℚ)≤K*((w.length:ℚ)+1)^3*(1+rb w.length+rg w.length)^2) ∧
    ∀ w,∃ y,occField.decode (f w)=some y ∧ legalOcc y ∧
      ∀ z,weightedField.decode w=some z → WeightedPromise pB pG w.length z →
      let s := outputScale z
      let m := countTerms z
      y=expandedWire z w.length ∧ w.length≤(f w).length ∧ 1/(s:ℝ)≤1 ∧
      (AffineEstimate.mk s 0 m).Fits (sourceWindow z) (resultWindow y) ∧
      (m:ℝ)≤s*((sourceWindow z).upper-(sourceWindow z).lower)/8 ∧
      1/(rg (f w).length:ℝ)≤(resultWindow y).upper-(resultWindow y).lower ∧
      1/((4/3)*pG (f w).length)≤(resultWindow y).upper-(resultWindow y).lower ∧
      (weightedEnergy z≤(z.2.2.2.1.value:ℝ) → occurrenceEnergy y≤(y.2.2.2.1.value:ℝ)) ∧
      ((z.2.2.2.2.value:ℝ)≤weightedEnergy z → (y.2.2.2.2.value:ℝ)≤occurrenceEnergy y) := by
  sorry

end HYM072
