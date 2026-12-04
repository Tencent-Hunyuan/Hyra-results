import Formal.AssemblyScales

namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles Polynomial

theorem bank_natural_writer (e : WordExpr R) (d : Public) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    (∀ i,(start b i).length≤B) → Runs a (start b) (start (Function.update b d (wordNat (e.eval (vbank b))))) (P.eval B) := by
  sorry


theorem bank_dyadic_writer (x : RatioExpr R) (d : Public) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    0<x.den.eval (vbank b) → (∀ i,(start b i).length≤B) → tolerancePower (x.eval (vbank b))≤B →
    Runs a (start b) (start (Function.update b d (dyadicWord (tolerancePower (x.eval (vbank b)))))) (P.eval B) := by
  sorry


theorem argument_values (z : OccWire) (b : Bank) (same : ∀ i : Basic,b (key i)=collected z (key i)) :
    let v := vbank b
    (∀ i,0<(arguments i).den.eval v) ∧ (arguments 0).eval v=(N z:ℚ) ∧
    (arguments 1).eval v=(z.2.1.length:ℚ) ∧ (arguments 2).eval v=(z.2.2.1.length:ℚ) ∧
    (arguments 3).eval v=sourceGap z ∧ (arguments 4).eval v=(value (b (workKey .k)):ℚ) ∧
    (arguments 5).eval v=(value (b (workKey .power)):ℚ) := by
  sorry


theorem precision_exponent_bounds (Q : Polynomial ℕ) (u : admissible Q) :
    let z := u.val
    2^(innerExp z)≤(inverseTolerancePoly Q).eval (N z) ∧ 2^(outerExp z)≤(gridArgumentPoly Q).eval (N z) := by
  sorry


theorem scale_word_values (z : OccWire) :
    (formulaWords arguments chainCountFormula).ceilWord.eval (vbank (collected z))=countK z ∧
    (0<(formulaWords arguments firstPrecision).den.eval (vbank (withK z)) ∧
      tolerancePower ((formulaWords arguments firstPrecision).eval (vbank (withK z)))=innerExp z) ∧
    (0<(formulaWords arguments secondPrecision).den.eval (vbank (withInner z)) ∧
      tolerancePower ((formulaWords arguments secondPrecision).eval (vbank (withInner z)))=outerExp z) := by
  sorry


theorem occurrence_scale_program (Q : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ u : admissible Q,
    let z := u.val
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (scaled z)) (P.eval (N z)) := by
  sorry

end HYM072.AssemblyInput
