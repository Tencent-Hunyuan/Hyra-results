import Formal.UnitGap

namespace HYM072
open Encoding Polynomial

theorem polynomial_table_evaluation (S : ℚ[X]) (n : ℕ) :
    evalCoeffs (coefficientTable S) n=S.eval (n:ℚ) := by
  sorry


theorem weighted_to_unit_gap (R : ℚ[X]) (coeff : nonnegativeCoeffs R) (pB pG : ℕ→ℝ) (rb : ℕ→ℚ)
    (B : ℕ) (hB : 0<B) (hp : Monotone pG) (hb : ∀ n,pB n≤rb n) (hb0 : ∀ n,0≤rb n)
    (hg : ∀ n : ℕ,0<n → max 1 ((4/3)*pG n)≤(↑(R.eval (n:ℚ)):ℝ)) (w : Bits) :
    let rg := fun n : ℕ => R.eval (n:ℚ)
    let c := coefficientTable (targetPolynomial R)
    let out := weightedToUnit rb rg B c w
    ∃ y, graphField.decode out=some y ∧ legalGraph y ∧ 1≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, weightedField.decode w=some z → WeightedPromise pB pG w.length z →
        (weightedEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤weightedEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  sorry

end HYM072
