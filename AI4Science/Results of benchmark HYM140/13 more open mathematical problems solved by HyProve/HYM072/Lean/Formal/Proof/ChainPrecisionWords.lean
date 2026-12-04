import Formal.ChainPrecisionWords
import Formal.Proof.OccurrenceTiles
import Formal.Proof.PortDyadicWords
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.OccurrenceTiles
open BitArithmetic Encoding OffsetFormula

theorem power_formula_value (e : OffsetFormula) (x : Fin 8 → ℚ) (k : ℕ) :
    (powFormula e k).value x=(e.value x)^k := by induction k <;> simp_all [powFormula,OffsetFormula.value,pow_succ]

theorem parameter_words (inputs : Fin 8 → RatioExpr I) (v : I → ℕ) (hd : ∀ i,0<(inputs i).den.eval v) (K : ℕ)
    (hk : (inputs 4).eval v=(K:ℚ)) (axial : Bool) (t : Kind) :
    let e := formulaWords inputs (parameterFormula axial t)
    0<e.den.eval v ∧ e.eval v=(if axial then axis K t else angle K t) := by
  obtain ⟨p,eq⟩ := compiled_rational_formula inputs v hd (parameterFormula axial t)
  refine ⟨p,eq.trans ?_⟩
  cases axial <;> cases t <;>
    simp [parameterFormula,axis,angle,alphaFormula,leftFormula,rightFormula,fieldScaleFormula,power_formula_value,
      OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,OffsetFormula.sq,chainAlpha,chainScale,chainEtaU,chainEtaV,hk,
      div_eq_mul_inv,sub_eq_add_neg,pow_two]

theorem occurrence_precision_words (inputs : Fin 8 → RatioExpr I) (v : I → ℕ) (hd : ∀ i,0<(inputs i).den.eval v)
    (N m M : ℕ) (g : ℚ) (n : (inputs 0).eval v=(N:ℚ)) (a : (inputs 1).eval v=(m:ℚ)) (z : (inputs 2).eval v=(M:ℚ))
    (gap : (inputs 3).eval v=g) :
    let K := chainCount reductionScaleConstant N g
    let ε := portTolerance m M (chainScale K) g
    ((formulaWords inputs chainCountFormula).ceilWord.eval v=K) ∧
    ((inputs 4).eval v=(K:ℚ) →
      (portTolerance m M (chainScale K) g=1/(2:ℚ)^tolerancePower ((formulaWords inputs firstPrecision).eval v)) ∧
      ((inputs 5).eval v=1/ε → tolerancePower ((formulaWords inputs secondPrecision).eval v)=tolerancePower (200/(ε/(K+1))))) := by
  let K := chainCount reductionScaleConstant N g
  let ε := portTolerance m M (chainScale K) g
  obtain ⟨p,eq⟩ := compiled_rational_formula inputs v hd chainCountFormula
  refine ⟨?_,?_⟩
  · rw [ceiling_words _ _ p,eq]
    simp [chainCountFormula,power_formula_value,OffsetFormula.value,chainCount,n,gap,one_div]
  · intro scale
    obtain ⟨_,first⟩ := compiled_rational_formula inputs v hd firstPrecision
    obtain ⟨_,second⟩ := compiled_rational_formula inputs v hd secondPrecision
    constructor
    · rw [first]; simp [firstPrecision,fieldScaleFormula,OffsetFormula.value,OffsetFormula.div,power_formula_value,portTolerance,
        chainScale,gap,scale,a,z,one_div,div_eq_mul_inv]
    · intro inv; rw [second]; apply congrArg tolerancePower
      simp only [secondPrecision,OffsetFormula.value,inv,scale,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
end HYM072.OccurrenceTiles
