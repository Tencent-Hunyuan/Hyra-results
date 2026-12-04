import Formal.CalibrationWords
import Formal.Proof.PortGridFields
import Formal.Proof.CanonicalRegister
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding
variable {A : Type}

theorem shifted_field_words (v : R A → ℕ) (pos : 0<v (.slot .rhoD)) :
    let f := formulaWords fieldInputs shiftedField
    0<f.den.eval v ∧ f.eval v=offsetR ((rho A).eval v) (v (.slot .x)) (v (.slot .den)) := by
  have den (i : Fin 8) : 0<(fieldInputs i).den.eval v := by
    unfold fieldInputs; split_ifs <;> first | exact pos | (change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide)
  obtain ⟨dp,eq⟩ := compiled_rational_formula fieldInputs v den shiftedField
  refine ⟨dp,eq.trans ?_⟩
  simp [shiftedField,OffsetFormula.value,OffsetFormula.sq,OffsetFormula.div,OffsetFormula.sub,fieldInputs,
    ratio_expression_natural,readSlot,WordExpr.eval,offsetR,transverseR,pow_two,div_eq_mul_inv,sub_eq_add_neg]

theorem count_field_words (upper : Bool) (v : R A → ℕ) (pos : 0<v (.slot .rhoD)) :
    let r := offsetR ((rho A).eval v) (v (.slot .x)) (v (.slot .den))
    (countWord upper).eval v=if upper then portNegative r else portPositive r := by
  obtain ⟨dp,val⟩ := shifted_field_words v pos
  obtain ⟨ok,r⟩ := compiled_rational_formula (fun _ => formulaWords fieldInputs shiftedField) v (fun _ => dp) (countFormula upper)
  rw [countWord,ceiling_words _ _ ok,r]
  cases upper <;> simp [countFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,val,portPositive,portNegative,div_eq_mul_inv,sub_eq_add_neg]

theorem residue_words (v : R A → ℕ) (pos : 0<v (.slot .rhoD)) :
    0<(residue A).den.eval v ∧ (residue A).eval v=portRemainder (offsetR ((rho A).eval v) (v (.slot .x)) (v (.slot .den))) := by
  obtain ⟨dp,val⟩ := shifted_field_words v pos
  let inputs : Fin 8 → RatioExpr (R A) := fun i => if i=0 then formulaWords fieldInputs shiftedField else if i=1 then .ofWord (countWord false) else .ofWord (countWord true)
  have den (i : Fin 8) : 0<(inputs i).den.eval v := by
    dsimp only [inputs]; split_ifs
    · exact dp
    · change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
    · change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
  obtain ⟨positive,eq⟩ := compiled_rational_formula inputs v den remainderFormula
  exact ⟨positive,eq.trans (by simp [inputs,remainderFormula,OffsetFormula.value,OffsetFormula.sub,OffsetFormula.div,
    ratio_expression_natural,count_field_words _ v pos,val,portRemainder,div_eq_mul_inv,sub_eq_add_neg])⟩
end HYM072.PortCalibration
