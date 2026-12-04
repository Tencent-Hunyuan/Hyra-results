import Formal.PortGridFields
import Formal.Proof.PortGridScan
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortGridScan
open BitArithmetic Encoding RegisterAction Polynomial
variable {X : Type}

theorem grid_test_value (axial : Bool) (den : WordExpr (Reg X)) (target : RatioExpr (Reg X)) (v : Reg X → ℕ)
    (dt : 0<target.den.eval v) :
    let j := v .index
    let d := den.eval v
    (gridTest axial den target).eval v=(decide (0<j ∧ |curve axial ((j:ℚ)/d)-target.eval v|≤errorAt axial d)).toNat := by
  let j := v (Reg.index (X:=X)); let d := den.eval v
  let inputs := gridData (WordExpr.input (Reg.index (X:=X))) den
  have pos (i : Fin 8) : 0<(inputs i).den.eval v := by change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
  let y := formulaWords inputs (gridCurve axial)
  let e := formulaWords inputs (gridError axial)
  let diff := y.add target.swap
  obtain ⟨dy,vy⟩ := compiled_rational_formula inputs v pos (gridCurve axial)
  obtain ⟨de,ve⟩ := compiled_rational_formula inputs v pos (gridError axial)
  have ex : (inputs 0).eval v=(j:ℚ) := ratio_expression_natural _ _
  have ed : (inputs 1).eval v=(d:ℚ) := ratio_expression_natural _ _
  have yv : y.eval v=curve axial ((j:ℚ)/d) := by
    rw [show y.eval v=_ from vy]; cases axial <;>
      simp [gridCurve,curve,OffsetFormula.value,OffsetFormula.sq,OffsetFormula.div,OffsetFormula.sub,ex,ed,transverseR,axialR,
        div_eq_mul_inv,pow_two,sub_eq_add_neg] <;> ring
  have ev : e.eval v=errorAt axial d := by
    rw [show e.eval v=_ from ve]; cases axial <;> simp [gridError,errorAt,OffsetFormula.div,OffsetFormula.value,ed,div_eq_mul_inv]
  have dd : 0<diff.den.eval v := Nat.mul_pos dy dt
  have diffv : diff.eval v=curve axial ((j:ℚ)/d)-target.eval v := by
    rw [show diff.eval v=_ from ratio_expression_addition y target.swap v dy dt,ratio_expression_negation,yv,sub_eq_add_neg]
  have jp : (WordExpr.bin .lt (.numeral 0) (.input (Reg.index (X:=X)))).eval v=(decide (0<j)).toNat := by
    change (decide ((WordExpr.numeral 0).eval v<j)).toNat=_; rw [numeral_eval]
  have b := and_word_eval _ _ v _ _ (le_test_value diff e v dd de) (le_test_value diff.swap e v dd de)
  have t := and_word_eval _ _ v _ _ jp b
  change (andWord _ _).eval v=_
  rw [t]; simp only [ratio_expression_negation,diffv,ev]
  congr 2; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq,abs_le]; change (_ ∧ _) ↔ _ ≤ curve axial ((j:ℚ)/d)-target.eval v ∧ _
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem port_grid_algorithm [DecidableEq X] (axial : Bool) (den : WordExpr (Reg X)) (target : RatioExpr (Reg X)) :
    ∃ a : Action (Reg X),∃ P : Polynomial ℕ,∀ (b : X → Bits) (cnt : Bits) (r : ℚ) (d bound B : ℕ),
    value cnt=bound+1 → cnt.length≤B → bound+1≤B → (∀ i,(b i).length≤B) →
    (∀ i h,let v := fun k => value (state b [] i h k)
      den.eval v=d ∧ target.eval v=r ∧ 0<target.den.eval v) →
    Runs a (state b cnt 0 0) (state b [] (bound+1) ((gridSearch (curve axial) r (errorAt axial d) d bound).getD 0)) (P.eval B) := by
  obtain ⟨a,P,scan⟩ := grid_scan_program (gridTest axial den target)
  refine ⟨a,P,?_⟩; intro b cnt r d bound B n len cap widths source
  let good := fun j : ℕ => decide (0<j ∧ |curve axial ((j:ℚ)/d)-r|≤errorAt axial d)
  have run := scan b cnt good B (by simp [good]) len (n ▸ cap) widths (by
    intro j hj; let h := firstMatch good j
    let v := fun k => value (state b [] j h k)
    obtain ⟨dv,rv,dt⟩ := source j h
    have jv : v .index=j := by change value (payload j).reverse=j; simp [word_value_unpack,unpack_payload]
    simpa only [show den.eval v=d from dv,show target.eval v=r from rv,jv,good] using grid_test_value axial den target v dt)
  rw [n] at run; exact run
end HYM072.PortGridScan
