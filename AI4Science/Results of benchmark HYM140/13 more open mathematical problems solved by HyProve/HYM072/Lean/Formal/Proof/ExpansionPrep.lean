import Formal.ExpansionPrep
import Formal.Proof.WeightFields
import Formal.Proof.Expansion
import Formal.Proof.AffineFields
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

private theorem canonical_equal (x y : Fraction) (d : x.denominator=y.denominator)
    (v : x.value=y.value) (hx : x.numerator=0 → x.negative=false)
    (hy : y.numerator=0 → y.negative=false) : x=y := by
  obtain ⟨sx,nx,dx,px⟩ := x; obtain ⟨sy,ny,dy,py⟩ := y
  dsimp at d; subst dy
  have nz : (dx:ℚ)≠0 := by exact_mod_cast px.ne'
  simp only [Fraction.value,div_left_inj' nz] at v
  cases sx <;> cases sy <;> simp_all <;> first | (exact_mod_cast v) | (exfalso; norm_cast at v; omega)

theorem expansion_scale_value (z : WeightedWire) (rb : ℚ) (g : 0<gap z) :
    value (sExpr.digits (summaryStore z rb))=outputScale z := by
  let v := valAt (summaryStore z rb)
  obtain ⟨_,m,_,gapEq,den⟩ := summary_values z rb
  have sc := rounding_scale_expression mExpr gExpr v den (gapEq ▸ g)
  exact (digits_eval sExpr _).trans (sc.trans (by rw [m,gapEq]; rfl))

private theorem target_fields (upper : Bool) (z : WeightedWire) (rb : ℚ) :
    let v := valAt (summaryStore z rb)
    let q := if upper then z.2.2.2.2 else z.2.2.2.1
    (slots upper).eval v=q.value ∧ (slots upper).den.eval v=q.denominator := by
  let v := valAt (summaryStore z rb)
  have num (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  cases upper
  · exact ⟨ratio_expression_fraction (WordExpr.input (Reg.aux Aux.signA)) (WordExpr.input (Reg.aux Aux.numA)) (WordExpr.input (Reg.aux Aux.denA)) v z.2.2.2.1
      (by change value [z.2.2.2.1.negative]=_; cases z.2.2.2.1.negative <;> rfl) (num _) (num _),num _⟩
  · exact ⟨ratio_expression_fraction (WordExpr.input (Reg.aux Aux.signB)) (WordExpr.input (Reg.aux Aux.numB)) (WordExpr.input (Reg.aux Aux.denB)) v z.2.2.2.2
      (by change value [z.2.2.2.2.negative]=_; cases z.2.2.2.2.negative <;> rfl) (num _) (num _),num _⟩

theorem shifted_threshold_encoding (upper : Bool) (z : WeightedWire) (rb : ℚ) (g : 0<gap z) :
    let q := if upper then z.2.2.2.2 else z.2.2.2.1
    let off : ℤ := if upper then -(countTerms z:ℤ) else countTerms z
    (shifted upper).layout.write (summaryStore z rb)=(affineThreshold (outputScale z) q off).bits := by
  let v := valAt (summaryStore z rb)
  let q := if upper then z.2.2.2.2 else z.2.2.2.1
  let off : ℤ := if upper then -(countTerms z:ℤ) else countTerms z
  let x := (RatioExpr.ofWord sExpr).mul (slots upper)
  let y := if upper then (RatioExpr.ofWord mExpr).swap else RatioExpr.ofWord mExpr
  obtain ⟨vq,dq⟩ := target_fields upper z rb
  change (slots upper).den.eval v=q.denominator at dq
  change (slots upper).eval v=q.value at vq
  have sc : sExpr.eval v=outputScale z := (digits_eval sExpr _).symm.trans (expansion_scale_value z rb g)
  have m : mExpr.eval v=countTerms z := (summary_values z rb).2.1
  have dx : x.den.eval v=q.denominator := by simp [x,RatioExpr.mul,RatioExpr.ofWord,WordExpr.eval,Operation.apply,numeral_eval,dq]
  have dy : y.den.eval v=1 := by cases upper <;> simp [y,RatioExpr.swap,RatioExpr.ofWord,numeral_eval]
  have d : (shifted upper).den.eval v=q.denominator := by change x.den.eval v*y.den.eval v=_; rw [dx,dy,mul_one]
  obtain ⟨bits,eq⟩ := fraction_expression_encoding (shifted upper) (summaryStore z rb) (d ▸ q.positive)
  rw [bits]; apply congrArg Fraction.bits
  apply canonical_equal _ _ d
  · rw [eq,affine_threshold_value]
    change (x.add y).eval v=↑(outputScale z)*q.value+↑off
    rw [ratio_expression_addition x y v (dx ▸ q.positive) (dy ▸ Nat.one_pos),show x.eval v=_ from ratio_expression_product _ _ v,
      ratio_expression_natural,sc,vq]
    cases upper <;> simp [off,y,ratio_expression_negation,ratio_expression_natural,m]
  · let a := (shifted upper).pos.eval v
    let b := (shifted upper).neg.eval v
    change (a-b)+(b-a)=0 → decide (a<b)=false
    simp only [decide_eq_false_iff_not]; omega
  · change (Int.natAbs _=0 → decide (_<0)=false); simp +contextual

theorem expansion_setup_eval (z : WeightedWire) (rb : ℚ) (g : 0<gap z) :
    straightEval expansionSetup (summaryStore z rb)=some (clean (tally (expandedBase z rb) false 0 []) (sectionBytes z) []) := by
  have lo := shifted_threshold_encoding false z rb g
  have hi := shifted_threshold_encoding true z rb g
  simp only [expansionSetup,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,
    WordExpr.digits,bind,Option.bind_some,pure,lo,hi]
  congr 1; funext i; cases i <;> first | rfl | (rename_i k; cases k <;> rfl)

end HYM072.WeightSummary
