import Formal.PinSettings
import Formal.Proof.PinInputMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinArithmetic Polynomial

private theorem values (z : WeightedWire) (b : Base) (bound : WordExpr R) (t cnt : Bits)
    (lo : b .signA=[z.2.2.2.1.negative] ∧ b .numA=wordNat z.2.2.2.1.numerator ∧ b .denA=wordNat z.2.2.2.1.denominator)
    (hi : b .signB=[z.2.2.2.2.negative] ∧ b .numB=wordNat z.2.2.2.2.numerator ∧ b .denB=wordNat z.2.2.2.2.denominator)
    (m : b .total=wordNat (numActive z)) :
    let v := valAt (clean b t cnt)
    (∀ i,0<(inputs bound i).den.eval v) ∧ (inputs bound 0).eval v=numActive z ∧
    (inputs bound 1).eval v=bound.eval v ∧ (inputs bound 2).eval v=z.2.2.2.1.value ∧
    (inputs bound 3).eval v=z.2.2.2.2.value ∧ (inputs bound 4).eval v=value (b .scale) := by
  let v := valAt (clean b t cnt)
  have sign (f : Fraction) : value [f.negative]=f.negative.toNat := by cases f.negative <;> rfl
  have val (q : Fraction) (s n d : Aux) (sEq : b s=[q.negative]) (nEq : b n=wordNat q.numerator) (dEq : b d=wordNat q.denominator) :
      (RatioExpr.fraction (WordExpr.input (Reg.aux s : R)) (.input (.aux n)) (.input (.aux d))).eval v=q.value ∧ 0<value (b d) := by
    refine ⟨ratio_expression_fraction _ _ _ _ _ ?_ ?_ ?_,?_⟩ <;>
      first | (change value (b s)=_; rw [sEq,sign]) | (change value (b n)=_; rw [nEq,canonical_nat_value]) |
        (change value (b d)=_; rw [dEq,canonical_nat_value]) | (rw [dEq,canonical_nat_value]; exact q.positive)
  have L := val _ _ _ _ lo.1 lo.2.1 lo.2.2
  have H := val _ _ _ _ hi.1 hi.2.1 hi.2.2
  have natden (e : WordExpr R) : 0<(RatioExpr.ofWord e).den.eval v := by change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
  refine ⟨?_,?_,ratio_expression_natural _ _,L.1,H.1,ratio_expression_natural _ _⟩
  · intro i; unfold inputs; split_ifs <;> first | exact natden _ | exact L.2 | exact H.2
  · change (RatioExpr.ofWord _).eval v=_
    rw [ratio_expression_natural]
    change (value (b .total):ℚ)=_; rw [m,canonical_nat_value]

theorem read_pin_weight (z : WeightedWire) (bound : WordExpr R) (limit : ℕ)
    (eq : bound.eval (valAt (clean (readRows z) (thresholds z) []))=limit) :
    straightEval (setPin bound) (clean (readRows z) (thresholds z) [])=some (clean (pinBase z limit) (thresholds z) []) := by
  let s := clean (readRows z) (thresholds z) []; let v := valAt s
  obtain ⟨ds,m,h,a,b,_⟩ := values z (readRows z) bound (thresholds z) [] ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ rfl
  have val := pin_ceiling_word (inputs bound) v ds (numActive z) limit _ _ m (h.trans (congrArg (fun k : ℕ => (k:ℚ)) eq)) a b
  change (formulaWords (inputs bound) pinFormula).ceilWord.eval (fun i => value (s i))=weightAt z limit at val
  unfold setPin; rw [store_uint_evaluation]
  change some (Function.update (Function.update s (.aux .tmp) []) (.aux .scale) (wordNat _))=_
  rw [val]
  congr 1; funext i; cases i <;> first | rfl | rename_i j; cases j <;> rfl

theorem pin_limits_encoded (z : WeightedWire) (limit : ℕ) (upper : Bool) :
    (selectedThreshold upper).layout.write (clean (pinBase z limit) (thresholds z) [])=(outThreshold z limit upper).bits ∧
    (outThreshold z limit upper).value=(if upper then z.2.2.2.2.value-WeightSummary.gap z/8 else z.2.2.2.1.value+WeightSummary.gap z/8)-5/4*weightAt z limit*numActive z := by
  let f := WordExpr.numeral (I:=R) 0
  obtain ⟨ds,m,_,a,b,w⟩ := values z (pinBase z limit) f (thresholds z) [] ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ rfl
  have wc : value (pinBase z limit .scale)=weightAt z limit := canonical_nat_value _
  exact pin_threshold_word upper (inputs f) _ ds _ _ _ _ m a b (w.trans (congrArg (fun k : ℕ => (k:ℚ)) wc))

theorem stage_pin_limits (z : WeightedWire) (limit : ℕ) :
    straightEval preparePins (clean (pinBase z limit) (thresholds z) [])=
      some (clean (pinProgress z.1 (weightAt z limit) (limitsBase z limit) 0) (thresholds z) (wordNat (numActive z))) := by
  have lo := (pin_limits_encoded z limit false).1
  have hi := (pin_limits_encoded z limit true).1
  simp only [preparePins,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,lo,hi,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> rfl

end HYM072.PinRows
