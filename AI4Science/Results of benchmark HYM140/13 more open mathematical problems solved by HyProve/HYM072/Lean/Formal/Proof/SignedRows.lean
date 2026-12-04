import Formal.SignedRows
import Formal.Proof.SignedSettings
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem row_layout (k : Kind) (b : Base) (t : Bits) (e : Entry) (n d j : ℕ)
    (sn : value (b .times)=n) (sd : value (b .scale)=d) (sj : value (b .total)=j) :
    k.layout.write (parts k.inputPair b t e)=code k.outputPair (k.record n d j e) := by
  have num (a : ℕ) : value (payload a).reverse=a := canonical_nat_value a
  have sig : value [e.1.negative]=e.1.negative.toNat := by cases e.1.negative <;> rfl
  have factor : k.factorWord.eval (valAt (parts k.inputPair b t e))=k.factor e.1.negative d := by
    cases k <;> simp only [Kind.factorWord,Kind.factor,WordExpr.eval,Operation.apply,valAt,parts,numeral_eval,sig,sd]
    all_goals cases e.1.negative <;> rfl
  change k.factorWord.eval (fun i => value (parts k.inputPair b t e i))=_ at factor
  cases k <;> simp only [Kind.layout,Kind.inputPair,Kind.outputPair,code,labelBytes,Kind.record,Fraction.bits,
    FieldLayout.write,WordExpr.eval,Operation.apply,current,parts,if_true,Bool.false_eq_true,if_false,
    List.append_nil,List.singleton_append,List.cons_append,List.nil_append,num,sn,sd,sj] at factor ⊢ <;>
    rw [factor] <;> rfl

private def put (k : Kind) (b : Base) (n d j : ℕ) (e : Entry) :=
  Function.update b k.dest ((code k.outputPair (k.record n d j e)).reverse++b k.dest)
private theorem one (k : Kind) (b : Base) (t : Bits) (e : Entry) (n d j : ℕ)
    (sn : value (b .times)=n) (sd : value (b .scale)=d) (sj : value (b .total)=j) (tmp : b .tmp=[]) :
    straightEval k.write (parts k.inputPair b t e)=some (parts k.inputPair (put k b n d j e) t e) := by
  simpa only [Kind.write,put,row_layout k b t e n d j sn sd sj] using dump k.dest (by cases k <;> decide) k.layout k.inputPair b t e tmp

private theorem bytes_snoc (k : Kind) (n d : ℕ) (xs : List Entry) (e : Entry) :
    k.bytes n d (xs++[e])=k.bytes n d xs++code k.outputPair (k.record n d xs.length e) := by
  simp [Kind.bytes,List.mapIdx_append]

theorem signed_step_eval (p : Bool) (b : Base) (n d : ℕ) (ys : List Entry) (e : Entry) (t : Bits)
    (sn : value (b .times)=n) (sd : value (b .scale)=d) (tmp : b .tmp=[]) :
    straightEval (writeStep p) (parts p (progress p b n d ys) t e)=some (parts p (progress p b n d (ys++[e])) t e) := by
  cases p with
  | false =>
    let s := progress false b n d ys
    have h := one .single s t e n d (value (s .total)) sn sd rfl tmp
    refine h.trans ?_; congr 1; congr 1; funext i; cases i <;>
      simp [put,s,Kind.dest,progress,bytes_snoc,Kind.record,List.append_assoc,Function.update]
  | true =>
    let j := ys.length
    let s := progress true b n d ys
    let s1 := put .mediator s n d j e
    let s2 := put .old s1 n d j e
    let s3 := put .left s2 n d j e
    let s4 := put .right s3 n d j e
    have a := one .mediator s t e n d j sn sd (canonical_nat_value _) tmp
    have c := one .old s1 t e n d j sn sd (canonical_nat_value _) tmp
    have f := one .left s2 t e n d j sn sd (canonical_nat_value _) tmp
    have g := one .right s3 t e n d j sn sd (canonical_nat_value _) tmp
    apply stages (stages (stages (stages a c) f) g)
    have v : (WordExpr.bin .add (.input (Reg.aux Aux.total:R)) (.numeral 1)).eval
        (fun i => value (parts true s4 t e i))=j+1 := by
      change value (wordNat j)+(WordExpr.numeral (I:=R) 1).eval _=_; rw [canonical_nat_value,numeral_eval]
    change straightEval increase (parts true s4 t e)=_
    unfold increase; rw [store_uint_evaluation,v]
    congr 1; funext i; cases i with
    | aux k => cases k <;> simp [s4,s3,s2,s1,s,j,put,Kind.dest,progress,parts,bytes_snoc,Function.update,List.append_assoc,tmp]
    | _ => rfl
end HYM072.SignedTotals
