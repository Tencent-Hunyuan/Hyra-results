import Formal.PinRows
import Formal.Proof.PinArithmetic
import Formal.Proof.CanonicalRegister
import Formal.Proof.WeightFields
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary PinArithmetic Polynomial

private theorem raw_fields (p scaled : Bool) (b : Base) (t : Bits) (e : Entry) :
    (rawCoeff scaled).write (parts p b t e)=(if scaled then scaledFraction e.1 else e.1).bits := by
  have v (k : ℕ) : value (payload k).reverse=k := canonical_nat_value k
  cases scaled <;> cases s : e.1.negative <;> simp [rawCoeff,bitField,FieldLayout.write,WordExpr.eval,Operation.apply,
    numeral_eval,parts,s,v,Fraction.bits,scaledFraction,value]

theorem dump (d : Aux) (ne : Aux.tmp≠d) (f : FieldLayout R) (p : Bool) (b : Base) (t : Bits) (e : Entry) (ht : b .tmp=[]) :
    straightEval (emit d ne f) (parts p b t e)=
    some (parts p (Function.update b d ((f.write (parts p b t e)).reverse++b d)) t e) := by
  simp only [emit,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure,Function.update_self]
  congr 1; funext i; cases i <;> first | rfl | rename_i k
  by_cases h : k=d
  · subst k; simp [Function.update,parts,prefixed,ne.symm]
  · by_cases x : k=.tmp <;> simp [Function.update,parts,prefixed,h,x,ht,ne]

theorem write_active_field (p : Bool) (b : Base) (t : Bits) (e : Entry) (n j : ℕ) (l c : Bits)
    (sz : value (b .times)=n) (tmp : b .tmp=[]) :
    straightEval activeStep (parts p (buffers b j l c) t e)=
      some (parts p (buffers b (j+1) ((code false e).reverse++l) ((code true (crossRecord n j e)).reverse++c)) t e) := by
  let x := buffers b j l c
  let y := Function.update x .leftOut ((code false e).reverse++l)
  let z := Function.update y .rightOut ((code true (crossRecord n j e)).reverse++c)
  have uu (a : Base) : value (parts p a t e .u)=e.2.1 := canonical_nat_value _
  have head : activeSingle.write (parts p x t e)=code false e := by
    change (rawCoeff false).write _++uint (value _)=_
    rw [raw_fields,uu]; simp [code,labelBytes]
  have mid : newBond.write (parts p y t e)=code true (crossRecord n j e) := by
    change (rawCoeff true).write _++(uint (value _)++uint (value (b .times)+value (wordNat j)))=_
    rw [raw_fields,uu,sz,canonical_nat_value]; rfl
  have a := dump .leftOut (by decide) activeSingle p x t e tmp
  have htmp : y .tmp=[] := tmp
  have d := dump .rightOut (by decide) newBond p y t e htmp
  rw [head] at a
  rw [mid] at d
  change straightEval _ _=some (parts p y t e) at a
  change straightEval _ _=some (parts p z t e) at d
  have vv : (WordExpr.bin .add (.input (Reg.aux Aux.total : R)) (.numeral 1)).eval
      (fun i => value (parts p z t e i))=j+1 := by
    change value (wordNat j)+(WordExpr.numeral (I:=R) 1).eval _=_
    rw [canonical_nat_value,numeral_eval]
  simp only [activeStep,straightEval,List.foldlM_append] at a d ⊢
  rw [a]
  simp only [bind,Option.bind_some]
  rw [d]
  simp only [Option.bind_some]
  change straightEval (storeUInt (.aux .tmp) (.aux .total) (by decide : (Reg.aux Aux.tmp : R)≠.aux .total)
    (.bin .add (.input (.aux .total)) (.numeral 1))) (parts p z t e)=_
  rw [store_uint_evaluation,vv]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> first | rfl | exact tmp.symm

theorem write_original_bond (b : Base) (t : Bits) (e : Entry) (tmp : b .tmp=[]) :
    straightEval addBond (parts true b t e)=
      some (parts true (Function.update b .label ((code true e).reverse++b .label)) t e) := by
  have lay : originalBond.write (parts true b t e)=code true e := by
    change (rawCoeff false).write _++(uint (value (wordNat e.2.1))++uint (value (wordNat e.2.2)))=_
    rw [raw_fields,canonical_nat_value,canonical_nat_value]; rfl
  simpa only [addBond,lay] using dump .label (by decide) originalBond true b t e tmp
end HYM072.PinRows
