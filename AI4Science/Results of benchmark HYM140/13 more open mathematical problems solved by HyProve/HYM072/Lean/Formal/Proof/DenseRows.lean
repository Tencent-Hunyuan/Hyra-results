import Formal.DenseRows
import Formal.Proof.SignedRows
import Formal.Proof.TIMInput
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem dense_layout (k : Section) (b : Base) (t : Bits) (q : Fraction) (n j : ℕ)
    (hn : value (b .times)=n) (hj : value (b .total)=j) :
    k.layout.write (saved b t q)=code k.pair (k.record n j q) := by
  have num (v : ℕ) : value (wordNat v)=v := canonical_nat_value _
  cases k <;> cases h : q.negative <;> simp [Section.layout,Section.record,Section.pair,saved,clean,bitField,
    code,labelBytes,Fraction.bits,FieldLayout.write,WordExpr.eval,Operation.apply,numeral_eval,hn,hj,num,h,
    show value [true]=1 by decide,show value [false]=0 by decide,List.append_assoc] <;> rfl

private theorem read (b : Base) (rest : Bits) (q : Fraction) :
    straightEval parseFraction (clean b (q.bits++rest) [])=some (saved b rest q) := by
  simp only [straightEval,parseFraction,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,
    Fraction.bits,List.append_assoc,List.cons_append,List.nil_append,clean,List.head?_cons,List.tail_cons,
    Function.update_self,Function.update_of_ne (by decide : (Reg.text:R)≠.sign),Function.update_of_ne (by decide : (Reg.text:R)≠.num),
    read_uint_code,Option.map_some,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> rfl

private theorem emit_fraction (k : Section) (b : Base) (rest : Bits) (q : Fraction) (n j : ℕ)
    (hn : value (b .times)=n) (hj : value (b .total)=j) (tmp : b .tmp=[]) :
    straightEval (emit .leftOut (by decide) k.layout) (saved b rest q)=
      some (saved (Function.update b .leftOut ((code k.pair (k.record n j q)).reverse++b .leftOut)) rest q) := by
  simp only [emit,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure,
    Function.update_self,dense_layout k b rest q n j hn hj]
  congr 1; funext i; cases i with
  | aux v => cases v <;> simp [saved,clean,Function.update,prefixed,tmp]
  | _ => rfl

theorem dense_row_step (k : Section) (b : Base) (rest : Bits) (ys : List Fraction) (q : Fraction) (n : ℕ)
    (hn : value (b .times)=n) (tmp : b .tmp=[]) :
    straightEval k.write (clean (progress b k n ys) (q.bits++rest) [])=some (clean (progress b k n (ys++[q])) rest []) := by
  let s := progress b k n ys
  let s' := Function.update s .leftOut ((code k.pair (k.record n ys.length q)).reverse++s .leftOut)
  let y := progress b k n (ys++[q])
  have e := emit_fraction k s rest q n ys.length hn (canonical_nat_value _) tmp
  have incr : straightEval SignedTotals.increase (saved s' rest q)=some (saved y rest q) := by
    have v : (WordExpr.bin .add (.input (Reg.aux Aux.total:R)) (.numeral 1)).eval (fun i => value (saved s' rest q i))=ys.length+1 := by
      change value (wordNat ys.length)+(WordExpr.numeral (I:=R) 1).eval _=_
      rw [canonical_nat_value,numeral_eval]
    unfold SignedTotals.increase; rw [store_uint_evaluation,v]
    congr 1; funext i; cases i with
    | aux l => cases l <;> simp [saved,clean,s',s,y,progress,Function.update,Section.bytes,List.mapIdx_append,List.append_assoc,tmp]
    | _ => rfl
  apply stages (stages (stages (read s rest q) e) incr)
  simp only [eraseFields,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> simp [saved,clean,Function.update,prefixed,y]

theorem dense_field_size (k : Section) (q : Fraction) (n j : ℕ) :
    (code k.pair (k.record n j q)).length≤q.bits.length+4*j+12 := by
  have u := Nat.div_le_self j n
  have v := Nat.mod_le j n
  have g (a : ℕ) := crude_uint_size a
  have zero : (uint 0).length=3 := by decide
  cases k <;> by_cases h : j/n<j%n <;>
    simp [Section.pair,Section.record,h,code,labelBytes,Fraction.bits,zero] <;>
    first | omega | (have := g (j/n+1); have := g (j%n+1); have := g (j+1); omega)
end HYM072.DenseRows
