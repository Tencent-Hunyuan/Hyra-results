import Formal.FieldWriter
import Formal.Proof.BinaryWriter
import Formal.Proof.RatioExpressions
import Formal.Proof.StateAllocation
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram Polynomial Encoding
variable {I : Type} [DecidableEq I]

private def registers (W : Type) (x : I → Bits) (word out : Bits) : Port I (W ⊕ BinaryWriter.Slot) → Bits
  | .input i => x i
  | .output => out
  | .work (.inr .input) => word
  | .work _ => []

private theorem expr_frame (W : Type) (x : I → Bits) (w out : Bits) :
    (expressionInput I W).extend ⟨packBit none,bank x w⟩ (bank x out)=⟨packBit none,registers W x w out⟩ := by
  unfold Allocation.extend; congr 1; funext j; cases j with
  | work s => rcases s with j|s <;> first | rfl | cases s <;> rfl
  | input | output => rfl

private theorem encoder_frame (W : Type) (x : I → Bits) (w out : Bits) :
    (encoderPorts I W).extend (encoderControl.mem ⟨none,BinaryWriter.tapes w [] [] out⟩) (bank x [])=
      ⟨packBit none,registers W x w out⟩ := by
  unfold Allocation.extend; congr 1; funext j; cases j with
  | work s => rcases s with j|s <;> first | rfl | cases s <;> rfl
  | input | output => rfl

private theorem empty_frame (W : Type) (x : I → Bits) (o : Bits) :
    registers W x [] o=bank x o := by
  funext j; cases j with
  | work s => rcases s with j|s <;> first | rfl | cases s <;> rfl
  | input | output => rfl

private theorem write_uint (e : WordExpr I) : Nonempty (FieldWriter I (FieldLayout.uint e).write) := by
  let start := e.program.allocate (expressionInput I e.workspace)
  let finish := (BinaryWriter.encodeWord.allocateState encoderControl).allocate (encoderPorts I e.workspace)
  refine ⟨{W:=e.workspace ⊕ BinaryWriter.Slot, finite:=inferInstance,eq:=inferInstance,code:=.seq start finish,
           time:=e.bounds.2+17*(e.bounds.1+1)+12,correct:=?_}⟩
  intro x L h out
  obtain ⟨eq,len,i,hi,run⟩ := word_expression_correct e x L h []
  simp only [List.append_nil] at run
  have first := register_allocation_execution (expressionInput I e.workspace) (bank x out) run
  simp only [expr_frame] at first
  obtain ⟨j,hj,write⟩ := BinaryWriter.word_uint_serialization (e.digits x) out none
  have last := register_allocation_execution (encoderPorts I e.workspace) (bank x []) (control_state_allocation encoderControl write)
  simp only [encoder_frame,empty_frame,eq] at last first
  exact ⟨_,by simp [eval_add,eval_mul]; omega,.seq first last⟩

private theorem side_frame (a : Allocation W U) (x : I → Bits) (o : Bits) :
    (fieldSide a).extend ⟨packBit none,bank x o⟩ (fun _ => [])=⟨packBit none,bank x o⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k with
  | input | output => rfl
  | work j => cases h : a.source j <;> simp [fieldSide,bank,h]

private theorem write_append {f g : (I → Bits) → Bits} (F : FieldWriter I f) (G : FieldWriter I g) :
    Nonempty (FieldWriter I (fun x => f x++g x)) := by
  let a := fieldSide (I:=I) (WordWriter.leftBank F.W G.W)
  let b := fieldSide (I:=I) (WordWriter.rightBank F.W G.W)
  refine ⟨{W:=F.W ⊕ G.W,finite:=inferInstance,eq:=inferInstance,code:=.seq (G.code.allocate b) (F.code.allocate a),
           time:=G.time+F.time,correct:=?_}⟩
  intro x L h out
  obtain ⟨i,hi,r⟩ := G.correct x L h out
  obtain ⟨j,hj,s⟩ := F.correct x L h (g x++out)
  have first := register_allocation_execution b (fun _ => []) r
  have last := register_allocation_execution a (fun _ => []) s
  simp only [a,b,side_frame] at first last
  exact ⟨i+j,by simp [eval_add]; omega,by simpa only [List.append_assoc] using Executes.seq first last⟩

theorem field_layout_polynomial (f : FieldLayout I) : Nonempty (FieldWriter I f.write) := by
  induction f with
  | uint e => exact write_uint e
  | literal w =>
    let e : WordExpr I := .constant w
    exact ⟨{W:=e.workspace,finite:=inferInstance,eq:=inferInstance,code:=e.program,time:=e.bounds.2,
            correct:=fun x L h out => (word_expression_correct e x L h out).2.2}⟩
  | compare p q =>
    let e := WordExpr.bin .lt p q
    refine ⟨{W:=e.workspace,finite:=inferInstance,eq:=inferInstance,code:=e.program,time:=e.bounds.2,correct:=?_}⟩
    intro x L h out
    have r := word_expression_correct e x L h out
    let bit := (subtractDigits (p.digits x) (q.digits x) false).1
    have shape : e.digits x=[bit] := rfl
    have v := r.1
    rw [shape] at v
    change value [bit]=(decide (p.eval (fun i => value (x i))<q.eval (fun i => value (x i)))).toNat at v
    simp only [value,mul_zero,add_zero] at v
    have eq : bit=decide (p.eval (fun i => value (x i))<q.eval (fun i => value (x i))) := by
      have inj (a b : Bool) (eq : a.toNat=b.toNat) : a=b := by cases a <;> cases b <;> simp_all
      exact inj _ _ v
    simpa only [FieldLayout.write,shape,eq] using r.2.2
  | append a b ia ib => exact write_append ia.some ib.some

end BitArithmetic
end HYM072
