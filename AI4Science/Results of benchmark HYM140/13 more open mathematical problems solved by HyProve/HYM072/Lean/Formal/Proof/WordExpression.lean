import Formal.WordExpression
import Formal.Proof.ArithmeticKernel
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram Polynomial
variable {I : Type} [DecidableEq I]

private def registers (A B : Type) (x : I → List Bool) (out l r : List Bool) : Port I (Joint A B) → List Bool
  | .input i => x i
  | .output => out
  | .work (.inr (.inr .factor)) => l
  | .work (.inr (.inr .digits)) => r
  | .work _ => []

private theorem left_frame (A B : Type) (x : I → List Bool) (out l : List Bool) (v : Control Bool) :
    (leftPorts I A B).extend ⟨v,bank x l⟩ (bank x out)=⟨v,registers A B x out l []⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work w => rcases w with a|(b|s) <;> first | rfl | cases s <;> rfl

private theorem right_frame (A B : Type) (x : I → List Bool) (out l r : List Bool) (v : Control Bool) :
    (rightPorts I A B).extend ⟨v,bank x r⟩ (registers A B x out l [])=⟨v,registers A B x out l r⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work w => rcases w with a|(b|s) <;> first | rfl | cases s <;> rfl

private theorem op_frame (A B : Type) (x : I → List Bool) (out l r : List Bool) (v : Control Bool) :
    (arithmeticPorts I A B).extend ⟨v,initial l r out⟩ (bank x [])=⟨v,registers A B x out l r⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work w => rcases w with a|(b|s) <;> first | rfl | cases s <;> rfl

private theorem empty_bank (A B : Type) (x : I → List Bool) (out : List Bool) :
    registers A B x out [] []=bank x out := by
  funext j; cases j with
  | input | output => rfl
  | work w => rcases w with a|(b|s) <;> first | rfl | cases s <;> rfl

private theorem literal_steps (xs out : List Bool) (x : I → List Bool) :
    Executes (literalProgram (W:=Empty) xs) ⟨packBit none,bank x out⟩ (xs.length+1)
      ⟨packBit none,bank x (xs++out)⟩ := by
  induction xs with
  | nil => exact .step (.load (fun _ => packBit none)) _
  | cons b xs ih =>
    have r := Executes.step (Op.push (Port.output : Port I Empty) (fun _ : Control Bool => b)) ⟨packBit none,bank x (xs++out)⟩
    have eq : Function.update (bank (W:=Empty) x (xs++out)) .output (b::(xs++out))=bank x ((b::xs)++out) := by
      funext j; cases j <;> rfl
    change Executes _ _ 1 ⟨packBit none,Function.update (bank (W:=Empty) x (xs++out)) .output (b::(xs++out))⟩ at r
    rw [eq] at r; exact .seq ih r

private theorem copy_input (i : I) (x : I → List Bool) (out : List Bool) :
    Within (WordExpr.input i).program ⟨packBit none,bank x out⟩ (9*(x i).length+4)
      ⟨packBit none,bank x (x i++out)⟩ := by
  let a := bank (W:=Unit) x out
  let b := Function.update (prefixed [.work ()] (x i).reverse a) (.input i) []
  have r := pour_stack_execution (Port.input i) [.work ()] (by simp) (by simp) a (packBit none)
  have t := pour_stack_execution (Port.work ()) [.input i,.output] (by simp) (by simp) b (packBit none)
  have atTmp : b (.work ())=(x i).reverse := by simp [b,a,prefixed,bank,Function.update]
  have final : Function.update (prefixed [.input i,.output] (b (.work ())).reverse b) (.work ()) []=bank x (x i++out) := by
    rw [atTmp,List.reverse_reverse]; funext j
    cases j with
    | input j => by_cases eq : j=i <;> simp [eq,b,a,prefixed,bank,Function.update]
    | output => simp [b,a,prefixed,bank,Function.update]
    | work w => cases w; rfl
  rw [final] at t
  obtain ⟨m,hm,run⟩ := r; obtain ⟨n,hn,tail⟩ := t
  change m≤(x i).length*4+2 at hm
  change n≤(b (.work ())).length*5+2 at hn
  rw [atTmp,List.length_reverse] at hn
  exact ⟨_,by omega,.seq run tail⟩

theorem word_expression_correct (e : WordExpr I) (x : I → List Bool) (L : ℕ) (bound : ∀ i,(x i).length≤L)
    (out : List Bool) :
    value (e.digits x)=e.eval (fun i => value (x i)) ∧ (e.digits x).length≤e.bounds.1.eval L ∧
    Within e.program ⟨packBit none,bank x out⟩ (e.bounds.2.eval L) ⟨packBit none,bank x (e.digits x++out)⟩ := by
  induction e generalizing out with
  | constant bits => exact ⟨rfl,by simp [WordExpr.digits,WordExpr.bounds],_,by simp [WordExpr.bounds],literal_steps bits out x⟩
  | input i =>
    obtain ⟨s,hs,h⟩ := copy_input i x out
    refine ⟨rfl,by simpa [WordExpr.digits,WordExpr.bounds] using bound i,s,?_,h⟩
    simp [WordExpr.bounds,eval_add,eval_mul]; have le := bound i; omega
  | bin op p q ih jh =>
    obtain ⟨pv,psize,prun⟩ := ih []
    obtain ⟨qv,qsize,qrun⟩ := jh []
    simp only [List.append_nil] at prun qrun
    have r := register_allocation_bound (leftPorts I p.workspace q.workspace) (bank x out) prun
    simp only [left_frame] at r
    have s := register_allocation_bound (rightPorts I p.workspace q.workspace) (registers _ _ x out (p.digits x) []) qrun
    simp only [right_frame] at s
    have t := register_allocation_bound (arithmeticPorts I p.workspace q.workspace) (bank x [])
      (arithmetic_kernel_execution op (p.digits x) (q.digits x) out)
    simp only [op_frame] at t
    have h := kernel_value_and_size op (p.digits x) (q.digits x)
    refine ⟨by simp [WordExpr.digits,WordExpr.eval,h.1,pv,qv],?_,?_⟩
    · change (op.result _ _).length≤_
      simp [WordExpr.bounds,eval_add,eval_mul]; omega
    · obtain ⟨i,hi,ri⟩ := r; obtain ⟨j,hj,rj⟩ := s; obtain ⟨k,hk,rk⟩ := t
      rw [empty_bank] at ri rk
      refine ⟨_,?_,.seq ri (.seq rj rk)⟩
      simp [WordExpr.bounds,eval_add,eval_mul,eval_pow]
      have upper : 600*((p.digits x).length+(q.digits x).length+2)^2 ≤ 600*(p.bounds.1.eval L+q.bounds.1.eval L+2)^2 := by gcongr
      omega

end BitArithmetic
end HYM072
