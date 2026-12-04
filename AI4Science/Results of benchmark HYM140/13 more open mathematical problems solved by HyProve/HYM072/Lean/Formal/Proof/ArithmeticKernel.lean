import Formal.ArithmeticKernel
import Formal.Proof.QuotientKernel
import Formal.Proof.BinaryProduct
import Formal.Proof.BinaryDifference
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram

private theorem frame (x y buf out : List Bool) (v : Control Bool) :
    kernelSlots.extend ⟨v,tapes x y buf out⟩ (fun _ => [])=⟨v,mulTapes x y [] [] [] [] buf [] out⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k <;> rfl

theorem kernel_value_and_size (op : Operation) (x y : List Bool) :
    value (op.result x y)=op.apply (value x) (value y) ∧ (op.result x y).length≤3*(x.length+y.length+1) := by
  cases op with
  | div | mod =>
    first | (obtain ⟨v,l⟩ := quotient_word_value_size false x y; exact ⟨v,l.trans (by omega)⟩)
          | (obtain ⟨v,l⟩ := quotient_word_value_size true x y; exact ⟨v,l.trans (by omega)⟩)
  | sub =>
    obtain ⟨h,e⟩ := subtract_digits_value x y false
    have len := scan_length binaryDifference (max x.length y.length) false x y
    change (subtractDigits x y false).2.length=_ at len
    cases flag : (subtractDigits x y false).1 <;>
      simp [Operation.result,Operation.apply,flag,value,len] at * <;> omega
  | add => exact ⟨by simpa [Operation.result,Operation.apply] using sum_digits_value x y false,
      (sum_digits_size x y).trans (by omega)⟩
  | mul => exact ⟨product_digits_value x y,(product_digits_size x y).trans (by omega)⟩
  | lt =>
    have h := (subtract_digits_value x y false).2
    have e : (subtractDigits x y false).1=decide (value x<value y) := by cases p : (subtractDigits x y false).1 <;> simp_all
    simp [Operation.result,Operation.apply,value,e]; omega

theorem arithmetic_kernel_execution (op : Operation) (x y out : List Bool) :
    Within op.kernel ⟨packBit none,initial x y out⟩ (600*(x.length+y.length+2)^2)
      ⟨packBit none,initial [] [] (op.result x y++out)⟩ := by
  cases op with
  | div => exact quotient_kernel_execution false x y out
  | mod => exact quotient_kernel_execution true x y out
  | sub =>
    let w := (subtractDigits x y false).2
    let flag := (subtractDigits x y false).1
    have scanRun := register_allocation_execution kernelSlots (fun _ => [])
      (binary_scan_execution binaryDifference x y [] out (false,none,none))
    simp only [frame,List.append_nil] at scanRun
    let t := mulTapes [] [] [] [] [] [] w.reverse [] out
    have len : w.length=max x.length y.length := scan_length binaryDifference _ _ _ _
    have limit : max x.length y.length≤x.length+y.length := by omega
    have sq := Nat.le_self_pow (by decide : 2≠0) (x.length+y.length+2)
    cases h : flag
    · have c := pour_stack_execution MulSlot.rev [.output] (by decide) (by decide) t (flag,none,none)
      have eq : Function.update (prefixed [.output] w.reverse.reverse t) .rev []=initial [] [] (w++out) := by
        funext k; cases k <;> first | rfl | simp [t,initial,mulTapes,prefixed,Function.update]
      change Within _ _ (w.reverse.length*4+2) ⟨_,Function.update (prefixed [.output] w.reverse.reverse t) MulSlot.rev []⟩ at c
      rw [eq,List.length_reverse,len] at c
      obtain ⟨m,hm,finish⟩ := c
      change (subtractDigits x y false).1=false at h
      simp only [Operation.result,h,ite_false,Bool.false_eq_true]
      exact ⟨_,by omega,.seq scanRun (.no h finish)⟩
    · have c := pour_stack_execution MulSlot.rev [] (by decide) (by decide) t (flag,none,none)
      have eq : Function.update (prefixed [] w.reverse.reverse t) .rev []=initial [] [] out := by
        funext k; cases k <;> rfl
      change Within _ _ (w.reverse.length*3+2) ⟨_,Function.update (prefixed [] w.reverse.reverse t) MulSlot.rev []⟩ at c
      rw [eq,List.length_reverse,len] at c
      obtain ⟨m,hm,finish⟩ := c
      change (subtractDigits x y false).1=true at h
      simp only [Operation.result,h,ite_true,List.nil_append]
      exact ⟨_,by omega,.seq scanRun (.yes h finish)⟩
  | add =>
    have r := register_allocation_execution kernelSlots (fun _ => []) (binary_addition_execution x y out false)
    simp only [frame] at r
    refine ⟨_,?_,r⟩
    nlinarith only [Nat.le_max_left x.length y.length,show max x.length y.length≤x.length+y.length by omega]
  | mul =>
    obtain ⟨m,hm,r⟩ := binary_multiplication_execution x y out (packBit none)
    let o := productDigits x y++out
    have c := pour_stack_execution MulSlot.factor [] (by decide) (by decide) (initial x [] o) (packBit none)
    have final : Function.update (prefixed [] x.reverse (initial x [] o)) .factor []=initial [] [] o := by
      funext k; cases k <;> rfl
    change Within _ _ (x.length*3+2) ⟨_,Function.update (prefixed [] x.reverse (initial x [] o)) MulSlot.factor []⟩ at c
    rw [final] at c
    obtain ⟨j,hj,endRun⟩ := c
    have sq := Nat.le_self_pow (by decide : 2≠0) (x.length+y.length+2)
    exact ⟨_,by omega,.seq r endRun⟩
  | lt =>
    let w := max x.length y.length
    let d := (subtractDigits x y false).2.reverse
    let flag := (subtractDigits x y false).1
    have h := binary_scan_execution binaryDifference x y [] out (false,none,none)
    have scanRun := register_allocation_execution kernelSlots (fun _ => []) h
    simp only [frame,List.append_nil] at scanRun
    let t := mulTapes [] [] [] [] [] [] d [] out
    have p := Executes.step (Op.push MulSlot.output (Prod.fst : Control Bool → Bool)) ⟨(flag,none,none),t⟩
    have eq : Function.update t .output (flag::out)=mulTapes [] [] [] [] [] [] d [] (flag::out) := by
      funext k; cases k <;> rfl
    change Executes _ _ 1 ⟨(flag,none,none),Function.update t .output (flag::out)⟩ at p
    rw [eq] at p
    let after := mulTapes [] [] [] [] [] [] d [] (flag::out)
    have c := pour_stack_execution MulSlot.rev [] (by decide) (by decide) after (flag,none,none)
    have endEq : Function.update (prefixed [] d.reverse after) .rev []=initial [] [] (flag::out) := by
      funext k; cases k <;> rfl
    change Within _ _ (d.length*3+2) ⟨_,Function.update (prefixed [] d.reverse after) MulSlot.rev []⟩ at c
    rw [endEq] at c
    obtain ⟨m,hm,clear⟩ := c
    refine ⟨_,?_,.seq scanRun (.seq p clear)⟩
    have len (k : ℕ) (v : Bool) (a b : List Bool) : (scanned binaryDifference k v a b).2.length=k := by
      induction k generalizing v a b with
      | zero => rfl
      | succ k ih => simp only [scanned,List.length_cons]; rw [ih]
    have dw : d.length=max x.length y.length := by simp [d,subtractDigits,len]
    rw [dw] at hm
    nlinarith only [hm,show max x.length y.length≤x.length+y.length by omega]

end BitArithmetic
end HYM072
