import Formal.BinaryCounter
import Formal.Proof.BinaryDifference
import Formal.Proof.RegisterProgram
import Mathlib.Tactic

namespace HYM072
namespace BitArithmetic
open StackProgram

private theorem exchange_frame (w z : List Bool) (s : Control Bool) :
    counterExchange.extend ⟨s,tapes [] [] w z⟩ (fun _ => [])=⟨s,tapes z [] w []⟩ := by
  unfold Allocation.extend; congr 1; funext i; cases i <;> rfl

theorem binary_decrement (x : List Bool) (v : Control Bool) :
    ∃ y : List Bool, y.length=x.length ∧
      (value x>0 → value y+1=value x) ∧
      Executes decrement ⟨v,tapes x [] [] []⟩ (8*x.length+6)
        ⟨(decide (value x=0),none,none),tapes y [] [] []⟩ := by
  let r := subtractDigits x [] true
  have len : r.2.length=x.length := by simpa [r,subtractDigits] using scan_length binaryDifference (max x.length 0) true x []
  have cert := subtract_digits_value x [] true
  change value r.2+0+1=value x+2^(max x.length 0)*r.1.toNat ∧ (r.1=true ↔ value x<0+1) at cert
  have borrow : r.1=decide (value x=0) := by cases h : r.1 <;> simp_all <;> omega
  refine ⟨r.2,len,?_,?_⟩
  · intro pos; have h := cert.1; rw [borrow,decide_eq_false (by omega : ¬value x=0)] at h; simpa using h
  · have beginRun := Executes.step (Op.load (K:=Slot) (fun _ : Control Bool => (true,none,none))) ⟨v,tapes x [] [] []⟩
    have scanRun := binary_scan_execution binaryDifference x [] [] [] (true,none,none)
    change Executes _ _ (5*(max x.length 0)+3) ⟨(r.1,none,none),tapes [] [] (r.2.reverse++[]) []⟩ at scanRun
    simp only [Nat.max_zero,List.append_nil] at scanRun
    have finish := register_allocation_execution counterExchange (fun _ => [])
      (drain_reverse_execution r.2.reverse [] ((r.1,none,none) : Control Bool))
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse,exchange_frame,len] at finish
    have all := Executes.seq beginRun (Executes.seq scanRun finish)
    rw [← borrow,show 8*x.length+6=1+((5*x.length+3)+(3*x.length+2)) by omega]
    exact all

end BitArithmetic
end HYM072
