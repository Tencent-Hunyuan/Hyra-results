import Formal.QuotientKernel
import Formal.Proof.LongDivision
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram

local macro "tapes_eq" : tactic => `(tactic| (funext k; cases k <;> first | rfl | simp [mulTapes,prefixed,Function.update]))

private theorem pour_to (k : MulSlot) (ks : List MulSlot) (nd : ks.Nodup) (ne : k∉ks)
    (t u : MulSlot → List Bool) (v : Control Bool) (eq : Function.update (prefixed ks (t k).reverse t) k []=u) :
    Within (pour k ks) ⟨v,t⟩ ((t k).length*(ks.length+3)+2) ⟨packBit none,u⟩ := by
  have h := pour_stack_execution k ks nd ne t v; rwa [eq] at h

private theorem test_divisor (x y out : List Bool) :
    let garbage := (subtractDigits [] y false).2.reverse
    ∃ i,i≤15*y.length+10 ∧ Executes divisorPositive ⟨packBit none,mulTapes x y [] [] [] [] [] [] out⟩ i
      ⟨(decide (0<value y),none,none),mulTapes x y [] [] [] [] garbage [] out⟩ := by
  let middle := mulTapes x [] [] [] [] y.reverse [] [] out
  let copied := mulTapes x y [] [] y [] [] [] out
  obtain ⟨i,hi,r⟩ := pour_to .digits [.temp] (by decide) (by decide) _ middle (packBit none)
    (by change Function.update (prefixed [.temp] y.reverse (mulTapes x y [] [] [] [] [] [] out)) .digits []=middle; dsimp only [middle]; tapes_eq)
  obtain ⟨j,hj,s⟩ := pour_to .temp [.digits,.duplicate] (by decide) (by decide) middle copied (packBit none)
    (by dsimp only [middle,copied]; tapes_eq)
  have frame (l r rev : List Bool) (v : Control Bool) :
      adderSlots.extend ⟨v,tapes l r rev []⟩ (mulTapes x y [] [] [] [] [] [] out)=⟨v,mulTapes x y [] l r [] rev [] out⟩ := by
    unfold Allocation.extend; congr 1; funext k; cases k <;> rfl
  have scanRun := register_allocation_execution adderSlots (mulTapes x y [] [] [] [] [] [] out)
    (compare_binary_stacks [] y [])
  simp only [frame,List.length_nil,Nat.zero_max,value] at scanRun
  refine ⟨_,?_,.seq r (.seq s scanRun)⟩
  change i≤y.length*4+2 at hi; change j≤y.reverse.length*5+2 at hj
  rw [List.length_reverse] at hj; omega

private theorem swap_frame (x y a out : List Bool) (v : Control Bool) :
    swapInputs.extend ⟨v,mulTapes x y [] a [] [] [] [] out⟩ (fun _ => [])=⟨v,mulTapes y x [] a [] [] [] [] out⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k <;> rfl

private theorem return_selected (rem : Bool) (q r out : List Bool) :
    let z := if rem then r else q
    Within (if rem then .seq (pour .factor []) (returnWord .acc) else .seq (pour .acc []) (returnWord .factor))
      ⟨packBit none,mulTapes q [] [] r [] [] [] [] out⟩ (12*(q.length+r.length+1))
        ⟨packBit none,mulTapes [] [] [] [] [] [] [] [] (z++out)⟩ := by
  cases rem
  all_goals
    let t := mulTapes q [] [] r [] [] [] [] out
  case false =>
    obtain ⟨i,hi,r₁⟩ := pour_to .acc [] (by decide) (by decide) t (mulTapes q [] [] [] [] [] [] [] out) (packBit none) (by dsimp only [t]; tapes_eq)
    obtain ⟨j,hj,r₂⟩ := pour_to .factor [.temp] (by decide) (by decide) _ (mulTapes [] [] [] [] [] q.reverse [] [] out) (packBit none)
      (by change Function.update (prefixed [.temp] q.reverse (mulTapes q [] [] [] [] [] [] [] out)) .factor []=_; tapes_eq)
    obtain ⟨k,hk,r₃⟩ := pour_to .temp [.output] (by decide) (by decide) (mulTapes [] [] [] [] [] q.reverse [] [] out) (mulTapes [] [] [] [] [] [] [] [] (q++out)) (packBit none) (by tapes_eq)
    refine ⟨_,?_,.seq r₁ (.seq r₂ r₃)⟩
    change i≤r.length*3+2 at hi; change j≤q.length*4+2 at hj; change k≤q.reverse.length*4+2 at hk
    rw [List.length_reverse] at hk; omega
  case true =>
    obtain ⟨i,hi,r₁⟩ := pour_to .factor [] (by decide) (by decide) t (mulTapes [] [] [] r [] [] [] [] out) (packBit none) (by dsimp only [t]; tapes_eq)
    obtain ⟨j,hj,r₂⟩ := pour_to .acc [.temp] (by decide) (by decide) _ (mulTapes [] [] [] [] [] r.reverse [] [] out) (packBit none)
      (by change Function.update (prefixed [.temp] r.reverse (mulTapes [] [] [] r [] [] [] [] out)) .acc []=_; tapes_eq)
    obtain ⟨k,hk,r₃⟩ := pour_to .temp [.output] (by decide) (by decide) (mulTapes [] [] [] [] [] r.reverse [] [] out) (mulTapes [] [] [] [] [] [] [] [] (r++out)) (packBit none) (by tapes_eq)
    refine ⟨_,?_,.seq r₁ (.seq r₂ r₃)⟩
    change i≤q.length*3+2 at hi; change j≤r.length*4+2 at hj; change k≤r.reverse.length*4+2 at hk
    rw [List.length_reverse] at hk; omega

theorem quotient_word_value_size (rem : Bool) (x y : List Bool) :
    value (quotientWord rem x y)=(if rem then value x%value y else value x/value y) ∧
    (quotientWord rem x y).length≤x.length+y.length+1 := by
  by_cases hv : value y=0
  · cases rem <;> simp [quotientWord,hv,value] <;> omega
  · obtain ⟨hq,hr⟩ := binary_quotient_remainder x y (Nat.pos_of_ne_zero hv)
    obtain ⟨lq,lr⟩ := division_output_sizes x y
    cases rem <;> simp [quotientWord,hv,hq,hr,lq] <;> omega

theorem quotient_kernel_execution (rem : Bool) (x y out : List Bool) :
    Within (quotientKernel rem) ⟨packBit none,mulTapes x y [] [] [] [] [] [] out⟩ (600*(x.length+y.length+2)^2)
      ⟨packBit none,mulTapes [] [] [] [] [] [] [] [] (quotientWord rem x y++out)⟩ := by
  obtain ⟨i,hi,test⟩ := test_divisor x y out
  let garbage := (subtractDigits [] y false).2.reverse
  let t := mulTapes x y [] [] [] [] garbage [] out
  obtain ⟨j,hj,clean⟩ := pour_to .rev [] (by decide) (by decide) t (mulTapes x y [] [] [] [] [] [] out)
    (decide (0<value y),none,none) (by dsimp only [t]; tapes_eq)
  change j≤garbage.length*3+2 at hj
  have len : garbage.length=y.length := by simp [garbage,subtractDigits,scan_length]
  rw [len] at hj
  have sq := Nat.le_self_pow (by decide : 2≠0) (x.length+y.length+2)
  by_cases h : 0<value y
  · let q := (divideDigits x y).1
    let r := (divideDigits x y).2
    obtain ⟨k,hk,divideRun⟩ := binary_division_execution x y out (packBit none)
    have swapped := register_allocation_execution swapInputs (fun _ => []) divideRun
    simp only [swap_frame] at swapped
    obtain ⟨l,hl,discard⟩ := pour_to .digits [] (by decide) (by decide) (mulTapes q y [] r [] [] [] [] out)
      (mulTapes q [] [] r [] [] [] [] out) (packBit none) (by tapes_eq)
    change l≤y.length*3+2 at hl
    obtain ⟨m,hm,finish⟩ := return_selected rem q r out
    have sizes := division_output_sizes x y
    change q.length=x.length ∧ r.length≤y.length+x.length at sizes
    have result : quotientWord rem x y=(if rem then r else q) := by simp [quotientWord,Nat.ne_of_gt h,q,r]
    rw [result]
    exact ⟨_,by omega,.seq test (.yes (by simpa using h) (.seq clean (.seq swapped (.seq discard finish))))⟩
  · have zero : value y=0 := by omega
    obtain ⟨l,hl,discard⟩ := pour_to .digits [] (by decide) (by decide) (mulTapes x y [] [] [] [] [] [] out)
      (mulTapes x [] [] [] [] [] [] [] out) (packBit none) (by tapes_eq)
    change l≤y.length*3+2 at hl
    obtain ⟨m,hm,finish⟩ := return_selected (!rem) x [] out
    have result : quotientWord rem x y=(if !rem then [] else x) := by cases rem <;> simp [quotientWord,zero]
    rw [result]
    exact ⟨_,by simp only [List.length_nil] at hm; omega,.seq test (.no (by simpa using h) (.seq clean (.seq discard finish)))⟩

end BitArithmetic
end HYM072
