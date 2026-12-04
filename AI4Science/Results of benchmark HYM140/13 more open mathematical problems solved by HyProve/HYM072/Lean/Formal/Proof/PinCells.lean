import Formal.PinCells
import Formal.Proof.PinRows
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary Polynomial

private theorem prefix_succ (n W j : ℕ) : pinPrefix n W (j+1)=pinPrefix n W j++pinCell n W j := by
  simp [pinPrefix,List.range_succ]
private theorem one_pin (n W j : ℕ) (b : Base) (t : Bits) (size : value (b .times)=n)
    (pin : value (b .scale)=W) (tmp : b .tmp=[]) :
    straightEval pinStep (clean (pinProgress n W b j) t [])=some (clean (pinProgress n W b (j+1)) t []) := by
  let s := clean (pinProgress n W b j) t []
  let bytes := pinCell n W j
  let x := Function.update s (.aux .leftOut) (bytes.reverse++s (.aux .leftOut))
  let expr : WordExpr R := .bin .add (.input (.aux .singles)) (.numeral 1)
  have layout : pinLayout.write s=bytes := by
    change [false]++(uint (value (b .scale))++(uint 1++uint (value (b .times)+value (wordNat j))))=_
    rw [pin,size,canonical_nat_value]; simp [bytes,pinCell,integerField,Fraction.bits,List.append_assoc]
  have d : straightEval (emit .leftOut (by decide) pinLayout) s=some x := by
    simp only [straightEval,emit,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure,Function.update_self,layout]
    congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> first | rfl | exact tmp.symm
  have val : expr.eval (fun i => value (x i))=j+1 := by
    change value (wordNat j)+(WordExpr.numeral (I:=R) 1).eval _=_
    rw [canonical_nat_value,numeral_eval]
  have computed := store_uint_evaluation (.aux .tmp) (.aux .singles) (by decide : (Reg.aux Aux.tmp:R)≠.aux .singles) expr x
  rw [val] at computed
  have joined : straightEval pinStep s=some (Function.update (Function.update x (.aux .tmp) []) (.aux .singles) (wordNat (j+1))) := by
    unfold pinStep straightEval; rw [List.foldlM_append]; change (straightEval _ s).bind _=_; rw [d]; exact computed
  rw [joined]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> first | rfl | exact tmp.symm |
    simp [x,s,bytes,clean,pinProgress,pinRegister,prefix_succ,Function.update,List.append_assoc]

private theorem pin_prefix_width (n W k B : ℕ) (nB : n≤B) (kB : k≤B) (wB : (wordNat W).length≤B) :
    (pinPrefix n W k).length≤k*(6*B+12) := by
  induction k with
  | zero => simp [pinPrefix]
  | succ k ih =>
    have l := ih (by omega)
    have last := crude_uint_size (n+k)
    have ww : (payload W).length≤B := by simpa [wordNat] using wB
    have s : (pinCell n W k).length≤6*B+12 := by
      have one : (uint 1).length=4-1 := by decide
      simp only [pinCell,integerField,Fraction.bits,List.length_append,List.length_singleton,one]
      rw [uint_size W]; omega
    rw [prefix_succ,List.length_append,Nat.succ_mul]; omega

theorem pinned_ancilla_list : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n W m B : ℕ) (t : Bits),
    (∀ i,(b i).length≤B) → t.length≤B → n≤B → m≤B → (wordNat W).length≤B →
    value (b .times)=n → value (b .scale)=W → b .tmp=[] →
    Runs a (clean (pinProgress n W b 0) t (wordNat m)) (clean (pinProgress n W b m) t []) (P.eval B) := by
  obtain ⟨step,F,compiled⟩ := straight_program pinStep
  let U : Polynomial ℕ := 16*(Polynomial.X+1)^2
  refine ⟨step.counted .count,8*(Polynomial.X+1)+4+(Polynomial.X+1)*(F.comp U+16*(Polynomial.X+1)+20),?_⟩
  intro b n W m B t bb tb nB mB wB size pin tmp
  let s := clean (pinProgress n W b 0) t (wordNat m)
  let states := fun j => clean (pinProgress n W b j) t []
  have init : Function.update s .count []=states 0 := by funext i; cases i <;> rfl
  have cnt : value (s .count)=m := canonical_nat_value _
  have each (j : ℕ) (h : j<value (s .count)) : Runs step (states j) (states (j+1)) (F.eval (U.eval B)) := by
    rw [cnt] at h; have jB : j≤B := by omega
    have large : B+1≤U.eval B := by simp only [U,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat]; nlinarith
    have w (i : R) : (states j i).length≤U.eval B := by
      cases i <;> first | exact Nat.zero_le _ | exact tb.trans (by omega) | rename_i k
      have cap := pin_prefix_width n W j B nB jB wB
      have old := bb .leftOut
      have jlen := canonical_nat_width j
      have mul := Nat.mul_le_mul_right (6*B+12) jB
      cases k <;> first | exact (bb _).trans (by omega) |
        (simp only [states,clean,pinProgress,pinRegister,Function.update_self,List.length_append,List.length_reverse,
          Function.update_of_ne (by decide : Aux.singles≠.leftOut),U,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat]; nlinarith)
    exact compiled _ _ _ w (one_pin n W j b t size pin tmp)
  have loop := run_counted .count step s states (F.eval (U.eval B)) init each
  rw [cnt] at loop
  obtain ⟨k,h,r⟩ := loop
  have sizeC : (s .count).length≤B+1 := (canonical_nat_width m).trans (by omega)
  have big := Nat.mul_le_mul (Nat.add_le_add_right mB 1)
    (show F.eval (U.eval B)+16*(s .count).length+20≤F.eval (U.eval B)+16*(B+1)+20 by omega)
  exact ⟨k,by simp only [eval_add,eval_mul,eval_X,eval_comp,eval_ofNat,eval_one]; omega,r⟩
end HYM072.PinRows
