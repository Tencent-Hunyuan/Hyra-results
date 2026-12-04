import Formal.RepeatWriter
import Formal.Proof.StraightProgram
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.RegisterAction
open BitArithmetic StackProgram Polynomial

theorem copies_length (d : Bits) (k : ℕ) : (copiesOf d k).length=k*d.length := by
  induction k with
  | zero => simp [copiesOf]
  | succ k ih => simp [copiesOf,List.replicate_succ,Nat.succ_mul] at ih ⊢; omega

private theorem repeat_body_eval [DecidableEq R] (s : Store R) (src tmp dst : R)
    (h : tmp≠dst) (ne : src≠tmp) (empty : s tmp=[]) :
    straightEval (repeatBody src tmp dst h) s=some (Function.update s dst ((s src).reverse++s dst)) := by
  simp only [straightEval,repeatBody,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,
    Function.update_self,bind,pure,Option.bind_some]
  congr 1; funext i; by_cases eq : i=tmp <;> by_cases e : i=dst <;> simp_all [Function.update,prefixed]

theorem repeated_word_program [DecidableEq R] (count src tmp dst : R) (distinct : [count,src,tmp,dst].Nodup) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (s : Store R) (B : ℕ), (∀ i,(s i).length≤B) →
    value (s count)≤B → s tmp=[] → Runs a s (repeatedStore s count src dst (value (s count))) (P.eval B) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at distinct
  obtain ⟨⟨cs,ct,cd⟩,⟨st,sd⟩,td⟩ := distinct
  obtain ⟨body,Q,compile⟩ := straight_program (repeatBody src tmp dst td)
  let W : Polynomial ℕ := X*X+X
  refine ⟨body.counted count,8*X+4+(X+1)*(Q.comp W+16*X+20),?_⟩
  intro s B width bound empty
  let data := repeatedStore s count src dst
  have init : Function.update s count []=data 0 := by
    funext i; by_cases h : i=dst <;> simp [data,repeatedStore,copiesOf,Function.update,h,Ne.symm cd]
  have run (j : ℕ) (lt : j<value (s count)) : Runs body (data j) (data (j+1)) (Q.eval (W.eval B)) := by
    have head (i : R) (n : i≠dst) (k : i≠count) : data j i=s i := by simp [data,repeatedStore,Function.update,n,k]
    have here : data j dst=(copiesOf (s src) j).reverse++s dst := Function.update_self ..
    apply compile
    · intro i; by_cases d : i=dst
      · subst i; rw [here,List.length_append,List.length_reverse,copies_length]
        have u := Nat.mul_le_mul (lt.le.trans bound) (width src)
        simpa only [W,eval_add,eval_mul,eval_X] using Nat.add_le_add u (width dst)
      · by_cases c : i=count
        · subst i; simp [data,repeatedStore,Function.update,d]
        · rw [head _ d c]; exact (width i).trans (by simp [W,eval_add,eval_mul])
    · rw [repeat_body_eval _ _ _ _ td st (by rw [head _ td (Ne.symm ct),empty])]
      rw [head _ sd (Ne.symm cs),here]
      have dup : copiesOf (s src) (j+1)=copiesOf (s src) j++s src := by
        simp [copiesOf,List.replicate_succ',List.flatten_append]
      congr 1; funext i; by_cases d : i=dst <;> simp [data,repeatedStore,Function.update,d,dup,List.append_assoc]
  obtain ⟨j,hj,r⟩ := run_counted count body s data _ init run
  have lc := width count
  have ub := Nat.mul_le_mul (Nat.add_le_add_right bound 1)
    (show Q.eval (W.eval B)+16*(s count).length+20≤Q.eval (W.eval B)+16*B+20 by omega)
  exact ⟨j,by simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_comp,eval_one]; omega,r⟩
end HYM072.RegisterAction
