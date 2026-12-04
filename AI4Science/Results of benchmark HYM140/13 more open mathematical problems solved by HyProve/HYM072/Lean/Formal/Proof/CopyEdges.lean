import Formal.CopyEdges
import Formal.Proof.StraightProgram
import Formal.Proof.GraphSize
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CopyEdges
open RegisterAction StackProgram BitArithmetic Encoding Polynomial

private theorem step_eval (base : Aux → Bits) (offset acc tail : Bits) (e : EdgeLabel) :
    straightEval step (store base (edgeField.write e++tail) [] offset acc)=
      some (store base tail [] offset ((edgeField.write (translated (value offset) e)).reverse++acc)) := by
  obtain ⟨u,v⟩ := e
  have val (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  change _=some _
  simp only [straightEval,step,List.foldlM_cons,List.foldlM_nil,Instruction.eval,
    edgeField,Encoding.Field.pair,intField,List.append_assoc,store,read_uint_code,Function.update_self,Function.update_of_ne (by decide : Reg.text≠Reg.u),Option.map_some,
    bind,Option.bind_some,pure,replacePair,FieldLayout.write,edgeLayout,WordExpr.eval,Operation.apply]
  congr 1; funext k; cases k <;> simp [Function.update,prefixed,store,translated,edgeField,
    Encoding.Field.pair,intField,edgeLayout,FieldLayout.write,WordExpr.eval,Operation.apply,read_uint_code,val,List.append_assoc]

theorem encoded_bound (offset B : ℕ) (es : List EdgeLabel) (off : offset≤B)
    (bound : ∀ e∈es,e.1≤B ∧ e.2≤B) : (encoded offset es).length≤es.length*(8*B+6) := by
  induction es with
  | nil => simp [encoded]
  | cons e es ih =>
    have ⟨u,v⟩ := bound e List.mem_cons_self
    have rest := ih (fun e h => bound e (List.mem_cons_of_mem _ h))
    have h₁ := crude_uint_size (offset+e.1); have h₂ := crude_uint_size (offset+e.2)
    change ((uint (offset+e.1)++uint (offset+e.2))++encoded offset es).length≤_
    simp only [List.length_append,List.length_cons]; rw [Nat.succ_mul es.length]; omega

theorem translated_edge_list_program :
    ∃ a : Action Reg,∃ P : Polynomial ℕ,∀ (base : Aux → Bits) (es : List EdgeLabel) (tail offset acc count : Bits) (B : ℕ),
    (∀ k,(base k).length≤B) → (es.flatMap edgeField.write++tail).length≤B → acc.length≤B → offset.length≤B →
    count.length≤B → value offset≤B → es.length≤B → (∀ e∈es,e.1≤B ∧ e.2≤B) → value count=es.length →
    Runs a (store base (es.flatMap edgeField.write++tail) count offset acc)
      (store base tail [] offset ((encoded (value offset) es).reverse++acc)) (P.eval B) := by
  obtain ⟨body,Q,compile⟩ := straight_program step
  let T : Polynomial ℕ := X*(8*X+6)+X
  let P := 8*X+4+(X+1)*(Q.comp T+16*X+20)
  refine ⟨body.counted .remaining,P,?_⟩
  intro base es tail off acc cnt B baseBound textBound accBound offLen cntBound offBound nBound labels counted
  let txt := fun j => (es.drop j).flatMap edgeField.write++tail
  let buf := fun j => (encoded (value off) (es.take j)).reverse++acc
  let data := fun j => store base (txt j) [] off (buf j)
  let start := store base (txt 0) cnt off acc
  have init : Function.update start .remaining []=data 0 := by
    funext k; cases k <;> simp [start,data,txt,buf,encoded,store,Function.update]
  have one (j : ℕ) (lt : j<value (start .remaining)) : Runs body (data j) (data (j+1)) (Q.eval (T.eval B)) := by
    have hj : j<es.length := by change j<value cnt at lt; omega
    let e := es[j]
    have front : txt j=edgeField.write e++txt (j+1) := by unfold txt; rw [List.drop_eq_getElem_cons hj,List.flatMap_cons,List.append_assoc]
    have back : buf (j+1)=(edgeField.write (translated (value off) e)).reverse++buf j := by
      unfold buf encoded; rw [List.take_succ_eq_append_getElem hj,List.flatMap_append]; simp [e,List.append_assoc]
    apply compile
    · have le : (es.take j).length ≤ B := by simp only [List.length_take]; omega
      have grow := encoded_bound (value off) B (es.take j) offBound (fun e h => labels e ((List.take_sublist j es).subset h))
      have more := Nat.mul_le_mul_right (8*B+6) le
      have split := congrArg (fun l : List EdgeLabel => (l.flatMap edgeField.write++tail).length) (List.take_append_drop j es)
      simp only [List.flatMap_append,List.length_append] at split textBound
      have budget : B≤T.eval B := by simp [T,eval_add,eval_mul]
      intro k; cases k <;> simp only [data,store,txt,buf,List.length_append,List.length_reverse,List.length_nil,T,eval_add,eval_mul,eval_X,eval_ofNat] <;>
        first | (rename_i z; have hz := baseBound z; omega) | omega
    · dsimp only [data]; rw [front,back]; apply step_eval
  obtain ⟨j,hj,r⟩ := run_counted .remaining body start data (Q.eval (T.eval B)) init one
  change j≤8*cnt.length+4+(value cnt+1)*(Q.eval (T.eval B)+16*cnt.length+20) at hj
  have time := Nat.mul_le_mul (Nat.add_le_add_right (counted ▸ nBound : value cnt≤B) 1)
    (show Q.eval (T.eval B)+16*cnt.length+20≤Q.eval (T.eval B)+16*B+20 by omega)
  refine ⟨j,by simp only [P,eval_add,eval_mul,eval_ofNat,eval_one,eval_X,eval_comp]; omega,?_⟩
  change Executes _ ⟨ready,fresh start⟩ j ⟨ready,fresh (data (value cnt))⟩ at r
  simpa only [start,data,txt,buf,counted,List.take_length,List.drop_length,List.drop_zero,List.flatMap_nil,List.nil_append] using r

end CopyEdges
end HYM072
