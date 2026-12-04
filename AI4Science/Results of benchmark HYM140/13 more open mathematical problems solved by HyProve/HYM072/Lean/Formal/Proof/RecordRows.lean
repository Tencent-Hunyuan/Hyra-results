import Formal.RecordRows
import Formal.Proof.RowCommands
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem computed_seed_layout (b : Bank) (n j : ℕ) (e : EdgeLabel) (left : value (b (workKey .left))=n+2*j)
    (right : value (b (workKey .right))=n+2*j+1) (u : value (b (workKey .u))=e.1) (v : value (b (workKey .v))=e.2) :
    seedLayout.write (start b)=(seedJob n j e).flatMap edgeField.write := by
  change (uint (value (b (workKey .left)))++uint (value (b (workKey .u))))++
    ((uint (value (b (workKey .right)))++uint (value (b (workKey .left))))++
    (uint (value (b (workKey .right)))++uint (value (b (workKey .v)))))=_
  rw [left,right,u,v]; simp [seedJob,edgeField,Field.pair,intField,List.append_assoc]

private theorem save_seed_eval (b : Bank) (bytes : Bits) (eq : seedLayout.write (start b)=bytes) :
    straightEval storeSeeds (start b)=some (start (Function.update b (workKey .chainBuffer) (bytes.reverse++b (workKey .chainBuffer)))) := by
  simp only [straightEval,storeSeeds,List.foldlM_cons,List.foldlM_nil,Instruction.eval,eq,Function.update_self,bind,Option.bind_some,pure]
  congr 1; funext i; cases i with
  | slot q =>
    by_cases h : q=workKey .chainBuffer
    · subst q; simp [prefixed,start,state,work,Function.update]
    · simp [prefixed,start,state,work,Function.update,h]
  | _ => rfl

theorem seed_record_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (n j B : ℕ) (e : EdgeLabel),
    value (b (workKey .left))=n+2*j → value (b (workKey .right))=n+2*j+1 →
    value (b (workKey .u))=e.1 → value (b (workKey .v))=e.2 → (∀ i,(start b i).length≤B) →
    Runs a (start b) (start (sealPair n j e b)) (P.eval B) := by
  obtain ⟨a,F,put⟩ := straight_program storeSeeds
  let inc (w : Work) : WordExpr R := .bin .add (.input (work w)) (.numeral 2)
  obtain ⟨c,G,first⟩ := bank_natural_writer (inc .left) (workKey .left)
  obtain ⟨d,H,last⟩ := bank_natural_writer (inc .right) (workKey .right)
  let U := Polynomial.X+F
  let V := U+G.comp U
  refine ⟨(a.seq c).seq d,F+G.comp U+H.comp V,?_⟩; intro b n j B e l r u v width
  let bytes := (seedJob n j e).flatMap edgeField.write
  let mid := Function.update b (workKey .chainBuffer) (bytes.reverse++b (workKey .chainBuffer))
  let next := Function.update mid (workKey .left) (wordNat (n+2*(j+1)))
  have f := put _ _ B width (save_seed_eval b bytes (computed_seed_layout _ _ _ _ l r u v))
  have wf (i : R) : (start mid i).length≤U.eval B := by simpa only [mid,U,eval_add,eval_X] using WeightedRecords.stack_width_after f width i
  have g := first _ _ wf
  have le : (inc .left).eval (vbank mid)=n+2*(j+1) := by
    change value (b (workKey .left))+(WordExpr.numeral 2).eval _=_; rw [l,numeral_eval]; omega
  rw [le] at g
  have wg (i : R) : (start next i).length≤V.eval B := by simpa only [next,V,eval_add,eval_comp] using WeightedRecords.stack_width_after g wf i
  have h := last _ _ wg
  have re : (inc .right).eval (vbank next)=n+2*(j+1)+1 := by
    change value (b (workKey .right))+(WordExpr.numeral 2).eval _=_; rw [r,numeral_eval]; omega
  rw [re] at h
  simpa only [sealPair,chainFrame,next,mid,bytes,eval_add,eval_comp] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ f g) h
end HYM072.AssemblyInput
