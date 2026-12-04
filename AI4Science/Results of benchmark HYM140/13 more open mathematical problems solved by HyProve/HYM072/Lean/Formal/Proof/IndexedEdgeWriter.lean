import Formal.IndexedEdgeWriter
import Formal.Proof.PortGridScan
import Formal.Proof.CanonicalRegister
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortGridScan
open Encoding RegisterAction BitArithmetic Polynomial
variable {X : Type} [DecidableEq X]

private theorem prefix_succ (f : ℕ → EdgeLabel) (j : ℕ) : edgePrefix f (j+1)=edgePrefix f j++edgeField.write (f j) := by
  simp only [edgePrefix,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem edge_step_eval (out : X) (u v : WordExpr (Reg X)) (b : X → Bits) (f : ℕ → EdgeLabel) (j : ℕ)
    (labels : let vals := fun i => value (edgeState b out f j i)
      u.eval vals=(f j).1 ∧ v.eval vals=(f j).2) :
    straightEval (edgeStep out u v) (edgeState b out f j)=some (edgeState b out f (j+1)) := by
  let s := edgeState b out f j
  let q := edgeField.write (f j)
  let mid := Function.update (Function.update s (.slot out) (q.reverse++s (.slot out))) .tmp []
  have lay : (FieldLayout.append (.uint u) (.uint v)).write s=q := by
    change uint (u.eval _)++uint (v.eval _)=uint (f j).1++uint (f j).2; rw [labels.1,labels.2]
  have h : straightEval ([.format .tmp (.append (.uint u) (.uint v)),.pour .tmp [.slot out] (by simp) (by simp)] : List (Instruction (Reg X))) s=some mid := by
    simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,lay,Function.update_self,bind,Option.bind_some,pure]
    congr 1; funext i; cases i <;> first | rfl | (rename_i k; by_cases eq : k=out <;> simp [mid,prefixed,Function.update,eq])
  have idx : value (mid .index)=j := canonical_nat_value _
  unfold straightEval edgeStep; rw [List.foldlM_append]; change (straightEval _ s).bind _=_
  rw [h]; change straightEval (storeUInt _ _ _ _) mid=_
  rw [store_uint_evaluation]
  have up : (WordExpr.bin .add (.input (Reg.index (X:=X))) (.numeral 1)).eval (fun i => value (mid i))=j+1 := by
    change value (mid .index)+(WordExpr.numeral 1).eval _=j+1; rw [idx,numeral_eval]
  rw [up]; congr 1; funext i; cases i <;> first | rfl | (rename_i k; by_cases eq : k=out <;>
    simp [mid,s,q,edgeState,state,Function.update,eq,prefix_succ,List.append_assoc])

theorem indexed_edge_program (out : X) (u v : WordExpr (Reg X)) : ∃ a : Action (Reg X),∃ P : Polynomial ℕ,
    ∀ (b : X → Bits) (cnt : Bits) (f : ℕ → EdgeLabel) (B : ℕ),cnt.length≤B → value cnt≤B → (∀ i,(b i).length≤B) →
    (∀ j,j<value cnt → (f j).1≤B ∧ (f j).2≤B) →
    (∀ j,j<value cnt → let vals := fun i => value (edgeState b out f j i)
      u.eval vals=(f j).1 ∧ v.eval vals=(f j).2) →
    Runs a (state b cnt 0 0) (edgeState b out f (value cnt)) (P.eval B) := by
  obtain ⟨body,F,step⟩ := straight_program (edgeStep out u v)
  let W : Polynomial ℕ := Polynomial.X*(4*Polynomial.X+6)+Polynomial.X+1
  refine ⟨body.counted .clock,8*Polynomial.X+4+(Polynomial.X+1)*(F.comp W+16*Polynomial.X+20),?_⟩
  intro b cnt f B len cap width ids vals
  let s := state b cnt 0 0
  let data := edgeState b out f
  have enter : Function.update s .clock []=data 0 := by
    funext k; cases k <;> first | rfl | (rename_i i; simp [s,data,edgeState,edgePrefix,state])
  have bytes (j : ℕ) (le : j≤value cnt) : (edgePrefix f j).length≤j*(4*B+6) := by
    induction j with
    | zero => simp [edgePrefix]
    | succ j ih =>
      have ⟨l,r⟩ := ids j le
      have a := crude_uint_size (f j).1; have c := crude_uint_size (f j).2
      have prev := ih (Nat.le_of_succ_le le)
      rw [prefix_succ,List.length_append,Nat.succ_mul]
      change (edgePrefix f j).length+(uint (f j).1++uint (f j).2).length≤_
      rw [List.length_append]; omega
  have run (j : ℕ) (lt : j<value (s .clock)) : Runs body (data j) (data (j+1)) (F.eval (W.eval B)) := by
    change j<value cnt at lt
    have le := lt.le.trans cap
    have buf := (bytes j lt.le).trans (Nat.mul_le_mul_right (4*B+6) le)
    have large : B+1≤W.eval B := by simp [W,eval_add,eval_mul]
    apply step _ _ _ _ (edge_step_eval out u v b f j (vals j lt))
    intro i; cases i with
    | index => exact (canonical_nat_width j).trans ((Nat.add_le_add_right le 1).trans large)
    | tmp | clock => simp [data,edgeState,state]
    | found => exact (canonical_nat_width 0).trans (by omega)
    | slot i =>
      by_cases eq : i=out
      · subst i; simp only [data,edgeState,state,Function.update_self,List.length_append,List.length_reverse,W,eval_add,eval_X,eval_mul,eval_ofNat,eval_one]
        have := width out; omega
      · simpa only [data,edgeState,state,Function.update_of_ne eq] using (width i).trans (by omega : B≤W.eval B)
  obtain ⟨j,bd,exec⟩ := run_counted .clock body s data _ enter run
  change j≤8*cnt.length+4+(value cnt+1)*(F.eval (W.eval B)+16*cnt.length+20) at bd
  have prod := Nat.mul_le_mul (Nat.add_le_add_right cap 1) (by omega : F.eval (W.eval B)+16*cnt.length+20≤F.eval (W.eval B)+16*B+20)
  exact ⟨j,by simp only [eval_add,eval_mul,eval_X,eval_comp,eval_one,eval_ofNat]; omega,exec⟩
end HYM072.PortGridScan
