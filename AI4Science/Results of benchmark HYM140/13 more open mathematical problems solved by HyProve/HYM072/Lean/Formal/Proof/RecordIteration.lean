import Formal.RecordIteration
import Formal.Proof.RecordRows
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem advance_update (K k : ℕ) (b : Bank) (xs : List Job) (i : Public) (w : Bits) (n : i≠workKey .offset) (e : i≠workKey .edgeBuffer) :
    advance K k (Function.update b i w) xs=Function.update (advance K k b xs) i w := by
  have top : nextFree (Function.update b i w)=nextFree b := congrArg value (Function.update_of_ne n.symm ..)
  unfold advance; rw [top,Function.update_of_ne e.symm]
  unfold edgeState; rw [Function.update_comm n,Function.update_comm e]

theorem advance_view (p : Bool) (K k : ℕ) (b : Bank) (xs : List Job) (rest : Bits) (e : EdgeLabel) :
    advance K k (recordView p b rest e) xs=recordView p (advance K k b xs) rest e := by
  cases p <;> simp only [recordView,withLabel,cursor,Bool.false_eq_true,ite_false,ite_true,
    advance_update _ _ _ _ _ _ (by decide : workKey .u≠workKey .offset) (by decide : workKey .u≠workKey .edgeBuffer),
    advance_update _ _ _ _ _ _ (by decide : workKey .v≠workKey .offset) (by decide : workKey .v≠workKey .edgeBuffer),
    advance_update _ _ _ _ _ _ (by decide : key .text≠workKey .offset) (by decide : key .text≠workKey .edgeBuffer)]

private theorem advance_chain (K k : ℕ) (b : Bank) (xs : List Job) (n : ℕ) (buf : Bits) :
    advance K k (chainFrame b n buf) xs=chainFrame (advance K k b xs) n buf := by
  simp only [chainFrame,advance_update _ _ _ _ _ _ (by decide : workKey .left≠workKey .offset) (by decide : workKey .left≠workKey .edgeBuffer),
    advance_update _ _ _ _ _ _ (by decide : workKey .right≠workKey .offset) (by decide : workKey .right≠workKey .edgeBuffer),
    advance_update _ _ _ _ _ _ (by decide : workKey .chainBuffer≠workKey .offset) (by decide : workKey .chainBuffer≠workKey .edgeBuffer)]

private theorem chain_view (p : Bool) (b : Bank) (r : Bits) (e : EdgeLabel) (n : ℕ) (buf : Bits) :
    chainFrame (recordView p b r e) n buf=recordView p (chainFrame b n buf) r e := by
  cases p <;> funext i <;> cases i <;> first | rfl | (rename_i a; cases a <;> first | rfl | (rename_i j; cases j <;> rfl))

private theorem chain_absorb (b : Bank) (m n : ℕ) (s t : Bits) : chainFrame (chainFrame b m s) n t=chainFrame b n t := by
  funext i
  by_cases l : i=workKey .left <;> by_cases r : i=workKey .right <;> by_cases c : i=workKey .chainBuffer <;> simp [chainFrame,Function.update,l,r,c]

theorem job_prefix_step (p : Bool) (n K : ℕ) (xs : List EdgeLabel) (e : EdgeLabel) :
    jobPrefix p n K (xs++[e])=jobPrefix p n K xs++groupJobs p n K xs.length e := by
  simp [jobPrefix,List.zipIdx_append]
theorem seed_prefix_step (n : ℕ) (xs : List EdgeLabel) (e : EdgeLabel) :
    seedPrefix n (xs++[e])=seedPrefix n xs++seedJob n xs.length e := by simp [seedPrefix,List.zipIdx_append]

theorem command_at_record (p : Bool) (n K k : ℕ) (b : Bank) (xs : List EdgeLabel) (e : EdgeLabel) (r : Bits) :
    (recordCommand p).jobs K (recordView p (recordBase p n K k b xs) r e)=groupJobs p n K xs.length e := by
  cases p with
  | false => change [(Kind.single,value (wordNat e.1))]=_; rw [canonical_nat_value]; rfl
  | true =>
    change (List.replicate K (Kind.clamp,value (wordNat (n+2*xs.length)))++List.replicate K (Kind.clamp,value (wordNat (n+2*xs.length+1))))++
      ([(Kind.left,value (wordNat e.1))]++[(Kind.right,value (wordNat e.2))])=_
    simp only [canonical_nat_value]; rfl

theorem record_step (p : Bool) (n K k : ℕ) (b : Bank) (xs : List EdgeLabel) (e : EdgeLabel) (r : Bits) :
    let group := groupJobs p n K xs.length e
    commitRecord p n xs.length e (advance K k (recordView p (recordBase p n K k b xs) r e) group)=
      recordView p (recordBase p n K k b (xs++[e])) r e := by
  cases p with
  | false => simp only [commitRecord,recordBase,Bool.false_eq_true,ite_false,job_prefix_step,advance_append,advance_view]
  | true =>
    simp only [commitRecord,sealPair,recordBase,ite_true,job_prefix_step,seed_prefix_step,advance_append,advance_view,advance_chain,
      List.flatMap_append,List.reverse_append,List.length_append,List.length_singleton]
    rw [chain_view,chain_absorb]
    congr 2
    exact (List.append_assoc ..).symm

theorem record_action (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (K k n B : ℕ) (b : Bank) (xs : List EdgeLabel) (e : EdgeLabel) (r : Bits),
    let b' := recordView p (recordBase p n K k b xs) r e
    let group := groupJobs p n K xs.length e
    availableTiles K k b → value (b (workKey .k))=K → K≤B → nextFree b'≤B →
    edgeCaps (forwardRows K k (nextFree b') group) B → (∀ i,(start b' i).length≤B) →
    Runs a (start b') (start (recordView p (recordBase p n K k b (xs++[e])) r e)) (P.eval B) := by
  obtain ⟨row,F,go⟩ := row_command_program (recordCommand p)
  obtain ⟨last,G,close⟩ := seed_record_program
  let U : Polynomial ℕ := Polynomial.X*(4*(Polynomial.X+1)+6)+Polynomial.X+1
  let V := Polynomial.X+F.comp U
  refine ⟨if p then row.seq last else row,if p then F.comp U+G.comp V else F.comp U,?_⟩
  intro K k n B b xs e r; dsimp only; intro tile scale cap top edges sz
  let b' := recordView p (recordBase p n K k b xs) r e
  let group := groupJobs p n K xs.length e
  have hcan : canonicalCursor b' := by cases p <;> exact advance_is_canonical K k b _
  have ok : availableTiles K k b' := by cases p <;> exact tile
  have kval : value (b' (workKey .k))=K := by cases p <;> exact scale
  have room : fitsStream K k b' group (U.eval B) := by simpa only [U,eval_add,eval_mul,eval_ofNat,eval_one,eval_X] using fits_stream_from_caps _ _ _ _ _ sz top edges
  have vals := command_at_record p n K k b xs e r
  have f := go K k (U.eval B) b' hcan ok kval (cap.trans (by simp [U,eval_add,eval_mul]; omega)) (by rw [vals]; exact room)
  rw [vals] at f
  rw [←record_step p n K k b xs e r]
  cases p with
  | false => simpa only [Bool.false_eq_true,ite_false,commitRecord,eval_comp] using f
  | true =>
    let mid := advance K k b' group
    have wf (i : R) : (start mid i).length≤V.eval B := by simpa only [mid,group,V,eval_add,eval_X,eval_comp] using WeightedRecords.stack_width_after f sz i
    have g := close mid n xs.length _ e (canonical_nat_value _) (canonical_nat_value _) (canonical_nat_value _) (canonical_nat_value _) wf
    simpa only [commitRecord,ite_true,eval_add,eval_comp,mid,b',group] using run_sequence _ _ _ _ _ _ _ f g

end HYM072.AssemblyInput
