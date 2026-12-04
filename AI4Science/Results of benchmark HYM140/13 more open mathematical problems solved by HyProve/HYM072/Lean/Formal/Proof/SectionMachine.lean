import Formal.SectionMachine
import Formal.Proof.RecordListWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open RegisterAction BitArithmetic Encoding PortGridScan OccurrenceTiles PortEdgeRows Polynomial

private theorem row_init_program (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (n B : ℕ),
    value (b (key .nodes))=n → widths b B → Runs a (start b) (start (rowStart p b n)) (P.eval B) := by
  cases p with
  | false =>
    obtain ⟨a,P,go⟩ := straight_program ([] : List (Instruction R))
    exact ⟨a,P,fun b _ B _ w => go _ _ B w rfl⟩
  | true =>
    let nodes : WordExpr R := .input (atKey .nodes)
    obtain ⟨a,F,first⟩ := bank_natural_writer nodes (workKey .left)
    obtain ⟨c,G,second⟩ := bank_natural_writer (.bin .add nodes (.numeral 1)) (workKey .right)
    let U := Polynomial.X+F
    refine ⟨a.seq c,F+G.comp U,?_⟩; intro b n B num w
    have f := first b B w
    rw [show nodes.eval (vbank b)=n from num] at f
    let b' := Function.update b (workKey .left) (wordNat n)
    have wf (i : R) : (start b' i).length≤U.eval B := by simpa only [U,b',eval_add,eval_X] using WeightedRecords.stack_width_after f w i
    have g := second b' _ wf
    have eq : (WordExpr.bin .add nodes (.numeral 1)).eval (vbank b')=n+1 := by
      change value (b (key .nodes))+(WordExpr.numeral 1).eval _=_; rw [num,numeral_eval]
    rw [eq] at g
    simpa only [rowStart,ite_true,chainFrame,Function.update_eq_self,b',eval_add,eval_comp] using run_sequence _ _ _ _ _ _ _ f g

private theorem reload_eval (p : Bool) (b : Bank) :
    straightEval (reload p) (start b)=some (state (cursor b (b (inputSection p))) (b (countSection p)) 0 0) := by
  cases p <;> simp only [straightEval,reload,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  all_goals congr 1; funext i; cases i with
    | slot j => by_cases h : j=key .text <;> simp [start,state,cursor,Function.update,src,atKey,h]
    | _ => rfl

theorem section_machine (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (K k n B : ℕ) (b : Bank) (xs : List EdgeLabel) (rest : Bits),
    let cnt := b (countSection p)
    b (inputSection p)=xs.flatMap (entryBytes p)++rest → value cnt=xs.length → value (b (key .nodes))=n →
    xs.length≤B → n≤B → K≤B → widths b B → availableTiles K k b → value (b (workKey .k))=K → canonicalCursor b → nextFree b≤B →
    (∀ e∈xs,e.1≤B ∧ e.2≤B) → edgeCaps (forwardRows K k (nextFree b) (jobPrefix p n K xs)) B →
    b (workKey .u)=[] → b (workKey .v)=[] →
    Runs a (start b) (start (cursor (recordBase p n K k b xs) rest)) (P.eval B) := by
  obtain ⟨a,F,init⟩ := row_init_program p
  obtain ⟨c,G,load⟩ := straight_program (reload p)
  obtain ⟨d,H,scan⟩ := record_list_writer p
  let U := Polynomial.X+F
  refine ⟨(a.seq c).seq d,F+G.comp U+H,?_⟩
  intro K k n B b xs rest; dsimp only; intro bytes cnt nodes len nB kB width avail scale can top labels caps u v
  have f := init b n B nodes width
  have wf (i : R) : (start (rowStart p b n) i).length≤U.eval B := by simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after f width i
  have g := load _ _ _ wf (reload_eval p (rowStart p b n))
  have raw : (xs.flatMap (entryBytes p)++rest).length≤B := bytes ▸ width (.slot (inputSection p))
  have h := scan K k n B b xs rest (b (countSection p)) cnt (width (.slot _)) len nB kB raw width avail scale top labels caps u v
  have zero : recordBase p n K k b []=rowStart p b n := by
    have empty : jobPrefix p n K []=[] := rfl
    simp only [recordBase,empty,advance_zero _ _ _ can,seedPrefix,List.zipIdx_nil,List.flatMap_nil,List.reverse_nil,List.nil_append,
      List.length_nil,Nat.mul_zero,Nat.add_zero,rowStart]
  have eq : rowStart p b n (inputSection p)=xs.flatMap (entryBytes p)++rest := by cases p <;> exact bytes
  have same : rowStart p b n (countSection p)=b (countSection p) := by cases p <;> rfl
  rw [eq,same] at g
  rw [zero] at h
  simpa only [eval_add,eval_comp,zero] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ f g) h
end HYM072.AssemblyInput
