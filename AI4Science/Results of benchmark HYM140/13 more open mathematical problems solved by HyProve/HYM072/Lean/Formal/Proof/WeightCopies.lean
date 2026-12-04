import Formal.WeightCopies
import Formal.Proof.WeightFields
import Formal.Proof.RepeatWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction WeightedRecords Encoding BitArithmetic Polynomial

private theorem prepare_repeat (p : Bool) (b : Base) (k : ℕ) (acc t : Bits) (entry : Entry) (scale : ℕ)
    (sc : value (b .scale)=scale) (positive : 0≤entry.1.value) :
    let s := parts p (tally b p k acc) t entry
    let times := rExpr.digits s
    let n := repeats scale entry.1.value
    let u := Function.update (Function.update (Function.update (Function.update s (.aux .times) times)
      (.aux .tmp) []) (.aux .total) (payload (k+n)).reverse) (.aux .label) (labelBytes p entry.2)
    straightEval (repeatPrep p) s=some u ∧ value times=n := by
  let s := parts p (tally b p k acc) t entry
  have orig : value (s (.aux .scale))=scale := by cases p <;> exact sc
  have prev : value (s (.aux .total))=k := by cases p <;> change value (payload k).reverse=k <;> simp [word_value_unpack,unpack_payload]
  have num (i : ℕ) : value (payload i).reverse=i := by simp [word_value_unpack,unpack_payload]
  have nv := part_weight_value p (tally b p k acc) t entry
  have rep := rounding_repeat_expression (WordExpr.input (Reg.aux Aux.scale)) weightExpr (valAt s) nv.2 (nv.1 ▸ positive)
  have times : value (rExpr.digits s)=repeats scale entry.1.value := by
    have wv : weightExpr.eval (valAt s)=entry.1.value := nv.1
    have scv : (WordExpr.input (Reg.aux Aux.scale)).eval (valAt s)=scale := orig
    rw [wv,scv] at rep; exact (digits_eval rExpr s).trans rep
  refine ⟨?_,times⟩
  have lay (x : Store R) (u : x .u=s .u) (v : x .v=s .v) : (labels p).write x=labelBytes p entry.2 := by
    cases p <;> simp [labels,FieldLayout.write,labelBytes,WordExpr.eval,u,v,s,parts,num]
  simp only [straightEval,repeatPrep,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,FieldLayout.write,
    WordExpr.eval,Operation.apply,Function.update_self,Function.update_of_ne (by decide : (Reg.aux Aux.total:R)≠.aux .times),
    bind,Option.bind_some,pure]
  change ((readUInt (uint (value (s (.aux .total))+value (rExpr.digits s)))).map _ >>= _)=_
  rw [prev,times,show ∀ n,readUInt (uint n)=some (n,[]) from fun n => by simpa using read_uint_code n []]
  simp only [Option.map_some,bind,Option.bind_some,Function.update_idem]
  congr 1
  let x := Function.update (Function.update (Function.update s (.aux .times) (rExpr.digits s)) (.aux .tmp) []) (.aux .total) (payload (k+repeats scale entry.1.value)).reverse
  change Function.update x (.aux .label) ((labels p).write x)=Function.update x (.aux .label) _
  rw [lay x rfl rfl]

theorem repeat_one_item (p : Bool) : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (b : Base) (k : ℕ) (acc t : Bits) (e : Entry)
    (s B : ℕ), value (b .scale)=s → b .times=[] → b .label=[] → b .tmp=[] → 0≤e.1.value →
    (∀ i,(parts p (tally b p k acc) t e i).length≤B) → repeats s e.1.value≤B →
    Runs a (parts p (tally b p k acc) t e)
      (parts p (tally b p (k+repeats s e.1.value) ((copiesOf (labelBytes p e.2) (repeats s e.1.value)).reverse++acc)) t e)
      (P.eval B) := by
  obtain ⟨prep,F,front⟩ := straight_program (repeatPrep p)
  have distinct : [(Reg.aux Aux.times : R),.aux .label,.aux .tmp,.aux (dest p)].Nodup := by cases p <;> decide
  obtain ⟨loop,G,iterate⟩ := repeated_word_program _ _ _ _ distinct
  obtain ⟨clear,H,finish⟩ := straight_program repeatClean
  let U := Polynomial.X+F
  let V := U+G.comp U
  refine ⟨(prep.seq loop).seq clear,F+G.comp U+H.comp V,?_⟩
  intro b k acc t e s B scale timesE labelE tmpE pos widths lim
  let old := parts p (tally b p k acc) t e
  let times := rExpr.digits old
  let n := repeats s e.1.value
  let mid := Function.update (Function.update (Function.update (Function.update old (.aux .times) times)
    (.aux .tmp) []) (.aux .total) (payload (k+n)).reverse) (.aux .label) (labelBytes p e.2)
  obtain ⟨eq,count⟩ := prepare_repeat p b k acc t e s scale pos
  have first : Runs prep old mid (F.eval B) := front _ _ _ widths eq
  have width (i : R) : (mid i).length≤U.eval B := by simpa only [U,eval_add,eval_X] using stack_width_after first widths i
  have valueMid : value (mid (.aux .times))=n := count
  have cntB : value (mid (.aux .times))≤U.eval B := valueMid ▸ (lim.trans (by simp [U,eval_add]))
  have dup := iterate mid (U.eval B) width cntB rfl
  rw [valueMid] at dup
  let last := repeatedStore mid (.aux .times) (.aux .label) (.aux (dest p)) n
  have width' (i : R) : (last i).length≤V.eval B := by simpa only [V,eval_add,eval_comp] using stack_width_after dup width i
  let out := parts p (tally b p (k+n) ((copiesOf (labelBytes p e.2) n).reverse++acc)) t e
  have lastEq : straightEval repeatClean last=some out := by
    simp only [straightEval,repeatClean,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,pure,Option.bind_some]
    congr 1; funext r; cases r <;> first | rfl | (rename_i j; cases p <;> cases j <;>
      simp [out,last,repeatedStore,mid,old,parts,tally,dest,prefixed,Function.update,timesE,tmpE,labelE])
  have fin := finish _ _ _ width' lastEq
  simpa only [eval_add,eval_comp,out,n] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ first dup) fin

end HYM072.WeightSummary
