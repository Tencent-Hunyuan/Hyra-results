import Formal.CopyBlocks
import Formal.Proof.CopyEdges
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CopyEdges
open RegisterAction StackProgram BitArithmetic Encoding Polynomial

private theorem before_eval (base : Aux → Bits) (text off acc : Bits) :
    straightEval beforeBlock (store base text [] off acc)=some (store base (base .source) (base .edgeCount) off acc) := by
  simp only [straightEval,beforeBlock,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext k; cases k <;> rfl

private theorem after_eval (base : Aux → Bits) (text off acc : Bits) :
    straightEval afterBlock (store base text [] off acc)=some (store base text [] (sumDigits off (base .size) false) acc) := by
  simp only [straightEval,afterBlock,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext k; cases k <;> rfl

private theorem offsets_value (s : Bits) (j : ℕ) : value (offsets s j)=j*value s := by
  induction j with
  | zero => simp [offsets,value]
  | succ j ih => rw [offsets,sum_digits_value,ih,Nat.succ_mul]; simp

private theorem offsets_length (s : Bits) (j : ℕ) : (offsets s j).length≤j*(s.length+1) := by
  induction j with
  | zero => simp [offsets]
  | succ j ih =>
    have h := sum_digits_size (offsets s j) s
    rw [offsets,Nat.succ_mul j]; omega

private theorem blocks_bound (stride : ℕ) (es : List EdgeLabel) (B k : ℕ) (sk : stride≤B) (kb : k≤B)
    (num : es.length≤B) (ok : ∀ e∈es,e.1≤B ∧ e.2≤B) : (blocks stride es k).length≤k*(B*(8*(B*B+B)+6)) := by
  induction k with
  | zero => simp [blocks]
  | succ j ih =>
    have jb : j≤B := by omega
    have jv : j*stride≤B*B+B := (Nat.mul_le_mul jb sk).trans (by omega)
    have bigger : B≤B*B+B := by omega
    have one := encoded_bound (j*stride) (B*B+B) es jv (fun e he => ⟨(ok e he).1.trans bigger,(ok e he).2.trans bigger⟩)
    have part := one.trans (Nat.mul_le_mul_right _ num)
    have eq : blocks stride es (j+1)=blocks stride es j++encoded (j*stride) es := by simp [blocks,List.range_succ]
    rw [eq,List.length_append,Nat.succ_mul j]; exact Nat.add_le_add (ih jb) part

theorem all_copy_blocks_program :
    ∃ a : Action Reg,∃ P : Polynomial ℕ,∀ (base : Aux → Bits) (es : List EdgeLabel) (tail text : Bits) (k B : ℕ),
    (∀ r,(base r).length≤B) → tail.length≤B → text.length≤B → k≤B → 0<k → value (base .size)≤B →
    es.length≤B → (∀ e∈es,e.1≤B ∧ e.2≤B) → base .source=es.flatMap edgeField.write++tail →
    value (base .edgeCount)=es.length → value (base .rounds)=k →
    Runs a (store base text [] [] [])
      (store (Function.update base .rounds []) tail [] (offsets (base .size) k) (blocks (value (base .size)) es k).reverse)
      (P.eval B) := by
  obtain ⟨before,F,front⟩ := straight_program beforeBlock
  obtain ⟨inner,G,inside⟩ := translated_edge_list_program
  obtain ⟨after,H,finish⟩ := straight_program afterBlock
  let loop := before.seq (inner.seq after)
  let W : Polynomial ℕ := X*(X*(8*(X*X+X)+6))+X*(X+1)+X*X+X+1
  let C := F.comp W+G.comp W+H.comp W
  refine ⟨loop.counted (.aux .rounds),8*X+4+(X+1)*(C+16*X+20),?_⟩
  intro base es tail text k B bb tailL txtL kL kp strideL num ok source count rounds
  let b := Function.update base .rounds []
  let stride := value (base .size)
  let buf := fun j => (blocks stride es j).reverse
  let t := fun j : ℕ => if j=0 then text else tail
  let data := fun j => store b (t j) [] (offsets (base .size) j) (buf j)
  let start := store base text [] [] []
  have entry : Function.update start (.aux .rounds) []=data 0 := by
    funext r; cases r <;> first | rfl | rename_i v; cases v <;> rfl
  have big : B≤W.eval B := by simp [W,eval_add,eval_mul]; omega
  have baseBig (r : Aux) : (b r).length≤W.eval B := by
    by_cases e : r=.rounds <;> simp [b,e] <;> exact (bb _).trans big
  have ofLen (j : ℕ) (le : j≤B) : (offsets (base .size) j).length≤W.eval B := by
    have := (offsets_length (base .size) j).trans (Nat.mul_le_mul le (Nat.add_le_add_right (bb _) 1))
    simp only [W,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; omega
  have accLen (j : ℕ) (le : j≤B) : (buf j).length≤W.eval B := by
    have := (blocks_bound stride es B j strideL le num ok).trans (Nat.mul_le_mul_right _ le)
    simp only [buf,List.length_reverse,W,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; omega
  have run (j : ℕ) (jlt : j<value (start (.aux .rounds))) : Runs loop (data j) (data (j+1)) (C.eval B) := by
    have jk : j<k := by change j<value (base .rounds) at jlt; omega
    have jb : j≤B := by omega
    let off := offsets (base .size) j
    have tl : (t j).length≤W.eval B := by dsimp only [t]; split <;> first | exact txtL.trans big | exact tailL.trans big
    have width (r : Reg) : (data j r).length≤W.eval B := by
      cases r <;> first | exact baseBig _ | exact tl | exact accLen j jb | exact ofLen j jb | exact Nat.zero_le _
    have prep := front (data j) _ _ width (before_eval b (t j) off (buf j))
    have eqSource : b .source=es.flatMap edgeField.write++tail := source
    have out := inside b es tail off (buf j) (b .edgeCount) (W.eval B) baseBig (eqSource ▸ baseBig .source)
      (accLen j jb) (ofLen j jb) (baseBig .edgeCount) (by
        rw [show value off=j*stride from offsets_value _ _]
        have : j*stride≤B*B := Nat.mul_le_mul jb strideL
        simp only [W,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]; omega)
      (num.trans big) (fun e he => ⟨(ok e he).1.trans big,(ok e he).2.trans big⟩) count
    rw [←eqSource] at out
    have append : buf (j+1)=(encoded (value off) es).reverse++buf j := by
      simp [buf,blocks,List.range_succ,off,offsets_value,stride]
    rw [←append] at out
    let endInner := store b tail [] off (buf (j+1))
    have endWidth (r : Reg) : (endInner r).length≤W.eval B := by
      cases r <;> first | exact tailL.trans big | exact Nat.zero_le _ | exact baseBig _ | exact ofLen j jb | exact accLen (j+1) (by omega)
    have done := finish endInner _ _ endWidth (after_eval b tail off (buf (j+1)))
    have eq : t (j+1)=tail := by simp [t]
    change Runs (before.seq (inner.seq after)) (data j) (store b (t (j+1)) [] (offsets (base .size) (j+1)) (buf (j+1))) _
    rw [eq]
    have whole := run_sequence _ _ _ _ _ _ _ prep (run_sequence _ _ _ _ _ _ _ out done)
    have sz : b .size=base .size := by simp [b,Function.update]
    simpa only [C,eval_add,eval_comp,Nat.add_assoc,offsets,sz,off] using whole
  obtain ⟨i,hi,r⟩ := run_counted (.aux .rounds) loop start data (C.eval B) entry run
  change i≤8*(base .rounds).length+4+(value (base .rounds)+1)*(C.eval B+16*(base .rounds).length+20) at hi
  rw [rounds] at hi
  have bnd := bb Aux.rounds
  have upper := Nat.mul_le_mul (Nat.add_le_add_right kL 1) (show C.eval B+16*(base .rounds).length+20≤C.eval B+16*B+20 by omega)
  refine ⟨i,by simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; omega,?_⟩
  change Executes _ ⟨ready,fresh start⟩ i ⟨ready,fresh (data (value (base .rounds)))⟩ at r
  simpa [rounds,data,kp.ne',t,buf,stride,start,b] using r

end CopyEdges
end HYM072
