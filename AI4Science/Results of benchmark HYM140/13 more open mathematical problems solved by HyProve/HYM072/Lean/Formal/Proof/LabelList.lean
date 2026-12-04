import Formal.LabelList
import Formal.Proof.LabelReader
import Formal.Proof.ValidatedList
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace LabelList
open BitArithmetic StackProgram Encoding LabelReader Polynomial

private theorem head_frame (p : Bool) (s : UIntReader.V) (w n x : Bits) :
    (headReg p).extend ⟨s,UIntReader.tapes w [] x⟩ (tapes p [] n [])=⟨s,tapes p w n x⟩ := by
  unfold Allocation.extend; congr 1; funext i
  rcases i with i|(i|i)
  · cases i <;> rfl
  · cases i <;> rfl
  · rfl

theorem counted_labels_execution (p : Bool) (w n : Bits) (v : Ctl) (L : ℕ) (hw : w.length≤L) (hn : n.length≤L) :
    ∃ z j,j≤(budget p).eval L ∧ Executes (read p) ⟨v,tapes p w n []⟩ j z ∧
    match residual p (value n) w with
    | none => z.state=arithmetic.put CountedReader.bad
    | some t => z=⟨arithmetic.put CountedReader.clean,tapes p t n []⟩ := by
  let C := (expression p).bounds.2.eval L+22*L+30
  obtain ⟨ok,r,ds,j,hj,run,spec⟩ := uint_on_raw w
  have alloc := register_allocation_execution (headReg p) (tapes p [] n []) run
  simp only [head_frame] at alloc
  have head : Executes (count p) ⟨v,tapes p w n []⟩ (1+j) ⟨parser.put (UIntReader.payloadState ok none),tapes p r n ds⟩ :=
    .seq (.step _ _) (control_state_allocation parser alloc)
  have low : (budget p).eval L=(L+2)*((expression p).bounds.2.eval L+38*L+50)+8*L+10 := by simp [budget,eval_add,eval_mul]
  cases eq : readUInt w with
  | none =>
    simp only [eq] at spec; subst ok
    exact ⟨_,_,by rw [low]; omega,.seq head (.no rfl (.step _ _)),by simp [residual,eq,Op.exec]⟩
  | some q =>
    obtain ⟨k,t⟩ := q
    simp only [eq] at spec; obtain ⟨rfl,rfl,rfl⟩ := spec
    have sz := decoded_bounds r k w eq
    let x := (payload k).reverse
    have len : x.length≤L := sz.2.trans hw
    have step (w : Bits) (h : w.length≤L) := label_reader_execution p w n (arithmetic.put CountedReader.clean) L hn h
    obtain ⟨z,i,hi,rest,endSpec⟩ := CountedReader.counted_reader_polynomial arithmetic (LabelReader.read p)
      (LabelReader.residual p (value n)) (fun w => mem p w n [] [] []) C L (label_reader_consumes p (value n))
      (fun w h => by
        obtain ⟨z,j,hj,pr,s⟩ := step w h
        refine ⟨z,j,hj,pr,?_⟩
        cases e : LabelReader.residual p (value n) w with
        | none => simp [e] at s; simp [s,arithmetic,CountedReader.bad]
        | some t => simpa [e] using s)
      r x CountedReader.clean (by omega)
    refine ⟨z,_,?_,.seq head (.yes rfl (.seq (.step _ _) rest)),?_⟩
    · rw [low]
      have a : r.length+2≤L+2 := by omega
      have b : C+16*x.length+20≤(expression p).bounds.2.eval L+38*L+50 := by dsimp only [C]; omega
      have := hi.trans (Nat.mul_le_mul a b); omega
    · have vx : value x=k := by simp [x,word_value_unpack,unpack_payload]
      cases q : CountedReader.skip (LabelReader.residual p (value n)) k r <;>
        simpa only [residual,eq,bind,Option.bind_some,vx,q,tapes] using endSpec

theorem linear_label_list_matches_wire (n : ℕ) (w r : Bits) :
    residual false n w=some r ↔ ∃ xs,intField.list.read w=some (xs,r) ∧ xs.all (fun u => decide (u<n))=true := by
  let ok := fun u => decide (u<n)
  have same : LabelReader.residual false n=CountedReader.itemTail intField ok := by
    funext t; cases e : readUInt t with
    | none => simp [LabelReader.residual,CountedReader.itemTail,intField,e]
    | some q => obtain ⟨u,z⟩ := q; simp [LabelReader.residual,CountedReader.itemTail,intField,e,valid,ok]
  have eq : residual false n w=CountedReader.listTail intField ok w := by simp [residual,CountedReader.listTail,same]
  rw [eq]; apply CountedReader.validated_list_tail
  simpa only [← same] using label_reader_consumes false n

theorem pair_label_list_matches_wire (n : ℕ) (w r : Bits) :
    residual true n w=some r ↔ ∃ xs,edgeField.list.read w=some (xs,r) ∧
      xs.all (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2))=true := by
  let ok := fun e : EdgeLabel => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)
  have same : LabelReader.residual true n=CountedReader.itemTail edgeField ok := by
    funext t; cases e : readUInt t with
    | none => simp [LabelReader.residual,CountedReader.itemTail,edgeField,Encoding.Field.pair,intField,e]
    | some q =>
      obtain ⟨u,z⟩ := q; cases h : readUInt z with
      | none => simp [LabelReader.residual,CountedReader.itemTail,edgeField,Encoding.Field.pair,intField,e,h]
      | some q => obtain ⟨v,r⟩ := q; simp [LabelReader.residual,CountedReader.itemTail,edgeField,Encoding.Field.pair,intField,e,h,valid,ok]
  have eq : residual true n w=CountedReader.listTail edgeField ok w := by simp [residual,CountedReader.listTail,same]
  rw [eq]; apply CountedReader.validated_list_tail
  simpa only [← same] using label_reader_consumes true n

end LabelList
end HYM072
