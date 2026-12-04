import Formal.FamilyList
import Formal.Proof.FamilyTag
import Formal.Proof.ParserRouting
import Formal.Proof.LabelReader
import Formal.Proof.ValidatedList
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FamilyTag
open BitArithmetic StackProgram Encoding LabelReader LabelList Polynomial ParserStage

private theorem head_frame (p : Bool) (s : UIntReader.V) (w n x : Bits) :
    (headReg p).extend ⟨s,UIntReader.tapes w [] x⟩ (tapes p [] n [])=⟨s,tapes p w n x⟩ := by
  unfold Allocation.extend; congr 1; funext i
  rcases i with i|(i|i)
  · cases i <;> rfl
  · cases i <;> rfl
  · rfl


theorem item_consumes (p : Bool) (d : ℕ) (ok : Bits → Bool) (n : ℕ) (w t : Bits)
    (h : residual p d ok n w=some t) : t.length<w.length := by
  unfold residual at h
  cases eq : accept ok d w with
  | none => simp [eq] at h
  | some u =>
    have got : LabelReader.residual p n u=some t := by simpa [eq] using h
    apply (label_reader_consumes p n u t got).trans_le
    unfold accept splitTag at eq; split at eq
    · simp only [bind,Option.bind_some] at eq; split at eq
      · cases eq; simp
      · contradiction
    · contradiction

theorem counted_tagged_execution (p : Bool) (d : ℕ) (okTag : Bits → Bool) (w n : Bits) (v : Ctl) (L : ℕ) (hw : w.length≤L) (hn : n.length≤L) :
    ∃ z j,j≤(listBudget p d).eval L ∧ Executes (listProgram p d okTag) ⟨v,tapes p w n []⟩ j z ∧
    listPost p n z (listResidual p d okTag (value n) w) := by
  let C := (expression p).bounds.2.eval L+22*L+3*d+34
  obtain ⟨ok,r,ds,j,hj,run,spec⟩ := uint_on_raw w
  have alloc := register_allocation_execution (headReg p) (tapes p [] n []) run
  simp only [head_frame] at alloc
  have head : Executes (count p) ⟨v,tapes p w n []⟩ (1+j) ⟨parser.put (UIntReader.payloadState ok none),tapes p r n ds⟩ :=
    .seq (.step _ _) (control_state_allocation parser alloc)
  have low : (listBudget p d).eval L=(L+2)*((expression p).bounds.2.eval L+38*L+3*d+54)+8*L+10 := by simp [listBudget,eval_add,eval_mul]
  cases eq : readUInt w with
  | none =>
    simp only [eq] at spec; subst ok
    exact ⟨_,_,by rw [low]; omega,.seq head (.no rfl (.step _ _)),by simp [listResidual,eq,Op.exec,listPost]⟩
  | some q =>
    obtain ⟨k,t⟩ := q
    simp only [eq] at spec; obtain ⟨rfl,rfl,rfl⟩ := spec
    have sz := decoded_bounds r k w eq
    let x := (payload k).reverse
    have len : x.length≤L := sz.2.trans hw
    have step (w : Bits) (h : w.length≤L) := labelled_item_reader p d okTag w n (arithmetic.put CountedReader.clean) L hn h
    obtain ⟨z,i,hi,rest,endSpec⟩ := CountedReader.counted_reader_polynomial arithmetic (labelled p d okTag)
      (FamilyTag.residual p d okTag (value n)) (fun w => mem p w n [] [] []) C L (item_consumes p d okTag (value n))
      (fun w h => by
        obtain ⟨z,j,hj,pr,s⟩ := step w h
        refine ⟨z,j,hj,pr,?_⟩
        cases e : FamilyTag.residual p d okTag (value n) w with
        | none => simp [e,itemPost] at s; simp [s,arithmetic,CountedReader.bad]
        | some t => simpa [e,itemPost] using s)
      r x CountedReader.clean (by omega)
    refine ⟨z,_,?_,.seq head (.yes rfl (.seq (.step _ _) rest)),?_⟩
    · rw [low]
      have a : r.length+2≤L+2 := by omega
      have b : C+16*x.length+20≤(expression p).bounds.2.eval L+38*L+3*d+54 := by dsimp only [C]; omega
      have := hi.trans (Nat.mul_le_mul a b); omega
    · have vx : value x=k := by simp [x,word_value_unpack,unpack_payload]
      cases q : CountedReader.skip (FamilyTag.residual p d okTag (value n)) k r <;>
        simpa only [listResidual,eq,bind,Option.bind_some,vx,q,LabelList.tapes,listPost] using endSpec

private theorem list_shrinks (p : Bool) (d : ℕ) (ok : Bits → Bool) (n : ℕ) (w r : Bits) (h : listResidual p d ok n w=some r) :
    r.length<w.length := by
  cases u : readUInt w with
  | none => simp [listResidual,u] at h
  | some q =>
    obtain ⟨k,t⟩ := q
    have lt := (decoded_bounds t k w u).1
    have h' : CountedReader.skip (FamilyTag.residual p d ok n) k t=some r := by simpa [listResidual,u] using h
    have size := CountedReader.skip_consumption _ (item_consumes p d ok n) k t r h'
    omega

theorem tagged_list_stage (p : Bool) (d : ℕ) (ok : Bits → Bool) : Nonempty (Stage (cursorStep p d ok)) := by
  apply stage_from_program (listRouting p) (cursorStep p d ok) (listProgram p d ok) (listBudget p d)
  intro c N h
  obtain ⟨z,j,hj,run,spec⟩ := counted_tagged_execution p d ok (c .text) (c .vertices) good N (h _) (h _)
  have eq : (listRouting p).input c=LabelList.tapes p (c .text) (c .vertices) [] := by
    funext k
    rcases k with i|(i|i)
    · cases i <;> rfl
    · cases i <;> rfl
    · cases i with
      | input l => cases l <;> rfl
      | work | output => rfl
  refine ⟨z,j,hj,eq ▸ run,?_⟩
  cases e : listResidual p d ok (value (c .vertices)) (c .text) with
  | none => simpa [cursorStep,e,bad,listPost] using spec
  | some t =>
    simp only [e,listPost] at spec; subst z
    simp only [cursorStep,e,Option.map_some]
    refine ⟨rfl,?_,?_⟩
    · funext i; cases i <;> rfl
    · intro i; cases i with
      | text => exact (list_shrinks _ _ _ _ _ _ e).le.trans (h _)
      | vertices | size => exact h _

end FamilyTag
end HYM072
