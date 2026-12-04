import Formal.FamilyTag
import Formal.Proof.LabelList
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FamilyTag
open LabelReader StackProgram Encoding BitArithmetic

theorem tag_field_exact (d : ℕ) : (field d).Exact ∧ (field d).Lawful := by
  constructor
  · intro w t u h; change splitTag d w=some (t,u) at h
    unfold splitTag at h; split at h
    · cases h; exact (List.take_append_drop d w).symm
    · contradiction
  · rintro ⟨bs,len⟩ t
    simp [field,splitTag,show d≤(bs++t).length by simp [←len],←len]

private theorem accept_cons (allow : Bits → Bool) (d : ℕ) (b : Bool) (w : Bits) :
    accept allow (d+1) (b::w)=accept (fun l => allow (b::l)) d w := by
  by_cases h : d≤w.length <;> simp [accept,splitTag,h,show (d+1≤(b::w).length)↔d≤w.length by simp]

private theorem tag_run [DecidableEq K] (i : K) (d : ℕ) (allow : Bits → Bool) (s : Ctl) (base : K → Bits) (w : Bits) :
    ∃ z j,j≤3*d+3 ∧ Executes (program i allow d) ⟨s,Function.update base i w⟩ j z ∧
      match accept allow d w with
      | none => z.state=arithmetic.put CountedReader.bad
      | some t => z=⟨arithmetic.put CountedReader.clean,Function.update base i t⟩ := by
  induction d generalizing allow s w with
  | zero =>
    refine ⟨_,1,by omega,.step _ _,?_⟩
    cases h : allow [] <;> simp [accept,splitTag,Op.exec,h]
  | succ d ih =>
    cases w with
    | nil =>
      refine ⟨_,3,by omega,.seq (.step _ _) (.no (by simp [Op.exec,arithmetic,packBit]) (.step _ _)),?_⟩
      simp [accept,splitTag,Op.exec,arithmetic]
    | cons b w =>
      obtain ⟨z,j,hj,run,post⟩ := ih (fun l => allow (b::l)) (arithmetic.put (packBit (some b))) w
      have pop := Executes.step (Op.pop i (fun (_ : Ctl) b => arithmetic.put (packBit b))) ⟨s,Function.update base i (b::w)⟩
      simp only [Op.exec,Function.update_self,List.head?_cons,List.tail_cons,Function.update_idem] at pop
      refine ⟨z,1+(j+1+1),by omega,?_,by simpa [accept_cons] using post⟩
      cases b
      · exact .seq pop (.yes rfl (.no rfl run))
      · exact .seq pop (.yes rfl (.yes rfl run))

theorem labelled_item_reader (p : Bool) (d : ℕ) (allow : Bits → Bool) (w n : Bits) (s : Ctl) (L : ℕ)
    (hn : n.length≤L) (hw : w.length≤L) : ∃ z j,j≤(expression p).bounds.2.eval L+22*L+3*d+34 ∧
    Executes (labelled p d allow) ⟨s,mem p w n [] [] []⟩ j z ∧
    itemPost p n z (residual p d allow (value n) w) := by
  let base := mem p [] n [] [] []
  have upd (u : Bits) : Function.update base (.inl .input) u=mem p u n [] [] [] := by
    funext k; rcases k with k|k; cases k <;> rfl; rfl
  obtain ⟨y,i,hi,tag,out⟩ := tag_run (Sum.inl (β:=Port Input (expression p).workspace) Buffer.input) d allow s base w
  rw [upd] at tag
  cases eq : accept allow d w with
  | none =>
    simp only [eq] at out
    refine ⟨_,i+(1+1),by omega,.seq tag (.yes (by rw [out]; rfl) (.step _ _)),?_⟩
    simp [residual,eq,Op.exec,itemPost]
  | some t =>
    simp only [eq,upd] at out; subst y
    have tl : t.length≤w.length := by
      unfold accept splitTag at eq; split at eq
      · simp only [bind,Option.bind_some] at eq; split at eq
        · cases eq; simp
        · contradiction
      · contradiction
    obtain ⟨z,j,hj,run,result⟩ := label_reader_execution p t n (arithmetic.put CountedReader.clean) L hn (tl.trans hw)
    refine ⟨z,i+(j+1),by omega,.seq tag (.no rfl run),?_⟩
    cases got : LabelReader.residual p (value n) t <;> simpa [residual,eq,got,itemPost] using result

end FamilyTag
end HYM072
