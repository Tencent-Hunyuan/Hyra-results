import Formal.SupportListCore
import Formal.Proof.ParserRouting
import Formal.Proof.LabelReader
import Formal.Proof.ValidatedList
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace SupportListCore
open BitArithmetic StackProgram Encoding LabelReader LabelList Polynomial ParserStage

private theorem head_frame (p : Bool) (s : UIntReader.V) (w n x : Bits) :
    (headReg p).extend ⟨s,UIntReader.tapes w [] x⟩ (tapes p [] n [])=⟨s,tapes p w n x⟩ := by
  unfold Allocation.extend; congr 1; funext i
  rcases i with i|(i|i)
  · cases i <;> rfl
  · cases i <;> rfl
  · rfl


theorem counted_item_execution (p : Bool) (read : ℕ → Bits → Option Bits) (alg : Item p read) (w n : Bits) (v : Ctl) (L : ℕ) (hw : w.length≤L) (hn : n.length≤L) :
    ∃ z j,j≤(listBudget alg.cost).eval L ∧ Executes (listProgram p alg.code) ⟨v,tapes p w n []⟩ j z ∧
    listPost p n z (listResidual read (value n) w) := by
  let C := alg.cost.eval L
  obtain ⟨ok,r,ds,j,hj,run,spec⟩ := uint_on_raw w
  have alloc := register_allocation_execution (headReg p) (tapes p [] n []) run
  simp only [head_frame] at alloc
  have head : Executes (count p) ⟨v,tapes p w n []⟩ (1+j) ⟨parser.put (UIntReader.payloadState ok none),tapes p r n ds⟩ :=
    .seq (.step _ _) (control_state_allocation parser alloc)
  have low : (listBudget alg.cost).eval L=(L+2)*(alg.cost.eval L+16*L+20)+8*L+10 := by simp [listBudget,eval_add,eval_mul]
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
    have step (w : Bits) (h : w.length≤L) := alg.run w n L h hn
    obtain ⟨z,i,hi,rest,endSpec⟩ := CountedReader.counted_reader_polynomial arithmetic alg.code
      (read (value n)) (fun w => mem p w n [] [] []) C L (alg.consumes (value n))
      (fun w h => by
        obtain ⟨z,j,hj,pr,s⟩ := step w h
        refine ⟨z,j,hj,pr,?_⟩
        cases e : read (value n) w with
        | none => simp [e,itemPost] at s; simp [s,arithmetic,CountedReader.bad]
        | some t => simpa [e,itemPost] using s)
      r x CountedReader.clean (by omega)
    refine ⟨z,_,?_,.seq head (.yes rfl (.seq (.step _ _) rest)),?_⟩
    · rw [low]
      have a : r.length+2≤L+2 := by omega
      have b : C+16*x.length+20≤alg.cost.eval L+16*L+20 := by dsimp only [C]; omega
      have := hi.trans (Nat.mul_le_mul a b); omega
    · have vx : value x=k := by simp [x,word_value_unpack,unpack_payload]
      cases q : CountedReader.skip (read (value n)) k r <;>
        simpa only [listResidual,eq,bind,Option.bind_some,vx,q,LabelList.tapes,listPost] using endSpec

private theorem list_shrinks {p : Bool} {read : ℕ → Bits → Option Bits} (alg : Item p read) (n : ℕ) (w r : Bits) (h : listResidual read n w=some r) :
    r.length<w.length := by
  cases u : readUInt w with
  | none => simp [listResidual,u] at h
  | some q =>
    obtain ⟨k,t⟩ := q
    have lt := (decoded_bounds t k w u).1
    have h' : CountedReader.skip (read n) k t=some r := by simpa [listResidual,u] using h
    have size := CountedReader.skip_consumption _ (alg.consumes n) k t r h'
    omega

theorem counted_item_stage (p : Bool) (read : ℕ → Bits → Option Bits) (alg : Item p read) : Nonempty (Stage (cursorStep read)) := by
  apply stage_from_program (listRouting p) (cursorStep read) (listProgram p alg.code) (listBudget alg.cost)
  intro c N h
  obtain ⟨z,j,hj,run,spec⟩ := counted_item_execution p read alg (c .text) (c .vertices) good N (h _) (h _)
  have eq : (listRouting p).input c=LabelList.tapes p (c .text) (c .vertices) [] := by
    funext k
    rcases k with i|(i|i)
    · cases i <;> rfl
    · cases i <;> rfl
    · cases i with
      | input l => cases l <;> rfl
      | work | output => rfl
  refine ⟨z,j,hj,eq ▸ run,?_⟩
  cases e : listResidual read (value (c .vertices)) (c .text) with
  | none => simpa [cursorStep,e,bad,listPost] using spec
  | some t =>
    simp only [e,listPost] at spec; subst z
    simp only [cursorStep,e,Option.map_some]
    refine ⟨rfl,?_,?_⟩
    · funext i; cases i <;> rfl
    · intro i; cases i with
      | text => exact (list_shrinks alg _ _ _ e).le.trans (h _)
      | vertices | size => exact h _

end SupportListCore
end HYM072
