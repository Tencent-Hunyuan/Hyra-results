import Formal.HeaderStage
import Formal.Proof.BinaryWriter
import Formal.Proof.StateAllocation
import Formal.Proof.ParserRouting
import Formal.Proof.SourceGap
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace HeaderStage
open ParserStage LabelReader StackProgram BitArithmetic Encoding Polynomial

private theorem move (k : Reg) (ks : List Reg) (nodup : ks.Nodup) (diff : k∉ks)
    (t u : Reg → Bits) (s : Control Bool) (eq : Function.update (prefixed ks (t k).reverse t) k []=u) :
    Within (copyWords k ks) ⟨arithmetic.put s,t⟩ ((t k).length*(ks.length+3)+2) ⟨good,u⟩ := by
  obtain ⟨j,hj,run⟩ := pour_stack_execution k ks nodup diff t s
  rw [eq] at run
  exact ⟨j,hj,control_state_allocation arithmetic run⟩

private theorem size_frame (w u n d raw marks : Bits) (s : Option Bool) :
    (counter false).extend ⟨s,BinaryWriter.tapes raw d marks []⟩ (tapes w n [] u [] [] [])=
      ⟨s,tapes w n d u raw marks []⟩ := by unfold Allocation.extend; congr 1; funext i; cases i <;> rfl
private theorem header_frame (w d N marks : Bits) (s : Option Bool) :
    (counter true).extend ⟨s,BinaryWriter.tapes w d marks []⟩ (tapes [] [] N [] [] [] [])=
      ⟨s,tapes w d N [] [] marks []⟩ := by unfold Allocation.extend; congr 1; funext i; cases i <;> rfl

theorem value_of_binary_size (n : ℕ) : value n.bits=n := by
  have eq := BinaryWriter.normalized_payload n
  have enc : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  rw [← eq,List.reverse_reverse] at enc
  cases e : n.bits with
  | nil => simpa [e,value] using enc
  | cons b l => simpa [e] using enc

theorem raw_header_stage : Nonempty (Stage header) := by
  let budget : Polynomial ℕ := 50*(X+1)^2+30
  apply stage_from_program route header prepare budget
  intro c N bounded
  let w := c Shared.text
  let n := c Shared.vertices
  let l := c Shared.size
  have h (k) := bounded k
  have wlen : w.length≤N := h _
  have nlen : n.length≤N := h _
  have llen : l.length≤N := h _
  have beginEq : route.input c=tapes w n l [] [] [] [] := by funext k; cases k <;> rfl
  obtain ⟨i,hi,clearN⟩ := move .vertices [] (by decide) (by decide) (tapes w n l [] [] [] []) (tapes w [] l [] [] [] []) (packBit none)
    (by funext k; cases k <;> rfl)
  obtain ⟨j,hj,clearL⟩ := move .size [] (by decide) (by decide) (tapes w [] l [] [] [] []) (tapes w [] [] [] [] [] []) (packBit none)
    (by funext k; cases k <;> rfl)
  obtain ⟨k,hk,save⟩ := move .text [.mirror] (by decide) (by decide) (tapes w [] [] [] [] [] []) (tapes [] [] [] w.reverse [] [] []) (packBit none)
    (by funext j; cases j <;> simp [Function.update,prefixed,tapes])
  obtain ⟨m,hm,copy⟩ := move .mirror [.text,.copy] (by decide) (by decide) (tapes [] [] [] w.reverse [] [] []) (tapes w [] [] [] w [] []) (packBit none)
    (by funext j; cases j <;> simp [Function.update,prefixed,tapes])
  obtain ⟨i',ci,run⟩ := BinaryWriter.count_input_execution w [] none
  have r := register_allocation_execution (counter false) (tapes w [] [] [] [] [] []) run
  simp only [size_frame] at r
  obtain ⟨vertices,tail,s,hn,⟨j',cj,headerRun⟩,spec⟩ := BinaryWriter.unary_header_reader w [] none
  have t := register_allocation_execution (counter true) (tapes [] [] w.length.bits [] [] [] []) headerRun
  simp only [header_frame] at t
  have full := Executes.seq clearN (.seq clearL (.seq save (.seq copy (.seq (control_state_allocation bitState r)
    (.seq (control_state_allocation bitState t) (Executes.step tag _))))))
  rw [beginEq]
  refine ⟨_,_,?_,full,?_⟩
  · change i≤n.length*3+2 at hi; change j≤l.length*3+2 at hj
    change k≤w.length*4+2 at hk; change m≤w.reverse.length*5+2 at hm
    rw [List.length_reverse] at hm
    simp [budget,eval_add,eval_mul,eval_pow]
    have bs := Nat.mul_le_mul wlen (by omega : 6*w.length+7≤6*N+7)
    nlinarith
  · cases e : readUnary w with
    | none =>
      have stop : s=none := by simpa [BinaryWriter.headerResult,e] using spec
      simpa [header,show c Shared.text=w by rfl,e,Op.exec,tag,bitState,arithmetic,packBit,stop,StateAllocation.mem]
    | some q =>
      obtain ⟨a,b⟩ := q
      have out : vertices=a ∧ tail=b ∧ s=some false := by simpa [BinaryWriter.headerResult,e] using spec
      obtain ⟨rfl,rfl,rfl⟩ := out
      simp only [header,show c Shared.text=w by rfl,e,Option.map_some]
      refine ⟨rfl,?_,?_⟩
      · funext j; cases j <;> rfl
      · intro j; cases j with
        | text => have eq := unary_decode_exact w vertices tail e; rw [eq] at wlen; simp at wlen; exact le_trans (Nat.le_add_left ..) wlen
        | vertices => exact (BinaryWriter.digits_length _).trans (hn.trans wlen)
        | size => exact (BinaryWriter.digits_length _).trans wlen

end HeaderStage
end HYM072
