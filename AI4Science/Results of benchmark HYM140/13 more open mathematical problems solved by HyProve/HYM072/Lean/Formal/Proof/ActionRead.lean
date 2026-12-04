import Formal.ActionRead
import Formal.Proof.ActionCost
import Formal.Proof.EdgeHistory
import Formal.Proof.BinaryWriter
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader Encoding Polynomial
variable {R : Type} [DecidableEq R]

theorem read_integer_register (text dst : R) (ne : text≠dst) (s : Store R) (n : ℕ) (tail : Bits)
    (eq : s text=uint n++tail) (empty : s dst=[]) :
    Runs (Action.uint text dst ne) s (Function.update (Function.update s text tail) dst (payload n).reverse)
      (8*(s text).length+8) := by
  obtain ⟨j,hj,r⟩ := UIntReader.read_valid_uint (s text) [] tail UIntReader.start n (eq ▸ read_uint_code ..)
  simp only [List.append_nil] at r
  have map (v : UIntReader.V) (w d : Bits) : (uintPorts text dst ne).extend ⟨v,UIntReader.tapes w [] d⟩ (fresh s)=
      ⟨v,fresh (Function.update (Function.update s text w) dst d)⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with k|u
    · by_cases e : k=text
      · subst k; simp [uintPorts,fresh,UIntReader.tapes,Function.update,ne,ne.symm]
      · by_cases h : k=dst <;> simp [uintPorts,fresh,UIntReader.tapes,Function.update,e,h,ne.symm]
    · cases u; rfl
  have ar := register_allocation_execution (uintPorts text dst ne) (fresh s) r
  have entry : Function.update (Function.update s text (s text)) dst []=s := by
    rw [Function.update_eq_self,←empty,Function.update_eq_self]
  rw [map,map,entry] at ar
  exact ⟨_,by omega,.seq (.step (.load (fun _ => parser.put UIntReader.start)) _) (.seq (control_state_allocation parser ar) (.step _ _))⟩

theorem destructive_length_register (text dst : R) (ne : text≠dst) (s : Store R) (empty : s dst=[]) :
    Runs (Action.length text dst ne) s (Function.update (Function.update s text []) dst (s text).length.bits)
      ((s text).length*(6*(s text).length+7)+2) := by
  obtain ⟨j,hj,r⟩ := BinaryWriter.count_input_execution (s text) [] none
  have map (w d : Bits) : (countPorts text dst ne).extend ⟨(none : BinaryWriter.V),BinaryWriter.tapes w d [] []⟩ (fresh s)=
      ⟨none,fresh (Function.update (Function.update s text w) dst d)⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with k|b
    · by_cases e : k=text
      · subst k; simp [countPorts,fresh,BinaryWriter.tapes,Function.update,ne,ne.symm]
      · by_cases h : k=dst <;> simp [countPorts,fresh,BinaryWriter.tapes,Function.update,e,h,ne.symm]
    · cases b <;> rfl
  have ar := register_allocation_execution (countPorts text dst ne) (fresh s) r
  have entry : Function.update (Function.update s text (s text)) dst []=s := by
    rw [Function.update_eq_self,←empty,Function.update_eq_self]
  rw [map,map,entry] at ar
  exact ⟨j,hj,control_state_allocation arithmetic (control_state_allocation encoderControl ar)⟩

theorem skip_unary_register (text : R) (s : Store R) (n : ℕ) (tail : Bits) (eq : s text=unarySize n++tail) :
    Runs (Action.skipUnary text) s (Function.update s text tail) (2*n+3) := by
  have frame (w : Bits) : Function.update (fresh (W:=Empty) s) (.inl text) w=fresh (Function.update s text w) := by
    funext k; rcases k with r|w
    · by_cases e : r=text <;> simp [e,fresh,Function.update]
    · rfl
  obtain ⟨j,hj,r⟩ := EdgeHistory.while_prefix (.inl text) true n (false::tail) (fresh (W:=Empty) s) ready (by simp)
  simp only [frame,List.head?_cons,List.tail_cons] at r
  have e : List.replicate n true++false::tail=s text := by simp [eq,unarySize]
  rw [e,Function.update_eq_self] at r
  exact ⟨_,by omega,.seq r (.step _ _)⟩

theorem read_sign_register (text dst : R) (ne : text≠dst) (s : Store R) (b : Bool) (tail : Bits) (eq : s text=b::tail)
    (empty : s dst=[]) :
    Runs (Action.sign text dst) s (Function.update (Function.update s text tail) dst [b]) 3 := by
  apply run_primitive
  let t := Function.update s text tail
  have a := Executes.step (Op.pop text (fun (_ : Control Bool) x => packBit x)) ⟨packBit none,s⟩
  simp only [Op.exec,eq,List.head?_cons,List.tail_cons] at a
  have p := Executes.step (Op.push dst (fun v : Control Bool => v.2.1.getD false)) ⟨packBit (some b),t⟩
  have h : t dst=[] := by simp [t,ne.symm,empty]
  simp only [Op.exec,packBit,Option.getD_some,h] at p
  exact ⟨3,le_rfl,.seq a (.seq p (.step _ _))⟩

end RegisterAction
end HYM072
