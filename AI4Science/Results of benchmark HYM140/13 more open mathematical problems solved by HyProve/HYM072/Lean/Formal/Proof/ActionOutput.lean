import Formal.ActionOutput
import Formal.Proof.RegisterAction
import Formal.Proof.FieldWriter
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader
variable {R : Type} [DecidableEq R]

private def registers (W : Type) (s : Store R) (result tmp : Bits) : Store (R ⊕ (W ⊕ Bool))
  | .inl i => s i | .inr (.inr false) => result | .inr (.inr true) => tmp | _ => []

private theorem empty_regs (W : Type) (s : Store R) : registers W s [] []=fresh s := by
  funext k; rcases k with r|(w|b) <;> first | rfl | cases b <;> rfl

private theorem lift_output (W : Type) (s : Store R) (out : Bits) :
    (producerPorts R W).extend ⟨packBit none,bank s out⟩ (fun _ => [])=⟨packBit none,registers W s out []⟩ := by
  unfold Allocation.extend; congr 1; funext k; rcases k with r|(w|b) <;> first | rfl | cases b <;> rfl

theorem store_binary_result {W : Type} [Fintype W] [DecidableEq W] (dest : R) (p : Program (Port R W) (Control Bool))
    (s : Store R) (out : Bits) (C : ℕ)
    (exec : Within p ⟨packBit none,bank s []⟩ C ⟨packBit none,bank s out⟩) :
    Runs (Action.storeResult dest p) s (Function.update s dest out) (C+3*(s dest).length+8*out.length+6) := by
  let src := Sum.inr (α:=R) (Sum.inr (α:=W) false)
  let tmp := Sum.inr (α:=R) (Sum.inr (α:=W) true)
  let dst := Sum.inl (β:=W ⊕ Bool) dest
  let t := Function.update s dest []
  obtain ⟨i,hi,r⟩ := exec
  have put := register_allocation_execution (producerPorts R W) (fun _ => []) r
  simp only [lift_output] at put
  obtain ⟨j,hj,clear⟩ := pour_stack_execution dst [] (by simp) (by simp) (registers W s out []) (packBit none)
  have eq₁ : Function.update (prefixed [] (s dest).reverse (registers W s out [])) dst []=registers W t out [] := by
    funext k; rcases k with k|(w|b)
    · by_cases e : k=dest <;> simp [dst,t,registers,prefixed,Function.update,e]
    · rfl
    · cases b <;> rfl
  change Executes _ _ j ⟨_,Function.update (prefixed [] (s dest).reverse _) dst []⟩ at clear
  rw [eq₁] at clear
  obtain ⟨k,hk,reverse⟩ := pour_stack_execution src [tmp] (by simp) (by simp [src,tmp]) (registers W t out []) (packBit none)
  have eq₂ : Function.update (prefixed [tmp] out.reverse (registers W t out [])) src []=registers W t [] out.reverse := by
    funext k; rcases k with k|(w|b) <;> first | rfl | cases b <;> simp [src,tmp,prefixed,registers,Function.update]
  change Executes _ _ k ⟨_,Function.update (prefixed [tmp] out.reverse _) src []⟩ at reverse
  rw [eq₂] at reverse
  obtain ⟨l,hl,write⟩ := pour_stack_execution tmp [dst] (by simp) (by simp [dst,tmp]) (registers W t [] out.reverse) (packBit none)
  have eq₃ : Function.update (prefixed [dst] out.reverse.reverse (registers W t [] out.reverse)) tmp []=registers W (Function.update s dest out) [] [] := by
    rw [List.reverse_reverse]; funext k; rcases k with k|(w|b)
    · by_cases e : k=dest <;> simp [dst,tmp,t,registers,prefixed,Function.update,e]
    · rfl
    · cases b <;> rfl
  change Executes _ _ l ⟨_,Function.update (prefixed [dst] out.reverse.reverse _) tmp []⟩ at write
  rw [eq₃] at write
  rw [empty_regs] at put write
  change j≤(s dest).length*3+2 at hj
  change k≤out.length*4+2 at hk; change l≤out.reverse.length*4+2 at hl; rw [List.length_reverse] at hl
  have all := control_state_allocation arithmetic (Executes.seq put (Executes.seq clear (Executes.seq reverse write)))
  exact ⟨_,by omega,all⟩

theorem set_expression_register (dest : R) (e : WordExpr R) (s : Store R) (L : ℕ) (h : ∀ i,(s i).length≤L) :
    Runs (Action.setExpr dest e) s (Function.update s dest (e.digits s))
      (e.bounds.2.eval L+3*(s dest).length+8*(e.digits s).length+6) := by
  apply store_binary_result; simpa using (word_expression_correct e s L h []).2.2

theorem set_format_register {f : Store R → Bits} (dest : R) (F : FieldWriter R f) (s : Store R) (L : ℕ) (h : ∀ i,(s i).length≤L) :
    Runs (Action.format dest F) s (Function.update s dest (f s)) (F.time.eval L+3*(s dest).length+8*(f s).length+6) := by
  apply store_binary_result; simpa using F.correct s L h []

theorem pour_register (source : R) (ks : List R) (nd : ks.Nodup) (ne : source∉ks) (s : Store R) :
    Runs (Action.pour source ks) s (Function.update (prefixed ks (s source).reverse s) source []) ((s source).length*(ks.length+3)+2) :=
  run_primitive _ _ _ _ (pour_stack_execution source ks nd ne s (packBit none))

end RegisterAction
end HYM072
