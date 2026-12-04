import Formal.BitGuard
import Formal.Proof.InputPrefix
import Formal.Proof.StackExtension
import Formal.Proof.GuardedMachine
import Formal.Proof.BinaryTransfer
import Mathlib.Tactic
namespace HYM072
namespace BitGuard
open BitArithmetic StackProgram Turing Polynomial

private theorem rotate (w : Bits) (b : Bool) :
    Within shift ⟨packBit none,tapes (w++[b]) [] [] []⟩ (8*w.length+20) ⟨packBit none,tapes [] [] [] (b::w)⟩ := by
  have transfer (k : Slot) (ks : List Slot) (nd : ks.Nodup) (ne : k∉ks) (x y : Slot → Bits) (v : Control Bool)
      (eq : Function.update (prefixed ks (x k).reverse x) k []=y) :
      Within (pour k ks) ⟨v,x⟩ ((x k).length*(ks.length+3)+2) ⟨packBit none,y⟩ := by
    have r := pour_stack_execution k ks nd ne x v; rwa [eq] at r
  obtain ⟨i,hi,r⟩ := transfer .input [.reverse] (by decide) (by decide) (tapes (w++[b]) [] [] []) (tapes [] (b::w.reverse) [] []) (packBit none)
    (by funext k; cases k <;> first | rfl | simp [tapes,Function.update,prefixed])
  have p := Executes.step (Op.pop Slot.reverse (fun (_ : Control Bool) b => packBit b)) ⟨packBit none,tapes [] (b::w.reverse) [] []⟩
  have eq : Function.update (tapes [] (b::w.reverse) [] []) .reverse w.reverse=tapes [] w.reverse [] [] := by funext k; cases k <;> rfl
  change Executes _ _ 1 ⟨packBit (some b),Function.update (tapes [] (b::w.reverse) [] []) Slot.reverse w.reverse⟩ at p
  rw [eq] at p
  have q := Executes.step (Op.push Slot.flag (fun v : Control Bool => v.2.1.getD false)) ⟨packBit (some b),tapes [] w.reverse [] []⟩
  have eq' : Function.update (tapes [] w.reverse [] []) .flag [b]=tapes [] w.reverse [b] [] := by funext k; cases k <;> rfl
  change Executes _ _ 1 ⟨_,Function.update (tapes [] w.reverse [] []) Slot.flag [b]⟩ at q
  rw [eq'] at q
  obtain ⟨j,hj,u⟩ := transfer .reverse [.output] (by decide) (by decide) (tapes [] w.reverse [b] []) (tapes [] [] [b] w) (packBit (some b))
    (by funext k; cases k <;> first | rfl | simp [tapes,Function.update,prefixed])
  obtain ⟨l,hl,v⟩ := transfer .flag [.output] (by decide) (by decide) (tapes [] [] [b] w) (tapes [] [] [] (b::w)) (packBit none)
    (by funext k; cases k <;> rfl)
  change i≤(w++[b]).length*4+2 at hi; change j≤w.reverse.length*4+2 at hj; change l≤6 at hl
  simp only [List.length_append,List.length_singleton,List.length_reverse] at hi hj
  exact ⟨_,by omega,.seq r (.seq p (.seq q (.seq u v)))⟩

theorem tag_computed_bit (p : Bits → Bool) (M : TM2ComputableInPolyTime id id (fun w => [p w])) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => p w::w)) := by
  obtain ⟨rot,⟨R⟩,spec⟩ := polynomial_extension_on_encodings shift .input .output (packBit none) (8*X+20)
    (fun a : Bits × Bool => a.1++[a.2]) (fun a => a.2::a.1) (by
      rintro ⟨w,b⟩
      obtain ⟨i,hi,r⟩ := rotate w b
      have eq : Function.update (fun _ : Slot => []) .input (w++[b])=tapes (w++[b]) [] [] [] := by funext k; cases k <;> rfl
      exact ⟨_,i,by simp; omega,eq ▸ r,rfl⟩)
  obtain ⟨prefixedMachine⟩ := InputPrefix.prepend_mapped_input _ M id
  have both := SequenceMachine.polynomial_time_composition id id id false _ _ prefixedMachine R
  have eq : (rot ∘ (fun w : Bits => w.map id++[p w]))=(fun w => p w::w) := by
    funext w; simpa using spec (w,p w)
  rwa [eq] at both

theorem conditional_function (p : Bits → Bool) (f : Bits → Bits) (fallback : Bits)
    (P : TM2ComputableInPolyTime id id (fun w => [p w])) (F : TM2ComputableInPolyTime id id f) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => if p w then f w else fallback)) := by
  obtain ⟨tag⟩ := tag_computed_bit p P
  obtain ⟨guard⟩ := GuardedMachine.guarded_bit_machine f F fallback
  exact SequenceMachine.polynomial_time_composition id id id false _ _ tag guard

end BitGuard
end HYM072
