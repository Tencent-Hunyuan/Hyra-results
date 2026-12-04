import Formal.RegisterAction
import Formal.Proof.CountedReader
import Formal.Proof.StackExtension
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader
variable {R : Type} [DecidableEq R]

private theorem frame (a : Allocation W U) (s : Store R) :
    (side R a).extend ⟨ready,fresh s⟩ (fun _ => [])=⟨ready,fresh s⟩ := by
  unfold Allocation.extend; congr 1; funext k; rcases k with r|u
  · rfl
  · cases e : a.source u <;> simp [side,e,fresh]

theorem run_sequence (a b : Action R) (x y z : Store R) (i j : ℕ)
    (first : Runs a x y i) (last : Runs b y z j) : Runs (a.seq b) x z (i+j) := by
  obtain ⟨k,hk,r⟩ := first
  obtain ⟨m,hm,s⟩ := last
  have p := register_allocation_execution (side R (WordWriter.leftBank a.W b.W)) (fun _ => []) r
  have q := register_allocation_execution (side R (WordWriter.rightBank a.W b.W)) (fun _ => []) s
  simp only [frame] at p q
  exact ⟨k+m,Nat.add_le_add hk hm,.seq p q⟩

theorem run_primitive (p : Program R (Control Bool)) (s t : Store R) (C : ℕ)
    (exec : Within p ⟨packBit none,s⟩ C ⟨packBit none,t⟩) : Runs (Action.primitive p) s t C := by
  obtain ⟨j,hj,r⟩ := exec
  have lift (x : Store R) : (publicSlots R Empty).extend ⟨packBit none,x⟩ (fun _ => [])=⟨packBit none,fresh x⟩ := by
    unfold Allocation.extend; congr 1; funext k; cases k <;> rfl
  have z := register_allocation_execution (publicSlots R Empty) (fun _ => []) r
  simp only [lift] at z
  exact ⟨j,hj,control_state_allocation arithmetic z⟩

private def loopStore (s : Store R) (c t : Bits) : Store (R ⊕ (Slot ⊕ W))
  | .inl r => s r
  | .inr (.inl .left) => c
  | .inr (.inl .right) => t
  | _ => []

private theorem emptyStore (s : Store R) : loopStore (W:=W) s [] []=fresh s := by
  funext k; rcases k with r|(k|w) <;> first | rfl | cases k <;> rfl

theorem run_counted (c : R) (a : Action R) (start : Store R) (data : ℕ → Store R) (C : ℕ)
    (entry : Function.update start c []=data 0)
    (body : ∀ j,j<value (start c) → Runs a (data j) (data (j+1)) C) :
    Runs (a.counted c) start (data (value (start c)))
      (8*(start c).length+4+(value (start c)+1)*(C+16*(start c).length+20)) := by
  let x := start c
  let t := loopStore (W:=a.W) (data 0) [] x.reverse
  have eq₁ : Function.update (prefixed [.inr (.inl Slot.right)] x.reverse (fresh (W:=Slot ⊕ a.W) start)) (.inl c) []=t := by
    dsimp only [t]; rw [←entry]; funext k; rcases k with r|(k|w)
    · by_cases e : r=c <;> simp [loopStore,t,fresh,prefixed,Function.update,e]
    · cases k <;> simp [t,loopStore,prefixed,Function.update,fresh]
    · rfl
  obtain ⟨j,hj,r⟩ := pour_stack_execution (Sum.inl (β:=Slot ⊕ a.W) c) [.inr (.inl Slot.right)] (by simp) (by simp)
    (fresh start) (packBit none)
  change Executes _ _ j ⟨_,Function.update (prefixed _ x.reverse _) _ []⟩ at r
  rw [eq₁] at r
  have eq₂ : Function.update (prefixed [.inr (.inl Slot.left)] x.reverse.reverse t) (.inr (.inl Slot.right)) []=loopStore (data 0) x [] := by
    rw [List.reverse_reverse]; funext k; rcases k with r|(k|w) <;> first | rfl | cases k <;> simp [t,loopStore,Function.update,prefixed]
  obtain ⟨k,hk,s⟩ := pour_stack_execution (Sum.inr (α:=R) (Sum.inl (β:=a.W) Slot.right)) [.inr (.inl Slot.left)]
    (by simp) (by simp) t (packBit none)
  change Executes _ _ k ⟨_,Function.update (prefixed _ x.reverse.reverse _) _ []⟩ at s
  rw [eq₂] at s
  obtain ⟨i,hi,loop⟩ := CountedReader.binary_counted_fold arithmetic a.code (fun j => fresh (data j)) x C (packBit none) body
  have map (w : Bits) (z : Store R) : (reorder R a.W).extend ⟨ready,CountedReader.memory w (fresh z)⟩ (fun _ => [])=
      ⟨ready,loopStore z w []⟩ := by
    unfold Allocation.extend; congr 1; funext q; rcases q with r|(k|w) <;> first | rfl | cases k <;> rfl
  change Executes _ ⟨ready,CountedReader.memory x (fresh (data 0))⟩ i ⟨ready,CountedReader.memory [] (fresh (data (value x)))⟩ at loop
  have scaled := register_allocation_execution (reorder R a.W) (fun _ => []) loop
  simp only [map,emptyStore] at scaled
  change j≤x.length*4+2 at hj; change k≤x.reverse.length*4+2 at hk; rw [List.length_reverse] at hk
  exact ⟨_,by change _≤8*x.length+4+(value x+1)*(C+16*x.length+20); omega,
    .seq (control_state_allocation arithmetic r) (.seq (control_state_allocation arithmetic s) scaled)⟩

theorem compiled_register_action [Fintype R] (a : Action R) (input output : R) (enc ans : A → Bits)
    (D : Polynomial ℕ) (exec : ∀ u,∃ s,Runs a (Function.update (fun _ => []) input (enc u)) s (D.eval (enc u).length) ∧ s output=ans u) :
    ∃ g : Bits → Bits,Nonempty (Turing.TM2ComputableInPolyTime id id g) ∧ ∀ u,g (enc u)=ans u := by
  apply polynomial_extension_on_encodings a.code (.inl input) (.inl output) ready D enc ans
  intro u; obtain ⟨s,⟨i,hi,r⟩,ans⟩ := exec u
  have start : fresh (W:=a.W) (Function.update (fun _ => []) input (enc u))=Function.update (fun _ => []) (.inl input) (enc u) := by
    funext k; rcases k with j|w
    · by_cases e : j=input <;> simp [fresh,Function.update,e]
    · rfl
  rw [start] at r
  exact ⟨_,i,hi,r,ans⟩

end RegisterAction
end HYM072
