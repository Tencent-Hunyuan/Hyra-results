import Formal.ParserTag
import Formal.Proof.ParserDecision
import Formal.Proof.BinaryTransfer
import Formal.Proof.StateAllocation
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open StackProgram LabelReader BitArithmetic Turing Polynomial

theorem tagged_program_machine [DecidableEq K] [Fintype K] (p : Program K Ctl) (input : K)
    (D : Polynomial ℕ) (f : Bits → Bool)
    (exec : ∀ w : Bits,∃ z j,j≤D.eval w.length ∧ Executes p ⟨good,Function.update (fun _ => []) input w⟩ j z ∧ (!z.state.1.1)=f w) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => f w::w)) := by
  let code := tagInput p input
  apply polynomial_output_stack code (.inr input) (.inl true) good (D+9*X+6)
  intro w
  let slot : Bool ⊕ K := .inr input
  let L (x y t : Bits) : Bool ⊕ K → Bits
    | .inl false => x
    | .inl true => y
    | .inr k => if k=input then t else []
  have start : Function.update (fun _ : Bool ⊕ K => []) slot w=L [] [] w := by
    funext k; rcases k with b|i
    · cases b <;> rfl
    · by_cases eq : i=input
      · subst i; simp only [slot,L,ite_true,Function.update_self]
      · simp only [slot,L,eq,ite_false,Function.update_of_ne (fun h => eq (Sum.inr.inj h))]
  have move (k : Bool ⊕ K) (ks : List (Bool ⊕ K)) (hn : ks.Nodup) (hk : k∉ks) (x y : Bool ⊕ K → Bits)
      (eq : Function.update (prefixed ks (x k).reverse x) k []=y) :
      Within ((pour k ks).allocateState arithmetic) ⟨good,x⟩ ((x k).length*(ks.length+3)+2) ⟨good,y⟩ := by
    obtain ⟨j,hj,run⟩ := pour_stack_execution k ks hn hk x (packBit none)
    rw [eq] at run
    exact ⟨j,hj,control_state_allocation arithmetic run⟩
  obtain ⟨i,hi,first⟩ := move slot [.inl false] (by simp) (by simp [slot]) (L [] [] w) (L w.reverse [] []) (by
    funext k; rcases k with b|j
    · cases b <;> simp [L,slot,prefixed,Function.update]
    · by_cases eq : j=input <;> simp [L,slot,prefixed,Function.update,eq])
  obtain ⟨j,hj,next⟩ := move (.inl false) [slot,.inl true] (by simp [slot]) (by simp [slot]) (L w.reverse [] []) (L [] w w) (by
    funext k; rcases k with b|j
    · cases b <;> simp [L,slot,prefixed,Function.update]
    · by_cases eq : j=input <;> simp [L,slot,prefixed,Function.update,eq])
  obtain ⟨z,t,ht,run,flag⟩ := exec w
  have ar := register_allocation_execution (tagBank K) (L [] w w) run
  have eq : (tagBank K).extend ⟨good,Function.update (fun _ => []) input w⟩ (L [] w w)=⟨good,L [] w w⟩ := by
    unfold Allocation.extend; congr 1; funext k; cases k with
    | inl => rfl
    | inr k => by_cases e : k=input <;> simp [L,e,tagBank,Function.update]
  rw [eq] at ar
  rw [start]
  refine ⟨_,_,?_,.seq first (.seq next (.seq ar (.step _ _))),?_⟩
  · simp [L,slot] at hi hj; simp [eval_add,eval_mul]; omega
  · simp [Op.exec,Allocation.extend,tagBank,L,flag]

theorem tagged_stage_machine (f : Cursor → Option Cursor) (a : Stage f) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => (f (initial w)).isSome::w)) := by
  apply tagged_program_machine a.code (.inl Shared.text) a.cost
  intro w
  have bound : bounded (initial w) w.length := by intro i; cases i <;> simp [initial]
  obtain ⟨z,j,hj,run,spec⟩ := a.runs (initial w) w.length bound
  have eq : fresh (W:=a.W) (initial w)=Function.update (fun _ => []) (.inl Shared.text) w := by
    funext k; rcases k with i|k
    · cases i <;> rfl
    · rfl
  rw [eq] at run
  refine ⟨z,j,hj,run,?_⟩
  cases h : f (initial w) with
  | none => have e : z.state=bad := by simpa [Post,h] using spec
            rw [e]; rfl
  | some _ => simp only [Post,h] at spec; rw [spec.1]; rfl

end ParserStage
end HYM072
