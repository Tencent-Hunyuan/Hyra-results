import Formal.ParserDecision
import Formal.Proof.ParserStage
import Formal.Proof.StackProgram
import Formal.Proof.MachineCleanup
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open StackProgram LabelReader Turing Polynomial

theorem polynomial_output_stack [DecidableEq K] [Fintype K] [Fintype V] (p : Program K V) (input output : K)
    (v : V) (D : Polynomial ℕ) (f : Bits → Bits)
    (exec : ∀ w,∃ z j,j≤D.eval w.length ∧ Executes p ⟨v,Function.update (fun _ => []) input w⟩ j z ∧ z.tapes output=f w) :
    Nonempty (TM2ComputableInPolyTime id id f) := by
  let tm := StackProgram.machine p input output v
  let T := D+Polynomial.C (MachineCleanup.count tm)*(X+D*Polynomial.C (MachineCleanup.maxPush tm)+1)+1
  let cleanup := MachineCleanup.machine tm (fun _ => true) []
  refine ⟨{tm:=cleanup
           inputAlphabet:=Equiv.refl Bool
           outputAlphabet:=Equiv.refl Bool
           time:=T
           outputsFun:=?_}⟩
  intro w
  apply Classical.choice
  obtain ⟨z,j,hj,run,answer⟩ := exec w
  have start : Function.update (fun _ => []) input w=(initList tm w).stk := by
    funext k; by_cases eq : k=input
    · subst k; simp [initList,tm,StackProgram.machine]
    · simp [eq,initList,tm,StackProgram.machine]
  rw [start] at run
  have execution : (flip Option.bind tm.step)^[j] (some (initList tm w))=some (cfg none z) :=
    compiled_program_execution run id none _ (fun _ => rfl)
  have reached := clock_tick_of_execution tm _ _ _ execution
  have halted : ((clockTick tm)^[j] (initList tm w)).l=none := by rw [reached]; rfl
  obtain ⟨h⟩ := MachineCleanup.clean_machine_output tm (fun _ => true) [] j w halted
  rw [reached] at h
  change TM2OutputsInTime cleanup w (some (z.tapes output)) _ at h
  rw [answer] at h
  have budget : j+MachineCleanup.count tm*(w.length+j*MachineCleanup.maxPush tm+1)+1≤T.eval w.length := by
    simp [T,eval_add,eval_mul]; gcongr
  change Nonempty (TM2OutputsInTime cleanup (w.map id) (some ((f w).map id)) _)
  simp only [List.map_id_fun,id_eq]
  exact ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans budget⟩⟩

theorem polynomial_flag_machine [DecidableEq K] [Fintype K] [Fintype V] (p : Program K V) (input : K) (v : V)
    (test : V → Bool) (D : Polynomial ℕ) (f : Bits → Bool)
    (exec : ∀ w : Bits,∃ z j,j≤D.eval w.length ∧ Executes p ⟨v,Function.update (fun _ => []) input w⟩ j z ∧ test z.state=f w) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => [f w])) := by
  apply polynomial_output_stack (writeFlag p test) (some input) none v (D+1)
  intro w
  obtain ⟨z,j,hj,run,answer⟩ := exec w
  let frame : Option K → Bits := fun _ => []
  have r := register_allocation_execution (flagSlots K) frame run
  have start : (flagSlots K).extend ⟨v,Function.update (fun _ => []) input w⟩ frame=
      ⟨v,Function.update (fun _ => []) (some input) w⟩ := by
    unfold Allocation.extend; congr 1; funext i; cases i with
    | none => simp [flagSlots,frame]
    | some k => by_cases eq : k=input <;> simp [flagSlots,frame,eq]
  rw [start] at r
  refine ⟨_,j+1,by simp; omega,.seq r (.step (.push none test) _),?_⟩
  simp [Op.exec,flagSlots,Allocation.extend,frame,answer]

theorem stage_predicate_machine (f : Cursor → Option Cursor) (a : Stage f) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => [(f (initial w)).isSome])) := by
  apply polynomial_flag_machine a.code (.inl Shared.text) good (fun s => !s.1.1) a.cost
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
  | none => have e : z.state=bad := by simpa [h,Post] using spec
            rw [e]; rfl
  | some u => simp only [h,Post] at spec
              rw [spec.1]; rfl

end ParserStage
end HYM072
