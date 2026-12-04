import Formal.ParserRouting
import Formal.Proof.ParserStage
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open StackProgram LabelReader Polynomial

theorem stage_from_program [DecidableEq K] [Fintype K] (r : Routing K) (f : Cursor → Option Cursor)
    (p : Program K Ctl) (D : Polynomial ℕ) (exec : ∀ c N,bounded c N →
      ∃ z j,j≤D.eval N ∧ Executes p ⟨good,r.input c⟩ j z ∧
      match f c with | none => z.state=bad | some d => z.state=good ∧ r.output c z.tapes=d ∧ bounded d N) :
    Nonempty (Stage f) := by
  refine ⟨{W:=K
           fin:=inferInstance
           eq:=inferInstance
           cost:=D
           code:=p.allocate r.allocation
           runs:=?_}⟩
  intro c N h
  obtain ⟨z,j,hj,run,spec⟩ := exec c N h
  have initial : r.allocation.extend ⟨good,r.input c⟩ (fresh c)=⟨good,fresh c⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with i|k
    · cases eq : r.localSlot i with
      | none => simp [Routing.allocation,eq,fresh,bank]
      | some k => simp [Routing.allocation,eq,Routing.input,(r.agrees k i).mpr eq,fresh,bank]
    · cases eq : r.shared k <;> simp [Routing.allocation,eq,Routing.input,fresh,bank]
  have lift := register_allocation_execution r.allocation (fresh c) run
  rw [initial] at lift
  refine ⟨_,j,hj,lift,?_⟩
  cases e : f c with
  | none => simpa only [e,Post,Allocation.extend] using spec
  | some d =>
    simp only [e] at spec
    obtain ⟨s,rfl,le⟩ := spec
    exact ⟨s,fun _ => rfl,le⟩

end ParserStage
end HYM072
