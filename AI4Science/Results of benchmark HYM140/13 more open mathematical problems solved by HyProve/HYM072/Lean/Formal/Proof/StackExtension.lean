import Formal.ParserDecision
import Formal.PromiseKarp
import Formal.Proof.ParserDecision
import Formal.Proof.PromiseKarp
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace StackProgram
open Turing Polynomial

/-- Compile a program correct on a family of encoded inputs into one total polynomial-time function. -/
theorem polynomial_extension_on_encodings [DecidableEq K] [Fintype K] [Fintype V] (p : Program K V)
    (input output : K) (v : V) (D : Polynomial ℕ) (encode answer : A → Bits)
    (exec : ∀ a,∃ z j,j≤D.eval (encode a).length ∧ Executes p ⟨v,Function.update (fun _ => []) input (encode a)⟩ j z ∧
      z.tapes output=answer a) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ a,g (encode a)=answer a := by
  let tm := machine p input output v
  obtain ⟨C,d,hD⟩ := PromiseKarp.polynomial_clock_bound D
  let T := fun n : ℕ => C*(n+1)^d
  refine ⟨clockedOutput tm T [],MachineCleanup.polynomial_clocked_function tm false C d [],?_⟩
  intro a
  let w := encode a
  obtain ⟨z,j,hj,run,eq⟩ := exec a
  have start : Function.update (fun _ => []) input w=(initList tm w).stk := by
    funext k; by_cases h : k=input
    · subst k; simp [initList,tm,machine]
    · simp [h,initList,tm,machine]
  change Executes p ⟨v,Function.update (fun _ => []) input w⟩ j z at run
  rw [start] at run
  have ex : (flip Option.bind tm.step)^[j] (some (initList tm w))=some (cfg none z) :=
    compiled_program_execution run id none _ (fun _ => rfl)
  have reached := clock_tick_of_execution tm _ _ _ ex
  have idle : clockTick tm (cfg none z)=cfg none z := rfl
  have bound : j≤T w.length := hj.trans (hD _)
  change clockedOutput tm T [] w=answer a
  unfold clockedOutput
  rw [show T w.length=(T w.length-j)+j by omega,Function.iterate_add_apply,reached,Function.iterate_fixed idle]
  exact eq

end StackProgram
end HYM072
