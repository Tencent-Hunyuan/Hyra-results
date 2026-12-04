import Formal.PolynomialMaps
import Formal.Proof.PolynomialMaps
import Formal.Proof.PromiseKarp
import Formal.Proof.MachineCleanup
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Turing
theorem extend_maps {A B : Format} {f : A.Val→B.Val} (F : Maps A B f) :
    ∃ g : Bits→Bits,Maps raw raw g ∧ ∀ x,g (A.bits x)=B.bits (f x) := by
  obtain ⟨M⟩ := F
  let a := M.inputAlphabet
  let b := M.outputAlphabet
  obtain ⟨C,d,hD⟩ := PromiseKarp.polynomial_clock_bound M.time
  let T := fun n : ℕ => C*(n+1)^d
  let h := clockedOutput M.tm T []
  obtain ⟨N⟩ := MachineCleanup.polynomial_clocked_function M.tm (a.symm false) C d []
  let g := fun w : Bits => (h (w.map a.symm)).map b
  refine ⟨g,⟨{tm:=N.tm,inputAlphabet:=N.inputAlphabet.trans a,outputAlphabet:=N.outputAlphabet.trans b,time:=N.time,outputsFun:=?_}⟩,?_⟩
  · intro w
    have run := N.outputsFun (w.map a.symm)
    simpa [raw,g,h,T,List.map_map,Function.comp_def,Equiv.trans_apply] using run
  · intro x
    let w := A.bits x
    let y := B.bits (f x)
    have run := M.outputsFun x
    have reached := clock_tick_of_execution _ _ _ _ run.evals_in_steps
    have bound : run.steps≤T (w.map a.symm).length := by simpa [w,T] using run.steps_le_m.trans (hD _)
    change (clockedOutput M.tm T [] (w.map a.symm)).map b=y
    unfold clockedOutput
    rw [show T (w.map a.symm).length=(T (w.map a.symm).length-run.steps)+run.steps by omega,Function.iterate_add_apply]
    change (clockTick M.tm)^[run.steps] (initList M.tm (w.map a.symm))=haltList M.tm (y.map b.symm) at reached
    rw [reached,Function.iterate_fixed (show clockTick M.tm (haltList M.tm (y.map b.symm))=_ from rfl)]
    simp [haltList,List.map_map,Function.comp_def,b,y]
end HYM072.PolynomialMaps
