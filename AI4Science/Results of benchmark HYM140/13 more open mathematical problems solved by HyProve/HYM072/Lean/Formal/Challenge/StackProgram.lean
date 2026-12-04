import Formal.StackProgram

namespace HYM072
namespace StackProgram
open Turing
variable {K V Q : Type} [DecidableEq K]

theorem compiled_program_execution {p : Program K V} {s u : Memory K V} {k : ℕ} (run : Executes p s k u)
    (embed : p.Label→Q) (done : Option Q) (code : Q→Code K V Q)
    (links : ∀ i,code (embed i)=p.compile embed done i) :
    (flip Option.bind (TM2.step code))^[k] (some (cfg (some (embed p.start)) s))=some (cfg done u) := by
  sorry


theorem stack_machine_output [Fintype K] [Fintype V] (p : Program K V) (input output : K) (v : V)
    (x y : List Bool) (steps bound : ℕ) (time : steps≤bound)
    (run : Executes p ⟨v,(initList (machine p input output v) x).stk⟩ steps
      ⟨v,(haltList (machine p input output v) y).stk⟩) :
    Nonempty (TM2OutputsInTime (machine p input output v) x (some y) bound) := by
  sorry

end StackProgram
end HYM072
