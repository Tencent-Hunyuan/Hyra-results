import Formal.StackProgram
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace StackProgram
open Turing
variable {K V Q : Type} [DecidableEq K]
private theorem end_step (label : Option Q) (s : Memory K V) :
    TM2.stepAux (finish label) s.state s.tapes=cfg label s := by cases label <;> rfl
private theorem primitive (op : Op K V) (done : Option Q) (s : Memory K V) :
    TM2.stepAux (op.code done) s.state s.tapes=cfg done (op.exec s) := by
  cases op <;> cases done <;> rfl

theorem compiled_program_execution {p : Program K V} {s u : Memory K V} {k : ℕ} (run : Executes p s k u)
    (embed : p.Label→Q) (done : Option Q) (code : Q→Code K V Q)
    (links : ∀ i,code (embed i)=p.compile embed done i) :
    (flip Option.bind (TM2.step code))^[k] (some (cfg (some (embed p.start)) s))=some (cfg done u) := by
  induction run generalizing done with
  | step x s =>
    change some (TM2.stepAux (code (embed ())) s.state s.tapes)=_
    rw [links,Program.compile,primitive]
  | @seq a b s t u m n aRun bRun aIH bIH =>
    rw [Nat.add_comm,Function.iterate_add_apply]
    have left := aIH (embed ∘ Sum.inl) (some (embed (.inr b.start))) (fun i => links (.inl i))
    have right := bIH (embed ∘ Sum.inr) done (fun i => links (.inr i))
    change (flip Option.bind (TM2.step code))^[n] ((flip Option.bind (TM2.step code))^[m] (some (cfg (some ((embed ∘ Sum.inl) a.start)) s)))=_
    rw [left]; exact right
  | @yes c a b s t n guard run ih =>
    rw [Function.iterate_succ_apply]
    change (flip Option.bind (TM2.step code))^[n] (some (TM2.stepAux (code (embed (.inl ()))) s.state s.tapes))=_
    rw [links]; simp only [Program.compile,TM2.stepAux,guard,Bool.cond_true]
    exact ih (fun i => embed (.inr (.inl i))) done (fun i => links (.inr (.inl i)))
  | @no c a b s t n guard run ih =>
    rw [Function.iterate_succ_apply]
    change (flip Option.bind (TM2.step code))^[n] (some (TM2.stepAux (code (embed (.inl ()))) s.state s.tapes))=_
    rw [links]; simp only [Program.compile,TM2.stepAux,guard,Bool.cond_false]
    exact ih (fun i => embed (.inr (.inr i))) done (fun i => links (.inr (.inr i)))
  | @stop c body s guard =>
    change some (TM2.stepAux (code (embed (.inl ()))) s.state s.tapes)=_
    rw [links]; simp only [Program.compile,TM2.stepAux,guard,Bool.cond_false,end_step]
  | @again c body s t u m n guard run tail ihBody ihTail =>
    rw [Function.iterate_succ_apply]
    change (flip Option.bind (TM2.step code))^[m+n] (some (TM2.stepAux (code (embed (.inl ()))) s.state s.tapes))=_
    rw [links]; simp only [Program.compile,TM2.stepAux,guard,Bool.cond_true]
    have bodyRun := ihBody (embed ∘ Sum.inr) (some (embed (.inl ()))) (fun i => links (.inr i))
    rw [Nat.add_comm,Function.iterate_add_apply]
    change (flip Option.bind (TM2.step code))^[n] ((flip Option.bind (TM2.step code))^[m] (some (cfg (some ((embed ∘ Sum.inr) body.start)) s)))=_
    rw [bodyRun]; exact ihTail embed done links

theorem stack_machine_output [Fintype K] [Fintype V] (p : Program K V) (input output : K) (v : V)
    (x y : List Bool) (steps bound : ℕ) (time : steps≤bound)
    (run : Executes p ⟨v,(initList (machine p input output v) x).stk⟩ steps
      ⟨v,(haltList (machine p input output v) y).stk⟩) :
    Nonempty (TM2OutputsInTime (machine p input output v) x (some y) bound) := by
  refine ⟨⟨⟨steps,?_⟩,time⟩⟩
  exact compiled_program_execution run id none _ (fun _ => rfl)
end StackProgram
end HYM072
