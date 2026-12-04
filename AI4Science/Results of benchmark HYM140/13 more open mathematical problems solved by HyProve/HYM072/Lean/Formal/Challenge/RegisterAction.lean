import Formal.RegisterAction

namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader
variable {R : Type} [DecidableEq R]

theorem run_sequence (a b : Action R) (x y z : Store R) (i j : ℕ)
    (first : Runs a x y i) (last : Runs b y z j) : Runs (a.seq b) x z (i+j) := by
  sorry


theorem run_primitive (p : Program R (Control Bool)) (s t : Store R) (C : ℕ)
    (exec : Within p ⟨packBit none,s⟩ C ⟨packBit none,t⟩) : Runs (Action.primitive p) s t C := by
  sorry


theorem run_counted (c : R) (a : Action R) (start : Store R) (data : ℕ → Store R) (C : ℕ)
    (entry : Function.update start c []=data 0)
    (body : ∀ j,j<value (start c) → Runs a (data j) (data (j+1)) C) :
    Runs (a.counted c) start (data (value (start c)))
      (8*(start c).length+4+(value (start c)+1)*(C+16*(start c).length+20)) := by
  sorry


theorem compiled_register_action [Fintype R] (a : Action R) (input output : R) (enc ans : A → Bits)
    (D : Polynomial ℕ) (exec : ∀ u,∃ s,Runs a (Function.update (fun _ => []) input (enc u)) s (D.eval (enc u).length) ∧ s output=ans u) :
    ∃ g : Bits → Bits,Nonempty (Turing.TM2ComputableInPolyTime id id g) ∧ ∀ u,g (enc u)=ans u := by
  sorry

end RegisterAction
end HYM072
