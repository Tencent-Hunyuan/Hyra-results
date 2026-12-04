import Formal.ParserDecision

namespace HYM072
namespace ParserStage
open BitArithmetic StackProgram LabelReader

def tagBank (K : Type) : Allocation K (Bool ⊕ K) where
  slot := Sum.inr
  source := Sum.elim (fun _ => none) some
  lookup j k := by cases j <;> simp [eq_comm]

def tagInput (p : Program K Ctl) (input : K) : Program (Bool ⊕ K) Ctl :=
  let move := fun k ks => (pour k ks).allocateState arithmetic
  .seq (move (.inr input) [.inl false]) (.seq (move (.inl false) [.inr input,.inl true])
    (.seq (p.allocate (tagBank K)) (.op (.push (.inl true) (fun s => !s.1.1)))))

end ParserStage
end HYM072
