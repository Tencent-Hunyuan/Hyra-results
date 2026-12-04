import Formal.ParserStage
namespace HYM072
namespace ParserStage
open Turing StackProgram LabelReader

def initial (w : Bits) : Cursor | .text => w | _ => []

def flagSlots (K : Type) : Allocation K (Option K) where
  slot := some
  source := id
  lookup j k := by simp [eq_comm]

def writeFlag (p : Program K V) (test : V → Bool) : Program (Option K) V :=
  .seq (p.allocate (flagSlots K)) (.op (.push none test))

end ParserStage
end HYM072
