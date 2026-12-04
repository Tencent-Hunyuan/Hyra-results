import Formal.ParserRouting
namespace HYM072
namespace ParserStage
open StackProgram LabelReader BitArithmetic

def listRouting (p : Bool) : Routing (LabelList.Reg p) where
  shared
    | .inr (.inl .input) => some .text
    | .inr (.inr (.input .n)) => some .vertices
    | _ => none
  localSlot
    | .text => some (.inr (.inl .input))
    | .vertices => some (.inr (.inr (.input .n)))
    | .size => none
  agrees k i := by
    rcases k with k|(k|k)
    · cases k <;> cases i <;> simp
    · cases k <;> cases i <;> simp
    · cases k with
      | input j => cases j <;> cases i <;> simp
      | output | work => cases i <;> simp

def listStep (p : Bool) (c : Cursor) : Option Cursor :=
  (LabelList.residual p (value (c .vertices)) (c .text)).map (setText c)

end ParserStage
end HYM072
