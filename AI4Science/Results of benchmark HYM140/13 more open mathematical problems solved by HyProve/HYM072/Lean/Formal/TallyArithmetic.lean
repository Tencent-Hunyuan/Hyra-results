import Formal.WordWriter

namespace HYM072
namespace WordWriter
open StackProgram

def intoCounter (A B : Type) : Allocation (Port A) (Port (Option (Sum A B))) where
  slot
    | .input => .input
    | .output => .work none
    | .work a => .work (some (.inl a))
  source
    | .input => some .input
    | .output => none
    | .work none => some .output
    | .work (some (.inl a)) => some (.work a)
    | .work (some (.inr _)) => none
  lookup j k := by
    cases j with
    | input | output => cases k <;> simp
    | work i =>
      cases i with
      | none => cases k <;> simp
      | some z => cases z <;> cases k <;> simp [eq_comm]

def bodyWork (A B : Type) : Allocation B (Option (Sum A B)) where
  slot b := some (.inr b)
  source
    | some (.inr b) => some b
    | _ => none
  lookup j k := by cases j with
                   | none => simp
                   | some z => cases z <;> simp [eq_comm]

def repeatWord (n : ℕ) (bits : List Bool) := (List.replicate n bits).flatten

end WordWriter
end HYM072
