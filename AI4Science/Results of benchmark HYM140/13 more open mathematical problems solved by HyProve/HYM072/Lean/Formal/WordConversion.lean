import Formal.TallyArithmetic
import Formal.BinaryWriter

namespace HYM072
namespace WordWriter
open StackProgram

/-- A converter consumes its unary argument and leaves its workspace empty. -/
structure Converter (f : ℕ → List Bool) where
  W : Type
  finiteWork : Fintype W
  eqWork : DecidableEq W
  code : Program (Port W) Flag
  time : Polynomial ℕ
  correct : letI := eqWork; ∀ n out v,
    Within code ⟨v,bank (unary n) out⟩ (time.eval n)
      ⟨none,bank [] (f n ++ out)⟩

def fromCounter (A B : Type) : Allocation (Port B) (Port (Option (Sum A B))) where
  slot
    | .input => .work none
    | .output => .output
    | .work b => .work (some (.inr b))
  source
    | .input => none
    | .output => some .output
    | .work none => some .input
    | .work (some (.inl _)) => none
    | .work (some (.inr b)) => some (.work b)
  lookup j k := by
    cases j with
    | input | output => cases k <;> simp
    | work i => cases i with
                | none => cases k <;> simp
                | some z => cases z <;> cases k <;> simp [eq_comm]

def bitWork : Allocation BinaryWriter.Slot (Port Bool) where
  slot
    | .input => .input
    | .output => .output
    | .counter => .work false
    | .scratch => .work true
  source
    | .input => some .input
    | .output => some .output
    | .work false => some .counter
    | .work true => some .scratch
  lookup j k := by
    cases j with
    | input | output => cases k <;> decide
    | work b => cases b <;> cases k <;> decide

end WordWriter
end HYM072
