import Formal.Drain
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace HYM072
namespace WordWriter
open StackProgram

inductive Port (W : Type)
  | input | output | work (i : W)
  deriving DecidableEq,Fintype

def bank (x out : List Bool) (work : W → List Bool := fun _ => []) : Port W → List Bool
  | .input => x
  | .output => out
  | .work i => work i

def unary (n : ℕ) := List.replicate n true

/-- Writers preserve the unary input and prepend their result to any output suffix. -/
structure Writer (f : ℕ → List Bool) where
  W : Type
  finiteWork : Fintype W
  eqWork : DecidableEq W
  code : Program (Port W) Flag
  time : Polynomial ℕ
  correct : letI := eqWork; ∀ n out v,
    Within code ⟨v,bank (unary n) out⟩ (time.eval n)
      ⟨none,bank (unary n) (f n ++ out)⟩

def Port.map (a : Allocation W U) : Allocation (Port W) (Port U) where
  slot
    | .input => .input
    | .output => .output
    | .work w => .work (a.slot w)
  source
    | .input => some .input
    | .output => some .output
    | .work u => (a.source u).map Port.work
  lookup j k := by
    cases j <;> cases k <;> simp [a.lookup,eq_comm]

def leftBank (A B : Type) : Allocation A (Sum A B) where
  slot := Sum.inl
  source := Sum.elim some (fun _ => none)
  lookup j k := by cases j <;> simp [eq_comm]

def rightBank (A B : Type) : Allocation B (Sum A B) where
  slot := Sum.inr
  source := Sum.elim (fun _ => none) some
  lookup j k := by cases j <;> simp [eq_comm]

def writeConst (bits : List Bool) : Program (Port W) Flag :=
  match bits with
  | [] => .op (.load (fun _ => none))
  | b::t => .seq (writeConst t) (.op (.push .output (fun _ => b)))

def dupInput : Program (Port Unit) Flag :=
  .seq (consume .input (.seq (.op (.push (.work ()) (fun _ => true))) (.op (.push .output (fun _ => true)))))
    (consume (.work ()) (.op (.push .input (fun _ => true))))

end WordWriter
end HYM072
