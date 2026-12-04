import Formal.RegisterProgram

namespace HYM072
namespace StackProgram

abbrev Flag := Option Bool

def childRegisters (K : Type) : Allocation K (Option K) where
  slot := some
  source := id
  lookup _ _ := by simp [eq_comm]

def loopTapes (xs : List Bool) (tapes : K → List Bool) : Option K → List Bool
  | none => xs
  | some k => tapes k

def readCounter (K : Type) : Op (Option K) Flag := .pop none (fun _ x => x)

def counted (p : Program K Flag) : Program (Option K) Flag :=
  let read := Program.op (readCounter K)
  .seq read (.loop Option.isSome (.seq (p.allocate (childRegisters K)) read))

end StackProgram
end HYM072
