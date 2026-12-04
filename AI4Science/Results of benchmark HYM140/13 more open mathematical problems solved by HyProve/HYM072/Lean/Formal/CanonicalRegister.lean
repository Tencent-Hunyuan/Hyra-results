import Formal.StraightProgram
namespace HYM072.RegisterAction
open BitArithmetic Encoding

def storeUInt (tmp dst : R) (ne : tmp≠dst) (e : WordExpr R) : List (Instruction R) :=
  [.format tmp (.uint e),.uint tmp dst ne]

def wordNat (n : ℕ) := (payload n).reverse
end HYM072.RegisterAction
