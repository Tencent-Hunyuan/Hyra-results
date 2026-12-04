import Formal.PinRows
namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightedRecords WeightSummary

def activeWord : WordExpr R := .bin .lt (.numeral 0) (.input .num)
def BondBase (b : Base) (xs : List Entry) : Base :=
  Function.update b .label ((xs.flatMap (code true)).reverse++b .label)
noncomputable def rowSize : Polynomial ℕ := 64*(Polynomial.X+1)^2
end HYM072.PinRows
