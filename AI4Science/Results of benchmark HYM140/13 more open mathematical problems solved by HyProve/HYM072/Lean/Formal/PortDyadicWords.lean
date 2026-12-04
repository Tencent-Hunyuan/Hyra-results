import Formal.PortArithmeticWords
import Formal.StraightProgram
import Formal.Scale
namespace HYM072.BitArithmetic
open RegisterAction Encoding

def precisionProgram (x : RatioExpr R) (field tmp dst : R) (ft : field≠tmp) (td : tmp≠dst) : List (Instruction R) :=
  [.format field (.uint (.bin .sub x.ceilWord (.numeral 1))),.uint field tmp ft,.length tmp dst td]
end HYM072.BitArithmetic
