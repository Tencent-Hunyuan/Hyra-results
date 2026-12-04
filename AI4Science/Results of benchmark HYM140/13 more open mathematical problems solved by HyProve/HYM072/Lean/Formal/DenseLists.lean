import Formal.DenseRows
import Formal.RegisterStages
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows
def sectionStart : List (Instruction R) := [.assign (.aux .total) (.constant (wordNat 0)),.uint .text .count (by decide)]
def begin (b : Base) := Function.update b .total (wordNat 0)
end HYM072.DenseRows
