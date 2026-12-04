import Formal.WeightedRecords
import Formal.WordTests
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WeightSummary
open RegisterAction BitArithmetic Encoding WeightedRecords

inductive Aux | size | source | valid | singles | pairs | signA | numA | denA | signB | numB | denB
  | scale | times | total | label | tmp | leftOut | rightOut | threshold | out deriving DecidableEq,Fintype
abbrev R := Reg Aux
abbrev Base := Aux → Bits
def flags (b : Base) (ok : Bool) := Function.update b .valid [ok]
def weightExpr : RatioExpr R := RatioExpr.fraction (.input .sign) (.input .num) (.input .den)
def testWeight (limit : RatioExpr R) := andWord (.input (.aux .valid)) (andWord (nonnegativeTest weightExpr) (lessEqualTest weightExpr limit))
def weightOK (rb : ℚ) (e : Entry) := decide (0≤e.1.value ∧ e.1.value≤rb)

def readCount (dest : Aux) : List (Instruction R) := [.uint .text .count (by decide),.assign (.aux dest) (.input .count)]
def withCount (b : Base) (dest : Aux) (n : ℕ) := Function.update b dest (payload n).reverse

end WeightSummary
end HYM072
