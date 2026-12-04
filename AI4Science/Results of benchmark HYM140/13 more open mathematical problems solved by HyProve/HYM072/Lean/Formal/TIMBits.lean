import Formal.TIMResources
import Formal.ThresholdEncoding
namespace HYM072
def FitsRat (q : ℚ) (e : ℕ) := ratHeight q≤2^e
def timBitBudget (A H : ℕ) := 16+H+A+mediatorScaleBound A+transverseWeightBound A+2*A
def timComponentExponent (A H : ℕ) := (32+16*A)*timBitBudget A H
def timEncodingBound (A H : ℕ) :=
  let n := finalTIMQubitBound A
  let b := 4*(timComponentExponent A H+1)+3
  n+7+(b+4*n+8)*(9*A)+2*b
end HYM072
