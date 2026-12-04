import Formal.ExpansionPrep
import Formal.PromisePolynomial
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

noncomputable def repeatCap (RB RG : Polynomial ℚ) : Polynomial ℕ :=
  11*Polynomial.X*(1+naturalMajorant RB+naturalMajorant RG)^2

def startLeft (z : WeightedWire) (rb : ℚ) := tally (expandedBase z rb) false 0 []
def endLeft (z : WeightedWire) (rb : ℚ) :=
  let xs := liftedSingles z.2.1
  tally (startLeft z rb) false (expandedCount (outputScale z) xs) (expandedBytes false (outputScale z) xs).reverse

def startRight (z : WeightedWire) (rb : ℚ) : Base :=
  let b := endLeft z rb
  Function.update (Function.update b .singles (b .total)) .total (payload 0).reverse
def endRight (z : WeightedWire) (rb : ℚ) :=
  tally (startRight z rb) true (expandedCount (outputScale z) z.2.2.1) (expandedBytes true (outputScale z) z.2.2.1).reverse

def shiftLists : List (Instruction R) :=
  [.assign (.aux .singles) (.input (.aux .total)),.assign (.aux .total) (.constant (payload 0).reverse)]
end HYM072.WeightSummary
