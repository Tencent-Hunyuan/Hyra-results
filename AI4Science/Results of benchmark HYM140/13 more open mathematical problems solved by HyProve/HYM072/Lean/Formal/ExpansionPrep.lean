import Formal.WeightCopies
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords
def shifted (upper : Bool) : RatioExpr R :=
  let m := RatioExpr.ofWord mExpr
  ((RatioExpr.ofWord sExpr).mul (slots upper)).add (if upper then m.swap else m)

def outputScale (z : WeightedWire) := occurrenceScale (countTerms z) (gap z)
def shiftedFields (z : WeightedWire) :=
  (affineThreshold (outputScale z) z.2.2.2.1 (countTerms z)).bits++
  (affineThreshold (outputScale z) z.2.2.2.2 (-(countTerms z:ℤ))).bits
def expandedBase (z : WeightedWire) (rb : ℚ) : Base :=
  Function.update (Function.update (summarized z rb) .scale (sExpr.digits (summaryStore z rb))) .threshold (shiftedFields z)

def expansionSetup : List (Instruction R) :=
  [.format (.aux .threshold) (.append (shifted false).layout (shifted true).layout),
   .assign (.aux .scale) sExpr,.assign .text (.input (.aux .source)),.assign (.aux .total) (.constant (payload 0).reverse)]
end HYM072.WeightSummary
