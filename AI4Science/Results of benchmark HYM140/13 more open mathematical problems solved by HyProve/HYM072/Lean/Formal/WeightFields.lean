import Formal.WeightPass
namespace HYM072.WeightSummary
open RegisterAction BitArithmetic Encoding WeightedRecords

def thresholdsIntoBase (a b : Fraction) (base : Base) : Base
  | .signA => [a.negative] | .numA => (payload a.numerator).reverse | .denA => (payload a.denominator).reverse
  | .signB => [b.negative] | .numB => (payload b.numerator).reverse | .denB => (payload b.denominator).reverse
  | i => base i

def thresholdsProgram : List (Instruction R) :=
  [.sign .text (.aux .signA) (by decide),.uint .text (.aux .numA) (by decide),.uint .text (.aux .denA) (by decide),
   .sign .text (.aux .signB) (by decide),.uint .text (.aux .numB) (by decide),.uint .text (.aux .denB) (by decide)]

def slots (upper : Bool) : RatioExpr R :=
  RatioExpr.fraction (.input (.aux (if upper then .signB else .signA))) (.input (.aux (if upper then .numB else .numA)))
    (.input (.aux (if upper then .denB else .denA)))
def mExpr : WordExpr R := .bin .add (.input (.aux .singles)) (.input (.aux .pairs))
def gExpr := (slots true).add (slots false).swap
def sExpr := scaleExpression mExpr gExpr
def rExpr := repeatExpression (WordExpr.input ((Reg.aux Aux.scale) : R)) weightExpr

def capWord (D : RatioExpr R) : WordExpr R :=
  let left := RatioExpr.ofWord (.bin .mul (.numeral 8) mExpr)
  let right := ((RatioExpr.ofWord (.bin .mul (.numeral 9) (.input (.aux .size)))).mul D).mul gExpr
  andWord (.input (.aux .valid)) (andWord (positiveTest gExpr) (lessEqualTest left right))

def summarized (z : WeightedWire) (rb : ℚ) := thresholdsIntoBase z.2.2.2.1 z.2.2.2.2 (finalBase z rb)
def summaryStore (z : WeightedWire) (rb : ℚ) := clean (summarized z rb) [] []
def countTerms (z : WeightedWire) := z.2.1.length+z.2.2.1.length
def gap (z : WeightedWire) := z.2.2.2.2.value-z.2.2.2.1.value
def allWeights (z : WeightedWire) (rb : ℚ) := firstOK z rb && z.2.2.1.all (weightOK rb)
def valAt (s : Store R) := fun i => value (s i)
end HYM072.WeightSummary
