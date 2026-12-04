import Formal.PinInputMachine
namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinArithmetic

def inputs (bound : WordExpr R) (i : Fin 8) : RatioExpr R :=
  if i=0 then .ofWord (.input (.aux .total))
  else if i=1 then .ofWord bound
  else if i=2 then slots false
  else if i=3 then slots true
  else .ofWord (.input (.aux .scale))
def weightAt (z : WeightedWire) (limit : ℕ) := commonPinWeight (numActive z) (5/4*(limit:ℚ)) (WeightSummary.gap z/8)
def pinBase (z : WeightedWire) (limit : ℕ) := Function.update (readRows z) .scale (wordNat (weightAt z limit))
def selectedThreshold (hi : Bool) := formulaWords (inputs (.numeral 0)) (thresholdFormula hi)
def outThreshold (z : WeightedWire) (limit : ℕ) (hi : Bool) :=
  outputFraction (selectedThreshold hi) (clean (pinBase z limit) (thresholds z) [])
def newLimits (z : WeightedWire) (limit : ℕ) :=
  (outThreshold z limit false).bits++(outThreshold z limit true).bits
def setPin (bound : WordExpr R) : List (Instruction R) :=
  storeUInt (.aux .tmp) (.aux .scale) (by decide : (Reg.aux Aux.tmp:R)≠.aux .scale) (formulaWords (inputs bound) pinFormula).ceilWord
def preparePins : List (Instruction R) :=
  [.format (.aux .threshold) (.append (selectedThreshold false).layout (selectedThreshold true).layout),
   .assign .count (.input (.aux .total)),.assign (.aux .singles) (.constant (wordNat 0))]
def limitsBase (z : WeightedWire) (limit : ℕ) := Function.update (pinBase z limit) .threshold (newLimits z limit)
def pinRegister (b : Base) (j : ℕ) (out : Bits) := Function.update (Function.update b .singles (wordNat j)) .leftOut out

def integerField (W : ℕ) : Fraction := ⟨false,W,1,by decide⟩
def pinCell (n W j : ℕ) := (integerField W).bits++uint (n+j)
def pinPrefix (n W j : ℕ) := (List.range j).flatMap (pinCell n W)

def pinLayout : FieldLayout R :=
  .append (.literal [false]) (.append (.uint (.input (.aux .scale))) (.append (.literal (uint 1))
    (.uint (.bin .add (.input (.aux .times)) (.input (.aux .singles))))))
def pinStep := emit .leftOut (by decide) pinLayout ++
  storeUInt (.aux .tmp) (.aux .singles) (by decide : (Reg.aux Aux.tmp:R)≠.aux .singles) (.bin .add (.input (.aux .singles)) (.numeral 1))

def pinProgress (n W : ℕ) (b : Base) (j : ℕ) := pinRegister b j ((pinPrefix n W j).reverse++b .leftOut)
end HYM072.PinRows
