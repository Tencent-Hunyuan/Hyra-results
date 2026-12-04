import Formal.PlainRecordFold
import Formal.OccurrenceSize
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles

def vbank (b : Bank) (i : R) := value (start b i)
def dyadicWord (e : ℕ) : Bits := List.replicate e false++[true]
def thresholdRatio (hi : Bool) : RatioExpr R :=
  RatioExpr.fraction (.input (atKey (if hi then .highSign else .lowSign)))
    (.input (atKey (if hi then .highNum else .lowNum))) (.input (atKey (if hi then .highDen else .lowDen)))
def gapRatio := (thresholdRatio true).add (thresholdRatio false).swap
def arguments : Fin 8 → RatioExpr R := ![
  .ofWord (.input (atKey .size)),.ofWord (.input (atKey .singles)),.ofWord (.input (atKey .pairs)),gapRatio,
  .ofWord (.input (work .k)),.ofWord (.input (work .power)),.ofWord (.numeral 0),.ofWord (.numeral 0)]
def sourceGap (z : OccWire) := z.2.2.2.2.value-z.2.2.2.1.value
def countK (z : OccWire) := chainCount reductionScaleConstant (N z) (sourceGap z)
def epsilon (z : OccWire) := portTolerance z.2.1.length z.2.2.1.length (chainScale (countK z)) (sourceGap z)
def innerExp (z : OccWire) := tolerancePower (2048*((z.2.1.length:ℚ)+2*z.2.2.1.length+1)*(chainScale (countK z))^3*(1/sourceGap z))
def outerExp (z : OccWire) := tolerancePower (200/(epsilon z/(countK z+1)))
def withK (z : OccWire) := Function.update (collected z) (workKey .k) (wordNat (countK z))
def withInner (z : OccWire) := Function.update (withK z) (workKey .power) (dyadicWord (innerExp z))
def withOuter (z : OccWire) := Function.update (withInner z) (workKey .precision) (dyadicWord (outerExp z))
def scaled (z : OccWire) := Function.update (withOuter z) .den (wordNat (2^(outerExp z+9)))
def admissible (Q : Polynomial ℕ) := {z : OccWire // 0<sourceGap z ∧ 1/sourceGap z≤(↑(Q.eval (N z)):ℚ)}
end HYM072.AssemblyInput
