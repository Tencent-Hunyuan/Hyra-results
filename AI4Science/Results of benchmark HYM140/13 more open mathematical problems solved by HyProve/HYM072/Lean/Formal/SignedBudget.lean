import Formal.SignedScan
import Formal.AntiferroWire
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords
def absSum (xs : List (Fraction × α)) := (xs.map (fun e => |e.1.value|)).sum
def negativeSum (xs : List (Fraction × α)) := (xs.map (fun e => max (-e.1.value) 0)).sum
def scaleAt (z : WeightedWire) := signedScale z.2.2.1.length (absSum z.2.1+absSum z.2.2.1) (WeightSummary.gap z)
def shiftedAt (z : WeightedWire) := negativeSum z.2.2.1*(scaleAt z)^2

open OffsetFormula in
def scaleFormula : OffsetFormula := (((const 8).mul (input 0)).mul (input 1)).div ((input 3).sub (input 2))
open OffsetFormula in
def limitFormula (hi : Bool) : OffsetFormula :=
  let shift := (input 4).mul (input 5).sq
  let e := ((input 3).sub (input 2)).div (const 4)
  if hi then ((input 3).sub shift).sub e else ((input 2).sub shift).add e

def unsignedRatio (n d : Aux) : RatioExpr R := ⟨.input (.aux n),.numeral 0,.input (.aux d)⟩
def params (i : Fin 8) : RatioExpr R :=
  if i=0 then .ofWord (.input (.aux .pairs)) else if i=1 then unsignedRatio .leftOut .total
  else if i=2 then slots false else if i=3 then slots true else if i=4 then unsignedRatio .rightOut .total
  else .ofWord (.input (.aux .scale))
def scaleWord : WordExpr R :=
  let k := (formulaWords params scaleFormula).ceilWord
  .bin .add k (.bin .lt k (.numeral 1))
def limitWords (hi : Bool) := formulaWords params (limitFormula hi)
def scaledBase (z : WeightedWire) := Function.update (massBase z) .scale (wordNat (scaleAt z))
def fracLimit (z : WeightedWire) (hi : Bool) := PinArithmetic.outputFraction (limitWords hi) (clean (scaledBase z) (thresholds z) [])
end HYM072.SignedTotals
