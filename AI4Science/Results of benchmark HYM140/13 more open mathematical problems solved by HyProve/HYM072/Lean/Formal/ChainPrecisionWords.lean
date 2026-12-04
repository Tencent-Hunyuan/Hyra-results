import Formal.OccurrenceTiles
import Formal.PortDyadicWords
import Formal.ThresholdEncoding
namespace HYM072.OccurrenceTiles
open BitArithmetic OffsetFormula Encoding

def powFormula (e : OffsetFormula) : ℕ → OffsetFormula
  | 0 => const 1
  | n+1 => (powFormula e n).mul e

def chainCountFormula :=
  ((const reductionScaleConstant).mul (powFormula (input 0) 10)).mul (powFormula ((const 1).add (input 3).inv) 3)
def fieldScaleFormula := ((const 11).mul (input 4)).div (const 2)
def firstPrecision :=
  (((const 2048).mul (((input 1).add ((const 2).mul (input 2))).add (const 1))).mul (powFormula fieldScaleFormula 3)).mul (input 3).inv
def secondPrecision := ((const 200).mul ((input 4).add (const 1))).mul (input 5)
def alphaFormula := ((const 16).mul (powFormula fieldScaleFormula 3)).inv
def leftFormula :=
  let L := fieldScaleFormula
  ((((const 5).div (const 4)).sub ((const 1).div ((const 4).mul L))).sub
    ((const 1).div ((const 2).mul L.sq))).sub ((const 25).div ((const 32).mul (powFormula L 3)))
def rightFormula :=
  let L := fieldScaleFormula
  ((((const 5).div (const 4)).sub ((const 3).div ((const 4).mul L))).sub
    ((const 43).div ((const 16).mul L.sq))).add ((const 281).div ((const 64).mul (powFormula L 3)))
def parameterFormula (axial : Bool) (t : Kind) : OffsetFormula :=
  if axial then match t with
    | .single => const 0 | .clamp => ((const 11).div (const 2)).neg | .left => leftFormula.neg | .right => rightFormula.neg
  else if t=.single then alphaFormula else const 0
end HYM072.OccurrenceTiles
