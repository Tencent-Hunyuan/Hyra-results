import Formal.PortGridScan
namespace HYM072.PortGridScan
open BitArithmetic Encoding RegisterAction

def gridData (j d : WordExpr R) (i : Fin 8) : RatioExpr R := .ofWord (if i=0 then j else d)
open OffsetFormula in
def gridCurve (axial : Bool) : OffsetFormula :=
  let t := (input 0).div (input 1)
  let s := (const 1).add t.sq
  if axial then (((const 25).div (const 4)).sub t).div s |>.sub (const 5)
  else (const 1).div s
open OffsetFormula in
def gridError (axial : Bool) : OffsetFormula := (const (if axial then 270 else 2)).div (input 1)

def gridTest (axial : Bool) (den : WordExpr (Reg X)) (target : RatioExpr (Reg X)) :=
  let data := gridData (.input .index) den
  let y := formulaWords data (gridCurve axial)
  let e := formulaWords data (gridError axial)
  let diff := y.add target.swap
  andWord (.bin .lt (.numeral 0) (.input .index))
    (andWord (lessEqualTest diff e) (lessEqualTest diff.swap e))

def curve (axial : Bool) : ℚ → ℚ := if axial then axialR else transverseR
def errorAt (axial : Bool) (d : ℕ) : ℚ := (if axial then 270 else 2)/(d:ℚ)
end HYM072.PortGridScan
