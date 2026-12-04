import Formal.TIMGraph
namespace HYM072
open Encoding
/-- Dense rational TIM encoding: unary size, transverse vector, longitudinal vector,
row-major bond matrix, and the two thresholds. Only the upper triangle is used. -/
abbrev TIMWire := ℕ × List Fraction × List Fraction × List Fraction × Fraction × Fraction
def timField : Encoding.Field TIMWire :=
  unaryField.pair (fracField.list.pair (fracField.list.pair (fracField.list.pair (fracField.pair fracField))))
def readTIMValue (xs : List Fraction) (i : ℕ) : ℚ :=
  (xs[i]?).elim 0 Fraction.value
def TIMWire.transverse (z : TIMWire) (i : Fin z.1) := readTIMValue z.2.1 i.val
def TIMWire.longitudinal (z : TIMWire) (i : Fin z.1) := readTIMValue z.2.2.1 i.val
def TIMWire.bond (z : TIMWire) (i j : Fin z.1) := readTIMValue z.2.2.2.1 (i.val*z.1+j.val)
def TIMWire.lower (z : TIMWire) := z.2.2.2.2.1.value
def TIMWire.upper (z : TIMWire) := z.2.2.2.2.2.value
def TIMWire.admissible (z : TIMWire) (A : ℕ) : Bool :=
  decide (z.2.1.length=z.1 ∧ z.2.2.1.length=z.1 ∧ z.2.2.2.1.length=z.1*z.1 ∧
    z.lower<z.upper ∧ 1/(z.upper-z.lower)≤A) &&
    (z.2.1++z.2.2.1++z.2.2.2.1).all (fun q => decide (|q.value|≤A))
noncomputable def TIMWire.energy (z : TIMWire) :=
  matrixGround (timEven (fun i j => (z.bond i j:ℝ)) (fun i => (z.transverse i:ℝ))+
    timLongitudinal (fun i => (z.longitudinal i:ℝ)))
def emptyUnitGraph : GraphWire := (2,[],fractionOf 0,fractionOf 1)
def rawTIMToUnit (bound : ℕ→ℕ) (w : Bits) : Bits :=
  match timField.decode w with
  | none => graphField.write emptyUnitGraph
  | some z => if z.admissible (bound w.length) then generalTIMToGraph z.bond z.transverse z.longitudinal z.lower z.upper
              else graphField.write emptyUnitGraph
end HYM072
