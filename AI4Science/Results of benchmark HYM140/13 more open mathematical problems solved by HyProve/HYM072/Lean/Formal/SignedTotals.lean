import Formal.PinRows
namespace HYM072.SignedTotals
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary

/-- Two integer numerators share the product of the input denominators. -/
structure Sums where
  mass : ℕ
  negative : ℕ
  den : ℕ
  deriving DecidableEq
def zero : Sums := ⟨0,0,1⟩
def chosen (b : Bool) (q : Fraction) := if b && q.negative then q.numerator else 0
def Sums.push (s : Sums) (b : Bool) (q : Fraction) : Sums :=
  ⟨s.mass*q.denominator+q.numerator*s.den,s.negative*q.denominator+chosen b q*s.den,s.den*q.denominator⟩
def Sums.massValue (s : Sums) : ℚ := (s.mass:ℚ)/s.den
def Sums.negValue (s : Sums) : ℚ := (s.negative:ℚ)/s.den
def Sums.height (s : Sums) := s.mass+s.negative+s.den
def accum (s : Sums) (b : Bool) (xs : List Entry) := xs.foldl (fun a e => a.push b e.1) s
def complete (z : WeightedWire) := accum (accum zero false (liftedSingles z.2.1)) true z.2.2.1

def store (b : Base) (s : Sums) : Base
  | .leftOut => wordNat s.mass | .rightOut => wordNat s.negative | .total => wordNat s.den | k => b k
def nextNum (negative : Bool) (p : Bool) : WordExpr R :=
  let old := WordExpr.input (Reg.aux (if negative then Aux.rightOut else Aux.leftOut) : R)
  let chosen := if negative then (if p then WordExpr.bin .mul (.input .num) (.input .sign) else .numeral 0) else .input .num
  .bin .add (.bin .mul old (.input .den)) (.bin .mul chosen (.input (.aux .total)))
def nextDen : WordExpr R := .bin .mul (.input (.aux .total)) (.input .den)

def fieldsStep (p : Bool) : List (Instruction R) :=
  storeUInt (.aux .tmp) (.aux .leftOut) (by decide : (Reg.aux Aux.tmp:R)≠.aux .leftOut) (nextNum false p) ++
  storeUInt (.aux .tmp) (.aux .rightOut) (by decide : (Reg.aux Aux.tmp:R)≠.aux .rightOut) (nextNum true p) ++
  storeUInt (.aux .tmp) (.aux .total) (by decide : (Reg.aux Aux.tmp:R)≠.aux .total) nextDen
end HYM072.SignedTotals
