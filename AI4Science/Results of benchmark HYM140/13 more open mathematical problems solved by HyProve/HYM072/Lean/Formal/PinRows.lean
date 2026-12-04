import Formal.PinArithmetic
import Formal.CanonicalRegister
import Formal.WeightFields
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary PinArithmetic

def bitField : FieldLayout R := .compare (.numeral 0) (.input .sign)
def rawCoeff (scaled : Bool) : FieldLayout R :=
  let num := WordExpr.input (Reg.num : R)
  let den := WordExpr.input (Reg.den : R)
  .append bitField (.append (.uint (if scaled then .bin .mul (.numeral 5) num else num))
    (.uint (if scaled then .bin .mul (.numeral 4) den else den)))
def current : WordExpr R := .bin .add (.input (.aux .times)) (.input (.aux .total))
def activeSingle : FieldLayout R := .append (rawCoeff false) (.uint (.input .u))
def newBond : FieldLayout R := .append (rawCoeff true) (.append (.uint (.input .u)) (.uint current))
def originalBond : FieldLayout R := .append (rawCoeff false) (.append (.uint (.input .u)) (.uint (.input .v)))
def emit (dest : Aux) (ne : Aux.tmp≠dest) (layout : FieldLayout R) : List (Instruction R) :=
  [.format (.aux .tmp) layout,.pour (.aux .tmp) [.aux dest] (by simp) (by simpa using ne)]
def activeStep := emit .leftOut (by decide) activeSingle ++ emit .rightOut (by decide) newBond ++
  storeUInt (.aux .tmp) (.aux .total) (by decide : (Reg.aux Aux.tmp : R)≠.aux .total) (.bin .add (.input (.aux .total)) (.numeral 1))
def addBond := emit .label (by decide) originalBond

def buffers (b : Base) (j : ℕ) (left cross : Bits) : Base
  | .total => wordNat j | .leftOut => left | .rightOut => cross | i => b i
def crossRecord (n j : ℕ) (e : Entry) : Entry := (scaledFraction e.1,e.2.1,n+j)
def active (e : Entry) : Bool := decide (0<e.1.numerator)
def singles (xs : List Entry) := xs.filter active
def leftBytes (xs : List Entry) := (singles xs).flatMap (code false)
def crossBytes (n : ℕ) (xs : List Entry) := ((singles xs).mapIdx (crossRecord n)).flatMap (code true)
def afterSingles (b : Base) (n : ℕ) (xs : List Entry) :=
  buffers b (singles xs).length ((leftBytes xs).reverse++b .leftOut) ((crossBytes n xs).reverse++b .rightOut)
end HYM072.PinRows
