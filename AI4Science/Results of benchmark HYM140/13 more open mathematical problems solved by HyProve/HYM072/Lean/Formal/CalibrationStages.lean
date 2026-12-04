import Formal.CalibrationWords
namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding

def boundWord (z : Bool) : WordExpr (R A) :=
  let d := readSlot .den
  if z then .bin .add (.bin .mul (.numeral 11) d) (.numeral 1)
       else .bin .add (.bin .mul d d) (.numeral 2)
def clockBytes (z : Bool) (b : Slot A → Bits) := (boundWord z).digits (state b [] 0 0)
def startGrid (z : Bool) : List (Instruction (R A)) := [.assign .clock (boundWord z)]
def nextGrid : List (Instruction (R A)) :=
  [.assign (.slot .x) (.input .found),.assign .index (.constant (wordNat 0)),.assign .found (.constant (wordNat 0)),
   .assign .clock (boundWord true)]
def lastGrid : List (Instruction (R A)) :=
  [.assign (.slot .z) (.input .found),.assign .index (.constant (wordNat 0)),.assign .found (.constant (wordNat 0))] ++
    storeUInt .tmp (.slot .plus) (by intro h; cases h) (countWord false) ++
    storeUInt .tmp (.slot .minus) (by intro h; cases h) (countWord true)

def savedX [DecidableEq A] (b : Slot A → Bits) (x : ℕ) := Function.update b .x (wordNat x)
def settingsBase [DecidableEq A] (b : Slot A → Bits) (c : PortSettings) :=
  Function.update (Function.update (Function.update (savedX b c.xNum) .z (wordNat c.zNum)) .plus (wordNat c.plus)) .minus (wordNat c.minus)
end HYM072.PortCalibration
