import Formal.ChainPrecisionWords
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open RegisterAction BitArithmetic Encoding PortGridScan OccurrenceTiles

inductive Basic | text | size | nodes | singles | pairs | leftSource | rightSource
  | lowSign | lowNum | lowDen | highSign | highNum | highDen deriving DecidableEq,Fintype
inductive TileField | x | z | plus | minus | fresh | edges | offP | offN | offD deriving DecidableEq,Fintype
inductive Work | k | power | precision | den | tempCount | site | offset | edgeBuffer | chainBuffer | result
  | oldNodes | total | i | j | u | v | left | right | num | size | p | q | r | lo | hi deriving DecidableEq,Fintype
inductive Aux | basic (i : Basic) | tile (t : Kind) (i : TileField) | work (w : Work) deriving DecidableEq,Fintype
abbrev Public := PortCalibration.Slot Aux
abbrev R := PortCalibration.R Aux
abbrev Bank := Public → Bits
def key (i : Basic) : Public := .data (.basic i)
def atKey (i : Basic) : R := .slot (key i)
def src : R := atKey .text
def start (b : Bank) := state b [] 0 0
def empty : Bank := fun _ => []
def N (z : OccWire) := (occField.write z).length
def thresholds (z : OccWire) := z.2.2.2.1.bits++z.2.2.2.2.bits
def rightPayload (z : OccWire) := z.2.2.1.flatMap edgeField.write++thresholds z
def rightList (z : OccWire) := uint z.2.2.1.length++rightPayload z
def leftPayload (z : OccWire) := z.2.1.flatMap intField.write++rightList z
def afterQubits (z : OccWire) := uint z.2.1.length++leftPayload z
def measured (z : OccWire) : Bank
  | .data (.basic .size) => (N z).bits
  | .data (.basic .nodes) => wordNat z.1
  | .data (.basic .text) => afterQubits z
  | _ => []
def headerOps : List (Instruction R) :=
  [.assign .tmp (.input src),.length .tmp (atKey .size) (by decide),.skipUnary src,
   .assign .tmp (.input src),.length .tmp .found (by decide)]++
  storeUInt .tmp (atKey .nodes) (by decide) (.bin .sub (.bin .sub (.input (atKey .size)) (.input .found)) (.numeral 1))++
  [.assign .found (.constant (wordNat 0)),.assign .index (.constant (wordNat 0))]
def savedList (b : Bank) (p : Bool) (m : ℕ) (bytes : Bits) :=
  Function.update (Function.update (Function.update b (key .text) bytes) (key (if p then .pairs else .singles)) (wordNat m))
    (key (if p then .rightSource else .leftSource)) bytes
def saveOps (p : Bool) : List (Instruction R) :=
  [.uint src .clock (by decide),.assign (atKey (if p then .pairs else .singles)) (.input .clock),
   .assign (atKey (if p then .rightSource else .leftSource)) (.input src)]
def discardLabel (p : Bool) : List (Instruction R) :=
  [.uint src .tmp (by decide)]++(if p then [.uint src .tmp (by decide)] else [])++
  [.assign .tmp (.constant [])]
def readFractions : List (Instruction R) :=
  [.sign src (atKey .lowSign) (by decide),.uint src (atKey .lowNum) (by decide),.uint src (atKey .lowDen) (by decide),
   .sign src (atKey .highSign) (by decide),.uint src (atKey .highNum) (by decide),.uint src (atKey .highDen) (by decide)]
def afterFractions (b : Bank) (a h : Fraction) : Bank
  | .data (.basic .text) => []
  | .data (.basic .lowSign) => [a.negative] | .data (.basic .lowNum) => wordNat a.numerator | .data (.basic .lowDen) => wordNat a.denominator
  | .data (.basic .highSign) => [h.negative] | .data (.basic .highNum) => wordNat h.numerator | .data (.basic .highDen) => wordNat h.denominator
  | i => b i

def collected (z : OccWire) :=
  let l := savedList (measured z) false z.2.1.length (leftPayload z)
  let p := savedList l true z.2.2.1.length (rightPayload z)
  afterFractions p z.2.2.2.1 z.2.2.2.2
end HYM072.AssemblyInput
