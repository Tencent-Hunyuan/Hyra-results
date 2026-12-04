import Formal.StraightProgram
import Formal.GraphWire

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding

inductive Aux | size | source | edgeCount | copies | rounds | temp | output
  | signA | numA | denA | signB | numB | denB deriving DecidableEq,Fintype
inductive Reg | text | remaining | offset | edges | u | v | field | aux (k : Aux) deriving DecidableEq,Fintype
abbrev Data := Store Reg

def store (base : Aux → Bits) (text count offset acc : Bits) : Data
  | .text => text | .remaining => count | .offset => offset | .edges => acc | .aux k => base k | _ => []

def translated (offset : ℕ) (e : EdgeLabel) : EdgeLabel := (offset+e.1,offset+e.2)
def edgeLayout : FieldLayout Reg :=
  .append (.uint (.bin .add (.input .offset) (.input .u))) (.uint (.bin .add (.input .offset) (.input .v)))
def step : List (Instruction Reg) :=
  [.uint .text .u (by decide),.uint .text .v (by decide),.format .field edgeLayout,.pour .field [.edges] (by decide) (by decide),
   .pour .u [] (by decide) (by decide),.pour .v [] (by decide) (by decide)]

def encoded (os : ℕ) (es : List EdgeLabel) := es.flatMap (fun e => edgeField.write (translated os e))

end CopyEdges
end HYM072
