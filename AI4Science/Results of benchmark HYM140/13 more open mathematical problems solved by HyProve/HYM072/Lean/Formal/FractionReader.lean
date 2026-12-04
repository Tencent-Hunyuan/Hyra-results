import Formal.UIntReader

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FractionReader
open StackProgram
open UIntReader (V payloadState)
inductive Slot | input | marks | sign | num | den deriving DecidableEq,Fintype
abbrev Cmd := Program Slot V

def tapes (w m s n d : List Bool) : Slot → List Bool
  | .input => w | .marks => m | .sign => s | .num => n | .den => d

def readerPorts (den : Bool) : Allocation UIntReader.Slot Slot where
  slot
    | .input => .input
    | .length => .marks
    | .output => if den then .den else .num
  source
    | .input => some .input
    | .marks => some .length
    | .sign => none
    | .num => if den then none else some .output
    | .den => if den then some .output else none
  lookup i j := by cases den <;> cases i <;> cases j <;> decide

def fail : Cmd := .op (.load (fun _ => payloadState false none))

/-- A canonical denominator is positive unless its entire payload is the single zero bit. -/
def positiveDen : Cmd :=
  .seq (.op (.pop .den (fun _ x => payloadState false x)))
    (.seq (.op (.peek .den (fun v y => payloadState (v.current.getD false || y.isSome) v.current)))
      (.seq (.op (.push .den (fun v => v.current.getD false))) (.op (.load (fun v => payloadState v.valid none)))))

def readDen : Cmd := .seq (UIntReader.read.allocate (readerPorts true)) (.branch V.valid positiveDen fail)
def readNum : Cmd := .seq (UIntReader.read.allocate (readerPorts false)) (.branch V.valid readDen fail)
def read : Cmd :=
  .seq (.op (.pop .input (fun _ x => payloadState false x)))
    (.branch (fun v => v.current.isSome) (.seq (.op (.push .sign (fun v => v.current.getD false))) readNum) fail)

end FractionReader
end HYM072
