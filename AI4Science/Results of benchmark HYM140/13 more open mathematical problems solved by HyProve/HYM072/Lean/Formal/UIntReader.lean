import Formal.Encoding
import Formal.RegisterProgram
import Mathlib.Data.Fintype.Defs

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace UIntReader
open StackProgram
inductive Slot | input | length | output deriving DecidableEq,Fintype
structure V where
  current : Option Bool
  seen : Bool
  multiple : Bool
  valid : Bool
  deriving DecidableEq,Fintype
abbrev Cmd := Program Slot V
def tapes (x marks out : List Bool) : Slot → List Bool
  | .input => x
  | .length => marks
  | .output => out

def start : V := ⟨none,false,false,false⟩
def mark (k : ℕ) (v : Option Bool) : V := ⟨v,decide (0<k),decide (1<k),false⟩
def payloadState (ok : Bool) (v : Option Bool) : V := ⟨v,false,false,ok⟩

def readHead (slot : Slot) : Op Slot V := .pop slot (fun s v => {s with current := v})
def prefixLoop : Cmd := .loop (fun s => s.current.getD false)
  (.seq (.op (.push .length (fun _ => true))) (.seq (.op (.load (fun s => {s with seen := true, multiple := s.seen})))
    (.op (readHead .input))))
def startBody : Op Slot V := .peek .input (fun s b =>
  payloadState ((s.current == some false) && s.seen && (!s.multiple || b.getD false)) none)
def takeBit : Op Slot V := .pop .input (fun s b => payloadState (s.valid && b.isSome) b)
def payloadLoop : Cmd := .loop (fun s => s.current.isSome)
  (.seq (.op takeBit) (.seq (.op (.push .output (fun s => s.current.getD false))) (.op (readHead .length))))
def read : Cmd := .seq (.op (.load (fun _ => start))) (.seq (.op (readHead .input))
  (.seq prefixLoop (.seq (.op startBody) (.seq (.op (readHead .length)) payloadLoop))))

def paddedTake : ℕ → List Bool → List Bool
  | 0,_ => []
  | n+1,x => x.head?.getD false :: paddedTake n x.tail

def wellFormed (k : ℕ) (t : List Bool) : Bool :=
  decide (0<k) && (decide (k≤1) || t.head?.getD false) && decide (k≤t.length)
end UIntReader
end HYM072
