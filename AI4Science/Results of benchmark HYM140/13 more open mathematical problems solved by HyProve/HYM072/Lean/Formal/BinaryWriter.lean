import Formal.BitArithmetic
import Formal.Encoding
import Mathlib.Data.Fintype.Defs
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BinaryWriter
open StackProgram
inductive Slot | input | counter | scratch | output deriving DecidableEq,Fintype
abbrev V := Option Bool
abbrev Mem := Memory Slot V
abbrev Cmd := Program Slot V
def tapes (x digits carry out : List Bool) : Slot→List Bool
  | .input => x
  | .counter => digits
  | .scratch => carry
  | .output => out

def pop (k : Slot) : Op Slot V := .pop k (fun _ x => x)
def put (k : Slot) (v : Bool) : Cmd := .op (.push k (fun _ => v))
def save (k : Slot) : Cmd := .op (.push k (fun s => s.getD false))
def drain (k : Slot) (pred : V→Bool) (body : Cmd) : Cmd :=
  .seq (.op (pop k)) (.loop pred (.seq body (.op (pop k))))
def incBinary : Cmd :=
  .seq (drain .counter (fun v => v.getD false) (put .scratch false))
    (.seq (put .counter true) (drain .scratch Option.isSome (put .counter false)))
def countPrefix : Cmd := drain .input (fun v => v.getD false) incBinary
def countInput : Cmd := drain .input Option.isSome incBinary
def encodeCounter : Cmd :=
    .seq (.seq (.op (.peek .counter (fun _ v => v))) (.branch Option.isNone (put .counter false) (.op (.load id))))
        (.seq (drain .counter Option.isSome (.seq (save .output) (put .scratch true)))
          (.seq (put .output false) (drain .scratch Option.isSome (put .output true))))
def encode : Cmd := .seq countInput encodeCounter

/-- Consume one high-to-low digit, keeping zero as the empty word. -/
def appendDigit : Cmd :=
  .branch (fun v => v.getD false) (put .counter true)
    (.seq (.op (.peek .counter (fun _ v => v)))
      (.branch Option.isSome (put .counter false) (.op (.load id))))

def encodeWord : Cmd :=
  .seq (drain .input Option.isSome (save .scratch))
    (.seq (drain .scratch Option.isSome appendDigit) encodeCounter)

def incLE : List Bool→List Bool
  | [] => [true]
  | false::l => true::l
  | true::l => false::incLE l

def Steps (p : Cmd) (s : Mem) (n : ℕ) (t : Mem) : Prop := ∃ m,m≤n ∧ Executes p s m t
def headerResult (w : Bits) (k : ℕ) (t : Bits) (s : Option Bool) : Prop :=
  match Encoding.readUnary w with
  | none => s=none
  | some (n,r) => k=n ∧ t=r ∧ s=some false
end BinaryWriter
end HYM072
