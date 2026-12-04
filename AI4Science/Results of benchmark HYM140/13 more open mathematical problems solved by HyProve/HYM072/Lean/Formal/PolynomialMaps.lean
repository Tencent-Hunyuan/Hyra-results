import Formal.BitStreams
import Formal.IteratedMachine
import Formal.Encoding
namespace HYM072.PolynomialMaps
open FramedMachine (frame)
structure Format where
  Val : Type
  bits : Val→Bits
def Format.pair (A B : Format) : Format := ⟨A.Val×B.Val,fun z => frame (A.bits z.1) (B.bits z.2)⟩
abbrev raw : Format := ⟨Bits,id⟩
abbrev natural : Format := ⟨ℕ,Encoding.uint⟩
abbrev bit : Format := ⟨Bool,fun b => [b]⟩
def Maps (A B : Format) (f : A.Val→B.Val) := Nonempty (Turing.TM2ComputableInPolyTime A.bits B.bits f)
def noneOut : BitStreams.Emit := (none,none)
def oneOut (b : Bool) : BitStreams.Emit := (some b,none)
def quoted (b : Bool) : BitStreams.Emit := (some true,some b)
inductive Part | tag | data | tail deriving DecidableEq
instance : Fintype Part := ⟨{.tag,.data,.tail},fun i => by cases i <;> decide⟩
def advance : Part→Bool→Part
  | .tag,b => if b then .data else .tail
  | .data,_ => .tag
  | .tail,_ => .tail
def splitRule (l r : Bool→BitStreams.Emit×BitStreams.Emit) : BitStreams.Trans Part where
  next := advance
  left := fun p b => match p with | .tag => noneOut | .data => (l b).1 | .tail => (r b).1
  right := fun p b => match p with | .tag => noneOut | .data => (l b).2 | .tail => (r b).2
def mapChunks (f : Bool→BitStreams.Emit) (x : Bits) := x.flatMap (BitStreams.chun ∘ f)
end HYM072.PolynomialMaps
