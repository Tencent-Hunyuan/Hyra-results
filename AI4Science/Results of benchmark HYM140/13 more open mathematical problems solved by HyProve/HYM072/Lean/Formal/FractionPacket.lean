import Formal.AffineFields
import Formal.FractionReader
import Formal.LabelReader
import Formal.ParserDecision

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FractionPacket
open StackProgram BitArithmetic Encoding LabelReader

inductive Buffer | text | marks | temp deriving DecidableEq,Fintype
abbrev Reg (J W : Type) := Buffer ⊕ Port (J × FractionPart) W

def mem (w tmp : Bits) (x : J × FractionPart → Bits) (out : Bits) : Reg J W → Bits
  | .inl .text => w
  | .inl .marks => []
  | .inl .temp => tmp
  | .inr k => bank x out k

def words (s : J → Option Fraction) (p : J × FractionPart) : Bits := (s p.1).elim [] (fun f => fractionWords f p.2)

def partSlot : FractionPart → FractionReader.Slot | .sign => .sign | .numerator => .num | .denominator => .den

def readPorts [DecidableEq J] (W : Type) (i : J) : Allocation FractionReader.Slot (Reg J W) where
  slot
    | .input => .inl .text | .marks => .inl .marks
    | .sign => .inr (.input (i,.sign))
    | .num => .inr (.input (i,.numerator))
    | .den => .inr (.input (i,.denominator))
  source
    | .inl .text => some .input | .inl .marks => some .marks
    | .inr (.input (j,p)) => if j=i then some (partSlot p) else none
    | _ => none
  lookup k l := by
    rcases k with k|k
    · cases k <;> cases l <;> simp
    · cases k with
      | input p => rcases p with ⟨j,p⟩; by_cases h : j=i <;> cases p <;> cases l <;> simp_all [partSlot,eq_comm]
      | output | work => cases l <;> simp

def parse [DecidableEq J] (W : Type) : List J → Program (Reg J W) Ctl
  | [] => .op (.load (fun _ => arithmetic.put (packBit none)))
  | i::is => .seq (.op (.load (fun _ => parser.put UIntReader.start)))
      (.seq ((FractionReader.read.allocate (readPorts W i)).allocateState parser) (parse W is))

def arithmeticPorts (J W : Type) : Allocation (Port (J × FractionPart) W) (Reg J W) where
  slot := Sum.inr
  source := Sum.elim (fun _ => none) some
  lookup k l := by cases k <;> simp [eq_comm]

def assemble [DecidableEq J] {f : (J × FractionPart → Bits) → Bits} (ids : List J)
    (F : FieldWriter (J × FractionPart) f) : Program (Reg J F.W) Ctl :=
  .seq (parse F.W ids) (.seq ((F.code.allocate (arithmeticPorts J F.W)).allocateState arithmetic)
    (.seq ((pour (.inl .text) [.inl .temp]).allocateState arithmetic)
          ((pour (.inl .temp) [.inr .output]).allocateState arithmetic)))

def encodePacket (ids : List J) (f : J → Fraction) (rest : Bits) : Bits := ids.flatMap (fun j => (f j).bits) ++ rest

end FractionPacket
end HYM072
