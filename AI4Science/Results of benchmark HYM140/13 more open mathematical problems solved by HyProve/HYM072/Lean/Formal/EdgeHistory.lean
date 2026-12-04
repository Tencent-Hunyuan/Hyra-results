import Formal.EdgeVisit
namespace HYM072
namespace EdgeHistory
open Encoding StackProgram BitArithmetic LabelReader

def update (s : Bits × Bits) (e : EdgeLabel) : Bits × Bits :=
  let i := EdgeVisit.key e.1 e.2
  (VisitedTable.insertAt i s.1,VisitedTable.readAt i s.1::s.2)

abbrev Reg := Slot ⊕ EdgeVisit.Reg
def mem (text count table flags : Bits) : Reg → Bits := CountedReader.memory count (EdgeVisit.mem text [] [] [] table flags)

def slot : Reg := .inr (.inl .text)
def flags : Reg := .inr (.inr (.inr (.inr .flag)))
def output : Reg := .inl .output

def headPorts : Allocation UIntReader.Slot Reg where
  slot | .input => slot | .length => .inr (.inl .marks) | .output => .inl .left
  source | .inr (.inl .text) => some .input | .inr (.inl .marks) => some .length | .inl .left => some .output | _ => none
  lookup k j := by
    rcases k with k|(b|k)
    · cases k <;> cases j <;> simp [slot]
    · cases b <;> cases j <;> simp [slot]
    · cases j <;> simp [slot]

def readCount : Program Reg Ctl := .seq (.op (.load (fun _ => parser.put UIntReader.start)))
    ((UIntReader.read.allocate headPorts).allocateState parser)

def whileBit (k : K) (b : Bool) : Program K Ctl :=
  let pop := Program.op (Op.pop k (fun _ v => arithmetic.put (packBit v)))
  .seq pop (.loop (fun s => s.1.2.1==some b) pop)

def endTest : Program Reg Ctl := .seq (whileBit flags false) (.op (.push output (fun s => s.1.2.1.isNone)))
def check : Program Reg Ctl := .seq (whileBit slot true) (.seq readCount (.seq (.op (.load (fun _ => arithmetic.put CountedReader.clean)))
    (.seq (CountedReader.read arithmetic EdgeVisit.visit) endTest)))

noncomputable def cost : Polynomial ℕ := let N := Polynomial.X
  (N+1)*(EdgeVisit.cost+16*N+20)+12*N+20

end EdgeHistory
end HYM072
