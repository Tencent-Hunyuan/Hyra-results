import Formal.VisitedTable
import Formal.LabelReader
namespace HYM072
namespace EdgeVisit
open Encoding StackProgram BitArithmetic LabelReader

def key (u v : ℕ) := (u+v)*(u+v)+u
def keyExpr : WordExpr Bool :=
  let sum := WordExpr.bin .add (.input false) (.input true)
  .bin .add (.bin .mul sum sum) (.input false)

set_option backward.isDefEq.respectTransparency false
inductive Buffer | text | marks | u | v deriving DecidableEq,Fintype
abbrev Reg := Buffer ⊕ (keyExpr.workspace ⊕ (Slot ⊕ VisitedTable.Cell))
def endpoint : Bool → Reg | false => .inl .u | true => .inl .v
def index : Reg := .inr (.inr (.inl .left))
def inputPorts (v : Bool) : Allocation UIntReader.Slot Reg where
  slot | .input => .inl .text | .length => .inl .marks | .output => endpoint v
  source
    | .inl .text => some .input | .inl .marks => some .length
    | .inl .u => if v then none else some .output
    | .inl .v => if v then some .output else none
    | _ => none
  lookup i j := by rcases i with b|s
                   · cases b <;> cases v <;> cases j <;> decide
                   · cases v <;> cases j <;> simp [endpoint]

def exprPorts : Allocation (Port Bool keyExpr.workspace) Reg where
  slot
    | .input i => endpoint i | .output => index | .work w => .inr (.inl w)
  source
    | .inl .u => some (.input false) | .inl .v => some (.input true)
    | .inr (.inl w) => some (.work w) | .inr (.inr (.inl .left)) => some .output
    | _ => none
  lookup k j := by
    rcases k with b|(w|(s|c))
    · cases b <;> cases j <;> simp [endpoint,index] <;> rename_i i <;> cases i <;> decide
    · cases j <;> simp [index,eq_comm] <;> rename_i i <;> cases i <;> simp [endpoint]
    · cases s <;> cases j <;> simp [index] <;> rename_i i <;> cases i <;> simp [endpoint]
    · cases j <;> simp [index] <;> rename_i i <;> cases i <;> simp [endpoint]

def probePorts : Allocation (Slot ⊕ VisitedTable.Cell) Reg where
  slot k := .inr (.inr k)
  source | .inr (.inr k) => some k | _ => none
  lookup i j := by rcases i with i|(i|i) <;> simp [eq_comm]

def mem (text u v ix table flags : Bits) : Reg → Bits
  | .inl .text => text | .inl .u => u | .inl .v => v
  | .inr (.inr (.inl .left)) => ix
  | .inr (.inr (.inr .tail)) => table
  | .inr (.inr (.inr .flag)) => flags
  | _ => []

def parseOne (v : Bool) : Program Reg Ctl :=
  .seq (.op (.load (fun _ => parser.put UIntReader.start))) ((UIntReader.read.allocate (inputPorts v)).allocateState parser)

def compute : Program Reg Ctl := .seq (.op (.load (fun _ => arithmetic.put (packBit none))))
  ((keyExpr.program.allocate exprPorts).allocateState arithmetic)
def clear (v : Bool) : Program Reg Ctl := (pour (endpoint v) []).allocateState arithmetic

def visit : Program Reg Ctl := .seq (parseOne false) (.seq (parseOne true) (.seq compute
  (.seq (clear false) (.seq (clear true) ((VisitedTable.probe.allocate probePorts).allocateState arithmetic)))))

noncomputable def cost : Polynomial ℕ :=
  let N := Polynomial.X
  let i := 4*N*N+N
  30*N+40+keyExpr.bounds.2+(i+1)*(16*keyExpr.bounds.1+23)+4*i+5

end EdgeVisit
end HYM072
