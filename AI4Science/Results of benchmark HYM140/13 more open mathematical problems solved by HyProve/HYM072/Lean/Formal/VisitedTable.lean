import Formal.CountedReader
import Formal.BinaryTransfer
import Mathlib.Data.Fintype.Defs

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace VisitedTable
open StackProgram BitArithmetic
inductive Cell | tail | back | flag deriving DecidableEq,Fintype

def readAt : ℕ → Bits → Bool
  | 0,x => x.head?.getD false
  | i+1,x => readAt i x.tail

def insertAt : ℕ → Bits → Bits
  | 0,x => true::x.tail
  | i+1,x => x.head?.getD false :: insertAt i x.tail

def walk (x : Bits) : ℕ → Bits × Bits
  | 0 => (x,[])
  | i+1 => let p := walk x i; (p.1.tail,p.1.head?.getD false::p.2)

def cells (tail back flag : Bits) : Cell → Bits | .tail => tail | .back => back | .flag => flag
def skipCell : Program Cell (Control Bool) :=
  .seq (.op (.pop .tail (fun _ b => packBit b))) (.seq (.op (.push .back (fun s => s.2.1.getD false))) (.op (.load (fun _ => packBit none))))
def mark : Program Cell (Control Bool) :=
  .seq (.op (.pop .tail (fun _ b => packBit b))) (.seq (.op (.push .flag (fun s => s.2.1.getD false)))
    (.seq (.op (.push .tail (fun _ => true))) (pour .back [.tail])))
def control : StateAllocation (Control Bool) (Control Bool) := ⟨id,id,fun _ => rfl⟩
def probe := Program.seq (CountedReader.read control skipCell) (mark.allocate CountedReader.fields)

end VisitedTable
end HYM072
