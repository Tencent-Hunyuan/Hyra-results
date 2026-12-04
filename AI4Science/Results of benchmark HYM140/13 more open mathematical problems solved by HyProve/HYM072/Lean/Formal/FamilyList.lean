import Formal.FamilyTag
import Formal.OccurrenceLists
namespace HYM072
namespace FamilyTag
open LabelReader StackProgram Encoding BitArithmetic ParserStage Polynomial

def listProgram (p : Bool) (d : ℕ) (ok : Bits → Bool) : Program (LabelList.Reg p) Ctl :=
  .seq (LabelList.count p) (.branch (fun s => s.2.valid)
    (.seq (.op (.load (fun _ => arithmetic.put CountedReader.clean))) (CountedReader.read arithmetic (labelled p d ok)))
    (.op (.load (fun _ => arithmetic.put CountedReader.bad))))

def listResidual (p : Bool) (d : ℕ) (ok : Bits → Bool) (n : ℕ) (w : Bits) : Option Bits := do
  let (k,r) ← readUInt w
  CountedReader.skip (residual p d ok n) k r

noncomputable def listBudget (p : Bool) (d : ℕ) : Polynomial ℕ :=
  (X+2)*((expression p).bounds.2+38*X+C (3*d)+54)+8*X+10

def listPost (p : Bool) (n : Bits) (z : Memory (LabelList.Reg p) Ctl) : Option Bits → Prop
  | none => z.state=arithmetic.put CountedReader.bad
  | some t => z=⟨arithmetic.put CountedReader.clean,LabelList.tapes p t n []⟩

def cursorStep (p : Bool) (d : ℕ) (ok : Bits → Bool) (c : Cursor) : Option Cursor :=
  (listResidual p d ok (value (c .vertices)) (c .text)).map (setText c)

end FamilyTag
end HYM072
