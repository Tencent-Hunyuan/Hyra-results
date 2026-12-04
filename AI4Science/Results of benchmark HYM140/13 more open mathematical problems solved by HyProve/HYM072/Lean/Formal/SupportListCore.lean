import Formal.OccurrenceLists
namespace HYM072
namespace SupportListCore
open LabelReader StackProgram Encoding BitArithmetic ParserStage Polynomial

def itemPost (p : Bool) (n : Bits) (z : Memory (LabelReader.Reg p) Ctl) : Option Bits → Prop
  | none => z.state=arithmetic.put CountedReader.bad
  | some t => z=⟨arithmetic.put CountedReader.clean,mem p t n [] [] []⟩

structure Item (p : Bool) (read : ℕ → Bits → Option Bits) where
  code : LabelReader.Cmd p
  cost : Polynomial ℕ
  consumes : ∀ n w r,read n w=some r → r.length<w.length
  run : ∀ w n L,w.length≤L → n.length≤L → ∃ z j,j≤cost.eval L ∧
    Executes code ⟨arithmetic.put CountedReader.clean,mem p w n [] [] []⟩ j z ∧ itemPost p n z (read (value n) w)

def listProgram (p : Bool) (item : LabelReader.Cmd p) : Program (LabelList.Reg p) Ctl :=
  .seq (LabelList.count p) (.branch (fun s => s.2.valid)
    (.seq (.op (.load (fun _ => arithmetic.put CountedReader.clean))) (CountedReader.read arithmetic item))
    (.op (.load (fun _ => arithmetic.put CountedReader.bad))))

def listResidual (read : ℕ → Bits → Option Bits) (n : ℕ) (w : Bits) : Option Bits := do
  let (k,r) ← readUInt w
  CountedReader.skip (read n) k r

noncomputable def listBudget (c : Polynomial ℕ) : Polynomial ℕ := (X+2)*(c+16*X+20)+8*X+10

def listPost (p : Bool) (n : Bits) (z : Memory (LabelList.Reg p) Ctl) : Option Bits → Prop
  | none => z.state=arithmetic.put CountedReader.bad
  | some t => z=⟨arithmetic.put CountedReader.clean,LabelList.tapes p t n []⟩

def cursorStep (read : ℕ → Bits → Option Bits) (c : Cursor) := (listResidual read (value (c .vertices)) (c .text)).map (setText c)
end SupportListCore
end HYM072
