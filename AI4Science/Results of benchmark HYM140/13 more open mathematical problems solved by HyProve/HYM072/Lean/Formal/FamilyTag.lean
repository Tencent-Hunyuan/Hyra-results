import Formal.LabelList
namespace HYM072
namespace FamilyTag
open LabelReader StackProgram Encoding BitArithmetic

/-- Each arity has its own fixed-width binary type identifier. -/
abbrev Tag (d : ℕ) := {b : Bits // b.length=d}

def splitTag (d : ℕ) (w : Bits) : Option (Tag d × Bits) :=
  if h : d≤w.length then some (⟨w.take d,by simp [h]⟩,w.drop d) else none

def field (d : ℕ) : Encoding.Field (Tag d) := ⟨Subtype.val,splitTag d⟩

def accept (allow : Bits → Bool) (d : ℕ) (w : Bits) : Option Bits := do
  let (t,r) ← splitTag d w
  if allow t.val then some r else none

def program (input : K) (allow : Bits → Bool) : ℕ → Program K Ctl
  | 0 => .op (.load (fun _ => arithmetic.put (if allow [] then CountedReader.clean else CountedReader.bad)))
  | d+1 => .seq (.op (.pop input (fun _ b => arithmetic.put (packBit b))))
    (.branch (fun s => s.1.2.1.isSome)
      (.branch (fun s => s.1.2.1.getD false) (program input (fun l => allow (true::l)) d) (program input (fun l => allow (false::l)) d))
      (.op (.load (fun _ => arithmetic.put CountedReader.bad))))

def labelled (p : Bool) (d : ℕ) (allow : Bits → Bool) : LabelReader.Cmd p :=
  .seq (program (.inl .input) allow d)
    (.branch (fun s => s.1.1) (fail p) (LabelReader.read p))

def residual (p : Bool) (d : ℕ) (allow : Bits → Bool) (n : ℕ) (w : Bits) :=
  (accept allow d w).bind (LabelReader.residual p n)

def itemPost (p : Bool) (n : Bits) (z : Memory (LabelReader.Reg p) Ctl) : Option Bits → Prop
  | none => z.state=arithmetic.put CountedReader.bad
  | some t => z=⟨arithmetic.put CountedReader.clean,mem p t n [] [] []⟩

end FamilyTag
end HYM072
