import Formal.Encoding
namespace HYM072.Encoding

structure Field (α : Type) where
  write : α → Bits
  read : Bits → Option (α × Bits)

def unaryField : Field ℕ := ⟨unarySize,readUnary⟩
def intField : Field ℕ := ⟨uint,readUInt⟩
def fracField : Field Fraction := ⟨Fraction.bits,readFraction⟩

def Field.pair (a : Field α) (b : Field β) : Field (α × β) where
  write p := a.write p.1 ++ b.write p.2
  read w := do
    let (x,u) ← a.read w
    let (y,v) ← b.read u
    return ((x,y),v)

def readItems (a : Field α) : ℕ → Bits → Option (List α × Bits)
  | 0,w => some ([],w)
  | k+1,w => do
    let (x,t) ← a.read w
    let (xs,s) ← readItems a k t
    return (x::xs,s)

def Field.list (a : Field α) : Field (List α) where
  write xs := uint xs.length ++ xs.flatMap a.write
  read w := do
    let (k,t) ← readUInt w
    if k ≤ t.length then readItems a k t else none

abbrev WireInstance (α β : Type) := ℕ × List α × List β × Fraction × Fraction
def instanceField (a : Field α) (b : Field β) : Field (WireInstance α β) :=
  unaryField.pair (a.list.pair (b.list.pair (fracField.pair fracField)))
abbrev EdgeLabel := ℕ × ℕ
def edgeField := intField.pair intField
def occField := instanceField intField edgeField
def weightedField := instanceField (fracField.pair intField) (fracField.pair edgeField)
def graphField := unaryField.pair (edgeField.list.pair (fracField.pair fracField))

def Field.decode (a : Field α) (w : Bits) : Option α := do
  let (x,t) ← a.read w
  if t.isEmpty then some x else none

def Field.Lawful (a : Field α) := ∀ x t, a.read (a.write x ++ t) = some (x,t)
def Field.NonemptyCode (a : Field α) := ∀ x, 0 < (a.write x).length
end HYM072.Encoding
