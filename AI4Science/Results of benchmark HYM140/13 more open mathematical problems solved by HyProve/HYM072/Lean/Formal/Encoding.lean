import Model
import Mathlib.Data.Nat.Digits.Lemmas
namespace HYM072
namespace Encoding

/-- Most significant bit first. Zero has the one-bit payload 0. -/
def payload (n : ℕ) : Bits :=
  if n=0 then [false] else ((Nat.digits 2 n).map (· == 1)).reverse

def unpack (bits : Bits) : ℕ := Nat.ofDigits 2 (bits.reverse.map Bool.toNat)

def uint (n : ℕ) : Bits := unarySize (payload n).length ++ payload n

def readUnary : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: w => some (0,w)
  | true :: w => (readUnary w).map fun (n,s) => (n+1,s)

def readUInt (w : Bits) : Option (ℕ × Bits) := do
  let (k,t) ← readUnary w
  if k > t.length then none else
    let p := t.take k
    let n := unpack p
    if p = payload n then some (n,t.drop k) else none

structure Fraction where
  negative : Bool
  numerator : ℕ
  denominator : ℕ
  positive : 0 < denominator
deriving DecidableEq

def Fraction.bits (q : Fraction) := [q.negative] ++ uint q.numerator ++ uint q.denominator
def Fraction.value (q : Fraction) : ℚ :=
  (if q.negative then -(q.numerator : ℚ) else q.numerator)/q.denominator

def readFraction : Bits → Option (Fraction × Bits)
  | [] => none
  | sign :: tail => do
    let (n,t) ← readUInt tail
    let (d,s) ← readUInt t
    if hd : 0 < d then some (⟨sign,n,d,hd⟩,s) else none

end Encoding
end HYM072
