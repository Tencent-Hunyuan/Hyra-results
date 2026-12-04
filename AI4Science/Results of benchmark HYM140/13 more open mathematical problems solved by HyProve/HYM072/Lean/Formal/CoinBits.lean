import Formal.BinaryFormula
import Formal.CoinIntervals
import Mathlib.Data.Fintype.Vector
namespace HYM072
abbrev CoinConfig (R : ℕ) := Bool × (Fin 4 × Fin (2^R))

def coinWire (R : ℕ) (i : Fin R) : Fin (R+3) := ⟨i.val,by omega⟩
def rowWire (R : ℕ) (i : Fin 2) : Fin (R+3) := ⟨R+i.val,by omega⟩
def outputWire (R : ℕ) : Fin (R+3) := ⟨R+2,by omega⟩

def coinConfigBits {R : ℕ} (q : CoinConfig R) (j : Fin (R+3)) : Bool :=
  if j.val<R then q.2.2.val.testBit j.val else if j.val<R+2 then q.2.1.val.testBit (j.val-R) else q.1

def wordFromBits {w : ℕ} (f : Fin w→Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

def configFromBits (R : ℕ) (f : Fin (R+3)→Bool) : CoinConfig R :=
  (f (outputWire R), (wordFromBits (f ∘ rowWire R)).toFin, (wordFromBits (f ∘ coinWire R)).toFin)

def registerRank {R : ℕ} (p : Fin 4 × Fin (2^R)) : BitVec (R+2) :=
  BitVec.ofNat (R+2) (2^R*p.1.val+p.2.val)

namespace Circuit
def coinBitExpr (R j : ℕ) : Expr (Fin (R+3)) :=
  if h : j<R then .input (coinWire R ⟨j,h⟩) else .const false
def rowBitExpr (R j : ℕ) : Expr (Fin (R+3)) :=
  if h : j<2 then .input (rowWire R ⟨j,h⟩) else .const false

/-- Select one branch with two controlled products. Each branch occurs once. -/
def selectExpr (p a b : Expr ι) : Expr ι :=
  .bin .disj (.bin .conj p a) (.bin .conj (.neg p) b)

/-- The carry expression has one occurrence of its previous carry at each bit. -/
def pairCarry (a b : ℕ→Expr ι) : ℕ→Expr ι
  | 0 => .const true
  | i+1 =>
    .bin .disj (.bin .conj (a i) (.neg (b i)))
      (.bin .conj (.bin .xor (a i) (.neg (b i))) (pairCarry a b i))
def lessWord (a b : ℕ→Expr ι) (w : ℕ) : Expr ι := .neg (pairCarry a b w)
end Circuit
end HYM072
