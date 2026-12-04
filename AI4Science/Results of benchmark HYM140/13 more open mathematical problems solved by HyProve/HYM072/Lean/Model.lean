import Std

namespace HYM072

abbrev Bits := List Bool

/-- The system-size field of Definition 2.2. Any occurrence encoding starts with this field. -/
def unarySize (n : Nat) : Bits := List.replicate n true ++ [false]

def HasSizeField (word : Bits) : Prop :=
  ∃ (n : Nat) (followingFields : Bits), word = unarySize n ++ followingFields

/-- Values of the four rational polynomials in the specialization of Theorem 1.2. -/
def PB (x : Rat) := x
def PG (x : Rat) := x
def RB (x : Rat) := x
def RG (x : Rat) := 2 * x
def D (x : Rat) := RB x + RG x

def rawLengthBound (K : Int) (N : Nat) : Rat :=
  (K : Rat) * ((N : Rat) + 1) ^ 3 * (D N) ^ 2

/-- The two raw-string requirements of Theorem 1.2 weakened to just a necessary
    prefix of occurrence syntax and the bound for the total output length. -/
def RawRequirements (f : Bits → Bits) (K : Int) : Prop :=
  ∀ word, HasSizeField (f word) ∧ ((f word).length : Rat) ≤ rawLengthBound K word.length

/-- Definition 2.2 unsigned integer field for 0 or 1. -/
def uintBit (bit : Bool) : Bits := [true, false, bit]

/-- Width k+1 followed by the binary expansion of the positive denominator 2^k. -/
def denominatorField (k : Nat) : Bits :=
  List.replicate (k + 1) true ++ [false, true] ++ List.replicate k false

/-- Empty graph on n qubits. Lower threshold 0/1 and upper threshold 1/2^k.
    A false sign bit denotes a nonnegative numerator. -/
def emptyGraph (n k : Nat) : Bits :=
  unarySize n ++ uintBit false ++ [false] ++ uintBit false ++ uintBit true ++
    [false] ++ uintBit true ++ denominatorField k

def source (k : Nat) := emptyGraph 2 k
def sequentialOutput (k : Nat) := emptyGraph (2 + 2 ^ k) k
def gap (k : Nat) : Rat := 1 / ((2 : Rat) ^ k)

/-- Necessary output-size condition for polynomial time on ordinary raw input length.
    C(N+1)^d majorizes any fixed polynomial upper bound on natural-number lengths. -/
def HasPolynomialOutput : Prop :=
  ∃ C d : Nat, ∀ k, (sequentialOutput k).length ≤ C * ((source k).length + 1) ^ d

end HYM072
