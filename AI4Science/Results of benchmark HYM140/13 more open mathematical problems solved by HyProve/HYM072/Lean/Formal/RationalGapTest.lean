import Formal.WordExpression
import Formal.Encoding

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open Encoding

inductive GapPort | signA | numA | denA | signB | numB | denB | p | d deriving DecidableEq,Fintype

def gapInput (a b : Fraction) (p d : ℕ) : GapPort → List Bool
  | .signA => [a.negative]
  | .numA => (payload a.numerator).reverse
  | .denA => (payload a.denominator).reverse
  | .signB => [b.negative]
  | .numB => (payload b.numerator).reverse
  | .denB => (payload b.denominator).reverse
  | .p => (payload p).reverse
  | .d => (payload d).reverse

/-- Test d ≤ p(b − a) by cross multiplication on unsigned numerators and denominators. -/
def gapTest : WordExpr GapPort :=
  let read := WordExpr.input (I:=GapPort)
  let lt := WordExpr.bin Operation.lt
  let mul := WordExpr.bin Operation.mul
  let add := WordExpr.bin Operation.add
  let one := WordExpr.constant [true]
  let a := mul (read .numA) (read .denB)
  let b := mul (read .numB) (read .denA)
  let negA := read .signA
  let negB := read .signB
  let positive := add (mul b (lt negB one)) (mul a negA)
  let negative := add (mul a (lt negA one)) (mul b negB)
  let rhs := mul (read .p) positive
  let lhs := add (mul (read .d) (mul (read .denA) (read .denB))) (mul (read .p) negative)
  lt (lt rhs lhs) one

end BitArithmetic
end HYM072
