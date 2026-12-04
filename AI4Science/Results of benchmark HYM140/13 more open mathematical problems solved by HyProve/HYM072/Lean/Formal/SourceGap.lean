import Formal.RationalGapTest
import Formal.ThresholdMachine

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open Encoding

inductive SourcePort | signA | numA | denA | signB | numB | denB | size deriving DecidableEq,Fintype

def sourceWords (a b : Fraction) (size : Bits) : SourcePort → Bits
  | .signA => [a.negative] | .signB => [b.negative]
  | .numA => (payload a.numerator).reverse | .numB => (payload b.numerator).reverse
  | .denA => (payload a.denominator).reverse | .denB => (payload b.denominator).reverse
  | .size => size

def WordExpr.substitute (a : I → WordExpr J) : WordExpr I → WordExpr J
  | .input i => a i
  | .constant v => .constant v
  | .bin op l r => .bin op (l.substitute a) (r.substitute a)

def WordExpr.numeral (n : ℕ) : WordExpr I := .constant (payload n).reverse

def WordExpr.power (base : WordExpr I) : ℕ → WordExpr I
  | 0 => .numeral 1
  | k+1 => .bin .mul (base.power k) base

def gapArguments (C : WordExpr SourcePort) (d : ℕ) : GapPort → WordExpr SourcePort
  | .signA => .input .signA | .numA => .input .numA | .denA => .input .denA
  | .signB => .input .signB | .numB => .input .numB | .denB => .input .denB
  | .p => C | .d => .numeral d

end BitArithmetic
end HYM072
