import Formal.CopySetup
namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding

def readThresholds : List (Instruction Reg) :=
  [.sign .text (.aux .signA) (by decide),.uint .text (.aux .numA) (by decide),.uint .text (.aux .denA) (by decide),
   .sign .text (.aux .signB) (by decide),.uint .text (.aux .numB) (by decide),.uint .text (.aux .denB) (by decide)]

def fractionRegisters (a b : Fraction) (base : Aux → Bits) : Aux → Bits
  | .signA => [a.negative] | .signB => [b.negative]
  | .numA => (payload a.numerator).reverse | .denA => (payload a.denominator).reverse
  | .numB => (payload b.numerator).reverse | .denB => (payload b.denominator).reverse
  | k => base k

def product (i j : Aux) : WordExpr Reg := .bin .mul (.input (.aux i)) (.input (.aux j))

def scaledLayout (sg n d : Aux) : FieldLayout Reg :=
  .append (.compare (.numeral 0) (.bin .mul (.input (.aux sg)) (product .copies n)))
    (.append (.uint (product .copies n)) (.uint (.input (.aux d))))

def writeThresholds : List (Instruction Reg) :=
  [.format (.aux .output) (.append (scaledLayout .signA .numA .denA) (scaledLayout .signB .numB .denB)),
   .pour .edges [(.aux .output)] (by decide) (by decide),.format .field (.uint (product .copies .edgeCount)),
   .pour .field [(.aux .temp)] (by decide) (by decide),.pour (.aux .temp) [(.aux .output)] (by decide) (by decide),
   .push (.aux .output) false,.assign .remaining (product .copies .size)]

def packetBody (m : ℕ) (edges : Bits) (k : ℕ) (a b : Fraction) :=
  false::(uint (k*m)++edges++((affineThreshold k a 0).bits++(affineThreshold k b 0).bits))

end CopyEdges
end HYM072
