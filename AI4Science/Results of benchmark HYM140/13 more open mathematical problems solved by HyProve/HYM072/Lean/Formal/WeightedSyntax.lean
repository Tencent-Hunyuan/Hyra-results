import Formal.WeightReader
import Formal.ThresholdReader
import Formal.FamilySyntax
namespace HYM072
namespace WeightReader
open Encoding ParserStage BitArithmetic

def singles := fracField.pair intField
def pairs := fracField.pair edgeField
def okSingle (n : ℕ) (x : Fraction × ℕ) := decide (x.2<n)
def okPair (n : ℕ) (x : Fraction × EdgeLabel) := decide (x.2.1<n ∧ x.2.2<n ∧ x.2.1≠x.2.2)

def data (w : Bits) : Option WeightedWire := do
  let (n,t) ← readUnary w
  let (xs,u) ← FamilyTag.narrowList singles (okSingle n) t
  let (ys,v) ← FamilyTag.narrowList pairs (okPair n) u
  let (a,r) ← readFraction v
  let (b,s) ← readFraction r
  if s.isEmpty then some (n,xs,ys,a,b) else none

def stages (c : Cursor) :=
  (((HeaderStage.header c).bind (SupportListCore.cursorStep (tailOf false))).bind (SupportListCore.cursorStep (tailOf true))).bind
    (ThresholdReader.passesTest (fun _ _ _ => true))

end WeightReader
end HYM072
