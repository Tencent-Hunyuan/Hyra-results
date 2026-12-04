import Formal.WeightedSyntax
namespace HYM072.WeightReader
def labelsValid (z : WeightedWire) : Prop := z.2.1.all (okSingle z.1)=true ∧ z.2.2.1.all (okPair z.1)=true
end HYM072.WeightReader
