import Formal.OccurrenceSize
import Formal.ThresholdEncoding
namespace HYM072
open Polynomial

noncomputable def thresholdInputPoly (R : Polynomial ℕ) : Polynomial ℕ :=
  chainCountPoly R+assembledOffsetPoly R+2*X+2

noncomputable def thresholdSizePoly (R : Polynomial ℕ) (upper : Bool) : Polynomial ℕ :=
  4*((thresholdExpression upper).exponentPoly (thresholdInputPoly R)+1)+3

noncomputable def occurrenceWirePoly (R : Polynomial ℕ) : Polynomial ℕ :=
  let v := assembledVertexPoly R
  let e := assembledEdgePoly R
  v+1+(2*(e+1)+1)+e*(4*v+6)+thresholdSizePoly R false+thresholdSizePoly R true+100
end HYM072
