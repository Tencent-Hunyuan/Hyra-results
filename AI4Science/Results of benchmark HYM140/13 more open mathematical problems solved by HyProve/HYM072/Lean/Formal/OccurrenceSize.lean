import Formal.AssemblySize
import Formal.RawOccurrenceGraph
namespace HYM072
open Polynomial

/-- Natural-coefficient bounds for the chain scale, dyadic grid and number of port calls. -/
noncomputable def chainCountPoly (R : Polynomial ℕ) : Polynomial ℕ :=
  C reductionScaleConstant * X^10 * (1+R)^3
noncomputable def inverseTolerancePoly (R : Polynomial ℕ) : Polynomial ℕ :=
  2+4096*(3*X+1)*(11*chainCountPoly R)^3*R
noncomputable def gridArgumentPoly (R : Polynomial ℕ) : Polynomial ℕ :=
  2+400*(chainCountPoly R+1)*inverseTolerancePoly R
noncomputable def portCallsPoly (R : Polynomial ℕ) : Polynomial ℕ :=
  (2*chainCountPoly R+2)*X+X
noncomputable def assembledVertexPoly (R : Polynomial ℕ) : Polynomial ℕ :=
  4*X+portCallsPoly R*portResourcePolys.1.comp (gridArgumentPoly R)
noncomputable def assembledEdgePoly (R : Polynomial ℕ) : Polynomial ℕ :=
  3*X+portCallsPoly R*portResourcePolys.2.1.comp (gridArgumentPoly R)
noncomputable def assembledOffsetPoly (R : Polynomial ℕ) : Polynomial ℕ :=
  4*((portResourcePolys.2.2.comp (gridArgumentPoly R)+1+
    chainShiftFormula.poly (chainCountPoly R+X+1))*(portCallsPoly R+1)+1)+3
end HYM072
