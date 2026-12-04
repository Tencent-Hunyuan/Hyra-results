import Formal.PortRowMachine
namespace HYM072.PortEdgeRows
open BitArithmetic Encoding RegisterAction
def shapeLengths (c : Counts (WordExpr I)) : Fin 3 → WordExpr I :=
  ![.bin .add c.tx c.tz,.bin .add (.bin .add c.pc c.px) c.pz,.bin .add (.bin .add c.nc c.nx) c.nz]
def pinCountWord (c : Counts (WordExpr I)) : WordExpr I :=
  let l := shapeLengths c
  .bin .add (.bin .mul c.anchors c.anchors) (.bin .mul c.anchors (.bin .add (.bin .add (l 0) (l 1)) (l 2)))
def freshWord (w : ShapeInput I) : WordExpr I :=
  let c := shapeWords w
  let l := shapeLengths c
  .bin .add (.bin .add (.numeral 2) (.bin .mul (.numeral 2) c.anchors)) (.bin .add (.bin .add (l 0) (l 1)) (l 2))
def offsetWords (w : ShapeInput I) : RatioExpr I :=
  let c := shapeWords w
  let l := shapeLengths c
  let vals : Fin 8 → WordExpr I := ![w.den,w.x,w.z,.bin .mul (.numeral 128) w.precision,pinCountWord c,l 0,l 1,l 2]
  formulaWords (fun i => .ofWord (vals i)) portOffsetFormula
end HYM072.PortEdgeRows
