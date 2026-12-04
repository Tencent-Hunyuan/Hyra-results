import Formal.PortRectangles
import Formal.IndexedEdgeWriter
namespace HYM072.PortEdgeRows
open BitArithmetic PortGridScan Encoding

def Rectangle.map (f : T → U) (r : Rectangle T) : Rectangle U := ⟨f r.left,f r.height,f r.right,f r.width⟩
def Counts.map (f : T → U) (c : Counts T) : Counts U :=
  ⟨f c.anchors,f c.tx,f c.tz,f c.pc,f c.px,f c.pz,f c.nc,f c.nx,f c.nz⟩
def countEdges : List (Rectangle (WordExpr I)) → WordExpr I
  | [] => .numeral 0
  | r::rs => .bin .add (.bin .mul r.height r.width) (countEdges rs)
def endpointWord (right : Bool) : List (Rectangle (WordExpr I)) → WordExpr I → WordExpr I
  | [],_ => .numeral 0
  | r::rs,i =>
    let size := WordExpr.bin .mul r.height r.width
    let coord := if right then WordExpr.bin .add r.right (.bin .mod i r.width) else .bin .add r.left (.bin .div i r.width)
    selectWord (.bin .lt i size) coord (endpointWord right rs (.bin .sub i size))

def locate (site base i : ℕ) := if i=0 then site else base+(i-1)
def locateWord (site base i : WordExpr I) : WordExpr I :=
  selectWord (.bin .lt i (.numeral 1)) site (.bin .add base (.bin .sub i (.numeral 1)))
end HYM072.PortEdgeRows
