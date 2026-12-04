import Formal.PortShapeWords
import Formal.PlacedEdgeRows
namespace HYM072.PortEdgeRows
open BitArithmetic RegisterAction Encoding
def programRects (w : ShapeInput I) := rectangles (WordExpr.bin .add) WordExpr.numeral (shapeWords w)
def countsAt (s : PortSettings) (b : ℕ) :=
  actualCounts s (128*b) (portGraphScale (portLists s (128*b)) (1/(b:ℚ)))
def numericRects (s : PortSettings) (b : ℕ) := rectangles (·+·) id (countsAt s b)
def numericRows (s : PortSettings) (b : ℕ) :=
  rows (portLists s (128*b)) (portGraphScale (portLists s (128*b)) (1/(b:ℚ)))
end HYM072.PortEdgeRows
