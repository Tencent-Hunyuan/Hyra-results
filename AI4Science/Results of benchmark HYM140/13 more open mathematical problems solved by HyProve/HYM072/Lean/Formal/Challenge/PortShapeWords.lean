import Formal.PortShapeWords

namespace HYM072.PortEdgeRows
open BitArithmetic RegisterAction Encoding Polynomial

theorem exact_anchor_scale (L : PortLists) (b : ℕ) (pos : 0<b) :
    let a := L.transverse.length
    let p := L.positive.length
    let n := L.negative.length
    portGraphScale L (1/(b:ℚ))=6*a+5*p+22*n+(2*p*b+2) := by
  sorry


theorem pin_count_words (n d e : WordExpr I) (v : I → ℕ) (neg : Bool) :
    (pinCopies neg (pinWords n d e)).eval v=if neg then negZCopies (pinZCount (n.eval v) (d.eval v) (e.eval v))
      else posZCopies (pinZCount (n.eval v) (d.eval v) (e.eval v)) := by
  sorry


theorem shape_word_values (w : ShapeInput I) (v : I → ℕ) (s : PortSettings) (b : ℕ) (pos : 0<b)
    (read : w.matches v s b) :
    let L := portLists s (128*b)
    (shapeWords w).map (fun e => e.eval v)=actualCounts s (128*b) (portGraphScale L (1/(b:ℚ))) := by
  sorry

end HYM072.PortEdgeRows
