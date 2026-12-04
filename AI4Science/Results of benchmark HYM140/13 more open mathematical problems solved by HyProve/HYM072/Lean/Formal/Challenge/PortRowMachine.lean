import Formal.PortRowMachine

namespace HYM072.PortEdgeRows
open BitArithmetic RegisterAction PortGridScan Encoding Polynomial
variable {X : Type} [DecidableEq X]

theorem program_rectangles_value (w : ShapeInput I) (v : I → ℕ) (s : PortSettings) (b : ℕ) (pos : 0<b)
    (read : w.matches v s b) :
    (programRects w).map (Rectangle.map (fun e => e.eval v))=numericRects s b := by
  sorry


theorem port_rows_indexed (s : PortSettings) (b : ℕ) :
    numericRows s b=(List.range ((numericRects s b).map Rectangle.count).sum).map (atIndex (numericRects s b)) := by
  sorry


theorem positioned_port_edge_program (dst : X) (w : ShapeInput (Reg X)) (site base : WordExpr (Reg X)) :
    ∃ a : Action (Reg X),∃ P : Polynomial ℕ,∀ (regs : X → Bits) (s : PortSettings) (b u os B : ℕ),
    let es := placedAt u os (numericRows s b)
    0<b → es.length≤B → (∀ e∈es,e.1≤B ∧ e.2≤B) → (∀ i,(state regs [] 0 0 i).length≤B) →
    (∀ (j : ℕ) (buf : Bits),let v := fun i => value (state (Function.update regs dst buf) [] j 0 i)
      w.matches v s b ∧ site.eval v=u ∧ base.eval v=os) →
    Runs a (state regs [] 0 0)
      (state (Function.update regs dst ((es.flatMap edgeField.write).reverse++regs dst)) [] 0 0) (P.eval B) := by
  sorry

end HYM072.PortEdgeRows
