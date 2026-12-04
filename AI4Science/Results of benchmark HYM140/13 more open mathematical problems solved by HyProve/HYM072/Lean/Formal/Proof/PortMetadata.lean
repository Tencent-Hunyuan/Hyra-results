import Formal.PortMetadata
import Formal.Proof.PortRowMachine
import Formal.Proof.RatHeight
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortEdgeRows
open BitArithmetic Encoding RegisterAction

private theorem lengths_correct (c : Counts (WordExpr I)) (v : I → ℕ) (s : PortSettings) (e S : ℕ)
    (read : c.map (fun x => x.eval v)=actualCounts s e S) :
    let L := portLists s e
    c.anchors.eval v=S ∧ ((shapeLengths c) 0).eval v=L.transverse.length ∧
      ((shapeLengths c) 1).eval v=L.positive.length ∧ ((shapeLengths c) 2).eval v=L.negative.length := by
  obtain ⟨a,t,z,p,u,w,n,l,r⟩ := c
  simp only [Counts.map,actualCounts,Counts.mk.injEq] at read
  simp [shapeLengths,portLists,WordExpr.eval,Operation.apply,read,Nat.add_assoc]

theorem port_metadata_values (w : ShapeInput I) (v : I → ℕ) (s : PortSettings) (b : ℕ) (pos : 0<b)
    (read : w.matches v s b) :
    let L := portLists s (128*b)
    let S := portGraphScale L (1/(b:ℚ))
    0<(offsetWords w).den.eval v ∧ (offsetWords w).eval v=portScalar s (128*b) S L ∧
      (freshWord w).eval v=2+portNumber L S ∧ (countEdges (programRects w)).eval v=(numericRows s b).length := by
  let e := 128*b; let L := portLists s e; let S := portGraphScale L (1/(b:ℚ))
  let c := shapeWords w
  have ⟨a,tx,plus,minus⟩ := lengths_correct c v s e S (shape_word_values w v s b pos read)
  have pins : (pinCountWord c).eval v=pinEdgeCount S L.transverse.length L.positive.length L.negative.length := by
    simp only [pinCountWord,WordExpr.eval,Operation.apply,a,tx,plus,minus,pinEdgeCount,pow_two]; rfl
  let vals : Fin 8 → WordExpr I := ![w.den,w.x,w.z,.bin .mul (.numeral 128) w.precision,pinCountWord c,
    shapeLengths c 0,shapeLengths c 1,shapeLengths c 2]
  have dp (i : Fin 8) : 0<(RatioExpr.ofWord (vals i)).den.eval v := by change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
  obtain ⟨den,val⟩ := compiled_rational_formula (fun i => .ofWord (vals i)) v dp portOffsetFormula
  have dat : (fun i => (RatioExpr.ofWord (vals i)).eval v)=offsetInputs s e S L := by
    obtain ⟨d,x,z,p,n,bv⟩ := read
    funext i; rw [ratio_expression_natural]; fin_cases i <;>
      simp [vals,offsetInputs,WordExpr.eval,Operation.apply,numeral_eval,e,d,x,z,bv,pins,tx,plus,minus,L,S]
  rw [dat,port_offset_expression] at val
  refine ⟨den,val,?_,?_⟩
  · change 2+2*c.anchors.eval v+(((shapeLengths c) 0).eval v+((shapeLengths c) 1).eval v+((shapeLengths c) 2).eval v)=2+portNumber L S
    rw [a,tx,plus,minus]; unfold portNumber; dsimp only [L]; omega
  · rw [rectangle_count_words,program_rectangles_value w v s b pos read,port_rows_indexed,List.length_map,List.length_range]
end HYM072.PortEdgeRows
