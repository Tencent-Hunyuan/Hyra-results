import Formal.RectangleWords

namespace HYM072.PortEdgeRows
open BitArithmetic PortGridScan Encoding Polynomial

theorem mapped_rectangles (f : T → U) (at₁ : T → T → T) (at₂ : U → U → U) (c₁ : ℕ → T) (c₂ : ℕ → U)
    (add : ∀ a b,f (at₁ a b)=at₂ (f a) (f b)) (num : ∀ n,f (c₁ n)=c₂ n) (counts : Counts T) :
    (rectangles at₁ c₁ counts).map (Rectangle.map f)=rectangles at₂ c₂ (counts.map f) := by
  sorry


theorem rectangle_count_words (rs : List (Rectangle (WordExpr I))) (v : I → ℕ) :
    (countEdges rs).eval v=((rs.map (Rectangle.map (fun e => e.eval v))).map Rectangle.count).sum := by
  sorry


theorem rectangle_endpoint_words (rs : List (Rectangle (WordExpr I))) (i : WordExpr I) (v : I → ℕ) (right : Bool) :
    let q := atIndex (rs.map (Rectangle.map (fun e => e.eval v))) (i.eval v)
    (endpointWord right rs i).eval v=if right then q.2 else q.1 := by
  sorry


theorem locate_word_value (site base i : WordExpr I) (v : I → ℕ) :
    (locateWord site base i).eval v=locate (site.eval v) (base.eval v) (i.eval v) := by
  sorry

end HYM072.PortEdgeRows
