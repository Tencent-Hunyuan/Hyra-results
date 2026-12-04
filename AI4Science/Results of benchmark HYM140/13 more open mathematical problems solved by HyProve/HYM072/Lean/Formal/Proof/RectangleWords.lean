import Formal.RectangleWords
import Formal.Proof.PortRectangles
import Formal.Proof.IndexedEdgeWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortEdgeRows
open BitArithmetic PortGridScan Encoding Polynomial

theorem mapped_rectangles (f : T → U) (at₁ : T → T → T) (at₂ : U → U → U) (c₁ : ℕ → T) (c₂ : ℕ → U)
    (add : ∀ a b,f (at₁ a b)=at₂ (f a) (f b)) (num : ∀ n,f (c₁ n)=c₂ n) (counts : Counts T) :
    (rectangles at₁ c₁ counts).map (Rectangle.map f)=rectangles at₂ c₂ (counts.map f) := by
  simp [rectangles,Rectangle.map,Counts.map,add,num]

theorem rectangle_count_words (rs : List (Rectangle (WordExpr I))) (v : I → ℕ) :
    (countEdges rs).eval v=((rs.map (Rectangle.map (fun e => e.eval v))).map Rectangle.count).sum := by
  induction rs with
  | nil => simp [countEdges,numeral_eval]
  | cons r rs ih => simp only [countEdges,WordExpr.eval,Operation.apply,List.map_cons,List.sum_cons,Rectangle.map,Rectangle.count,ih]; rfl

theorem rectangle_endpoint_words (rs : List (Rectangle (WordExpr I))) (i : WordExpr I) (v : I → ℕ) (right : Bool) :
    let q := atIndex (rs.map (Rectangle.map (fun e => e.eval v))) (i.eval v)
    (endpointWord right rs i).eval v=if right then q.2 else q.1 := by
  induction rs generalizing i with
  | nil => cases right <;> simp [endpointWord,atIndex,numeral_eval]
  | cons r rs ih =>
    let sq := WordExpr.bin .mul r.height r.width
    let size := r.height.eval v*r.width.eval v
    let coords := fun e : WordExpr I => e.eval v
    have test : (WordExpr.bin .lt i sq).eval v=(decide (i.eval v<size)).toNat := rfl
    simp only [endpointWord,List.map_cons,atIndex,Rectangle.map,Rectangle.count]
    rw [select_word_value _ _ _ _ _ test]
    by_cases inRect : i.eval v<size
    · have bound : i.eval v<r.height.eval v*r.width.eval v := inRect; cases right <;> simp [inRect,bound,Rectangle.entry,WordExpr.eval,Operation.apply] <;> rfl
    · have rest := ih (WordExpr.bin .sub i sq)
      change (endpointWord right rs _).eval v=(if right then (atIndex (rs.map (Rectangle.map coords)) (i.eval v-size)).2 else (atIndex (rs.map (Rectangle.map coords)) (i.eval v-size)).1) at rest
      simpa only [size,sq,coords,if_neg inRect,decide_eq_false inRect,Bool.false_eq_true,ite_false] using rest

theorem locate_word_value (site base i : WordExpr I) (v : I → ℕ) :
    (locateWord site base i).eval v=locate (site.eval v) (base.eval v) (i.eval v) := by
  have test : (WordExpr.bin .lt i (.numeral 1)).eval v=(decide (i.eval v=0)).toNat := by
    change (decide (i.eval v<(WordExpr.numeral 1).eval v)).toNat=_; simp [numeral_eval]
  simp only [locateWord,select_word_value _ _ _ _ _ test,locate,decide_eq_true_eq]
  split_ifs <;> simp [WordExpr.eval,Operation.apply,numeral_eval]
end HYM072.PortEdgeRows
