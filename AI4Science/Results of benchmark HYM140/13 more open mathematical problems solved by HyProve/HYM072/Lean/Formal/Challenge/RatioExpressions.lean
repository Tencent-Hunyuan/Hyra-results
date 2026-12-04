import Formal.RatioExpressions

namespace HYM072
namespace BitArithmetic
open Encoding StackProgram

theorem ratio_expression_natural (n : WordExpr I) (x : I → ℕ) :
    (RatioExpr.ofWord n).eval x=n.eval x := by
  sorry


theorem ratio_expression_fraction (s n d : WordExpr I) (x : I → ℕ) (f : Fraction)
    (hs : s.eval x=f.negative.toNat) (hn : n.eval x=f.numerator) (hd : d.eval x=f.denominator) :
    (RatioExpr.fraction s n d).eval x=f.value := by
  sorry


theorem ratio_expression_negation (a : RatioExpr I) (x : I → ℕ) :
    a.swap.eval x= -a.eval x := by
  sorry


theorem ratio_expression_addition (a b : RatioExpr I) (x : I → ℕ) (ha : 0<a.den.eval x) (hb : 0<b.den.eval x) :
    (a.add b).eval x=a.eval x+b.eval x := by
  sorry


theorem ratio_expression_product (a b : RatioExpr I) (x : I → ℕ) :
    (a.mul b).eval x=a.eval x*b.eval x := by
  sorry


theorem ratio_expression_fields (a : RatioExpr I) (x : I → ℕ) :
    (if a.signBit.eval x=1 then -(a.magnitude.eval x:ℚ) else (a.magnitude.eval x:ℚ))/a.den.eval x=a.eval x := by
  sorry


theorem rounding_scale_expression (m : WordExpr I) (g : RatioExpr I) (x : I → ℕ)
    (hd : 0<g.den.eval x) (hg : 0<g.eval x) :
    (scaleExpression m g).eval x=occurrenceScale (m.eval x) (g.eval x) := by
  sorry


theorem rounding_repeat_expression (s : WordExpr I) (w : RatioExpr I) (x : I → ℕ)
    (hd : 0<w.den.eval x) (hw : 0≤w.eval x) :
    (repeatExpression s w).eval x=repeats (s.eval x) (w.eval x) := by
  sorry

end BitArithmetic
end HYM072
