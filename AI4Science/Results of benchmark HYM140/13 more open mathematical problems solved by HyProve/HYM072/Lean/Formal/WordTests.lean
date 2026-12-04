import Formal.RatioExpressions
namespace HYM072.BitArithmetic
def andWord (a b : WordExpr I) : WordExpr I := .bin .lt (.numeral 0) (.bin .mul a b)
def nonnegativeTest (a : RatioExpr I) : WordExpr I := .bin .lt a.neg (.bin .add a.pos (.numeral 1))
def positiveTest (a : RatioExpr I) : WordExpr I := .bin .lt a.neg a.pos
def lessEqualTest (a b : RatioExpr I) := nonnegativeTest (b.add a.swap)
def rationalExpr (n : WordExpr I) (d : ℕ) : RatioExpr I := ⟨n,.numeral 0,.numeral d⟩
end HYM072.BitArithmetic
