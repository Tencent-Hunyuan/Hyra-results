import Formal.WordTests
import Formal.RatHeight
namespace HYM072.BitArithmetic

def RatioExpr.reciprocal (a : RatioExpr I) : RatioExpr I :=
  ⟨.bin .mul a.den (.bin .lt a.neg a.pos),.bin .mul a.den (.bin .lt a.pos a.neg),
   .bin .add a.magnitude (.bin .lt a.magnitude (.numeral 1))⟩

def RatioExpr.ceilWord (a : RatioExpr I) : WordExpr I :=
  .bin .div (.bin .sub (.bin .add (.bin .sub a.pos a.neg) a.den) (.numeral 1)) a.den

def formulaWords (x : Fin 8 → RatioExpr I) : OffsetFormula → RatioExpr I
  | .input i => x i
  | .const n => .ofWord (.numeral n)
  | .inv a => (formulaWords x a).reciprocal
  | .neg a => (formulaWords x a).swap
  | .add a b => (formulaWords x a).add (formulaWords x b)
  | .mul a b => (formulaWords x a).mul (formulaWords x b)
end HYM072.BitArithmetic
