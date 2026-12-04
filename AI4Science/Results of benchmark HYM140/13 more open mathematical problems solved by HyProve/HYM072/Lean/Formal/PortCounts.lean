import Formal.Port
import Mathlib.Algebra.Order.Floor.Ring
namespace HYM072
def portPositive (R : ℚ) : ℕ := ⌈(R-1)/(5/4)⌉₊
def portNegative (R : ℚ) : ℕ := ⌈(-9/2-R)/(11/2)⌉₊
def portRemainder (R : ℚ) := R-5*(portPositive R)/4+11*(portNegative R)/2
def pinZCount (a d e : ℕ) : ℤ := 4*e*((a:ℤ)^2-(d:ℤ)^2)-6*e*d*a
end HYM072
